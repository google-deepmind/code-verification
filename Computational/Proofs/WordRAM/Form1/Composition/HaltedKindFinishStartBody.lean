/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`FinishSpkBodySemNF` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartBodyStmt
-- proof-setup: allow-public-import (`compKindAnsPred`, `hwPos` via `KESuppNF.tabledOp_ans` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppAns
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartSem
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartGuard

/-!
# `finishSpkBody_sem`: the lifted finishStart body walk (#66 P3a / H-B split)

Untrusted, proofs only (`Computational/Proofs/`). Proves `FinishSpkBodySemNF`
(`HaltedKindFinishStartBodyStmt`): every support point of the lifted
`finishSpkWithPqrClampedBodyE` either leaves the driver unchanged or snocs (with the
`take (nI + 1)` clamp) one entry onto `insts` / `instMeta`, whose game-state ghost snapshots are
both `GhostSnapWFW epMax`.

The ghost facts come from `initFixedSpk{Alice,Bob}_wfW` (`HaltedKindFinishStartSem`); the only
tabled-answer fact needed is the `.spqrV1InitOp` byte cap (`e2eOpGuardCap = 2^16`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartBody

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (QueryBudget Setup keyIndSpec)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open CryptoVerification.E2E.Costed (e2eSig e2eOps E2ECryptoOp E2EPureOp IdKey BV256)
open _root_.ReductionDsl (Env Expr Ty atomicE2EOps atomicSig)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVal
  liftVal_heq liftTy_denote_eq liftEnv)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (liftE2EExpr liftE2EExpr_eval drvTy
  spkBodyArgTy finishSpkWithPqrClampedBodyE)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open CryptoVerification.E2E.Costed (sidT hdrT bundleT FinT keyIndRT)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2eCryptoOp e2ePureOp)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (initFixedSpkBobE initFixedSpkAliceE
  initFixedSpkGsE finishStartSlotE bhE2EGuardE)
open Computational.Proofs.E2E.Dsl.M3Interfaces (e2eDrvStateTy)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KESuppNF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrSem (bytes_len_le_of_sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartSem
  (initFixedSpkAlice_wfW initFixedSpkBob_wfW)

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {w cap : ℕ}

set_option hygiene false in
/-- Local abbreviation for the unlifted E2E op set. -/
local notation "EO" => e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

set_option hygiene false in
/-- Local abbreviation for the `KESuppNF` prefix at `compKindAnsPred … cap`. -/
local notation "KS" hWin => KESuppNF S ℓ MP w (hwPos hWin)
  (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)

/-- Trivial post for any expression. -/
private theorem kET (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t) :
    (KS hWin) P e (fun _ _ => True) := fun _ _ _ _ => trivial

/-- **`.spqrV1InitOp` byte cap.** Every answer of the lifted `.spqrV1InitOp` has
`≤ 352000` bytes (from the `2^16` guard cap). -/
theorem spqrV1Init_len [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {Γ : List (Ty (e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (a : Expr EO Γ (E2ECryptoOp.dom ℓ .spqrV1InitOp)) :
    (KS hWin) P (liftE2EExpr (Pt := Pt) (e2eCryptoOp .spqrV1InitOp a))
      (fun _ y => y.length ≤ 352000) := by
  refine HaltedKindKSuppAns.KESuppNF.tabledOp_ans hWin
    (Sum.inr (Sum.inr (Sum.inr (Sum.inl .spqrV1InitOp)))) rfl _ (by trivial)
    (kET hWin _) ?_
  intro ρ x _ _ y hy
  have h := bytes_len_le_of_sat (ℓ := ℓ) (Pt := Pt) y (hy rfl).2
  change 9 * y.length + 1 ≤ 2 ^ 16 at h
  exact (show y.length ≤ 352000 by omega)

/-- **Bob's initial ghost.** Every support point of the lifted `initFixedSpkBobE` is
`GhostSnapWFW epMax`. -/
theorem initFixedSpkBob_sem [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {epMax : ℕ} (hep144 : epMax ≤ 2 ^ 144)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (idsE : Expr EO Γ (.prod IdKey IdKey))
    (keysE : Expr EO Γ (.prod BV256 (.prod (.prod BV256 BV256) BV256))) :
    (KS hWin) P (liftE2EExpr (Pt := Pt) (initFixedSpkBobE idsE keysE))
      (fun _ g => GhostSnapWFW epMax g) := by
  refine HaltedKindKSuppExpr.KESuppNF.letE (Ra := fun _ _ => True) (kET hWin _) ?_
  refine HaltedKindKSuppExpr.KESuppNF.letE (Ra := fun _ _ => True) (kET hWin _) ?_
  refine HaltedKindKSuppExpr.KESuppNF.letE (Ra := fun _ (pq : List (BitVec 8)) =>
    pq.length ≤ 352000) (spqrV1Init_len (S := S) (MP := MP) (cap := cap) (Γ := _ :: _ :: Γ) hWin _) ?_
  refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl ?_
  intro ρ hP
  match ρ, hP with
  | .cons pq (.cons kp (.cons p ρ)), ⟨_, hpq⟩ =>
    exact initFixedSpkBob_wfW hep144 _ _ _ _ _ _ _ _ _ hpq

/-- **Alice's initial ghost.** Every support point of the lifted `initFixedSpkAliceE` is
`GhostSnapWFW epMax`. -/
theorem initFixedSpkAlice_sem [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {epMax : ℕ}
    (hep144 : epMax ≤ 2 ^ 144)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (idsE : Expr EO Γ (.prod IdKey IdKey))
    (keysE : Expr EO Γ (.prod BV256 (.prod (.prod BV256 BV256) (.prod BV256 BV256)))) :
    (KS hWin) P (liftE2EExpr (Pt := Pt) (initFixedSpkAliceE idsE keysE))
      (fun _ g => GhostSnapWFW epMax g) := by
  refine HaltedKindKSuppExpr.KESuppNF.letE (Ra := fun _ _ => True) (kET hWin _) ?_
  refine HaltedKindKSuppExpr.KESuppNF.letE (Ra := by exact fun _ mid => List.length mid.2.2 ≤ 352000)
    (HaltedKindKSuppCong.KESuppNF.pair (Ra := fun _ _ => True)
      (Rb := by exact fun _ y => List.length y.2 ≤ 352000) (kET hWin _)
      (HaltedKindKSuppCong.KESuppNF.pair (Ra := fun _ _ => True)
        (Rb := fun _ y => List.length y ≤ 352000) (kET hWin _)
        (spqrV1Init_len (S := S) (MP := MP) (cap := cap) (Γ := _ :: Γ) hWin _)
        fun _ _ _ _ _ h => h)
      fun _ _ _ _ _ h => h) ?_
  refine HaltedKindKSuppCong.KESuppNF.caseOpt (Re := fun _ _ => True) (kET hWin _) ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl ?_
    intro ρ hP
    match ρ, hP with
    | .cons mid (.cons p ρ), ⟨⟨_, hpq⟩, _⟩ =>
      exact initFixedSpkAlice_wfW hep144 _ _ _ _ _ _ _ _ _ _ _ hpq
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl ?_
    intro ρ hP
    match ρ, hP with
    | .cons rc (.cons mid (.cons p ρ)), ⟨⟨_, hpq⟩, _⟩ =>
      exact initFixedSpkAlice_wfW hep144 _ _ _ _ _ _ _ _ _ _ _ hpq

/-- **Initial game state.** Every support point of the lifted `initFixedSpkGsE` has both ghost
snapshots `GhostSnapWFW epMax`, and the constant tail. -/
theorem initFixedSpkGs_sem [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {epMax : ℕ}
    (hep144 : epMax ≤ 2 ^ 144)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (idsE : Expr EO Γ (.prod IdKey IdKey))
    (argE : Expr EO Γ (.prod BV256
      (.prod (.prod (.prod BV256 BV256) (.prod BV256 BV256)) .bool))) :
    (KS hWin) P (liftE2EExpr (Pt := Pt) (initFixedSpkGsE idsE argE))
      (fun _ gs => GhostSnapWFW epMax gs.1.1 ∧ GhostSnapWFW epMax gs.1.2 ∧
        gs.2.2 = (false, ((0, 0), ((0, 0), (none, ([], ([], ([],
          ((fun _ => 0, fun _ => 0), ([], [])))))))))) := by
  refine HaltedKindKSuppExpr.KESuppNF.letE (Ra := fun _ _ => True) (kET hWin _) ?_
  refine HaltedKindKSuppCong.KESuppNF.pair
    (Ra := by exact fun _ y => GhostSnapWFW epMax y.1 ∧ GhostSnapWFW epMax y.2)
    (Rb := by exact fun _ y => y.2 = (false, ((0, 0), ((0, 0), (none, ([], ([], ([],
          ((fun _ => 0, fun _ => 0), ([], []))))))))))
    (HaltedKindKSuppCong.KESuppNF.pair (Ra := fun _ g => GhostSnapWFW epMax g)
      (Rb := fun _ g => GhostSnapWFW epMax g)
      (initFixedSpkAlice_sem (S := S) (MP := MP) (cap := cap) (Γ := _ :: Γ) hWin hep144 _ _)
      (initFixedSpkBob_sem (S := S) (MP := MP) (cap := cap) (Γ := _ :: Γ) hWin hep144 _ _)
      fun _ _ _ _ ha hb => by exact ⟨ha, hb⟩)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => rfl)
    fun _ _ _ _ ha hb => by exact ⟨ha.1, ha.2, hb⟩

/-! ## Slot -/

/-- The shape of a fresh slot's game-state ghost pair: both parties `GhostSnapWFW epMax` and
`GhostSnapWFW 0`, and the constant tail of `initFixedSpkGsE`. -/
@[expose] def GsShp (epMax : ℕ)
    (gs : (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.M2Interfaces.e2eGsTy ℓ)).denote) :
    Prop :=
  GhostSnapWFW epMax gs.1.1 ∧ GhostSnapWFW epMax gs.1.2 ∧ GhostSnapWFW 0 gs.1.1 ∧
    GhostSnapWFW 0 gs.1.2 ∧
    gs.2.2 = (false, ((0, 0), ((0, 0), (none, ([], ([], ([],
      ((fun _ => 0, fun _ => 0), ([], [])))))))))

/-- **Slot.** Every `some s` support point of the lifted `finishStartSlotE` has `GsShp` ghosts and
carries the guard hit's header. -/
theorem finishStartSlot_sem [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {epMax : ℕ}
    (hep144 : epMax ≤ 2 ^ 144)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (guardHitE : Expr EO Γ (.prod (sidT S)
      (.prod hdrT (.prod bundleT (.prod (FinT S.N_id) (FinT S.N_recv))))))
    (argsE : Expr EO Γ (.prod keyIndRT (.prod keyIndRT (.prod BV256 (.opt .bool)))))
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (liftE2EExpr (Pt := Pt) guardHitE) = true) :
    (KS hWin) P (liftE2EExpr (Pt := Pt) (finishStartSlotE guardHitE argsE))
      (fun ρ y => ∀ s, y = some s →
        (∀ gs ∈ s.1.2.2.2.2.2, GsShp (ℓ := ℓ) (Pt := Pt) epMax gs) ∧
        s.1.2.1 = ((liftE2EExpr (Pt := Pt) guardHitE).eval ρ).2.1) := by
  refine HaltedKindKSuppExpr.KESuppNF.letE
    (Ra := by exact fun ρ p => p.1 = (liftE2EExpr (Pt := Pt) guardHitE).eval ρ)
    (HaltedKindKSuppCong.KESuppNF.pair
      (Ra := fun ρ g => g = (liftE2EExpr (Pt := Pt) guardHitE).eval ρ) (Rb := fun _ _ => True)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree hq fun _ _ => rfl) (kET hWin _)
      fun _ _ _ _ h _ => h) ?_
  refine HaltedKindKSuppCong.KESuppNF.caseOpt (Re := fun _ _ => True) (kET hWin _)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ s hs => by cases hs) ?_
  refine HaltedKindKSuppCong.KESuppNF.caseOpt (Re := fun _ _ => True) (kET hWin _)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ s hs => by cases hs) ?_
  refine HaltedKindKSuppExpr.KESuppNF.letE (Ra := fun _ _ => True) (kET hWin _) ?_
  refine HaltedKindKSuppExpr.KESuppNF.some ?_
  refine HaltedKindKSupp.KESuppNF.conseq (R := by exact fun ρ x =>
      (∀ gs ∈ x.1.2.2.2.2.2, GsShp (ℓ := ℓ) (Pt := Pt) epMax gs) ∧
        x.1.2.1 = (envHd (envTl (envTl (envTl ρ)))).1.2.1) ?_ (fun _ h => h) ?_
  · refine HaltedKindKSuppCong.KESuppNF.pair (Rb := fun _ _ => True)
      (Ra := by exact fun ρ a => (∀ gs ∈ a.2.2.2.2.2, GsShp (ℓ := ℓ) (Pt := Pt) epMax gs) ∧
        a.2.1 = (envHd (envTl (envTl (envTl ρ)))).1.2.1) ?_ (kET hWin _)
      (fun _ _ _ _ h _ => by exact h)
    refine HaltedKindKSuppCong.KESuppNF.pair (Ra := fun _ _ => True)
      (Rb := by exact fun ρ z => (∀ gs ∈ z.2.2.2.2, GsShp (ℓ := ℓ) (Pt := Pt) epMax gs) ∧
        z.1 = (envHd (envTl (envTl (envTl ρ)))).1.2.1) (kET hWin _) ?_
      (fun _ _ _ _ _ h => by exact h)
    refine HaltedKindKSuppCong.KESuppNF.pair
      (Ra := by exact fun ρ h => h = (envHd (envTl (envTl (envTl ρ)))).1.2.1)
      (Rb := by exact fun ρ z => ∀ gs ∈ z.2.2.2, GsShp (ℓ := ℓ) (Pt := Pt) epMax gs) ?_ ?_
      (fun _ _ _ _ h1 h2 => by exact ⟨h2, h1⟩)
    · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl ?_
      intro ρ _
      match ρ with
      | .cons _ (.cons _ (.cons _ (.cons _ _))) => rfl
    refine HaltedKindKSuppCong.KESuppNF.pair (Ra := fun _ _ => True)
      (Rb := by exact fun ρ z => ∀ gs ∈ z.2.2, GsShp (ℓ := ℓ) (Pt := Pt) epMax gs) (kET hWin _) ?_
      (fun _ _ _ _ _ h => by exact h)
    refine HaltedKindKSuppCong.KESuppNF.pair (Ra := fun _ _ => True)
      (Rb := by exact fun ρ z => ∀ gs ∈ z.2, GsShp (ℓ := ℓ) (Pt := Pt) epMax gs) (kET hWin _) ?_
      (fun _ _ _ _ _ h => by exact h)
    refine HaltedKindKSuppCong.KESuppNF.pair (Ra := fun _ _ => True)
      (Rb := by exact fun ρ o => ∀ gs ∈ o, GsShp (ℓ := ℓ) (Pt := Pt) epMax gs) (kET hWin _) ?_
      (fun _ _ _ _ _ h => by exact h)
    refine HaltedKindKSuppCong.KESuppNF.caseOpt (Re := fun _ _ => True) (kET hWin _)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ gs hgs => by cases hgs) ?_
    refine HaltedKindKSuppExpr.KESuppNF.some ?_
    refine HaltedKindKSupp.KESuppNF.conseq (HaltedKindKSupp.KESuppNF.and
      (initFixedSpkGs_sem (S := S) (MP := MP) (cap := cap) (Γ := _ :: _ :: _ :: _ :: _ :: Γ)
        hWin hep144 _ _)
      (initFixedSpkGs_sem (S := S) (MP := MP) (cap := cap) (Γ := _ :: _ :: _ :: _ :: _ :: Γ)
        hWin (Nat.zero_le _) _ _)) (fun _ h => h) ?_
    rintro ρ x _ ⟨⟨h1, h2, ht⟩, ⟨h3, h4, _⟩⟩ gs hgs
    cases hgs
    exact ⟨h1, h2, h3, h4, ht⟩
  · intro ρ x hP hx s hs
    cases hs
    match ρ, hP with
    | .cons _ (.cons _ (.cons _ (.cons p _))), ⟨⟨⟨⟨_, hRa⟩, _⟩, _⟩, _⟩ =>
      exact ⟨hx.1, hx.2.trans (congrArg (fun g => g.2.1) hRa)⟩

/-! ## Guard hit, lifted -/

/-- Type-cast inverse of `liftVal`. -/
private def unliftVal {t : Ty (e2eSig ℓ)} (y : (liftTy (Pt := Pt) t).denote) : t.denote :=
  cast (liftTy_denote_eq t) y

omit [BitCodec Pt] in
private theorem liftVal_unliftVal {t : Ty (e2eSig ℓ)} (y : (liftTy (Pt := Pt) t).denote) :
    liftVal (Pt := Pt) (unliftVal y) = y :=
  eq_of_heq ((liftVal_heq (unliftVal y)).trans (cast_heq (liftTy_denote_eq t) y))

/-- Type-cast inverse of `liftEnv`. -/
private def unliftEnv : {Γ : List (Ty (e2eSig ℓ))} → Env (liftCtx (Pt := Pt) Γ) → Env Γ
  | [], _ => .nil
  | _ :: _, ρ => .cons (unliftVal (envHd ρ)) (unliftEnv (envTl ρ))

omit [BitCodec Pt] in
private theorem liftEnv_unliftEnv : {Γ : List (Ty (e2eSig ℓ))} →
    (ρ : Env (liftCtx (Pt := Pt) Γ)) → liftEnv (unliftEnv ρ) = ρ
  | [], .nil => rfl
  | _ :: _, .cons x ρ => by
    show Env.cons (liftVal (unliftVal x)) (liftEnv (unliftEnv ρ)) = .cons x ρ
    rw [liftVal_unliftVal, liftEnv_unliftEnv ρ]

omit [BitCodec Pt] in
/-- **Guard hit membership, lifted.** -/
theorem bhE2EGuardE_hit_mem_lift (qStart nPrins nBundles nOpks nSends : ℕ)
    {Γ : List (Ty (e2eSig ℓ))} (σE : Expr EO Γ (e2eDrvStateTy S ℓ)) (sidE : Expr EO Γ (sidT S))
    (ρ0 : Env Γ) {hit}
    (h : (liftE2EExpr (Pt := Pt) (bhE2EGuardE qStart nPrins nBundles nOpks nSends σE sidE)).eval
      (liftEnv ρ0) = some hit) :
    ∃ e ∈ ((liftE2EExpr (Pt := Pt) σE).eval (liftEnv ρ0)).1.2.2.2, hit.1 = e.2.2 := by
  rw [liftE2EExpr_eval] at h ⊢
  generalize hg : (bhE2EGuardE qStart nPrins nBundles nOpks nSends σE sidE).eval ρ0 = g at h
  cases g with
  | none => cases h
  | some hit0 =>
    obtain ⟨e, he, hek⟩ :=
      HaltedKindFinishStartGuard.bhE2EGuardE_hit_mem qStart nPrins nBundles nOpks nSends σE sidE
        ρ0 hg
    generalize σE.eval ρ0 = σ at he ⊢
    cases h
    obtain ⟨⟨b1, b2, b3, sends⟩, rest⟩ := σ
    obtain ⟨h1, hr⟩ := hit0
    obtain ⟨e1, e2, e3⟩ := e
    refine ⟨liftVal (Pt := Pt) (e1, e2, e3), ?_, ?_⟩
    · exact List.mem_map_of_mem he
    · exact congrArg (liftVal (Pt := Pt)) hek

/-! ## Main theorems -/

/-- Strengthened output-driver form (`Shp`): additionally the new entry's header is a `sends`
header of the input driver, and its ghosts are `GhostSnapWFW 0` with the `initFixedSpkGsE` tail. -/
@[expose] def FinishSpkBodyPostShp (S : Setup) (ℓ : ℕ) (Pt : Type) (epMax nI : ℕ)
    (d d' : (drvTy S ℓ Pt).denote) : Prop :=
  d' = d ∨
    ∃ (x : (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eModelInstTy S ℓ)).denote)
      (mt : (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eInstMetaTy S ℓ)).denote),
      d' = (d.1, (d.2.1, (d.2.2.1, (List.take (nI + 1) (d.2.2.2.1 ++ [x]),
        (List.take (nI + 1) (d.2.2.2.2.1 ++ [mt]), d.2.2.2.2.2))))) ∧
      (∀ gs ∈ x.2.2.2.2.2, GhostSnapWFW epMax gs.1.1 ∧ GhostSnapWFW epMax gs.1.2) ∧
      (∃ e ∈ d.1.2.2.2, x.2.1 = e.2.2) ∧
      (∀ gs ∈ x.2.2.2.2.2, GhostSnapWFW 0 gs.1.1 ∧ GhostSnapWFW 0 gs.1.2 ∧
        gs.2.2 = (false, ((0, 0), ((0, 0), (none, ([], ([], ([],
          ((fun _ => 0, fun _ => 0), ([], []))))))))))

/-- `FinishSpkBodySemNF` with the strengthened `FinishSpkBodyPostShp` post. -/
@[expose] def FinishSpkBodySemShpNF (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    [Zero Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) (cap epMax : ℕ)
    (bOn : QueryBudget) (qStart : ℕ) : Prop :=
  KESuppNF S ℓ MP w hw (compKindAnsPred S ℓ Pt MP w hw cap)
    (Γ := [liftTy (Pt := Pt) (spkBodyArgTy S ℓ)]) (fun _ => True)
    (liftE2EExpr (Pt := Pt)
      (finishSpkWithPqrClampedBodyE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) bOn qStart))
    (fun ρ y => FinishSpkBodyPostShp S ℓ Pt epMax (min qStart (min bOn.q_total S.N_send_tot))
      (envHd ρ).2.1 y.1.2)

/-- **Guard step.** Every `some hit` support point of the lifted `bhE2EGuardE` carries the
header of a `sends` entry of the lifted driver. -/
theorem bhE2EGuardE_sem [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w)
    (qS nP nB nO nS : ℕ) {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (σE : Expr EO Γ (e2eDrvStateTy S ℓ)) (sidE : Expr EO Γ (sidT S))
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP)
      (liftE2EExpr (Pt := Pt) (bhE2EGuardE qS nP nB nO nS σE sidE)) = true) :
    (KS hWin) P (liftE2EExpr (Pt := Pt) (bhE2EGuardE qS nP nB nO nS σE sidE))
      (fun ρ o => ∀ hit, o = some hit →
        ∃ e ∈ ((liftE2EExpr (Pt := Pt) σE).eval ρ).1.2.2.2, hit.1 = e.2.2) := by
  refine HaltedKindKSuppExpr.KESuppNF.of_qFree hq ?_
  intro ρ _ hit h
  rw [← liftEnv_unliftEnv ρ] at h ⊢
  exact bhE2EGuardE_hit_mem_lift _ _ _ _ _ _ _ _ h

/-- **finishStart generator.** Every support point of the lifted `finishStartSpkGenE` leaves the
driver unchanged or performs the `FinishSpkBodyPostShp` snoc. -/
theorem finishStartSpkGen_sem [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {epMax : ℕ}
    (hep144 : epMax ≤ 2 ^ 144) (qS nP nB nO nS : ℕ)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (bModeE : Expr EO Γ (.opt .bool)) (σE : Expr EO Γ (e2eDrvStateTy S ℓ))
    (argsE : Expr EO Γ (.prod (sidT S) (.prod keyIndRT (.prod keyIndRT BV256))))
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP)
      (liftE2EExpr (Pt := Pt) (Expr.pair (Expr.pair bModeE σE) argsE)) = true) :
    (KS hWin) P (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.finishStartSpkGenE qS nP nB nO nS
          bModeE σE argsE))
      (fun ρ y => FinishSpkBodyPostShp S ℓ Pt epMax qS ((liftE2EExpr (Pt := Pt) σE).eval ρ)
        y.2) := by
  refine HaltedKindKSuppExpr.KESuppNF.letE (Ra := by exact (fun ρ p =>
      p = (liftE2EExpr (Pt := Pt) (Expr.pair (Expr.pair bModeE σE) argsE)).eval ρ))
    (HaltedKindKSuppExpr.KESuppNF.of_qFree hq fun _ _ => rfl) ?_
  refine HaltedKindKSuppCong.KESuppNF.caseOpt
    (bhE2EGuardE_sem (S := S) (MP := MP) (cap := cap) (Γ := _ :: Γ) hWin _ _ _ _ _ _ _ rfl) ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl ?_
    intro ρ hP
    match ρ, hP with
    | .cons p ρ', ⟨⟨_, hRa⟩, _⟩ =>
      change p = (liftE2EExpr (Pt := Pt) (Expr.pair (Expr.pair bModeE σE) argsE)).eval ρ' at hRa
      subst hRa
      exact Or.inl rfl
  refine HaltedKindKSuppCong.KESuppNF.caseOpt
    (finishStartSlot_sem (S := S) (MP := MP) (cap := cap) (Γ := _ :: _ :: Γ) hWin hep144 _ _ rfl)
    ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl ?_
    intro ρ hP
    match ρ, hP with
    | .cons g (.cons p ρ'), ⟨⟨⟨_, hRa⟩, _⟩, _⟩ =>
      change p = (liftE2EExpr (Pt := Pt) (Expr.pair (Expr.pair bModeE σE) argsE)).eval ρ' at hRa
      subst hRa
      exact Or.inl rfl
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl ?_
    intro ρ hP
    match ρ, hP with
    | .cons s (.cons g (.cons p ρ')), ⟨⟨⟨_, hRa⟩, hRe⟩, hsl⟩ =>
      change p = (liftE2EExpr (Pt := Pt) (Expr.pair (Expr.pair bModeE σE) argsE)).eval ρ' at hRa
      subst hRa
      obtain ⟨hgs, hhdr⟩ := hsl s rfl
      obtain ⟨e, he, hek⟩ := hRe g rfl
      exact Or.inr ⟨s.1, s.2, rfl, fun gs hg => ⟨(hgs gs hg).1, (hgs gs hg).2.1⟩,
        ⟨e, he, hhdr.trans hek⟩, fun gs hg => ⟨(hgs gs hg).2.2.1, (hgs gs hg).2.2.2.1,
          (hgs gs hg).2.2.2.2⟩⟩

/-- **`finishSpkBodyShp_sem`** (`FinishSpkBodySemShpNF`). -/
theorem finishSpkBodyShp_sem [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {epMax : ℕ}
    (hep144 : epMax ≤ 2 ^ 144) (bOn : QueryBudget) (qStart : ℕ) :
    FinishSpkBodySemShpNF S ℓ Pt MP w (hwPos hWin) cap epMax bOn qStart := by
  unfold FinishSpkBodySemShpNF finishSpkWithPqrClampedBodyE
  refine HaltedKindKSuppCong.KESuppNF.pair (Rb := fun _ _ => True)
    (finishStartSpkGen_sem (S := S) (MP := MP) (cap := cap) (Γ := [_]) hWin hep144 _ _ _ _ _
      _ _ _ rfl) (kET hWin _) ?_
  intro ρ x _ _ hx _
  match ρ with
  | .cons a .nil => exact hx

/-- **`finishSpkBody_sem`** (`FinishSpkBodySemNF`, consumed by `finishStart_sem`). -/
theorem finishSpkBody_sem [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {epMax : ℕ}
    (hep144 : epMax ≤ 2 ^ 144) (bOn : QueryBudget) (qStart : ℕ) :
    HaltedKindFinishStartBodyStmt.FinishSpkBodySemNF S ℓ Pt MP w (hwPos hWin) cap epMax bOn
      qStart :=
  HaltedKindKSupp.KESuppNF.conseq (finishSpkBodyShp_sem hWin hep144 bOn qStart) (fun _ h => h)
    fun _ _ _ h => by
      rcases h with h | ⟨x, mt, hd, hg, _, _⟩
      · exact Or.inl h
      · exact Or.inr ⟨x, mt, hd, hg⟩

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartBody
