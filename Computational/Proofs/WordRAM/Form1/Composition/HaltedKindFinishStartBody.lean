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

/-! # `finishSpkBody_sem`: the lifted finishStart body walk (`HaltedKindFinishStartBody`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartBody

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (QueryBudget Setup keyIndSpec)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open CryptoVerification.E2E.Costed (e2eSig e2eOps E2ECryptoOp IdKey BV256 sidT hdrT bundleT
  FinT keyIndRT)
open _root_.ReductionDsl (Env Expr Ty atomicE2EOps atomicSig)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVal
  liftVal_heq liftTy_denote_eq liftEnv)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (liftE2EExpr liftE2EExpr_eval drvTy
  spkBodyArgTy finishSpkWithPqrClampedBodyE)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2eCryptoOp)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext v eLet eCaseOpt eFind eAny)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (initFixedSpkBobE initFixedSpkAliceE
  initFixedSpkGsE finishStartSlotE bhE2EGuardE drvBase drvInsts drvInstMeta
  drvSetInstsAndMetaE listSnocE mbSends)
open Computational.Proofs.E2E.Dsl.M3Interfaces (e2eDrvStateTy)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KESuppNF KESuppNF.and
  KESuppNF.conseq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppAns (KESuppNF.tabledOp_ans)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong (KESuppNF.caseOpt
  KESuppNF.pair)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr (KESuppNF.letE
  KESuppNF.of_qFree KESuppNF.some)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrSem (bytes_len_le_of_sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartSem
  (initFixedSpkAlice_wfW initFixedSpkBob_wfW)

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {w cap : ℕ}

local notation "EO" => e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

local notation "KS" hWin => KESuppNF S ℓ MP w (hwPos hWin)
  (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)

private theorem kET (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t) :
    (KS hWin) P e (fun _ _ => True) := fun _ _ _ _ => trivial

private theorem kPairR (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop} {R : Env Γ → b.denote → Prop}
    (ea : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ a)
    {eb : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ b}
    (hb : (KS hWin) P eb R) : (KS hWin) P (.pair ea eb) (fun ρ y => R ρ y.2) :=
  KESuppNF.pair (Ra := fun _ _ => True) (kET hWin ea) hb fun _ _ _ _ _ h => h

private theorem kPairL (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop} {R : Env Γ → a.denote → Prop}
    {ea : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ a}
    (eb : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ b)
    (ha : (KS hWin) P ea R) : (KS hWin) P (.pair ea eb) (fun ρ y => R ρ y.1) :=
  KESuppNF.pair (Rb := fun _ _ => True) ha (kET hWin eb) fun _ _ _ _ h _ => h

private theorem spqrV1Init_len [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (a : Expr EO Γ (E2ECryptoOp.dom ℓ .spqrV1InitOp)) :
    (KS hWin) P (liftE2EExpr (Pt := Pt) (e2eCryptoOp .spqrV1InitOp a))
      (fun _ y => y.length ≤ 352000) :=
  KESuppNF.tabledOp_ans hWin (Sum.inr (Sum.inr (Sum.inr (Sum.inl .spqrV1InitOp)))) rfl _
    (by trivial) (kET hWin _) fun _ _ _ _ y hy => by
      have h : 9 * y.length + 1 ≤ 2 ^ 16 := bytes_len_le_of_sat (ℓ := ℓ) (Pt := Pt) y (hy rfl).2
      exact (show y.length ≤ 352000 by omega)

private theorem initFixedSpkBob_sem [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {epMax : ℕ}
    (hep144 : epMax ≤ 2 ^ 144) {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (idsE : Expr EO Γ (.prod IdKey IdKey))
    (keysE : Expr EO Γ (.prod BV256 (.prod (.prod BV256 BV256) BV256))) :
    (KS hWin) P (liftE2EExpr (Pt := Pt) (initFixedSpkBobE idsE keysE))
      (fun _ g => GhostSnapWFW epMax g) := by
  refine KESuppNF.letE (Ra := fun _ _ => True) (kET hWin _) ?_
  refine KESuppNF.letE (Ra := fun _ _ => True) (kET hWin _) ?_
  refine KESuppNF.letE (Ra := fun _ (pq : List (BitVec 8)) => pq.length ≤ 352000)
    (spqrV1Init_len (S := S) (MP := MP) (cap := cap) (Γ := _ :: _ :: Γ) hWin _) ?_
  exact KESuppNF.of_qFree rfl fun
    | .cons _ (.cons _ (.cons _ _)), ⟨_, hpq⟩ => initFixedSpkBob_wfW hep144 _ _ _ _ _ _ _ _ _ hpq

private theorem initFixedSpkAlice_sem [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {epMax : ℕ}
    (hep144 : epMax ≤ 2 ^ 144) {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (idsE : Expr EO Γ (.prod IdKey IdKey))
    (keysE : Expr EO Γ (.prod BV256 (.prod (.prod BV256 BV256) (.prod BV256 BV256)))) :
    (KS hWin) P (liftE2EExpr (Pt := Pt) (initFixedSpkAliceE idsE keysE))
      (fun _ g => GhostSnapWFW epMax g) := by
  refine KESuppNF.letE (Ra := fun _ _ => True) (kET hWin _) ?_
  refine KESuppNF.letE (Ra := by exact fun _ mid => List.length mid.2.2 ≤ 352000)
    (kPairR hWin _ (kPairR hWin _ (spqrV1Init_len (S := S) (MP := MP) (cap := cap) (Γ := _ :: Γ) hWin _))) ?_
  exact KESuppNF.caseOpt (Re := fun _ _ => True) (kET hWin _)
    (KESuppNF.of_qFree rfl fun
      | .cons _ (.cons _ _), ⟨⟨_, hpq⟩, _⟩ => initFixedSpkAlice_wfW hep144 _ _ _ _ _ _ _ _ _ _ _ hpq)
    (KESuppNF.of_qFree rfl fun
      | .cons _ (.cons _ (.cons _ _)), ⟨⟨_, hpq⟩, _⟩ =>
        initFixedSpkAlice_wfW hep144 _ _ _ _ _ _ _ _ _ _ _ hpq)

private theorem initFixedSpkGs_sem [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {epMax : ℕ}
    (hep144 : epMax ≤ 2 ^ 144) {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (idsE : Expr EO Γ (.prod IdKey IdKey))
    (argE : Expr EO Γ (.prod BV256 (.prod (.prod (.prod BV256 BV256) (.prod BV256 BV256)) .bool))) :
    (KS hWin) P (liftE2EExpr (Pt := Pt) (initFixedSpkGsE idsE argE))
      (fun _ gs => GhostSnapWFW epMax gs.1.1 ∧ GhostSnapWFW epMax gs.1.2 ∧
        gs.2.2 = (false, ((0, 0), ((0, 0), (none, ([], ([], ([],
          ((fun _ => 0, fun _ => 0), ([], [])))))))))) := by
  refine KESuppNF.letE (Ra := fun _ _ => True) (kET hWin _) ?_
  exact KESuppNF.pair
    (Ra := by exact fun _ y => GhostSnapWFW epMax y.1 ∧ GhostSnapWFW epMax y.2)
    (Rb := by exact fun _ y => y.2 = (false, ((0, 0), ((0, 0), (none, ([], ([], ([],
      ((fun _ => 0, fun _ => 0), ([], []))))))))))
    (KESuppNF.pair
      (initFixedSpkAlice_sem (S := S) (MP := MP) (cap := cap) (Γ := _ :: Γ) hWin hep144 _ _)
      (initFixedSpkBob_sem (S := S) (MP := MP) (cap := cap) (Γ := _ :: Γ) hWin hep144 _ _)
      fun _ _ _ _ ha hb => by exact ⟨ha, hb⟩)
    (KESuppNF.of_qFree rfl fun _ _ => rfl)
    fun _ _ _ _ ha hb => by exact ⟨ha.1, ha.2, hb⟩

private def GsShp (epMax : ℕ)
    (gs : (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.M2Interfaces.e2eGsTy ℓ)).denote) : Prop :=
  GhostSnapWFW epMax gs.1.1 ∧ GhostSnapWFW epMax gs.1.2 ∧ GhostSnapWFW 0 gs.1.1 ∧
    GhostSnapWFW 0 gs.1.2 ∧
    gs.2.2 = (false, ((0, 0), ((0, 0), (none, ([], ([], ([],
      ((fun _ => 0, fun _ => 0), ([], [])))))))))

private theorem finishStartSlot_sem [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {epMax : ℕ}
    (hep144 : epMax ≤ 2 ^ 144) {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (guardHitE : Expr EO Γ (.prod (sidT S)
      (.prod hdrT (.prod bundleT (.prod (FinT S.N_id) (FinT S.N_recv))))))
    (argsE : Expr EO Γ (.prod keyIndRT (.prod keyIndRT (.prod BV256 (.opt .bool)))))
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (liftE2EExpr (Pt := Pt) guardHitE) = true) :
    (KS hWin) P (liftE2EExpr (Pt := Pt) (finishStartSlotE guardHitE argsE))
      (fun ρ y => ∀ s, y = some s →
        (∀ gs ∈ s.1.2.2.2.2.2, GsShp (ℓ := ℓ) (Pt := Pt) epMax gs) ∧
        s.1.2.1 = ((liftE2EExpr (Pt := Pt) guardHitE).eval ρ).2.1) := by
  refine KESuppNF.letE (Ra := by exact fun ρ p => p.1 = (liftE2EExpr (Pt := Pt) guardHitE).eval ρ)
    (kPairL hWin _ (KESuppNF.of_qFree (R := fun ρ y => y = (liftE2EExpr (Pt := Pt) guardHitE).eval ρ)
      hq fun _ _ => rfl)) ?_
  refine KESuppNF.caseOpt (Re := fun _ _ => True) (kET hWin _)
    (KESuppNF.of_qFree rfl fun _ _ _ hs => nomatch hs) ?_
  refine KESuppNF.caseOpt (Re := fun _ _ => True) (kET hWin _)
    (KESuppNF.of_qFree rfl fun _ _ _ hs => nomatch hs) ?_
  refine KESuppNF.letE (Ra := fun _ _ => True) (kET hWin _) ?_
  refine KESuppNF.some ?_
  refine KESuppNF.conseq (R := by exact fun ρ x =>
      (∀ gs ∈ x.1.2.2.2.2.2, GsShp (ℓ := ℓ) (Pt := Pt) epMax gs) ∧
        x.1.2.1 = (envHd (envTl (envTl (envTl ρ)))).1.2.1) ?_ (fun _ h => h) ?_
  · refine KESuppNF.pair (Rb := fun _ _ => True)
      (Ra := by exact fun ρ a => (∀ gs ∈ a.2.2.2.2.2, GsShp (ℓ := ℓ) (Pt := Pt) epMax gs) ∧
        a.2.1 = (envHd (envTl (envTl (envTl ρ)))).1.2.1) ?_ (kET hWin _) (fun _ _ _ _ h _ => by exact h)
    refine KESuppNF.pair (Ra := fun _ _ => True)
      (Rb := by exact fun ρ z => (∀ gs ∈ z.2.2.2.2, GsShp (ℓ := ℓ) (Pt := Pt) epMax gs) ∧
        z.1 = (envHd (envTl (envTl (envTl ρ)))).1.2.1) (kET hWin _) ?_ (fun _ _ _ _ _ h => by exact h)
    refine KESuppNF.pair
      (Ra := by exact fun ρ h => h = (envHd (envTl (envTl (envTl ρ)))).1.2.1)
      (Rb := by exact fun ρ z => ∀ gs ∈ z.2.2.2, GsShp (ℓ := ℓ) (Pt := Pt) epMax gs) ?_ ?_
      (fun _ _ _ _ h1 h2 => by exact ⟨h2, h1⟩)
    · exact KESuppNF.of_qFree rfl fun | .cons _ (.cons _ (.cons _ (.cons _ _))), _ => rfl
    refine KESuppNF.pair (Ra := fun _ _ => True)
      (Rb := by exact fun _ z => ∀ gs ∈ z.2.2, GsShp (ℓ := ℓ) (Pt := Pt) epMax gs) (kET hWin _) ?_
      (fun _ _ _ _ _ h => by exact h)
    refine KESuppNF.pair (Ra := fun _ _ => True)
      (Rb := by exact fun _ z => ∀ gs ∈ z.2, GsShp (ℓ := ℓ) (Pt := Pt) epMax gs) (kET hWin _) ?_
      (fun _ _ _ _ _ h => by exact h)
    refine KESuppNF.pair (Ra := fun _ _ => True)
      (Rb := by exact fun _ o => ∀ gs ∈ o, GsShp (ℓ := ℓ) (Pt := Pt) epMax gs) (kET hWin _) ?_
      (fun _ _ _ _ _ h => by exact h)
    refine KESuppNF.caseOpt (Re := fun _ _ => True) (kET hWin _)
      (KESuppNF.of_qFree rfl fun _ _ _ hgs => nomatch hgs)
      (KESuppNF.some (KESuppNF.conseq (KESuppNF.and
        (initFixedSpkGs_sem (S := S) (MP := MP) (cap := cap) (Γ := _ :: _ :: _ :: _ :: _ :: Γ)
          hWin hep144 _ _)
        (initFixedSpkGs_sem (S := S) (MP := MP) (cap := cap) (Γ := _ :: _ :: _ :: _ :: _ :: Γ)
          hWin (Nat.zero_le _) _ _)) (fun _ h => h) ?_))
    rintro _ _ _ ⟨⟨h1, h2, ht⟩, ⟨h3, h4, _⟩⟩ _ hgs; cases hgs; exact ⟨h1, h2, h3, h4, ht⟩
  · intro ρ _ hP hx _ hs; cases hs
    match ρ, hP with
    | .cons _ (.cons _ (.cons _ (.cons _ _))), ⟨⟨⟨⟨_, hRa⟩, _⟩, _⟩, _⟩ =>
      exact ⟨hx.1, hx.2.trans (congrArg (fun g => g.2.1) hRa)⟩

private def unliftVal {t : Ty (e2eSig ℓ)} (y : (liftTy (Pt := Pt) t).denote) : t.denote :=
  cast (liftTy_denote_eq t) y

omit [BitCodec Pt] in
private theorem liftVal_unliftVal {t : Ty (e2eSig ℓ)} (y : (liftTy (Pt := Pt) t).denote) :
    liftVal (Pt := Pt) (unliftVal y) = y :=
  eq_of_heq ((liftVal_heq (unliftVal y)).trans (cast_heq (liftTy_denote_eq t) y))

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
private theorem bhE2EGuardE_hit_mem_lift (qStart nPrins nBundles nOpks nSends : ℕ)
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
    have ⟨e, he, hek⟩ : ∃ e ∈ (σE.eval ρ0).1.2.2.2, hit0.1 = e.2.2 := by
      simp only [bhE2EGuardE, eLet, eCaseOpt, eAny, eFind, drvInsts, drvBase, mbSends, v, Ext.wk,
        Expr.eval, Env.get] at hg
      split at hg; · cases hg
      split at hg; · cases hg
      rename_i sbh hfind
      refine ⟨sbh, List.mem_of_mem_take (List.mem_of_find?_eq_some hfind), ?_⟩
      split at hg; · cases hg
      split at hg; · cases hg
      split at hg; · cases hg; rfl
      · cases hg
    generalize σE.eval ρ0 = σ at he ⊢; cases h
    obtain ⟨⟨_, _, _, _⟩, _⟩ := σ; obtain ⟨_, _⟩ := hit0; obtain ⟨_, _, _⟩ := e
    exact ⟨liftVal (Pt := Pt) (_, _, _), List.mem_map_of_mem he, congrArg (liftVal (Pt := Pt)) hek⟩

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

private abbrev slotPairT (S : Setup) (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  .prod (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eModelInstTy S ℓ)
    (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eInstMetaTy S ℓ)

private abbrev guardHitT (S : Setup) (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  .prod hdrT (.prod bundleT (.prod (FinT S.N_id) (FinT S.N_recv)))

private abbrev spkGenArgT (S : Setup) (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  .prod (.prod (.opt .bool) (e2eDrvStateTy S ℓ))
    (.prod (sidT S) (.prod keyIndRT (.prod keyIndRT BV256)))

private theorem finishStartSpkGen_some [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {epMax : ℕ}
    (qS : ℕ) {Γ : List (Ty (e2eSig ℓ))} (σE : Expr EO Γ (e2eDrvStateTy S ℓ))
    {P3 : Env (liftCtx (Pt := Pt) (slotPairT S ℓ :: guardHitT S ℓ :: spkGenArgT S ℓ :: Γ)) → Prop}
    (h3 : ∀ s g p ρ', P3 (.cons s (.cons g (.cons p ρ'))) →
      p.1.2 = (liftE2EExpr (Pt := Pt) σE).eval ρ' ∧
      (∃ e ∈ p.1.2.1.2.2.2, g.1 = e.2.2) ∧
      ((∀ gs ∈ s.1.2.2.2.2.2, GsShp (ℓ := ℓ) (Pt := Pt) epMax gs) ∧ s.1.2.1 = g.1)) :
    (KS hWin) P3
      (liftE2EExpr (Pt := Pt)
        (Expr.pair (.some (.len (drvInsts (.snd (.fst .v2)))))
          (drvSetInstsAndMetaE (.snd (.fst .v2))
            (listSnocE qS (drvInsts (.snd (.fst .v2))) (.fst .v0))
            (listSnocE qS (drvInstMeta (.snd (.fst .v2))) (.snd .v0)))))
      (fun ρ y => FinishSpkBodyPostShp S ℓ Pt epMax qS
        ((liftE2EExpr (Pt := Pt) σE).eval (envTl (envTl (envTl ρ)))) y.2) :=
  KESuppNF.of_qFree rfl fun
    | .cons s (.cons g (.cons p ρ')), hP => by
      obtain ⟨hd, ⟨e, he, hek⟩, ⟨hgs, hhdr⟩⟩ := h3 s g p ρ' hP
      change FinishSpkBodyPostShp S ℓ Pt epMax qS ((liftE2EExpr (Pt := Pt) σE).eval ρ') _
      rw [← hd]
      exact Or.inr ⟨s.1, s.2, rfl, fun gs hg => ⟨(hgs gs hg).1, (hgs gs hg).2.1⟩,
        ⟨e, he, hhdr.trans hek⟩,
        fun gs hg => ⟨(hgs gs hg).2.2.1, (hgs gs hg).2.2.2.1, (hgs gs hg).2.2.2.2⟩⟩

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
  refine KESuppNF.letE (Ra := by exact (fun ρ p =>
      p = (liftE2EExpr (Pt := Pt) (Expr.pair (Expr.pair bModeE σE) argsE)).eval ρ))
    (KESuppNF.of_qFree hq fun _ _ => rfl) ?_
  refine KESuppNF.caseOpt
    (KESuppNF.of_qFree (e := liftE2EExpr (Pt := Pt) (bhE2EGuardE qS nP nB nO nS (.snd (.fst .v0)) (.fst (.snd .v0))))
      (R := fun ρ o => ∀ hit, o = some hit →
        ∃ e ∈ ((liftE2EExpr (Pt := Pt) (.snd (.fst .v0))).eval ρ).1.2.2.2, hit.1 = e.2.2)
      rfl fun ρ _ _ h => by
        rw [← liftEnv_unliftEnv ρ] at h ⊢; exact bhE2EGuardE_hit_mem_lift _ _ _ _ _ _ _ _ h)
    (KESuppNF.of_qFree rfl fun ρ hP => by
      match ρ, hP with
      | .cons p ρ', ⟨⟨_, hRa⟩, _⟩ =>
        change p = (liftE2EExpr (Pt := Pt) (Expr.pair (Expr.pair bModeE σE) argsE)).eval ρ' at hRa
        subst hRa; exact Or.inl rfl) ?_
  refine KESuppNF.caseOpt
    (finishStartSlot_sem (S := S) (MP := MP) (cap := cap) (Γ := _ :: _ :: Γ) hWin hep144 _ _ rfl)
    (KESuppNF.of_qFree rfl fun
      | .cons _ (.cons p ρ'), ⟨⟨⟨_, hRa⟩, _⟩, _⟩ => by
        change p = (liftE2EExpr (Pt := Pt) (Expr.pair (Expr.pair bModeE σE) argsE)).eval ρ' at hRa
        subst hRa; exact Or.inl rfl)
    (finishStartSpkGen_some (S := S) (MP := MP) (cap := cap) hWin qS σE
      fun s g p ρ' ⟨⟨⟨_, hRa⟩, hRe⟩, hsl⟩ => ⟨congrArg (fun x => x.1.2) hRa, hRe g rfl, hsl s rfl⟩)

theorem finishSpkBodyShp_sem [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {epMax : ℕ}
    (hep144 : epMax ≤ 2 ^ 144) (bOn : QueryBudget) (qStart : ℕ) :
    FinishSpkBodySemShpNF S ℓ Pt MP w (hwPos hWin) cap epMax bOn qStart := by
  unfold FinishSpkBodySemShpNF finishSpkWithPqrClampedBodyE
  exact KESuppNF.pair (Rb := fun _ _ => True)
    (finishStartSpkGen_sem (S := S) (MP := MP) (cap := cap) (Γ := [_]) hWin hep144 _ _ _ _ _ _ _ _ rfl)
    (kET hWin _) fun | .cons _ .nil, _, _, _, hx, _ => hx

theorem finishSpkBody_sem [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {epMax : ℕ}
    (hep144 : epMax ≤ 2 ^ 144) (bOn : QueryBudget) (qStart : ℕ) :
    HaltedKindFinishStartBodyStmt.FinishSpkBodySemNF S ℓ Pt MP w (hwPos hWin) cap epMax bOn qStart :=
  KESuppNF.conseq (finishSpkBodyShp_sem hWin hep144 bOn qStart) (fun _ h => h)
    fun _ _ _ h => h.imp id fun ⟨x, mt, hd, hg, _, _⟩ => ⟨x, mt, hd, hg⟩

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartBody
