/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KSuppNF`, `KESuppNF` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp
-- proof-setup: allow-public-import (`compKindAnsPred` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppAns
-- proof-setup: allow-public-import (`haltedDrRecvTailC` and its arms in exported statements)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps
-- proof-setup: allow-public-import (`GhostSnapWFW` in exported statements)
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib
-- proof-setup: allow-public-import (`DrReceiveSemNF` as a hypothesis of exported theorems)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppRen
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrSem
import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase
import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.ReductionDsl.OpQueryE2EBij

/-!
# Reach-arm semantic facts for the DR receive tail (`haltedDrRecvTailC`, P3b-3, `#66` Track B)

Proves `drCrArmReachNF`, `drIjArmReachNF`, and `drRecvTailReachNF` (combining deliver, inject, and
corr arms) from `DrReceiveSemNF` at `compKindAnsPred … cap`, plus `KESuppNF.caseSum`, `get_wk6Ren`,
`get_wk5Ren`, and `recv_reachNF`.

Untrusted, proofs only.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Setup keyIndSpec)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Ty Var atomicE2EOps atomicSig smRT GhostStT B
  e2eKeyIndTargetIface)
open WordRAM.Compile.Interface (AnsPred)
open WordRAM.Compile.CodeSizeDepth (ExprOps)
open WordRAM.Session.SpkSessOKLib (GhostSnapWFW)
open WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar renComp)
open E2E.Dsl.HaltedDrTrackerDsl (sessHTy kemOnDeliverPostAtomicE)
open E2E.Dsl.HaltedDrSessionSimRecvSteps (crCoreUnlifted dlCoreUnlifted dummyR1E dummyR2E
  dummyR3E dummySmQE e2eDlArgT e2eR1T e2eR2T e2eR3T e2eTTop gsAtomicTy haltedDrCrArmC
  haltedDrDlArmC haltedDrIjArmC haltedDrRecvTailC ijCoreUnlifted smRecvTailTy wk5Ren wk6Ren)
open E2E.Dsl.HaltedDrSessionLifter (liftE2ECoinComp liftE2EExpr)
open E2E.Dsl.DrSessionSim (drCrArmC drDlArmC drIjArmC drReceiveC drRecvOutT e2eGsTy)
open E2E.Dsl.DrSessionSimRecv (drReceiveC drRecvOutT)
open HaltedKindKSupp (CSuppNF CSuppNF.and CSuppNF.bind CSuppNF.caseOpt CSuppNF.caseSum
  CSuppNF.conseq CSuppNF.ret CSuppNF.wkUnder KESuppNF KESuppNF.and KESuppNF.conseq
  KESuppNF.tabledOp KESuppNF.true_post KSuppNF KSuppNF.and KSuppNF.bind KSuppNF.caseSum_pure
  KSuppNF.conseq KSuppNF.true_post env_eta_cons eval_v0_envHd kESuppNF_iff_cSuppNF)
open CompQuerySer (compKindAnsPred)
open Inst1 (compKindIface hwPos)
open HaltedKindSimExpr (ghostSnapWFW_mono)
open HaltedKindDrRecvSem (DrReceiveSemNF bLen drHooks drIe drOO env_get_succ env_get_zero
  keCaseOptT kePairAnd kePairL kePairR ksBindT ksCaseOptT ksIteT liftDrC qFree_lift_noOp)

/-! ## Invariant pieces -/

/-- Both party ghosts of an atomic game state are `GhostSnapWFW k`. -/
@[expose] def GsWFW {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (k : ℕ) (gs : (gsAtomicTy ℓ Pt).denote) :
    Prop :=
  GhostSnapWFW k gs.1.1 ∧ GhostSnapWFW k gs.1.2

/-- The tracker clause of `KindReachSem` for one session handle: raw V1 states `≤ 2 ^ 17` bytes on
both parties and honest-wire entries `≤ 2 ℓ + 130000` bytes. -/
@[expose] def ShTrackWF (ℓ : ℕ) {Pt : Type} (sh : (sessHTy ℓ Pt).denote) : Prop :=
  (sh.1.2.2.1.1.length ≤ 2 ^ 17 ∧ sh.1.2.2.1.2.length ≤ 2 ^ 17) ∧
    ∀ e ∈ sh.2, e.1.length ≤ 2 * ℓ + 130000

/-- Receive-tail answer semantics at ghost bound `k`: an accepted result has counter `t ≤ k + 1`
and index `i ≤ 2 ^ 32`, and a returned ghost (corr) is `GhostSnapWFW k`. -/
@[expose] def RecvAnsWF {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (k : ℕ)
    (a : (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt))).denote) : Prop :=
  (∀ t i mm, a.2.1 = some (.inr (t, (i, mm))) → t ≤ k + 1 ∧ i ≤ 2 ^ 32) ∧
    ∀ g, a.2.2 = some g → GhostSnapWFW k g

/-- Post of the receive tail (and of each arm). -/
@[expose] def RecvTailPost (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (k : ℕ)
    (y : (Ty.prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt)))
      (.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt))).denote) : Prop :=
  RecvAnsWF k y.1 ∧ GsWFW (k + 1) y.2.1 ∧ ShTrackWF ℓ y.2.2

/-- Both V1 braid states of a tracker are `≤ 2 ^ 17` bytes (the tracker half of `ShTrackWF`). -/
@[expose] def TrV1OK {ℓ : ℕ} {Pt : Type}
    (tr : (Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.kemTrackT ℓ Pt).denote) :
    Prop :=
  tr.2.2.1.1.length ≤ 2 ^ 17 ∧ tr.2.2.1.2.length ≤ 2 ^ 17

private theorem gsWFW_succ {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {k : ℕ} {gs : (gsAtomicTy ℓ Pt).denote}
    (h : GsWFW k gs) : GsWFW (k + 1) gs :=
  ⟨ghostSnapWFW_mono (Nat.le_succ k) h.1, ghostSnapWFW_mono (Nat.le_succ k) h.2⟩

private theorem recvAnsWF_none {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {k : ℕ} :
    RecvAnsWF (ℓ := ℓ) (Pt := Pt) k (none, (none, none)) :=
  ⟨(fun _ _ _ h => nomatch h), (fun _ h => nomatch h)⟩

private theorem recvAnsWF_rej {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {k : ℕ} :
    RecvAnsWF (ℓ := ℓ) (Pt := Pt) k (none, (some (.inl ()), none)) :=
  ⟨(fun _ _ _ h => by cases h), (fun _ h => nomatch h)⟩

private theorem recvAnsWF_acc {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {k t i : ℕ}
    {mm : Option (_root_.ReductionDsl.PlainT (ℓ := ℓ) (Pt := Pt)).denote}
    (ht : t ≤ k + 1) (hi : i ≤ 2 ^ 32) :
    RecvAnsWF (ℓ := ℓ) (Pt := Pt) k (none, (some (.inr (t, (i, mm))), none)) :=
  ⟨(fun _ _ _ h => by
      injection h with h1; injection h1 with h2
      rcases h2 with ⟨rfl, rfl, -⟩; exact ⟨ht, hi⟩),
    (fun _ h => nomatch h)⟩

private theorem recvAnsWF_corr {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {k : ℕ}
    {g : (GhostStT (ℓ := ℓ) (Pt := Pt)).denote} (hg : GhostSnapWFW k g) :
    RecvAnsWF (ℓ := ℓ) (Pt := Pt) k (none, (none, some g)) :=
  ⟨(fun _ _ _ h => nomatch h), (fun _ h => by cases h; exact hg)⟩

/-! ## Statements -/

section Stmts

variable (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
  (hWin : RAMWordWindow w) (cap : ℕ)

set_option hygiene false in
local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
set_option hygiene false in
local notation "KA" => compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap

/-- **Inject arm** Reach statement. -/
@[expose] def DrIjArmReachNF : Prop :=
  ∀ (k q qep : ℕ), k + 1 ≤ 2 ^ 144 →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (argE : Expr KO Γ (.prod .bool (B 32))),
    KESuppNF S ℓ MP w (hwPos hWin) KA P gsE (fun _ gs => GsWFW k gs) →
    KESuppNF S ℓ MP w (hwPos hWin) KA P shE (fun _ sh => ShTrackWF ℓ sh) →
    KSuppNF S ℓ MP w (hwPos hWin) KA P
      (haltedDrIjArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE argE)
      (fun _ y => RecvTailPost ℓ k y)

/-- **Corr arm** Reach statement. -/
@[expose] def DrCrArmReachNF : Prop :=
  ∀ (k q : ℕ), k + 1 ≤ 2 ^ 144 →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (argE : Expr KO Γ .bool),
    KESuppNF S ℓ MP w (hwPos hWin) KA P gsE (fun _ gs => GsWFW k gs) →
    KESuppNF S ℓ MP w (hwPos hWin) KA P shE (fun _ sh => ShTrackWF ℓ sh) →
    KSuppNF S ℓ MP w (hwPos hWin) KA P
      (haltedDrCrArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE shE argE)
      (fun _ y => RecvTailPost ℓ k y)

/-- **Receive tail** Reach statement (the recvTail obligation of the step skeleton). -/
@[expose] def DrRecvTailReachNF : Prop :=
  ∀ (k q qep : ℕ), k + 1 ≤ 2 ^ 144 →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (tailE : Expr KO Γ (smRecvTailTy ℓ Pt)),
    KESuppNF S ℓ MP w (hwPos hWin) KA P gsE (fun _ gs => GsWFW k gs) →
    KESuppNF S ℓ MP w (hwPos hWin) KA P shE (fun _ sh => ShTrackWF ℓ sh) →
    KSuppNF S ℓ MP w (hwPos hWin) KA P
      (haltedDrRecvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE tailE)
      (fun _ y => RecvTailPost ℓ k y)

end Stmts

/-! ## Renaming helpers & `KESuppNF.caseSum` -/

/-- Variable lookup through `wk6Ren` reads the six-entry prefix. -/
theorem get_wk6Ren {S₀ : _root_.ReductionDsl.Sig} {a b c d e f : Ty S₀} {Γ : List (Ty S₀)}
    (va : a.denote) (vb : b.denote) (vc : c.denote) (vd : d.denote) (ve : e.denote)
    (vf : f.denote) (ρ : Env Γ) :
    ∀ ⦃u⦄ (v : Var [a, b, c, d, e, f] u),
      (Env.cons va (.cons vb (.cons vc (.cons vd (.cons ve (.cons vf ρ)))))).get (wk6Ren v) =
        (Env.cons va (.cons vb (.cons vc (.cons vd (.cons ve (.cons vf .nil)))))).get v
  | _, .zero => rfl
  | _, .succ .zero => rfl
  | _, .succ (.succ .zero) => rfl
  | _, .succ (.succ (.succ .zero)) => rfl
  | _, .succ (.succ (.succ (.succ .zero))) => rfl
  | _, .succ (.succ (.succ (.succ (.succ .zero)))) => rfl

/-- Variable lookup through `wk5Ren` reads the five-entry prefix. -/
theorem get_wk5Ren {S₀ : _root_.ReductionDsl.Sig} {a b c d e : Ty S₀} {Γ : List (Ty S₀)}
    (va : a.denote) (vb : b.denote) (vc : c.denote) (vd : d.denote) (ve : e.denote) (ρ : Env Γ) :
    ∀ ⦃u⦄ (v : Var [a, b, c, d, e] u),
      (Env.cons va (.cons vb (.cons vc (.cons vd (.cons ve ρ))))).get (wk5Ren v) =
        (Env.cons va (.cons vb (.cons vc (.cons vd (.cons ve .nil))))).get v
  | _, .zero => rfl
  | _, .succ .zero => rfl
  | _, .succ (.succ .zero) => rfl
  | _, .succ (.succ (.succ .zero)) => rfl
  | _, .succ (.succ (.succ (.succ .zero))) => rfl

section Proofs

open _root_.CryptoGames.SM (otherE pGet pSet posTy)
open CryptoVerification.E2E.Costed (e2eSig)
open E2E.Dsl.DrSessionSimBookkeeping (e2eAcceptE e2eAfterCorrAllowedE e2eGsMk e2eGsSetWin e2eGsSt
  e2eGsTy e2eLeakE e2eRecPos e2eRecTy)
open Game.PromotedCostedReds.KemFailTrackDslBase (kemTrackT kemOnDeliverPostE stepKemFailDeliverE)
open ReductionDsl.OpQuery (qFree)
open ReductionDsl.OpQueryE2EBij (modelRawTbl)
open HaltedKindDrTrSem (bytes_len_le_of_sat v1_len_le_of_cap20)
open HaltedKindKSuppAns (KESuppNF.tabledOp_ans)
open HaltedKindKSuppCong (KESuppNF.caseOpt KESuppNF.pair KSuppNF.caseOpt KSuppNF.ret)
open HaltedKindKSuppExpr (KESuppNF.fst KESuppNF.letE KESuppNF.of_qFree KESuppNF.snd
  eval_mem_supp_of_qFree mem_supp_of_qFree)
open HaltedKindKSuppRen (KSuppNF.renComp)
open HaltedKindDrSimSOKD (lowerKindE_caseSum_nq)

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}
  {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

set_option hygiene false in
local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
set_option hygiene false in
local notation "KI" => e2eKeyIndTargetIface S ℓ Pt
set_option hygiene false in
local notation "KS" => KSuppNF S ℓ MP w hw A
set_option hygiene false in
local notation "KES" => KESuppNF S ℓ MP w hw A
set_option hygiene false in
local notation "AT" => Ty (atomicSig ℓ Pt)
set_option hygiene false in
local notation "SMR" => smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt))

private theorem gsWFW_accept {k q : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    (sE : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (pE : Expr (drOO ℓ MP) Γ .bool)
    (stE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.GhostStT)
    (posE : Expr (drOO ℓ MP) Γ posTy) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hs : GsWFW k ((liftE2EExpr (Pt := Pt) sE).eval ρ))
    (hst : GhostSnapWFW (k + 1) ((liftE2EExpr (Pt := Pt) stE).eval ρ)) :
    GsWFW (k + 1) ((liftE2EExpr (Pt := Pt) (e2eAcceptE q sE pE stE posE)).eval ρ) := by
  unfold e2eAcceptE
  dsimp only [e2eGsMk, e2eGsSt, pSet, liftE2EExpr, Expr.eval, Expr.v0, liftVar, env_get_zero, GsWFW]
  by_cases hp : (liftE2EExpr (Pt := Pt) pE).eval ρ = true <;> simp only [hp, ↓reduceIte]
  · exact ⟨ghostSnapWFW_mono (Nat.le_succ k) hs.1, hst⟩
  · exact ⟨hst, ghostSnapWFW_mono (Nat.le_succ k) hs.2⟩

private theorem gsWFW_setWin {k : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    (sE : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (wE : Expr (drOO ℓ MP) Γ .bool)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (hs : GsWFW k ((liftE2EExpr (Pt := Pt) sE).eval ρ)) :
    GsWFW (k + 1) ((liftE2EExpr (Pt := Pt) (e2eGsSetWin sE wE)).eval ρ) := by
  unfold e2eGsSetWin
  dsimp only [e2eGsMk, e2eGsSt, liftE2EExpr, Expr.eval, Expr.v0, liftVar, env_get_zero]
  exact gsWFW_succ hs

private theorem gsWFW_afterCorr {k : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    (sE : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (pE : Expr (drOO ℓ MP) Γ .bool)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (hs : GsWFW k ((liftE2EExpr (Pt := Pt) sE).eval ρ)) :
    GsWFW (k + 1) ((liftE2EExpr (Pt := Pt) (e2eAfterCorrAllowedE sE pE)).eval ρ) := by
  unfold e2eAfterCorrAllowedE e2eLeakE
  dsimp only [e2eGsMk, e2eGsSt, liftE2EExpr, Expr.eval, Expr.v0, Expr.v1, liftVar,
    env_get_zero, env_get_succ]
  exact gsWFW_succ hs

/-- **`caseSum`** at expression level (both `qFree` cases). -/
theorem KESuppNF.caseSum {Γ : List AT} {a b t : AT} {P : Env Γ → Prop}
    {ee : Expr KO Γ (.sum a b)} {el : Expr KO (a :: Γ) t} {er : Expr KO (b :: Γ) t}
    {Re : Env Γ → (Ty.sum a b).denote → Prop} {R : Env Γ → t.denote → Prop}
    (he : KES P ee Re)
    (hl : KES (fun ρ' => P (envTl ρ') ∧ Re (envTl ρ') (.inl (envHd ρ'))) el
      (fun ρ' y => R (envTl ρ') y))
    (hr : KES (fun ρ' => P (envTl ρ') ∧ Re (envTl ρ') (.inr (envHd ρ'))) er
      (fun ρ' y => R (envTl ρ') y)) : KES P (.caseSum ee el er) R := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.caseSum ee el er) = true
  · intro ρ hP y hy
    obtain ⟨hqel, hqr⟩ := Bool.and_eq_true_iff.1 hq
    obtain ⟨hqe, hql⟩ := Bool.and_eq_true_iff.1 hqel
    rw [mem_supp_of_qFree hq hy]
    have hRe := he ρ hP _ (eval_mem_supp_of_qFree hqe ρ)
    rcases hee : ee.eval ρ with x | x <;> rw [hee] at hRe
    · have hev : (Expr.caseSum ee el er).eval ρ = el.eval (.cons x ρ) := by simp only [Expr.eval, hee]
      rw [hev]; exact hl (.cons x ρ) ⟨hP, hRe⟩ _ (eval_mem_supp_of_qFree hql _)
    · have hev : (Expr.caseSum ee el er).eval ρ = er.eval (.cons x ρ) := by simp only [Expr.eval, hee]
      rw [hev]; exact hr (.cons x ρ) ⟨hP, hRe⟩ _ (eval_mem_supp_of_qFree hqr _)
  · refine kESuppNF_iff_cSuppNF.2 ?_
    rw [lowerKindE_caseSum_nq S ℓ MP w hw ee el er (Bool.eq_false_iff.2 hq)]
    refine CSuppNF.bind (kESuppNF_iff_cSuppNF.1 he) (CSuppNF.caseSum ?_ ?_)
    · exact (kESuppNF_iff_cSuppNF.1 hl).wkUnder.conseq
        (fun _ hp => ⟨hp.1.1, (eval_v0_envHd _ ▸ hp.2) ▸ hp.1.2⟩) fun _ _ _ h => h
    · exact (kESuppNF_iff_cSuppNF.1 hr).wkUnder.conseq
        (fun _ hp => ⟨hp.1.1, (eval_v0_envHd _ ▸ hp.2) ▸ hp.1.2⟩) fun _ _ _ h => h

theorem keCaseSumT {Γ : List AT} {a b t : AT} {P : Env Γ → Prop} {ee : Expr KO Γ (.sum a b)}
    {el : Expr KO (a :: Γ) t} {er : Expr KO (b :: Γ) t} {R : Env Γ → t.denote → Prop}
    (hl : KES (fun ρ' => P (envTl ρ')) el (fun ρ' y => R (envTl ρ') y))
    (hr : KES (fun ρ' => P (envTl ρ')) er (fun ρ' y => R (envTl ρ') y)) :
    KES P (.caseSum ee el er) R :=
  KESuppNF.caseSum (KESuppNF.true_post ee) (hl.conseq (fun _ h => h.1) fun _ _ _ h => h)
    (hr.conseq (fun _ h => h.1) fun _ _ _ h => h)

/-- Pointwise use of `DrReceiveSemNF`. -/
theorem recv_reachNF (hRecv : DrReceiveSemNF S ℓ Pt MP w hw A) {epMax : ℕ}
    (hep : epMax + 1 ≤ 2 ^ 144) {Γ : List (Ty (e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (e : Expr (drOO ℓ MP) Γ (.prod CryptoVerification.E2E.Costed.GhostStT
      (.prod (CryptoVerification.E2E.Costed.B 32) CryptoVerification.E2E.Costed.BV256)))
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (liftE2EExpr (Pt := Pt) e) = true)
    (hg : ∀ ρ, P ρ → GhostSnapWFW epMax ((liftE2EExpr (Pt := Pt) e).eval ρ).1) :
    KS P (liftDrC S ℓ MP (drReceiveC (drHooks ℓ MP) (drIe ℓ) e))
      (fun _ y => ∀ v, y = some v →
        GhostSnapWFW (epMax + 1) v.1 ∧ v.2.1 ≤ epMax + 1 ∧ v.2.2.1 ≤ 2 ^ 32) :=
  fun ρ0 hp => hRecv epMax (bLen ℓ Pt ((liftE2EExpr (Pt := Pt) e).eval ρ0).2.1) hep Γ
    (fun ρ => ρ = ρ0) e
    (KESuppNF.of_qFree hq fun ρ hρ => by subst hρ; exact ⟨hg ρ hp, le_rfl⟩) ρ0 rfl

/-! ## Shared dummy-frame transport and arm cores -/

theorem runCore6_ksupp {argT : Ty (e2eSig ℓ)} {Γ : List AT} {P : Env Γ → Prop}
    {Pgs : (gsAtomicTy ℓ Pt).denote → Prop} {R : (Ty.prod SMR (gsAtomicTy ℓ Pt)).denote → Prop}
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (argE : Expr KO Γ (liftTy (Pt := Pt) argT))
    (core : _root_.ReductionDsl.Comp KO KI
      (liftCtx (Pt := Pt) [argT, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ])
      (.prod SMR (gsAtomicTy ℓ Pt)))
    (hgs : KES P gsE (fun _ g => Pgs g))
    (hCore : KS (fun ρ6 : Env (liftCtx (Pt := Pt) [argT, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ,
          e2eTTop ℓ]) => Pgs (envHd (envTl (envTl (envTl (envTl ρ6))))).1) core (fun _ y => R y)) :
    KS P (.bind (.ret (.pair gsE argE)) (.bind (.ret (.pair (.fst .v0)
      (dummySmQE (ℓ := ℓ) (Pt := Pt))))
      (.bind (.ret .v0) (.bind (.ret (dummyR1E (ℓ := ℓ) (Pt := Pt)))
        (.bind (.ret (dummyR2E (ℓ := ℓ) (Pt := Pt)))
          (.bind (.ret (dummyR3E (ℓ := ℓ) (Pt := Pt)))
            (.bind (.ret (.snd .v5)) (renComp wk6Ren core)))))))) (fun _ y => R y) := by
  refine KSuppNF.bind (kePairL hgs) (KSuppNF.bind (kePairL (KESuppNF.of_qFree (R := fun _ g => Pgs g)
    rfl fun ρ h => by rw [env_eta_cons ρ]; exact h.2)) (KSuppNF.bind (KESuppNF.of_qFree
    (R := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => Pgs x.1) rfl fun ρ h => by
    rw [env_eta_cons ρ]; exact h.2) (ksBindT (ksBindT (ksBindT (ksBindT ?_))))))
  refine KSuppNF.renComp wk6Ren hCore fun ρ' h => by
    match ρ', h with
    | .cons b (.cons r3 (.cons r2 (.cons r1 (.cons a2 (.cons a1 ρRest))))), ⟨_, h3⟩ =>
      exact ⟨_, h3, get_wk6Ren b r3 r2 r1 a2 a1 ρRest, fun _ hy => hy⟩

theorem runCore5_ksupp {Γ : List AT} {P : Env Γ → Prop}
    {Pgs : (gsAtomicTy ℓ Pt).denote → Prop} {R : (Ty.prod SMR (gsAtomicTy ℓ Pt)).denote → Prop}
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (argE : Expr KO Γ (.prod .bool (B 32)))
    (core : _root_.ReductionDsl.Comp KO KI
      (liftCtx (Pt := Pt) [e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ])
      (.prod SMR (gsAtomicTy ℓ Pt)))
    (hgs : KES P gsE (fun _ g => Pgs g))
    (hCore : KS (fun ρ5 : Env (liftCtx (Pt := Pt) [e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ,
          e2eTTop ℓ]) => Pgs (envHd (envTl (envTl (envTl ρ5)))).1) core (fun _ y => R y)) :
    KS P (.bind (.ret (.pair gsE argE)) (.bind (.ret (.pair (.fst .v0)
      (dummySmQE (ℓ := ℓ) (Pt := Pt))))
      (.bind (.ret .v0) (.bind (.ret (dummyR1E (ℓ := ℓ) (Pt := Pt)))
        (.bind (.ret (dummyR2E (ℓ := ℓ) (Pt := Pt)))
          (.bind (.ret (.snd .v4)) (renComp wk5Ren core))))))) (fun _ y => R y) := by
  refine KSuppNF.bind (kePairL hgs) (KSuppNF.bind (kePairL (KESuppNF.of_qFree (R := fun _ g => Pgs g)
    rfl fun ρ h => by rw [env_eta_cons ρ]; exact h.2)) (KSuppNF.bind (KESuppNF.of_qFree
    (R := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => Pgs x.1) rfl fun ρ h => by
    rw [env_eta_cons ρ]; exact h.2) (ksBindT (ksBindT (ksBindT ?_)))))
  refine KSuppNF.renComp wk5Ren hCore fun ρ' h => by
    match ρ', h with
    | .cons d (.cons r2 (.cons r1 (.cons a2 (.cons a1 ρRest)))), ⟨_, h3⟩ =>
      exact ⟨_, h3, get_wk5Ren d r2 r1 a2 a1 ρRest, fun _ hy => hy⟩

private theorem arm6_reachNF {argT : Ty (e2eSig ℓ)} {k : ℕ} {Γ : List AT} {P : Env Γ → Prop}
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (argE : Expr KO Γ (liftTy (Pt := Pt) argT))
    (core : _root_.ReductionDsl.Comp KO KI
      (liftCtx (Pt := Pt) [argT, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ])
      (.prod SMR (gsAtomicTy ℓ Pt)))
    (hgs : KES P gsE (fun _ g => GsWFW k g)) (hsh : KES P shE (fun _ sh => ShTrackWF ℓ sh))
    (hCore : KS (fun ρ6 : Env (liftCtx (Pt := Pt) [argT, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ,
          e2eTTop ℓ]) => GsWFW k (envHd (envTl (envTl (envTl (envTl ρ6))))).1)
      core (fun _ y => RecvAnsWF k y.1 ∧ GsWFW (k + 1) y.2)) :
    KS P (.bind (.ret (.pair gsE (.pair shE argE)))
      (.bind (.bind (.ret (.pair (.fst .v0) (.snd (.snd .v0))))
        (.bind (.ret (.pair (.fst .v0) (dummySmQE (ℓ := ℓ) (Pt := Pt))))
          (.bind (.ret .v0) (.bind (.ret (dummyR1E (ℓ := ℓ) (Pt := Pt)))
            (.bind (.ret (dummyR2E (ℓ := ℓ) (Pt := Pt)))
              (.bind (.ret (dummyR3E (ℓ := ℓ) (Pt := Pt)))
                (.bind (.ret (.snd .v5)) (renComp wk6Ren core))))))))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.fst (.snd .v1)))))))
      (fun _ y => RecvTailPost ℓ k y) :=
  KSuppNF.bind (kePairAnd hgs (kePairL hsh))
    (KSuppNF.bind (runCore6_ksupp (argT := argT) _ _ _
        (KESuppNF.of_qFree rfl fun ρ h => by rw [env_eta_cons ρ]; exact h.2.1) hCore)
      (KESuppNF.of_qFree rfl fun ρ h => by
        match ρ, h with | .cons _ (.cons _ _), ⟨⟨_, hx⟩, hy⟩ => exact ⟨hy.1, hy.2, hx.2⟩))

private theorem crCore_reachNF (k q : ℕ) :
    KS (fun ρ6 : Env (liftCtx (Pt := Pt) [.bool, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) =>
        GsWFW k (envHd (envTl (envTl (envTl (envTl ρ6))))).1)
      (liftE2ECoinComp KI rfl (crCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q))
      (fun _ y => RecvAnsWF k y.1 ∧ GsWFW (k + 1) y.2) := by
  dsimp only [crCoreUnlifted, drCrArmC, liftE2ECoinComp]
  refine KSuppNF.bind (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) .bool).denote) => GsWFW k x.1)
    (KESuppNF.of_qFree rfl fun ρ h => by
      match ρ, h with | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))), h => exact h) ?_
  refine ksIteT (KESuppNF.of_qFree rfl fun ρ h => by
      match ρ, h with | .cons _ _, ⟨_, hx⟩ => exact ⟨recvAnsWF_none, gsWFW_succ hx⟩)
    (KESuppNF.of_qFree (qFree_lift_noOp _ rfl) fun ρ h => ?_)
  let Γc : List (Ty (e2eSig ℓ)) :=
    [.prod (e2eGsTy ℓ) .bool, .bool, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]
  have hgs : GsWFW k ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := Γc) (.fst .v0)).eval ρ) := by
    rw [env_eta_cons ρ]; exact h.2
  refine ⟨?_, gsWFW_afterCorr (MP := MP) (Γ := Γc) (.fst .v0) (.snd .v0) ρ hgs⟩
  rcases ρ with _ | ⟨⟨⟨⟨_, _⟩, _⟩, p⟩, _⟩
  cases p <;> [exact recvAnsWF_corr h.2.1; exact recvAnsWF_corr h.2.2]

/-- **Corr arm.** -/
theorem drCrArmReachNF {hWin : RAMWordWindow w} {cap : ℕ} :
    DrCrArmReachNF S ℓ Pt MP w hWin cap :=
  fun k q _ _ _ gsE shE argE hgs hsh =>
    arm6_reachNF (argT := .bool) gsE shE argE _ hgs hsh (crCore_reachNF k q)

private theorem ijCore_reachNF (hRecv : DrReceiveSemNF S ℓ Pt MP w hw A) (k q qep : ℕ)
    (hk : k + 1 ≤ 2 ^ 144) :
    KS (fun ρ6 : Env (liftCtx (Pt := Pt) [e2eDlArgT ℓ, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ,
          e2eTTop ℓ]) =>
        GsWFW k (envHd (envTl (envTl (envTl (envTl ρ6))))).1)
      (liftE2ECoinComp KI rfl (ijCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q qep))
      (fun _ y => RecvAnsWF k y.1 ∧ GsWFW (k + 1) y.2) := by
  dsimp only [ijCoreUnlifted, drIjArmC, liftE2ECoinComp]
  refine KSuppNF.bind (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (liftTy (Pt := Pt) (e2eDlArgT ℓ))).denote) =>
      GsWFW k x.1)
    (KESuppNF.of_qFree rfl fun ρ h => by
      match ρ, h with | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))), h => exact h) ?_
  refine ksIteT (KESuppNF.of_qFree rfl fun ρ h => by
      match ρ, h with | .cons _ _, ⟨_, hx⟩ => exact ⟨recvAnsWF_none, gsWFW_succ hx⟩) (ksBindT ?_)
  refine KSuppNF.bind (recv_reachNF hRecv hk
    (Γ := [CryptoVerification.E2E.Costed.BV256, .prod (e2eGsTy ℓ) (e2eDlArgT ℓ),
      e2eDlArgT ℓ, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) _ rfl fun ρ h => by
      match ρ, h with
      | .cons _ (.cons ⟨⟨⟨_, _⟩, _⟩, p, _⟩ _), ⟨_, hx⟩ =>
        cases p <;> [exact hx.1; exact hx.2]) ?_
  refine KSuppNF.caseOpt
    (Re := fun _ (o : Option ((GhostStT (ℓ := ℓ) (Pt := Pt)).denote × ℕ × ℕ ×
        (_root_.ReductionDsl.PlainT (ℓ := ℓ) (Pt := Pt)).denote)) =>
      ∀ v, o = some v → GhostSnapWFW (k + 1) v.1 ∧ v.2.1 ≤ k + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
    (KESuppNF.of_qFree rfl fun ρ h => by cases ρ; exact h.2)
    (KESuppNF.of_qFree rfl fun ρ h => by
      match ρ, h with
      | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨_, hx⟩, _⟩, _⟩ =>
        exact ⟨recvAnsWF_rej, gsWFW_succ hx⟩) ?_
  let Γi : List (Ty (e2eSig ℓ)) :=
    [.prod CryptoVerification.E2E.Costed.GhostStT
      (.prod .nat (.prod .nat CryptoVerification.E2E.Costed.PlainT)),
    drRecvOutT ℓ, CryptoVerification.E2E.Costed.BV256, .prod (e2eGsTy ℓ) (e2eDlArgT ℓ),
    e2eDlArgT ℓ, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]
  refine ksIteT (KESuppNF.of_qFree rfl fun ρ h => by
      match ρ, h with
      | .cons _ (.cons _ (.cons _ (.cons _ _))), ⟨⟨⟨_, hx⟩, _⟩, _⟩ =>
        exact ⟨recvAnsWF_rej, gsWFW_succ hx⟩)
    (ksIteT
      (KESuppNF.of_qFree (qFree_lift_noOp _ rfl) fun ρ h => by
        have hv := h.2 (envHd ρ) rfl
        have hgs : GsWFW k ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
            (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := Γi) (.fst .v3)).eval ρ) := by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact h.1.1.2
        have hst : GhostSnapWFW (k + 1) ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C)
            (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := Γi) (.fst .v0)).eval ρ) := by
          cases ρ; exact hv.1
        refine ⟨?_, gsWFW_accept (MP := MP) (q := q) (Γ := Γi) (.fst .v3) (.fst (.snd .v3))
          (.fst .v0) (.pair (otherE (.fst (.snd .v3)))
            (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))) ρ hgs hst⟩
        cases ρ; exact recvAnsWF_acc hv.2.1 hv.2.2)
      (KESuppNF.of_qFree (qFree_lift_noOp _ rfl) fun ρ h => by
        have hgs : GsWFW k ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
            (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := Γi) (.fst .v3)).eval ρ) := by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact h.1.1.2
        exact ⟨recvAnsWF_rej, gsWFW_setWin (MP := MP) (Γ := Γi) (.fst .v3) (.bool true) ρ hgs⟩))

/-- **Inject arm**, given the DR receive semantics. -/
theorem drIjArmReachNF {hWin : RAMWordWindow w} {cap : ℕ}
    (hRecv : DrReceiveSemNF S ℓ Pt MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)) :
    DrIjArmReachNF S ℓ Pt MP w hWin cap :=
  fun k q qep hk _ _ gsE shE argE hgs hsh =>
    arm6_reachNF (argT := e2eDlArgT ℓ) gsE shE argE _ hgs hsh (ijCore_reachNF hRecv k q qep hk)

private theorem kemOnDeliverPost_v1 [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {cap : ℕ}
    (L : ℕ) {Γ : List AT} {Pre : Env Γ → Prop} (qBE : Expr KO Γ .bool) (jOptE : Expr KO Γ (.opt .nat))
    (rrOptE : Expr KO Γ (.opt (_root_.ReductionDsl.recvResultT (ℓ := ℓ) (Pt := Pt))))
    (trE : Expr KO Γ (kemTrackT ℓ Pt))
    (htr : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre trE
      (fun _ tr => TrV1OK tr)) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre
      (kemOnDeliverPostAtomicE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) L qBE jOptE rrOptE trE)
      (fun _ y => TrV1OK y) := by
  unfold kemOnDeliverPostAtomicE kemOnDeliverPostE
  refine KESuppNF.letE (kePairR (kePairR (kePairR htr))) ?_
  refine keCaseOptT (KESuppNF.of_qFree rfl fun ρ hp => by cases ρ; exact hp.2) ?_
  refine keCaseSumT (KESuppNF.of_qFree rfl fun ρ hp => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hp.2) ?_
  refine keCaseOptT (KESuppNF.of_qFree rfl fun ρ hp => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hp.2) ?_
  unfold stepKemFailDeliverE
  refine KESuppNF.letE (kePairL (KESuppNF.of_qFree (R := fun _ tr => TrV1OK tr) rfl fun ρ hp => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact hp.2)) ?_
  refine keCaseOptT (KESuppNF.of_qFree rfl fun ρ hp => by cases ρ; exact hp.2) ?_
  refine KESuppNF.caseOpt
    (Re := fun _ (o : Option (_ × (B (ℓ := ℓ) (Pt := Pt) 32).denote)) =>
      ∀ x v₁, o = some (x, v₁) → 9 * v₁.length + 1 ≤ 2 ^ 20) ?_
    (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp.1.2)
    (KESuppNF.of_qFree rfl fun ρ hp => by
      match ρ, hp with
      | .cons ⟨x', v⟩ (.cons _ (.cons ⟨⟨_, _, ⟨_, _⟩, _⟩, qb, _⟩ _)), ⟨⟨_, h⟩, hv⟩ =>
        have hv' := v1_len_le_of_cap20 (hv x' v rfl)
        cases qb <;> [exact ⟨hv', h.2⟩; exact ⟨h.1, hv'⟩])
  refine KESuppNF.snd (KESuppNF.snd (KESuppNF.tabledOp_ans hWin _ rfl _ (by exact trivial)
    (KESuppNF.true_post _) fun _ _ _ _ y hy _ v₁ hv => ?_))
  obtain ⟨_, _, y₃⟩ := y
  dsimp only at hv
  subst hv
  exact bytes_len_le_of_sat (s₁ := 2 ^ 20 + 2) v₁ (hy rfl).2.2.2.2

private theorem dlCore_reachNF (hRecv : DrReceiveSemNF S ℓ Pt MP w hw A) (k q : ℕ)
    (hk : k + 1 ≤ 2 ^ 144) :
    KS (fun ρ5 : Env (liftCtx (Pt := Pt) [e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) =>
        GsWFW k (envHd (envTl (envTl (envTl ρ5)))).1)
      (liftE2ECoinComp KI rfl (dlCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q))
      (fun _ y => RecvAnsWF k y.1 ∧ GsWFW (k + 1) y.2) := by
  dsimp only [dlCoreUnlifted, drDlArmC, liftE2ECoinComp]
  refine KSuppNF.bind (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (liftTy (Pt := Pt) (e2eDlArgT ℓ))).denote) =>
      GsWFW k x.1)
    (KESuppNF.of_qFree rfl fun ρ h => by
      match ρ, h with | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil)))), h => exact h) ?_
  refine ksIteT (KESuppNF.of_qFree rfl fun ρ h => by
      match ρ, h with | .cons _ _, ⟨_, hx⟩ => exact ⟨recvAnsWF_none, gsWFW_succ hx⟩) ?_
  refine ksCaseOptT (KESuppNF.of_qFree rfl fun ρ h => by
      match ρ, h with | .cons _ _, ⟨_, hx⟩ => exact ⟨recvAnsWF_none, gsWFW_succ hx⟩) (ksBindT ?_)
  refine KSuppNF.bind (recv_reachNF hRecv hk
    (Γ := [CryptoVerification.E2E.Costed.BV256, e2eRecTy ℓ, .prod (e2eGsTy ℓ) (e2eDlArgT ℓ),
      e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) _ rfl fun ρ h => by
      match ρ, h with
      | .cons _ (.cons _ (.cons ⟨⟨⟨_, _⟩, _⟩, p, _⟩ _)), ⟨_, hx⟩ =>
        cases p <;> [exact hx.1; exact hx.2]) ?_
  let Γd : List (Ty (e2eSig ℓ)) :=
    [.prod CryptoVerification.E2E.Costed.GhostStT
      (.prod .nat (.prod .nat CryptoVerification.E2E.Costed.PlainT)),
    drRecvOutT ℓ, CryptoVerification.E2E.Costed.BV256, e2eRecTy ℓ, .prod (e2eGsTy ℓ) (e2eDlArgT ℓ),
    e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]
  refine KSuppNF.caseOpt
    (Re := fun _ (o : Option ((GhostStT (ℓ := ℓ) (Pt := Pt)).denote × ℕ × ℕ ×
        (_root_.ReductionDsl.PlainT (ℓ := ℓ) (Pt := Pt)).denote)) =>
      ∀ v, o = some v → GhostSnapWFW (k + 1) v.1 ∧ v.2.1 ≤ k + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
    (KESuppNF.of_qFree rfl fun ρ h => by cases ρ; exact h.2)
    (KESuppNF.of_qFree rfl fun ρ h => by
      match ρ, h with
      | .cons _ (.cons _ (.cons _ (.cons _ _))), ⟨⟨⟨_, hx⟩, _⟩, _⟩ =>
        exact ⟨recvAnsWF_rej, gsWFW_succ hx⟩)
    (KESuppNF.of_qFree (qFree_lift_noOp _ rfl) fun ρ h => by
      have hv := h.2 (envHd ρ) rfl
      have hgs : GsWFW k ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := Γd) (.fst .v4)).eval ρ) := by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩; exact h.1.1.2
      have hst : GhostSnapWFW (k + 1) ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C)
          (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := Γd) (.fst .v0)).eval ρ) := by
        cases ρ; exact hv.1
      refine ⟨?_, gsWFW_accept (MP := MP) (q := q) (Γ := Γd) (.fst .v4) (.fst (.snd .v4))
        (.fst .v0) (e2eRecPos .v3) ρ hgs hst⟩
      cases ρ; exact recvAnsWF_acc hv.2.1 hv.2.2)

private theorem drDlArmReachNF_aux [Inhabited Pt] [Zero Pt] {hWin : RAMWordWindow w} {cap : ℕ}
    (hRecv : DrReceiveSemNF S ℓ Pt MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap))
    (k q : ℕ) (hk : k + 1 ≤ 2 ^ 144) {Γ : List AT} {P : Env Γ → Prop}
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (argE : Expr KO Γ (.prod .bool (B 32)))
    (hgs : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P gsE
      (fun _ gs => GsWFW k gs))
    (hsh : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P shE
      (fun _ sh => ShTrackWF ℓ sh)) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (haltedDrDlArmC KI rfl q gsE shE argE) (fun _ y => RecvTailPost ℓ k y) := by
  unfold haltedDrDlArmC
  refine KSuppNF.bind (kePairAnd hgs (kePairL hsh)) (ksBindT ?_)
  refine KSuppNF.bind (runCore5_ksupp _ _ _ (KESuppNF.of_qFree rfl fun ρ h => by
      match ρ, h with | .cons _ (.cons _ _), ⟨_, hx⟩ => exact hx.1)
    (dlCore_reachNF hRecv k q hk)) ?_
  refine KSuppNF.ret (kePairAnd (Ra := fun _ a => RecvAnsWF k a)
    (Rb := fun _ (b : (Ty.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt)).denote) =>
      GsWFW (k + 1) b.1 ∧ ShTrackWF ℓ b.2)
    (KESuppNF.of_qFree rfl fun ρ h => by match ρ, h with | .cons _ _, ⟨_, hy⟩ => exact hy.1)
    (kePairAnd (Ra := fun _ g => GsWFW (k + 1) g) (Rb := fun _ sh => ShTrackWF ℓ sh)
      (KESuppNF.of_qFree rfl fun ρ h => by match ρ, h with | .cons _ _, ⟨_, hy⟩ => exact hy.2)
      (KESuppNF.pair (Ra := fun _ tr => TrV1OK tr)
        (Rb := fun _ ws => ∀ e ∈ ws, e.1.length ≤ 2 * ℓ + 130000)
        (kemOnDeliverPost_v1 hWin q _ _ _ _ (KESuppNF.of_qFree rfl fun ρ h => by
          match ρ, h with | .cons _ (.cons _ (.cons _ _)), ⟨⟨_, hx⟩, _⟩ => exact hx.2.1))
        (KESuppNF.of_qFree rfl fun ρ h => by
          match ρ, h with | .cons _ (.cons _ (.cons _ _)), ⟨⟨_, hx⟩, _⟩ => exact hx.2.2)
        fun _ _ _ _ h1 h2 => ⟨h1, h2⟩)))

/-- **The combined receive tail**, given the DR receive semantics. -/
theorem drRecvTailReachNF [Inhabited Pt] [Zero Pt] {hWin : RAMWordWindow w} {cap : ℕ}
    (hRecv : DrReceiveSemNF S ℓ Pt MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)) :
    DrRecvTailReachNF S ℓ Pt MP w hWin cap := by
  intro k q qep hk Γ P gsE shE tailE hgs hsh
  unfold haltedDrRecvTailC
  refine KSuppNF.bind (kePairL (kePairAnd hgs hsh)) ?_
  refine KSuppNF.caseSum_pure (.snd .v0) (by simp [ExprOps, Expr.v0])
    (drDlArmReachNF_aux (hWin := hWin) (cap := cap) hRecv k q hk _ _ _
      (KESuppNF.of_qFree rfl fun ρ h => by match ρ, h with | .cons _ (.cons _ _), ⟨⟨_, hx⟩, _⟩ => exact hx.1)
      (KESuppNF.of_qFree rfl fun ρ h => by match ρ, h with | .cons _ (.cons _ _), ⟨⟨_, hx⟩, _⟩ => exact hx.2))
    (KSuppNF.caseSum_pure .v0 (by simp [ExprOps, Expr.v0])
      (drIjArmReachNF (hWin := hWin) (cap := cap) hRecv k q qep hk _ _ _ _ _
        (KESuppNF.of_qFree rfl fun ρ h => by
          match ρ, h with | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨_, hx⟩, _⟩, _⟩ => exact hx.1)
        (KESuppNF.of_qFree rfl fun ρ h => by
          match ρ, h with | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨_, hx⟩, _⟩, _⟩ => exact hx.2))
      (drCrArmReachNF (hWin := hWin) (cap := cap) k q hk _ _ _ _ _
        (KESuppNF.of_qFree rfl fun ρ h => by
          match ρ, h with | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨_, hx⟩, _⟩, _⟩ => exact hx.1)
        (KESuppNF.of_qFree rfl fun ρ h => by
          match ρ, h with | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨_, hx⟩, _⟩, _⟩ => exact hx.2)))

end Proofs

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem
