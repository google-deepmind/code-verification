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
import LibsignalBinary.Specifications.CryptoGames.DH.X25519Group

/-!
# Reach-arm semantic facts for the DR receive tail (`haltedDrRecvTailC`, P3b-3, `#66` Track B)

`haltedDrRecvTailC` dispatches `deliver ⊕ (inject ⊕ corr)`. For each arm, and for the
combined tail, this file states the NF support triple (`KSuppNF`) that the shared step skeleton
uses for its recvTail obligation:

* **pre:** both party ghosts of the input game state satisfy `GhostSnapWFW k` (`GsWFW k`), and
  the input session handle satisfies the tracker clause of `KindReachSem` (`ShTrackWF`);
* **post:** the answer satisfies `RecvAnsWF k` (an accepted counter `t ≤ k + 1`, an index
  `i ≤ 2 ^ 32`, and a returned (corr) ghost that is `GhostSnapWFW k`), both output party ghosts are
  `GhostSnapWFW (k + 1)`, and the output handle still satisfies `ShTrackWF`.

The answer predicate is `compKindAnsPred … cap`, because the deliver tracker update reads the
`.spqrBraidRecv` answer cap (`2 ^ 20` bits gives a V1 state of at most `2 ^ 17` bytes).

`drRecvTailReachNF_of_arms` reduces the combined statement to the three arm statements.

All three arms are proven: `drCrArmReachNF` (unconditional), and `drIjArmReachNF` and
`drDlArmReachNF` from the DR receive semantics `DrReceiveSemNF` (at answer predicate
`compKindAnsPred … cap`). `drRecvTailReachNF` combines them. The deliver arm's tracker clause is
`kemOnDeliverPost_v1` (`kemOnDeliverPostAtomicE` preserves `TrV1OK`; the new V1 state is the
`.spqrBraidRecv` answer, `≤ 2 ^ 17` bytes by its `2 ^ 20`-bit guard cap).

Untrusted, proofs only.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Ty atomicSig smRT GhostStT B e2eKeyIndTargetIface)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KSuppNF KESuppNF)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos compKindIface)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy smRecvTailTy
  haltedDrDlArmC haltedDrIjArmC haltedDrCrArmC haltedDrRecvTailC)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2ECoinComp liftE2EExpr)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (crCoreUnlifted runLiftedCrCore
  wk6Ren dummySmQE dummyR1E dummyR2E dummyR3E)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drCrArmC)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftCtx)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (e2eTTop e2eR1T e2eR2T e2eR3T)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (ghostSnapWFW_mono)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem (DrReceiveSemNF bLen
  drHooks drIe drOO liftDrC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (ijCoreUnlifted runLiftedIjCore
  e2eDlArgT)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drIjArmC)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drReceiveC)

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

/-- `ShTrackWF` is literally the KindReach clause-5 conjunct (same RHS as H-B's `sessCl5_iff`, so
`(shTrackWF_iff sh).trans (sessCl5_iff sh).symm` identifies it with `SessCl5`). -/
theorem shTrackWF_iff {ℓ : ℕ} {Pt : Type} (sh : (sessHTy ℓ Pt).denote) :
    ShTrackWF ℓ sh ↔ (sh.1.2.2.1.1.length ≤ 2 ^ 17 ∧ sh.1.2.2.1.2.length ≤ 2 ^ 17) ∧
      ∀ e ∈ sh.2, e.1.length ≤ 2 * ℓ + 130000 :=
  Iff.rfl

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

/-! ## Statements -/

section Stmts

variable (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
  (hWin : RAMWordWindow w) (cap : ℕ)

set_option hygiene false in
/-- Local abbreviation for the E2E op set. -/
local notation "KO" => _root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

set_option hygiene false in
/-- Local abbreviation for the answer predicate. -/
local notation "KA" => compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap

/-- **Deliver arm** Reach statement. -/
@[expose] def DrDlArmReachNF : Prop :=
  ∀ (k q : ℕ), k + 1 ≤ 2 ^ 144 →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (argE : Expr KO Γ (.prod .bool (B 32))),
    KESuppNF S ℓ MP w (hwPos hWin) KA P gsE (fun _ gs => GsWFW k gs) →
    KESuppNF S ℓ MP w (hwPos hWin) KA P shE (fun _ sh => ShTrackWF ℓ sh) →
    KSuppNF S ℓ MP w (hwPos hWin) KA P
      (haltedDrDlArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE shE argE)
      (fun _ y => RecvTailPost ℓ k y)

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

/-! ## The tail from the arms -/

section Tail

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}
  {hWin : RAMWordWindow w} {cap : ℕ}

/-- **`DrRecvTailReachNF` from the three arm statements.** -/
theorem drRecvTailReachNF_of_arms (hDl : DrDlArmReachNF S ℓ Pt MP w hWin cap)
    (hIj : DrIjArmReachNF S ℓ Pt MP w hWin cap) (hCr : DrCrArmReachNF S ℓ Pt MP w hWin cap) :
    DrRecvTailReachNF S ℓ Pt MP w hWin cap := by
  intro k q qep hk Γ P gsE shE tailE hgs hsh
  have h01 := HaltedKindKSuppCong.KESuppNF.pair hgs hsh
    (R := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt)).denote) =>
      GsWFW k x.1 ∧ ShTrackWF ℓ x.2) fun _ _ _ _ h1 h2 => ⟨h1, h2⟩
  have htl : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P tailE (fun _ _ => True) :=
    fun _ _ _ _ => trivial
  have h0 := HaltedKindKSuppCong.KESuppNF.pair h01 htl
    (R := fun _ (x : (Ty.prod (.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt))
        (smRecvTailTy ℓ Pt)).denote) => GsWFW k x.1.1 ∧ ShTrackWF ℓ x.1.2)
    fun _ _ _ _ h _ => h
  unfold haltedDrRecvTailC
  refine HaltedKindKSupp.KSuppNF.bind h0 ?_
  refine HaltedKindKSupp.KSuppNF.caseSum_pure (.snd .v0) (by simp [ExprOps, Expr.v0]) ?_ ?_
  · refine hDl k q hk _ _ _ _ _
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_)
    · match ρ, h with
      | .cons _ (.cons _ _), ⟨⟨_, hx⟩, _⟩ => exact hx.1
    · match ρ, h with
      | .cons _ (.cons _ _), ⟨⟨_, hx⟩, _⟩ => exact hx.2
  · refine HaltedKindKSupp.KSuppNF.caseSum_pure .v0 (by simp [ExprOps, Expr.v0]) ?_ ?_
    · refine hIj k q qep hk _ _ _ _ _
        (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_)
        (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_)
      · match ρ, h with
        | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨_, hx⟩, _⟩, _⟩ => exact hx.1
      · match ρ, h with
        | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨_, hx⟩, _⟩, _⟩ => exact hx.2
    · refine hCr k q hk _ _ _ _ _
        (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_)
        (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_)
      · match ρ, h with
        | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨_, hx⟩, _⟩, _⟩ => exact hx.1
      · match ρ, h with
        | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨_, hx⟩, _⟩, _⟩ => exact hx.2

end Tail

/-! ## The corr arm -/

section Cr

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}
  {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

/-- Variable lookup through `wk6Ren` reads the six-entry prefix. -/
theorem get_wk6Ren {S₀ : _root_.ReductionDsl.Sig} {a b c d e f : Ty S₀} {Γ : List (Ty S₀)}
    (va : a.denote) (vb : b.denote) (vc : c.denote) (vd : d.denote) (ve : e.denote)
    (vf : f.denote) (ρ : Env Γ) :
    ∀ ⦃u⦄ (v : _root_.ReductionDsl.Var [a, b, c, d, e, f] u),
      (Env.cons va (.cons vb (.cons vc (.cons vd (.cons ve (.cons vf ρ)))))).get (wk6Ren v) =
        (Env.cons va (.cons vb (.cons vc (.cons vd (.cons ve (.cons vf .nil)))))).get v
  | _, .zero => rfl
  | _, .succ .zero => rfl
  | _, .succ (.succ .zero) => rfl
  | _, .succ (.succ (.succ .zero)) => rfl
  | _, .succ (.succ (.succ (.succ .zero))) => rfl
  | _, .succ (.succ (.succ (.succ (.succ .zero)))) => rfl

set_option linter.unusedSimpArgs false in
/-- The lifted corr core (`drCrArmC` over the `wk6Ren` frame): reads the input game state at frame
slot 4 (`.fst`), and returns either `(none, gs)` (refused) or `(some (pGet st p), afterCorr gs p)`.
Both keep the party ghosts, so `GsWFW k` gives `RecvAnsWF k` and `GsWFW (k + 1)`. -/
theorem crCore_reachNF (k q : ℕ) :
    KSuppNF S ℓ MP w hw A
      (fun ρ6 : Env (liftCtx (Pt := Pt) [.bool, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) =>
        GsWFW k (envHd (envTl (envTl (envTl (envTl ρ6))))).1)
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (crCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q))
      (fun _ y => RecvAnsWF k y.1 ∧ GsWFW (k + 1) y.2) := by
  simp only [crCoreUnlifted, drCrArmC, liftE2ECoinComp]
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) .bool).denote) =>
      GsWFW k x.1)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_) ?_
  · match ρ, h with
    | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))), h => exact h
  refine HaltedKindKSuppCong.KSuppNF.ite (Rb := fun _ _ => True) (fun _ _ _ _ => trivial) ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_
    match ρ, h with
    | .cons x _, ⟨⟨_, hx⟩, _⟩ =>
      refine ⟨⟨fun _ _ _ h => ?_, fun _ h => ?_⟩, ?_⟩
      · simp [liftE2EExpr, Expr.eval, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.smRCorrE, CryptoGames.SM.pGet, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsSt, Expr.v0, Expr.v1, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eAfterCorrAllowedE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eLeakE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsMk, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsB, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsWin, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsEpoch, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsIdx, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTL, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTrans, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsChall, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsComp, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsMaxAcc, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsLeaks, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsCorrs, GsWFW, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, ReductionDsl.Env.get] at h
      · simp [liftE2EExpr, Expr.eval, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.smRCorrE, CryptoGames.SM.pGet, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsSt, Expr.v0, Expr.v1, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eAfterCorrAllowedE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eLeakE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsMk, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsB, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsWin, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsEpoch, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsIdx, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTL, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTrans, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsChall, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsComp, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsMaxAcc, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsLeaks, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsCorrs, GsWFW, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, ReductionDsl.Env.get] at h
      · exact ⟨ghostSnapWFW_mono (Nat.le_succ k) hx.1, ghostSnapWFW_mono (Nat.le_succ k) hx.2⟩
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_
    match ρ, h with
    | .cons ⟨⟨⟨gA, gB⟩, _⟩, p⟩ _, ⟨⟨_, hx⟩, _⟩ =>
      simp only [envHd, GsWFW, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, ReductionDsl.Env.get] at hx
      refine ⟨⟨fun _ _ _ h => ?_, fun g h => ?_⟩, ?_⟩
      · simp [liftE2EExpr, Expr.eval, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.smRCorrE, CryptoGames.SM.pGet, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsSt, Expr.v0, Expr.v1, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eAfterCorrAllowedE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eLeakE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsMk, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsB, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsWin, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsEpoch, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsIdx, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTL, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTrans, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsChall, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsComp, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsMaxAcc, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsLeaks, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsCorrs, GsWFW, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, ReductionDsl.Env.get] at h
      · simp [liftE2EExpr, Expr.eval, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.smRCorrE, CryptoGames.SM.pGet, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsSt, Expr.v0, Expr.v1, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eAfterCorrAllowedE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eLeakE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsMk, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsB, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsWin, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsEpoch, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsIdx, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTL, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTrans, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsChall, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsComp, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsMaxAcc, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsLeaks, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsCorrs, GsWFW, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, ReductionDsl.Env.get] at h
        subst h
        cases p
        · exact hx.1
        · exact hx.2
      · simp [liftE2EExpr, Expr.eval, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.smRCorrE, CryptoGames.SM.pGet, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsSt, Expr.v0, Expr.v1, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eAfterCorrAllowedE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eLeakE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsMk, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsB, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsWin, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsEpoch, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsIdx, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTL, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTrans, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsChall, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsComp, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsMaxAcc, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsLeaks, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsCorrs, GsWFW, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, ReductionDsl.Env.get]
        exact ⟨ghostSnapWFW_mono (Nat.le_succ k) hx.1, ghostSnapWFW_mono (Nat.le_succ k) hx.2⟩

/-- `runLiftedCrCore`: the dummy-frame `ret` chain, then the `wk6Ren` transport of
`crCore_reachNF`. -/
theorem runLiftedCrCore_reachNF (k q : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gsE : Expr (_root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (gsAtomicTy ℓ Pt)}
    {crArgE : Expr (_root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      .bool}
    (hgs : KESuppNF S ℓ MP w hw A P gsE (fun _ gs => GsWFW k gs)) :
    KSuppNF S ℓ MP w hw A P (runLiftedCrCore (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE crArgE)
      (fun _ y => RecvAnsWF k y.1 ∧ GsWFW (k + 1) y.2) := by
  unfold runLiftedCrCore
  have htr : KESuppNF S ℓ MP w hw A P crArgE (fun _ _ => True) := fun _ _ _ _ => trivial
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) .bool).denote) => GsWFW k x.1)
    (HaltedKindKSuppCong.KESuppNF.pair hgs htr fun _ _ _ _ h _ => h) ?_
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => GsWFW k x.1)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_) ?_
  · match ρ, h with
    | .cons _ _, ⟨_, hx⟩ => exact hx
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => GsWFW k x.1)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_) ?_
  · match ρ, h with
    | .cons _ _, ⟨_, hx⟩ => exact hx
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => trivial) ?_
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => trivial) ?_
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => trivial) ?_
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => trivial) ?_
  refine HaltedKindKSuppRen.KSuppNF.renComp wk6Ren (crCore_reachNF k q) fun ρ' h => ?_
  match ρ', h with
  | .cons b (.cons r3 (.cons r2 (.cons r1 (.cons a2 (.cons a1 (.cons _ _)))))),
      ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, h3⟩, _⟩, _⟩, _⟩, _⟩ =>
    exact ⟨_, h3, get_wk6Ren b r3 r2 r1 a2 a1 _, fun _ hy => hy⟩

/-- **Corr arm.** -/
theorem drCrArmReachNF {hWin : RAMWordWindow w} {cap : ℕ} :
    DrCrArmReachNF S ℓ Pt MP w hWin cap := by
  intro k q _ Γ P gsE shE argE hgs hsh
  unfold haltedDrCrArmC
  have htr : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P argE
      (fun _ _ => True) := fun _ _ _ _ => trivial
  have h0 := HaltedKindKSuppCong.KESuppNF.pair hsh htr
    (R := fun _ (x : (Ty.prod (sessHTy ℓ Pt) .bool).denote) => ShTrackWF ℓ x.1)
    fun _ _ _ _ h _ => h
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) .bool)).denote) =>
      GsWFW k x.1 ∧ ShTrackWF ℓ x.2.1)
    (HaltedKindKSuppCong.KESuppNF.pair hgs h0 fun _ _ _ _ h1 h2 => ⟨h1, h2⟩) ?_
  refine HaltedKindKSupp.KSuppNF.bind
    (runLiftedCrCore_reachNF k q (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_)) ?_
  · match ρ, h with
    | .cons _ _, ⟨_, hx⟩ => exact hx.1
  refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_
  match ρ, h with
  | .cons _ (.cons _ _), ⟨⟨_, hx⟩, hy⟩ => exact ⟨hy.1, hy.2, hx.2⟩

end Cr

/-! ## The inject arm -/

section Ij

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}
  {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

/-- Evaluation simp set for the receive-arm bookkeeping expressions. -/
local macro "ij_simp" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp [liftE2EExpr, Expr.eval, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.smRRecvE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.recvResultRejE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.recvResultAccE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eAcceptE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eDeleteE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsSetWin, CryptoGames.SM.pGet, CryptoGames.SM.pSet, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsSt, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsMk, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsB, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsWin, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsEpoch, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsIdx, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTL, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTrans, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsChall, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsComp, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsMaxAcc, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsLeaks, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsCorrs, GsWFW, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, ReductionDsl.Env.get] $(loc)?)

/-- `simpa` with the receive-arm evaluation simp set. -/
local macro "ij_simpa" " using " e:term : tactic =>
  `(tactic| simpa [liftE2EExpr, Expr.eval, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.smRRecvE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.recvResultRejE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.recvResultAccE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eAcceptE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eDeleteE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsSetWin, CryptoGames.SM.pGet, CryptoGames.SM.pSet, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsSt, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsMk, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsB, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsWin, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsEpoch, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsIdx, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTL, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTrans, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsChall, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsComp, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsMaxAcc, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsLeaks, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsCorrs, GsWFW, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, ReductionDsl.Env.get] using $e)

/-- Pointwise use of `DrReceiveSemNF`: fixing the environment pins the ciphertext length bound
`W_c` to the actual length, so only the ghost bound has to be supplied. -/
theorem recv_reachNF (hRecv : DrReceiveSemNF S ℓ Pt MP w hw A) {epMax : ℕ}
    (hep : epMax + 1 ≤ 2 ^ 144) {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (e : Expr (drOO ℓ MP) Γ (.prod CryptoVerification.E2E.Costed.GhostStT
      (.prod (CryptoVerification.E2E.Costed.B 32) CryptoVerification.E2E.Costed.BV256)))
    (hq : Computational.Proofs.ReductionDsl.OpQuery.qFree
      (Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt
        (_root_.SignalPqxdh.keyIndSpec S) MP)
      (liftE2EExpr (Pt := Pt) e) = true)
    (hg : ∀ ρ, P ρ → GhostSnapWFW epMax ((liftE2EExpr (Pt := Pt) e).eval ρ).1) :
    KSuppNF S ℓ MP w hw A P (liftDrC S ℓ MP (drReceiveC (drHooks ℓ MP) (drIe ℓ) e))
      (fun _ y => ∀ v, y = some v →
        GhostSnapWFW (epMax + 1) v.1 ∧ v.2.1 ≤ epMax + 1 ∧ v.2.2.1 ≤ 2 ^ 32) :=
  fun ρ0 hp => hRecv epMax (bLen ℓ Pt ((liftE2EExpr (Pt := Pt) e).eval ρ0).2.1) hep Γ
    (fun ρ => ρ = ρ0) e
    (HaltedKindKSuppExpr.KESuppNF.of_qFree hq fun ρ hρ => by
      subst hρ
      exact ⟨hg ρ hp, le_rfl⟩) ρ0 rfl

set_option linter.unusedSimpArgs false in
/-- The `win`-flag reject leaf of the inject arm (`(rej, setWin gs3 true)`) keeps both party
ghosts. Split out of `ijCore_reachNF` to keep each declaration small. -/
theorem ijWinRej_reachNF (k : ℕ) {a b c d : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) (a :: b :: c ::
      .prod (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTy ℓ) d :: Γ)) → Prop}
    (hP : ∀ ρ, P ρ → GsWFW k (envHd (envTl (envTl (envTl ρ)))).1) :
    KESuppNF S ℓ MP w hw A P
      (liftE2EExpr (Pt := Pt) (Expr.pair
        (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.smRRecvE
          (.some Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.recvResultRejE))
        (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsSetWin (.fst .v3) (.bool true)) :
          Expr (drOO ℓ MP) _ (.prod (CryptoVerification.E2E.Costed.smRT
            CryptoVerification.E2E.Costed.GhostStT)
            (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTy ℓ))))
      (fun _ y => RecvAnsWF k y.1 ∧ GsWFW (k + 1) y.2) :=
  HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => by
    match ρ, hP ρ h with
    | .cons _ (.cons _ (.cons _ (.cons ⟨⟨⟨gA, gB⟩, _⟩, _⟩ _))), hx =>
      simp only [GsWFW] at hx
      refine ⟨⟨fun _ _ _ h => ?_, fun _ h => ?_⟩, ?_⟩
      · ij_simp at h
      · ij_simp at h
      · ij_simp
        exact ⟨ghostSnapWFW_mono (Nat.le_succ k) hx.1, ghostSnapWFW_mono (Nat.le_succ k) hx.2⟩

set_option linter.unusedSimpArgs false in
/-- The lifted inject core (`drIjArmC` over the `wk6Ren` frame). Refusals keep the ghosts; a
receive goes through `DrReceiveSemNF` at `epMax = k` (new ghost `GhostSnapWFW (k + 1)`,
counter `≤ k + 1`, index `≤ 2 ^ 32`), and acceptance stores the new ghost via `pSet`. -/
theorem ijCore_reachNF (hRecv : DrReceiveSemNF S ℓ Pt MP w hw A) (k q qep : ℕ)
    (hk : k + 1 ≤ 2 ^ 144) :
    KSuppNF S ℓ MP w hw A
      (fun ρ6 : Env (liftCtx (Pt := Pt) [e2eDlArgT ℓ, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ,
          e2eTTop ℓ]) =>
        GsWFW k (envHd (envTl (envTl (envTl (envTl ρ6))))).1)
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (ijCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q qep))
      (fun _ y => RecvAnsWF k y.1 ∧ GsWFW (k + 1) y.2) := by
  simp only [ijCoreUnlifted, drIjArmC, liftE2ECoinComp]
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (liftTy (Pt := Pt) (e2eDlArgT ℓ))).denote) =>
      GsWFW k x.1)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_) ?_
  · match ρ, h with
    | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))), h => exact h
  refine HaltedKindKSuppCong.KSuppNF.ite (Rb := fun _ _ => True) (fun _ _ _ _ => trivial) ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_
    match ρ, h with
    | .cons x _, ⟨⟨_, hx⟩, _⟩ =>
      refine ⟨⟨fun _ _ _ h => ?_, fun _ h => ?_⟩, ?_⟩
      · ij_simp at h
      · ij_simp at h
      · exact ⟨ghostSnapWFW_mono (Nat.le_succ k) hx.1, ghostSnapWFW_mono (Nat.le_succ k) hx.2⟩
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine HaltedKindKSupp.KSuppNF.bind (recv_reachNF hRecv hk
    (Γ := [CryptoVerification.E2E.Costed.BV256,
      .prod (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTy ℓ) (e2eDlArgT ℓ),
      e2eDlArgT ℓ, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) _ rfl fun ρ h => ?_) ?_
  · match ρ, h with
    | .cons _ (.cons ⟨⟨⟨gA, gB⟩, _⟩, p, _⟩ _), ⟨⟨⟨_, hx⟩, _⟩, _⟩ =>
      simp only [GsWFW] at hx
      cases p
      · ij_simpa using hx.1
      · ij_simpa using hx.2
  refine HaltedKindKSuppCong.KSuppNF.caseOpt
    (Re := fun _ (o : (liftTy (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.DrSessionSimRecv.drRecvOutT ℓ)).denote) => ∀ v, o = some v →
      GhostSnapWFW (k + 1) v.1 ∧ v.2.1 ≤ k + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_) ?_ ?_
  · match ρ, h with
    | .cons _ _, ⟨_, hy⟩ => exact hy
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_
    match ρ, h with
    | .cons _ (.cons _ (.cons x _)), ⟨⟨⟨⟨⟨_, hx⟩, _⟩, _⟩, _⟩, _⟩ =>
      refine ⟨⟨fun _ _ _ h => ?_, fun _ h => ?_⟩, ?_⟩
      · ij_simp at h
      · ij_simp at h
      · exact ⟨ghostSnapWFW_mono (Nat.le_succ k) hx.1, ghostSnapWFW_mono (Nat.le_succ k) hx.2⟩
  refine HaltedKindKSuppCong.KSuppNF.ite (Rb := fun _ _ => True) (fun _ _ _ _ => trivial) ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_
    match ρ, h with
    | .cons _ (.cons _ (.cons _ (.cons x _))), ⟨⟨⟨⟨⟨⟨_, hx⟩, _⟩, _⟩, _⟩, _⟩, _⟩ =>
      refine ⟨⟨fun _ _ _ h => ?_, fun _ h => ?_⟩, ?_⟩
      · ij_simp at h
      · ij_simp at h
      · exact ⟨ghostSnapWFW_mono (Nat.le_succ k) hx.1, ghostSnapWFW_mono (Nat.le_succ k) hx.2⟩
  refine HaltedKindKSuppCong.KSuppNF.ite (Rb := fun _ _ => True) (fun _ _ _ _ => trivial) ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_
    match ρ, h with
    | .cons v (.cons _ (.cons _ (.cons ⟨⟨⟨gA, gB⟩, _⟩, p, _⟩ _))),
        ⟨⟨⟨⟨⟨⟨⟨_, hx⟩, _⟩, _⟩, _⟩, hv⟩, _⟩, _⟩ =>
      obtain ⟨hv1, hv2, hv3⟩ := hv v rfl
      simp only [GsWFW] at hx
      refine ⟨⟨fun _ _ _ h => ?_, fun _ h => ?_⟩, ?_⟩
      · ij_simp at h
        obtain ⟨rfl, rfl, -⟩ := h
        exact ⟨hv2, hv3⟩
      · ij_simp at h
      · cases p
        · ij_simp
          exact ⟨hv1, ghostSnapWFW_mono (Nat.le_succ k) hx.2⟩
        · ij_simp
          exact ⟨ghostSnapWFW_mono (Nat.le_succ k) hx.1, hv1⟩
  · exact ijWinRej_reachNF k fun ρ h => match ρ, h with
      | .cons _ (.cons _ (.cons _ (.cons _ _))), ⟨⟨⟨⟨⟨⟨⟨_, hx⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ => hx

/-- `runLiftedIjCore`: the dummy-frame `ret` chain, then the `wk6Ren` transport of
`ijCore_reachNF`. -/
theorem runLiftedIjCore_reachNF (hRecv : DrReceiveSemNF S ℓ Pt MP w hw A) (k q qep : ℕ)
    (hk : k + 1 ≤ 2 ^ 144) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gsE : Expr (_root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (gsAtomicTy ℓ Pt)}
    {ijArgE : Expr (_root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.prod .bool (B 32))}
    (hgs : KESuppNF S ℓ MP w hw A P gsE (fun _ gs => GsWFW k gs)) :
    KSuppNF S ℓ MP w hw A P (runLiftedIjCore (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE ijArgE)
      (fun _ y => RecvAnsWF k y.1 ∧ GsWFW (k + 1) y.2) := by
  unfold runLiftedIjCore
  have htr : KESuppNF S ℓ MP w hw A P ijArgE (fun _ _ => True) := fun _ _ _ _ => trivial
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (.prod .bool (B 32))).denote) => GsWFW k x.1)
    (HaltedKindKSuppCong.KESuppNF.pair hgs htr fun _ _ _ _ h _ => h) ?_
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => GsWFW k x.1)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_) ?_
  · match ρ, h with
    | .cons _ _, ⟨_, hx⟩ => exact hx
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => GsWFW k x.1)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_) ?_
  · match ρ, h with
    | .cons _ _, ⟨_, hx⟩ => exact hx
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => trivial) ?_
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => trivial) ?_
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => trivial) ?_
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => trivial) ?_
  refine HaltedKindKSuppRen.KSuppNF.renComp wk6Ren (ijCore_reachNF hRecv k q qep hk)
    fun ρ' h => ?_
  match ρ', h with
  | .cons b (.cons r3 (.cons r2 (.cons r1 (.cons a2 (.cons a1 (.cons _ _)))))),
      ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, h3⟩, _⟩, _⟩, _⟩, _⟩ =>
    exact ⟨_, h3, get_wk6Ren b r3 r2 r1 a2 a1 _, fun _ hy => hy⟩

/-- **Inject arm**, given the DR receive semantics. -/
theorem drIjArmReachNF {hWin : RAMWordWindow w} {cap : ℕ}
    (hRecv : DrReceiveSemNF S ℓ Pt MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)) :
    DrIjArmReachNF S ℓ Pt MP w hWin cap := by
  intro k q qep hk Γ P gsE shE argE hgs hsh
  unfold haltedDrIjArmC
  have htr : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P argE
      (fun _ _ => True) := fun _ _ _ _ => trivial
  have h0 := HaltedKindKSuppCong.KESuppNF.pair hsh htr
    (R := fun _ (x : (Ty.prod (sessHTy ℓ Pt) (.prod .bool (B 32))).denote) => ShTrackWF ℓ x.1)
    fun _ _ _ _ h _ => h
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) (.prod .bool (B 32)))).denote) =>
      GsWFW k x.1 ∧ ShTrackWF ℓ x.2.1)
    (HaltedKindKSuppCong.KESuppNF.pair hgs h0 fun _ _ _ _ h1 h2 => ⟨h1, h2⟩) ?_
  refine HaltedKindKSupp.KSuppNF.bind
    (runLiftedIjCore_reachNF hRecv k q qep hk
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_)) ?_
  · match ρ, h with
    | .cons _ _, ⟨_, hx⟩ => exact hx.1
  refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_
  match ρ, h with
  | .cons _ (.cons _ _), ⟨⟨_, hx⟩, hy⟩ => exact ⟨hy.1, hy.2, hx.2⟩

end Ij

/-! ## The deliver arm: tracker V1 bound (`kemOnDeliverPostAtomicE`) -/

section Trk

open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (kemTrackT e2eEmbed
  stepKemFailDeliverE kemOnDeliverPostE pSet trE_st)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (kemOnDeliverPostAtomicE)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (ofCapAndNat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrSem (bytes_len_le_of_sat
  v1_len_le_of_cap20)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (CSuppNF eval_v0_envHd
  kESuppNF_iff_cSuppNF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr (mem_supp_of_qFree
  eval_mem_supp_of_qFree)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (lowerKindE_caseSum_nq)
open _root_.SignalPqxdh (keyIndSpec)

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}
  {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

set_option hygiene false in
/-- Local abbreviation for the E2E op set (section-variable capture). -/
local notation "KO" => _root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

/-- Trivial post for any expression. -/
private theorem kET {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr KO Γ t) : KESuppNF S ℓ MP w hw A P e (fun _ _ => True) := fun _ _ _ _ => trivial

/-- **`caseSum`** at expression level (both `qFree` cases), the `caseSum` analog of
`HaltedKindKSuppCong.KESuppNF.caseOpt`. -/
theorem KESuppNF.caseSum {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ee : Expr KO Γ (.sum a b)} {el : Expr KO (a :: Γ) t}
    {er : Expr KO (b :: Γ) t} {Re : Env Γ → (Ty.sum a b).denote → Prop}
    {R : Env Γ → t.denote → Prop}
    (he : KESuppNF S ℓ MP w hw A P ee Re)
    (hl : KESuppNF S ℓ MP w hw A (fun ρ' => P (envTl ρ') ∧ Re (envTl ρ') (.inl (envHd ρ'))) el
      (fun ρ' y => R (envTl ρ') y))
    (hr : KESuppNF S ℓ MP w hw A (fun ρ' => P (envTl ρ') ∧ Re (envTl ρ') (.inr (envHd ρ'))) er
      (fun ρ' y => R (envTl ρ') y)) :
    KESuppNF S ℓ MP w hw A P (.caseSum ee el er) R := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.caseSum ee el er) = true
  · intro ρ hP y hy
    obtain ⟨hqel, hqr⟩ := Bool.and_eq_true_iff.1 hq
    obtain ⟨hqe, hql⟩ := Bool.and_eq_true_iff.1 hqel
    rw [mem_supp_of_qFree hq hy]
    have hRe := he ρ hP _ (eval_mem_supp_of_qFree hqe ρ)
    rcases hee : ee.eval ρ with x | x
    · rw [hee] at hRe
      have hev : (Expr.caseSum ee el er).eval ρ = el.eval (.cons x ρ) := by
        simp only [Expr.eval, hee]
      rw [hev]
      exact hl (.cons x ρ) ⟨hP, hRe⟩ _ (eval_mem_supp_of_qFree hql _)
    · rw [hee] at hRe
      have hev : (Expr.caseSum ee el er).eval ρ = er.eval (.cons x ρ) := by
        simp only [Expr.eval, hee]
      rw [hev]
      exact hr (.cons x ρ) ⟨hP, hRe⟩ _ (eval_mem_supp_of_qFree hqr _)
  · refine kESuppNF_iff_cSuppNF.2 ?_
    rw [lowerKindE_caseSum_nq S ℓ MP w hw ee el er (Bool.eq_false_iff.2 hq)]
    refine CSuppNF.bind (kESuppNF_iff_cSuppNF.1 he) (CSuppNF.caseSum ?_ ?_)
    · refine (kESuppNF_iff_cSuppNF.1 hl).wkUnder.conseq (fun ρ'' hp => ⟨hp.1.1, ?_⟩)
        fun _ _ _ h => h
      have h2 := hp.2
      rw [eval_v0_envHd] at h2
      exact h2 ▸ hp.1.2
    · refine (kESuppNF_iff_cSuppNF.1 hr).wkUnder.conseq (fun ρ'' hp => ⟨hp.1.1, ?_⟩)
        fun _ _ _ h => h
      have h2 := hp.2
      rw [eval_v0_envHd] at h2
      exact h2 ▸ hp.1.2

/-- `.spqrBraidRecv`-style answer `(b₁, b₂, some (x, v₁))` under `ofCapAndNat cap 0`: the trailing
`B 32` component (the new V1 state) satisfies `9 * |v₁| + 1 ≤ cap`. -/
theorem sat_cap_some_snd_bytes {t₁ t₂ t₃ : Ty (atomicSig ℓ Pt)} {cap : ℕ}
    {y : (Ty.prod t₁ (.prod t₂ (.opt (.prod t₃ (B (ℓ := ℓ) (Pt := Pt) 32))))).denote}
    (h : Sat (aEnc ℓ Pt) _ (ofCapAndNat cap 0 _) y)
    {x : t₃.denote} {v₁ : (B (ℓ := ℓ) (Pt := Pt) 32).denote} (hy : y.2.2 = some (x, v₁)) :
    9 * v₁.length + 1 ≤ cap := by
  obtain ⟨y₁, y₂, y₃⟩ := y
  dsimp only at hy
  subst hy
  exact bytes_len_le_of_sat (s₁ := cap + 2) v₁ h.2.2.2

omit [BitCodec Pt] in
/-- Both V1 braid states of a tracker are `≤ 2 ^ 17` bytes (the tracker half of `ShTrackWF`). -/
@[expose] def TrV1OK (tr : (kemTrackT ℓ Pt).denote) : Prop :=
  tr.2.2.1.1.length ≤ 2 ^ 17 ∧ tr.2.2.1.2.length ≤ 2 ^ 17

set_option linter.unusedSimpArgs false in
/-- **`stepKemFailDeliverE` preserves `TrV1OK`.** The only new V1 state is the `.spqrBraidRecv`
answer, whose `2 ^ 20`-bit guard cap gives `≤ 2 ^ 17` bytes. -/
theorem stepKemFailDeliver_v1 [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {cap : ℕ} (L : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {Pre : Env Γ → Prop} (trE : Expr KO Γ (kemTrackT ℓ Pt))
    (qBE : Expr KO Γ .bool) (jE : Expr KO Γ .nat)
    (htr : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre trE
      (fun _ tr => TrV1OK tr)) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre
      (stepKemFailDeliverE (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) L trE qBE jE)
      (fun _ y => TrV1OK y) := by
  unfold stepKemFailDeliverE
  refine HaltedKindKSuppExpr.KESuppNF.letE
    (Ra := fun _ (x : (Ty.prod (kemTrackT ℓ Pt) (.prod .bool .nat)).denote) => TrV1OK x.1)
    (HaltedKindKSuppCong.KESuppNF.pair htr (kET _) fun _ _ _ _ h _ => h) ?_
  refine HaltedKindKSuppCong.KESuppNF.caseOpt (Re := fun _ _ => True) (kET _) ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => ?_
    match ρ, hp with
    | .cons _ _, ⟨⟨_, h⟩, _⟩ => exact h
  refine HaltedKindKSuppCong.KESuppNF.caseOpt
    (Re := fun _ (o : Option (_ × (B (ℓ := ℓ) (Pt := Pt) 32).denote)) =>
      ∀ x v₁, o = some (x, v₁) → 9 * v₁.length + 1 ≤ 2 ^ 20) ?_ ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.snd (HaltedKindKSuppExpr.KESuppNF.snd ?_)
    refine HaltedKindKSuppAns.KESuppNF.tabledOp_ans hWin _ rfl _ (by exact trivial) (kET _) ?_
    intro ρ x _ _ y hy x' v₁ hv
    exact sat_cap_some_snd_bytes (hy rfl).2 hv
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => ?_
    match ρ, hp with
    | .cons _ (.cons _ _), ⟨⟨⟨_, h⟩, _⟩, _⟩ => exact h
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => ?_
    match ρ, hp with
    | .cons ⟨x', v⟩ (.cons _ (.cons ⟨⟨e, c, ⟨s₁, s₂⟩, rest⟩, qb, j⟩ _)), ⟨⟨⟨_, h⟩, _⟩, hv⟩ =>
      have hv' := v1_len_le_of_cap20 (hv x' v rfl)
      simp only [TrV1OK] at h
      cases qb
      · simp only [TrV1OK, Expr.eval, pSet, trE_st, Expr.v0, Expr.v1, Expr.v2,
          ReductionDsl.Env.get, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hv', h.2⟩
      · simp only [TrV1OK, Expr.eval, pSet, trE_st, Expr.v0, Expr.v1, Expr.v2,
          ReductionDsl.Env.get, ↓reduceIte]
        exact ⟨h.1, hv'⟩

/-- **`kemOnDeliverPostAtomicE` preserves `TrV1OK`** (for any party bit, honest-wire index, and
receive result). -/
theorem kemOnDeliverPost_v1 [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {cap : ℕ} (L : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {Pre : Env Γ → Prop} (qBE : Expr KO Γ .bool)
    (jOptE : Expr KO Γ (.opt .nat))
    (rrOptE : Expr KO Γ (.opt (_root_.ReductionDsl.recvResultT (ℓ := ℓ) (Pt := Pt))))
    (trE : Expr KO Γ (kemTrackT ℓ Pt))
    (htr : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre trE
      (fun _ tr => TrV1OK tr)) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre
      (kemOnDeliverPostAtomicE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) L qBE jOptE rrOptE trE)
      (fun _ y => TrV1OK y) := by
  unfold kemOnDeliverPostAtomicE kemOnDeliverPostE
  refine HaltedKindKSuppExpr.KESuppNF.letE
    (Ra := fun _ (x : (Ty.prod .bool (.prod (.opt .nat) (.prod _ (kemTrackT ℓ Pt)))).denote) =>
      TrV1OK x.2.2.2)
    (HaltedKindKSuppCong.KESuppNF.pair (kET _)
      (HaltedKindKSuppCong.KESuppNF.pair (kET _)
        (HaltedKindKSuppCong.KESuppNF.pair (kET _) htr
          (R := fun _ (x : (Ty.prod _ (kemTrackT ℓ Pt)).denote) => TrV1OK x.2)
          fun _ _ _ _ _ h => h)
        (R := fun _ (x : (Ty.prod _ (.prod _ (kemTrackT ℓ Pt))).denote) => TrV1OK x.2.2)
        fun _ _ _ _ _ h => h) fun _ _ _ _ _ h => h) ?_
  refine HaltedKindKSuppCong.KESuppNF.caseOpt (Re := fun _ _ => True) (kET _) ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => ?_
    match ρ, hp with
    | .cons _ _, ⟨⟨_, h⟩, _⟩ => exact h
  refine KESuppNF.caseSum (Re := fun _ _ => True) (kET _) ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => ?_
    match ρ, hp with
    | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨_, h⟩, _⟩, _⟩ => exact h
  refine HaltedKindKSuppCong.KESuppNF.caseOpt (Re := fun _ _ => True) (kET _) ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => ?_
    match ρ, hp with
    | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨⟨_, h⟩, _⟩, _⟩, _⟩ => exact h
  refine stepKemFailDeliver_v1 hWin L _ _ _ (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => ?_)
  match ρ, hp with
  | .cons _ (.cons _ (.cons _ (.cons _ _))), ⟨⟨⟨⟨_, h⟩, _⟩, _⟩, _⟩ => exact h

end Trk



/-! ## The deliver arm -/

section Dl

open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (dlCoreUnlifted runLiftedDlCore wk5Ren)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drDlArmC)

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}
  {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

/-- Evaluation simp set for the deliver-arm bookkeeping expressions. -/
local macro "dl_simp" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp [liftE2EExpr, Expr.eval, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.smRRecvE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.recvResultRejE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.recvResultAccE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eAcceptE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eDeleteE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsSetWin, CryptoGames.SM.pGet, CryptoGames.SM.pSet, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsSt, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsMk, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsB, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsWin, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsEpoch, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsIdx, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTL, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTrans, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsChall, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsComp, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsMaxAcc, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsLeaks, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsCorrs, GsWFW, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, ReductionDsl.Env.get, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecPos] $(loc)?)

/-- `simpa` with the deliver-arm evaluation simp set. -/
local macro "dl_simpa" " using " e:term : tactic =>
  `(tactic| simpa [liftE2EExpr, Expr.eval, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.smRRecvE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.recvResultRejE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.recvResultAccE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eAcceptE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eDeleteE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsSetWin, CryptoGames.SM.pGet, CryptoGames.SM.pSet, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsSt, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsMk, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsB, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsWin, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsEpoch, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsIdx, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTL, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTrans, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsChall, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsComp, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsMaxAcc, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsLeaks, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsCorrs, GsWFW, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, ReductionDsl.Env.get, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecPos] using $e)

/-- Variable lookup through `wk5Ren` reads the five-entry prefix. -/
theorem get_wk5Ren {S₀ : _root_.ReductionDsl.Sig} {a b c d e : Ty S₀} {Γ : List (Ty S₀)}
    (va : a.denote) (vb : b.denote) (vc : c.denote) (vd : d.denote) (ve : e.denote) (ρ : Env Γ) :
    ∀ ⦃u⦄ (v : _root_.ReductionDsl.Var [a, b, c, d, e] u),
      (Env.cons va (.cons vb (.cons vc (.cons vd (.cons ve ρ))))).get (wk5Ren v) =
        (Env.cons va (.cons vb (.cons vc (.cons vd (.cons ve .nil))))).get v
  | _, .zero => rfl
  | _, .succ .zero => rfl
  | _, .succ (.succ .zero) => rfl
  | _, .succ (.succ (.succ .zero)) => rfl
  | _, .succ (.succ (.succ (.succ .zero))) => rfl

set_option linter.unusedSimpArgs false in
/-- The lifted deliver core (`drDlArmC` over the `wk5Ren` frame). Refusals (win flag, nothing in
transit) and a rejected receive keep the ghosts; a receive goes through `DrReceiveSemNF` at
`epMax = k`, and acceptance stores the new ghost via `pSet`. -/
theorem dlCore_reachNF (hRecv : DrReceiveSemNF S ℓ Pt MP w hw A) (k q : ℕ)
    (hk : k + 1 ≤ 2 ^ 144) :
    KSuppNF S ℓ MP w hw A
      (fun ρ5 : Env (liftCtx (Pt := Pt) [e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) =>
        GsWFW k (envHd (envTl (envTl (envTl ρ5)))).1)
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (dlCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q))
      (fun _ y => RecvAnsWF k y.1 ∧ GsWFW (k + 1) y.2) := by
  simp only [dlCoreUnlifted, drDlArmC, liftE2ECoinComp]
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (liftTy (Pt := Pt) (e2eDlArgT ℓ))).denote) =>
      GsWFW k x.1)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_) ?_
  · match ρ, h with
    | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil)))), h => exact h
  refine HaltedKindKSuppCong.KSuppNF.ite (Rb := fun _ _ => True) (fun _ _ _ _ => trivial) ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_
    match ρ, h with
    | .cons x _, ⟨⟨_, hx⟩, _⟩ =>
      refine ⟨⟨fun _ _ _ h => ?_, fun _ h => ?_⟩, ?_⟩
      · dl_simp at h
      · dl_simp at h
      · exact ⟨ghostSnapWFW_mono (Nat.le_succ k) hx.1, ghostSnapWFW_mono (Nat.le_succ k) hx.2⟩
  refine HaltedKindKSuppCong.KSuppNF.caseOpt (Re := fun _ _ => True) (fun _ _ _ _ => trivial) ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_
    match ρ, h with
    | .cons x _, ⟨⟨⟨_, hx⟩, _⟩, _⟩ =>
      refine ⟨⟨fun _ _ _ h => ?_, fun _ h => ?_⟩, ?_⟩
      · dl_simp at h
      · dl_simp at h
      · exact ⟨ghostSnapWFW_mono (Nat.le_succ k) hx.1, ghostSnapWFW_mono (Nat.le_succ k) hx.2⟩
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine HaltedKindKSupp.KSuppNF.bind (recv_reachNF hRecv hk
    (Γ := [CryptoVerification.E2E.Costed.BV256, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecTy ℓ,
      .prod (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTy ℓ) (e2eDlArgT ℓ),
      e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) _ rfl fun ρ h => ?_) ?_
  · match ρ, h with
    | .cons _ (.cons _ (.cons ⟨⟨⟨gA, gB⟩, _⟩, p, _⟩ _)), ⟨⟨⟨⟨_, hx⟩, _⟩, _⟩, _⟩ =>
      simp only [GsWFW] at hx
      cases p
      · dl_simpa using hx.1
      · dl_simpa using hx.2
  refine HaltedKindKSuppCong.KSuppNF.caseOpt
    (Re := fun _ (o : (liftTy (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.DrSessionSimRecv.drRecvOutT ℓ)).denote) => ∀ v, o = some v →
      GhostSnapWFW (k + 1) v.1 ∧ v.2.1 ≤ k + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_) ?_ ?_
  · match ρ, h with
    | .cons _ _, ⟨_, hy⟩ => exact hy
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_
    match ρ, h with
    | .cons _ (.cons _ (.cons _ (.cons x _))), ⟨⟨⟨⟨⟨⟨_, hx⟩, _⟩, _⟩, _⟩, _⟩, _⟩ =>
      refine ⟨⟨fun _ _ _ h => ?_, fun _ h => ?_⟩, ?_⟩
      · dl_simp at h
      · dl_simp at h
      · exact ⟨ghostSnapWFW_mono (Nat.le_succ k) hx.1, ghostSnapWFW_mono (Nat.le_succ k) hx.2⟩
  refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_
  match ρ, h with
  | .cons v (.cons _ (.cons _ (.cons _ (.cons ⟨⟨⟨gA, gB⟩, _⟩, p, _⟩ _)))),
      ⟨⟨⟨⟨⟨⟨_, hx⟩, _⟩, _⟩, _⟩, _⟩, hv⟩ =>
    obtain ⟨hv1, hv2, hv3⟩ := hv v rfl
    simp only [GsWFW] at hx
    refine ⟨⟨fun _ _ _ h => ?_, fun _ h => ?_⟩, ?_⟩
    · dl_simp at h
      obtain ⟨rfl, rfl, -⟩ := h
      exact ⟨hv2, hv3⟩
    · dl_simp at h
    · cases p
      · dl_simp
        exact ⟨hv1, ghostSnapWFW_mono (Nat.le_succ k) hx.2⟩
      · dl_simp
        exact ⟨ghostSnapWFW_mono (Nat.le_succ k) hx.1, hv1⟩

/-- `runLiftedDlCore`: the dummy-frame `ret` chain, then the `wk5Ren` transport of
`dlCore_reachNF`. -/
theorem runLiftedDlCore_reachNF (hRecv : DrReceiveSemNF S ℓ Pt MP w hw A) (k q : ℕ)
    (hk : k + 1 ≤ 2 ^ 144) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gsE : Expr (_root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (gsAtomicTy ℓ Pt)}
    {dlArgE : Expr (_root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.prod .bool (B 32))}
    (hgs : KESuppNF S ℓ MP w hw A P gsE (fun _ gs => GsWFW k gs)) :
    KSuppNF S ℓ MP w hw A P (runLiftedDlCore (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE dlArgE)
      (fun _ y => RecvAnsWF k y.1 ∧ GsWFW (k + 1) y.2) := by
  unfold runLiftedDlCore
  have htr : KESuppNF S ℓ MP w hw A P dlArgE (fun _ _ => True) := fun _ _ _ _ => trivial
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (.prod .bool (B 32))).denote) => GsWFW k x.1)
    (HaltedKindKSuppCong.KESuppNF.pair hgs htr fun _ _ _ _ h _ => h) ?_
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => GsWFW k x.1)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_) ?_
  · match ρ, h with
    | .cons _ _, ⟨_, hx⟩ => exact hx
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => GsWFW k x.1)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_) ?_
  · match ρ, h with
    | .cons _ _, ⟨_, hx⟩ => exact hx
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => trivial) ?_
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => trivial) ?_
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => trivial) ?_
  refine HaltedKindKSuppRen.KSuppNF.renComp wk5Ren (dlCore_reachNF hRecv k q hk)
    fun ρ' h => ?_
  match ρ', h with
  | .cons d (.cons r2 (.cons r1 (.cons a2 (.cons a1 (.cons _ _))))),
      ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, h3⟩, _⟩, _⟩, _⟩ =>
    exact ⟨_, h3, get_wk5Ren d r2 r1 a2 a1 _, fun _ hy => hy⟩

/-- **Deliver arm**, given the DR receive semantics. The output handle's tracker is
`kemOnDeliverPostAtomicE` of the input tracker (`kemOnDeliverPost_v1`), and its honest-wire list is
the input list. -/
theorem drDlArmReachNF [Inhabited Pt] [Zero Pt] {hWin : RAMWordWindow w} {cap : ℕ}
    (hRecv : DrReceiveSemNF S ℓ Pt MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)) :
    DrDlArmReachNF S ℓ Pt MP w hWin cap := by
  intro k q hk Γ P gsE shE argE hgs hsh
  unfold haltedDrDlArmC
  have htr : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P argE
      (fun _ _ => True) := fun _ _ _ _ => trivial
  have h0 := HaltedKindKSuppCong.KESuppNF.pair hsh htr
    (R := fun _ (x : (Ty.prod (sessHTy ℓ Pt) (.prod .bool (B 32))).denote) => ShTrackWF ℓ x.1)
    fun _ _ _ _ h _ => h
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) (.prod .bool (B 32)))).denote) =>
      GsWFW k x.1 ∧ ShTrackWF ℓ x.2.1)
    (HaltedKindKSuppCong.KESuppNF.pair hgs h0 fun _ _ _ _ h1 h2 => ⟨h1, h2⟩) ?_
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine HaltedKindKSupp.KSuppNF.bind
    (runLiftedDlCore_reachNF hRecv k q hk
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_)) ?_
  · match ρ, h with
    | .cons _ (.cons _ _), ⟨⟨_, hx⟩, _⟩ => exact hx.1
  refine HaltedKindKSuppCong.KSuppNF.ret ?_
  refine HaltedKindKSuppCong.KESuppNF.pair
    (Ra := fun _ (a : (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt))).denote) =>
      RecvAnsWF k a)
    (Rb := fun _ (b : (Ty.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt)).denote) =>
      GsWFW (k + 1) b.1 ∧ ShTrackWF ℓ b.2)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_) ?_
    fun _ _ _ _ h1 h2 => ⟨h1, h2⟩
  · match ρ, h with
    | .cons _ (.cons _ (.cons _ _)), ⟨_, hy⟩ => exact hy.1
  refine HaltedKindKSuppCong.KESuppNF.pair
    (Ra := fun _ (g : (gsAtomicTy ℓ Pt).denote) => GsWFW (k + 1) g)
    (Rb := fun _ (sh : (sessHTy ℓ Pt).denote) => ShTrackWF ℓ sh)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_) ?_
    fun _ _ _ _ h1 h2 => ⟨h1, h2⟩
  · match ρ, h with
    | .cons _ (.cons _ (.cons _ _)), ⟨_, hy⟩ => exact hy.2
  refine HaltedKindKSuppCong.KESuppNF.pair (Ra := fun _ tr => TrV1OK tr)
    (Rb := fun _ ws => ∀ e ∈ ws, e.1.length ≤ 2 * ℓ + 130000)
    (kemOnDeliverPost_v1 hWin q _ _ _ _
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_))
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_)
    fun _ _ _ _ h1 h2 => ⟨h1, h2⟩
  · match ρ, h with
    | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨_, hx⟩, _⟩, _⟩ => exact hx.2.1
  · match ρ, h with
    | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨_, hx⟩, _⟩, _⟩ => exact hx.2.2

/-- **The combined receive tail**, given the DR receive semantics. -/
theorem drRecvTailReachNF [Inhabited Pt] [Zero Pt] {hWin : RAMWordWindow w} {cap : ℕ}
    (hRecv : DrReceiveSemNF S ℓ Pt MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)) :
    DrRecvTailReachNF S ℓ Pt MP w hWin cap :=
  drRecvTailReachNF_of_arms (drDlArmReachNF hRecv) (drIjArmReachNF hRecv) drCrArmReachNF

end Dl


/-! ## Witness: instances at the headline point type -/

section Witness

open CryptoGames.RFC7748 (X25519Pt)

/-- `drDlArmReachNF` / `drRecvTailReachNF` instantiate at the `#66` headline point type
`X25519Pt` (as used by `HaltedKind66Witness.mp66`): `[Inhabited X25519Pt] [Zero X25519Pt]`
resolve. -/
example (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ X25519Pt) (w : ℕ) (hWin : RAMWordWindow w)
    (cap : ℕ) (hRecv : DrReceiveSemNF S ℓ X25519Pt MP w (hwPos hWin)
      (compKindAnsPred S ℓ X25519Pt MP w (hwPos hWin) cap)) :
    DrDlArmReachNF S ℓ X25519Pt MP w hWin cap ∧ DrRecvTailReachNF S ℓ X25519Pt MP w hWin cap :=
  ⟨drDlArmReachNF hRecv, drRecvTailReachNF hRecv⟩

end Witness

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem
