/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KSuppNF`, `KESuppNF` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp
-- proof-setup: allow-public-import (`compKindAnsPred` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
-- proof-setup: allow-public-import (`haltedDrTrArmC`, `haltedDrChArmC` in exported signatures)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps
-- proof-setup: allow-public-import (`GhostSnapWFW` in exported signatures)
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib
-- proof-setup: allow-public-import (`SessCl5` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrFinishSem
-- proof-setup: allow-public-import (`liftDrC`, `drOO` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem
-- proof-setup: allow-public-import (`haltedDrStepOps` in exported signatures)
public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppLift
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppRen
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter

/-!
# KindReach facts for the DR transmit / challenge arms (`HaltedKindDrTrChReach`, P3b-2, `#66`)

Untrusted, proofs only.

NF support facts (`KSuppNF`, at `A := compKindAnsPred … cap`) for the tracker-halted DR send
arms `haltedDrTrArmC` (transmit) and `haltedDrChArmC` (challenge):

* the ghost half of KindReach clause 2: both party ghosts of the game state go from
  `GhostSnapWFW k` to `GhostSnapWFW (k + 1)` (the sender's via `drSend_ghost`, the other's by
  monotonicity);
* the session half of KindReach clause 5 (`SessCl5`), following `haltedDrTrArm_cl5'`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrChReach

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Comp Env Expr Ty atomicE2EOps atomicSig e2eKeyIndTargetIface)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KSuppNF KESuppNF KSuppNF.bind)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (ghostSnapWFW_mono)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftCtx liftVar)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2EExpr liftE2ECoinComp)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux (appLiftC gsAtomicTy)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem (drOO drIe drHooks liftDrC)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eGsTy e2eGsMk e2eGsSt e2eLeakE
  e2eEpMgmtE e2eRecordE)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps (finishHaltedSendBodyC sendJoinedTy
  haltedDrTrArmC haltedDrChArmC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux (drTrSendStageC drChSendStageC
  drSendStageCallC drSendInOracleCtx wkSend6Ren e2eSendCallInTy e2eTrInTy e2eChInTy)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr (KESuppNF.of_qFree
  KESuppNF.none KESuppNF.some)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong (KESuppNF.pair
  KSuppNF.ret KSuppNF.caseOpt KSuppNF.ite)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppLift (KSuppNF.appLiftC
  liftE2ECoinComp_renComp liftE2ECoinComp_wk1Comp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppRen (KSuppNF.renComp
  KSuppNF.wk1Comp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendSem (drSend_ghost drSend_wire)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrFinishSem (SessCl5 DrSendWireHyp
  drSendStageCall_wire finishHaltedSendBody_cl5 haltedDrTrArm_cl5')
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (haltedDrStepOps)

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w cap : ℕ}

set_option hygiene false in
/-- Local abbreviation for the E2E op set (section-variable capture). -/
local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

set_option hygiene false in
/-- Local abbreviation for the source interface (section-variable capture). -/
local notation "KI" => e2eKeyIndTargetIface S ℓ Pt

/-- Both party ghosts of a (lifted) game state satisfy `GhostSnapWFW k` (KindReach clause 2,
ghost half). -/
@[expose] def GsWFW (k : ℕ) (g : (gsAtomicTy ℓ Pt).denote) : Prop :=
  GhostSnapWFW k g.1.1 ∧ GhostSnapWFW k g.1.2

omit [BitCodec Pt] in
theorem gsWFW_succ {k : ℕ} {g : (gsAtomicTy ℓ Pt).denote} (h : GsWFW k g) : GsWFW (k + 1) g :=
  ⟨ghostSnapWFW_mono (Nat.le_succ k) h.1, ghostSnapWFW_mono (Nat.le_succ k) h.2⟩

private theorem ite_some' {α : Type} {c : Bool} {a b : Option α} {x : α}
    (h : (if c = true then a else b) = some x) : a = some x ∨ b = some x := by
  cases c
  · exact Or.inr h
  · exact Or.inl h

private theorem ite_fst' {α β : Type} {c : Bool} {a b : α × β} (h : a.1 = b.1) :
    (if c = true then a else b).1 = b.1 := by
  cases c
  · rfl
  · exact h

private theorem ite_prop' {α : Type} {Q : α → Prop} {c : Bool} {a b : α} (ha : Q a) (hb : Q b) :
    Q (if c = true then a else b) := by
  cases c
  · exact hb
  · exact ha

/-! ## Game-state bookkeeping: ghost slots -/

omit [BitCodec Pt] in
/-- Epoch management leaves the party ghost states unchanged. -/
theorem epMgmt_st {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} (Δ qep : ℕ)
    (s : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (p bad : Expr (drOO ℓ MP) Γ .bool)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (s1 : (gsAtomicTy ℓ Pt).denote)
    (h : (liftE2EExpr (Pt := Pt) (e2eEpMgmtE Δ qep s p bad)).eval ρ = some s1) :
    s1.1 = ((liftE2EExpr (Pt := Pt) s).eval ρ).1 := by
  unfold e2eEpMgmtE at h
  dsimp only [liftE2EExpr, Expr.eval] at h
  rcases ite_some' h with h | h <;> rcases ite_some' h with h | h
  · cases h
  · obtain rfl := Option.some.inj h.symm
    exact ite_fst' rfl
  · cases h
  · obtain rfl := Option.some.inj h.symm
    rfl

omit [BitCodec Pt] in
/-- Epoch management preserves `GsWFW k`. -/
theorem epMgmt_gs {k : ℕ} {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} (Δ qep : ℕ)
    (s : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (p bad : Expr (drOO ℓ MP) Γ .bool)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (hs : GsWFW k ((liftE2EExpr (Pt := Pt) s).eval ρ)) :
    ∀ s1, (liftE2EExpr (Pt := Pt) (e2eEpMgmtE Δ qep s p bad)).eval ρ = some s1 → GsWFW k s1 := by
  intro s1 h
  have h1 := epMgmt_st Δ qep s p bad ρ s1 h
  unfold GsWFW
  rw [h1]
  exact hs

private theorem get_cons_zero' {S0 : _root_.ReductionDsl.Sig} {Γ : List (Ty S0)} {t : Ty S0}
    (x : t.denote) (ρ : Env Γ) : (Env.cons x ρ).get .zero = x := rfl

private theorem get_cons_succ' {S0 : _root_.ReductionDsl.Sig} {Γ : List (Ty S0)} {t u : Ty S0}
    (x : u.denote) (ρ : Env Γ) (v : _root_.ReductionDsl.Var Γ t) :
    (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

/-- The recorded tuple type bound by `e2eRecordE`'s outer `letE`. -/
private abbrev recTopTy (ℓ : ℕ) : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
  .prod (e2eGsTy ℓ) (.prod .bool (.prod CryptoVerification.E2E.Costed.GhostStT
    (.prod _root_.CryptoGames.SM.posTy (.prod CryptoVerification.E2E.Costed.PlainT
      (.prod (CryptoVerification.E2E.Costed.B 32) .bool)))))

/-- The non-ghost tail of the game-state type. -/
private abbrev gsRestTy (ℓ : ℕ) : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
  match e2eGsTy ℓ with
  | .prod _ b => b
  | _ => .unit

omit [BitCodec Pt] in
/-- `GsWFW` of a game state whose ghost pair is a `pSet` write. -/
private theorem gsWFW_of_ite {k : ℕ} {g : (gsAtomicTy ℓ Pt).denote} (c : Bool)
    {x y z : _root_.CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes}
    (h : g.1 = if c = true then (x, y) else (y, z)) (hx : GhostSnapWFW k x)
    (hy : GhostSnapWFW k y) (hz : GhostSnapWFW k z) : GsWFW k g := by
  unfold GsWFW
  rw [h]
  cases c
  · exact ⟨hy, hz⟩
  · exact ⟨hx, hy⟩

omit [BitCodec Pt] in
/-- Head shape of `e2eRecordE`: two `letE`s, then a pair whose ghost slot is a `pSet`. -/
private theorem record_shape {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} (q Δ : ℕ)
    (s : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (p : Expr (drOO ℓ MP) Γ .bool)
    (st' : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.GhostStT)
    (pos : Expr (drOO ℓ MP) Γ _root_.CryptoGames.SM.posTy)
    (msg : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.PlainT)
    (ct2 : Expr (drOO ℓ MP) Γ (CryptoVerification.E2E.Costed.B 32))
    (ch : Expr (drOO ℓ MP) Γ .bool) :
    ∃ (T : Expr (drOO ℓ MP) Γ (.prod _root_.CryptoGames.SM.posTy
        (.prod CryptoVerification.E2E.Costed.PlainT
          (.prod (CryptoVerification.E2E.Costed.B 32) .bool))))
      (Y : Expr (drOO ℓ MP) (recTopTy ℓ :: Γ) (.prod .bool .bool))
      (R : Expr (drOO ℓ MP) (.prod .bool .bool :: recTopTy ℓ :: Γ) (gsRestTy ℓ)),
      e2eRecordE q Δ s p st' pos msg ct2 ch =
        .letE (.pair s (.pair p (.pair st' T)))
          (.letE Y (.pair (_root_.CryptoGames.SM.pSet (.fst (.fst .v1)) (.fst (.snd .v1))
            (.fst (.snd (.snd .v1)))) R)) :=
  ⟨_, _, _, rfl⟩

omit [BitCodec Pt] in
/-- `e2eRecordE` writes `st'` into one ghost slot and keeps the other: `GsWFW (k + 1)` of the
recorded state from `GsWFW k` of the old state and `GhostSnapWFW (k + 1)` of `st'`. -/
theorem record_gs {k : ℕ} {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} (q Δ : ℕ)
    (s : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (p : Expr (drOO ℓ MP) Γ .bool)
    (st' : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.GhostStT)
    (pos : Expr (drOO ℓ MP) Γ _root_.CryptoGames.SM.posTy)
    (msg : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.PlainT)
    (ct2 : Expr (drOO ℓ MP) Γ (CryptoVerification.E2E.Costed.B 32))
    (ch : Expr (drOO ℓ MP) Γ .bool) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hs : GsWFW k ((liftE2EExpr (Pt := Pt) s).eval ρ))
    (hst : GhostSnapWFW (k + 1) ((liftE2EExpr (Pt := Pt) st').eval ρ)) :
    GsWFW (k + 1) ((liftE2EExpr (Pt := Pt) (e2eRecordE q Δ s p st' pos msg ct2 ch)).eval ρ) := by
  obtain ⟨T, Y, R, h⟩ := record_shape q Δ s p st' pos msg ct2 ch
  rw [h]
  dsimp only [liftE2EExpr, _root_.CryptoGames.SM.pSet, Expr.eval, Expr.v0, Expr.v1, liftVar,
    get_cons_zero', get_cons_succ']
  exact gsWFW_of_ite _ rfl (ghostSnapWFW_mono (Nat.le_succ k) hs.1) hst
    (ghostSnapWFW_mono (Nat.le_succ k) hs.2)

/-! ## The DR send call and the send stages -/

section Stage

variable {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

/-- Trivial post for any computation. -/
private theorem kT {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (c : Comp KO KI Γ t) : KSuppNF S ℓ MP w hw A P c (fun _ _ => True) := fun _ _ _ _ => trivial

/-- Trivial post for any expression. -/
private theorem kET {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr KO Γ t) : KESuppNF S ℓ MP w hw A P e (fun _ _ => True) := fun _ _ _ _ => trivial

/-- **Ghost of the lifted DR send call** used inside the send stages: from `GsWFW k` of the input
game state, the new sender ghost has `GhostSnapWFW (k + 1)`. -/
theorem drSendStageCall_ghost {k : ℕ} (hk : k + 1 ≤ 2 ^ 144) :
    KSuppNF S ℓ MP w hw A
      (fun (ρ : Env (liftCtx (Pt := Pt) [e2eSendCallInTy ℓ])) =>
        GsWFW k (envHd ρ).1)
      (liftE2ECoinComp KI rfl (drSendStageCallC (ℓ := ℓ) MP.P MP.sp.C MP.sp.K MP.sp.decT
        MP.sp.encT))
      (fun _ y => GhostSnapWFW (k + 1) y.1) := by
  unfold drSendStageCallC
  refine KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
  refine KSuppNF.bind (Ra := fun _ (g : (gsAtomicTy ℓ Pt).denote) => GsWFW k g)
    (KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)) ?_
  · cases ρ with
    | cons a ρ => cases ρ with
      | cons b ρ => cases ρ with
        | cons c ρ => cases ρ with
          | cons d ρ => cases ρ with
            | cons e ρ => cases ρ with
              | cons x ρ => exact hp.1.1.1.1.1
  rw [liftE2ECoinComp_renComp _ rfl _ wkSend6Ren wkSend6Ren fun v => by
    cases v with
    | zero => rfl
    | succ v => cases v with
      | zero => rfl
      | succ v => cases v with
        | zero => rfl
        | succ v => cases v with
          | zero => rfl
          | succ v => cases v with
            | zero => rfl
            | succ v => cases v with
              | zero => rfl
              | succ v => exact nomatch v]
  refine KSuppNF.renComp wkSend6Ren (P := fun ρ6 => GsWFW k (envHd ρ6))
    (R := fun _ (y : (liftTy (Pt := Pt) (.prod CryptoVerification.E2E.Costed.GhostStT
      (CryptoVerification.E2E.Costed.B 32))).denote) => GhostSnapWFW (k + 1) y.1) ?_ ?_
  · unfold drSendInOracleCtx
    refine drSend_ghost
      (Γ := Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux.e2eOracleSendCtx ℓ) hk _
      (KESuppNF.of_qFree rfl fun ρ hp => ?_)
    cases ρ with
    | cons g ρ => exact ite_prop' (Q := GhostSnapWFW k) hp.2 hp.1
  intro ρ' hp
  cases ρ' with
  | cons a ρ' => cases ρ' with
    | cons b ρ' => cases ρ' with
      | cons c ρ' => cases ρ' with
        | cons d ρ' => cases ρ' with
          | cons e ρ' => cases ρ' with
            | cons f ρ' =>
              refine ⟨.cons a (.cons b (.cons c (.cons d (.cons e (.cons f .nil))))), hp.2,
                fun _ v => ?_, fun _ h => h⟩
              cases v with
              | zero => rfl
              | succ v => cases v with
                | zero => rfl
                | succ v => cases v with
                  | zero => rfl
                  | succ v => cases v with
                    | zero => rfl
                    | succ v => cases v with
                      | zero => rfl
                      | succ v => cases v with
                        | zero => rfl
                        | succ v => exact nomatch v

/-- **Ghosts of the lifted `drTrSendStageC`**: from `GsWFW k` of the input game state, every
`some` output's game state has `GsWFW (k + 1)`. -/
theorem drTrSendStage_ghost {k : ℕ} (hk : k + 1 ≤ 2 ^ 144) (q Δ qep : ℕ) :
    KSuppNF S ℓ MP w hw A
      (fun (ρ : Env (liftCtx (Pt := Pt) [e2eTrInTy ℓ])) =>
        GsWFW k (envHd ρ).1)
      (liftE2ECoinComp KI rfl (drTrSendStageC (ℓ := ℓ) MP.P MP.sp.C MP.sp.K MP.sp.decT
        MP.sp.encT q Δ qep))
      (fun _ o => ∀ v, o = some v → GsWFW (k + 1) v.2.2) := by
  unfold drTrSendStageC
  refine KSuppNF.ite (Rb := fun _ _ => True) (kET _) ?_ ?_
  · exact KSuppNF.ret (KESuppNF.none fun _ _ v hv => by cases hv)
  · refine KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
    refine KSuppNF.caseOpt (Re := fun _ o => ∀ s1, o = some s1 → GsWFW k s1)
      (KESuppNF.of_qFree rfl fun ρ hp => ?_) ?_ ?_
    · cases ρ with
      | cons c ρ => cases ρ with
        | cons x ρ => exact epMgmt_gs Δ qep _ _ _ _ hp.1.1
    · exact KSuppNF.ret (KESuppNF.none fun _ _ v hv => by cases hv)
    · refine KSuppNF.bind (Ra := fun _ (x : (liftTy (Pt := Pt)
          (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux.e2eSendCallInTy ℓ)).denote) =>
          GsWFW k x.1) (KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)) ?_
      · cases ρ with
        | cons s1 ρ => exact hp.2 _ rfl
      refine KSuppNF.bind
        (Ra := fun _ (y : (liftTy (Pt := Pt) (.prod CryptoVerification.E2E.Costed.GhostStT
          (CryptoVerification.E2E.Costed.B 32))).denote) => GhostSnapWFW (k + 1) y.1) ?_ ?_
      · rw [liftE2ECoinComp_wk1Comp _ rfl]
        exact (KSuppNF.wk1Comp (drSendStageCall_ghost hk)).conseq
          (fun ρ hp => by cases ρ with | cons x ρ => exact hp.2) (fun _ _ _ h => h)
      refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)
      cases ρ with
      | cons y ρ => cases ρ with
        | cons x ρ => cases ρ with
          | cons s1 ρ =>
            intro v hv
            obtain rfl := (Option.some.inj hv).symm
            exact record_gs _ _ _ _ _ _ _ _ _ _ (hp.1.1.2 _ rfl) hp.2

/-- **Ghosts of the lifted `drChSendStageC`** (as `drTrSendStage_ghost`). -/
theorem drChSendStage_ghost {k : ℕ} (hk : k + 1 ≤ 2 ^ 144) (q Δ qep : ℕ) :
    KSuppNF S ℓ MP w hw A
      (fun (ρ : Env (liftCtx (Pt := Pt) [e2eChInTy ℓ])) =>
        GsWFW k (envHd ρ).1)
      (liftE2ECoinComp KI rfl (drChSendStageC (ℓ := ℓ) MP.P MP.sp.C MP.sp.K MP.sp.decT
        MP.sp.encT q Δ qep))
      (fun _ o => ∀ v, o = some v → GsWFW (k + 1) v.2.2) := by
  unfold drChSendStageC
  refine KSuppNF.ite (Rb := fun _ _ => True) (kET _) ?_ ?_
  · exact KSuppNF.ret (KESuppNF.none fun _ _ v hv => by cases hv)
  · refine KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
    refine KSuppNF.caseOpt (Re := fun _ o => ∀ s1, o = some s1 → GsWFW k s1)
      (KESuppNF.of_qFree rfl fun ρ hp => ?_) ?_ ?_
    · cases ρ with
      | cons c ρ => cases ρ with
        | cons x ρ => exact epMgmt_gs Δ qep _ _ _ _ hp.1.1
    · exact KSuppNF.ret (KESuppNF.none fun _ _ v hv => by cases hv)
    · refine KSuppNF.ite (Rb := fun _ _ => True) (kET _) ?_ ?_
      · exact KSuppNF.ret (KESuppNF.none fun _ _ v hv => by cases hv)
      refine KSuppNF.bind (Ra := fun _ (x : (liftTy (Pt := Pt)
          (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux.e2eSendCallInTy ℓ)).denote) =>
          GsWFW k x.1) (KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)) ?_
      · cases ρ with
        | cons s1 ρ => exact hp.1.2 _ rfl
      refine KSuppNF.bind
        (Ra := fun _ (y : (liftTy (Pt := Pt) (.prod CryptoVerification.E2E.Costed.GhostStT
          (CryptoVerification.E2E.Costed.B 32))).denote) => GhostSnapWFW (k + 1) y.1) ?_ ?_
      · rw [liftE2ECoinComp_wk1Comp _ rfl]
        exact (KSuppNF.wk1Comp (drSendStageCall_ghost hk)).conseq
          (fun ρ hp => by cases ρ with | cons x ρ => exact hp.2) (fun _ _ _ h => h)
      refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)
      cases ρ with
      | cons y ρ => cases ρ with
        | cons x ρ => cases ρ with
          | cons s1 ρ =>
            intro v hv
            obtain rfl := (Option.some.inj hv).symm
            exact record_gs _ _ _ _ _ _ _ _ _ _ (hp.1.1.1.2 _ rfl) hp.2

/-- **`finishHaltedSendBodyC` passes the ghost invariant through**: the output game state is the
joined input's (`j.2.1`) or the send-stage output's (`v.2.2`). -/
theorem finishHaltedSendBody_gs {k q : ℕ} {Δctx : List (Ty (atomicSig ℓ Pt))}
    {Pre : Env (sendJoinedTy ℓ Pt :: Δctx) → Prop}
    (hPre : ∀ ρ, Pre ρ → GsWFW k (envHd ρ).2.1 ∧ ∀ v, (envHd ρ).1 = some v → GsWFW k v.2.2) :
    KSuppNF S ℓ MP w hw A Pre
      (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) KI q (Δctx := Δctx))
      (fun _ y => GsWFW k y.2.1) := by
  unfold finishHaltedSendBodyC
  refine KSuppNF.caseOpt (Re := fun (ρ : Env (sendJoinedTy ℓ Pt :: Δctx)) o => o = (envHd ρ).1)
    (KESuppNF.of_qFree rfl fun ρ _ => by cases ρ; rfl) ?_ ?_
  · refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)
    cases ρ with
    | cons x ρ => exact (hPre _ hp.1).1
  · refine KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
    refine KSuppNF.ite (Rb := fun _ _ => True) (kET _) ?_ ?_
    · refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)
      cases ρ with
      | cons y ρ => cases ρ with
        | cons v ρ => cases ρ with
          | cons x ρ => exact (hPre _ hp.1.1.1).1
    · refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)
      cases ρ with
      | cons y ρ => cases ρ with
        | cons v ρ => cases ρ with
          | cons x ρ =>
            obtain ⟨⟨⟨hx, hvx⟩, -⟩, -⟩ := hp
            exact (hPre _ hx).2 v hvx.symm

/-- **The tracker-halted `transmit` arm advances the ghost invariant** (KindReach clause 2, ghost
half): from `GsWFW k` of the input game state, the output game state has `GsWFW (k + 1)`. -/
theorem haltedDrTrArm_ghost {k : ℕ} (hk : k + 1 ≤ 2 ^ 144)
    (hsmp : (KI).smp = _root_.ReductionDsl.atomicBaseSamplers ℓ Pt) (q Δ qep : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {Pre : Env Γ → Prop}
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (trArg : Expr KO Γ (.prod .bool (.prod _root_.ReductionDsl.PlainT
      (.opt _root_.ReductionDsl.BV512))))
    (hgs : KESuppNF S ℓ MP w hw A Pre gsE (fun _ g => GsWFW k g)) :
    KSuppNF S ℓ MP w hw A Pre (haltedDrTrArmC KI hsmp q Δ qep gsE shE trArg)
      (fun _ y => GsWFW (k + 1) y.2.1) := by
  unfold haltedDrTrArmC
  refine KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (Ty.prod (sessHTy ℓ Pt) _)).denote) =>
      GsWFW k x.1)
    (KSuppNF.ret (KESuppNF.pair (Rb := fun _ _ => True) hgs (kET _) fun _ _ _ _ h _ => h)) ?_
  refine KSuppNF.bind (Ra := fun _ o => ∀ v, o = some v → GsWFW (k + 1) v.2.2)
    (KSuppNF.appLiftC
      (Ra := fun _ (z : (liftTy (Pt := Pt) (e2eTrInTy ℓ)).denote) => GsWFW k z.1)
      (KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_))
      ((drTrSendStage_ghost hk q Δ qep).conseq
        (fun _ hp => by obtain ⟨_, _, h⟩ := hp; exact h) (fun _ _ _ h => h))
      (fun _ _ _ _ _ h => h)) ?_
  · cases ρ with
    | cons x ρ => exact hp.2
  refine KSuppNF.bind
    (Ra := fun _ (j : (sendJoinedTy ℓ Pt).denote) =>
      GsWFW (k + 1) j.2.1 ∧ ∀ v, j.1 = some v → GsWFW (k + 1) v.2.2)
    (KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)) ?_
  · cases ρ with
    | cons o ρ => cases ρ with
      | cons x ρ => exact ⟨gsWFW_succ hp.1.2, hp.2⟩
  · exact finishHaltedSendBody_gs (q := q) fun ρ hp => by
      cases ρ with
      | cons j ρ => exact hp.2

/-- **The tracker-halted `chall` arm advances the ghost invariant** (as `haltedDrTrArm_ghost`). -/
theorem haltedDrChArm_ghost {k : ℕ} (hk : k + 1 ≤ 2 ^ 144)
    (hsmp : (KI).smp = _root_.ReductionDsl.atomicBaseSamplers ℓ Pt) (q Δ qep : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {Pre : Env Γ → Prop}
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (chArg : Expr KO Γ (.prod .bool (.prod _root_.ReductionDsl.PlainT
      (.prod _root_.ReductionDsl.PlainT (.opt _root_.ReductionDsl.BV512)))))
    (hgs : KESuppNF S ℓ MP w hw A Pre gsE (fun _ g => GsWFW k g)) :
    KSuppNF S ℓ MP w hw A Pre (haltedDrChArmC KI hsmp q Δ qep gsE shE chArg)
      (fun _ y => GsWFW (k + 1) y.2.1) := by
  unfold haltedDrChArmC
  refine KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (Ty.prod (sessHTy ℓ Pt) _)).denote) =>
      GsWFW k x.1)
    (KSuppNF.ret (KESuppNF.pair (Rb := fun _ _ => True) hgs (kET _) fun _ _ _ _ h _ => h)) ?_
  refine KSuppNF.bind (Ra := fun _ o => ∀ v, o = some v → GsWFW (k + 1) v.2.2)
    (KSuppNF.appLiftC
      (Ra := fun _ (z : (liftTy (Pt := Pt) (e2eChInTy ℓ)).denote) => GsWFW k z.1)
      (KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_))
      ((drChSendStage_ghost hk q Δ qep).conseq
        (fun _ hp => by obtain ⟨_, _, h⟩ := hp; exact h) (fun _ _ _ h => h))
      (fun _ _ _ _ _ h => h)) ?_
  · cases ρ with
    | cons x ρ => exact hp.2
  refine KSuppNF.bind
    (Ra := fun _ (j : (sendJoinedTy ℓ Pt).denote) =>
      GsWFW (k + 1) j.2.1 ∧ ∀ v, j.1 = some v → GsWFW (k + 1) v.2.2)
    (KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)) ?_
  · cases ρ with
    | cons o ρ => cases ρ with
      | cons x ρ => exact ⟨gsWFW_succ hp.1.2, hp.2⟩
  · exact finishHaltedSendBody_gs (q := q) fun ρ hp => by
      cases ρ with
      | cons j ρ => exact hp.2

/-- **Wire bound of the lifted `drChSendStageC`** (as `drTrSendStage_wire`). -/
theorem drChSendStage_wire (hwire : DrSendWireHyp S ℓ Pt MP w hw A) (q Δ qep : ℕ)
    {P : Env _ → Prop} :
    KSuppNF S ℓ MP w hw A P
      (liftE2ECoinComp KI rfl (drChSendStageC (ℓ := ℓ) MP.P MP.sp.C MP.sp.K MP.sp.decT
        MP.sp.encT q Δ qep))
      (fun _ o => ∀ v, o = some v → v.2.1.length ≤ 2 * ℓ + 130000) := by
  unfold drChSendStageC
  refine KSuppNF.ite (Rb := fun _ _ => True) (kET _) ?_ ?_
  · exact KSuppNF.ret (KESuppNF.none fun _ _ v hv => by cases hv)
  · refine KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
    refine KSuppNF.caseOpt (Re := fun _ _ => True) (kET _) ?_ ?_
    · exact KSuppNF.ret (KESuppNF.none fun _ _ v hv => by cases hv)
    · refine KSuppNF.ite (Rb := fun _ _ => True) (kET _) ?_ ?_
      · exact KSuppNF.ret (KESuppNF.none fun _ _ v hv => by cases hv)
      refine KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
      refine KSuppNF.bind
        (Ra := fun _ (y : (liftTy (Pt := Pt) (.prod CryptoVerification.E2E.Costed.GhostStT
          (CryptoVerification.E2E.Costed.B 32))).denote) => y.2.length ≤ 2 * ℓ + 130000) ?_ ?_
      · rw [liftE2ECoinComp_wk1Comp _ rfl]
        exact (KSuppNF.wk1Comp (drSendStageCall_wire (P := fun _ => True) hwire)).conseq
          (fun _ _ => trivial) (fun _ _ _ h => h)
      refine KSuppNF.ret (KESuppNF.some (KESuppNF.pair
        (Rb := fun _ (z : (liftTy (Pt := Pt) (.prod (CryptoVerification.E2E.Costed.B 32)
          (Computational.Proofs.E2E.Dsl.M2Interfaces.e2eGsTy ℓ))).denote) =>
            z.1.length ≤ 2 * ℓ + 130000) (kET _)
        (KESuppNF.pair
          (Ra := fun _ (x : (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.B 32)).denote) =>
            x.length ≤ 2 * ℓ + 130000)
          (KESuppNF.of_qFree rfl fun ρ hp => ?_) (kET _) fun _ _ _ _ h _ => h)
        fun _ _ _ _ _ h v hv => by cases hv; exact h))
      cases ρ with
      | cons y ρ => exact hp.2

end Stage

/-- **The tracker-halted `chall` arm preserves KindReach clause 5** on the session tracker
(as `HaltedKindDrTrFinishSem.haltedDrTrArm_cl5'`). -/
theorem haltedDrChArm_cl5' [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w)
    (hsmp : (KI).smp = _root_.ReductionDsl.atomicBaseSamplers ℓ Pt) (q Δ qep : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {Pre : Env Γ → Prop}
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (chArg : Expr KO Γ (.prod .bool (.prod _root_.ReductionDsl.PlainT
      (.prod _root_.ReductionDsl.PlainT (.opt _root_.ReductionDsl.BV512)))))
    (hsh : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre shE
      (fun _ sh => SessCl5 sh)) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre
      (haltedDrChArmC KI hsmp q Δ qep gsE shE chArg)
      (fun _ y => SessCl5 y.2.2) := by
  unfold haltedDrChArmC
  refine KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (Ty.prod (sessHTy ℓ Pt) _)).denote) =>
      SessCl5 x.2.1)
    (KSuppNF.ret (KESuppNF.pair
      (Rb := fun _ (z : (Ty.prod (sessHTy ℓ Pt) _).denote) => SessCl5 z.1) (kET _)
      (KESuppNF.pair hsh (kET _) fun _ _ _ _ h _ => h)
      fun _ _ _ _ _ h => h)) ?_
  refine KSuppNF.bind (Ra := fun _ o => ∀ v, o = some v → v.2.1.length ≤ 2 * ℓ + 130000)
    (KSuppNF.appLiftC (Ra := fun _ _ => True) (kT _)
      (drChSendStage_wire (fun P e => drSend_wire hWin (cap := cap) (P := P) e) q Δ qep)
      (fun _ _ _ _ _ h => h)) ?_
  refine KSuppNF.bind
    (Ra := fun _ (j : (sendJoinedTy ℓ Pt).denote) =>
      SessCl5 j.2.2.1 ∧ ∀ v, j.1 = some v → v.2.1.length ≤ 2 * ℓ + 130000)
    (KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)) ?_
  · cases ρ with
    | cons o ρ => cases ρ with
      | cons x ρ => exact ⟨hp.1.2, hp.2⟩
  · exact finishHaltedSendBody_cl5 hWin q fun ρ hp => by
      cases ρ with
      | cons j ρ => exact hp.2

/-- **Combined `transmit` arm triple** in the `hTr` shape of
`HaltedKindStepWalk.stepGenC_KSuppNF_of_arms`: the concrete step op
`(stOps ℓ MP).trArmC KI rfl q qep` (= `haltedDrTrStepC`) maps `GsWFW k` on the game state and
`SessCl5` on the session tracker to `GsWFW (k+1)` and `SessCl5` on the outputs. -/
theorem haltedDrTrStep_gs_cl5 [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {k : ℕ}
    (hk : k + 1 ≤ 2 ^ 144) (q qep : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {Pre : Env Γ → Prop}
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (trArg : Expr KO Γ (.prod .bool (.prod _root_.ReductionDsl.PlainT
      (.opt _root_.ReductionDsl.BV512))))
    (hgs : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre gsE
      (fun _ g => GsWFW k g))
    (hsh : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre shE
      (fun _ sh => SessCl5 sh)) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre
      ((haltedDrStepOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).trArmC KI rfl q qep
        gsE shE trArg)
      (fun _ y => GsWFW (k + 1) y.2.1 ∧ SessCl5 y.2.2) :=
  KSuppNF.and (haltedDrTrArm_ghost hk rfl q (2 + 1) qep gsE shE trArg hgs)
    (haltedDrTrArm_cl5' hWin rfl q (2 + 1) qep gsE shE trArg hsh)

/-- **Combined `chall` arm triple** in the `hCh` shape of
`HaltedKindStepWalk.stepGenC_KSuppNF_of_arms` (`(stOps ℓ MP).chArmC KI rfl q qep` =
`haltedDrChStepC`). -/
theorem haltedDrChStep_gs_cl5 [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {k : ℕ}
    (hk : k + 1 ≤ 2 ^ 144) (q qep : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {Pre : Env Γ → Prop}
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (chArg : Expr KO Γ (.prod .bool (.prod _root_.ReductionDsl.PlainT
      (.prod _root_.ReductionDsl.PlainT (.opt _root_.ReductionDsl.BV512)))))
    (hgs : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre gsE
      (fun _ g => GsWFW k g))
    (hsh : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre shE
      (fun _ sh => SessCl5 sh)) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre
      ((haltedDrStepOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).chArmC KI rfl q qep
        gsE shE chArg)
      (fun _ y => GsWFW (k + 1) y.2.1 ∧ SessCl5 y.2.2) :=
  KSuppNF.and (haltedDrChArm_ghost hk rfl q (2 + 1) qep gsE shE chArg hgs)
    (haltedDrChArm_cl5' hWin rfl q (2 + 1) qep gsE shE chArg hsh)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrChReach
