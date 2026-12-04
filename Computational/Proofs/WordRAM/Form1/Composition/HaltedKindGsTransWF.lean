/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KSuppNF`, `KESuppNF`, `compKindAnsPred` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp
-- proof-setup: allow-public-import (`GsTransWF` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWFDef
-- proof-setup: allow-public-import (`drOO` in exported helper signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem
-- proof-setup: allow-public-import (`DrSendWireHyp` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrFinishSem
-- proof-setup: allow-public-import (`e2eGsTy`, `e2eEpMgmtE`, `e2eRecordE`, `e2eDeleteE`, `e2eAcceptE` in exported helper signatures)
public import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
-- proof-setup: allow-public-import (`liftE2EExpr`, `liftE2ECoinComp` in exported helper signatures)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
-- proof-setup: allow-public-import (`finishHaltedSendBodyC`, `sendJoinedTy`, `haltedDrTrArmC`, `haltedDrChArmC` in exported statements)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps
-- proof-setup: allow-public-import (`gsAtomicTy`, `haltedDrDlArmC`, `haltedDrIjArmC`, `haltedDrCrArmC` in exported statements)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppLift
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppRen
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpDl

/-!
# `gs.trans` ciphertext bound across the halted DR arms (`HaltedKindGsTransWF`, #66 Track B)

Untrusted, proofs only. `GsTransWF ℓ gs`: every record of the game-state transcript `gs.trans`
carries a ciphertext of at most `2 ℓ + 130000` bytes. Each of the five halted DR arms
(`haltedDrTrArmC`, `haltedDrChArmC`, `haltedDrDlArmC`, `haltedDrIjArmC`, `haltedDrCrArmC`) maps an
input game state satisfying `GsTransWF` to an output game state satisfying `GsTransWF`:

* only `e2eRecordE` (transmit / challenge arms) prepends a record, and its ciphertext is the
  send-stage wire, bounded by `drSendStageCall_wire` (`drSend_wire`); the remaining records are the
  `mapB q` image of `take q trans` with the ciphertext slot unchanged;
* `e2eEpMgmtE` / `e2eLeakE` / `e2eGsSetWin` / `e2eAfterCorrAllowedE` leave `trans` unchanged;
* `e2eDeleteE` / `e2eAcceptE` filter `take q trans` (every output record is an input record).

No adversary-controlled value is ever written into `trans`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWF

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWFDef (GsTransWF)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Comp Env Expr Sig Ty Var atomicE2EOps atomicSig e2eKeyIndTargetIface)
open _root_.CryptoGames.SM (pGet pSet posIdx posTy sendsInE maxOptE)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eAcceptE e2eDeleteE e2eEpMgmtE
  e2eGsB e2eGsChall e2eGsComp e2eGsCorrs e2eGsEpoch e2eGsIdx e2eGsLeaks e2eGsMaxAcc e2eGsMk
  e2eGsSt e2eGsTL e2eGsTrans e2eGsTy e2eGsWin e2eLeakE e2eRecComp e2eRecCt e2eRecMk e2eRecMsg
  e2eRecPos e2eRecordE e2eRecTy)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drDlArmC drIjArmC drCrArmC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2ECoinComp liftE2EExpr)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux (appLiftC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy haltedDrDlArmC
  haltedDrIjArmC haltedDrCrArmC dlCoreUnlifted ijCoreUnlifted crCoreUnlifted runLiftedDlCore
  runLiftedIjCore runLiftedCrCore wk5Ren wk6Ren e2eDlArgT e2eTTop e2eR1T e2eR2T e2eR3T)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps (finishHaltedSendBodyC haltedDrTrArmC
  haltedDrChArmC sendJoinedTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux (drTrSendStageC drChSendStageC
  e2eTrInTy e2eChInTy e2eCoinsBadT e2eSendCallInTy)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (sessHTy)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KESuppNF KSuppNF
  env_eta_cons)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong (KESuppNF.pair
  KSuppNF.caseOpt KSuppNF.ite KSuppNF.ret)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr (KESuppNF.none
  KESuppNF.of_qFree)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppLift (KSuppNF.appLiftC
  liftE2ECoinComp_wk1Comp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppRen (KSuppNF.wk1Comp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem (drOO)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem (get_wk6Ren)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendSem (drSend_wire)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrFinishSem (DrSendWireHyp
  drSendStageCall_wire)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpDl (KESuppNF.pair_reassoc
  get_wk5Ren)

/-! ## §1. The invariant and value-level preservation lemmas -/

-- `GsTransWF` is defined once, in `HaltedKindGsTransWFDef` (same namespace).

section ValueLemmas

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

omit [BitCodec Pt] in
private theorem eval_lift_letE_pair {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {a b c : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    (ea : Expr (drOO ℓ MP) Γ a) (eb : Expr (drOO ℓ MP) Γ b)
    (body : Expr (drOO ℓ MP) (.prod a b :: Γ) c) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    (liftE2EExpr (Pt := Pt) (.letE (.pair ea eb) body)).eval ρ =
      (liftE2EExpr (Pt := Pt) body).eval
        (.cons (t := liftTy (Pt := Pt) (.prod a b))
          ((liftE2EExpr (Pt := Pt) ea).eval ρ, (liftE2EExpr (Pt := Pt) eb).eval ρ) ρ) := rfl

private theorem foldr_filter_mem {α : Type} (p : α → List α → Bool) :
    ∀ ys : List α,
      ∀ z ∈ ys.foldr (fun x acc => if p x acc = true then x :: acc else acc) [], z ∈ ys
  | [] => fun _ h => nomatch h
  | x :: ys => by
    have ih := foldr_filter_mem p ys
    dsimp only [List.foldr]
    split_ifs
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (ih z hz)
    · exact fun z hz => List.mem_cons_of_mem x (ih z hz)

omit [BitCodec Pt] in
/-- `e2eEpMgmtE` leaves `trans` unchanged, so it preserves `GsTransWF`. -/
theorem gsTransWF_epMgmt {P : SignalPqxdh.Primitives} {C : CryptoGames.LibsignalSession.Crypto}
    {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} (Δ qep : ℕ)
    (s : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ (e2eGsTy ℓ))
    (p bad : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ .bool)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hs : GsTransWF ℓ ((liftE2EExpr s).eval ρ))
    (s1 : (gsAtomicTy ℓ Pt).denote)
    (h : (liftE2EExpr (Pt := Pt) (e2eEpMgmtE Δ qep s p bad)).eval ρ = some s1) :
    GsTransWF ℓ s1 := by
  unfold e2eEpMgmtE at h
  simp only [sendsInE, pGet, pSet, e2eLeakE, maxOptE, _root_.CryptoGames.SM.maxN,
    _root_.CryptoGames.SM.leN, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin,
    e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks,
    e2eGsCorrs, Expr.v0, Expr.v1, liftE2EExpr, liftVar, Expr.eval, Env.get] at h
  generalize (liftE2EExpr s).eval ρ = g at hs h
  generalize (liftE2EExpr p).eval ρ = pb at h
  obtain ⟨⟨stA, stB⟩, b, win, ⟨eA, eB⟩, ⟨iA, iB⟩, tl, tr, ch, co, ma, lk, cr⟩ := g
  change Option ℕ at tl
  simp only at h
  cases pb <;> cases tl <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  all_goals repeat' split at h
  all_goals simp only [Option.some.injEq, reduceCtorEq] at h
  all_goals subst h
  all_goals exact hs

omit [BitCodec Pt] in
/-- `e2eRecordE` preserves `GsTransWF` when the recorded ciphertext fits: the new head record
carries `ct`, and the tail is the `mapB q` image of `take q trans` with each ciphertext unchanged. -/
theorem gsTransWF_record {P : SignalPqxdh.Primitives} {C : CryptoGames.LibsignalSession.Crypto}
    {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} (q Δ : ℕ)
    (s : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ (e2eGsTy ℓ))
    (p : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ .bool)
    (st' : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ
      (CryptoVerification.E2E.Costed.GhostStT (ℓ := ℓ)))
    (pos : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ posTy)
    (msg : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ
      (CryptoVerification.E2E.Costed.PlainT (ℓ := ℓ)))
    (ct : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ
      (CryptoVerification.E2E.Costed.B (ℓ := ℓ) 32))
    (isChall : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ .bool)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hs : GsTransWF ℓ ((liftE2EExpr s).eval ρ))
    (hct : ((liftE2EExpr ct).eval ρ).length ≤ 2 * ℓ + 130000) :
    GsTransWF ℓ ((liftE2EExpr (Pt := Pt) (e2eRecordE q Δ s p st' pos msg ct isChall)).eval ρ) := by
  unfold e2eRecordE
  simp only [pSet, posIdx, e2eRecMk, e2eRecPos, e2eRecMsg, e2eRecCt, e2eRecComp, e2eGsMk, e2eGsSt,
    e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp,
    e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, Expr.v0, Expr.v1, Expr.v2, liftE2EExpr, liftVar,
    Expr.eval, Env.get]
  generalize (liftE2EExpr s).eval ρ = g at hs ⊢
  generalize (liftE2EExpr ct).eval ρ = cv at hct ⊢
  intro r hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact hct
  · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
    exact hs r0 (List.mem_of_mem_take hr0)

omit [BitCodec Pt] in
/-- `e2eDeleteE` preserves `GsTransWF` (its `trans` is a filter of `take q trans`). -/
theorem gsTransWF_delete {MP : ModelPrimArgs ℓ Pt} (q : ℕ)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (sE : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (posE : Expr (drOO ℓ MP) Γ posTy)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hgs0 : GsTransWF ℓ ((liftE2EExpr (Pt := Pt) sE).eval ρ)) :
    GsTransWF ℓ ((liftE2EExpr (Pt := Pt) (e2eDeleteE q sE posE)).eval ρ) := by
  unfold e2eDeleteE
  rw [eval_lift_letE_pair]
  generalize (liftE2EExpr (Pt := Pt) sE).eval ρ = s0 at hgs0 ⊢
  generalize (liftE2EExpr (Pt := Pt) posE).eval ρ = pos0
  dsimp only [e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL,
    e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
    liftE2EExpr, Expr.eval, Expr.v0, Expr.v1, Expr.v2, liftVar, Env.get]
  intro r hr
  exact hgs0 r (List.mem_of_mem_take (foldr_filter_mem _ _ r hr))

omit [BitCodec Pt] in
/-- `e2eAcceptE` preserves `GsTransWF` (its `trans` is that of `e2eDeleteE`). -/
theorem gsTransWF_accept {MP : ModelPrimArgs ℓ Pt} (q : ℕ)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (sE : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (pE : Expr (drOO ℓ MP) Γ .bool)
    (stE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.GhostStT)
    (posE : Expr (drOO ℓ MP) Γ posTy) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hgs0 : GsTransWF ℓ ((liftE2EExpr (Pt := Pt) sE).eval ρ)) :
    GsTransWF ℓ ((liftE2EExpr (Pt := Pt) (e2eAcceptE q sE pE stE posE)).eval ρ) := by
  have hd := gsTransWF_delete q sE posE ρ hgs0
  unfold e2eAcceptE
  rw [eval_lift_letE_pair]
  exact hd

end ValueLemmas

/-! ## §2. Send arms (transmit / challenge) -/

section SendArms

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}

set_option hygiene false in
local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

set_option hygiene false in
local notation "KI" => e2eKeyIndTargetIface S ℓ Pt

private theorem kT {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (c : Comp KO KI Γ t) : KSuppNF S ℓ MP w hw A P c (fun _ _ => True) := fun _ _ _ _ => trivial

private theorem kET {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr KO Γ t) : KESuppNF S ℓ MP w hw A P e (fun _ _ => True) := fun _ _ _ _ => trivial

omit [BitCodec Pt] in
private theorem eval_lift_some_pair3
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {a b c : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    (ea : Expr (drOO ℓ MP) Γ a) (eb : Expr (drOO ℓ MP) Γ b) (ec : Expr (drOO ℓ MP) Γ c)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) {v}
    (hv : (liftE2EExpr (Pt := Pt) (.some (.pair ea (.pair eb ec)))).eval ρ = some v) :
    v.2.2 = (liftE2EExpr (Pt := Pt) ec).eval ρ := by
  cases hv
  rfl

/-- `GsTransWF` across the lifted `drTrSendStageC`: every `some` output game state satisfies
`GsTransWF`, given the input one does. -/
theorem drTrSendStage_gsTransWF {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    (hwire : DrSendWireHyp S ℓ Pt MP w hw A) (q Δ qep : ℕ)
    {P : Env (liftCtx (Pt := Pt) [e2eTrInTy ℓ]) → Prop}
    (hP : ∀ ρ, P ρ → GsTransWF ℓ (envHd ρ).1) :
    KSuppNF S ℓ MP w hw A P
      (liftE2ECoinComp KI rfl (drTrSendStageC (ℓ := ℓ) MP.P MP.sp.C MP.sp.K MP.sp.decT
        MP.sp.encT q Δ qep))
      (fun _ o => ∀ v, o = some v → GsTransWF ℓ v.2.2) := by
  unfold drTrSendStageC
  refine KSuppNF.ite (Rb := fun _ _ => True) (kET _) ?_ ?_
  · exact KSuppNF.ret (KESuppNF.none fun _ _ v hv => by cases hv)
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
  refine KSuppNF.caseOpt
    (Re := fun _ o => ∀ s1, o = some s1 → GsTransWF ℓ s1)
    (KESuppNF.of_qFree rfl fun ρ hp s1 h => ?_) ?_ ?_
  · refine gsTransWF_epMgmt (Γ := [_, e2eTrInTy ℓ]) Δ qep (.fst .v1) (.fst (.snd .v1)) (.snd .v0)
      ρ ?_ s1 h
    rcases ρ with _ | ⟨c, _ | ⟨x, _ | _⟩⟩
    exact hP (.cons x .nil) hp.1.1
  · exact KSuppNF.ret (KESuppNF.none fun _ _ v hv => by cases hv)
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (y : (liftTy (Pt := Pt) (.prod CryptoVerification.E2E.Costed.GhostStT
      (CryptoVerification.E2E.Costed.B 32))).denote) => y.2.length ≤ 2 * ℓ + 130000) ?_ ?_
  · rw [liftE2ECoinComp_wk1Comp _ rfl]
    exact (KSuppNF.wk1Comp (drSendStageCall_wire (P := fun _ => True) hwire)).conseq
      (fun _ _ => trivial) (fun _ _ _ h => h)
  refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)
  rcases ρ with _ | ⟨y, _ | ⟨a, _ | ⟨s1, _ | ⟨c, _ | ⟨x, _ | _⟩⟩⟩⟩⟩
  intro v hv
  obtain rfl := Option.some.inj hv
  exact gsTransWF_record q Δ _ _ _ _ _ _ _ _ (hp.1.1.2 s1 rfl) hp.2

/-- `GsTransWF` across the lifted `drChSendStageC`. -/
theorem drChSendStage_gsTransWF {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    (hwire : DrSendWireHyp S ℓ Pt MP w hw A) (q Δ qep : ℕ) :
    KSuppNF S ℓ MP w hw A
      (fun ρ1 : Env [liftTy (Pt := Pt) (e2eChInTy ℓ)] => GsTransWF ℓ (envHd ρ1).1)
      (liftE2ECoinComp KI rfl
        (drChSendStageC (ℓ := ℓ) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q Δ qep))
      (fun _ o => ∀ v, o = some v → GsTransWF ℓ v.2.2) := by
  simp only [drChSendStageC, liftE2ECoinComp]
  refine KSuppNF.ite (Rb := fun _ _ => True) (kET _) ?_ ?_
  · exact KSuppNF.ret (KESuppNF.none fun _ _ _ hv => nomatch hv)
  · refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
    refine KSuppNF.caseOpt
      (Re := fun _ (o : Option (gsAtomicTy ℓ Pt).denote) => ∀ s1, o = some s1 → GsTransWF ℓ s1)
      (KESuppNF.of_qFree rfl fun ρ hp s1 hs1 => ?_) ?_ ?_
    · have hgs0 : GsTransWF ℓ
          ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
            (decT := MP.sp.decT) (encT := MP.sp.encT)
            (.fst (.v1 : Expr (drOO ℓ MP) [e2eCoinsBadT ℓ, e2eChInTy ℓ] (e2eChInTy ℓ)))).eval ρ) := by
        rw [env_eta_cons ρ, env_eta_cons (envTl ρ)]
        exact hp.1.1
      exact gsTransWF_epMgmt Δ qep (Γ := [e2eCoinsBadT ℓ, e2eChInTy ℓ])
        (.fst .v1) (.fst (.snd .v1)) (.snd .v0) ρ hgs0 s1 hs1
    · exact KSuppNF.ret (KESuppNF.none fun _ _ _ hv => nomatch hv)
    · refine KSuppNF.ite (Rb := fun _ _ => True) (kET _) ?_ ?_
      · exact KSuppNF.ret (KESuppNF.none fun _ _ _ hv => nomatch hv)
      · refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
        refine HaltedKindKSupp.KSuppNF.bind
          (Ra := fun _ (y : (liftTy (Pt := Pt)
              (.prod CryptoVerification.E2E.Costed.GhostStT
                (CryptoVerification.E2E.Costed.B 32))).denote) =>
            y.2.length ≤ 2 * ℓ + 130000) ?_ ?_
        · rw [liftE2ECoinComp_wk1Comp _ rfl]
          exact (KSuppNF.wk1Comp (drSendStageCall_wire hwire (P := fun _ => True))).conseq
            (fun _ _ => trivial) (fun _ _ _ h => h)
        · refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp v hv => ?_)
          rw [eval_lift_some_pair3 (MP := MP)
            (Γ := [.prod CryptoVerification.E2E.Costed.GhostStT (CryptoVerification.E2E.Costed.B 32),
              e2eSendCallInTy ℓ, e2eGsTy ℓ, e2eCoinsBadT ℓ, e2eChInTy ℓ])
            _ _ _ ρ hv]
          have hs1 : GsTransWF ℓ ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C)
              (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
              (.v2 : Expr (drOO ℓ MP)
                [.prod CryptoVerification.E2E.Costed.GhostStT (CryptoVerification.E2E.Costed.B 32),
                  e2eSendCallInTy ℓ, e2eGsTy ℓ, e2eCoinsBadT ℓ, e2eChInTy ℓ]
                (e2eGsTy ℓ))).eval ρ) := by
            rw [env_eta_cons ρ, env_eta_cons (envTl ρ), env_eta_cons (envTl (envTl ρ))]
            exact hp.1.1.1.2 (envHd (envTl (envTl ρ))) rfl
          have hct : ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
              (decT := MP.sp.decT) (encT := MP.sp.encT)
              (.snd (.v0 : Expr (drOO ℓ MP)
                [.prod CryptoVerification.E2E.Costed.GhostStT (CryptoVerification.E2E.Costed.B 32),
                  e2eSendCallInTy ℓ, e2eGsTy ℓ, e2eCoinsBadT ℓ, e2eChInTy ℓ] _))).eval ρ).length ≤
              2 * ℓ + 130000 := by
            rw [env_eta_cons ρ]
            exact hp.2
          exact gsTransWF_record q Δ
            (Γ := [.prod CryptoVerification.E2E.Costed.GhostStT (CryptoVerification.E2E.Costed.B 32),
              e2eSendCallInTy ℓ, e2eGsTy ℓ, e2eCoinsBadT ℓ, e2eChInTy ℓ])
            .v2 _ _ _ _ (.snd .v0) _ ρ hs1 hct

/-- `GsTransWF` across `finishHaltedSendBodyC` (shared by both send arms): the output game state
is either the input one or the stage's `some` game state. -/
theorem finishHaltedSendBody_gsTransWF {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    (q : ℕ) {Δctx : List (Ty (atomicSig ℓ Pt))} {Pre : Env (sendJoinedTy ℓ Pt :: Δctx) → Prop}
    (hPre : ∀ ρ, Pre ρ →
      (∀ v, (envHd ρ).1 = some v → GsTransWF ℓ v.2.2) ∧ GsTransWF ℓ (envHd ρ).2.1) :
    KSuppNF S ℓ MP w hw A Pre
      (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) KI q (Δctx := Δctx))
      (fun _ y => GsTransWF ℓ y.2.1) := by
  unfold finishHaltedSendBodyC
  refine KSuppNF.caseOpt (Re := fun (ρ : Env (sendJoinedTy ℓ Pt :: Δctx)) o => o = (envHd ρ).1)
    (KESuppNF.of_qFree rfl fun ρ _ => by cases ρ; rfl) ?_ ?_
  · refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)
    cases ρ with
    | cons x ρ => exact (hPre _ hp.1).2
  · refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
    refine KSuppNF.ite (Rb := fun _ _ => True) (kET _) ?_ ?_
    · refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)
      rcases ρ with _ | ⟨y, _ | ⟨v, _ | ⟨x, ρ⟩⟩⟩
      exact (hPre _ hp.1.1.1).2
    · refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)
      rcases ρ with _ | ⟨y, _ | ⟨v, _ | ⟨x, ρ⟩⟩⟩
      exact (hPre _ hp.1.1.1).1 v hp.1.1.2.symm

variable {hWin : RAMWordWindow w} {cap : ℕ}

set_option hygiene false in
local notation "KA" => compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap

/-- **Transmit arm**: `haltedDrTrArmC` preserves `GsTransWF`. -/
theorem trArmGsTransWF (q qep : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gsE : Expr KO Γ (gsAtomicTy ℓ Pt)} {shE : Expr KO Γ (sessHTy ℓ Pt)}
    (argE : Expr KO Γ (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.trArgAtomicTy ℓ Pt))
    (hin : KESuppNF S ℓ MP w (hwPos hWin) KA P (.pair gsE shE) (fun _ x => GsTransWF ℓ x.1)) :
    KSuppNF S ℓ MP w (hwPos hWin) KA P
      (haltedDrTrArmC KI rfl q (2 + 1) qep gsE shE argE)
      (fun _ y => GsTransWF ℓ y.2.1) := by
  unfold haltedDrTrArmC
  refine HaltedKindKSupp.KSuppNF.bind (KSuppNF.ret (KESuppNF.pair_reassoc argE hin)) ?_
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (o : (liftTy (Pt := Pt)
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux.e2eSendStageOutTy ℓ)).denote) =>
      ∀ v, o = some v → GsTransWF ℓ v.2.2)
    (KSuppNF.appLiftC
      (Ra := fun _ (x : (liftTy (Pt := Pt) (e2eTrInTy ℓ)).denote) => GsTransWF ℓ x.1)
      (KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_))
      (drTrSendStage_gsTransWF
        (fun P e => @drSend_wire S ℓ Pt _ MP w ⟨MP.sp.lam⟩ ⟨MP.sp.lam⟩ hWin cap _ P e)
        q (2 + 1) qep fun ρ1 h => ?_)
      (fun _ _ _ _ _ h => h)) ?_
  · rcases ρ with _ | ⟨x, ρ⟩
    exact hp.2
  · obtain ⟨_, _, h⟩ := h
    exact h
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (j : (sendJoinedTy ℓ Pt).denote) =>
      (∀ v, j.1 = some v → GsTransWF ℓ v.2.2) ∧ GsTransWF ℓ j.2.1)
    (KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)) ?_
  · rcases ρ with _ | ⟨o, _ | ⟨x, ρ⟩⟩
    exact ⟨hp.2, hp.1.2⟩
  exact finishHaltedSendBody_gsTransWF q fun _ hp => hp.2

/-- **Challenge arm**: `haltedDrChArmC` preserves `GsTransWF`. -/
theorem chArmGsTransWF (q qep : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gsE : Expr KO Γ (gsAtomicTy ℓ Pt)} {shE : Expr KO Γ (sessHTy ℓ Pt)}
    (argE : Expr KO Γ (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.chArgAtomicTy ℓ Pt))
    (hin : KESuppNF S ℓ MP w (hwPos hWin) KA P (.pair gsE shE) (fun _ x => GsTransWF ℓ x.1)) :
    KSuppNF S ℓ MP w (hwPos hWin) KA P
      (haltedDrChArmC KI rfl q (2 + 1) qep gsE shE argE)
      (fun _ y => GsTransWF ℓ y.2.1) := by
  unfold haltedDrChArmC
  refine HaltedKindKSupp.KSuppNF.bind (KSuppNF.ret (KESuppNF.pair_reassoc argE hin)) ?_
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (o : Option (BitVec 512 × (Bytes × (gsAtomicTy ℓ Pt).denote))) =>
      ∀ v, o = some v → GsTransWF ℓ v.2.2)
    (KSuppNF.appLiftC
      (Ra := fun _ (x : (liftTy (Pt := Pt) (e2eChInTy ℓ)).denote) => GsTransWF ℓ x.1)
      (KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => by
        rw [env_eta_cons ρ]
        exact hp.2))
      ((drChSendStage_gsTransWF
        (fun P e => @drSend_wire S ℓ Pt _ MP w ⟨MP.sp.lam⟩ ⟨MP.sp.lam⟩ hWin cap _ P e)
        q (2 + 1) qep).conseq
        (fun _ ⟨_, _, hx⟩ => hx) (fun _ _ _ h => h))
      fun _ _ _ _ _ h => h) ?_
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (j : (sendJoinedTy ℓ Pt).denote) =>
      (∀ v, j.1 = some v → GsTransWF ℓ v.2.2) ∧ GsTransWF ℓ j.2.1)
    (KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_))
    (finishHaltedSendBody_gsTransWF q fun _ hp => hp.2)
  have hgs : GsTransWF ℓ (envHd (envTl ρ)).1 := hp.1.2
  have ho := hp.2
  rw [env_eta_cons ρ, env_eta_cons (envTl ρ)]
  exact ⟨ho, hgs⟩

end SendArms

/-! ## §3. Receive arms (deliver / inject / corr) -/

section RecvArms

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  {w : ℕ} {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

set_option hygiene false in
local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

private theorem kT' {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (c : Comp KO (e2eKeyIndTargetIface S ℓ Pt) Γ t) :
    KSuppNF S ℓ MP w hw A P c (fun _ _ => True) := fun _ _ _ _ => trivial

private theorem kET' {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr KO Γ t) : KESuppNF S ℓ MP w hw A P e (fun _ _ => True) := fun _ _ _ _ => trivial

/-- `GsTransWF` across the lifted `dlCoreUnlifted`. -/
theorem dlCore_gsTransWF (q : ℕ) :
    KSuppNF S ℓ MP w hw A
      (fun ρ5 : Env (liftCtx (Pt := Pt) [e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) =>
        GsTransWF ℓ (envHd (envTl (envTl (envTl ρ5)))).1)
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (dlCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q))
      (fun _ y => GsTransWF ℓ y.2) := by
  simp only [dlCoreUnlifted, drDlArmC, liftE2ECoinComp]
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt)
        (liftTy (Pt := Pt) (e2eDlArgT ℓ))).denote) => GsTransWF ℓ x.1)
    (KESuppNF.of_qFree rfl fun ρ h => ?_) ?_
  · rw [env_eta_cons ρ, env_eta_cons (envTl ρ), env_eta_cons (envTl (envTl ρ)),
      env_eta_cons (envTl (envTl (envTl ρ)))]
    exact h
  refine KSuppNF.ite (Rb := fun _ _ => True) (kET' _) ?_ ?_
  · refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)
    rw [env_eta_cons ρ]
    exact hp.1.2
  · refine KSuppNF.caseOpt (Re := fun _ _ => True) (kET' _) ?_ ?_
    · refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)
      rw [env_eta_cons ρ]
      exact hp.1.1.2
    · refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kT' _) ?_
      refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kT' _) ?_
      refine KSuppNF.caseOpt (Re := fun _ _ => True) (kET' _) ?_ ?_
      · refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)
        rw [env_eta_cons ρ, env_eta_cons (envTl ρ), env_eta_cons (envTl (envTl ρ)),
          env_eta_cons (envTl (envTl (envTl ρ)))]
        exact hp.1.1.1.1.1.2
      · refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)
        have hhx : GsTransWF ℓ (envHd (envTl (envTl (envTl (envTl ρ))))).1 := hp.1.1.1.1.1.2
        rw [env_eta_cons ρ, env_eta_cons (envTl ρ), env_eta_cons (envTl (envTl ρ)),
          env_eta_cons (envTl (envTl (envTl ρ))),
          env_eta_cons (envTl (envTl (envTl (envTl ρ))))]
        exact gsTransWF_accept (MP := MP) q (.fst .v4) (.fst (.snd .v4)) (.fst .v0)
          (e2eRecPos .v3) _ hhx

/-- `runLiftedDlCore`: dummy-frame `ret` chain, then the `wk5Ren` transport of
`dlCore_gsTransWF`. -/
theorem runLiftedDlCore_gsTransWF (q : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gsE : Expr KO Γ (gsAtomicTy ℓ Pt)} {dlArgE : Expr KO Γ (.prod .bool (_root_.ReductionDsl.B 32))}
    (hgs : KESuppNF S ℓ MP w hw A P gsE (fun _ gs => GsTransWF ℓ gs)) :
    KSuppNF S ℓ MP w hw A P (runLiftedDlCore (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE dlArgE)
      (fun _ y => GsTransWF ℓ y.2) := by
  unfold runLiftedDlCore
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => GsTransWF ℓ x.1)
    (KESuppNF.pair (Ra := fun _ gs => GsTransWF ℓ gs)
      (Rb := fun _ _ => True) hgs (kET' dlArgE) fun _ _ _ _ h _ => h) ?_
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => GsTransWF ℓ x.1)
    (KESuppNF.of_qFree rfl fun ρ h => ?_) ?_
  · rw [env_eta_cons ρ]
    exact h.2
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => GsTransWF ℓ x.1)
    (KESuppNF.of_qFree rfl fun ρ h => ?_) ?_
  · rw [env_eta_cons ρ]
    exact h.2
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True)
    (KESuppNF.of_qFree rfl fun _ _ => trivial) ?_
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True)
    (KESuppNF.of_qFree rfl fun _ _ => trivial) ?_
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True)
    (KESuppNF.of_qFree rfl fun _ _ => trivial) ?_
  refine HaltedKindKSuppRen.KSuppNF.renComp wk5Ren (dlCore_gsTransWF q) fun ρ' h => ?_
  exact ⟨.cons (envHd ρ') (.cons (envHd (envTl ρ'))
    (.cons (envHd (envTl (envTl ρ')))
      (.cons (envHd (envTl (envTl (envTl ρ'))))
        (.cons (envHd (envTl (envTl (envTl (envTl ρ'))))) .nil)))),
    h.1.1.1.2, get_wk5Ren ρ', fun _ hy => hy⟩

/-- `GsTransWF` across the lifted `ijCoreUnlifted` (no receive semantics needed: the output game
state is the input one, its `setWin`, or its `e2eAcceptE`). -/
theorem ijCore_gsTransWF (q qep : ℕ) :
    KSuppNF S ℓ MP w hw A
      (fun ρ6 : Env (liftCtx (Pt := Pt) [e2eDlArgT ℓ, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ,
          e2eTTop ℓ]) =>
        GsTransWF ℓ (envHd (envTl (envTl (envTl (envTl ρ6))))).1)
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (ijCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q qep))
      (fun _ y => GsTransWF ℓ y.2) := by
  simp only [ijCoreUnlifted, drIjArmC, liftE2ECoinComp]
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (liftTy (Pt := Pt) (e2eDlArgT ℓ))).denote) =>
      GsTransWF ℓ x.1)
    (KESuppNF.of_qFree rfl fun ρ h => ?_) ?_
  · match ρ, h with
    | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))), h => exact h
  refine KSuppNF.ite (Rb := fun _ _ => True) (fun _ _ _ _ => trivial) ?_ ?_
  · refine KESuppNF.of_qFree rfl fun ρ h => ?_
    match ρ, h with
    | .cons _ _, ⟨⟨_, hx⟩, _⟩ => exact hx
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.caseOpt (Re := fun _ _ => True) (fun _ _ _ _ => trivial) ?_ ?_
  · refine KESuppNF.of_qFree rfl fun ρ h => ?_
    match ρ, h with
    | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨⟨⟨_, hx⟩, _⟩, _⟩, _⟩, _⟩ => exact hx
  refine KSuppNF.ite (Rb := fun _ _ => True) (fun _ _ _ _ => trivial) ?_ ?_
  · refine KESuppNF.of_qFree rfl fun ρ h => ?_
    match ρ, h with
    | .cons _ (.cons _ (.cons _ (.cons _ _))), ⟨⟨⟨⟨⟨⟨_, hx⟩, _⟩, _⟩, _⟩, _⟩, _⟩ => exact hx
  refine KSuppNF.ite (Rb := fun _ _ => True) (fun _ _ _ _ => trivial) ?_ ?_
  · refine KESuppNF.of_qFree rfl fun ρ h => ?_
    match ρ, h with
    | .cons v (.cons r1 (.cons r2 (.cons g3 ρr))),
        ⟨⟨⟨⟨⟨⟨⟨_, hx⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ =>
      exact gsTransWF_accept (MP := MP) q _ _ _ _ _ hx
  · refine KESuppNF.of_qFree rfl fun ρ h => ?_
    match ρ, h with
    | .cons _ (.cons _ (.cons _ (.cons _ _))), ⟨⟨⟨⟨⟨⟨⟨_, hx⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ => exact hx

/-- `runLiftedIjCore`: the dummy-frame `ret` chain, then the `wk6Ren` transport of
`ijCore_gsTransWF`. -/
theorem runLiftedIjCore_gsTransWF (q qep : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gsE : Expr KO Γ (gsAtomicTy ℓ Pt)} {ijArgE : Expr KO Γ (.prod .bool (_root_.ReductionDsl.B 32))}
    (hgs : KESuppNF S ℓ MP w hw A P gsE (fun _ gs => GsTransWF ℓ gs)) :
    KSuppNF S ℓ MP w hw A P (runLiftedIjCore (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE ijArgE)
      (fun _ y => GsTransWF ℓ y.2) := by
  unfold runLiftedIjCore
  have htr : KESuppNF S ℓ MP w hw A P ijArgE (fun _ _ => True) := fun _ _ _ _ => trivial
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (.prod .bool (_root_.ReductionDsl.B 32))).denote) =>
      GsTransWF ℓ x.1)
    (KESuppNF.pair hgs htr fun _ _ _ _ h _ => h) ?_
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => GsTransWF ℓ x.1)
    (KESuppNF.of_qFree rfl fun ρ h => ?_) ?_
  · match ρ, h with
    | .cons _ _, ⟨_, hx⟩ => exact hx
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => GsTransWF ℓ x.1)
    (KESuppNF.of_qFree rfl fun ρ h => ?_) ?_
  · match ρ, h with
    | .cons _ _, ⟨_, hx⟩ => exact hx
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True)
    (KESuppNF.of_qFree rfl fun _ _ => trivial) ?_
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True)
    (KESuppNF.of_qFree rfl fun _ _ => trivial) ?_
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True)
    (KESuppNF.of_qFree rfl fun _ _ => trivial) ?_
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True)
    (KESuppNF.of_qFree rfl fun _ _ => trivial) ?_
  refine HaltedKindKSuppRen.KSuppNF.renComp wk6Ren (ijCore_gsTransWF q qep) fun ρ' h => ?_
  match ρ', h with
  | .cons b (.cons r3 (.cons r2 (.cons r1 (.cons a2 (.cons a1 (.cons _ _)))))),
      ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, h3⟩, _⟩, _⟩, _⟩, _⟩ =>
    exact ⟨.cons b (.cons r3 (.cons r2 (.cons r1 (.cons a2 (.cons a1 .nil))))), h3,
      get_wk6Ren b r3 r2 r1 a2 a1 _, fun _ hy => hy⟩

set_option linter.unusedSimpArgs false in
/-- `GsTransWF` across the lifted `crCoreUnlifted` (`afterCorr` leaves `trans` unchanged). -/
theorem crCore_gsTransWF (q : ℕ) :
    KSuppNF S ℓ MP w hw A
      (fun ρ6 : Env (liftCtx (Pt := Pt) [.bool, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) =>
        GsTransWF ℓ (envHd (envTl (envTl (envTl (envTl ρ6))))).1)
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (crCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q))
      (fun _ y => GsTransWF ℓ y.2) := by
  simp only [crCoreUnlifted, drCrArmC, liftE2ECoinComp]
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) .bool).denote) => GsTransWF ℓ x.1)
    (KESuppNF.of_qFree rfl fun ρ h => ?_) ?_
  · match ρ, h with
    | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))), h => exact h
  refine KSuppNF.ite (Rb := fun _ _ => True) (fun _ _ _ _ => trivial) ?_ ?_
  · refine KESuppNF.of_qFree rfl fun ρ h => ?_
    match ρ, h with
    | .cons x _, ⟨⟨_, hx⟩, _⟩ =>
      simp only [liftE2EExpr, Expr.eval, Expr.v0, liftVar, ReductionDsl.Env.get]
      exact hx
  · refine KESuppNF.of_qFree rfl fun ρ h => ?_
    match ρ, h with
    | .cons ⟨⟨⟨gA, gB⟩, b, win, ⟨eA, eB⟩, ⟨iA, iB⟩, tL, trs, chall, comp, mx, leaks, corrs⟩, p⟩ _,
        ⟨⟨_, hx⟩, _⟩ =>
      simp only [liftE2EExpr, Expr.eval, e2eGsSt, Expr.v0, Expr.v1,
        Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eAfterCorrAllowedE, e2eLeakE,
        e2eGsMk, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall,
        e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, liftVar, ReductionDsl.Env.get]
      exact fun r hr => hx r hr

/-- `runLiftedCrCore`: the dummy-frame `ret` chain, then the `wk6Ren` transport of
`crCore_gsTransWF`. -/
theorem runLiftedCrCore_gsTransWF (q : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gsE : Expr KO Γ (gsAtomicTy ℓ Pt)} {crArgE : Expr KO Γ .bool}
    (hgs : KESuppNF S ℓ MP w hw A P gsE (fun _ gs => GsTransWF ℓ gs)) :
    KSuppNF S ℓ MP w hw A P (runLiftedCrCore (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE crArgE)
      (fun _ y => GsTransWF ℓ y.2) := by
  unfold runLiftedCrCore
  have htr : KESuppNF S ℓ MP w hw A P crArgE (fun _ _ => True) := fun _ _ _ _ => trivial
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) .bool).denote) => GsTransWF ℓ x.1)
    (KESuppNF.pair hgs htr fun _ _ _ _ h _ => h) ?_
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => GsTransWF ℓ x.1)
    (KESuppNF.of_qFree rfl fun ρ h => ?_) ?_
  · match ρ, h with
    | .cons _ _, ⟨_, hx⟩ => exact hx
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => GsTransWF ℓ x.1)
    (KESuppNF.of_qFree rfl fun ρ h => ?_) ?_
  · match ρ, h with
    | .cons _ _, ⟨_, hx⟩ => exact hx
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True)
    (KESuppNF.of_qFree rfl fun _ _ => trivial) ?_
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True)
    (KESuppNF.of_qFree rfl fun _ _ => trivial) ?_
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True)
    (KESuppNF.of_qFree rfl fun _ _ => trivial) ?_
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True)
    (KESuppNF.of_qFree rfl fun _ _ => trivial) ?_
  refine HaltedKindKSuppRen.KSuppNF.renComp wk6Ren (crCore_gsTransWF q) fun ρ' h => ?_
  match ρ', h with
  | .cons b (.cons r3 (.cons r2 (.cons r1 (.cons a2 (.cons a1 (.cons _ _)))))),
      ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, h3⟩, _⟩, _⟩, _⟩, _⟩ =>
    exact ⟨.cons b (.cons r3 (.cons r2 (.cons r1 (.cons a2 (.cons a1 .nil))))), h3,
      get_wk6Ren b r3 r2 r1 a2 a1 _, fun _ hy => hy⟩

end RecvArms

section RecvArmStmts

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}
  {hWin : RAMWordWindow w} {cap : ℕ}

set_option hygiene false in
local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

set_option hygiene false in
local notation "KA" => compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap

/-- **Deliver arm**: `haltedDrDlArmC` preserves `GsTransWF`. -/
theorem dlArmGsTransWF (q : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gsE : Expr KO Γ (gsAtomicTy ℓ Pt)} {shE : Expr KO Γ (sessHTy ℓ Pt)}
    (argE : Expr KO Γ (.prod .bool (_root_.ReductionDsl.B 32)))
    (hin : KESuppNF S ℓ MP w (hwPos hWin) KA P (.pair gsE shE) (fun _ x => GsTransWF ℓ x.1)) :
    KSuppNF S ℓ MP w (hwPos hWin) KA P
      (haltedDrDlArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE shE argE)
      (fun _ y => GsTransWF ℓ y.2.1) := by
  unfold haltedDrDlArmC
  refine HaltedKindKSupp.KSuppNF.bind
    (KSuppNF.ret (KESuppNF.pair_reassoc argE hin)) ?_
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True)
    (KSuppNF.ret fun _ _ _ _ => trivial) ?_
  refine HaltedKindKSupp.KSuppNF.bind
    (runLiftedDlCore_gsTransWF q (KESuppNF.of_qFree rfl fun ρ hp => ?_)) ?_
  · rw [env_eta_cons ρ, env_eta_cons (envTl ρ)]
    exact hp.1.2
  · refine KSuppNF.ret
      (KESuppNF.pair (Ra := fun _ _ => True)
        (Rb := fun _ (z : (Ty.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt)).denote) => GsTransWF ℓ z.1)
        (fun _ _ _ _ => trivial)
        (KESuppNF.pair (Ra := fun _ gs' => GsTransWF ℓ gs') (Rb := fun _ _ => True)
          (KESuppNF.of_qFree rfl fun ρ hp => ?_) (fun _ _ _ _ => trivial)
          fun _ _ _ _ h _ => h)
        fun _ _ _ _ _ h => h)
    rw [env_eta_cons ρ]
    exact hp.2

/-- **Inject arm**: `haltedDrIjArmC` preserves `GsTransWF`. -/
theorem ijArmGsTransWF (q qep : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gsE : Expr KO Γ (gsAtomicTy ℓ Pt)} {shE : Expr KO Γ (sessHTy ℓ Pt)}
    (argE : Expr KO Γ (.prod .bool (_root_.ReductionDsl.B 32)))
    (hin : KESuppNF S ℓ MP w (hwPos hWin) KA P (.pair gsE shE) (fun _ x => GsTransWF ℓ x.1)) :
    KSuppNF S ℓ MP w (hwPos hWin) KA P
      (haltedDrIjArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE argE)
      (fun _ y => GsTransWF ℓ y.2.1) := by
  unfold haltedDrIjArmC
  refine HaltedKindKSupp.KSuppNF.bind (KESuppNF.pair_reassoc argE hin) ?_
  refine HaltedKindKSupp.KSuppNF.bind
    (runLiftedIjCore_gsTransWF q qep (KESuppNF.of_qFree rfl fun ρ h => ?_)) ?_
  · match ρ, h with
    | .cons _ _, ⟨_, hx⟩ => exact hx
  refine KESuppNF.of_qFree rfl fun ρ h => ?_
  match ρ, h with
  | .cons _ (.cons _ _), ⟨_, hy⟩ => exact hy

/-- **Corr arm**: `haltedDrCrArmC` preserves `GsTransWF`. -/
theorem crArmGsTransWF (q : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gsE : Expr KO Γ (gsAtomicTy ℓ Pt)} {shE : Expr KO Γ (sessHTy ℓ Pt)}
    (argE : Expr KO Γ .bool)
    (hin : KESuppNF S ℓ MP w (hwPos hWin) KA P (.pair gsE shE) (fun _ x => GsTransWF ℓ x.1)) :
    KSuppNF S ℓ MP w (hwPos hWin) KA P
      (haltedDrCrArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE shE argE)
      (fun _ y => GsTransWF ℓ y.2.1) := by
  unfold haltedDrCrArmC
  refine HaltedKindKSupp.KSuppNF.bind (KESuppNF.pair_reassoc argE hin) ?_
  refine HaltedKindKSupp.KSuppNF.bind
    (runLiftedCrCore_gsTransWF q (KESuppNF.of_qFree rfl fun ρ h => ?_)) ?_
  · match ρ, h with
    | .cons _ _, ⟨_, hx⟩ => exact hx
  refine KESuppNF.of_qFree rfl fun ρ h => ?_
  match ρ, h with
  | .cons _ (.cons _ _), ⟨_, hy⟩ => exact hy

end RecvArmStmts

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWF
