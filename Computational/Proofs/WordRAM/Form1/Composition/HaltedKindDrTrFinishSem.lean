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
-- proof-setup: allow-public-import (`finishHaltedSendBodyC`, `sendJoinedTy` in exported signatures)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppAns
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrSem
-- proof-setup: allow-public-import (`liftDrC`, `drOO`, `drIe`, `drHooks` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem
-- proof-setup: allow-public-import (`drSendC` in exported signatures)
public import Computational.Proofs.E2E.Dsl.DrSessionSimSend
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppLift
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppRen
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendSem

/-!
# KindReach clause 5 across the DR transmit finish (`HaltedKindDrTrFinishSem`, `#66` Track B)

Untrusted, proofs only.

NF support facts (`KSuppNF`, at `A := compKindAnsPred … cap`) for the tracker half of the DR
transmit arm:

* `stepKemFailSend_v1`: the halted tracker send step `stepKemFailSendAtomicC` preserves
  `TrV1OK` (both V1 braid states `≤ 2 ^ 17` bytes). The only new V1 state is the `.spqrBraidSend`
  answer, whose `2 ^ 20`-bit guard cap gives `< 2 ^ 17` bytes.
* `finishHaltedSendBody_cl5`: `finishHaltedSendBodyC` maps a session tracker satisfying
  `SessCl5` (KindReach clause 5 for one session) and a send-stage output whose wire is
  `≤ 2 ℓ + 130000` bytes to a session tracker satisfying `SessCl5`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrFinishSem

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Comp Env Expr Ty atomicE2EOps atomicSig e2eKeyIndTargetIface)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KSuppNF KESuppNF)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (kemTrackT kemCoinsT
  kemSentEntryT e2eEmbed trMk stepPostKemSendE stepKemFailSendC stepKemFailSendPairC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr (KESuppNF.of_qFree
  KESuppNF.letE KESuppNF.snd)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong (KESuppNF.pair
  KESuppNF.caseOpt KSuppNF.ret KSuppNF.caseOpt KSuppNF.ite)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KSuppNF.bind)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppAns (KESuppNF.tabledOp_ans)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrSem (sat_cap_some_fst_bytes
  v1_len_le_of_cap20 wire_len_le_of_msgEncodeCap)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (sessHTy stepKemFailSendAtomicC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps (finishHaltedSendBodyC sendJoinedTy
  haltedDrTrArmC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux (appLiftC gsAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux (drTrSendStageC drSendStageCallC
  drSendInOracleCtx wkSend6Ren e2eTrInTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2ECoinComp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftCtx)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem (drOO drIe drHooks liftDrC)
open Computational.Proofs.E2E.Dsl.DrSessionSimSend (drSendC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppLift (KSuppNF.lift_wk1Comp
  liftE2ECoinComp_renComp liftE2ECoinComp_wk1Comp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendSem (drSend_wire)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppLift (KSuppNF.appLiftC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppRen (KSuppNF.renComp KSuppNF.wk1Comp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr (KESuppNF.none
  KESuppNF.some)

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w cap : ℕ}

set_option hygiene false in
/-- Local abbreviation for the E2E op set (section-variable capture). -/
local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

set_option hygiene false in
/-- Local abbreviation for the source interface (section-variable capture). -/
local notation "KI" => e2eKeyIndTargetIface S ℓ Pt

set_option hygiene false in
/-- Local abbreviation for the V1 braid-state pair type. -/
local notation "StT" => Ty.prod (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32)
  (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32)

/-- Both V1 braid states of a tracker are `≤ 2 ^ 17` bytes (KindReach clause 5, tracker half). -/
@[expose] def TrV1OK (tr : (kemTrackT ℓ Pt).denote) : Prop :=
  tr.2.2.1.1.length ≤ 2 ^ 17 ∧ tr.2.2.1.2.length ≤ 2 ^ 17

/-- KindReach clause 5 for one session tracker. -/
@[expose] def SessCl5 (sh : (sessHTy ℓ Pt).denote) : Prop :=
  TrV1OK sh.1 ∧ ∀ e ∈ sh.2, e.1.length ≤ 2 * ℓ + 130000

omit [BitCodec Pt] in
theorem sessCl5_iff (sh : (sessHTy ℓ Pt).denote) :
    SessCl5 sh ↔ (sh.1.2.2.1.1.length ≤ 2 ^ 17 ∧ sh.1.2.2.1.2.length ≤ 2 ^ 17) ∧
      ∀ e ∈ sh.2, e.1.length ≤ 2 * ℓ + 130000 :=
  Iff.rfl

/-- Trivial post for any computation. -/
private theorem kT {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (c : Comp KO KI Γ t) : KSuppNF S ℓ MP w hw A P c (fun _ _ => True) := fun _ _ _ _ => trivial

/-- Trivial post for any expression. -/
private theorem kET {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr KO Γ t) : KESuppNF S ℓ MP w hw A P e (fun _ _ => True) := fun _ _ _ _ => trivial

/-- `trMk` carries `TrV1OK` from its `st` component alone. -/
private theorem trMk_v1 {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (e : Expr KO Γ _root_.ReductionDsl.U64) (c : Expr KO Γ (kemCoinsT ℓ Pt))
    (st : Expr KO Γ (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)))
    (sb : Expr KO Γ (.list (kemSentEntryT ℓ Pt)))
    (sc : Expr KO Γ (.prod (.tbl .nat) (.tbl .nat)))
    (cd : Expr KO Γ (.opt (.prod _root_.ReductionDsl.BV512 _root_.ReductionDsl.BV256)))
    (hst : KESuppNF S ℓ MP w hw A P st
      (fun _ s => s.1.length ≤ 2 ^ 17 ∧ s.2.length ≤ 2 ^ 17)) :
    KESuppNF S ℓ MP w hw A P (trMk e c st sb sc cd) (fun _ y => TrV1OK y) :=
  KESuppNF.pair
    (Rb := fun _ (z : (Ty.prod (kemCoinsT ℓ Pt) (Ty.prod StT _)).denote) =>
      z.2.1.1.length ≤ 2 ^ 17 ∧ z.2.1.2.length ≤ 2 ^ 17) (kET e)
    (KESuppNF.pair (Rb := fun _ (z : (Ty.prod StT _).denote) =>
      z.1.1.length ≤ 2 ^ 17 ∧ z.1.2.length ≤ 2 ^ 17) (kET c)
      (KESuppNF.pair hst (kET _) fun _ _ _ _ h _ => h) fun _ _ _ _ _ h => h)
    fun _ _ _ _ _ h => h

/-- **`stepPostKemSendE` preserves `TrV1OK`** on both output trackers. -/
theorem stepPostKemSend_v1 [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) (q : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    {Pre : Env Γ → Prop} (trE : Expr KO Γ (kemTrackT ℓ Pt)) (qBE : Expr KO Γ .bool)
    (rqE : Expr KO Γ _root_.ReductionDsl.BV512)
    (candE : Expr KO Γ (.opt (.prod _root_.ReductionDsl.BV512 _root_.ReductionDsl.BV256)))
    (htr : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre trE
      (fun _ tr => TrV1OK tr)) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre
      (stepPostKemSendE (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) q
        trE qBE rqE candE)
      (fun _ y => TrV1OK y.1 ∧ TrV1OK y.2) := by
  unfold stepPostKemSendE
  refine KESuppNF.letE (Ra := fun _ (x : (Ty.prod (kemTrackT ℓ Pt) _).denote) => TrV1OK x.1)
    (KESuppNF.pair htr (kET _) fun _ _ _ _ h _ => h) ?_
  refine KESuppNF.caseOpt
    (Re := fun _ (o : Option ((_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32).denote × _)) =>
      ∀ v₁ r, o = some (v₁, r) → 9 * v₁.length + 1 ≤ 2 ^ 20) ?_ ?_ ?_
  · refine KESuppNF.snd ?_
    refine KESuppNF.tabledOp_ans hWin _ rfl _ (by exact trivial) (kET _) ?_
    intro ρ x _ _ y hy v₁ r hv
    exact sat_cap_some_fst_bytes (hy rfl).2 hv
  · refine KESuppNF.pair (trMk_v1 _ _ _ _ _ _ (KESuppNF.of_qFree rfl fun ρ hp => ?_))
      (trMk_v1 _ _ _ _ _ _ (KESuppNF.of_qFree rfl fun ρ hp => ?_)) fun _ _ _ _ h1 h2 => ⟨h1, h2⟩
    · cases ρ with
      | cons x ρ => exact hp.1.2
    · cases ρ with
      | cons x ρ => exact hp.1.2
  · refine KESuppNF.pair (trMk_v1 _ _ _ _ _ _ (KESuppNF.of_qFree rfl fun ρ hp => ?_))
      (trMk_v1 _ _ _ _ _ _ (KESuppNF.of_qFree rfl fun ρ hp => ?_)) fun _ _ _ _ h1 h2 => ⟨h1, h2⟩
    · cases ρ with
      | cons v ρ =>
        cases ρ with
        | cons x ρ =>
          have hv := v1_len_le_of_cap20 (hp.2 v.1 v.2 rfl)
          obtain ⟨h1, h2⟩ := hp.1.2
          obtain ⟨tr, qb, rq, cd⟩ := x
          cases qb
          · exact ⟨hv, h2⟩
          · exact ⟨h1, hv⟩
    · cases ρ with
      | cons v ρ =>
        cases ρ with
        | cons x ρ => exact hp.1.2

/-- **`stepKemFailSendAtomicC` preserves `TrV1OK`.** -/
theorem stepKemFailSend_v1 [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) (q : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    {Pre : Env Γ → Prop} (trE : Expr KO Γ (kemTrackT ℓ Pt)) (qBE : Expr KO Γ .bool)
    (rqE : Expr KO Γ _root_.ReductionDsl.BV512)
    (htr : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre trE
      (fun _ tr => TrV1OK tr)) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre
      (stepKemFailSendAtomicC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) q (I := KI) trE qBE rqE)
      (fun _ y => TrV1OK y.2) := by
  unfold stepKemFailSendAtomicC stepKemFailSendC stepKemFailSendPairC
  refine KSuppNF.bind
    (Ra := fun _ (y : (Ty.prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt)).denote) =>
      TrV1OK y.1 ∧ TrV1OK y.2) ?_ ?_
  · refine KSuppNF.bind (Ra := fun _ (x : (Ty.prod (kemTrackT ℓ Pt) _).denote) => TrV1OK x.1)
      (KSuppNF.ret (KESuppNF.pair htr (kET _) fun _ _ _ _ h _ => h)) ?_
    refine KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
    refine KSuppNF.ret (stepPostKemSend_v1 hWin q _ _ _ _ (KESuppNF.of_qFree rfl fun ρ hp => ?_))
    cases ρ with
    | cons c ρ =>
      cases ρ with
      | cons x ρ => exact hp.1.2
  · refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)
    cases ρ with
    | cons p ρ =>
      obtain ⟨_, h1, h2⟩ := hp
      obtain ⟨⟨e, c, st, sb, sc, cd⟩, t2⟩ := p
      cases cd with
      | none => exact h1
      | some _ => exact h2

/-- **`finishHaltedSendBodyC` preserves KindReach clause 5** on the session tracker, given that the
send-stage output's wire (`v.2.1`) is `≤ 2 ℓ + 130000` bytes (the `drSend_wire` bound, kept as a
hypothesis). -/
theorem finishHaltedSendBody_cl5 [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) (q : ℕ)
    {Δctx : List (Ty (atomicSig ℓ Pt))} {Pre : Env (sendJoinedTy ℓ Pt :: Δctx) → Prop}
    (hPre : ∀ ρ, Pre ρ → SessCl5 (envHd ρ).2.2.1 ∧
      ∀ v, (envHd ρ).1 = some v → v.2.1.length ≤ 2 * ℓ + 130000) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre
      (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) KI q (Δctx := Δctx))
      (fun _ y => SessCl5 y.2.2) := by
  unfold finishHaltedSendBodyC
  refine KSuppNF.caseOpt (Re := fun (ρ : Env (sendJoinedTy ℓ Pt :: Δctx)) o => o = (envHd ρ).1)
    (KESuppNF.of_qFree rfl fun ρ _ => by cases ρ; rfl) ?_ ?_
  · refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)
    cases ρ with
    | cons x ρ => exact (hPre _ hp.1).1
  · refine KSuppNF.bind
      (Ra := fun _ (y : (Ty.prod Ty.bool (kemTrackT ℓ Pt)).denote) => TrV1OK y.2)
      (stepKemFailSend_v1 hWin q _ _ _ (KESuppNF.of_qFree rfl fun ρ hp => ?_)) ?_
    · cases ρ with
      | cons v ρ =>
        cases ρ with
        | cons x ρ => exact (hPre _ hp.1).1.1
    · refine KSuppNF.ite (Rb := fun _ _ => True) (kET _) ?_ ?_
      · refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)
        cases ρ with
        | cons y ρ =>
          cases ρ with
          | cons v ρ =>
            cases ρ with
            | cons x ρ => exact ⟨hp.1.2, (hPre _ hp.1.1.1).1.2⟩
      · refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)
        cases ρ with
        | cons y ρ =>
          cases ρ with
          | cons v ρ =>
            cases ρ with
            | cons x ρ =>
              obtain ⟨⟨⟨hx, hvx⟩, hy⟩, -⟩ := hp
              obtain ⟨hcl, hw⟩ := hPre _ hx
              refine ⟨hy, fun e he => ?_⟩
              rcases List.mem_cons.1 he with rfl | he
              · exact hw v hvx.symm
              · exact hcl.2 e he

/-- **The tracker-halted `transmit` arm preserves KindReach clause 5** on the session tracker,
given the stage wire bound `hstage` (every `some` output of the lifted `drTrSendStageC` carries a
wire of `≤ 2 ℓ + 130000` bytes). -/
theorem haltedDrTrArm_cl5 [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w)
    (hsmp : (KI).smp = _root_.ReductionDsl.atomicBaseSamplers ℓ Pt) (q Δ qep : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {Pre : Env Γ → Prop}
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (trArg : Expr KO Γ (.prod .bool (.prod _root_.ReductionDsl.PlainT
      (.opt _root_.ReductionDsl.BV512))))
    (hsh : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre shE
      (fun _ sh => SessCl5 sh))
    (hstage : ∀ P' : Env (Ty.prod (gsAtomicTy ℓ Pt) (Ty.prod (sessHTy ℓ Pt)
        (.prod .bool (.prod _root_.ReductionDsl.PlainT (.opt _root_.ReductionDsl.BV512)))) :: Γ)
          → Prop,
      KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P'
        (appLiftC KI hsmp (drTrSendStageC MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q Δ qep)
          (.pair (.fst .v0) (.snd (.snd .v0))))
        (fun _ o => ∀ v, o = some v → v.2.1.length ≤ 2 * ℓ + 130000)) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre
      (haltedDrTrArmC KI hsmp q Δ qep gsE shE trArg)
      (fun _ y => SessCl5 y.2.2) := by
  unfold haltedDrTrArmC
  refine KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (Ty.prod (sessHTy ℓ Pt) _)).denote) =>
      SessCl5 x.2.1)
    (KSuppNF.ret (KESuppNF.pair
      (Rb := fun _ (z : (Ty.prod (sessHTy ℓ Pt) _).denote) => SessCl5 z.1) (kET _)
      (KESuppNF.pair hsh (kET _) fun _ _ _ _ h _ => h)
      fun _ _ _ _ _ h => h)) ?_
  refine KSuppNF.bind (hstage _) ?_
  refine KSuppNF.bind
    (Ra := fun _ (j : (sendJoinedTy ℓ Pt).denote) =>
      SessCl5 j.2.2.1 ∧ ∀ v, j.1 = some v → v.2.1.length ≤ 2 * ℓ + 130000)
    (KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)) ?_
  · cases ρ with
    | cons o ρ =>
      cases ρ with
      | cons x ρ => exact ⟨hp.1.2, hp.2⟩
  · exact finishHaltedSendBody_cl5 hWin q fun ρ hp => by
      cases ρ with
      | cons j ρ => exact hp.2

/-- The DR-send wire bound, in the shape of `HaltedKindDrSendSem.drSend_wire`. -/
@[expose] def DrSendWireHyp (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw : 0 < w) (A : AnsPred (compKindIface S ℓ Pt MP w hw)) : Prop :=
  ∀ {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (P : Env (liftCtx (Pt := Pt) Γ) → Prop)
    (e : Expr (drOO ℓ MP) Γ (.prod CryptoVerification.E2E.Costed.GhostStT
      (.prod CryptoVerification.E2E.Costed.PlainT CryptoVerification.E2E.Costed.BV512))),
    KSuppNF S ℓ MP w hw A P (liftDrC S ℓ MP (drSendC (drHooks ℓ MP) (drIe ℓ) e))
      (fun _ y => y.2.length ≤ 2 * ℓ + 130000)

/-- **Wire bound of the lifted DR send call** used inside `drTrSendStageC`. -/
theorem drSendStageCall_wire {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    (hwire : DrSendWireHyp S ℓ Pt MP w hw A) {P : Env _ → Prop} :
    KSuppNF S ℓ MP w hw A P
      (liftE2ECoinComp KI rfl (drSendStageCallC (ℓ := ℓ) MP.P MP.sp.C MP.sp.K MP.sp.decT
        MP.sp.encT))
      (fun _ y => y.2.length ≤ 2 * ℓ + 130000) := by
  unfold drSendStageCallC
  refine KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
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
  refine KSuppNF.renComp wkSend6Ren (P := fun _ => True)
    (R := fun _ (y : (liftTy (Pt := Pt) (.prod CryptoVerification.E2E.Costed.GhostStT
      (CryptoVerification.E2E.Costed.B 32))).denote) => y.2.length ≤ 2 * ℓ + 130000) ?_ ?_
  · unfold drSendInOracleCtx
    exact hwire (Γ := Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux.e2eOracleSendCtx ℓ)
      (fun _ => True) _
  intro ρ' _
  match ρ' with
  | .cons a (.cons b (.cons c (.cons d (.cons e (.cons f _))))) =>
    refine ⟨.cons a (.cons b (.cons c (.cons d (.cons e (.cons f .nil))))), trivial,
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

/-- **Wire bound of the lifted `drTrSendStageC`**: every `some` output carries a wire of
`≤ 2 ℓ + 130000` bytes. -/
theorem drTrSendStage_wire {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    (hwire : DrSendWireHyp S ℓ Pt MP w hw A) (q Δ qep : ℕ) {P : Env _ → Prop} :
    KSuppNF S ℓ MP w hw A P
      (liftE2ECoinComp KI rfl (drTrSendStageC (ℓ := ℓ) MP.P MP.sp.C MP.sp.K MP.sp.decT
        MP.sp.encT q Δ qep))
      (fun _ o => ∀ v, o = some v → v.2.1.length ≤ 2 * ℓ + 130000) := by
  unfold drTrSendStageC
  refine KSuppNF.ite (Rb := fun _ _ => True) (kET _) ?_ ?_
  · exact KSuppNF.ret (KESuppNF.none fun _ _ v hv => by cases hv)
  · refine KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
    refine KSuppNF.caseOpt (Re := fun _ _ => True) (kET _) ?_ ?_
    · exact KSuppNF.ret (KESuppNF.none fun _ _ v hv => by cases hv)
    · refine KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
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

/-- **The tracker-halted `transmit` arm preserves KindReach clause 5**, unconditionally on the
stage (the wire bound is discharged by `drSend_wire`). -/
theorem haltedDrTrArm_cl5' [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w)
    (hsmp : (KI).smp = _root_.ReductionDsl.atomicBaseSamplers ℓ Pt) (q Δ qep : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {Pre : Env Γ → Prop}
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (trArg : Expr KO Γ (.prod .bool (.prod _root_.ReductionDsl.PlainT
      (.opt _root_.ReductionDsl.BV512))))
    (hsh : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre shE
      (fun _ sh => SessCl5 sh)) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre
      (haltedDrTrArmC KI hsmp q Δ qep gsE shE trArg)
      (fun _ y => SessCl5 y.2.2) :=
  haltedDrTrArm_cl5 hWin hsmp q Δ qep gsE shE trArg hsh fun _ =>
    KSuppNF.appLiftC (Ra := fun _ _ => True) (kT _)
      (drTrSendStage_wire (fun P e => drSend_wire hWin (cap := cap) (P := P) e) q Δ qep)
      (fun _ _ _ _ _ h => h)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrFinishSem
