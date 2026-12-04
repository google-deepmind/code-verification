/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`TrArmShp`, `gsShpK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp
-- proof-setup: allow-public-import (`GsMid` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpTr
-- proof-setup: allow-public-import (`DrSendWireHyp` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrFinishSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpTrSh
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpDl
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppLift
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppRen
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# `gs'` half of the transmit-arm shape and `TrArmShp` (`HaltedKindStepShpTrGs`, #66 Track B)

Untrusted, proofs only.

* `drTrSendStage_gsShp`: the lifted pre-tracker stage `drTrSendStageC` maps an input game state
  of shape `gsShpK k` to a `some` output whose game state, *if* `GsWFW (k + 1)`, has shape
  `gsShpK (k + 1)` (epoch management via P3b-1's `epMgmt_mid`, recording via `record_shp`).
* `trArmShp_of`: `TrArmShp`, combining the `gs'` walk with H-B's `sh'` half
  (`HaltedKindStepShpTrSh.finishHaltedSendBody_shShp`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpTrGs

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Setup keyIndSpec)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open CryptoVerification.E2E.Costed (e2eSig e2eOps)
open _root_.ReductionDsl (Comp Env Expr Iface Sig Ty atomicE2EOps atomicSig e2eKeyIndTargetIface)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (eq_of_mem_gsupp_retW)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl wireEval_renameM)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (lowerKindE
  lowerKindE_pair_nq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KSuppNF KESuppNF
  KSuppNF.bind)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr (KESuppNF.of_qFree
  KESuppNF.none KESuppNF.some eval_mem_supp_of_qFree mem_supp_of_qFree)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong (KESuppNF.pair
  KSuppNF.ret KSuppNF.caseOpt KSuppNF.ite)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppLift (KSuppNF.appLiftC
  liftE2ECoinComp_wk1Comp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppRen (KSuppNF.wk1Comp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendSem (drSend_wire)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrFinishSem (DrSendWireHyp
  drSendStageCall_wire)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem (GsWFW ShTrackWF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (kindUniformShp
  kindSessHShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (ArmShpIn ArmShpPost
  TrArmShp gsShpK gsWFW_sat_ghostSt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpTr (GsMid epMgmt_mid
  gsShpK_mono sat_prod cap_succ_le_succ record_shp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpTrSh
  (finishHaltedSendBody_shShp)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps (finishHaltedSendBodyC sendJoinedTy
  haltedDrTrArmC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux (appLiftC gsAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux (drTrSendStageC e2eTrInTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2ECoinComp liftE2EExpr)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftCtx)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eRecordE)

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}

set_option hygiene false in
/-- Local abbreviation for the E2E op set (section-variable capture). -/
local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

set_option hygiene false in
/-- Local abbreviation for the source interface (section-variable capture). -/
local notation "KI" => e2eKeyIndTargetIface S ℓ Pt

set_option hygiene false in
local notation "KT" => modelRawTbl ℓ Pt (keyIndSpec S) MP

/-! ## §1. Local helpers -/

/-- Trivial post for any computation. -/
private theorem kT {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (c : Comp KO KI Γ t) : KSuppNF S ℓ MP w hw A P c (fun _ _ => True) := fun _ _ _ _ => trivial

/-- Trivial post for any expression. -/
private theorem kET {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr KO Γ t) : KESuppNF S ℓ MP w hw A P e (fun _ _ => True) := fun _ _ _ _ => trivial

private theorem mem_gsupp_bind_of_mem {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {A : AnsPred I} {α β : Type} {oa : OracleComp (unifSpec + wireSpec I) α}
    {f : α → OracleComp (unifSpec + wireSpec I) β} {x : α} {y : β}
    (hx : x ∈ gsupp I A oa) (hy : y ∈ gsupp I A (f x)) : y ∈ gsupp I A (oa >>= f) := by
  simp only [gsupp, Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind, Option.elimM] at hx hy ⊢
  exact (mem_support_bind_iff _ _ _).2 ⟨some x, hx, hy⟩

omit [BitCodec Pt] in
private theorem encode_plain_length (x : List.Vector (BitVec 8) ℓ) :
    (BitCodec.encode x).length = 8 * ℓ := by
  obtain ⟨l, hl⟩ := x
  change (List.flatMap BitCodec.encode l).length = 8 * ℓ
  rw [List.length_flatMap]
  have : ∀ b : BitVec 8, (BitCodec.encode b).length = 8 := fun b => by simp [BitCodec.encode]
  simp only [this, List.map_const', List.sum_replicate, hl, smul_eq_mul]
  omega

/-- Every plaintext fits the `gsShpK` base slot. -/
private theorem sat_plain {L N : ℕ} (m : (_root_.ReductionDsl.PlainT (ℓ := ℓ) (Pt := Pt)).denote) :
    Sat (aEnc ℓ Pt) _root_.ReductionDsl.PlainT
      (kindUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) L N _) m := by
  refine ⟨show ℓ / 32 + 1 ≤ 2 * ℓ + 2 ^ 21 by omega, ?_⟩
  show (BitCodec.encode (α := List.Vector (BitVec 8) ℓ) m).length ≤ 18 * ℓ + 2 ^ 25
  rw [encode_plain_length]; omega

/-- A wire of `≤ 2 ℓ + 130000` bytes fits the `gsShpK` base slot. -/
private theorem sat_wire {L N : ℕ}
    (x : (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32).denote) (h : x.length ≤ 2 * ℓ + 130000) :
    Sat (aEnc ℓ Pt) (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32)
      (kindUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) L N _) x := by
  refine ⟨?_, ?_⟩
  · show (x.length + 32 - 1) / 32 ≤ 2 * ℓ + 2 ^ 21
    omega
  · show (aEnc ℓ Pt (.bytes 32) x).length ≤ 18 * ℓ + 2 ^ 25
    rw [aEnc_bytes_length]; omega

/-! ## §2. The lifted send stage -/

/-- **`gs'` shape of the lifted `drTrSendStageC`**: from an input game state of shape `gsShpK k`,
every `some` output's game state, if `GsWFW (k + 1)`, has shape `gsShpK (k + 1)`. -/
theorem drTrSendStage_gsShp {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    (hwire : DrSendWireHyp S ℓ Pt MP w hw A) (q Δ qep k : ℕ)
    (hk : k + 1 ≤ 2 ^ 144) {P : Env (liftCtx (Pt := Pt) [e2eTrInTy ℓ]) → Prop}
    (hP : ∀ ρ, P ρ → Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (envHd ρ).1) :
    KSuppNF S ℓ MP w hw A P
      (liftE2ECoinComp KI rfl (drTrSendStageC (ℓ := ℓ) MP.P MP.sp.C MP.sp.K MP.sp.decT
        MP.sp.encT q Δ qep))
      (fun _ o => ∀ v, o = some v → GsWFW (k + 1) v.2.2 →
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) v.2.2) := by
  unfold drTrSendStageC
  refine KSuppNF.ite (Rb := fun _ _ => True) (kET _) ?_ ?_
  · exact KSuppNF.ret (KESuppNF.none fun _ _ v hv => by cases hv)
  refine KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
  refine KSuppNF.caseOpt
    (Re := fun _ o => ∀ s1, o = some s1 → GsMid (ℓ := ℓ) (Pt := Pt) k s1)
    (KESuppNF.of_qFree rfl fun ρ hp s1 h => ?_) ?_ ?_
  · refine epMgmt_mid (Γ := [_, e2eTrInTy ℓ]) Δ qep k (.fst .v1) (.fst (.snd .v1)) (.snd .v0) ρ
      ?_ s1 h
    rcases ρ with _ | ⟨c, _ | ⟨x, _ | _⟩⟩
    exact hP (.cons x .nil) hp.1.1
  · exact KSuppNF.ret (KESuppNF.none fun _ _ v hv => by cases hv)
  refine KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
  refine KSuppNF.bind
    (Ra := fun _ (y : (liftTy (Pt := Pt) (.prod CryptoVerification.E2E.Costed.GhostStT
      (CryptoVerification.E2E.Costed.B 32))).denote) => y.2.length ≤ 2 * ℓ + 130000) ?_ ?_
  · rw [liftE2ECoinComp_wk1Comp _ rfl]
    exact (KSuppNF.wk1Comp (drSendStageCall_wire (P := fun _ => True) hwire)).conseq
      (fun _ _ => trivial) (fun _ _ _ h => h)
  refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)
  rcases ρ with _ | ⟨y, _ | ⟨a, _ | ⟨s1, _ | ⟨c, _ | ⟨x, _ | _⟩⟩⟩⟩⟩
  intro v hv hwf
  obtain rfl := Option.some.inj hv
  have hmid : GsMid (ℓ := ℓ) (Pt := Pt) k s1 := hp.1.1.2 s1 rfl
  refine record_shp q Δ k _ _ _ _ _ _ _ hmid ?_ (sat_plain _) (sat_wire _ hp.2) ?_
  · obtain ⟨hs, ⟨hiA, hiB⟩, -⟩ := hmid
    dsimp only [gsShpK, gsAtomicTy, liftTy,
      Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTy, kindUniformShp, sat_prod] at hs
    obtain ⟨-, -, -, hep, -⟩ := hs
    simp only [Sat] at hep
    show Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) _root_.CryptoGames.SM.posTy)
      (kindUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) 0 (k + 1 + 2 ^ 32) _)
      ((x.2.1, ((if x.2.1 = true then s1.2.2.2.1.2 else s1.2.2.2.1.1),
      (if x.2.1 = true then s1.2.2.2.2.1.2 else s1.2.2.2.2.1.1) + 1)) :
        (liftTy (Pt := Pt) _root_.CryptoGames.SM.posTy).denote)
    generalize x.2.1 = b
    cases b
    · exact ⟨trivial, hep.1, cap_succ_le_succ hiA⟩
    · exact ⟨trivial, hep.2, cap_succ_le_succ hiB⟩
  · exact ⟨gsWFW_sat_ghostSt hk hwf.1, gsWFW_sat_ghostSt hk hwf.2⟩

/-! ## §3. The post-stage finish and `TrArmShp` -/

/-- **`gs'` shape across `finishHaltedSendBodyC`**: the output game state is either the input one
(shape `gsShpK k`, enlarged to `k + 1`) or the stage's `some` game state (shape `gsShpK (k + 1)`
under `GsWFW (k + 1)`). -/
theorem finishHaltedSendBody_gsShp {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    (q k : ℕ) {Δctx : List (Ty (atomicSig ℓ Pt))} {Pre : Env (sendJoinedTy ℓ Pt :: Δctx) → Prop}
    (hPre : ∀ ρ, Pre ρ →
      (∀ v, (envHd ρ).1 = some v → GsWFW (k + 1) v.2.2 →
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) v.2.2) ∧
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (envHd ρ).2.1) :
    KSuppNF S ℓ MP w hw A Pre
      (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) KI q (Δctx := Δctx))
      (fun _ y => GsWFW (k + 1) y.2.1 →
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) y.2.1) := by
  unfold finishHaltedSendBodyC
  refine KSuppNF.caseOpt (Re := fun (ρ : Env (sendJoinedTy ℓ Pt :: Δctx)) o => o = (envHd ρ).1)
    (KESuppNF.of_qFree rfl fun ρ _ => by cases ρ; rfl) ?_ ?_
  · refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)
    cases ρ with
    | cons x ρ => exact fun _ => gsShpK_mono (Nat.le_succ k) _ (hPre _ hp.1).2
  · refine KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
    refine KSuppNF.ite (Rb := fun _ _ => True) (kET _) ?_ ?_
    · refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)
      rcases ρ with _ | ⟨y, _ | ⟨v, _ | ⟨x, ρ⟩⟩⟩
      exact fun _ => gsShpK_mono (Nat.le_succ k) _ (hPre _ hp.1.1.1).2
    · refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)
      rcases ρ with _ | ⟨y, _ | ⟨v, _ | ⟨x, ρ⟩⟩⟩
      exact (hPre _ hp.1.1.1).1 v hp.1.1.2.symm

/-- **Transmit arm shape (`TrArmShp`)**: the `gs'` half (`drTrSendStage_gsShp` +
`finishHaltedSendBody_gsShp`) and the `sh'` half (`finishHaltedSendBody_shShp`). -/
theorem trArmShp [Inhabited Pt] [Zero Pt] {hWin : RAMWordWindow w} {cap : ℕ} :
    TrArmShp S ℓ Pt MP w hWin cap := by
  intro k q qep _ hk Γ P gsE shE argE hin
  unfold haltedDrTrArmC
  refine KSuppNF.bind (KSuppNF.ret (HaltedKindStepShpDl.KESuppNF.pair_reassoc argE hin)) ?_
  refine KSuppNF.bind
    (Ra := fun _ (o : (liftTy (Pt := Pt)
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux.e2eSendStageOutTy ℓ)).denote) =>
      ∀ v, o = some v → GsWFW (k + 1) v.2.2 →
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) v.2.2)
    (KSuppNF.appLiftC
      (Ra := fun _ (x : (liftTy (Pt := Pt) (e2eTrInTy ℓ)).denote) =>
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) x.1)
      (KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_))
      (drTrSendStage_gsShp (fun P e => drSend_wire hWin (cap := cap) (P := P) e) q (2 + 1) qep k
        hk fun ρ1 h => ?_)
      (fun _ _ _ _ _ h => h)) ?_
  · rcases ρ with _ | ⟨x, ρ⟩
    exact hp.2.1.1
  · obtain ⟨_, _, h⟩ := h
    exact h
  refine KSuppNF.bind
    (Ra := fun _ (j : (sendJoinedTy ℓ Pt).denote) =>
      ((∀ v, j.1 = some v → GsWFW (k + 1) v.2.2 →
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) v.2.2) ∧
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) j.2.1) ∧
      (Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ k) j.2.2.1 ∧ ShTrackWF ℓ j.2.2.1))
    (KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)) ?_
  · rcases ρ with _ | ⟨o, _ | ⟨x, ρ⟩⟩
    exact ⟨⟨hp.2, hp.1.2.1.1⟩, hp.1.2.2⟩
  exact KSuppNF.and
    (finishHaltedSendBody_gsShp q k fun ρ hp => hp.2.1)
    (finishHaltedSendBody_shShp hWin q k fun ρ hp => hp.2.2)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpTrGs
