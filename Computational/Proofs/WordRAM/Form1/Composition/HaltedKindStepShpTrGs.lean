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
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-! # `gs'` half of the transmit-arm shape and `TrArmShp` (`HaltedKindStepShpTrGs`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpTrGs

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Comp Env Expr Ty atomicE2EOps atomicSig e2eKeyIndTargetIface)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KSuppNF KESuppNF KSuppNF.bind)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr (KESuppNF.of_qFree
  KESuppNF.none)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong (KSuppNF.ret KSuppNF.caseOpt
  KSuppNF.ite)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppLift (KSuppNF.appLiftC
  liftE2ECoinComp_wk1Comp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppRen (KSuppNF.wk1Comp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendSem (drSend_wire)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrFinishSem (DrSendWireHyp
  drSendStageCall_wire)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem (GsWFW ShTrackWF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (kindUniformShp kindSessHShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (TrArmShp gsShpK
  gsWFW_sat_ghostSt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpTr (GsMid epMgmt_mid
  gsShpK_mono sat_prod cap_succ_le_succ record_shp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpTrSh
  (finishHaltedSendBody_shShp)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps (finishHaltedSendBodyC sendJoinedTy
  haltedDrTrArmC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux (gsAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux (drTrSendStageC e2eTrInTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2ECoinComp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftCtx)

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
private theorem encode_plain_length (x : List.Vector (BitVec 8) ℓ) :
    (BitCodec.encode x).length = 8 * ℓ := by
  obtain ⟨l, hl⟩ := x
  change (List.flatMap BitCodec.encode l).length = 8 * ℓ
  rw [List.length_flatMap]
  have : ∀ b : BitVec 8, (BitCodec.encode b).length = 8 := fun b => by simp [BitCodec.encode]
  simp only [this, List.map_const', List.sum_replicate, hl, smul_eq_mul]; omega

private theorem sat_plain {L N : ℕ} (m : (_root_.ReductionDsl.PlainT (ℓ := ℓ) (Pt := Pt)).denote) :
    Sat (aEnc ℓ Pt) _root_.ReductionDsl.PlainT
      (kindUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) L N _) m :=
  ⟨by show ℓ / 32 + 1 ≤ 2 * ℓ + 2 ^ 21; omega,
   by show (BitCodec.encode (α := List.Vector (BitVec 8) ℓ) m).length ≤ 18 * ℓ + 2 ^ 25
      rw [encode_plain_length]; omega⟩

private theorem sat_wire {L N : ℕ}
    (x : (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32).denote) (h : x.length ≤ 2 * ℓ + 130000) :
    Sat (aEnc ℓ Pt) (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32)
      (kindUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) L N _) x :=
  ⟨by show (x.length + 32 - 1) / 32 ≤ 2 * ℓ + 2 ^ 21; omega,
   by show (aEnc ℓ Pt (.bytes 32) x).length ≤ 18 * ℓ + 2 ^ 25; rw [aEnc_bytes_length]; omega⟩

private theorem drTrSendStage_gsShp {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    (hwire : DrSendWireHyp S ℓ Pt MP w hw A) (q Δ qep k : ℕ)
    (hk : k + 1 ≤ 2 ^ 144) {P : Env (liftCtx (Pt := Pt) [e2eTrInTy ℓ]) → Prop}
    (hP : ∀ ρ, P ρ → Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (envHd ρ).1) :
    KSuppNF S ℓ MP w hw A P
      (liftE2ECoinComp KI rfl (drTrSendStageC (ℓ := ℓ) MP.P MP.sp.C MP.sp.K MP.sp.decT
        MP.sp.encT q Δ qep))
      (fun _ o => ∀ v, o = some v → GsWFW (k + 1) v.2.2 →
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) v.2.2) := by
  unfold drTrSendStageC
  refine KSuppNF.ite (Rb := fun _ _ => True) (kET _)
    (KSuppNF.ret (KESuppNF.none fun _ _ _ hv => nomatch hv)) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
  refine KSuppNF.caseOpt (Re := fun _ o => ∀ s1, o = some s1 → GsMid (ℓ := ℓ) (Pt := Pt) k s1)
    (KESuppNF.of_qFree rfl fun ρ hp s1 h => ?_)
    (KSuppNF.ret (KESuppNF.none fun _ _ _ hv => nomatch hv)) ?_
  · refine epMgmt_mid (Γ := [_, e2eTrInTy ℓ]) Δ qep k (.fst .v1) (.fst (.snd .v1)) (.snd .v0) ρ ?_ s1 h
    rcases ρ with _ | ⟨_, _ | ⟨x, _ | _⟩⟩; exact hP (.cons x .nil) hp.1.1
  refine KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
  refine KSuppNF.bind
    (Ra := fun _ (y : (liftTy (Pt := Pt) (.prod CryptoVerification.E2E.Costed.GhostStT
      (CryptoVerification.E2E.Costed.B 32))).denote) => y.2.length ≤ 2 * ℓ + 130000)
    (by rw [liftE2ECoinComp_wk1Comp _ rfl]
        exact (KSuppNF.wk1Comp (drSendStageCall_wire (P := fun _ => True) hwire)).conseq
          (fun _ _ => trivial) (fun _ _ _ h => h)) ?_
  refine KSuppNF.ret (KESuppNF.of_qFree rfl fun
    | .cons _ (.cons _ (.cons s1 (.cons _ (.cons x .nil)))), hp, _, hv, hwf => ?_)
  obtain rfl := Option.some.inj hv
  have hmid : GsMid (ℓ := ℓ) (Pt := Pt) k s1 := hp.1.1.2 s1 rfl
  refine record_shp q Δ k _ _ _ _ _ _ _ hmid ?_ (sat_plain _) (sat_wire _ hp.2)
    ⟨gsWFW_sat_ghostSt hk hwf.1, gsWFW_sat_ghostSt hk hwf.2⟩
  obtain ⟨hs, ⟨hiA, hiB⟩, -⟩ := hmid
  dsimp only [gsShpK, gsAtomicTy, liftTy,
    Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTy, kindUniformShp, sat_prod] at hs
  obtain ⟨-, -, -, hep, -⟩ := hs; simp only [Sat] at hep
  show Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) _root_.CryptoGames.SM.posTy)
    (kindUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) 0 (k + 1 + 2 ^ 32) _)
    ((x.2.1, ((if x.2.1 = true then s1.2.2.2.1.2 else s1.2.2.2.1.1),
      (if x.2.1 = true then s1.2.2.2.2.1.2 else s1.2.2.2.2.1.1) + 1)) :
      (liftTy (Pt := Pt) _root_.CryptoGames.SM.posTy).denote)
  cases x.2.1
  · exact ⟨trivial, hep.1, cap_succ_le_succ hiA⟩
  · exact ⟨trivial, hep.2, cap_succ_le_succ hiB⟩

private theorem finishHaltedSendBody_gsShp {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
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
    (KESuppNF.of_qFree rfl fun | .cons _ _, _ => rfl)
    (KSuppNF.ret (KESuppNF.of_qFree rfl fun
      | .cons _ _, hp, _ => gsShpK_mono (Nat.le_succ k) _ (hPre _ hp.1).2)) ?_
  exact KSuppNF.bind (Ra := fun _ _ => True) (kT _) (KSuppNF.ite (Rb := fun _ _ => True) (kET _)
    (KSuppNF.ret (KESuppNF.of_qFree rfl fun
      | .cons _ (.cons _ (.cons _ _)), hp, _ => gsShpK_mono (Nat.le_succ k) _ (hPre _ hp.1.1.1).2))
    (KSuppNF.ret (KESuppNF.of_qFree rfl fun
      | .cons _ (.cons v (.cons _ _)), hp => (hPre _ hp.1.1.1).1 v hp.1.1.2.symm)))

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
      (KSuppNF.ret (KESuppNF.of_qFree rfl fun | .cons _ _, hp => hp.2.1.1))
      (drTrSendStage_gsShp (fun P e => drSend_wire hWin (cap := cap) (P := P) e) q (2 + 1) qep k
        hk fun _ ⟨_, _, h⟩ => h)
      (fun _ _ _ _ _ h => h)) ?_
  refine KSuppNF.bind
    (Ra := fun _ (j : (sendJoinedTy ℓ Pt).denote) =>
      ((∀ v, j.1 = some v → GsWFW (k + 1) v.2.2 →
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) v.2.2) ∧
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) j.2.1) ∧
      (Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ k) j.2.2.1 ∧ ShTrackWF ℓ j.2.2.1))
    (KSuppNF.ret (KESuppNF.of_qFree rfl fun | .cons _ (.cons _ _), hp => ⟨⟨hp.2, hp.1.2.1.1⟩, hp.1.2.2⟩)) ?_
  exact KSuppNF.and
    (finishHaltedSendBody_gsShp q k fun _ hp => hp.2.1)
    (finishHaltedSendBody_shShp hWin q k fun _ hp => hp.2.2)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpTrGs
