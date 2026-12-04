/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`ChArmShp`, `ArmShpIn`, `ArmShpPost`, `gsShpK`, `gsWFW_sat_ghostSt` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp
-- proof-setup: allow-public-import (`drOO` in exported `sat_e2eEpMgmtE` / `sat_e2eRecordE` signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem
-- proof-setup: allow-public-import (`e2eGsTy`, `e2eEpMgmtE`, `e2eRecordE` in exported helper signatures)
public import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
-- proof-setup: allow-public-import (`finishHaltedSendBodyC`, `sendJoinedTy` in exported `finishHaltedSendBody_shp` signature)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps
-- proof-setup: allow-public-import (`liftE2EExpr` in exported `sat_e2eEpMgmtE` / `sat_e2eRecordE` signatures)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
-- proof-setup: allow-public-import (`liftCtx`, `liftTy` in exported `sat_e2eEpMgmtE` / `sat_e2eRecordE` signatures)
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
-- proof-setup: allow-public-import (`gsAtomicTy` in exported helper signatures)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux
import Computational.Proofs.WordRAM.Compile.InlinePlainOps
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrFinishSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppAns
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppLift
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppRen
-- proof-setup: allow-public-import (`KemTailShp` in exported `stepPostKemSend_tailShp` / `stepKemFailSend_tailShp` signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpDl
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Challenge arm shape & shared send-arm helpers (`HaltedKindStepShpCh`, `#66` Track B)

Untrusted, proofs only. Proves `chArmShp : ChArmShp S ℓ Pt MP w hWin cap` for `haltedDrChArmC`,
together with the shared send-arm shape lemmas reused by `TrArmShp`:
* `EpMgmtShp`, `sat_e2eEpMgmtE`, and `sat_e2eRecordE` (value-level shape preservation across
  `e2eEpMgmtE` and `e2eRecordE`);
* `stepKemFailSend_tailShp` and `finishHaltedSendBody_shp` (shape walk of `finishHaltedSendBodyC`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpCh

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Comp Env Expr Sig Ty Var atomicE2EOps atomicSig e2eKeyIndTargetIface)
open _root_.CryptoGames.SM (leN maxN maxOptE orE pGet pSet posEpoch posIdx posTy sendsInE)
open Computational.Proofs.WordRAM.Compile.InlinePlainOps (encode_plain_length)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat sat_mono)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length ofCapAndNat)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar
  wk1Comp)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (e2eEmbed kemSentEntryT
  kemTrackT prependHonestWireE stepKemFailSendC stepKemFailSendPairC stepPostKemSendE trCandIsSomeE
  trE_c trE_cand trE_e trE_sendCtr trE_sentB trE_st trMk)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eCompContainsE e2eEpMgmtE e2eGsB
  e2eGsChall e2eGsComp e2eGsCorrs e2eGsEpoch e2eGsIdx e2eGsLeaks e2eGsMaxAcc e2eGsMk e2eGsSt
  e2eGsTL e2eGsTrans e2eGsTy e2eGsWin e2eLeakE e2eRecComp e2eRecCt e2eRecMk e2eRecMsg e2eRecPos
  e2eRecordE e2eSafeChE)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2ECoinComp liftE2EExpr)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux (appLiftC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps (finishHaltedSendBodyC haltedDrChArmC
  sendJoinedTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux (drChSendStageC drSendStageCallC
  e2eChInTy e2eCoinsBadT e2eSendCallInTy)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (prependHonestWireAtomicE sessHTy
  stepKemFailSendAtomicC)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (kindSessHShp
  kindUniformShp_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KESuppNF KSuppNF
  env_eta_cons)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppAns (KESuppNF.tabledOp_ans)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong (KESuppNF.caseOpt
  KESuppNF.pair KSuppNF.caseOpt KSuppNF.ite KSuppNF.ret)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr (KESuppNF.letE
  KESuppNF.none KESuppNF.of_qFree KESuppNF.snd)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppLift (KSuppNF.appLiftC
  liftE2ECoinComp_wk1Comp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppRen (KSuppNF.wk1Comp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem (drOO)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem (GsWFW ShTrackWF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendSem (drSend_wire)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrFinishSem (drSendStageCall_wire)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (ArmShpIn ArmShpPost
  ChArmShp gsShpK gsWFW_sat_ghostSt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpDl (KemTailShp
  kemTailShp_mono pair_armShpIn_reassoc sat_gsShpK_mono sat_kindSessHShp_of_tail_and_wf)

/-! ## §1. Bookkeeping shape lemmas (`e2eEpMgmtE` and `e2eRecordE`) -/

section SendBookkeepingShp

private theorem env_get_zero {S₀ : Sig} {Γ : List (Ty S₀)} {t : Ty S₀}
    (x : t.denote) (ρ : Env Γ) : (Env.cons x ρ).get .zero = x := rfl

private theorem env_get_succ {S₀ : Sig} {Γ : List (Ty S₀)} {t u : Ty S₀}
    (x : u.denote) (ρ : Env Γ) (v : Var Γ t) : (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

private theorem eval_lift_letE {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {a c : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    (ea : Expr (drOO ℓ MP) Γ a)
    (body : Expr (drOO ℓ MP) (a :: Γ) c) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    (liftE2EExpr (Pt := Pt) (.letE ea body)).eval ρ =
      (liftE2EExpr (Pt := Pt) body).eval
        (.cons (t := liftTy (Pt := Pt) a) ((liftE2EExpr (Pt := Pt) ea).eval ρ) ρ) := rfl

private theorem eval_lift_letE_pair {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {a b c : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    (ea : Expr (drOO ℓ MP) Γ a) (eb : Expr (drOO ℓ MP) Γ b)
    (body : Expr (drOO ℓ MP) (.prod a b :: Γ) c) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    (liftE2EExpr (Pt := Pt) (.letE (.pair ea eb) body)).eval ρ =
      (liftE2EExpr (Pt := Pt) body).eval
        (.cons (t := liftTy (Pt := Pt) (.prod a b))
          ((liftE2EExpr (Pt := Pt) ea).eval ρ, (liftE2EExpr (Pt := Pt) eb).eval ρ) ρ) := rfl

/-- Shape of the intermediate game state `s1` produced by `e2eEpMgmtE` from a `gsShpK ℓ Pt k`
input: `epoch`, `tL`, and `leaks` advance to `k + 1`, while `idx` stays `≤ k + 2 ^ 32` and
`trans`, `chall`, `comp` stay at length `≤ k` (so `e2eRecordE` can increment `idx` by `1` and
prepend one entry to `trans`, `chall`, `comp` within `gsShpK ℓ Pt (k + 1)`). -/
@[expose] def EpMgmtShp (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (k : ℕ)
    (s1 : (gsAtomicTy ℓ Pt).denote) : Prop :=
  Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) s1 ∧
    (s1.2.2.2.2.1.1 ≤ k + 2 ^ 32 ∧ s1.2.2.2.2.1.2 ≤ k + 2 ^ 32) ∧
    s1.2.2.2.2.2.2.1.length ≤ k ∧
    s1.2.2.2.2.2.2.2.1.length ≤ k ∧
    s1.2.2.2.2.2.2.2.2.1.length ≤ k

private theorem epMgmtShp_of_gsShpK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {k : ℕ}
    {s0 : (gsAtomicTy ℓ Pt).denote}
    (hgs0 : Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) s0) :
    EpMgmtShp ℓ k s0 :=
  ⟨sat_gsShpK_mono (Nat.le_succ k) hgs0,
   ⟨hgs0.2.2.2.2.1.1, hgs0.2.2.2.2.1.2⟩,
   hgs0.2.2.2.2.2.2.1.1,
   hgs0.2.2.2.2.2.2.2.1.1,
   hgs0.2.2.2.2.2.2.2.2.1.1⟩

private theorem cond_ite_cases {α : Type} {P : α → Prop} (c : Bool) (a b : α)
    (ha : P a) (hb : P b) : P (if c = true then a else b) := by
  cases c
  · exact hb
  · exact ha

private theorem ite_none_some_eq {α : Type} (c : Bool) (a b : α)
    (h : (if c = true then none else some a) = some b) : a = b := by
  cases c
  · exact Option.some.inj h
  · cases h

private theorem ite_epMgmt_cases {α β : Type} {P : α → Prop}
    (c1 c2 c3 c4 : Bool) (f : β → α) (s0 sOut : α) (bLeak b0 : β)
    (hLeak : P (f bLeak)) (h0f : P (f b0)) (h0 : P s0)
    (heval : (if c1 = true then
        if c2 = true then none else some (f (if c3 = true then bLeak else b0))
      else
        if c4 = true then none else some s0) = some sOut) :
    P sOut := by
  cases c1
  · rw [← ite_none_some_eq c4 s0 sOut heval]; exact h0
  · rw [← ite_none_some_eq c2 _ sOut heval]
    cases c3
    · exact h0f
    · exact hLeak

private theorem succ_le_succ_k32 {x k : ℕ} (h : x ≤ k + 2 ^ 32) :
    x + 1 ≤ (k + 1) + 2 ^ 32 := by
  simpa only [Nat.add_right_comm k 1 (2 ^ 32)] using Nat.succ_le_succ h

private theorem le_succ_k32 {x k : ℕ} (h : x ≤ k + 2 ^ 32) :
    x ≤ (k + 1) + 2 ^ 32 :=
  Nat.le_trans h (Nat.add_le_add_right (Nat.le_succ k) (2 ^ 32))

private theorem eval_lift_maxOptE {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (oE : Expr (drOO ℓ MP) Γ (.opt .nat)) (nE : Expr (drOO ℓ MP) Γ .nat)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) {k : ℕ}
    (ho : Sat (aEnc ℓ Pt) (.opt .nat) (k + 2 ^ 32) ((liftE2EExpr (Pt := Pt) oE).eval ρ))
    (hn : (liftE2EExpr (Pt := Pt) nE).eval ρ ≤ (k + 1) + 2 ^ 32) :
    (liftE2EExpr (Pt := Pt) (maxOptE oE nE)).eval ρ ≤ (k + 1) + 2 ^ 32 := by
  unfold maxOptE
  rw [eval_lift_letE_pair]
  have hoVal : ∃ o : Option ℕ, (liftE2EExpr (Pt := Pt) oE).eval ρ = o := ⟨_, rfl⟩
  have hnVal : ∃ n : ℕ, (liftE2EExpr (Pt := Pt) nE).eval ρ = n := ⟨_, rfl⟩
  rcases hoVal with ⟨_ | t0, hoEq⟩ <;> rcases hnVal with ⟨n, hnEq⟩ <;>
    (rw [hoEq] at ho ⊢; rw [hnEq] at hn ⊢)
  · dsimp only [liftE2EExpr, liftCtx, liftTy, Expr.eval, Expr.v0, liftVar, env_get_zero]
    exact hn
  · dsimp only [maxN, leN, liftE2EExpr, liftCtx, liftTy, Expr.eval, Expr.v0, Expr.v1,
      liftVar, env_get_zero, env_get_succ]
    exact cond_ite_cases (P := fun x : ℕ => x ≤ (k + 1) + 2 ^ 32) _ n t0 hn (le_succ_k32 ho)

private theorem sat_e2eLeakE {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
    {k : ℕ} {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (sE : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (lE : Expr (drOO ℓ MP) Γ .nat)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hgs0 : Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k)
      ((liftE2EExpr (Pt := Pt) sE).eval ρ))
    (hl : (liftE2EExpr (Pt := Pt) lE).eval ρ ≤ (k + 1) + 2 ^ 32) :
    let sL := (liftE2EExpr (Pt := Pt) (e2eLeakE sE lE)).eval ρ
    EpMgmtShp ℓ k sL ∧ sL.2.2.2.1 = ((liftE2EExpr (Pt := Pt) sE).eval ρ).2.2.2.1 := by
  dsimp only
  unfold e2eLeakE
  rw [eval_lift_letE_pair]
  generalize (liftE2EExpr (Pt := Pt) sE).eval ρ = s0 at hgs0 ⊢
  generalize (liftE2EExpr (Pt := Pt) lE).eval ρ = l0 at hl ⊢
  rw [eval_lift_letE]
  have hs0_k1 := sat_gsShpK_mono (Nat.le_succ k) hgs0
  have hm : (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT)
      (maxOptE (e2eGsTL (.fst .v0)) (.snd .v0))).eval
      (.cons (t := liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) .nat)) (s0, l0) ρ) ≤
      (k + 1) + 2 ^ 32 :=
    eval_lift_maxOptE (MP := MP) (e2eGsTL (.fst .v0)) (.snd .v0)
      (.cons (t := liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) .nat)) (s0, l0) ρ)
      hgs0.2.2.2.2.2.1 hl
  generalize (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT)
      (maxOptE (e2eGsTL (.fst .v0)) (.snd .v0))).eval
      (.cons (t := liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) .nat)) (s0, l0) ρ) = m at hm ⊢
  dsimp only [e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL,
    e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
    liftE2EExpr, liftCtx, liftTy, Expr.eval, Expr.v0, Expr.v1, liftVar,
    env_get_zero, env_get_succ]
  refine ⟨⟨?_, ⟨hgs0.2.2.2.2.1.1, hgs0.2.2.2.2.1.2⟩,
    hgs0.2.2.2.2.2.2.1.1, hgs0.2.2.2.2.2.2.2.1.1, hgs0.2.2.2.2.2.2.2.2.1.1⟩, rfl⟩
  refine ⟨hs0_k1.1, hs0_k1.2.1, hs0_k1.2.2.1, hs0_k1.2.2.2.1, hs0_k1.2.2.2.2.1,
    hm, hs0_k1.2.2.2.2.2.2.1, hs0_k1.2.2.2.2.2.2.2.1, hs0_k1.2.2.2.2.2.2.2.2.1,
    hs0_k1.2.2.2.2.2.2.2.2.2.1, ?_, hs0_k1.2.2.2.2.2.2.2.2.2.2.2⟩
  refine ⟨Nat.succ_le_succ hgs0.2.2.2.2.2.2.2.2.2.2.1.1, fun z hz => ?_⟩
  rcases List.mem_cons.1 hz with rfl | hz
  · exact hm
  · exact hs0_k1.2.2.2.2.2.2.2.2.2.2.1.2 z hz

/-- `e2eEpMgmtE` maps `Sat (gsShpK ℓ Pt k)` on `sE` to `EpMgmtShp ℓ k` on every `some sOut`. -/
theorem sat_e2eEpMgmtE {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
    {k : ℕ} (Δ qep : ℕ) {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (sE : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ))
    (pE badE : Expr (drOO ℓ MP) Γ .bool)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hgs0 : Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) ((liftE2EExpr (Pt := Pt) sE).eval ρ))
    {sOut : (gsAtomicTy ℓ Pt).denote}
    (heval : (liftE2EExpr (Pt := Pt) (e2eEpMgmtE Δ qep sE pE badE)).eval ρ = some sOut) :
    EpMgmtShp ℓ k sOut := by
  have hp2 : (liftE2EExpr (Pt := Pt) (.pair pE badE)).eval ρ =
      ((liftE2EExpr (Pt := Pt) pE).eval ρ, (liftE2EExpr (Pt := Pt) badE).eval ρ) := rfl
  unfold e2eEpMgmtE at heval
  rw [eval_lift_letE_pair, hp2] at heval
  generalize (liftE2EExpr (Pt := Pt) sE).eval ρ = s0 at hgs0 heval
  generalize (liftE2EExpr (Pt := Pt) pE).eval ρ = p0 at heval
  generalize (liftE2EExpr (Pt := Pt) badE).eval ρ = bad0 at heval
  have hepNext :
      (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT)
        (.add (pGet (e2eGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1))).eval
        (.cons (t := liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) (.prod .bool .bool)))
          (s0, (p0, bad0)) ρ) ≤ (k + 1) + 2 ^ 32 := by
    have hepA : s0.2.2.2.1.1 ≤ k + 2 ^ 32 := hgs0.2.2.2.1.1
    have hepB : s0.2.2.2.1.2 ≤ k + 2 ^ 32 := hgs0.2.2.2.1.2
    dsimp only [pGet, e2eGsEpoch, liftE2EExpr, liftCtx, liftTy, Expr.eval,
      Expr.v0, liftVar, env_get_zero]
    cases p0 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact succ_le_succ_k32 hepA
    · exact succ_le_succ_k32 hepB
  have hLeak := sat_e2eLeakE (MP := MP) (.fst .v0)
    (.add (pGet (e2eGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1))
    (.cons (t := liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) (.prod .bool .bool)))
      (s0, (p0, bad0)) ρ) hgs0 hepNext
  dsimp only [liftCtx, liftTy, liftE2EExpr, Expr.eval, Expr.v0, liftVar, env_get_zero] at hLeak
  have mkPost : ∀ sB : (gsAtomicTy ℓ Pt).denote,
      EpMgmtShp ℓ k sB → sB.2.2.2.1 = s0.2.2.2.1 →
      EpMgmtShp ℓ k ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT)
        (e2eGsMk (e2eGsSt .v0) (e2eGsB .v0) (e2eGsWin .v0)
          (pSet (e2eGsEpoch .v0) (.fst (.snd .v1))
            (.add (pGet (e2eGsEpoch .v0) (.fst (.snd .v1))) (.nat 1)))
          (pSet (e2eGsIdx .v0) (.fst (.snd .v1)) (.nat 0))
          (e2eGsTL .v0) (e2eGsTrans .v0) (e2eGsChall .v0) (e2eGsComp .v0)
          (e2eGsMaxAcc .v0) (e2eGsLeaks .v0) (e2eGsCorrs .v0))).eval
        (.cons (t := liftTy (Pt := Pt) (e2eGsTy ℓ)) sB
          (.cons (t := liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) (.prod .bool .bool)))
            (s0, (p0, bad0)) ρ))) := by
    intro sB ⟨hsB, ⟨hidxA, hidxB⟩, htrL, hchL, hcpL⟩ hepEq
    have hep0A : sB.2.2.2.1.1 ≤ k + 2 ^ 32 := by rw [hepEq]; exact hgs0.2.2.2.1.1
    have hep0B : sB.2.2.2.1.2 ≤ k + 2 ^ 32 := by rw [hepEq]; exact hgs0.2.2.2.1.2
    dsimp only [e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL,
      e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
      pGet, pSet, liftE2EExpr, liftCtx, liftTy, Expr.eval, Expr.v0, Expr.v1, liftVar,
      env_get_zero, env_get_succ]
    refine ⟨?_, ?_, htrL, hchL, hcpL⟩
    · refine ⟨hsB.1, hsB.2.1, hsB.2.2.1, ?_, ?_, hsB.2.2.2.2.2.1, hsB.2.2.2.2.2.2.1,
        hsB.2.2.2.2.2.2.2.1, hsB.2.2.2.2.2.2.2.2.1, hsB.2.2.2.2.2.2.2.2.2.1,
        hsB.2.2.2.2.2.2.2.2.2.2.1, hsB.2.2.2.2.2.2.2.2.2.2.2⟩
      · cases p0 <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact ⟨succ_le_succ_k32 hep0A, le_succ_k32 hep0B⟩
        · exact ⟨le_succ_k32 hep0A, succ_le_succ_k32 hep0B⟩
      · cases p0 <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact ⟨Nat.zero_le _, le_succ_k32 hidxB⟩
        · exact ⟨le_succ_k32 hidxA, Nat.zero_le _⟩
    · cases p0 <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact ⟨Nat.zero_le _, hidxB⟩
      · exact ⟨hidxA, Nat.zero_le _⟩
  dsimp only [liftE2EExpr, liftCtx, liftTy, Expr.eval, Expr.v0, liftVar, env_get_zero] at heval
  exact ite_epMgmt_cases _ _ _ _
    (fun sB => (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT)
      (e2eGsMk (e2eGsSt .v0) (e2eGsB .v0) (e2eGsWin .v0)
        (pSet (e2eGsEpoch .v0) (.fst (.snd .v1))
          (.add (pGet (e2eGsEpoch .v0) (.fst (.snd .v1))) (.nat 1)))
        (pSet (e2eGsIdx .v0) (.fst (.snd .v1)) (.nat 0))
        (e2eGsTL .v0) (e2eGsTrans .v0) (e2eGsChall .v0) (e2eGsComp .v0)
        (e2eGsMaxAcc .v0) (e2eGsLeaks .v0) (e2eGsCorrs .v0))).eval
      (.cons (t := liftTy (Pt := Pt) (e2eGsTy ℓ)) sB
        (.cons (t := liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) (.prod .bool .bool)))
          (s0, (p0, bad0)) ρ)))
    s0 sOut _ s0 (mkPost _ hLeak.1 hLeak.2) (mkPost s0 (epMgmtShp_of_gsShpK hgs0) rfl)
    (epMgmtShp_of_gsShpK hgs0) heval

private theorem sat_plain_gs (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (m : (_root_.ReductionDsl.PlainT (ℓ := ℓ) (Pt := Pt)).denote) :
    Sat (aEnc ℓ Pt) (_root_.ReductionDsl.PlainT (ℓ := ℓ) (Pt := Pt))
      (2 * ℓ + 2 ^ 21, 18 * ℓ + 2 ^ 25) m :=
  ⟨by show ℓ / 32 + 1 ≤ 2 * ℓ + 2 ^ 21; omega,
   by show (aEnc ℓ Pt .plain m).length ≤ 18 * ℓ + 2 ^ 25
      have hlen := encode_plain_length ℓ Pt m
      change (aEnc ℓ Pt .plain m).length = 8 * ℓ at hlen
      rw [hlen]; omega⟩

private theorem sat_ct_gs {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (bs : Bytes)
    (h : bs.length ≤ 2 * ℓ + 130000) :
    Sat (aEnc ℓ Pt) (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32)
      (2 * ℓ + 2 ^ 21, 18 * ℓ + 2 ^ 25) bs :=
  ⟨by show (bs.length + 32 - 1) / 32 ≤ 2 * ℓ + 2 ^ 21; omega,
   by show (aEnc ℓ Pt (.bytes 32) bs).length ≤ 18 * ℓ + 2 ^ 25
      rw [aEnc_bytes_length]; omega⟩

/-- `e2eRecordE` maps `EpMgmtShp ℓ k` on `sE`, bounded `posE`, wire length `≤ 2 * ℓ + 130000`,
and `GsWFW (k + 1)` on the output game state to `Sat (gsShpK ℓ Pt (k + 1))`. -/
theorem sat_e2eRecordE {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
    {k : ℕ} (hk : k + 1 ≤ 2 ^ 144) (q Δ : ℕ)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (sE : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ))
    (pE : Expr (drOO ℓ MP) Γ .bool)
    (stE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.GhostStT)
    (posE : Expr (drOO ℓ MP) Γ posTy)
    (msgE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.PlainT)
    (ctE : Expr (drOO ℓ MP) Γ (CryptoVerification.E2E.Costed.B 32))
    (isChallE : Expr (drOO ℓ MP) Γ .bool)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hs1 : EpMgmtShp ℓ k ((liftE2EExpr (Pt := Pt) sE).eval ρ))
    (hposEp : ((liftE2EExpr (Pt := Pt) posE).eval ρ).2.1 ≤ (k + 1) + 2 ^ 32)
    (hposIdx : ((liftE2EExpr (Pt := Pt) posE).eval ρ).2.2 ≤ (k + 1) + 2 ^ 32)
    (hct : ((liftE2EExpr (Pt := Pt) ctE).eval ρ).length ≤ 2 * ℓ + 130000)
    (hWFW : GsWFW (k + 1)
      ((liftE2EExpr (Pt := Pt) (e2eRecordE q Δ sE pE stE posE msgE ctE isChallE)).eval ρ)) :
    Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1))
      ((liftE2EExpr (Pt := Pt) (e2eRecordE q Δ sE pE stE posE msgE ctE isChallE)).eval ρ) := by
  have hp6 : (liftE2EExpr (Pt := Pt)
      (.pair pE (.pair stE (.pair posE (.pair msgE (.pair ctE isChallE)))))).eval ρ =
      ((liftE2EExpr (Pt := Pt) pE).eval ρ,
       ((liftE2EExpr (Pt := Pt) stE).eval ρ,
        ((liftE2EExpr (Pt := Pt) posE).eval ρ,
         ((liftE2EExpr (Pt := Pt) msgE).eval ρ,
          ((liftE2EExpr (Pt := Pt) ctE).eval ρ,
           (liftE2EExpr (Pt := Pt) isChallE).eval ρ))))) := rfl
  unfold e2eRecordE at hWFW ⊢
  rw [eval_lift_letE_pair, hp6] at hWFW ⊢
  generalize (liftE2EExpr (Pt := Pt) sE).eval ρ = s0 at hs1 hWFW ⊢
  generalize (liftE2EExpr (Pt := Pt) pE).eval ρ = p0 at hWFW ⊢
  generalize (liftE2EExpr (Pt := Pt) stE).eval ρ = st0 at hWFW ⊢
  generalize (liftE2EExpr (Pt := Pt) posE).eval ρ = pos0 at hposEp hposIdx hWFW ⊢
  generalize (liftE2EExpr (Pt := Pt) msgE).eval ρ = msg0 at hWFW ⊢
  generalize (liftE2EExpr (Pt := Pt) ctE).eval ρ = ct0 at hct hWFW ⊢
  generalize (liftE2EExpr (Pt := Pt) isChallE).eval ρ = ch0 at hWFW ⊢
  rw [eval_lift_letE_pair] at hWFW ⊢
  generalize (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT)
    (e2eSafeChE Δ (.fst .v0) (.fst (.snd .v0)))).eval _ = safe0 at hWFW ⊢
  generalize (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT)
    (e2eCompContainsE q (.fst .v0) (.fst (.snd (.snd (.snd .v0)))))).eval _ = inComp0 at hWFW ⊢
  obtain ⟨hSat1, ⟨hidx0A, hidx0B⟩, htrLen, hchLen, hcpLen⟩ := hs1
  obtain ⟨-, hb, hwin, hep, ⟨hidx1A, hidx1B⟩, htL, ⟨-, htrElems⟩, ⟨-, hchElems⟩, ⟨-, hcpElems⟩,
    hma, hleaks, hcorrs⟩ := hSat1
  change s0.2.2.2.2.1.1 ≤ (k + 1) + 2 ^ 32 at hidx1A
  change s0.2.2.2.2.1.2 ≤ (k + 1) + 2 ^ 32 at hidx1B
  refine ⟨⟨gsWFW_sat_ghostSt hk hWFW.1, gsWFW_sat_ghostSt hk hWFW.2⟩, ?_⟩
  dsimp only [e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL,
    e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
    e2eRecMk, e2eRecPos, e2eRecMsg, e2eRecCt, e2eRecComp,
    pSet, posIdx, orE, liftE2EExpr, liftCtx, liftTy, Expr.eval,
    Expr.v0, Expr.v1, Expr.v2, liftVar, env_get_zero, env_get_succ]
  have hposSat : Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) posTy)
      ((), ((k + 1) + 2 ^ 32, (k + 1) + 2 ^ 32)) pos0 := ⟨trivial, hposEp, hposIdx⟩
  refine ⟨hb, hwin, hep, ?_, htL, ?_, ?_, ?_, hma, hleaks, hcorrs⟩
  · -- `idx`
    cases p0 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨hposIdx, hidx1B⟩
    · exact ⟨hidx1A, hposIdx⟩
  · -- `trans = headRec :: mapB q s0.trans ...`
    refine ⟨?_, fun z hz => ?_⟩
    · change _ ≤ k + 1
      simp only [List.length_cons, List.length_map]
      have := List.length_take_le' q s0.2.2.2.2.2.2.1
      omega
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨hposSat, sat_plain_gs ℓ msg0, sat_ct_gs ct0 hct, trivial⟩
      · obtain ⟨r, hrTake, rfl⟩ := List.mem_map.1 hz
        have hr := htrElems r (List.mem_of_mem_take hrTake)
        exact ⟨hr.1, hr.2.1, hr.2.2.1, trivial⟩
  · -- `chall'`
    cases ch0 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨hchLen.trans (Nat.le_succ k), hchElems⟩
    · refine ⟨Nat.succ_le_succ hchLen, fun z hz => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hposSat
      · exact hchElems z hz
  · -- `comp'`
    cases safe0 <;> cases inComp0 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · refine ⟨Nat.succ_le_succ hcpLen, fun z hz => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hposSat
      · exact hcpElems z hz
    · exact ⟨hcpLen.trans (Nat.le_succ k), hcpElems⟩
    · exact ⟨hcpLen.trans (Nat.le_succ k), hcpElems⟩
    · exact ⟨hcpLen.trans (Nat.le_succ k), hcpElems⟩

end SendBookkeepingShp

/-! ## §2. Post-send tracker tail (`stepKemFailSendAtomicC` & `finishHaltedSendBodyC`) -/

section SendFinishShp

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  {w cap : ℕ}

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

private theorem sat_u32_kem (x : BitVec 32) :
    Sat (aEnc ℓ Pt) (_root_.ReductionDsl.U32 (ℓ := ℓ) (Pt := Pt))
      (2 * ℓ + 130000, 18 * ℓ + 2 ^ 21) x :=
  ⟨by show 1 ≤ 2 * ℓ + 130000; omega,
   by change (BitCodec.encode x).length ≤ 18 * ℓ + 2 ^ 21; rw [encode_bv_length]; omega⟩

private theorem sat_u64_kem (x : BitVec 64) :
    Sat (aEnc ℓ Pt) (_root_.ReductionDsl.U64 (ℓ := ℓ) (Pt := Pt))
      (2 * ℓ + 130000, 18 * ℓ + 2 ^ 21) x :=
  ⟨by show 1 ≤ 2 * ℓ + 130000; omega,
   by change (BitCodec.encode x).length ≤ 18 * ℓ + 2 ^ 21; rw [encode_bv_length]; omega⟩

private theorem sat_bv256_kem (x : BitVec 256) :
    Sat (aEnc ℓ Pt) (_root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt))
      (2 * ℓ + 130000, 18 * ℓ + 2 ^ 21) x :=
  ⟨by show 1 ≤ 2 * ℓ + 130000; omega,
   by change (BitCodec.encode x).length ≤ 18 * ℓ + 2 ^ 21; rw [encode_bv_length]; omega⟩

private theorem sat_bv512_kem (x : BitVec 512) :
    Sat (aEnc ℓ Pt) (_root_.ReductionDsl.BV512 (ℓ := ℓ) (Pt := Pt))
      (2 * ℓ + 130000, 18 * ℓ + 2 ^ 21) x :=
  ⟨by show 2 ≤ 2 * ℓ + 130000; omega,
   by change (BitCodec.encode x).length ≤ 18 * ℓ + 2 ^ 21; rw [encode_bv_length]; omega⟩

private theorem sat_cand_opt (cd : Option (BitVec 512 × BitVec 256)) :
    Sat (aEnc ℓ Pt)
      (.opt (.prod (_root_.ReductionDsl.BV512 (ℓ := ℓ) (Pt := Pt))
        (_root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt))))
      ((2 * ℓ + 130000, 18 * ℓ + 2 ^ 21), (2 * ℓ + 130000, 18 * ℓ + 2 ^ 21)) cd := by
  rcases cd with _ | ⟨s, r⟩
  · exact trivial
  · exact ⟨sat_bv512_kem s, sat_bv256_kem r⟩

private theorem sat_b64_of_cap20 (suf : Bytes) (h : 9 * suf.length + 1 ≤ 2 ^ 20) :
    Sat (aEnc ℓ Pt) (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 64)
      (2 * ℓ + 130000, 18 * ℓ + 2 ^ 21) suf :=
  ⟨by show (suf.length + 64 - 1) / 64 ≤ 2 * ℓ + 130000; omega,
   by show (aEnc ℓ Pt (.bytes 64) suf).length ≤ 18 * ℓ + 2 ^ 21
      rw [aEnc_bytes_length]; omega⟩

private theorem sat_cap_braidSend_suffix {c0 : ℕ}
    {y : (Ty.prod .bool (.opt (.prod (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32)
      (.prod (_root_.ReductionDsl.U64 (ℓ := ℓ) (Pt := Pt))
        (.prod (.opt (.prod (_root_.ReductionDsl.U64 (ℓ := ℓ) (Pt := Pt))
          (_root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt))))
          (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 64)))))).denote}
    (h : Sat (aEnc ℓ Pt) _ (ofCapAndNat c0 0 _) y)
    {v₁ ep ek suf} (hy : y.2 = some (v₁, ep, ek, suf)) :
    9 * suf.length + 1 ≤ c0 := by
  obtain ⟨y₁, y₂⟩ := y
  dsimp only at hy
  subst hy
  have hb : (aEnc ℓ Pt (.bytes 64) suf).length ≤ c0 := h.2.2.2.2.2
  rw [aEnc_bytes_length] at hb
  exact hb

private theorem kemTailShp_candOnly {k : ℕ} {tr : (kemTrackT ℓ Pt).denote}
    (htr : KemTailShp ℓ k tr) (cd : Option (BitVec 512 × BitVec 256))
    {e c st} :
    KemTailShp ℓ (k + 1) (e, (c, (st, (tr.2.2.2.1, (tr.2.2.2.2.1, cd))))) := by
  have htr' := kemTailShp_mono (Nat.le_succ k) htr
  exact ⟨htr'.1, htr'.2.1, sat_cand_opt cd⟩

private theorem kemTailShp_full {k q : ℕ} {tr : (kemTrackT ℓ Pt).denote}
    (htr : KemTailShp ℓ k tr) (qB : Bool)
    (msgEpoch : BitVec 64) (suf : Bytes) (hsuf : 9 * suf.length + 1 ≤ 2 ^ 20)
    (epIdx : ℕ) (ctrBv : BitVec 32) (cd : Option (BitVec 512 × BitVec 256))
    {e c st} :
    let sc := if qB = true then tr.2.2.2.2.1.2 else tr.2.2.2.2.1.1
    let sc' : ℕ → ℕ := fun j => if j = epIdx then sc epIdx + 1 else sc j
    KemTailShp ℓ (k + 1)
      (e, (c, (st,
        ((tr.2.2.2.1 ++ [((msgEpoch, suf), ctrBv)]).take (q + 1),
         ((if qB = true then tr.2.2.2.2.1.1 else sc',
           if qB = true then sc' else tr.2.2.2.2.1.2),
          cd))))) := by
  have htr' := kemTailShp_mono (Nat.le_succ k) htr
  have hsbLen : tr.2.2.2.1.length ≤ k := htr.1.1
  have hscA : ∀ j, tr.2.2.2.2.1.1 j ≤ k + 2 ^ 32 := htr.2.1.1
  have hscB : ∀ j, tr.2.2.2.2.1.2 j ≤ k + 2 ^ 32 := htr.2.1.2
  refine ⟨⟨?_, fun z hz => ?_⟩, ?_, sat_cand_opt cd⟩
  · change ((tr.2.2.2.1 ++ [((msgEpoch, suf), ctrBv)]).take (q + 1)).length ≤ k + 1
    have h1 := List.length_take_le' (q + 1) (tr.2.2.2.1 ++ [((msgEpoch, suf), ctrBv)])
    simp only [List.length_append, List.length_singleton] at h1
    omega
  · rcases List.mem_append.1 (List.mem_of_mem_take hz) with hz0 | hz1
    · exact htr'.1.2 z hz0
    · simp only [List.mem_singleton] at hz1
      subst hz1
      exact ⟨⟨sat_u64_kem msgEpoch, sat_b64_of_cap20 suf hsuf⟩, sat_u32_kem ctrBv⟩
  · cases qB <;> refine ⟨fun j => ?_, fun j => ?_⟩
    · change (_ : ℕ) ≤ (k + 1) + 2 ^ 32
      dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hj : j = epIdx
      · simp only [hj, ↓reduceIte]; exact succ_le_succ_k32 (hscA epIdx)
      · simp only [hj, ↓reduceIte]; exact htr'.2.1.1 j
    · change (_ : ℕ) ≤ (k + 1) + 2 ^ 32
      dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact htr'.2.1.2 j
    · change (_ : ℕ) ≤ (k + 1) + 2 ^ 32
      dsimp only
      simp only [↓reduceIte]
      exact htr'.2.1.1 j
    · change (_ : ℕ) ≤ (k + 1) + 2 ^ 32
      dsimp only
      simp only [↓reduceIte]
      by_cases hj : j = epIdx
      · simp only [hj, ↓reduceIte]; exact succ_le_succ_k32 (hscB epIdx)
      · simp only [hj, ↓reduceIte]; exact htr'.2.1.2 j

/-- `stepPostKemSendE` advances `KemTailShp ℓ k` to `KemTailShp ℓ (k + 1)` on both output trackers. -/
theorem stepPostKemSend_tailShp (hWin : RAMWordWindow w) (q k : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {Pre : Env Γ → Prop}
    (trE : Expr KO Γ (kemTrackT ℓ Pt)) (qBE : Expr KO Γ .bool)
    (rqE : Expr KO Γ _root_.ReductionDsl.BV512)
    (candE : Expr KO Γ (.opt (.prod _root_.ReductionDsl.BV512 _root_.ReductionDsl.BV256)))
    (htr : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre trE
      (fun _ tr => KemTailShp ℓ k tr)) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre
      (stepPostKemSendE (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) q
        trE qBE rqE candE)
      (fun _ y => KemTailShp ℓ (k + 1) y.1 ∧ KemTailShp ℓ (k + 1) y.2) := by
  unfold stepPostKemSendE
  refine KESuppNF.letE
    (Ra := fun _ (x : (Ty.prod (kemTrackT ℓ Pt)
        (.prod .bool (.prod _root_.ReductionDsl.BV512
          (.opt (.prod _root_.ReductionDsl.BV512 _root_.ReductionDsl.BV256))))).denote) =>
      KemTailShp ℓ k x.1)
    (KESuppNF.pair (Ra := fun _ tr => KemTailShp ℓ k tr) (Rb := fun _ _ => True)
      htr (kET _) fun _ _ _ _ h _ => h) ?_
  refine KESuppNF.caseOpt
    (Re := fun _ (o : Option ((_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32).denote ×
        BitVec 64 × Option (BitVec 64 × BitVec 256) ×
        (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 64).denote)) =>
      ∀ v₁ ep ek suf, o = some (v₁, ep, ek, suf) → 9 * suf.length + 1 ≤ 2 ^ 20)
    ?_ ?_ ?_
  · refine KESuppNF.snd ?_
    refine @KESuppNF.tabledOp_ans S ℓ w cap Pt _ ⟨MP.sp.lam⟩ ⟨MP.sp.lam⟩ MP hWin _ _
      _ rfl _ (by exact trivial) _ _ (kET _) ?_
    intro ρ x _ _ y hy v₁ ep ek suf hv
    exact sat_cap_braidSend_suffix (hy rfl).2 hv
  · refine KESuppNF.of_qFree rfl fun ρ hp => ?_
    have htr0 : KemTailShp ℓ k (envHd ρ).1 := hp.1.2
    rw [env_eta_cons ρ]
    generalize envHd ρ = x at htr0 ⊢
    dsimp only [trMk, trE_e, trE_c, trE_st, trE_sentB, trE_sendCtr,
      Expr.eval, Expr.v0, env_get_zero]
    exact ⟨kemTailShp_candOnly htr0 _, kemTailShp_candOnly htr0 _⟩
  · refine KESuppNF.of_qFree rfl fun ρ hp => ?_
    have htr1 : KemTailShp ℓ k (envHd (envTl ρ)).1 := hp.1.2
    rcases h : envHd ρ with ⟨v₁, ep, ek, suf⟩
    have hsuf : 9 * suf.length + 1 ≤ 2 ^ 20 := hp.2 v₁ ep ek suf (congrArg some h)
    rw [env_eta_cons ρ, env_eta_cons (envTl ρ), h]
    generalize envHd (envTl ρ) = x at htr1 ⊢
    dsimp only [trMk, trE_e, trE_c, trE_st, trE_sentB, trE_sendCtr,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.pGet,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.pSet,
      Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ]
    exact ⟨kemTailShp_full (q := q) htr1 x.2.1 ep suf hsuf _ _ _, kemTailShp_candOnly htr1 _⟩

/-- `stepKemFailSendAtomicC` advances `KemTailShp ℓ k` to `KemTailShp ℓ (k + 1)`. -/
theorem stepKemFailSend_tailShp (hWin : RAMWordWindow w) (q k : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {Pre : Env Γ → Prop}
    (trE : Expr KO Γ (kemTrackT ℓ Pt)) (qBE : Expr KO Γ .bool)
    (rqE : Expr KO Γ _root_.ReductionDsl.BV512)
    (htr : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre trE
      (fun _ tr => KemTailShp ℓ k tr)) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre
      (stepKemFailSendAtomicC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) q (I := KI) trE qBE rqE)
      (fun _ y => KemTailShp ℓ (k + 1) y.2) := by
  unfold stepKemFailSendAtomicC stepKemFailSendC stepKemFailSendPairC
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (y : (Ty.prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt)).denote) =>
      KemTailShp ℓ (k + 1) y.1 ∧ KemTailShp ℓ (k + 1) y.2) ?_ ?_
  · refine HaltedKindKSupp.KSuppNF.bind
        (Ra := fun _ (x : (Ty.prod (kemTrackT ℓ Pt) _).denote) => KemTailShp ℓ k x.1)
        (KSuppNF.ret (KESuppNF.pair (Ra := fun _ tr => KemTailShp ℓ k tr) (Rb := fun _ _ => True)
          htr (kET _) fun _ _ _ _ h _ => h)) ?_
    refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
    refine KSuppNF.ret (stepPostKemSend_tailShp hWin q k _ _ _ _ (KESuppNF.of_qFree rfl fun ρ hp => ?_))
    rw [env_eta_cons ρ, env_eta_cons (envTl ρ)]
    exact hp.1.2
  · refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)
    obtain ⟨_, h1, h2⟩ := hp
    rw [env_eta_cons ρ]
    generalize envHd ρ = p at h1 h2 ⊢
    dsimp only [trCandIsSomeE, trE_cand, Expr.eval, Expr.v0, env_get_zero]
    exact cond_ite_cases (P := fun q : Bool × (kemTrackT ℓ Pt).denote => KemTailShp ℓ (k + 1) q.2)
      _ (true, p.2) (false, p.1) h2 h1

private theorem sat_kindSessHShp_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {sh : (sessHTy ℓ Pt).denote}
    (h : Sat (aEnc ℓ Pt) (sessHTy ℓ Pt) (kindSessHShp ℓ k₁) sh) :
    Sat (aEnc ℓ Pt) (sessHTy ℓ Pt) (kindSessHShp ℓ k₂) sh :=
  sat_mono (aEnc ℓ Pt) (sessHTy ℓ Pt) (kindSessHShp ℓ k₁) (kindSessHShp ℓ k₂) sh
    ⟨kindUniformShp_le le_rfl le_rfl hk (Nat.add_le_add_right hk (2 ^ 32)) _,
     hk, ⟨le_rfl, le_rfl⟩, trivial⟩ h

/-- **Shared finish-body shape walk (`finishHaltedSendBody_shp`)**, reused by both `TrArmShp` and
`ChArmShp`. Maps input shapes `(gsShpK ℓ Pt k, kindSessHShp ℓ k)` and the send-stage shape post
`∀ v, j.1 = some v → GsWFW (k + 1) v.2.2 → Sat (gsShpK ℓ Pt (k + 1)) v.2.2` to `ArmShpPost ℓ k`. -/
theorem finishHaltedSendBody_shp (hWin : RAMWordWindow w) (q k : ℕ)
    {Δctx : List (Ty (atomicSig ℓ Pt))} {Pre : Env (sendJoinedTy ℓ Pt :: Δctx) → Prop}
    (hPre : ∀ ρ, Pre ρ →
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (envHd ρ).2.1 ∧
      Sat (aEnc ℓ Pt) (sessHTy ℓ Pt) (kindSessHShp ℓ k) (envHd ρ).2.2.1 ∧
      ∀ v, (envHd ρ).1 = some v →
        GsWFW (k + 1) v.2.2 → Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) v.2.2) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre
      (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) KI q (Δctx := Δctx))
      (fun _ y => ArmShpPost ℓ k y) := by
  unfold finishHaltedSendBodyC
  refine KSuppNF.caseOpt
    (Re := fun (ρ : Env (sendJoinedTy ℓ Pt :: Δctx)) o => o = (envHd ρ).1)
    (KESuppNF.of_qFree rfl fun ρ _ => by rw [env_eta_cons ρ]; rfl) ?_ ?_
  · -- `optStage = none`: returns `(none, (gs, sh))`.
    refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)
    obtain ⟨hgs, hsh, -⟩ := hPre ρ hp.1
    rw [env_eta_cons ρ]
    exact ⟨fun _ => sat_gsShpK_mono (Nat.le_succ k) hgs,
      fun _ => sat_kindSessHShp_mono (Nat.le_succ k) hsh⟩
  · -- `optStage = some v`: runs `stepKemFailSendAtomicC` then branches on `halted`.
    refine HaltedKindKSupp.KSuppNF.bind
      (Ra := fun _ (y : (Ty.prod .bool (kemTrackT ℓ Pt)).denote) => KemTailShp ℓ (k + 1) y.2)
      (stepKemFailSend_tailShp hWin q k _ _ _ (KESuppNF.of_qFree rfl fun ρ hp => ?_)) ?_
    · have hsh := (hPre (envTl ρ) hp.1).2.1
      rw [env_eta_cons ρ, env_eta_cons (envTl ρ)]
      exact hsh.1.2.2.2
    · refine KSuppNF.ite (Rb := fun _ _ => True) (kET _) ?_ ?_
      · -- `halted = true`: returns `(none, (gs, (trOut, sh.2)))`.
        refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)
        obtain ⟨hgs, hsh, -⟩ := hPre (envTl (envTl ρ)) hp.1.1.1
        have htailOut : KemTailShp ℓ (k + 1) (envHd ρ).2 := hp.1.2
        have hhwLen : (envHd (envTl (envTl ρ))).2.2.1.2.length ≤ k := hsh.2.1
        rw [env_eta_cons ρ, env_eta_cons (envTl ρ), env_eta_cons (envTl (envTl ρ))]
        exact ⟨fun _ => sat_gsShpK_mono (Nat.le_succ k) hgs,
          fun hwf => sat_kindSessHShp_of_tail_and_wf htailOut
            (hhwLen.trans (Nat.le_succ k)) hwf⟩
      · -- `halted = false`: returns `(some ct, (gsRec, (trOut, (ct, Q) :: sh.2)))`.
        refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)
        obtain ⟨-, hsh, hstage⟩ := hPre (envTl (envTl ρ)) hp.1.1.1
        have hgsRec := hstage (envHd (envTl ρ)) hp.1.1.2.symm
        have htailOut : KemTailShp ℓ (k + 1) (envHd ρ).2 := hp.1.2
        have hhwLen : (envHd (envTl (envTl ρ))).2.2.1.2.length ≤ k := hsh.2.1
        rw [env_eta_cons ρ, env_eta_cons (envTl ρ), env_eta_cons (envTl (envTl ρ))]
        dsimp only [prependHonestWireAtomicE, prependHonestWireE, Expr.eval,
          Expr.v0, Expr.v1, Expr.v2, env_get_zero, env_get_succ]
        exact ⟨hgsRec,
          fun hwf => sat_kindSessHShp_of_tail_and_wf htailOut
            (Nat.succ_le_succ hhwLen) hwf⟩

end SendFinishShp

/-! ## §3. Lifted `drChSendStageC` and `ChArmShp` -/

section ChArm

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  {w cap : ℕ}

set_option hygiene false in
local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

set_option hygiene false in
local notation "KI" => e2eKeyIndTargetIface S ℓ Pt

private theorem kT_ch {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (c : Comp KO KI Γ t) : KSuppNF S ℓ MP w hw A P c (fun _ _ => True) := fun _ _ _ _ => trivial

private theorem kET_ch {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr KO Γ t) : KESuppNF S ℓ MP w hw A P e (fun _ _ => True) := fun _ _ _ _ => trivial

private theorem eval_lift_some_pair3 {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {a b c : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    (ea : Expr (drOO ℓ MP) Γ a) (eb : Expr (drOO ℓ MP) Γ b) (ec : Expr (drOO ℓ MP) Γ c)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) {v}
    (hv : (liftE2EExpr (Pt := Pt) (.some (.pair ea (.pair eb ec)))).eval ρ = some v) :
    v.2.2 = (liftE2EExpr (Pt := Pt) ec).eval ρ := by
  cases hv
  rfl

/-- Shape walk of the lifted `drChSendStageC`: every `some (coins, (ct, gsRec))` output maps
`GsWFW (k + 1) gsRec` to `Sat (gsShpK ℓ Pt (k + 1)) gsRec`. -/
theorem drChSendStage_shp (hWin : RAMWordWindow w) {k : ℕ} (hk : k + 1 ≤ 2 ^ 144)
    (q Δ qep : ℕ) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (fun ρ1 : Env [liftTy (Pt := Pt) (e2eChInTy ℓ)] =>
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (envHd ρ1).1)
      (liftE2ECoinComp KI rfl
        (drChSendStageC (ℓ := ℓ) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q Δ qep))
      (fun _ o => ∀ v, o = some v →
        GsWFW (k + 1) v.2.2 → Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) v.2.2) := by
  simp only [drChSendStageC, liftE2ECoinComp]
  refine KSuppNF.ite (Rb := fun _ _ => True) (kET_ch _) ?_ ?_
  · exact KSuppNF.ret (KESuppNF.none fun _ _ _ hv => nomatch hv)
  · refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kT_ch _) ?_
    refine KSuppNF.caseOpt
      (Re := fun _ (o : Option (gsAtomicTy ℓ Pt).denote) => ∀ s1, o = some s1 → EpMgmtShp ℓ k s1)
      (KESuppNF.of_qFree rfl fun ρ hp s1 hs1 => ?_) ?_ ?_
    · have hgs0 : Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k)
          ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
            (decT := MP.sp.decT) (encT := MP.sp.encT)
            (.fst (.v1 : Expr (drOO ℓ MP) [e2eCoinsBadT ℓ, e2eChInTy ℓ] (e2eChInTy ℓ)))).eval ρ) := by
        rw [env_eta_cons ρ, env_eta_cons (envTl ρ)]
        exact hp.1.1
      exact sat_e2eEpMgmtE (MP := MP) Δ qep
        (Γ := [e2eCoinsBadT ℓ, e2eChInTy ℓ])
        (.fst .v1) (.fst (.snd .v1)) (.snd .v0) ρ hgs0 hs1
    · exact KSuppNF.ret (KESuppNF.none fun _ _ _ hv => nomatch hv)
    · refine KSuppNF.ite (Rb := fun _ _ => True) (kET_ch _) ?_ ?_
      · exact KSuppNF.ret (KESuppNF.none fun _ _ _ hv => nomatch hv)
      · refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kT_ch _) ?_
        refine HaltedKindKSupp.KSuppNF.bind
          (Ra := fun _ (y : (liftTy (Pt := Pt)
              (.prod CryptoVerification.E2E.Costed.GhostStT
                (CryptoVerification.E2E.Costed.B 32))).denote) =>
            y.2.length ≤ 2 * ℓ + 130000) ?_ ?_
        · rw [liftE2ECoinComp_wk1Comp _ rfl]
          exact (KSuppNF.wk1Comp
            (drSendStageCall_wire
              (fun P e => @drSend_wire S ℓ Pt _ MP w ⟨MP.sp.lam⟩ ⟨MP.sp.lam⟩ hWin cap _ P e)
              (P := fun _ => True))).conseq (fun _ _ => trivial) (fun _ _ _ h => h)
        · refine KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp v hv hWFW => ?_)
          rw [eval_lift_some_pair3 (MP := MP)
            (Γ := [.prod CryptoVerification.E2E.Costed.GhostStT (CryptoVerification.E2E.Costed.B 32),
              e2eSendCallInTy ℓ, e2eGsTy ℓ, e2eCoinsBadT ℓ, e2eChInTy ℓ])
            _ _ _ ρ hv] at hWFW ⊢
          have hs1 : EpMgmtShp ℓ k ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C)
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
          have hepS1 := hs1.1.2.2.2.1
          have hidxS1 := hs1.2.1
          refine sat_e2eRecordE (MP := MP) hk q Δ
            (Γ := [.prod CryptoVerification.E2E.Costed.GhostStT (CryptoVerification.E2E.Costed.B 32),
              e2eSendCallInTy ℓ, e2eGsTy ℓ, e2eCoinsBadT ℓ, e2eChInTy ℓ])
            .v2 (.fst (.snd .v4)) (.fst .v0)
            (.pair (.fst (.snd .v4))
              (.pair (pGet (e2eGsEpoch .v2) (.fst (.snd .v4)))
                (.add (pGet (e2eGsIdx .v2) (.fst (.snd .v4))) (.nat 1))))
            (.ite (e2eGsB (.fst .v4))
              (.fst (.snd (.snd (.snd .v4))))
              (.fst (.snd (.snd .v4))))
            (.snd .v0) (.bool true) ρ hs1 ?_ ?_ hct hWFW
          · rw [env_eta_cons ρ, env_eta_cons (envTl ρ), env_eta_cons (envTl (envTl ρ)),
              env_eta_cons (envTl (envTl (envTl ρ))),
              env_eta_cons (envTl (envTl (envTl (envTl ρ))))] at hepS1 ⊢
            dsimp only [pGet, e2eGsEpoch, liftE2EExpr, liftCtx, liftTy, Expr.eval,
              Expr.v0, Expr.v2, Expr.v4, liftVar, env_get_zero, env_get_succ] at hepS1 ⊢
            exact cond_ite_cases (P := fun x : ℕ => x ≤ (k + 1) + 2 ^ 32) _ _ _ hepS1.2 hepS1.1
          · rw [env_eta_cons ρ, env_eta_cons (envTl ρ), env_eta_cons (envTl (envTl ρ)),
              env_eta_cons (envTl (envTl (envTl ρ))),
              env_eta_cons (envTl (envTl (envTl (envTl ρ))))] at hidxS1 ⊢
            dsimp only [pGet, e2eGsIdx, liftE2EExpr, liftCtx, liftTy, Expr.eval,
              Expr.v0, Expr.v2, Expr.v4, liftVar, env_get_zero, env_get_succ] at hidxS1 ⊢
            exact cond_ite_cases (P := fun x : ℕ => x + 1 ≤ (k + 1) + 2 ^ 32) _ _ _
              (succ_le_succ_k32 hidxS1.2) (succ_le_succ_k32 hidxS1.1)

/-- **Challenge arm shape (`ChArmShp`).** -/
theorem chArmShp {hWin : RAMWordWindow w} :
    ChArmShp S ℓ Pt MP w hWin cap := by
  intro k q qep _ hk Γ P gsE shE argE hin
  unfold haltedDrChArmC
  refine HaltedKindKSupp.KSuppNF.bind
    (KSuppNF.ret (pair_armShpIn_reassoc argE hin)) ?_
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (o : Option (BitVec 512 × (Bytes × (gsAtomicTy ℓ Pt).denote))) =>
      ∀ v, o = some v →
        GsWFW (k + 1) v.2.2 → Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) v.2.2)
    (KSuppNF.appLiftC
      (Ra := fun _ (x : (liftTy (Pt := Pt) (e2eChInTy ℓ)).denote) =>
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) x.1)
      (KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => by
        rw [env_eta_cons ρ]
        exact hp.2.1.1))
      ((drChSendStage_shp hWin hk q (2 + 1) qep).conseq
        (fun _ ⟨_, _, hx⟩ => hx) (fun _ _ _ h => h))
      fun _ _ _ _ _ h => h) ?_
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (j : (sendJoinedTy ℓ Pt).denote) =>
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) j.2.1 ∧
      Sat (aEnc ℓ Pt) (sessHTy ℓ Pt) (kindSessHShp ℓ k) j.2.2.1 ∧
      ∀ v, j.1 = some v →
        GsWFW (k + 1) v.2.2 → Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) v.2.2)
    (KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_))
    (finishHaltedSendBody_shp hWin q k fun _ hp => hp.2)
  have hgs : Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (envHd (envTl ρ)).1 :=
    hp.1.2.1.1
  have hsh : Sat (aEnc ℓ Pt) (sessHTy ℓ Pt) (kindSessHShp ℓ k) (envHd (envTl ρ)).2.1 :=
    hp.1.2.2.1
  have ho := hp.2
  rw [env_eta_cons ρ, env_eta_cons (envTl ρ)]
  exact ⟨hgs, hsh, ho⟩

end ChArm

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpCh
