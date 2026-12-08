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
# Challenge arm shape (`HaltedKindStepShpCh`, `#66` Track B)

Untrusted, proofs only. Proves `chArmShp : ChArmShp S ℓ Pt MP w hWin cap` for `haltedDrChArmC`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpCh

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Costed (e2eSig)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Comp Env Expr Sig Ty Var atomicE2EOps atomicSig e2eKeyIndTargetIface)
open _root_.CryptoGames.SM (leN maxN maxOptE orE pGet pSet posIdx posTy)
open WordRAM.Compile.InlinePlainOps (encode_plain_length)
open WordRAM.Compile.NatRange (Sat sat_mono)
open WordRAM.Native.PqLay (aEnc)
open WordRAM.Session.Fig8LiftSOK (envHd envTl)
open WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar wk1Comp)
open Game.PromotedCostedReds.KemFailTrackDslBase (kemTrackT prependHonestWireE stepKemFailSendC
  stepKemFailSendPairC stepPostKemSendE trCandIsSomeE trE_c trE_cand trE_e trE_sendCtr trE_sentB
  trE_st trMk)
open E2E.Dsl.DrSessionSimBookkeeping (e2eCompContainsE e2eEpMgmtE e2eGsB e2eGsChall e2eGsComp
  e2eGsCorrs e2eGsEpoch e2eGsIdx e2eGsLeaks e2eGsMaxAcc e2eGsMk e2eGsSt e2eGsTL e2eGsTrans e2eGsTy
  e2eGsWin e2eLeakE e2eRecComp e2eRecCt e2eRecMk e2eRecMsg e2eRecPos e2eRecordE e2eSafeChE)
open E2E.Dsl.HaltedDrSessionLifter (liftE2ECoinComp liftE2EExpr)
open E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy)
open E2E.Dsl.HaltedDrSessionSimSteps (finishHaltedSendBodyC haltedDrChArmC sendJoinedTy)
open E2E.Dsl.HaltedDrSessionSimStepsAux (drChSendStageC e2eChInTy e2eCoinsBadT e2eSendCallInTy)
open E2E.Dsl.HaltedDrTrackerDsl (prependHonestWireAtomicE sessHTy stepKemFailSendAtomicC)
open CompQuerySer (compKindAnsPred)
open Inst1 (hwPos)
open HaltedKindSimExpr (kindSessHShp kindUniformShp_le)
open HaltedKindKSupp (KESuppNF KESuppNF.conseq KESuppNF.tabledOp KESuppNF.true_post KSuppNF
  KSuppNF.bind KSuppNF.conseq KSuppNF.true_post env_eta_cons)
open HaltedKindKSuppAns (KESuppNF.tabledOp_ans)
open HaltedKindKSuppCong (KESuppNF.caseOpt KESuppNF.ite KESuppNF.pair KSuppNF.caseOpt
  KSuppNF.ite)
open HaltedKindKSuppExpr (KESuppNF.fst KESuppNF.letE KESuppNF.mem KESuppNF.of_qFree
  KESuppNF.snd KESuppNF.some)
open HaltedKindKSuppLift (KSuppNF.appLiftC liftE2ECoinComp_wk1Comp)
open HaltedKindKSuppRen (KSuppNF.wk1Comp)
open HaltedKindDrRecvSem (drOO env_get_succ env_get_zero eval_lift_letE_pair kePairL ksBindT
  ksIteT ksRetNone qFree_lift_noOp)
open HaltedKindDrSendSem (drSend_wire)
open HaltedKindDrTrFinishSem (drSendStageCall_wire)
open HaltedKindStepShp (ArmShpIn ArmShpPost ChArmShp gsShpK gsWFW_sat_ghostSt)
open HaltedKindDrRecvTailSem (GsWFW)
open HaltedKindStepShpDl (KemTailShp kemTailShp_mono pair_armShpIn_reassoc sat_u32_kem
  sat_u64_kem sat_bv256_kem sat_bv512_kem sat_gsShpK_mono sat_kindSessHShp_of_tail_and_wf)

/-- Shape of the intermediate game state `s1` produced by `e2eEpMgmtE` from a `gsShpK ℓ Pt k`
input. -/
@[expose] def EpMgmtShp (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (k : ℕ)
    (s1 : (gsAtomicTy ℓ Pt).denote) : Prop :=
  Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) s1 ∧
    (s1.2.2.2.2.1.1 ≤ k + 2 ^ 32 ∧ s1.2.2.2.2.1.2 ≤ k + 2 ^ 32) ∧
    s1.2.2.2.2.2.2.1.length ≤ k ∧
    s1.2.2.2.2.2.2.2.1.length ≤ k ∧
    s1.2.2.2.2.2.2.2.2.1.length ≤ k

section Helpers

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w cap : ℕ}

set_option hygiene false in
local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
set_option hygiene false in
local notation "KI" => e2eKeyIndTargetIface S ℓ Pt
set_option hygiene false in
local notation "EB" => CryptoVerification.E2E.Costed.B
set_option hygiene false in
local notation "EG" => CryptoVerification.E2E.Costed.GhostStT
set_option hygiene false in
local notation "EP" => CryptoVerification.E2E.Costed.PlainT

private theorem succ_le_succ_k32 {n k : ℕ} (h : n ≤ k + 2 ^ 32) : n + 1 ≤ (k + 1) + 2 ^ 32 := by
  omega

private theorem le_succ_k32 {n k : ℕ} (h : n ≤ k + 2 ^ 32) : n ≤ (k + 1) + 2 ^ 32 := by
  omega

private theorem ite_epMgmt_cases {α : Type} {P : α → Prop} (c1 c2 c3 c4 : Bool)
    (f : α → α) (s0 sOut sL sB2 : α) (h1 : P (f sL)) (h2 : P (f sB2)) (h3 : P s0)
    (h : (if c1 = true then
      (if c2 = true then none else some (f (if c3 = true then sL else sB2)))
      else (if c4 = true then none else some s0)) = some sOut) : P sOut := by
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;>
    simp only [↓reduceIte, Bool.false_eq_true, Option.some.injEq, reduceCtorEq] at h
  all_goals (subst h; assumption)

private theorem epMgmtShp_of_gsShpK {k : ℕ} {s0 : (gsAtomicTy ℓ Pt).denote}
    (hgs0 : Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) s0) : EpMgmtShp ℓ k s0 :=
  ⟨sat_gsShpK_mono (Nat.le_succ k) hgs0, ⟨hgs0.2.2.2.2.1.1, hgs0.2.2.2.2.1.2⟩,
    hgs0.2.2.2.2.2.2.1.1, hgs0.2.2.2.2.2.2.2.1.1, hgs0.2.2.2.2.2.2.2.2.1.1⟩

theorem sat_e2eEpMgmtE {k : ℕ} (Δ qep : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (sE : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (pE badE : Expr (drOO ℓ MP) Γ .bool)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hgs0 : Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) ((liftE2EExpr (Pt := Pt) sE).eval ρ))
    {sOut : (gsAtomicTy ℓ Pt).denote}
    (heval : (liftE2EExpr (Pt := Pt) (e2eEpMgmtE Δ qep sE pE badE)).eval ρ = some sOut) :
    EpMgmtShp ℓ k sOut := by
  let lE : ∀ {Γ' t'}, Expr (drOO ℓ MP) Γ' t' → Expr _ (liftCtx (Pt := Pt) Γ') (liftTy (Pt := Pt) t') :=
    fun e => liftE2EExpr (Pt := Pt) e
  unfold e2eEpMgmtE at heval; rw [eval_lift_letE_pair] at heval
  change (lE (Γ' := .prod (e2eGsTy ℓ) (.prod .bool .bool) :: Γ) (t' := .opt (e2eGsTy ℓ)) _).eval
    (.cons (t := liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) (.prod .bool .bool)))
      ((lE sE).eval ρ, ((lE pE).eval ρ, (lE badE).eval ρ)) ρ) = some sOut at heval
  generalize (lE sE).eval ρ = s0 at hgs0 heval
  generalize (lE pE).eval ρ = p0 at heval
  generalize (lE badE).eval ρ = bad0 at heval
  let Γ1 : List (Ty (e2eSig ℓ)) := .prod (e2eGsTy ℓ) (.prod .bool .bool) :: Γ
  let ρ1 : Env (liftCtx (Pt := Pt) Γ1) := .cons (s0, (p0, bad0)) ρ
  let mkE : Expr (drOO ℓ MP) (e2eGsTy ℓ :: Γ1) (e2eGsTy ℓ) :=
    e2eGsMk (e2eGsSt .v0) (e2eGsB .v0) (e2eGsWin .v0)
      (pSet (e2eGsEpoch .v0) (.fst (.snd .v1)) (.add (pGet (e2eGsEpoch .v0) (.fst (.snd .v1))) (.nat 1)))
      (pSet (e2eGsIdx .v0) (.fst (.snd .v1)) (.nat 0)) (e2eGsTL .v0) (e2eGsTrans .v0)
      (e2eGsChall .v0) (e2eGsComp .v0) (e2eGsMaxAcc .v0) (e2eGsLeaks .v0) (e2eGsCorrs .v0)
  have hmk : ∀ sB : (gsAtomicTy ℓ Pt).denote, EpMgmtShp ℓ k sB → sB.2.2.2.1 = s0.2.2.2.1 →
      EpMgmtShp ℓ k ((lE mkE).eval (.cons (t := liftTy (Pt := Pt) (e2eGsTy ℓ)) sB ρ1)) := by
    intro sB ⟨hsB, ⟨hidxA, hidxB⟩, htrL, hchL, hcpL⟩ hepEq
    have hep0A : sB.2.2.2.1.1 ≤ k + 2 ^ 32 := hepEq ▸ hgs0.2.2.2.1.1
    have hep0B : sB.2.2.2.1.2 ≤ k + 2 ^ 32 := hepEq ▸ hgs0.2.2.2.1.2
    dsimp only [lE, mkE, ρ1, Γ1, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL,
      e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, pGet, pSet,
      liftE2EExpr, liftCtx, liftTy, Expr.eval, Expr.v0, Expr.v1, liftVar, env_get_zero, env_get_succ]
    refine ⟨⟨hsB.1, hsB.2.1, hsB.2.2.1, ?_, ?_, hsB.2.2.2.2.2.1, hsB.2.2.2.2.2.2.1,
      hsB.2.2.2.2.2.2.2.1, hsB.2.2.2.2.2.2.2.2.1, hsB.2.2.2.2.2.2.2.2.2.1,
      hsB.2.2.2.2.2.2.2.2.2.2.1, hsB.2.2.2.2.2.2.2.2.2.2.2⟩, ?_, htrL, hchL, hcpL⟩
    · cases p0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        [exact ⟨succ_le_succ_k32 hep0A, le_succ_k32 hep0B⟩;
         exact ⟨le_succ_k32 hep0A, succ_le_succ_k32 hep0B⟩]
    · cases p0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        [exact ⟨Nat.zero_le _, le_succ_k32 hidxB⟩; exact ⟨le_succ_k32 hidxA, Nat.zero_le _⟩]
    · cases p0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        [exact ⟨Nat.zero_le _, hidxB⟩; exact ⟨hidxA, Nat.zero_le _⟩]
  let ep1E : Expr (drOO ℓ MP) Γ1 .nat := .add (pGet (e2eGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1)
  have hLeak : let sL := (lE (e2eLeakE (.fst .v0) ep1E)).eval ρ1
      EpMgmtShp ℓ k sL ∧ sL.2.2.2.1 = s0.2.2.2.1 := by
    have h0k := sat_gsShpK_mono (Nat.le_succ k) hgs0
    have htl : Sat (aEnc ℓ Pt) (.opt .nat) (k + 2 ^ 32) s0.2.2.2.2.2.1 := hgs0.2.2.2.2.2.1
    unfold e2eLeakE; rw [eval_lift_letE_pair]
    have hl0 : (lE ep1E).eval ρ1 ≤ (k + 1) + 2 ^ 32 := by
      dsimp only [lE, ep1E, ρ1, Γ1, pGet, e2eGsEpoch, liftE2EExpr, liftCtx, liftTy, Expr.eval,
        Expr.v0, liftVar, env_get_zero]
      cases p0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        [exact succ_le_succ_k32 hgs0.2.2.2.1.1; exact succ_le_succ_k32 hgs0.2.2.2.1.2]
    generalize (lE ep1E).eval ρ1 = l0 at hl0 ⊢
    change (lE (Γ' := .prod (e2eGsTy ℓ) .nat :: Γ1) (t' := e2eGsTy ℓ) _).eval
      (.cons (t := liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) .nat)) (s0, l0) ρ1) |>
      fun sL => EpMgmtShp ℓ k sL ∧ sL.2.2.2.1 = s0.2.2.2.1
    let ρ2 : Env (liftCtx (Pt := Pt) (.prod (e2eGsTy ℓ) .nat :: Γ1)) := .cons (s0, l0) ρ1
    let maxE : Expr (drOO ℓ MP) (.prod (e2eGsTy ℓ) .nat :: Γ1) .nat :=
      maxOptE (e2eGsTL (.fst .v0)) (.snd .v0)
    dsimp only [lE, liftE2EExpr, Expr.eval]
    have hm : (lE maxE).eval ρ2 ≤ (k + 1) + 2 ^ 32 := by
      dsimp only [lE, maxE, ρ2, ρ1, Γ1, maxOptE, maxN, leN, e2eGsTL, liftE2EExpr, liftCtx, liftTy,
        Expr.eval, Expr.v0, Expr.v1, liftVar, env_get_zero, env_get_succ]
      cases h0t : s0.2.2.2.2.2.1 with
      | none => exact hl0
      | some t0 =>
        rw [h0t] at htl
        change t0 ≤ k + 2 ^ 32 at htl
        dsimp only
        have hite : ∀ (c : Bool) (a b : ℕ), a ≤ (k + 1) + 2 ^ 32 → b ≤ (k + 1) + 2 ^ 32 →
            (if c = true then a else b) ≤ (k + 1) + 2 ^ 32 := fun c _ _ ha hb => by
          cases c <;> assumption
        exact hite _ _ _ hl0 (le_succ_k32 htl)
    generalize (lE maxE).eval ρ2 = m at hm ⊢
    dsimp only [ρ2, ρ1, Γ1, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL,
      e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, liftE2EExpr,
      liftCtx, liftTy, Expr.eval, Expr.v0, Expr.v1, liftVar, env_get_zero, env_get_succ]
    exact ⟨⟨⟨h0k.1, h0k.2.1, h0k.2.2.1, h0k.2.2.2.1, h0k.2.2.2.2.1, hm, h0k.2.2.2.2.2.2.1,
        h0k.2.2.2.2.2.2.2.1, h0k.2.2.2.2.2.2.2.2.1, h0k.2.2.2.2.2.2.2.2.2.1,
        ⟨Nat.succ_le_succ hgs0.2.2.2.2.2.2.2.2.2.2.1.1, fun z hz => (List.mem_cons.1 hz).elim
          (fun h => h ▸ hm) (fun hz => h0k.2.2.2.2.2.2.2.2.2.2.1.2 z hz)⟩,
        h0k.2.2.2.2.2.2.2.2.2.2.2⟩,
      ⟨hgs0.2.2.2.2.1.1, hgs0.2.2.2.2.1.2⟩, hgs0.2.2.2.2.2.2.1.1,
      hgs0.2.2.2.2.2.2.2.1.1, hgs0.2.2.2.2.2.2.2.2.1.1⟩, rfl⟩
  dsimp only [lE, Γ1, liftE2EExpr, liftCtx, liftTy, Expr.eval, Expr.v0, liftVar, env_get_zero] at heval
  exact ite_epMgmt_cases _ _ _ _
    (fun sB => (lE mkE).eval (.cons (t := liftTy (Pt := Pt) (e2eGsTy ℓ)) sB ρ1))
    s0 sOut _ s0 (hmk _ hLeak.1 hLeak.2) (hmk s0 (epMgmtShp_of_gsShpK hgs0) rfl)
    (epMgmtShp_of_gsShpK hgs0) heval

private theorem sat_e2eRecordE {k : ℕ} (hk : k + 1 ≤ 2 ^ 144) (q Δ : ℕ)
    {Γ : List (Ty (e2eSig ℓ))} (sE : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ))
    (pE : Expr (drOO ℓ MP) Γ .bool) (stE : Expr (drOO ℓ MP) Γ EG) (posE : Expr (drOO ℓ MP) Γ posTy)
    (msgE : Expr (drOO ℓ MP) Γ EP) (ctE : Expr (drOO ℓ MP) Γ (EB 32))
    (isChallE : Expr (drOO ℓ MP) Γ .bool) (ρ : Env (liftCtx (Pt := Pt) Γ))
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
      ((liftE2EExpr (Pt := Pt) pE).eval ρ, ((liftE2EExpr (Pt := Pt) stE).eval ρ,
        ((liftE2EExpr (Pt := Pt) posE).eval ρ, ((liftE2EExpr (Pt := Pt) msgE).eval ρ,
          ((liftE2EExpr (Pt := Pt) ctE).eval ρ, (liftE2EExpr (Pt := Pt) isChallE).eval ρ))))) := rfl
  unfold e2eRecordE at hWFW ⊢; rw [eval_lift_letE_pair, hp6] at hWFW ⊢
  generalize (liftE2EExpr (Pt := Pt) sE).eval ρ = s0 at hs1 hWFW ⊢
  generalize (liftE2EExpr (Pt := Pt) pE).eval ρ = p0 at hWFW ⊢
  generalize (liftE2EExpr (Pt := Pt) stE).eval ρ = st0 at hWFW ⊢
  generalize (liftE2EExpr (Pt := Pt) posE).eval ρ = pos0 at hposEp hposIdx hWFW ⊢
  generalize (liftE2EExpr (Pt := Pt) msgE).eval ρ = msg0 at hWFW ⊢
  generalize (liftE2EExpr (Pt := Pt) ctE).eval ρ = ct0 at hct hWFW ⊢
  generalize (liftE2EExpr (Pt := Pt) isChallE).eval ρ = ch0 at hWFW ⊢
  rw [eval_lift_letE_pair] at hWFW ⊢
  generalize (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT) (e2eSafeChE Δ (.fst .v0) (.fst (.snd .v0)))).eval _ =
    safe0 at hWFW ⊢
  generalize (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT)
    (e2eCompContainsE q (.fst .v0) (.fst (.snd (.snd (.snd .v0)))))).eval _ = inComp0 at hWFW ⊢
  obtain ⟨⟨-, hb, hwin, hep, ⟨hidx1A, hidx1B⟩, htL, ⟨-, htrElems⟩, ⟨-, hchElems⟩, ⟨-, hcpElems⟩,
    hma, hleaks, hcorrs⟩, -, htrLen, hchLen, hcpLen⟩ := hs1
  refine ⟨⟨gsWFW_sat_ghostSt hk hWFW.1, gsWFW_sat_ghostSt hk hWFW.2⟩, ?_⟩
  dsimp only [e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
    e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, e2eRecMk, e2eRecPos, e2eRecMsg,
    e2eRecCt, e2eRecComp, pSet, posIdx, orE, liftE2EExpr, liftCtx, liftTy, Expr.eval, Expr.v0,
    Expr.v1, Expr.v2, liftVar, env_get_zero, env_get_succ]
  have hposSat : Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) posTy)
      ((), ((k + 1) + 2 ^ 32, (k + 1) + 2 ^ 32)) pos0 := ⟨trivial, hposEp, hposIdx⟩
  refine ⟨hb, hwin, hep, ?_, htL, ?_, ?_, ?_, hma, hleaks, hcorrs⟩
  · cases p0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      [exact ⟨hposIdx, hidx1B⟩; exact ⟨hidx1A, hposIdx⟩]
  · refine ⟨(by
        change _ ≤ k + 1; simp only [List.length_cons, List.length_map]
        have := List.length_take_le' q s0.2.2.2.2.2.2.1; omega), fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨hposSat,
        ⟨by show ℓ / 32 + 1 ≤ 2 * ℓ + 2 ^ 21; omega,
         by show (aEnc ℓ Pt .plain msg0).length ≤ 18 * ℓ + 2 ^ 25
            have hlen := encode_plain_length ℓ Pt msg0
            change (aEnc ℓ Pt .plain msg0).length = 8 * ℓ at hlen
            rw [hlen]; omega⟩,
        ⟨by show (ct0.length + 32 - 1) / 32 ≤ 2 * ℓ + 2 ^ 21; omega,
         by show (aEnc ℓ Pt (.bytes 32) ct0).length ≤ 18 * ℓ + 2 ^ 25
            rw [aEnc_bytes_length]; omega⟩,
        trivial⟩
    · obtain ⟨r, hrTake, rfl⟩ := List.mem_map.1 hz
      have hr := htrElems r (List.mem_of_mem_take hrTake)
      exact ⟨hr.1, hr.2.1, hr.2.2.1, trivial⟩
  · cases ch0 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨hchLen.trans (Nat.le_succ k), hchElems⟩
    · exact ⟨Nat.succ_le_succ hchLen, fun z hz => (List.mem_cons.1 hz).elim (· ▸ hposSat) (hchElems z)⟩
  · cases safe0 <;> cases inComp0 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨Nat.succ_le_succ hcpLen, fun z hz => (List.mem_cons.1 hz).elim (· ▸ hposSat) (hcpElems z)⟩
    all_goals exact ⟨hcpLen.trans (Nat.le_succ k), hcpElems⟩

private theorem sat_cand_opt (cd : Option (BitVec 512 × BitVec 256)) :
    Sat (aEnc ℓ Pt) (.opt (.prod (_root_.ReductionDsl.BV512 (ℓ := ℓ) (Pt := Pt))
        (_root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt))))
      ((2 * ℓ + 130000, 18 * ℓ + 2 ^ 21), (2 * ℓ + 130000, 18 * ℓ + 2 ^ 21)) cd := by
  rcases cd with _ | ⟨s, r⟩
  · exact trivial
  · exact ⟨sat_bv512_kem s, sat_bv256_kem r⟩

private theorem kemTailShp_full {k q : ℕ} {tr : (kemTrackT ℓ Pt).denote}
    (htr : KemTailShp ℓ k tr) (qB : Bool) (msgEpoch : BitVec 64) (suf : Bytes)
    (hsuf : 9 * suf.length + 1 ≤ 2 ^ 20) (epIdx : ℕ) (ctrBv : BitVec 32)
    (cd : Option (BitVec 512 × BitVec 256)) {e c st} :
    let sc := if qB = true then tr.2.2.2.2.1.2 else tr.2.2.2.2.1.1
    let sc' : ℕ → ℕ := fun j => if j = epIdx then sc epIdx + 1 else sc j
    KemTailShp ℓ (k + 1) (e, (c, (st, ((tr.2.2.2.1 ++ [((msgEpoch, suf), ctrBv)]).take (q + 1),
      ((if qB = true then tr.2.2.2.2.1.1 else sc', if qB = true then sc' else tr.2.2.2.2.1.2), cd))))) := by
  have htr' := kemTailShp_mono (Nat.le_succ k) htr
  have hsbLen : tr.2.2.2.1.length ≤ k := htr.1.1
  have hscA : ∀ j, tr.2.2.2.2.1.1 j ≤ k + 2 ^ 32 := htr.2.1.1
  have hscB : ∀ j, tr.2.2.2.2.1.2 j ≤ k + 2 ^ 32 := htr.2.1.2
  refine ⟨⟨(by
      change (List.take (q + 1) (tr.2.2.2.1 ++ [((msgEpoch, suf), ctrBv)])).length ≤ k + 1
      have h1 := List.length_take_le' (q + 1) (tr.2.2.2.1 ++ [((msgEpoch, suf), ctrBv)])
      simp only [List.length_append, List.length_singleton] at h1; omega), fun z hz => ?_⟩,
    ?_, sat_cand_opt cd⟩
  · rcases List.mem_append.1 (List.mem_of_mem_take hz) with hz0 | hz1
    · exact htr'.1.2 z hz0
    · simp only [List.mem_singleton] at hz1; subst hz1
      exact ⟨⟨sat_u64_kem msgEpoch,
        ⟨by show (suf.length + 64 - 1) / 64 ≤ 2 * ℓ + 130000; omega,
         by show (aEnc ℓ Pt (.bytes 64) suf).length ≤ 18 * ℓ + 2 ^ 21
            rw [aEnc_bytes_length]; omega⟩⟩,
        sat_u32_kem ctrBv⟩
  · cases qB <;> refine ⟨fun j => ?_, fun j => ?_⟩
    · change _ ≤ (k + 1) + 2 ^ 32; simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> [exact succ_le_succ_k32 (hscA epIdx); exact le_succ_k32 (hscA j)]
    · exact htr'.2.1.2 j
    · exact htr'.2.1.1 j
    · change _ ≤ (k + 1) + 2 ^ 32; simp only [↓reduceIte]
      split_ifs <;> [exact succ_le_succ_k32 (hscB epIdx); exact le_succ_k32 (hscB j)]

private theorem stepKemFailSend_tailShp (hWin : RAMWordWindow w) (q k : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {Pre : Env Γ → Prop} (trE : Expr KO Γ (kemTrackT ℓ Pt))
    (qBE : Expr KO Γ .bool) (rqE : Expr KO Γ _root_.ReductionDsl.BV512)
    (htr : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre trE
      (fun _ tr => KemTailShp ℓ k tr)) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre
      (stepKemFailSendAtomicC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) q (I := KI) trE qBE rqE)
      (fun _ y => KemTailShp ℓ (k + 1) y.2) := by
  unfold stepKemFailSendAtomicC stepKemFailSendC stepKemFailSendPairC
  refine KSuppNF.bind (Ra := fun _ (y : (Ty.prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt)).denote) =>
      KemTailShp ℓ (k + 1) y.1 ∧ KemTailShp ℓ (k + 1) y.2) ?_
    (KESuppNF.of_qFree rfl fun ρ ⟨_, h1, h2⟩ => by
      rw [env_eta_cons ρ]; dsimp only [trCandIsSomeE, trE_cand, Expr.eval, Expr.v0, env_get_zero]
      have hif : ∀ b : Bool, KemTailShp ℓ (k + 1)
          (if b = true then (true, (envHd ρ).2) else (false, (envHd ρ).1)).2 := fun b => by
        cases b <;> [exact h1; exact h2]
      exact hif _)
  refine KSuppNF.bind (kePairL htr) (ksBindT ?_)
  unfold stepPostKemSendE
  refine KESuppNF.letE (kePairL (KESuppNF.of_qFree (R := fun _ tr => KemTailShp ℓ k tr) rfl
    fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp.2)) ?_
  refine KESuppNF.caseOpt
    (Re := fun _ (o : Option ((_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32).denote ×
        BitVec 64 × Option (BitVec 64 × BitVec 256) ×
        (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 64).denote)) =>
      ∀ v₁ ep ek suf, o = some (v₁, ep, ek, suf) → 9 * suf.length + 1 ≤ 2 ^ 20) ?_
    (KESuppNF.of_qFree rfl fun ρ hp => by
      have htr0 := kemTailShp_mono (Nat.le_succ k) hp.1.2
      cases ρ
      exact ⟨⟨htr0.1, htr0.2.1, sat_cand_opt _⟩, ⟨htr0.1, htr0.2.1, sat_cand_opt _⟩⟩)
    (KESuppNF.of_qFree rfl fun ρ hp => by
      have htr1 := hp.1.2; have htr1' := kemTailShp_mono (Nat.le_succ k) htr1
      rcases h : envHd ρ with ⟨v₁, ep, ek, suf⟩
      have hsuf := hp.2 v₁ ep ek suf (congrArg some h)
      rw [env_eta_cons ρ, env_eta_cons (envTl ρ), h]
      dsimp only [trMk, trE_e, trE_c, trE_st, trE_sentB, trE_sendCtr,
        Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.pGet,
        Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.pSet,
        Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ]
      exact ⟨kemTailShp_full (q := q) htr1 _ ep suf hsuf _ _ _, ⟨htr1'.1, htr1'.2.1, sat_cand_opt _⟩⟩)
  refine KESuppNF.snd (@KESuppNF.tabledOp_ans S ℓ w cap Pt _ ⟨MP.sp.lam⟩ ⟨MP.sp.lam⟩ MP hWin _ _
    _ rfl _ (by exact trivial) _ _ (KESuppNF.true_post _) fun _ _ _ _ y hy _ _ _ suf hv => by
      obtain ⟨_, y₂⟩ := y
      dsimp only at hv
      subst hv
      have hb : (aEnc ℓ Pt (.bytes 64) suf).length ≤ 2 ^ 20 := (hy rfl).2.2.2.2.2.2
      rwa [aEnc_bytes_length] at hb)

private theorem finishHaltedSendBody_shp (hWin : RAMWordWindow w) (q k : ℕ)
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
  refine KSuppNF.caseOpt (Re := fun (ρ : Env (sendJoinedTy ℓ Pt :: Δctx)) o => o = (envHd ρ).1)
    (KESuppNF.of_qFree rfl fun ρ _ => by cases ρ; rfl)
    (KESuppNF.of_qFree rfl fun ρ hp => by
      obtain ⟨hgs, hsh, -⟩ := hPre ρ hp.1; cases ρ
      exact ⟨fun _ => sat_gsShpK_mono (Nat.le_succ k) hgs, fun _ =>
        sat_mono (aEnc ℓ Pt) (sessHTy ℓ Pt) (kindSessHShp ℓ k) (kindSessHShp ℓ (k + 1)) _
          ⟨kindUniformShp_le le_rfl le_rfl (Nat.le_succ k)
            (Nat.add_le_add_right (Nat.le_succ k) (2 ^ 32)) _,
           Nat.le_succ k, ⟨le_rfl, le_rfl⟩, trivial⟩ hsh⟩) ?_
  refine KSuppNF.bind (Ra := fun _ (y : (Ty.prod .bool (kemTrackT ℓ Pt)).denote) => KemTailShp ℓ (k + 1) y.2)
    (stepKemFailSend_tailShp hWin q k _ _ _ (KESuppNF.of_qFree rfl fun ρ hp => by
      have hsh := (hPre (envTl ρ) hp.1).2.1
      rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hsh.1.2.2.2)) ?_
  refine ksIteT
    (KESuppNF.of_qFree rfl fun ρ hp => by
      obtain ⟨hgs, hsh, -⟩ := hPre (envTl (envTl ρ)) hp.1.1
      have htailOut := hp.2; have hhwLen := hsh.2.1
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
      exact ⟨fun _ => sat_gsShpK_mono (Nat.le_succ k) hgs, fun hwf =>
        sat_kindSessHShp_of_tail_and_wf htailOut (hhwLen.trans (Nat.le_succ k)) hwf⟩)
    (KESuppNF.of_qFree rfl fun ρ hp => by
      obtain ⟨-, hsh, hstage⟩ := hPre (envTl (envTl ρ)) hp.1.1
      have hgsRec := hstage (envHd (envTl ρ)) hp.1.2.symm
      have htailOut := hp.2; have hhwLen := hsh.2.1
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
      dsimp only [prependHonestWireAtomicE, prependHonestWireE, Expr.eval, Expr.v0, Expr.v1, Expr.v2,
        env_get_zero, env_get_succ]
      exact ⟨hgsRec, fun hwf => sat_kindSessHShp_of_tail_and_wf htailOut (Nat.succ_le_succ hhwLen) hwf⟩)

/-- **Challenge arm shape (`ChArmShp`).** -/
theorem chArmShp {hWin : RAMWordWindow w} : ChArmShp S ℓ Pt MP w hWin cap := by
  intro k q qep _ hk Γ P gsE shE argE hin
  let lE : ∀ {Γ' t'}, Expr (drOO ℓ MP) Γ' t' → Expr _ (liftCtx (Pt := Pt) Γ') (liftTy (Pt := Pt) t') :=
    fun e => liftE2EExpr (Pt := Pt) e
  unfold haltedDrChArmC
  refine KSuppNF.bind (pair_armShpIn_reassoc argE hin) ?_
  refine KSuppNF.bind (Ra := fun _ (o : Option (BitVec 512 × (Bytes × (gsAtomicTy ℓ Pt).denote))) =>
      ∀ v, o = some v → GsWFW (k + 1) v.2.2 → Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) v.2.2)
    (KSuppNF.appLiftC (Ra := fun _ (x : (liftTy (Pt := Pt) (e2eChInTy ℓ)).denote) =>
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) x.1)
      (KESuppNF.of_qFree rfl fun ρ hp => by cases ρ; exact hp.2.1.1)
      (KSuppNF.conseq
        (P := fun (ρ : Env [liftTy (Pt := Pt) (e2eChInTy ℓ)]) =>
          Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (envHd ρ).1)
        (R := fun _ (o : Option (BitVec 512 × (Bytes × (gsAtomicTy ℓ Pt).denote))) =>
          ∀ v, o = some v → GsWFW (k + 1) v.2.2 →
            Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) v.2.2)
        ?_ (fun _ ⟨_, _, hx⟩ => hx) fun _ _ _ h => h) fun _ _ _ _ _ h => h) ?_
  · dsimp only [drChSendStageC, liftE2ECoinComp]
    refine ksIteT ksRetNone (ksBindT (KSuppNF.caseOpt
      (Re := fun _ (o : Option (gsAtomicTy ℓ Pt).denote) => ∀ s1, o = some s1 → EpMgmtShp ℓ k s1)
      (KESuppNF.of_qFree (qFree_lift_noOp _ rfl) fun ρ hp s1 hs1 => by
        have hgs0 : Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k)
            ((lE (.fst (.v1 : Expr (drOO ℓ MP) [e2eCoinsBadT ℓ, e2eChInTy ℓ] (e2eChInTy ℓ)))).eval ρ) := by
          rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp
        exact sat_e2eEpMgmtE (MP := MP) (2 + 1) qep (Γ := [e2eCoinsBadT ℓ, e2eChInTy ℓ])
          (.fst .v1) (.fst (.snd .v1)) (.snd .v0) ρ hgs0 hs1)
      ksRetNone (ksIteT ksRetNone (ksBindT ?_))))
    refine KSuppNF.bind (Ra := fun _ (y : (liftTy (Pt := Pt) (.prod EG (EB 32))).denote) =>
        y.2.length ≤ 2 * ℓ + 130000) ?_ ?_
    · rw [liftE2ECoinComp_wk1Comp _ rfl]
      exact (KSuppNF.wk1Comp (drSendStageCall_wire
        (fun P e => @drSend_wire S ℓ Pt _ MP w ⟨MP.sp.lam⟩ ⟨MP.sp.lam⟩ hWin cap _ P e)
        (P := fun _ => True))).conseq (fun _ _ => trivial) fun _ _ _ h => h
    · refine KESuppNF.of_qFree (qFree_lift_noOp _ rfl) fun ρ hp v hv hWFW => ?_
      let Γr : List (Ty (e2eSig ℓ)) :=
        [.prod EG (EB 32), e2eSendCallInTy ℓ, e2eGsTy ℓ, e2eCoinsBadT ℓ, e2eChInTy ℓ]
      let posE : Expr (drOO ℓ MP) Γr posTy :=
        .pair (.fst (.snd .v4)) (.pair (pGet (e2eGsEpoch .v2) (.fst (.snd .v4)))
          (.add (pGet (e2eGsIdx .v2) (.fst (.snd .v4))) (.nat 1)))
      let msgE : Expr (drOO ℓ MP) Γr EP :=
        .ite (e2eGsB (.fst .v4)) (.fst (.snd (.snd (.snd .v4)))) (.fst (.snd (.snd .v4)))
      have hvv : v.2.2 = (lE (e2eRecordE q (2 + 1) .v2 (.fst (.snd .v4)) (.fst .v0) posE msgE
          (.snd .v0) (.bool true))).eval ρ := by cases hv; rfl
      rw [hvv] at hWFW ⊢
      have hs1 : EpMgmtShp ℓ k ((lE (.v2 : Expr (drOO ℓ MP) Γr (e2eGsTy ℓ))).eval ρ) := by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hp.1.2 _ rfl
      have hct : ((lE (.snd (.v0 : Expr (drOO ℓ MP) Γr _))).eval ρ).length ≤ 2 * ℓ + 130000 := by
        cases ρ; exact hp.2
      have hpos : ((lE posE).eval ρ).2.1 ≤ (k + 1) + 2 ^ 32 ∧
          ((lE posE).eval ρ).2.2 ≤ (k + 1) + 2 ^ 32 := by
        have hepS1 := hs1.1.2.2.2.1; have hidxS1 := hs1.2.1
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨c, _⟩⟩⟩⟩⟩
        dsimp only [lE, posE, Γr, pGet, e2eGsEpoch, e2eGsIdx, liftE2EExpr, liftCtx, liftTy,
          Expr.eval, Expr.v0, Expr.v2, Expr.v4, liftVar, env_get_zero, env_get_succ] at hepS1 hidxS1 ⊢
        by_cases hc : c.2.1 = true <;> simp only [hc, ↓reduceIte] <;>
          [exact ⟨hepS1.2, succ_le_succ_k32 hidxS1.2⟩; exact ⟨hepS1.1, succ_le_succ_k32 hidxS1.1⟩]
      exact sat_e2eRecordE (MP := MP) (Γ := Γr) hk q (2 + 1) .v2 (.fst (.snd .v4)) (.fst .v0)
        posE msgE (.snd .v0) (.bool true) ρ hs1 hpos.1 hpos.2 hct hWFW
  · refine KSuppNF.bind (Ra := fun _ (j : (sendJoinedTy ℓ Pt).denote) =>
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) j.2.1 ∧
        Sat (aEnc ℓ Pt) (sessHTy ℓ Pt) (kindSessHShp ℓ k) j.2.2.1 ∧
        ∀ v, j.1 = some v → GsWFW (k + 1) v.2.2 → Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) v.2.2)
      (KESuppNF.of_qFree rfl fun ρ hp => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨hp.1.2.1.1, hp.1.2.2.1, hp.2⟩)
      (finishHaltedSendBody_shp hWin q k fun _ hp => hp.2)

end Helpers

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpCh
