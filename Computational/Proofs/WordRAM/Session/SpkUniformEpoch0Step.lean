/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SpkUniformEpoch0SimReach  -- proof-setup: allow-public-import U0StepCert, E0KemSendStepSpec, and uniformStartRed_tightRuntime_of_stepCert appear in public theorems here
public import Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Step  -- proof-setup: allow-public-import preSendE2EC, postSendE2EC, sendArmC, and r1OracleStepTrackC appear in public SessOK theorems here
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
import Computational.Proofs.E2E.Dsl.SpqrSim
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step
import Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrCost
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.SpecLemmas.Session.ACD19.SM.CostedTables
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkDrSimCombinators
import Computational.Proofs.WordRAM.Session.SpkDrSimDrRecv
import Computational.Proofs.WordRAM.Session.SpkDrSimDrSend
import Computational.Proofs.WordRAM.Session.SpkDrSimSpqr
import Computational.Proofs.WordRAM.Session.SpkEpoch0Assemble
import Computational.Proofs.WordRAM.Session.SpkEpoch0GsBookkeeping
import Computational.Proofs.WordRAM.Session.SpkEpoch0InjArm
import Computational.Proofs.WordRAM.Session.SpkEpoch0InjRefuse
import Computational.Proofs.WordRAM.Session.SpkEpoch0Side
import Computational.Proofs.WordRAM.Session.SpkEpoch0Step
import Computational.Proofs.WordRAM.Session.SpkSessCodec
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `Session/SpkUniformEpoch0Step`

**Not trusted.** `#26`-specific step certificates and outer `classifyQryE` dispatcher for
`v1SessionRedsHaltedClamped.uniformStartRed`:

* **§1 Unconditional inject-arm certificate `u0IjArm_cert`** on `drIjArmC` (composing
  `SpkEpoch0InjRefuse.e0IjRefuse_ok`, `SpkDrSimDrRecv.ok_drReceiveC`,
  `SpkEpoch0InjArm.fw_e2eTrivialA`, and `SpkEpoch0GsBookkeeping.fw_e2eAcceptE`).
* **§2 Send/challenge arm certificates**: unconditional `u0PreSend_cert` (`preSendE2EC`),
  unconditional `u0PostSend_cert` (`postSendE2EC`), and `u0SendArm_of_kem` (`sendArmC` from
  `E0KemSendStepSpec`).
* **§3 Outer `classifyQryE` step dispatcher `u0StepCert_of_kemCerts` and end-to-end `#26`
  assembly `uniformStartRed_tightRuntime_of_kemCerts`**, reducing leaf `#26` to ONLY the two shared
  KemFail tracker specs (`E0KemSendStepSpec` + `E0KemDeliverPostSpec`).
* **§4 Named Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`) witnesses** on
  `Pt = BitVec 256` with zero `n ≤ ramWireMax` assumption.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (boolEq healedByE leN maxN maxOptE orE otherE pGet pSet posEq posEpoch posIdx
  posSender posTy sendsInE)
open CryptoVerification.E2E (Bytes v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.Costed (e2eOps e2eSig smQT smRT)
open CryptoVerification.E2E.RAM (SessG sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicUnifBase B BV256 BV512 Comp Env Expr GhostStT Ops PlainT Sig Ty
  UniformSamplerTag atomicSessionOps atomicSig coinOnlyIface e2eSessionCodec)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drIjArmC e2eSamIfNec512C)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eCompContainsE e2eEpMgmtE e2eGsB
  e2eGsChall e2eGsComp e2eGsCorrs e2eGsEpoch e2eGsIdx e2eGsLeaks e2eGsMaxAcc e2eGsMk e2eGsSetWin
  e2eGsSt e2eGsTL e2eGsTrans e2eGsTy e2eGsWin e2eLeakE e2eRecComp e2eRecCt e2eRecMk e2eRecMsg
  e2eRecPos e2eRecTy e2eRecordE e2eSafeChE e2eSendOKE e2eTrivialE recvResultAccE recvResultRejE
  smRRecvE)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (coinE2EIface
  coinE2ESamplers liftCompCoins liftCtx liftExpr liftTy liftVar zeroPqxdhPrims)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step (smRATy)
open Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init (callSub1C r1CrArmC
  sessionHaltedStTy)
open Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Step (classifyQryE
  postSendE2EC preSendE2EC preSendInTy preSendOutTy r1OracleStepTrackC sendArmC sendSomeContC)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (kemTrackT)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrCost (trE_cand)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bitVec)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_plain_len)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (witness_regimeA_fig8XS
  witness_regimeB_fig8XS)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (CtxOK GhostSnapTightW env_get_succ
  env_get_zero fitsW_of_lt64 ok_bind ok_caseOpt ok_caseSum ok_ite ok_monoB ok_noOpE ok_pairE
  ok_postQ ok_trivE)
open Computational.Proofs.WordRAM.Session.SpkDrSimDrRecv (ok_drReceiveC)
open Computational.Proofs.WordRAM.Session.SpkDrSimDrSend (ok_drSendC)
open Computational.Proofs.WordRAM.Session.SpkDrSimSpqr (coinE2ECompLift)
open Computational.Proofs.WordRAM.Session.SpkEpoch0Assemble (e0IjB_le_XS)
open Computational.Proofs.WordRAM.Session.SpkEpoch0GsBookkeeping (fw_e2eAcceptE)
open Computational.Proofs.WordRAM.Session.SpkEpoch0InjArm (e0IjElseB fw_e2eTrivialA ijConstMax
  ijFitsW_of_shapeOK ij_eval_liftExpr_pair)
open Computational.Proofs.WordRAM.Session.SpkEpoch0InjRefuse (e0IjRefuseB e0IjRefuse_ok e0IjScanB
  e0IjScanB_le)
open Computational.Proofs.WordRAM.Session.SpkEpoch0Side (e0_hnW_of_widthOK)
open Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach (E0GsArmCert E0GsFit
  E0KemDeliverPostSpec E0KemTrFit E0Reach E0RecFit E0RespFit E0StFit E0TrackFit e0Base e0Blob
  e0Cap e0Ctx e0Grow e0KemDlB e0_capFit)
open Computational.Proofs.WordRAM.Session.SpkEpoch0Step (e0_qenc_dl e0_qenc_ij)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (smRBits)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SessCoinTightRuntimeBounds SpkLiftCtx
  smRBits_length_le_spkSessRespCap)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (spkSessRespCap spkSessXS)
open Computational.Proofs.WordRAM.Session.SpkUniformEpoch0SimReach (E0KemSendStepSpec U0StepCert
 e0FindStepB e0KemSendB ok_callSub1C u0CrArm_cert u0DlArm_of_kem
 uniformStartRed_tightRuntime_of_stepCert)

namespace Computational.Proofs.WordRAM.Session.SpkUniformEpoch0Step

local macro "u0_cmax" : tactic => `(tactic| (
  simp only [ijConstMax, liftExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, smRRecvE, recvResultRejE,
    recvResultAccE, e2eGsWin, e2eGsSt, e2eGsSetWin, e2eGsMk, e2eGsB, e2eGsEpoch, e2eGsIdx,
    e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
    e2eCompContainsE, e2eRecMk, e2eRecPos, e2eRecMsg, e2eRecCt, e2eRecComp, e2eSendOKE,
    maxOptE, maxN, leN, posEq, posEpoch, posSender, posIdx, pGet, pSet, orE, otherE, boolEq,
    max_le_iff, Nat.zero_le, true_and, and_true]
  first | done | omega | (norm_num; done) | (norm_num at *; omega)))

private theorem fits_le40 {w x : ℕ} (hw : 64 ≤ w) (h : x ≤ 2 ^ 40) : Fits w x :=
  lt_of_le_of_lt h (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw))

private theorem fits_le41 {w x : ℕ} (hw : 64 ≤ w) (h : x ≤ 2 ^ 41) : Fits w x :=
  lt_of_le_of_lt h (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw))

private theorem le_add_e0Grow (N : ℕ) : N ≤ N + e0Grow := Nat.le_add_right N e0Grow

private theorem add1_le_add_e0Grow (N : ℕ) : N + 1 ≤ N + e0Grow :=
  Nat.add_le_add_left (by decide) N

section InjArm

variable (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
  (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
  (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "LE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam)

/-- The lifted `drIjArmC` payload of `r1OracleStepTrackC` (`Δ = 2 + 1`). -/
noncomputable abbrev u0IjGsArmA (q qep : ℕ) :
    Comp AOps (coinOnlyIface ℓ Pt)
      [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ))
        (liftTy (Pt := Pt) (.prod .bool (CryptoVerification.E2E.Costed.B 32)))]
      (.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))) :=
  liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
    (drIjArmC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT)
      (coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) (coinOnlyIface ℓ Pt))
      q (2 + 1) qep
      (Γ := [.prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))])
      (.fst .v0) (.snd .v0))

private abbrev u0IjInT (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  .prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))

private abbrev u0IjAccG (ℓ : ℕ) : List (Ty (e2eSig ℓ)) :=
  [.prod CryptoVerification.E2E.Costed.GhostStT
      (.prod .nat (.prod .nat (CryptoVerification.E2E.Costed.PlainT (ℓ := ℓ)))),
    .opt (.prod CryptoVerification.E2E.Costed.GhostStT
      (.prod .nat (.prod .nat (CryptoVerification.E2E.Costed.PlainT (ℓ := ℓ))))),
    CryptoVerification.E2E.Costed.BV256 (ℓ := ℓ), u0IjInT ℓ, u0IjInT ℓ]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
variable {ℓ Pt} in
private theorem e0GsFit_of_rest {e N : ℕ} {g g' : (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote}
    (h1 : g'.1 = g.1) (h2 : g'.2.2.2 = g.2.2.2) (h : E0GsFit ℓ Pt e N g) :
    E0GsFit ℓ Pt e N g' := by
  unfold E0GsFit at h ⊢
  rw [h1, h2]
  exact h

omit [BitCodec Pt] [SampleableType Pt] in
variable {ℓ Pt C K Dh encPt encT decT lam} in
private theorem u0_setWin_rest {Γ : List (Ty (e2eSig ℓ))}
    (s : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ (e2eGsTy ℓ))
    (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    ((LE (e2eGsSetWin s (.bool true))).eval ρ).1 = ((LE s).eval ρ).1 ∧
    ((LE (e2eGsSetWin s (.bool true))).eval ρ).2.2.2 = ((LE s).eval ρ).2.2.2 :=
  ⟨rfl, rfl⟩

/-- **Unconditional inject-arm certificate for `#26` (`drIjArmC`)** at budget
`e0IjRefuseB ℓ n q + e0IjElseB ℓ n`. -/
theorem u0IjArm_cert {q qep n : ℕ} (hq : q < 2 ^ 39) (hqep : qep < 2 ^ 39) (hℓ : ℓ < 10 ^ 6)
    (hnW : Fits w (16 * w * (n + 2 ^ 20))) :
    E0GsArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      (u0IjGsArmA ℓ Pt C K Dh encPt encT decT lam q qep)
      (fun a => (aEnc ℓ Pt (.bytes 32) a.2).length ≤ n)
      (e0IjRefuseB ℓ n q + e0IjElseB ℓ n) := by
  intro e N hN he
  set ctx := e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hw64 := ctx.hw64
  have hw192 := ctx.hw192
  have hWFit : Fits w (16 * w * (n + 64)) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hnW
  dsimp only [u0IjGsArmA, drIjArmC, liftCompCoins]
  refine ok_bind ctx
    (Qa := fun _ (v : (liftTy (Pt := Pt) (u0IjInT ℓ)).denote) =>
      E0GsFit ℓ Pt e N v.1 ∧ (aEnc ℓ Pt (.bytes 32) v.2.2).length ≤ n)
    (Bc := 0) (Bk := e0IjRefuseB ℓ n q + e0IjElseB ℓ n) ?_ ?_ (by omega)
  · refine ok_noOpE ctx _ rfl fun ρ hP _ => ⟨⟨trivial, trivial⟩, ?_⟩
    rcases ρ with _ | ⟨⟨g, p, c⟩, _⟩
    exact hP
  refine ok_ite ctx _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True)
    (Bb := e0IjRefuseB ℓ n q) (Bbody := e0IjElseB ℓ n) ?_ ?_ ?_ (by omega)
  · refine ok_postQ ctx
      (e0IjRefuse_ok ctx (n := n) (q := q) (Δ := 2 + 1) (e := e) (N := N) (Γ := [u0IjInT ℓ])
        (by omega) hℓ hnW hN (by norm_num) (fun ρ hP => hP.2))
      (fun _ y _ _ => by cases y <;> trivial) le_rfl
  · refine ok_noOpE ctx _ rfl fun ρ hP _ =>
      ⟨ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by u0_cmax)) _, ?_⟩
    rcases ρ with _ | ⟨⟨g, p, c⟩, _⟩
    rw [ij_eval_liftExpr_pair]
    exact ⟨fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
      (by intro _ h; cases h) (by intro _ h; cases h), hP.1.2.1.mono (by omega) (by omega)⟩
  refine ok_bind ctx (Qa := fun _ _ => True) (Bc := 6)
    (Bk := 0 + 330 * n + 8192 * ℓ + 8 * 2 ^ 36) ctx.ok_draw256 ?_
    (by simp only [e0IjElseB]; omega)
  refine ok_bind ctx
    (Qa := fun _ y => ∀ v, y = some v →
      GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
    (Bc := 0 + 330 * n + 8192 * ℓ + 8 * 2 ^ 36) (Bk := 0) ?_ ?_ (by omega)
  · refine ok_drReceiveC ctx (epMax := e) (W_c := n) (fits_le40 hw64 (by omega)) (by omega)
      hWFit (coinE2ECompLift (coinOnlyIface ℓ Pt) rfl)
      (Γ := [CryptoVerification.E2E.Costed.BV256, u0IjInT ℓ, u0IjInT ℓ])
      ((pGet (e2eGsSt Expr.v1.fst) Expr.v1.snd.fst).pair (Expr.v1.snd.snd.pair Expr.v0)) ?_
    refine ok_noOpE ctx _ rfl fun ρ hP _ =>
      ⟨ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by u0_cmax)) _, ?_⟩
    rcases ρ with _ | ⟨_, _ | ⟨⟨g, p, c⟩, _⟩⟩
    have hG : E0GsFit ℓ Pt e N g := hP.1.1.2.1
    refine ⟨?_, hP.1.1.2.2⟩
    cases p
    · exact hG.1
    · exact hG.2.1
  refine ok_caseOpt ctx _ _ _ (Pn := fun _ => True)
    (Qa := fun _ (v : (liftTy (Pt := Pt) (.prod CryptoVerification.E2E.Costed.GhostStT
        (.prod .nat (.prod .nat (CryptoVerification.E2E.Costed.PlainT (ℓ := ℓ)))))).denote) =>
      GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
    (Be := 0) (Bbody := 0) ?_ ?_ ?_ (by omega)
  · refine ok_noOpE ctx _ rfl fun ρ hP _ => ⟨trivial, ?_⟩
    rcases ρ with _ | ⟨y, _⟩
    cases y with
    | none => trivial
    | some v => exact hP.2 v rfl
  · refine ok_noOpE ctx _ rfl fun ρ hP _ =>
      ⟨ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by u0_cmax)) _, ?_⟩
    rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨g, _⟩, _⟩⟩⟩
    rw [ij_eval_liftExpr_pair]
    exact ⟨fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
      (by intro _ h; cases h) (by intro _ h; cases h), hP.1.1.1.1.2.1.mono (by omega) (by omega)⟩
  refine ok_ite ctx _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True)
    (Bb := 0) (Bbody := 0) ?_ ?_ ?_ (by omega)
  · refine ok_noOpE ctx _ rfl fun _ _ _ =>
      ⟨ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by u0_cmax)) _, by split <;> trivial⟩
  · refine ok_noOpE ctx _ rfl fun ρ hP _ =>
      ⟨ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by u0_cmax)) _, ?_⟩
    rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨g, _⟩, _⟩⟩⟩⟩
    rw [ij_eval_liftExpr_pair]
    exact ⟨fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
      (by intro _ h; cases h) (by intro _ h; cases h), hP.1.1.1.1.1.2.1.mono (by omega) (by omega)⟩
  refine ok_ite ctx _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True)
    (Bb := 0) (Bbody := 0) ?_ ?_ ?_ (by omega)
  · refine ok_noOpE ctx _ rfl fun ρ hP _ => ⟨?_, by split <;> trivial⟩
    rcases ρ with _ | ⟨v, _ | ⟨y, _ | ⟨r, _ | ⟨⟨g, p, c⟩, ρ0⟩⟩⟩⟩
    have hG : E0GsFit ℓ Pt e N g := hP.1.1.1.1.1.2.1
    exact fw_e2eTrivialA (Γ := u0IjAccG ℓ) hw64 q (2 + 1) (by omega) (by norm_num) (.fst .v3)
      (.pair (otherE (.fst (.snd .v3))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
      (.cons v (.cons y (.cons r (.cons (g, p, c) ρ0)))) trivial
      (ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by u0_cmax)) _)
      (fun t ht => (hG.2.2.2.2.2.2.1 t ht).trans (Nat.le_of_lt hN))
  · refine ok_noOpE ctx _ rfl fun ρ hP hEnv => ?_
    rcases ρ with _ | ⟨⟨st', t', i', m'⟩, _ | ⟨y, _ | ⟨r, _ | ⟨⟨g, p, c⟩, ρ0⟩⟩⟩⟩
    have hG : E0GsFit ℓ Pt e N g := hP.1.1.1.1.1.1.2.1
    have hst : GhostSnapTightW ℓ Pt (e + 1) st' := hP.1.1.2.1
    have ht' : t' ≤ e + 1 := hP.1.1.2.2.1
    have hi' : i' ≤ 2 ^ 32 := hP.1.1.2.2.2
    have hG1 : E0GsFit ℓ Pt e (N + 1) g := hG.mono le_rfl (by omega)
    have hAcc := fw_e2eAcceptE ctx (Γ := u0IjAccG ℓ) q (by omega)
      (.fst .v3) (.fst (.snd .v3)) (.fst .v0)
      (.pair (otherE (.fst (.snd .v3))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
      (.cons (st', t', i', m') (.cons y (.cons r (.cons (g, p, c) ρ0)))) trivial trivial trivial
      (ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by u0_cmax)) _) (N := N + 1) (Nat.le_succ e)
      hG1 hst (le_trans ht' (Nat.add_le_add_right he 1)) (le_trans hi' (Nat.le_add_left _ _))
    refine ⟨⟨ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by u0_cmax)) _, hAcc.1⟩, ?_⟩
    rw [ij_eval_liftExpr_pair]
    refine ⟨?_, E0GsFit.mono (Pt := Pt) le_rfl (add1_le_add_e0Grow N) hAcc.2⟩
    intro t
    exact smRBits_length_le_spkSessRespCap hw192 t _
      ⟨trivial, ⟨hEnv.1.2.1, hEnv.1.2.2.1, hEnv.1.2.2.2⟩, trivial⟩
      (by intro _ h; cases h) (by intro _ h; cases h)
  · refine ok_noOpE ctx _ rfl fun ρ hP _ =>
      ⟨ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by u0_cmax)) _, ?_⟩
    rcases ρ with _ | ⟨⟨st', t', i', m'⟩, _ | ⟨y, _ | ⟨r, _ | ⟨⟨g, p, c⟩, ρ0⟩⟩⟩⟩
    have hG : E0GsFit ℓ Pt e N g := hP.1.1.1.1.1.1.2.1
    have hG' : E0GsFit ℓ Pt (e + 1) (N + e0Grow) g := hG.mono (Nat.le_succ e) (le_add_e0Grow N)
    rw [ij_eval_liftExpr_pair]
    have hW := u0_setWin_rest (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (Γ := u0IjAccG ℓ) (.fst .v3)
      (.cons (st', t', i', m') (.cons y (.cons r (.cons (g, p, c) ρ0))))
    exact ⟨fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
      (by intro _ h; cases h) (by intro _ h; cases h), e0GsFit_of_rest hW.1 hW.2 hG'⟩

end InjArm

/-! ## §2. Send / Challenge Arm (`preSendE2EC`, `postSendE2EC`, `sendArmC`) -/

private abbrev u0EpX (ℓ : ℕ) : Ty (e2eSig ℓ) := .prod (e2eGsTy ℓ) (.prod .bool .bool)

section SendPure

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ESig" => e2eSig ℓ
local notation "EOps" => e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "LE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam)

private def u0EpBody (Δ qep : ℕ) {Γ : List (Ty ESig)} :
    Expr EOps (u0EpX ℓ :: Γ) (.opt (e2eGsTy ℓ)) :=
  let s0 : Expr EOps _ (e2eGsTy ℓ) := .fst .v0
  let p0 : Expr EOps _ .bool := .fst (.snd .v0)
  let bad0 : Expr EOps _ .bool := .snd (.snd .v0)
  let epP : Expr EOps _ .nat := pGet (e2eGsEpoch s0) p0
  let epNext : Expr EOps _ .nat := .add epP (.nat 1)
  .ite (sendsInE p0 epNext)
    (.ite (.lt (.nat qep) epNext)
      .none
      (.letE (.ite (.and bad0 (.not (e2eSafeChE Δ s0 p0))) (e2eLeakE s0 epNext) s0)
        (let s1 : Expr EOps _ (e2eGsTy ℓ) := .v0
         let p1 : Expr EOps _ .bool := .fst (.snd .v1)
         let ep1 : Expr EOps _ .nat := .add (pGet (e2eGsEpoch s1) p1) (.nat 1)
         .some (e2eGsMk (e2eGsSt s1) (e2eGsB s1) (e2eGsWin s1)
           (pSet (e2eGsEpoch s1) p1 ep1)
           (pSet (e2eGsIdx s1) p1 (.nat 0))
           (e2eGsTL s1) (e2eGsTrans s1) (e2eGsChall s1) (e2eGsComp s1)
           (e2eGsMaxAcc s1) (e2eGsLeaks s1) (e2eGsCorrs s1)))))
    (.ite (.lt (.nat qep) epP)
      .none
      (.some s0))

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem e2eEpMgmtE_eq (Δ qep : ℕ) {Γ : List (Ty ESig)}
    (s : Expr EOps Γ (e2eGsTy ℓ)) (p bad : Expr EOps Γ .bool) :
    e2eEpMgmtE Δ qep s p bad =
      .letE (.pair s (.pair p bad))
        (u0EpBody (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (encT := encT) (decT := decT) Δ qep) :=
  rfl

set_option hygiene false in
local macro "u0_ep_open" : tactic => `(tactic| (
  have hF : ∀ n, n ≤ 2 ^ 41 → Fits w n := fun n h => fits_le41 hw64 h
  have hg1 : E0GsFit ℓ Pt e (N + 1) x.1 := hg.mono le_rfl (Nat.le_succ N)
  rcases x with ⟨⟨⟨sA, sB⟩, b, win, ⟨eA, eB⟩, ⟨iA, iB⟩, tL, tr, ch, cm, ma, lk, cr⟩, pv, bv⟩
  dsimp only at hpv
  subst hpv
  obtain ⟨hA, hB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17⟩ := hg
  obtain ⟨-, -, -, -, -, -, -, -, h7', -, h9', -, h11', h12', h13', -, -, -, h17'⟩ := hg1
  have h1n : @LE.le ℕ _ eA N := h1
  have h2n : @LE.le ℕ _ eB N := h2
  have h3n : @LE.le ℕ _ iA N := h3
  have h4n : @LE.le ℕ _ iB N := h4
  cases bv <;> rcases tL with _ | x
  all_goals
    dsimp only at hA hB h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
    dsimp only at h7' h9' h11' h12' h13' h17'
    try have hx : @LE.le ℕ _ x N := h5 x rfl
    simp only [u0EpBody, liftExpr, exprFitsW, Expr.eval, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin,
      e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks,
      e2eGsCorrs, e2eSafeChE, e2eLeakE, pGet, pSet, sendsInE, healedByE, leN, maxOptE, maxN,
      Expr.v0, Expr.v1, liftVar, Env.get, ↓reduceIte, Bool.false_eq_true,
      decide_eq_true_eq, Bool.false_and, Bool.not_true, true_and, and_true]))

set_option hygiene false in
local macro "u0_ep_fits" : tactic => `(tactic| (
  all_goals
    repeat' (first | exact True.intro | (refine And.intro ?_ ?_) |
      (apply hF; (try dsimp only); omega) | split)))

set_option hygiene false in
local macro "u0_ep_eval" : tactic => `(tactic| (
  all_goals
    intro v hv
    repeat' (first | (split_ifs at hv) | split at hv)
  all_goals
    (try (exact Option.noConfusion hv))
  all_goals
    obtain rfl := Option.some.inj hv
    refine ⟨hA, hB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      first
      | omega
      | ((try dsimp only); show @LE.le ℕ _ _ _; omega)
      | assumption
      | exact h7' | exact h9' | exact h11' | exact h12' | exact h13' | exact h17'
      | exact fun n hn => (h15 n hn).trans (Nat.le_succ N)
      | (intro t ht; cases ht; done)
      | (intro t ht; simp only [Option.some.injEq] at ht; subst ht
         (try split_ifs) <;> (show @LE.le ℕ _ _ _; omega))
      | (simp only [List.length_cons]; omega)
      | (intro n hn; simp only [List.mem_cons] at hn
         rcases hn with rfl | hn <;>
           first
           | exact (h15 n hn).trans (Nat.le_succ N)
           | ((try split_ifs) <;> (show @LE.le ℕ _ _ _; omega)))))

private theorem fw_u0EpBody_fT (hw64 : 64 ≤ w) {Γ : List (Ty ESig)}
    (Δ qep : ℕ) (hΔ : Δ ≤ 2 ^ 39) (hqep : qep < 2 ^ 39)
    (x : (liftTy (Pt := Pt) (u0EpX ℓ)).denote) (ρ : Env (liftCtx (Pt := Pt) Γ))
    {e N : ℕ} (hN : N < 2 ^ 40) (hg : E0GsFit ℓ Pt e N x.1) (hpv : x.2.1 = true) :
    exprFitsW w (aEnc ℓ Pt)
      (LE (u0EpBody (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (encT := encT) (decT := decT)
        Δ qep (Γ := Γ))) (.cons x ρ) := by
  u0_ep_open
  u0_ep_fits

private theorem fw_u0EpBody_fF (hw64 : 64 ≤ w) {Γ : List (Ty ESig)}
    (Δ qep : ℕ) (hΔ : Δ ≤ 2 ^ 39) (hqep : qep < 2 ^ 39)
    (x : (liftTy (Pt := Pt) (u0EpX ℓ)).denote) (ρ : Env (liftCtx (Pt := Pt) Γ))
    {e N : ℕ} (hN : N < 2 ^ 40) (hg : E0GsFit ℓ Pt e N x.1) (hpv : x.2.1 = false) :
    exprFitsW w (aEnc ℓ Pt)
      (LE (u0EpBody (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (encT := encT) (decT := decT)
        Δ qep (Γ := Γ))) (.cons x ρ) := by
  u0_ep_open
  u0_ep_fits

private theorem fw_u0EpBody_eT (hw64 : 64 ≤ w) {Γ : List (Ty ESig)}
    (Δ qep : ℕ) (_hΔ : Δ ≤ 2 ^ 39) (_hqep : qep < 2 ^ 39)
    (x : (liftTy (Pt := Pt) (u0EpX ℓ)).denote) (ρ : Env (liftCtx (Pt := Pt) Γ))
    {e N : ℕ} (hN : N < 2 ^ 40) (hg : E0GsFit ℓ Pt e N x.1) (hpv : x.2.1 = true) :
    ∀ v, (LE (u0EpBody (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (encT := encT) (decT := decT)
      Δ qep (Γ := Γ))).eval (.cons x ρ) = some v → E0GsFit ℓ Pt e (N + 1) v := by
  u0_ep_open
  u0_ep_eval

private theorem fw_u0EpBody_eF (hw64 : 64 ≤ w) {Γ : List (Ty ESig)}
    (Δ qep : ℕ) (_hΔ : Δ ≤ 2 ^ 39) (_hqep : qep < 2 ^ 39)
    (x : (liftTy (Pt := Pt) (u0EpX ℓ)).denote) (ρ : Env (liftCtx (Pt := Pt) Γ))
    {e N : ℕ} (hN : N < 2 ^ 40) (hg : E0GsFit ℓ Pt e N x.1) (hpv : x.2.1 = false) :
    ∀ v, (LE (u0EpBody (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (encT := encT) (decT := decT)
      Δ qep (Γ := Γ))).eval (.cons x ρ) = some v → E0GsFit ℓ Pt e (N + 1) v := by
  u0_ep_open
  u0_ep_eval

private theorem fw_u0EpBody (hw64 : 64 ≤ w) {Γ : List (Ty ESig)}
    (Δ qep : ℕ) (hΔ : Δ ≤ 2 ^ 39) (hqep : qep < 2 ^ 39)
    (x : (liftTy (Pt := Pt) (u0EpX ℓ)).denote) (ρ : Env (liftCtx (Pt := Pt) Γ))
    {e N : ℕ} (hN : N < 2 ^ 40) (hg : E0GsFit ℓ Pt e N x.1) :
    exprFitsW w (aEnc ℓ Pt)
      (LE (u0EpBody (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (encT := encT) (decT := decT)
        Δ qep (Γ := Γ))) (.cons x ρ) ∧
      ∀ v, (LE (u0EpBody (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (encT := encT) (decT := decT)
        Δ qep (Γ := Γ))).eval (.cons x ρ) = some v → E0GsFit ℓ Pt e (N + 1) v := by
  cases hpv : x.2.1
  · exact ⟨fw_u0EpBody_fF hw64 Δ qep hΔ hqep x ρ hN hg hpv,
      fw_u0EpBody_eF hw64 Δ qep hΔ hqep x ρ hN hg hpv⟩
  · exact ⟨fw_u0EpBody_fT hw64 Δ qep hΔ hqep x ρ hN hg hpv,
      fw_u0EpBody_eT hw64 Δ qep hΔ hqep x ρ hN hg hpv⟩

private theorem fw_e2eEpMgmtA (hw64 : 64 ≤ w) {qep e N : ℕ} (hqep : qep < 2 ^ 39)
    (hN : N < 2 ^ 40) {Γ : List (Ty ESig)}
    (s : Expr EOps Γ (e2eGsTy ℓ)) (p bad : Expr EOps Γ .bool) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hs : exprFitsW w (aEnc ℓ Pt) (LE s) ρ) (hp : exprFitsW w (aEnc ℓ Pt) (LE p) ρ)
    (hbad : exprFitsW w (aEnc ℓ Pt) (LE bad) ρ)
    (hG : E0GsFit ℓ Pt e N ((LE s).eval ρ)) :
    exprFitsW w (aEnc ℓ Pt) (LE (e2eEpMgmtE (2 + 1) qep s p bad)) ρ ∧
      (∀ v, (LE (e2eEpMgmtE (2 + 1) qep s p bad)).eval ρ = some v →
        E0GsFit ℓ Pt e (N + 1) v) := by
  rw [e2eEpMgmtE_eq (Pt := Pt) (C := C) (K := K) (encT := encT) (decT := decT)]
  have H := fw_u0EpBody (C := C) (K := K) (encT := encT) (decT := decT) (Dh := Dh)
    (encPt := encPt) (lam := lam) hw64 (Γ := Γ) (2 + 1) qep (by norm_num) hqep
    ((LE (Expr.pair s (Expr.pair p bad))).eval ρ) ρ hN hG
  exact ⟨⟨⟨hs, hp, hbad⟩, H.1⟩, H.2⟩

private theorem fw_e2eSafeChA {Δ : ℕ} (hw64 : 64 ≤ w) (hΔ : Δ ≤ 2 ^ 39)
    {Γ : List (Ty ESig)}
    (s : Expr EOps Γ (e2eGsTy ℓ)) (p : Expr EOps Γ .bool) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hs : exprFitsW w (aEnc ℓ Pt) (LE s) ρ) (hp : exprFitsW w (aEnc ℓ Pt) (LE p) ρ)
    (htL : ∀ t, ((LE s).eval ρ).2.2.2.2.2.1 = some t → t ≤ 2 ^ 40) :
    exprFitsW w (aEnc ℓ Pt) (LE (e2eSafeChE Δ s p)) ρ := by
  unfold e2eSafeChE healedByE leN
  refine ⟨⟨hs, hp⟩, ⟨ijFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by u0_cmax)) _,
    ijFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by u0_cmax)) _⟩, trivial, ?_⟩
  split
  · trivial
  · rename_i x hx
    have hx' : x ≤ 2 ^ 40 := htL x hx
    exact ⟨trivial, trivial, fits_le41 hw64 (show Δ ≤ 2 ^ 41 by omega),
      fits_le41 hw64 (show x + Δ ≤ 2 ^ 41 from
        le_trans (Nat.add_le_add hx' hΔ) (by norm_num))⟩

private theorem fits_e2eRecordA (hw64 : 64 ≤ w) {Γ : List (Ty ESig)}
    (q Δ : ℕ) (hq : q < 2 ^ 39) (hΔ : Δ ≤ 2 ^ 39)
    (s : Expr EOps Γ (e2eGsTy ℓ)) (p : Expr EOps Γ .bool)
    (st' : Expr EOps Γ CryptoVerification.E2E.Costed.GhostStT) (pos : Expr EOps Γ posTy)
    (msg : Expr EOps Γ CryptoVerification.E2E.Costed.PlainT)
    (ct : Expr EOps Γ (CryptoVerification.E2E.Costed.B 32)) (ch : Expr EOps Γ .bool)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hs : exprFitsW w (aEnc ℓ Pt) (LE s) ρ) (hp : exprFitsW w (aEnc ℓ Pt) (LE p) ρ)
    (hst : exprFitsW w (aEnc ℓ Pt) (LE st') ρ) (hpos : exprFitsW w (aEnc ℓ Pt) (LE pos) ρ)
    (hmsg : exprFitsW w (aEnc ℓ Pt) (LE msg) ρ) (hct : exprFitsW w (aEnc ℓ Pt) (LE ct) ρ)
    (hch : exprFitsW w (aEnc ℓ Pt) (LE ch) ρ)
    {e N : ℕ} (hN : N ≤ 2 ^ 40) (hg : E0GsFit ℓ Pt e N ((LE s).eval ρ)) :
    exprFitsW w (aEnc ℓ Pt) (LE (e2eRecordE q Δ s p st' pos msg ct ch)) ρ := by
  have hF : ∀ n, n ≤ 2 ^ 41 → Fits w n := fun n h => fits_le41 hw64 h
  have h6 := hg.2.2.2.2.2.2.2.1
  have h8 := hg.2.2.2.2.2.2.2.2.2.1
  have h10 := hg.2.2.2.2.2.2.2.2.2.2.2.1
  have htL := hg.2.2.2.2.2.2.1
  unfold e2eRecordE
  refine ⟨⟨hs, hp, hst, hpos, hmsg, hct, hch⟩,
    ⟨fw_e2eSafeChA (C := C) (K := K) (encT := encT) (decT := decT) (Dh := Dh)
       (encPt := encPt) (lam := lam) hw64 (Γ := _ :: Γ) hΔ (.fst .v0) (.fst (.snd .v0))
       (.cons ((LE (.pair s (.pair p (.pair st' (.pair pos (.pair msg (.pair ct ch))))))).eval ρ) ρ)
       (ijFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by u0_cmax)) _)
       (ijFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by u0_cmax)) _)
       (fun t ht => (htL t ht).trans hN),
     ijFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by u0_cmax)) _⟩,
    ijFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by u0_cmax)) _,
    ijFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by u0_cmax)) _,
    ijFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by u0_cmax)) _,
    ijFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by u0_cmax)) _,
    ijFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by u0_cmax)) _,
    ijFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by u0_cmax)) _,
    ⟨ijFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by u0_cmax)) _,
     ijFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by u0_cmax)) _, ?_⟩, ?_, ?_,
    ijFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by u0_cmax)) _,
    ijFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by u0_cmax)) _,
    ijFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by u0_cmax)) _⟩
  · apply hF
    simp only [liftExpr, Expr.eval, e2eGsTrans, Expr.v1, liftVar, Env.get, List.length_map,
      List.length_take]
    omega
  · refine ⟨ijFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by u0_cmax)) _, ?_⟩
    split
    · exact ⟨ijFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by u0_cmax)) _,
        ijFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by u0_cmax)) _,
        hF _ (Nat.le_trans (Nat.add_le_add_right h8 1) (by omega))⟩
    · exact ijFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by u0_cmax)) _
  · refine ⟨ijFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by u0_cmax)) _, ?_⟩
    split
    · exact ijFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by u0_cmax)) _
    · exact ⟨ijFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by u0_cmax)) _,
        ijFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by u0_cmax)) _,
        hF _ (Nat.le_trans (Nat.add_le_add_right h10 1) (by omega))⟩

private theorem e0Fit_e2eRecordA {Γ : List (Ty ESig)} (q Δ : ℕ)
    (s : Expr EOps Γ (e2eGsTy ℓ)) (p : Expr EOps Γ .bool)
    (st' : Expr EOps Γ CryptoVerification.E2E.Costed.GhostStT) (pos : Expr EOps Γ posTy)
    (msg : Expr EOps Γ CryptoVerification.E2E.Costed.PlainT)
    (ct : Expr EOps Γ (CryptoVerification.E2E.Costed.B 32)) (ch : Expr EOps Γ .bool)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    {e N : ℕ} (hg : E0GsFit ℓ Pt e N ((LE s).eval ρ))
    (hstv : GhostSnapTightW ℓ Pt e ((LE st').eval ρ))
    (hpe : ((LE pos).eval ρ).2.1 ≤ N + 1) (hpi : ((LE pos).eval ρ).2.2 ≤ N + 1)
    (hm : (aEnc ℓ Pt .plain ((LE msg).eval ρ)).length ≤ e0Blob ℓ)
    (hc : (aEnc ℓ Pt (.bytes 32) ((LE ct).eval ρ)).length ≤ e0Blob ℓ) :
    E0GsFit ℓ Pt e (N + 1) ((LE (e2eRecordE q Δ s p st' pos msg ct ch)).eval ρ) := by
  unfold e2eRecordE
  simp only [liftExpr, Expr.eval, pSet, posIdx, orE, e2eRecMk, e2eRecPos, e2eRecMsg,
    e2eRecCt, e2eRecComp, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL,
    e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, Expr.v0, Expr.v1,
    Expr.v2, liftVar, Env.get]
  generalize (LE s).eval ρ = sv at hg ⊢
  generalize (LE st').eval ρ = stv at hstv ⊢
  generalize (LE pos).eval ρ = posv at hpe hpi ⊢
  generalize (LE msg).eval ρ = mv at hm ⊢
  generalize (LE ct).eval ρ = cv at hc ⊢
  generalize (LE p).eval ρ = pv
  generalize (LE ch).eval ρ = chv
  rcases sv with ⟨⟨sA, sB⟩, b, win, ⟨eA, eB⟩, ⟨iA, iB⟩, tL, tr, chl, cm, ma, lk, cr⟩
  rcases posv with ⟨ps, pe, pi⟩
  obtain ⟨hA, hB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17⟩ := hg
  dsimp only at hA hB h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 hpe hpi
  have h1n : @LE.le ℕ _ eA N := h1
  have h2n : @LE.le ℕ _ eB N := h2
  have h3n : @LE.le ℕ _ iA N := h3
  have h4n : @LE.le ℕ _ iB N := h4
  have hpen : @LE.le ℕ _ pe (N + 1) := hpe
  have hpin : @LE.le ℕ _ pi (N + 1) := hpi
  cases pv <;> cases chv
  all_goals
    simp only [↓reduceIte, Bool.false_eq_true]
    refine ⟨?_, ?_, Nat.le_succ_of_le h1n, Nat.le_succ_of_le h2n, ?_, ?_,
      fun t ht => Nat.le_succ_of_le (h5 t ht), ?_, ?_, ?_, ?_, ?_, ?_,
      fun i => (h12 i).trans (Nat.add_le_add_right (Nat.le_succ N) _),
      fun i => (h13 i).trans (Nat.add_le_add_right (Nat.le_succ N) _),
      Nat.le_succ_of_le h14, fun n hn => Nat.le_succ_of_le (h15 n hn),
      Nat.le_succ_of_le h16, fun pe hpe => Nat.le_succ_of_le (h17 pe hpe)⟩
    · first | exact hstv | exact hA
    · first | exact hstv | exact hB
    · first | exact hpin | exact Nat.le_succ_of_le h3n
    · first | exact hpin | exact Nat.le_succ_of_le h4n
    · dsimp only
      simp only [List.length_cons, List.length_map, List.length_take]
      omega
    · dsimp only
      intro r hr
      simp only [List.mem_cons, List.mem_map] at hr
      rcases hr with rfl | ⟨r0, hr0, rfl⟩
      · exact ⟨hpen, hpin, hm, hc⟩
      · obtain ⟨r1, r2, r3, r4⟩ := h7 r0 (List.mem_of_mem_take hr0)
        exact ⟨r1.trans (Nat.le_succ N), r2.trans (Nat.le_succ N), r3, r4⟩
    · first | exact Nat.le_succ_of_le h8 | exact Nat.succ_le_succ h8
    · first
      | exact fun x hx => ⟨(h9 x hx).1.trans (Nat.le_succ N), (h9 x hx).2.trans (Nat.le_succ N)⟩
      | (dsimp only
         intro x hx
         simp only [List.mem_cons] at hx
         rcases hx with rfl | hx
         · exact ⟨hpen, hpin⟩
         · exact ⟨(h9 x hx).1.trans (Nat.le_succ N), (h9 x hx).2.trans (Nat.le_succ N)⟩)
    · dsimp only
      repeat' split
      all_goals first | exact Nat.le_succ_of_le h10 | exact Nat.succ_le_succ h10
    · dsimp only
      repeat' split
      all_goals first
        | exact fun x hx => ⟨(h11 x hx).1.trans (Nat.le_succ N), (h11 x hx).2.trans (Nat.le_succ N)⟩
        | (intro x hx
           simp only [List.mem_cons] at hx
           rcases hx with rfl | hx
           · exact ⟨hpen, hpin⟩
           · exact ⟨(h11 x hx).1.trans (Nat.le_succ N), (h11 x hx).2.trans (Nat.le_succ N)⟩)

end SendPure

/-- Environment of `sendArmC` inside `r1OracleStepTrackC`. -/
abbrev u0SendEnvT (ℓ : ℕ) (Pt : Type) : List (Ty (atomicSig ℓ Pt)) :=
  [.prod .bool (.prod PlainT (.prod (.opt PlainT) (.opt BV512))),
   sessionHaltedStTy ℓ Pt, liftTy (Pt := Pt) smQT]

private abbrev u0CandNoneEnvT (ℓ : ℕ) (Pt : Type) : List (Ty (atomicSig ℓ Pt)) :=
  .prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt) ::
    liftTy (Pt := Pt) (preSendOutTy ℓ) ::
      .opt (liftTy (Pt := Pt) (preSendOutTy ℓ)) :: u0SendEnvT ℓ Pt

section SendArm

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ESig" => e2eSig ℓ
local notation "EOps" => e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "LE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam)

/-- **Unconditional `preSendE2EC` certificate for `#26`** (`cost ≤ 6`):
establishes `E0GsFit ℓ Pt e (N + 1) v.1` whenever `preSendE2EC` returns `some v`. -/
theorem u0PreSend_cert (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    {qep e N : ℕ} (hqep : qep < 2 ^ 39) (hN : N < 2 ^ 40) :
    CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun (ρ : Env [liftTy (Pt := Pt) (preSendInTy ℓ)]) => E0GsFit ℓ Pt e N (envHd ρ).1)
      (liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
        (preSendE2EC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (decT := decT) (encT := encT)
          (2 + 1) qep))
      (fun _ (y : (Ty.opt (liftTy (Pt := Pt) (preSendOutTy ℓ))).denote) =>
        ∀ v, y = some v → E0GsFit ℓ Pt e (N + 1) v.1) 6 := by
  set ctx := e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hw64 := ctx.hw64
  dsimp only [preSendE2EC, e2eSamIfNec512C, liftCompCoins]
  refine ok_ite ctx _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True)
    (Bb := 0) (Bbody := 6) ?_ ?_ ?_ (by omega)
  · refine ok_noOpE ctx _ rfl fun _ _ _ => ⟨?_, by split <;> trivial⟩
    exact ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by u0_cmax)) _
  · exact ok_noOpE ctx _ rfl fun _ _ _ => ⟨trivial, fun _ h => nomatch h⟩
  refine ok_bind ctx (Qa := fun _ _ => True) (Bc := 6) (Bk := 0) ?_ ?_ (by omega)
  · refine ok_caseOpt ctx _ _ _ (Pn := fun _ => True) (Qa := fun _ _ => True)
      (Be := 0) (Bbody := 6)
      (ok_noOpE ctx _ rfl fun _ _ _ => ⟨trivial, by split <;> trivial⟩)
      (ok_bind ctx (Qa := fun _ _ => True) (Bc := 6) (Bk := 0) ctx.ok_draw512
        (ok_noOpE ctx _ rfl fun _ _ _ => ⟨⟨trivial, trivial⟩, trivial⟩) (by omega))
      (ok_noOpE ctx _ rfl fun _ _ _ => ⟨⟨trivial, trivial⟩, trivial⟩) (by omega)
  refine ok_caseOpt ctx _ _ _ (Pn := fun _ => True)
    (Qa := fun _ g1 => E0GsFit ℓ Pt e (N + 1) g1) (Be := 0) (Bbody := 0) ?_ ?_ ?_ (by omega)
  · refine ok_noOpE ctx _ rfl fun ρ hP _ => ?_
    let Γ_ep : List (Ty ESig) :=
      [.prod CryptoVerification.E2E.Costed.BV512 .bool, preSendInTy ℓ]
    let ρ_ep : Env (liftCtx (Pt := Pt) Γ_ep) := ρ
    have hGs0 : E0GsFit ℓ Pt e N
        ((LE (.fst .v1 : Expr EOps Γ_ep (e2eGsTy ℓ))).eval ρ_ep) := by
      rcases ρ with _ | ⟨_, _ | ⟨⟨g, _⟩, _⟩⟩; exact hP.1.1
    have hep := fw_e2eEpMgmtA (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw64 hqep hN (Γ := Γ_ep)
      (.fst .v1) (.fst (.snd .v1)) (.snd .v0) ρ_ep
      (by trivial) (by trivial) (by trivial) hGs0
    refine ⟨hep.1, ?_⟩
    split
    · exact trivial
    · rename_i g1 hEv
      exact hep.2 g1 hEv
  · exact ok_noOpE ctx _ rfl fun _ _ _ => ⟨trivial, fun _ h => nomatch h⟩
  refine ok_caseOpt ctx _ _ _ (Pn := fun _ => True) (Qa := fun _ _ => True)
    (Be := 0) (Bbody := 0)
    (ok_noOpE ctx _ rfl fun _ _ _ => ⟨trivial, by split <;> trivial⟩)
    (ok_noOpE ctx _ rfl fun ρ hP _ =>
      ⟨ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by u0_cmax)) _, by
        rcases ρ with _ | ⟨g1, _⟩
        exact fun v hv => by cases hv; exact hP.1.2⟩) ?_ (by omega)
  refine ok_ite ctx _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True)
    (Bb := 0) (Bbody := 0) ?_
    (ok_noOpE ctx _ rfl fun _ _ _ => ⟨trivial, fun _ h => nomatch h⟩)
    (ok_noOpE ctx _ rfl fun ρ hP _ =>
      ⟨ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by u0_cmax)) _, by
        rcases ρ with _ | ⟨_, _ | ⟨g1, _⟩⟩
        exact fun v hv => by cases hv; exact hP.1.1.2⟩) (by omega)
  · refine ok_noOpE ctx _ rfl fun ρ hP _ => ⟨?_, by split <;> trivial⟩
    let Γ_sc : List (Ty ESig) :=
      [CryptoVerification.E2E.Costed.PlainT, e2eGsTy ℓ,
       .prod CryptoVerification.E2E.Costed.BV512 .bool, preSendInTy ℓ]
    let ρ_sc : Env (liftCtx (Pt := Pt) Γ_sc) := ρ
    have hG1 : E0GsFit ℓ Pt e (N + 1)
        ((LE (.v1 : Expr EOps Γ_sc (e2eGsTy ℓ))).eval ρ_sc) := by
      rcases ρ with _ | ⟨_, _ | ⟨g1, _⟩⟩; exact hP.1.2
    exact fw_e2eSafeChA (C := C) (K := K) (encT := encT) (decT := decT) (Dh := Dh)
      (encPt := encPt) (lam := lam) (Δ := 2 + 1) hw64 (by norm_num) (Γ := Γ_sc) .v1
      (.fst (.snd .v3)) ρ_sc trivial trivial (fun t ht => (hG1.2.2.2.2.2.2.1 t ht).trans hN)

/-- **Unconditional `postSendE2EC` certificate for `#26`** (`cost ≤ 16384 * ℓ + 5 * 2 ^ 36`):
from `E0GsFit ℓ Pt e (N + 1)`, returns `(ct', gs')` with
`(aEnc ℓ Pt (.bytes 32) ct').length ≤ 18 * ℓ + 2 ^ 20` and
`E0GsFit ℓ Pt (e + 1) (N + e0Grow) gs'`. -/
theorem u0PostSend_cert (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    {q e N : ℕ} (hq : q < 2 ^ 39) (hN : N < 2 ^ 40) (he : e ≤ N) :
    CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun (ρ : Env [liftTy (Pt := Pt) (preSendOutTy ℓ)]) => E0GsFit ℓ Pt e (N + 1) (envHd ρ).1)
      (liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
        (postSendE2EC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (decT := decT) (encT := encT)
          q (2 + 1)))
      (fun _ (y : (Ty.prod (B 32) (liftTy (Pt := Pt) (e2eGsTy ℓ))).denote) =>
        (aEnc ℓ Pt (.bytes 32) y.1).length ≤ 18 * ℓ + 2 ^ 20 ∧
        E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2)
      (16384 * ℓ + 5 * 2 ^ 36) := by
  set ctx := e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hw64 := ctx.hw64
  dsimp only [postSendE2EC, liftCompCoins]
  refine ok_bind ctx
    (Qa := fun _ (out : (liftTy (Pt := Pt)
        (.prod CryptoVerification.E2E.Costed.GhostStT (CryptoVerification.E2E.Costed.B 32))).denote)
      => GhostSnapTightW ℓ Pt (e + 1) out.1 ∧
        (aEnc ℓ Pt (.bytes 32) out.2).length ≤ 18 * ℓ + 2 ^ 20)
    (Bc := 0 + 16384 * ℓ + 5 * 2 ^ 36) (Bk := 0) ?_ ?_ (by omega)
  · refine ok_drSendC ctx (epMax := e) (fits_le40 hw64 (by omega)) (by omega)
      (coinE2ECompLift (coinOnlyIface ℓ Pt) rfl) (Γ := [preSendOutTy ℓ])
      (.pair (pGet (e2eGsSt (.fst .v0)) (.fst (.snd .v0)))
        (.pair (.fst (.snd (.snd .v0))) (.fst (.snd (.snd (.snd .v0)))))) (Be := 0) ?_
    refine ok_noOpE ctx _ rfl fun ρ hG _ => ⟨?_, ?_⟩
    · exact ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by u0_cmax)) _
    rcases ρ with _ | ⟨⟨g, p, _⟩, _⟩
    cases p
    · exact hG.1
    · exact hG.2.1
  · refine ok_noOpE ctx _ rfl fun ρ hP _ => ?_
    rcases ρ with _ | ⟨⟨st', ct'⟩, _ | ⟨⟨g, p, m, r, ic⟩, ρ0⟩⟩
    have hG : E0GsFit ℓ Pt e (N + 1) g := hP.1
    have hst : GhostSnapTightW ℓ Pt (e + 1) st' := hP.2.1
    have hct : (aEnc ℓ Pt (.bytes 32) ct').length ≤ 18 * ℓ + 2 ^ 20 := hP.2.2
    have hG1 : E0GsFit ℓ Pt (e + 1) (N + 1) g := hG.mono (Nat.le_succ e) le_rfl
    have hc : (aEnc ℓ Pt (.bytes 32) ct').length ≤ e0Blob ℓ :=
      le_trans hct (by simp only [e0Blob]; omega)
    have hm : (aEnc ℓ Pt .plain m).length ≤ e0Blob ℓ := by
      change (BitCodec.encode m).length ≤ e0Blob ℓ
      rw [encode_plain_len]; simp only [e0Blob]; omega
    have h1 : @LE.le ℕ _ g.2.2.2.1.1 (N + 1) := hG.2.2.1
    have h2 : @LE.le ℕ _ g.2.2.2.1.2 (N + 1) := hG.2.2.2.1
    have h3 : @LE.le ℕ _ g.2.2.2.2.1.1 (N + 1) := hG.2.2.2.2.1
    have h4 : @LE.le ℕ _ g.2.2.2.2.1.2 (N + 1) := hG.2.2.2.2.2.1
    let Γ_ps : List (Ty ESig) :=
      [.prod CryptoVerification.E2E.Costed.GhostStT (CryptoVerification.E2E.Costed.B 32),
       preSendOutTy ℓ]
    let posE : Expr EOps Γ_ps posTy :=
      .pair (.fst (.snd .v1))
        (.pair (pGet (e2eGsEpoch (.fst .v1)) (.fst (.snd .v1)))
          (.add (pGet (e2eGsIdx (.fst .v1)) (.fst (.snd .v1))) (.nat 1)))
    have hposF : exprFitsW w (aEnc ℓ Pt) (LE posE) (.cons (st', ct') (.cons (g, p, m, r, ic) ρ0)) :=
      ⟨trivial, ijFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by u0_cmax)) _,
        ijFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by u0_cmax)) _,
        fits_le41 hw64 (by norm_num),
        by
          cases p
          · exact fits_le41 hw64 (Nat.le_trans (Nat.add_le_add_right h3 1) (by omega))
          · exact fits_le41 hw64 (Nat.le_trans (Nat.add_le_add_right h4 1) (by omega))⟩
    refine ⟨⟨trivial,
      fits_e2eRecordA (C := C) (K := K) (encT := encT) (decT := decT) (Dh := Dh)
        (encPt := encPt) (lam := lam) hw64 (Γ := Γ_ps) q (2 + 1) hq (by norm_num)
        (.fst .v1) (.fst (.snd .v1)) (.fst .v0) posE
        (.fst (.snd (.snd .v1))) (.snd .v0) (.snd (.snd (.snd (.snd .v1))))
        (.cons (st', ct') (.cons (g, p, m, r, ic) ρ0))
        trivial trivial trivial hposF trivial trivial trivial (N := N + 1) (by omega) hG1⟩, ?_⟩
    rw [ij_eval_liftExpr_pair]
    refine ⟨hct,
      E0GsFit.mono (Pt := Pt) le_rfl (show N + 1 + 1 ≤ N + e0Grow by simp only [e0Grow]; omega) ?_⟩
    exact e0Fit_e2eRecordA (C := C) (K := K) (encT := encT) (decT := decT) (Dh := Dh)
      (encPt := encPt) (lam := lam) (Γ := Γ_ps) q (2 + 1)
      (.fst .v1) (.fst (.snd .v1)) (.fst .v0) posE
      (.fst (.snd (.snd .v1))) (.snd .v0) (.snd (.snd (.snd (.snd .v1))))
      (.cons (st', ct') (.cons (g, p, m, r, ic) ρ0)) (N := N + 1) hG1 hst
      (by cases p; exacts [Nat.le_succ_of_le h1, Nat.le_succ_of_le h2])
      (by cases p; exacts [Nat.succ_le_succ h3, Nat.succ_le_succ h4]) hm hc

private theorem u0SendArm_candNone
    (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    {q e N : ℕ} (hq : q < 2 ^ 39) (hN : N < 2 ^ 40) (he : e ≤ N) :
    CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (Γ := u0CandNoneEnvT ℓ Pt)
      (fun ρ =>
        (((E0StFit ℓ Pt w e N (envHd (envTl (envTl (envTl (envTl ρ))))) ∧
            ∀ v, envHd (envTl (envTl ρ)) = some v → E0GsFit ℓ Pt e (N + 1) v.1) ∧
          E0GsFit ℓ Pt e (N + 1) (envHd (envTl ρ)).1) ∧
         (E0KemTrFit ℓ w Pt (N + 1) (envHd ρ).1 ∧ E0KemTrFit ℓ w Pt (N + 1) (envHd ρ).2)) ∧
        True)
      (.bind
        (callSub1C
          (liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
            (postSendE2EC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (decT := decT) (encT := encT)
              q (2 + 1))) .v1)
        (.ret (.pair (.pair (.some (.fst .v0)) (.pair .none .none))
          (.pair (.snd .v0)
            (.pair (.fst .v1)
              (.cons (.pair (.fst .v0) (.fst (.snd .v2))) (.snd (.snd .v5))))))))
      (fun _ (y : (ReductionDsl.Ty.prod (smRATy ℓ Pt) (sessionHaltedStTy ℓ Pt)).denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0StFit ℓ Pt w (e + 1) (N + e0Grow) y.2)
      (16384 * ℓ + 5 * 2 ^ 36) := by
  set ctx := e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hw64 := ctx.hw64
  have hw192 := ctx.hw192
  refine ok_bind ctx
    (Qa := fun _ (y : (Ty.prod (B 32) (liftTy (Pt := Pt) (e2eGsTy ℓ))).denote) =>
      (aEnc ℓ Pt (.bytes 32) y.1).length ≤ 18 * ℓ + 2 ^ 20 ∧
      E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2)
    (Bc := 16384 * ℓ + 5 * 2 ^ 36) (Bk := 0) ?_ ?_ (by omega)
  · refine ok_callSub1C ctx
      (Pa := fun (p : (liftTy (Pt := Pt) (preSendOutTy ℓ)).denote) =>
        E0GsFit ℓ Pt e (N + 1) p.1)
      _ .v1 (Barg := 0) (Bsub := 16384 * ℓ + 5 * 2 ^ 36)
      (ok_trivE ctx _ rfl fun ρ'' hP'' _ => by
        rcases ρ'' with _ | ⟨_, _ | ⟨v, _⟩⟩
        exact hP''.1.1.2)
      (u0PostSend_cert hLaw hWin hPt768 hCapFit hq hN he)
      (fun _ _ _ _ _ hy => hy) (by omega)
  · refine ok_noOpE ctx _ rfl fun ρ''' hP''' hEnv''' => ?_
    rcases ρ''' with
      _ | ⟨⟨ct', g'⟩, _ | ⟨⟨trFull, trCand⟩, _ | ⟨v1, _ | ⟨_, _ | ⟨_, _ | ⟨⟨g0, tr0, hwL⟩, _⟩⟩⟩⟩⟩⟩
    have hT0 : E0TrackFit ℓ Pt w N (tr0, hwL) := hP'''.1.1.1.1.1.2
    have hHwLen : hwL.length ≤ N := hT0.2.2.1
    have hTrF : E0KemTrFit ℓ w Pt (N + 1) trFull := hP'''.1.1.2.1
    have hctLen : (aEnc ℓ Pt (.bytes 32) ct').length ≤ 18 * ℓ + 2 ^ 20 := hP'''.2.1
    have hG' : E0GsFit ℓ Pt (e + 1) (N + e0Grow) g' := hP'''.2.2
    have hHw1Fit : Fits w (hwL.length + 1) :=
      fits_le41 hw64 ((Nat.add_le_add_right hHwLen 1).trans (hN.trans (by norm_num)))
    refine ⟨⟨⟨trivial, trivial, trivial⟩, trivial, trivial, ⟨trivial, trivial⟩, trivial,
      hHw1Fit⟩, ?_, ?_⟩
    · intro t
      refine smRBits_length_le_spkSessRespCap hw192 t _
        ⟨hEnv'''.1.1, trivial, trivial⟩ (fun wire hw => ?_) (by intro _ h; cases h)
      change some ct' = some wire at hw
      cases hw
      have hl := aEnc_bytes_length ℓ Pt 32 ct'
      rw [hl] at hctLen
      omega
    · refine ⟨hG', ⟨hTrF.1, hHw1Fit, ?_⟩,
        hTrF.2.1.trans (add1_le_add_e0Grow N),
        show ((ct', v1.2.1) :: hwL).length ≤ N + e0Grow from
          (Nat.add_le_add_right hHwLen 1).trans (add1_le_add_e0Grow N),
        hTrF.2.2.1, hTrF.2.2.2.1, hTrF.2.2.2.2.1, ?_,
        fun i => (hTrF.2.2.2.2.2.1 i).trans (add1_le_add_e0Grow N),
        fun i => (hTrF.2.2.2.2.2.2 i).trans (add1_le_add_e0Grow N)⟩
      · change ∀ x ∈ (ct', v1.2.1) :: hwL, _
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hEnv'''.1.1, trivial⟩
        · exact hT0.1.2.2 x hx
      · change ∀ x ∈ (ct', v1.2.1) :: hwL, _
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · dsimp only [e0Blob]; omega
        · exact hT0.2.2.2.2.2.2.1 x hx

/-- **Send/challenge-arm certificate for `#26` (`sendArmC`)** reduced to `E0KemSendStepSpec` ONLY
(`u0PreSend_cert` and `u0PostSend_cert` are unconditional), within budget
`6 + e0KemSendB + (16384 * ℓ + 5 * 2 ^ 36)`. -/
theorem u0SendArm_of_kem
    (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    {q qep : ℕ} (hq : q < 2 ^ 39) (hqep : qep < 2 ^ 39)
    (hKemSend : E0KemSendStepSpec ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) :
    ∀ e N, N < 2 ^ 40 → e ≤ N →
      CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
        (Γ := u0SendEnvT ℓ Pt)
        (fun ρ => E0StFit ℓ Pt w e N (envHd (envTl ρ)))
        (sendArmC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) q (2 + 1) qep)
        (fun _ (y : (ReductionDsl.Ty.prod (smRATy ℓ Pt) (sessionHaltedStTy ℓ Pt)).denote) =>
          E0RespFit ℓ Pt y.1 ∧ E0StFit ℓ Pt w (e + 1) (N + e0Grow) y.2)
        (6 + e0KemSendB + (16384 * ℓ + 5 * 2 ^ 36)) := by
  intro e N hN he
  set ctx := e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hw192 := ctx.hw192
  unfold sendArmC sendSomeContC
  refine ok_bind ctx
    (Qa := fun _ (y : (Ty.opt (liftTy (Pt := Pt) (preSendOutTy ℓ))).denote) =>
      ∀ v, y = some v → E0GsFit ℓ Pt e (N + 1) v.1)
    (Bc := 6) (Bk := e0KemSendB + (16384 * ℓ + 5 * 2 ^ 36)) ?_ ?_ (by omega)
  · refine ok_callSub1C ctx
      (Pa := fun (p : (liftTy (Pt := Pt) (preSendInTy ℓ)).denote) => E0GsFit ℓ Pt e N p.1)
      _ (.pair (.fst .v1) .v0) (Barg := 0) (Bsub := 6)
      (ok_trivE ctx _ rfl fun ρ hP _ => by
        rcases ρ with _ | ⟨_, _ | ⟨⟨g, _⟩, _⟩⟩
        exact hP.1)
      (u0PreSend_cert hLaw hWin hPt768 hCapFit hqep hN)
      (fun _ _ _ _ _ hy => hy) (by omega)
  refine ok_caseOpt ctx .v0 _ _ (Pn := fun _ => True)
    (Qa := fun _ (v : (liftTy (Pt := Pt) (preSendOutTy ℓ)).denote) => E0GsFit ℓ Pt e (N + 1) v.1)
    (Be := 0) (Bbody := e0KemSendB + (16384 * ℓ + 5 * 2 ^ 36)) ?_ ?_ ?_ (by omega)
  · refine ok_noOpE ctx _ rfl fun ρ hP _ => ⟨trivial, ?_⟩
    rcases ρ with _ | ⟨y, _⟩
    cases y with
    | none => exact trivial
    | some v => exact hP.2 v rfl
  · refine ok_noOpE ctx _ rfl fun ρ hP _ => ⟨⟨⟨trivial, trivial, trivial⟩, trivial⟩, ?_⟩
    rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨st, _⟩⟩⟩
    exact ⟨fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
      (by intro _ h; cases h) (by intro _ h; cases h), hP.1.1.mono (by omega) (by omega)⟩
  refine ok_bind ctx
    (Qa := fun _ (out : (Ty.prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt)).denote) =>
      E0KemTrFit ℓ w Pt (N + 1) out.1 ∧ E0KemTrFit ℓ w Pt (N + 1) out.2)
    (Bc := 0 + 0 + 0 + e0KemSendB) (Bk := 16384 * ℓ + 5 * 2 ^ 36) ?_ ?_ (by omega)
  · refine hKemSend q N
      (Γ := liftTy (Pt := Pt) (preSendOutTy ℓ) ::
        .opt (liftTy (Pt := Pt) (preSendOutTy ℓ)) :: u0SendEnvT ℓ Pt)
      (.fst (.snd .v3)) (.fst (.snd .v0))
      (.fst (.snd (.snd (.snd .v0)))) (Bt := 0) (Bq := 0) (Br := 0) (by omega) hN
      (ok_trivE ctx _ rfl fun ρ' hP' _ => by
        rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, tr, hwL⟩, _⟩⟩⟩⟩
        have hT : E0TrackFit ℓ Pt w N (tr, hwL) := hP'.1.1.2
        exact ⟨hT.1.1, hT.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1,
          hT.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2⟩)
      (ok_trivE ctx _ rfl fun _ _ _ => trivial)
      (ok_trivE ctx _ rfl fun _ _ _ => trivial)
  refine ok_caseOpt ctx (trE_cand (.fst .v0)) _ _ (Pn := fun _ => True)
    (Qa := fun _ _ => True) (Be := 0) (Bbody := 16384 * ℓ + 5 * 2 ^ 36)
    (ok_noOpE ctx _ rfl fun _ _ _ => ⟨trivial, by split <;> trivial⟩)
    (u0SendArm_candNone (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hLaw hWin hPt768 hCapFit hq hN he) ?_ (by omega)
  · refine ok_noOpE ctx _ rfl fun ρ'' hP'' _ =>
      ⟨⟨⟨trivial, trivial, trivial⟩, trivial, trivial, trivial⟩, ?_⟩
    rcases ρ'' with
      _ | ⟨_, _ | ⟨⟨trFull, trCand⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨g0, tr0, hwL⟩, _⟩⟩⟩⟩⟩⟩
    have hG0 : E0GsFit ℓ Pt e N g0 := hP''.1.1.1.1.1
    have hT0 : E0TrackFit ℓ Pt w N (tr0, hwL) := hP''.1.1.1.1.2
    have hTrC : E0KemTrFit ℓ w Pt (N + 1) trCand := hP''.1.2.2
    refine ⟨fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
      (by intro _ h; cases h) (by intro _ h; cases h),
      hG0.mono (Nat.le_succ e) (le_add_e0Grow N),
      ⟨hTrC.1, hT0.1.2⟩,
      hTrC.2.1.trans (add1_le_add_e0Grow N),
      hT0.2.2.1.trans (le_add_e0Grow N),
      hTrC.2.2.1, hTrC.2.2.2.1, hTrC.2.2.2.2.1, hT0.2.2.2.2.2.2.1,
      fun i => (hTrC.2.2.2.2.2.1 i).trans (add1_le_add_e0Grow N),
      fun i => (hTrC.2.2.2.2.2.2 i).trans (add1_le_add_e0Grow N)⟩

end SendArm

/-! ## §3. Outer `classifyQryE` Dispatcher & End-to-End `#26` Assembly -/

private abbrev u0Rest3Ty (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .sum (.prod .bool (B 32)) (.sum (.prod .bool (B 32)) .bool)

private abbrev u0Rest2Ty (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .sum (.prod .bool (B 32)) .bool

private def u0Rest3OK (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (n : ℕ) :
    (u0Rest3Ty ℓ Pt).denote → Prop
  | .inl dlArg => (aEnc ℓ Pt (.bytes 32) dlArg.2).length ≤ n
  | .inr (.inl ijArg) => (aEnc ℓ Pt (.bytes 32) ijArg.2).length ≤ n
  | .inr (.inr _) => True

private abbrev u0IjStepEnvT (ℓ : ℕ) (Pt : Type) : List (Ty (atomicSig ℓ Pt)) :=
  .prod .bool (B 32) :: u0Rest2Ty ℓ Pt :: u0Rest3Ty ℓ Pt ::
    sessionHaltedStTy ℓ Pt :: [liftTy (Pt := Pt) smQT]

private abbrev u0CrStepEnvT (ℓ : ℕ) (Pt : Type) : List (Ty (atomicSig ℓ Pt)) :=
  .bool :: u0Rest2Ty ℓ Pt :: u0Rest3Ty ℓ Pt ::
    sessionHaltedStTy ℓ Pt :: [liftTy (Pt := Pt) smQT]

section StepAndAssembly

variable (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
  (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
  (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

private theorem u0DlB_le_XS {n q : ℕ} (hq1 : 1 ≤ q) (hℓ : ℓ < 10 ^ 6) :
    q * e0FindStepB ℓ + (e0IjScanB ℓ q + e0IjElseB ℓ n) + e0KemDlB ≤ spkSessXS ℓ q n := by
  have hs := e0IjScanB_le ℓ (q := q) hℓ
  have hf : e0FindStepB ℓ ≤ 3 * 2 ^ 36 := by
    dsimp only [e0FindStepB, e0Blob]; omega
  have hqf : q * e0FindStepB ℓ ≤ 3 * 2 ^ 36 * q :=
    (Nat.mul_le_mul_left q hf).trans_eq (Nat.mul_comm _ _)
  dsimp only [e0IjElseB, e0KemDlB, spkSessXS]
  linarith

private theorem u0StepIj_ok {n q qep e N : ℕ}
    (hq1 : 1 ≤ q) (hq39 : q < 2 ^ 39) (hqep39 : min qep (q + 4) < 2 ^ 39)
    (hℓ : ℓ < 10 ^ 6) (hnW : Fits w (16 * w * (n + 2 ^ 20)))
    (hN : N < 2 ^ 40) (he : e ≤ N)
    {P : Env (u0IjStepEnvT ℓ Pt) → Prop}
    (hP_st : ∀ ρ, P ρ → E0StFit ℓ Pt w e N (envHd (envTl (envTl (envTl ρ)))))
    (hP_ct : ∀ ρ, P ρ → (aEnc ℓ Pt (.bytes 32) (envHd ρ).2).length ≤ n) :
    CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P
      (.bind
        (callSub1C
          (u0IjGsArmA ℓ Pt C K Dh encPt encT decT lam q (min qep (q + 4)))
          (.pair (.fst .v3) .v0))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v4)))))
      (fun _ (y : (ReductionDsl.Ty.prod (smRATy ℓ Pt) (sessionHaltedStTy ℓ Pt)).denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0StFit ℓ Pt w (e + 1) (N + e0Grow) y.2)
      (spkSessXS ℓ q n) := by
  set ctx := e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  refine ok_bind ctx
    (Qa := fun _ (y : (ReductionDsl.Ty.prod (smRATy ℓ Pt)
        (liftTy (Pt := Pt) (e2eGsTy ℓ))).denote) =>
      E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2)
    (Bc := e0IjRefuseB ℓ n q + e0IjElseB ℓ n) (Bk := 0) ?_ ?_
    (by rw [Nat.add_zero]; exact e0IjB_le_XS ℓ (n := n) hq1 hℓ)
  · refine ok_callSub1C ctx
      (Pa := fun (p : (Ty.prod (liftTy (Pt := Pt) (e2eGsTy ℓ))
          (liftTy (Pt := Pt) (.prod .bool (CryptoVerification.E2E.Costed.B 32)))).denote) =>
        E0GsFit ℓ Pt e N p.1 ∧ (aEnc ℓ Pt (.bytes 32) p.2.2).length ≤ n)
      (u0IjGsArmA ℓ Pt C K Dh encPt encT decT lam q (min qep (q + 4)))
      (.pair (.fst .v3) .v0)
      (Barg := 0) (Bsub := e0IjRefuseB ℓ n q + e0IjElseB ℓ n)
      (ok_trivE ctx _ rfl fun ρ hP _ => by
        have hS := hP_st ρ hP
        have hC := hP_ct ρ hP
        rcases ρ with _ | ⟨ijArg, _ | ⟨_, _ | ⟨_, _ | ⟨⟨g, _⟩, _⟩⟩⟩⟩
        exact ⟨hS.1, hC⟩)
      (u0IjArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
        hq39 hqep39 hℓ hnW e N hN he)
      (fun _ _ _ _ _ hy => hy) (Nat.zero_add _).le
  · refine ok_noOpE ctx _ rfl fun ρ hP _ => ⟨⟨trivial, trivial, trivial⟩, ?_⟩
    have hS := hP_st (envTl ρ) hP.1
    rcases ρ with _ | ⟨⟨r, g'⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, tr⟩, _⟩⟩⟩⟩⟩
    exact ⟨hP.2.1, hP.2.2, hS.2.mono (le_add_e0Grow N)⟩

private theorem u0StepCr_ok {n q e N : ℕ}
    (hq39 : q < 2 ^ 39) (hN : N < 2 ^ 40) (he : e ≤ N)
    {P : Env (u0CrStepEnvT ℓ Pt) → Prop}
    (hP_st : ∀ ρ, P ρ → E0StFit ℓ Pt w e N (envHd (envTl (envTl (envTl ρ))))) :
    CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P
      (.bind
        (callSub1C
          (liftCompCoins (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) rfl
            (r1CrArmC (C := C) (K := K) (decT := decT) (encT := encT)
              (I := coinE2EIface (coinOnlyIface ℓ Pt)) q
              (Γ := [.prod (e2eGsTy ℓ) .bool]) (.fst .v0) (.snd .v0)))
          (.pair (.fst .v3) .v0))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v4)))))
      (fun _ (y : (ReductionDsl.Ty.prod (smRATy ℓ Pt) (sessionHaltedStTy ℓ Pt)).denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0StFit ℓ Pt w (e + 1) (N + e0Grow) y.2)
      (spkSessXS ℓ q n) := by
  set ctx := e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  refine ok_bind ctx
    (Qa := fun _ (y : (ReductionDsl.Ty.prod (smRATy ℓ Pt)
        (liftTy (Pt := Pt) (e2eGsTy ℓ))).denote) =>
      E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2)
    (Bc := 2 ^ 34) (Bk := 0) ?_ ?_ (by unfold spkSessXS; omega)
  · refine ok_callSub1C ctx
      (Pa := fun (p : (Ty.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool).denote) =>
        E0GsFit ℓ Pt e N p.1 ∧ True)
      _ (.pair (.fst .v3) .v0) (Barg := 0) (Bsub := 2 ^ 34)
      (ok_trivE ctx _ rfl fun ρ hP _ => by
        have hS := hP_st ρ hP
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨g, _⟩, _⟩⟩⟩⟩
        exact ⟨hS.1, trivial⟩)
      (u0CrArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam (by omega)
        e N hN he)
      (fun _ _ _ _ _ hy => hy) (by omega)
  · refine ok_noOpE ctx _ rfl fun ρ hP _ => ⟨⟨trivial, trivial, trivial⟩, ?_⟩
    have hS := hP_st (envTl ρ) hP.1
    rcases ρ with _ | ⟨⟨r, g'⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, tr⟩, _⟩⟩⟩⟩⟩
    exact ⟨hP.2.1, hP.2.2, hS.2.mono (le_add_e0Grow N)⟩

/-- **Outer `classifyQryE` step dispatcher (`#26`):** reduces `U0StepCert` at `min qep (q + 4)`
to ONLY `E0KemSendStepSpec` and `E0KemDeliverPostSpec` (all 4 E2E/DR arms — `preSendE2EC`,
`postSendE2EC`, `drDlArmC`, `drIjArmC`, `r1CrArmC` — and `findRevHonestWiresIdxE` are discharged
unconditionally!). -/
theorem u0StepCert_of_kemCerts {n q qep : ℕ}
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hKemSend : E0KemSendStepSpec ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
    (hKemDl : E0KemDeliverPostSpec ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) :
    U0StepCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q
      (min qep (q + 4)) := by
  intro x k t hk ht
  set ctx := e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hq1 : 1 ≤ q := by omega
  have hq39 : q < 2 ^ 39 := by omega
  have hqep39 : min qep (q + 4) < 2 ^ 39 := by omega
  have hnW : Fits w (16 * w * (n + 2 ^ 20)) := e0_hnW_of_widthOK hℓ hq32 hW
  let e := q - (k + 1)
  let N := e0Cap e
  have hN : N < 2 ^ 40 := by dsimp only [N, e0Cap, e0Base, e0Grow, e]; omega
  have he : e ≤ N := by dsimp only [N, e0Cap, e0Base, e0Grow]; omega
  let PostStep : (ReductionDsl.Ty.prod (smRATy ℓ Pt) (sessionHaltedStTy ℓ Pt)).denote → Prop :=
    fun y => E0RespFit ℓ Pt y.1 ∧ E0StFit ℓ Pt w (e + 1) (N + e0Grow) y.2
  have hPost : ∀ y, PostStep y →
      (smRBits t y.1).length ≤ spkSessRespCap ℓ ∧ E0Reach ℓ Pt w q x k y.2 := by
    rintro ⟨r, st'⟩ ⟨hR, hS⟩
    have he1 : e + 1 = q - k := by dsimp only [e]; omega
    have hN1 : N + e0Grow = e0Cap (q - k) := by dsimp only [N, e, e0Cap, e0Base, e0Grow]; omega
    rw [he1, hN1] at hS
    exact ⟨hR t, Nat.le_of_lt hk, hS⟩
  refine ok_postQ ctx (Q := fun _ y => PostStep y) ?_ (fun _ y _ hy => hPost y hy) le_rfl
  unfold r1OracleStepTrackC
  refine ok_caseSum ctx
    (classifyQryE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) .v1)
    _ _ (Qa := fun _ _ => True) (Qb := fun _ r3 => u0Rest3OK ℓ Pt n r3)
    (Be := 0) (Bbody := spkSessXS ℓ q n) ?_ ?_ ?_ (by omega)
  · refine ok_trivE ctx _ rfl fun ρ hP _ => ?_
    rcases ρ with _ | ⟨st, _ | ⟨qry, _⟩⟩
    have hqenc : qry = (e2eSessionCodec ℓ Pt).qenc t := hP.2
    subst hqenc
    rcases t with ((((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p)
    · exact trivial
    · exact trivial
    · exact (e0_qenc_dl (Pt := Pt) (.inl (.inl (.inr (p, c)))) rfl).trans ht
    · exact (e0_qenc_ij (Pt := Pt) (.inl (.inr (p, c))) rfl).trans ht
    · exact trivial
  · refine ok_monoB ctx
      (SessOK.conseq
        (u0SendArm_of_kem hLaw hWin hPt768 hCapFit hq39 hqep39 hKemSend e N hN he)
        (fun ρ hP => by
          rcases ρ with _ | ⟨_, _ | ⟨st, _⟩⟩
          exact hP.1.1.2)
        (fun _ _ _ hy => hy) le_rfl)
      (by unfold spkSessXS e0KemSendB; omega)
  · refine ok_caseSum ctx .v0 _ _
      (Qa := fun _ (dlArg : (Ty.prod .bool (B 32) : Ty (atomicSig ℓ Pt)).denote) =>
        (aEnc ℓ Pt (.bytes 32) dlArg.2).length ≤ n)
      (Qb := fun _ (r2 : (u0Rest2Ty ℓ Pt).denote) =>
        match r2 with
        | .inl ijArg => (aEnc ℓ Pt (.bytes 32) ijArg.2).length ≤ n
        | .inr _ => True)
      (Be := 0) (Bbody := spkSessXS ℓ q n)
      (ok_trivE ctx _ rfl fun ρ hP _ => by
        rcases ρ with _ | ⟨r3, _⟩
        rcases r3 with dlArg | (ijArg | crArg)
        · exact hP.2
        · exact hP.2
        · exact trivial)
      ?_ ?_ (by omega)
    · refine ok_monoB ctx
        (SessOK.conseq
          (u0DlArm_of_kem hLaw hWin hPt768 hCapFit (by omega) hℓ hnW hKemDl e N hN he)
          (fun ρ hP => by
            rcases ρ with _ | ⟨dlArg, _ | ⟨_, _ | ⟨st, _⟩⟩⟩
            exact ⟨hP.1.1.1.2, hP.2⟩)
          (fun _ _ _ hy => hy) le_rfl)
        (u0DlB_le_XS ℓ hq1 hℓ)
    · refine ok_caseSum ctx .v0 _ _
        (Qa := fun _ (ijArg : (Ty.prod .bool (B 32) : Ty (atomicSig ℓ Pt)).denote) =>
          (aEnc ℓ Pt (.bytes 32) ijArg.2).length ≤ n)
        (Qb := fun _ _ => True)
        (Be := 0) (Bbody := spkSessXS ℓ q n)
        (ok_trivE ctx _ rfl fun ρ hP _ => by
          rcases ρ with _ | ⟨r2, _⟩
          rcases r2 with ijArg | crArg
          · exact hP.2
          · exact trivial)
        (u0StepIj_ok ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
          hq1 hq39 hqep39 hℓ hnW hN he
          (fun ρ hP => by
            rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨st, _⟩⟩⟩⟩
            exact hP.1.1.1.1.2)
          (fun ρ hP => hP.2))
        (u0StepCr_ok ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
          hq39 hN he
          (fun ρ hP => by
            rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨st, _⟩⟩⟩⟩
            exact hP.1.1.1.1.2))
        (by omega)

/-- **End-to-end leaf `#26` assembly from ONLY the two shared KemFail tracker specs**
(`E0KemSendStepSpec` + `E0KemDeliverPostSpec`): init, finish, all 4 E2E/DR arms, and
`findRevHonestWiresIdxE` are discharged unconditionally! -/
def uniformStartRed_tightRuntime_of_kemCerts (idA idB : IdentityKey) {n qep q : ℕ}
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hKemSend : E0KemSendStepSpec ℓ w Pt hLaw hWin hPt768 (e0_capFit ℓ w hWin.1 hℓ)
      C K Dh encPt encT decT lam)
    (hKemDl : E0KemDeliverPostSpec ℓ w Pt hLaw hWin hPt768 (e0_capFit ℓ w hWin.1 hℓ)
      C K Dh encPt encT decT lam) :
    SessCoinTightRuntimeBounds n q hLaw hWin
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q).uniformStartRed :=
  uniformStartRed_tightRuntime_of_stepCert ℓ w Pt hLaw hWin hPt768 C K Dh encPt encT decT lam
    idA idB hℓ hq32 hW
    (u0StepCert_of_kemCerts ℓ w Pt hLaw hWin hPt768 (e0_capFit ℓ w hWin.1 hℓ)
      C K Dh encPt encT decT lam hℓ hq32 hW hKemSend hKemDl)

end StepAndAssembly

/-! ## §4. Named Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`) Witnesses -/

section SatisfiabilityWitnesses

end SatisfiabilityWitnesses

end Computational.Proofs.WordRAM.Session.SpkUniformEpoch0Step
