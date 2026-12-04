/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SpkLeakSimReach  -- proof-setup: allow-public-import SpkLeakCrArmCert, SpkLeakDlArmCert, SpkLeakIjArmCert appear in public arm certificate theorems here
public import Computational.Proofs.WordRAM.Session.SpkEpoch0DlArm  -- proof-setup: allow-public-import e0FindStepB appears in public budget abbrev spkLeakDlB
public import Computational.Proofs.WordRAM.Session.SpkEpoch0InjRefuse  -- proof-setup: allow-public-import e0IjRefuseB and e0IjScanB appear in public budget abbrevs spkLeakDlB and spkLeakIjB
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
import Computational.Proofs.E2E.Dsl.DrSessionSimRecv
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub
import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase
import Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.SpkDrSimCombinators
import Computational.Proofs.WordRAM.Session.SpkDrSimDrRecv
import Computational.Proofs.WordRAM.Session.SpkEpoch0CorrArm
import Computational.Proofs.WordRAM.Session.SpkEpoch0GsBookkeeping
import Computational.Proofs.WordRAM.Session.SpkEpoch0InjArm
import Computational.Proofs.WordRAM.Session.SpkEpoch0KemDl
import Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Mathlib.Tactic.Linarith

/-!
# `Session/SpkLeakDlInjCrArms`

**Not trusted.** Arm 2 (`.dl`), Arm 3 (`.ij`), and Arm 4 (`.cr`) `SessOK` certificates for ledger
leaf `#27` (`SESS-SPK-3`, `v1SpkHaltedTier1.spkLeakRed`) over `spkPtPrfLiftCtx`:

1. `spkLeakCrArm_cert`: `SpkLeakCrArmCert` for `spkCrA` (`drCrArmC`) with budget `0` (`e2eCorrOKE`
   is 100% op-free).
2. `spkLeakDlArm_cert`: `SpkLeakDlArmCert` for `spkDlArmHaltedC` (`findRevHonestWiresIdxE` +
   `spkDlArmC` via `ok_receiveSpkAtomicC` + `kemOnDeliverPostE`) within `spkLeakDlB ℓ n q ≤
   spkSessXS ℓ q n`.
3. `spkLeakIjArm_cert`: `SpkLeakIjArmCert` for `spkIjArmC` (`ijPreE2EE` via `e0IjRefuse_ok` +
   `ok_receiveSpkAtomicC` + `ijPostE2EE`) within `spkLeakIjB ℓ n q ≤ spkSessXS ℓ q n`.
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoGames.SM (boolEq orE otherE pGet posEq posEpoch posIdx posSender posTy sendsInE)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWordWindow)
open ReductionDsl (AtomicPureOp B BV256 Comp Env Expr GhostStT Ops Ty U64 atomicSessionOps
  atomicSig extractPtPrfIface recvResultT smRT)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drCrArmC)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eAcceptE e2eAfterCorrAllowedE
  e2eChallContainsE e2eCompContainsE e2eCorrAllowedE e2eCorrOKE e2eGsB e2eGsChall e2eGsComp
  e2eGsCorrs e2eGsEpoch e2eGsIdx e2eGsLeaks e2eGsMaxAcc e2eGsMk e2eGsSetWin e2eGsSt e2eGsTL
  e2eGsTrans e2eGsTy e2eGsWin e2eInTransitE e2eInWindowE e2eRecPos e2eRecTy e2eTrivialE
  recvResultAccE recvResultRejE smRCorrE smRRecvE)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drRecvOutT)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (atomicDraw256 liftCompCoins
  liftCtx liftExpr liftTy sessPureOp sessSpqrKemOp wk1Comp wk1Expr zeroPqxdhPrims)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step (smRATy)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub (findRevHonestWiresIdxE
  spkDlArmHaltedC spkHaltedStTy)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (kemCoinsT kemOnDeliverPostE
  kemSentEntryT kemSessionTrackT kemTrackT pSet sessionEmbed stepKemFailDeliverE trE_c trE_e
  trE_sentB trE_st)
open Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs (dlPostE2EE dlPreE2EE
  ijPostE2EE ijPreE2EE spkDlArmC spkIjArmC)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (CtxOK GhostSnapTightW capShp
  env_get_succ env_get_zero exprFitsW_of_trivFits exprWork_le_zero_of_noOp fitsW_of_lt64 ok_bind
  ok_caseOptE ok_caseSum ok_ite ok_iteE ok_letE ok_monoB ok_noOpE ok_op_sat ok_pairE ok_postQ
  ok_pureE ok_scalarOp ok_sndE ok_trivE ok_unitE sat_capShp_of_encode_le shpEncCap)
open Computational.Proofs.WordRAM.Session.SpkDrSimDrRecv (ok_receiveSpkAtomicC)
open Computational.Proofs.WordRAM.Session.SpkEpoch0CorrArm (eval_afterCorrA eval_corrRespA
  eval_liftExpr_pair exprConstMax exprFitsW_of_shapeOK fw_afterCorrA maxOpt_le)
open Computational.Proofs.WordRAM.Session.SpkEpoch0DlArm (e0FindStepB e0KemTrFit_of_trackFit
  e0TrackFit_blob e0TrackFit_post e0_bytesEq32_ioFit e0_bytesEq32_wf e0_inTransit_mem e0_iteSome_lt
  e0_iteTT fw_foldrB_mem)
open Computational.Proofs.WordRAM.Session.SpkEpoch0GsBookkeeping (fw_e2eAcceptE)
open Computational.Proofs.WordRAM.Session.SpkEpoch0InjArm (fw_e2eTrivialA ijConstMax
  ijFitsW_of_shapeOK)
open Computational.Proofs.WordRAM.Session.SpkEpoch0InjRefuse (e0IjRefuseB e0IjRefuse_ok e0IjScanB
  e0IjScanB_le fw_inTransitScan)
open Computational.Proofs.WordRAM.Session.SpkEpoch0KemDl (brOutT len_le_96_of_sat ok_andE
  ok_b64Take48 ok_bytesEq32 ok_caseSumE ok_eNext ok_listNthOptB sat_u64 vf_u64)
open Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach (E0GsFit E0KemTrFit E0RecFit E0RespFit
  e0Blob e0Grow e0KemDlB)
open Computational.Proofs.WordRAM.Session.SpkLeakSimReach (SpkLeakCrArmCert SpkLeakDlArmCert
  SpkLeakIjArmCert SpkLeakStFit spkCrA spkCtx)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SpkLiftCtx
  smRBits_length_le_spkSessRespCap spkOpDomSlope spkOpQConst)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (spkSessXS)

namespace Computational.Proofs.WordRAM.Session.SpkLeakDlInjCrArms

private theorem fits_le40 {w x : ℕ} (hw : 64 ≤ w) (h : x ≤ 2 ^ 40) : Fits w x :=
  lt_of_le_of_lt h (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw))

/-! ## §1. Arm 4 Certificate: `spkLeakCrArm_cert` (`drCrArmC`, Budget `0`) -/

section CorrArm

variable (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
  (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
  (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local macro "cr_cmax" : tactic => `(tactic| (
  simp only [exprConstMax, liftExpr, Expr.v0, Expr.v1, smRCorrE, e2eGsWin, e2eGsEpoch,
    e2eGsChall, e2eGsTrans, e2eGsSt, e2eCorrAllowedE, e2eCorrOKE, e2eInWindowE, sendsInE,
    pGet, boolEq, posSender, otherE, e2eRecPos,
    Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecComp, orE, max_le_iff, Nat.zero_le,
    true_and, and_true]
  first | done | omega | (norm_num; done) | (norm_num at *; omega)))

/-- **Arm 4 certificate** (`spkCrA` / `drCrArmC`) for `#27`: 100% op-free (`Barm = 0`). -/
theorem spkLeakCrArm_cert {q : ℕ} (hq : q < 2 ^ 40) :
    SpkLeakCrArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam q 0 := by
  intro e N _ hN _
  let ctx := spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hw64 := ctx.hw64
  have hw192 := ctx.hw192
  dsimp only [spkCrA, drCrArmC, liftCompCoins]
  refine ok_bind ctx
    (Qa := fun _ (v : (liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) .bool)).denote) =>
      E0GsFit ℓ Pt e N v.1)
    (Bc := 0) (Bk := 0) ?_ ?_ (by omega)
  · refine ok_noOpE ctx _ rfl fun ρ hP _ => ⟨⟨trivial, trivial⟩, ?_⟩
    rcases ρ with _ | ⟨⟨g, p⟩, _⟩
    exact hP
  refine ok_ite ctx _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True)
    (Bb := 0) (Bbody := 0) ?_ ?_ ?_ (by omega)
  · exact ok_noOpE ctx _ rfl fun _ _ _ =>
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by cr_cmax)) _, by split <;> trivial⟩
  · refine ok_noOpE ctx _ rfl fun ρ hP _ =>
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by cr_cmax)) _, ?_⟩
    rcases ρ with _ | ⟨⟨g, p⟩, _⟩
    exact ⟨fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
      (by intro _ h; cases h) (by intro _ h; cases h), hP.1.2.mono (by omega) (by omega)⟩
  · refine ok_noOpE ctx _ rfl fun ρ hP hEnv => ?_
    rcases ρ with _ | ⟨⟨g, p⟩, ρ0⟩
    have hG : E0GsFit ℓ Pt e N g := hP.1.2
    obtain ⟨hA, hB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
      h17⟩ := hG
    refine ⟨⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by cr_cmax)) _,
      fw_afterCorrA ρ0 g p (fits_le40 hw64 (by omega)) (fits_le40 hw64 (by omega))⟩, ?_⟩
    rw [eval_liftExpr_pair, eval_corrRespA, eval_afterCorrA]
    refine ⟨?_, ?_⟩
    · intro t
      refine smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, ?_⟩
        (by intro _ h; cases h) ?_
      · cases p
        · exact hEnv.1.1.1.1
        · exact hEnv.1.1.1.2
      · intro g' hg'
        cases hg'
        cases p
        · exact hA.1.2.2.2.2
        · exact hB.1.2.2.2.2
    · have hmx : CryptoGames.SM.maxOpt g.2.2.2.2.2.1 (max g.2.2.2.1.1 g.2.2.2.1.2) ≤ N :=
        maxOpt_le h5 (max_le h1 h2)
      dsimp only [E0GsFit, e0Grow]
      refine ⟨hA.mono (by omega), hB.mono (by omega),
        Nat.le_trans h1 (by omega), Nat.le_trans h2 (by omega), Nat.le_trans h3 (by omega),
        Nat.le_trans h4 (by omega),
        fun t ht => ?_, by omega, fun r hr => ?_, by omega,
        fun p' hp' => ⟨Nat.le_trans (h9 p' hp').1 (by omega),
          Nat.le_trans (h9 p' hp').2 (by omega)⟩,
        by omega, fun p' hp' => ⟨Nat.le_trans (h11 p' hp').1 (by omega),
          Nat.le_trans (h11 p' hp').2 (by omega)⟩,
        fun i => Nat.le_trans (h12 i) (Nat.add_le_add_right (Nat.le_add_right N 4) _),
        fun i => Nat.le_trans (h13 i) (Nat.add_le_add_right (Nat.le_add_right N 4) _),
        by simp only [List.length_cons]; omega, fun n hn => ?_,
        by simp only [List.length_cons]; omega, fun pe hpe => ?_⟩
      · cases ht; exact Nat.le_trans hmx (by omega)
      · obtain ⟨r1, r2, r3, r4⟩ := h7 r hr
        exact ⟨Nat.le_trans r1 (by omega), Nat.le_trans r2 (by omega), r3, r4⟩
      · rcases List.mem_cons.mp hn with rfl | hn
        · exact Nat.le_trans hmx (by omega)
        · exact Nat.le_trans (h15 n hn) (by omega)
      · rcases List.mem_cons.mp hpe with rfl | hpe
        · cases p
          · exact Nat.le_trans h1 (by omega)
          · exact Nat.le_trans h2 (by omega)
        · exact Nat.le_trans (h17 pe hpe) (by omega)

end CorrArm

/-! ## §2. Honest-Wire Reverse Scan (`HaltedSpkLeakProgSub.findRevHonestWiresIdxE`) -/

section SpkFindRev

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

private def spkFindBodyE {Γ : List (Ty (atomicSig ℓ Pt))} :
    Expr AOps
      (.prod (B 32) .bool :: .prod (.opt .nat) .nat ::
        .prod (.list (.prod (B 32) .bool)) (.prod .bool (B 32)) :: Γ)
      (.prod (.opt .nat) .nat) :=
  let qOther := otherE (.fst (.snd .v2))
  let wE := Expr.snd (.snd .v2)
  let wEntry := Expr.fst .v0
  let pEntry := Expr.snd .v0
  let eqW := sessPureOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (.bytesEq 32 32) (.pair wEntry wE)
  let eqSender := boolEq pEntry qOther
  let matched := Expr.and eqW eqSender
  let prevOpt := Expr.fst .v1
  let cnt := Expr.snd .v1
  let nextOpt := Expr.caseOpt prevOpt (.ite matched (.some cnt) .none) (.some .v0)
  .pair nextOpt (.add cnt (.nat 1))

private def spkFindInv (m : ℕ) (acc : Option ℕ × ℕ) : Prop :=
  acc.2 = m ∧ ∀ j, acc.1 = some j → j < m

/-- Word fit + `n`-free work + bound for `HaltedSpkLeakProgSub.findRevHonestWiresIdxE`
(accumulator `(Option ℕ × ℕ)`). -/
theorem fw_spkFindRevHonestWiresIdxE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {q n : ℕ} (hq : q < 2 ^ 40) (hℓ : ℓ < 10 ^ 6)
    (hnW : Fits w (16 * w * (n + 2 ^ 20)))
    (wiresE : Expr AOps Γ (.list (.prod (B 32) .bool))) (qBE : Expr AOps Γ .bool)
    (wE : Expr AOps Γ (B 32)) (ρ : Env Γ) {Bl Bq Bw : ℕ}
    (hl : exprFitsW w (aEnc ℓ Pt) wiresE ρ ∧ exprWork ctx.W.f wiresE ρ ≤ Bl ∧
      ∀ x ∈ wiresE.eval ρ, (aEnc ℓ Pt (.bytes 32) x.1).length ≤ e0Blob ℓ)
    (hqB : exprFitsW w (aEnc ℓ Pt) qBE ρ ∧ exprWork ctx.W.f qBE ρ ≤ Bq)
    (hwE : exprFitsW w (aEnc ℓ Pt) wE ρ ∧ exprWork ctx.W.f wE ρ ≤ Bw ∧
      (aEnc ℓ Pt (.bytes 32) (wE.eval ρ)).length ≤ n) :
    exprFitsW w (aEnc ℓ Pt) (findRevHonestWiresIdxE C K Dh encPt encT decT lam q wiresE qBE wE) ρ ∧
    exprWork ctx.W.f (findRevHonestWiresIdxE C K Dh encPt encT decT lam q wiresE qBE wE) ρ ≤
      Bl + (Bq + Bw) + q * e0FindStepB ℓ ∧
    ∀ j, (findRevHonestWiresIdxE C K Dh encPt encT decT lam q wiresE qBE wE).eval ρ = some j →
      j < q := by
  have hw := ctx.hw64
  obtain ⟨hlF, hlW, hlQ⟩ := hl
  change exprFitsW w (aEnc ℓ Pt)
    (.letE (.pair wiresE (.pair qBE wE))
      (.fst (.foldrB q (.fst .v0) (.pair .none (.nat 0)) spkFindBodyE))) ρ ∧ _
  let tup := (wiresE.eval ρ, (qBE.eval ρ, wE.eval ρ))
  have H := fw_foldrB_mem ctx q (by omega)
    (.fst .v0) (.pair .none (.nat 0))
    (spkFindBodyE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam))
    (.cons tup ρ)
    (fun x => (aEnc ℓ Pt (.bytes 32) x.1).length ≤ e0Blob ℓ) spkFindInv
    (Bl := 0) (Bz := 0) (Bf := e0FindStepB ℓ)
    ⟨trivial, le_rfl, fun x hx => hlQ x (List.mem_of_mem_take hx)⟩
    ⟨⟨trivial, fitsW_of_lt64 hw (by decide)⟩, le_rfl, rfl, fun _ hj => nomatch hj⟩
    (by
      rintro x hx ⟨o, m⟩
      rcases o with _ | j
      · simp only [spkFindBodyE, exprWork, Expr.eval, Option.elim, Expr.v0, Expr.v1, Expr.v2,
          env_get_zero, env_get_succ, sessPureOp, boolEq, otherE, Nat.zero_add, Nat.add_zero,
          max_self]
        exact e0_bytesEq32_wf ctx _ hx
      · simp only [spkFindBodyE, exprWork, Expr.eval, Option.elim, Expr.v0, Expr.v1, Expr.v2,
          env_get_zero, env_get_succ]
        omega)
    (by
      rintro k hk x hx ⟨o, m⟩ ⟨hm, ho⟩
      dsimp only at hm ho
      subst hm
      refine ⟨?_, ?_⟩
      · rcases o with _ | j
        · simp only [spkFindBodyE, exprFitsW, Expr.eval, Expr.v0, Expr.v1, Expr.v2,
            env_get_zero, env_get_succ, sessPureOp, boolEq, otherE]
          refine ⟨⟨trivial, ⟨⟨⟨trivial, trivial⟩, trivial,
            e0_bytesEq32_ioFit ctx hℓ hnW _ hx hwE.2.2⟩, ?_⟩, ?_⟩,
            trivial, fitsW_of_lt64 hw (by decide), fitsW_of_lt64 hw (by omega)⟩
          all_goals (try simp only [true_and])
          all_goals exact e0_iteTT
        · simp only [spkFindBodyE, exprFitsW, Expr.eval, Expr.v0, Expr.v1, Expr.v2,
            env_get_zero, env_get_succ]
          exact ⟨⟨trivial, trivial⟩, trivial, fitsW_of_lt64 hw (by decide),
            fitsW_of_lt64 hw (by omega)⟩
      · rcases o with _ | j
        · refine ⟨rfl, fun j hj => ?_⟩
          simp only [spkFindBodyE, Expr.eval, Expr.v0, Expr.v1, Expr.v2, env_get_zero,
            env_get_succ] at hj
          exact e0_iteSome_lt hj
        · refine ⟨rfl, fun j' hj' => ?_⟩
          simp only [spkFindBodyE, Expr.eval, Expr.v0, Expr.v1, Expr.v2, env_get_zero,
            env_get_succ, Option.some.injEq] at hj'
          cases hj'
          exact Nat.lt_succ_of_lt (ho _ rfl))
  refine ⟨⟨⟨hlF, hqB.1, hwE.1⟩, H.1⟩, ?_, fun j hj =>
    lt_of_lt_of_le (H.2.2.2 j hj) (List.length_take_le _ _)⟩
  exact Nat.add_le_add (Nat.add_le_add hlW (Nat.add_le_add hqB.2 hwE.2.1)) (H.2.1.trans (by omega))

end SpkFindRev

/-! ## §3. Polymorphic KemFail Tracker Deliver Step (`KemFailTrackDslBase.kemOnDeliverPostE`) -/

section SpkKemDl

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "sEmb" => sessionEmbed ℓ Pt C K Dh encPt encT decT lam

/-- `stepKemFailDeliverE sEmb` preserves `E0KemTrFit N` within `Bt + Bq + Bj + 2 ^ 35`
(twin of `SpkEpoch0KemDl.ok_kemTrackDeliver` with `pSet`). -/
theorem ok_stepKemFailDeliverPolyE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (L N : ℕ) (hL : L < 2 ^ 40)
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool) (jE : Expr AOps Γ .nat)
    {Bt Bq Bj : ℕ}
    (ht : CtxOK ctx P (.ret trE) (fun _ t => E0KemTrFit ℓ w Pt N t) Bt)
    (hq : CtxOK ctx P (.ret qBE) (fun _ _ => True) Bq)
    (hj : CtxOK ctx P (.ret jE) (fun _ _ => True) Bj) :
    CtxOK ctx P (.ret (stepKemFailDeliverE sEmb L trE qBE jE))
      (fun _ t => E0KemTrFit ℓ w Pt N t) (Bt + Bq + Bj + 2 ^ 35) := by
  unfold stepKemFailDeliverE sessionEmbed trE_sentB trE_st trE_e trE_c
    Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.pGet pSet
  dsimp only
  refine ok_letE ctx _ _ (ok_pairE ctx _ _ ht (ok_pairE ctx _ _ hq hj)) (Bb := 2 ^ 35) ?_ (by omega)
  refine ok_monoB ctx (ok_caseOptE ctx _ _ _ (Pn := fun _ => True)
    (Qa := fun _ (e : (kemSentEntryT ℓ Pt).denote) =>
      (aEnc ℓ Pt (.bytes 64) e.1.2).length ≤ 2 ^ 20)
    (Be := 0 + 0) (Bbody := 2 ^ 34 + 2 ^ 25 + 2 ^ 27)
    (ok_listNthOptB ctx L hL _ _
      (ok_noOpE ctx _ (B := 0) rfl fun ρ1 hp _ => by
        rcases ρ1 with _ | ⟨⟨tr, q, j⟩, ρ⟩
        obtain ⟨_, ⟨_, _, _, _, hs, _, _⟩, _⟩ := hp
        exact ⟨trivial, hs⟩)
      (ok_noOpE ctx _ (B := 0) rfl fun _ _ _ => ⟨trivial, trivial⟩))
    (ok_noOpE ctx _ rfl fun ρ1 hp _ => by
      rcases ρ1 with _ | ⟨⟨tr, q, j⟩, ρ⟩
      obtain ⟨⟨_, hT, _⟩, _⟩ := hp
      exact ⟨trivial, hT⟩) ?_) (by omega)
  refine ok_monoB ctx (ok_caseOptE ctx _ _ _ (Pn := fun _ => True)
    (Qa := fun _ (bo : (brOutT ℓ Pt).denote) =>
      Sat (aEnc ℓ Pt) (brOutT ℓ Pt) (capShp ℓ Pt (2 ^ 20) (brOutT ℓ Pt)) bo)
    (Be := 2 ^ 25 + 2 ^ 34) (Bbody := 2 ^ 27) ?_ ?_ ?_) (by omega)
  · refine ok_sndE ctx _ ?_
    refine ok_sndE ctx _ ?_
    refine ok_postQ ctx (ok_op_sat ctx (.inr .spqrBraidRecv) (.spqr .spqrBraidRecv)
        (fun h => nomatch h) rfl rfl ((2 ^ 20 / 9 + 1, 2 ^ 20), ((1, 64), (3, 865))) _
        (Ba := 2 ^ 25) (Bq := 2 ^ 34) ?_ ?_ (fun _ _ _ _ hsat => hsat)) ?_ le_rfl
    · refine ok_monoB ctx (ok_postQ ctx (ok_pairE ctx _ _
        (ok_iteE ctx _ _ _ (Bb := 0)
          (Q := fun _ x => Sat (aEnc ℓ Pt) (B 32) (2 ^ 20 / 9 + 1, 2 ^ 20) x)
          (ok_noOpE ctx _ rfl fun _ _ _ => ⟨trivial, trivial⟩)
          (ok_noOpE ctx _ (B := 0) rfl fun ρ2 hp _ => by
            rcases ρ2 with _ | ⟨_, _ | ⟨⟨tr, q, j⟩, ρ⟩⟩
            obtain ⟨⟨_, ⟨_, _, _, ha2, _⟩, _⟩, _⟩ := hp
            exact ⟨trivial,
              sat_capShp_of_encode_le (C := 2 ^ 20) ctx.hPt768 (B 32) trivial rfl _ ha2⟩)
          (ok_noOpE ctx _ rfl fun ρ2 hp _ => by
            rcases ρ2 with _ | ⟨_, _ | ⟨⟨tr, q, j⟩, ρ⟩⟩
            obtain ⟨⟨_, ⟨_, _, ha1, _⟩, _⟩, _⟩ := hp
            exact ⟨trivial,
              sat_capShp_of_encode_le (C := 2 ^ 20) ctx.hPt768 (B 32) trivial rfl _ ha1⟩))
        (ok_pairE ctx _ _
          (ok_noOpE ctx _ (B := 0) rfl fun _ _ _ => ⟨trivial, sat_u64 _⟩)
          (ok_b64Take48 ctx _ (ok_noOpE ctx _ (B := 0) rfl fun ρ2 hp _ => by
            rcases ρ2 with _ | ⟨_, ρ⟩
            obtain ⟨_, hs⟩ := hp
            exact ⟨trivial, hs⟩))))
        (fun _ _ _ h => h) le_rfl) (by omega)
    · dsimp only [atomicSessionOps, ReductionDsl.atomicSpqrKemOps,
        ReductionDsl.AtomicSpqrKemOp.dom, Ops.sum, Sum.elim,
        spkOpDomSlope, spkOpQConst, shpEncCap, B, U64]
      omega
    · intro _ y _ hsat
      rcases y with ⟨_, _, o⟩
      cases o with
      | none => trivial
      | some x => obtain ⟨_, _, h3⟩ := hsat; exact h3
  · exact ok_noOpE ctx _ rfl fun ρ2 hp _ => by
      rcases ρ2 with _ | ⟨_, _ | ⟨⟨tr, q, j⟩, ρ⟩⟩
      obtain ⟨⟨⟨_, hT, _⟩, _⟩, _⟩ := hp
      exact ⟨trivial, hT⟩
  · refine ok_monoB ctx (ok_postQ ctx (ok_pairE ctx _ _
      (ok_iteE ctx _ _ _ (Bb := 2 ^ 25)
        (Q := fun _ v => ValFitsW w (aEnc ℓ Pt) (U64 (ℓ := ℓ) (Pt := Pt)) v) ?adv
        (ok_eNext ctx _ (ok_noOpE ctx _ (B := 0) rfl fun _ _ _ => ⟨trivial, trivial⟩))
        (ok_noOpE ctx _ rfl fun _ _ _ => ⟨trivial, vf_u64 ctx _⟩))
      (ok_pairE ctx _ _
        (ok_iteE ctx _ _ _ (Bb := 2 ^ 25)
          (Q := fun _ v => ValFitsW w (aEnc ℓ Pt) (kemCoinsT ℓ Pt) v) ?adv
          (ok_noOpE ctx _ (B := 0) rfl fun _ _ _ => ⟨trivial, trivial⟩)
          (ok_noOpE ctx _ rfl fun ρ3 hp _ => by
            rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨tr, q, j⟩, ρ⟩⟩⟩
            obtain ⟨⟨⟨_, ⟨⟨_, hvc, _⟩, _⟩, _⟩, _⟩, _⟩ := hp
            exact ⟨trivial, hvc⟩))
        (ok_noOpE ctx _ (B := 0) rfl
          (Q := fun _ v => ∀ (e : (U64 (ℓ := ℓ) (Pt := Pt)).denote) (c : (kemCoinsT ℓ Pt).denote),
            ValFitsW w (aEnc ℓ Pt) (U64 (ℓ := ℓ) (Pt := Pt)) e →
            ValFitsW w (aEnc ℓ Pt) (kemCoinsT ℓ Pt) c → E0KemTrFit ℓ w Pt N (e, c, v))
          fun ρ3 hp _ => by
            rcases ρ3 with _ | ⟨⟨oc, nv⟩, _ | ⟨_, _ | ⟨⟨tr, q, j⟩, ρ⟩⟩⟩
            obtain ⟨⟨⟨_, ⟨⟨_, _, ⟨hva1, hva2⟩, hvr⟩, hlen, ha1, ha2, hsent, htA, htB⟩, _⟩, _⟩,
              ⟨_, _, hnv⟩⟩ := hp
            have hvn : ValFitsW w (aEnc ℓ Pt) (B 32) nv :=
              lt_of_le_of_lt hnv (fitsW_of_lt64 ctx.hw64 (by decide : (2 : ℕ) ^ 20 < 2 ^ 64))
            cases q
            · refine ⟨⟨⟨⟨trivial, trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
                trivial⟩, ?_⟩
              intro e c he hc
              exact And.intro (And.intro he (And.intro hc (And.intro (And.intro hvn hva2) hvr)))
                (And.intro hlen (And.intro hnv (And.intro ha2
                  (And.intro hsent (And.intro htA htB)))))
            · refine ⟨⟨⟨⟨trivial, trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
                trivial⟩, ?_⟩
              intro e c he hc
              exact And.intro (And.intro he (And.intro hc (And.intro (And.intro hva1 hvn) hvr)))
                (And.intro hlen (And.intro ha1 (And.intro hnv
                  (And.intro hsent (And.intro htA htB))))))))
      (fun _ y _ h => h.2.2 y.1 y.2.1 h.1 h.2.1) le_rfl) (by omega)
    case adv =>
      refine ok_monoB ctx (ok_andE ctx _ _ (ctx.qFree_of_pure _ rfl rfl) (ctx.qFree_of_pure _ rfl rfl)
        (Qa := fun _ _ => True) (Qb := fun _ _ => True)
        (ok_andE ctx _ _ (ctx.qFree_of_pure _ rfl rfl) (ctx.qFree_of_pure _ rfl rfl)
          (Qa := fun _ _ => True) (Qb := fun _ _ => True)
          (ok_scalarOp ctx .u64Eq rfl _ (Q := fun _ _ => True) (ok_pairE ctx _ _
            (ok_noOpE ctx _ (B := 0) (Q := fun _ _ => True) rfl fun _ _ _ => ⟨trivial, trivial⟩)
            (ok_eNext ctx _ (ok_noOpE ctx _ (B := 0) rfl fun _ _ _ => ⟨trivial, trivial⟩)))
            fun _ _ _ _ => trivial)
          (ok_bytesEq32 ctx _ (ok_postQ ctx (ok_pairE ctx _ _
            (ok_b64Take48 ctx _ (ok_noOpE ctx _ (B := 0) rfl fun ρ3 hp _ => by
              rcases ρ3 with _ | ⟨_, _ | ⟨_, ρ⟩⟩
              obtain ⟨⟨_, hs⟩, _⟩ := hp
              exact ⟨trivial, hs⟩))
            (ok_scalarOp ctx (.bytesLit 32 [0#8]) rfl (.unit : Expr _ _ _) (Qa := fun _ _ => True)
              (Q := fun _ v => v.length ≤ 96) (ok_unitE ctx)
              fun _ _ _ _ => by simp [AtomicPureOp.eval]))
            (fun _ _ _ h => ⟨len_le_96_of_sat h.1, h.2⟩) le_rfl))
          fun _ _ _ _ _ _ => trivial)
        (ok_noOpE ctx _ (B := 0) rfl fun _ _ _ =>
          ⟨⟨trivial, by (split <;> simp only [exprFitsW]); split <;> trivial⟩, trivial⟩)
        fun _ _ _ _ _ _ => trivial) (by omega)

/-- `kemOnDeliverPostE sEmb` preserves `E0KemTrFit N` within `Bq + Bj + Br + Bt + e0KemDlB`. -/
theorem ok_kemOnDeliverPostPolyE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (L N : ℕ) (hL : L < 2 ^ 40)
    (qBE : Expr AOps Γ .bool) (jOptE : Expr AOps Γ (.opt .nat))
    (rrOptE : Expr AOps Γ (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))))
    (trE : Expr AOps Γ (kemTrackT ℓ Pt))
    {Bq Bj Br Bt : ℕ}
    (hq : CtxOK ctx P (.ret qBE) (fun _ _ => True) Bq)
    (hj : CtxOK ctx P (.ret jOptE) (fun _ _ => True) Bj)
    (hr : CtxOK ctx P (.ret rrOptE) (fun _ _ => True) Br)
    (ht : CtxOK ctx P (.ret trE) (fun _ t => E0KemTrFit ℓ w Pt N t) Bt) :
    CtxOK ctx P (.ret (kemOnDeliverPostE sEmb L qBE jOptE rrOptE trE))
      (fun _ t => E0KemTrFit ℓ w Pt N t) (Bq + Bj + Br + Bt + e0KemDlB) := by
  unfold kemOnDeliverPostE
  refine ok_letE ctx _ _ (ok_pairE ctx _ _ hq (ok_pairE ctx _ _ hj (ok_pairE ctx _ _ hr ht)))
    (Qu := fun _ t => E0KemTrFit ℓ w Pt N t) (Bb := 0 + 2 ^ 35) ?_ (by unfold e0KemDlB; omega)
  refine ok_caseOptE ctx _ _ _ (Pn := fun _ => True) (Qa := fun _ _ => True)
    (Q := fun _ t => E0KemTrFit ℓ w Pt N t) (Be := 0) (Bbody := 2 ^ 35)
    (ok_trivE ctx _ (B := 0) rfl fun _ _ _ => by split <;> trivial) ?_ ?_
  · exact ok_trivE ctx _ rfl fun ρ' hp _ => by
      rcases ρ' with _ | ⟨⟨q, jo, rr, tr⟩, ρ⟩
      obtain ⟨⟨_, _, _, _, hft⟩, _⟩ := hp
      exact hft
  · refine ok_monoB ctx (B := 0 + 2 ^ 35) ?_ le_rfl
    refine ok_caseSumE ctx _ _ _ (Qa := fun _ _ => True) (Qb := fun _ _ => True)
      (Q := fun _ t => E0KemTrFit ℓ w Pt N t) (Be := 0) (Bbody := 2 ^ 35)
      (ok_trivE ctx _ (B := 0) rfl fun _ _ _ => by split <;> trivial) ?_ ?_
    · exact ok_trivE ctx _ rfl fun ρ' hp _ => by
        rcases ρ' with _ | ⟨u, _ | ⟨r, _ | ⟨⟨q, jo, rr, tr⟩, ρ⟩⟩⟩
        obtain ⟨⟨⟨_, _, _, _, hft⟩, _⟩, _⟩ := hp
        exact hft
    · refine ok_monoB ctx (B := 0 + 2 ^ 35) ?_ le_rfl
      refine ok_caseOptE ctx _ _ _ (Pn := fun _ => True) (Qa := fun _ _ => True)
        (Q := fun _ t => E0KemTrFit ℓ w Pt N t) (Be := 0) (Bbody := 2 ^ 35)
        (ok_trivE ctx _ (B := 0) rfl fun _ _ _ => by split <;> trivial) ?_ ?_
      · exact ok_trivE ctx _ rfl fun ρ' hp _ => by
          rcases ρ' with _ | ⟨y, _ | ⟨r, _ | ⟨⟨q, jo, rr, tr⟩, ρ⟩⟩⟩
          obtain ⟨⟨⟨⟨_, _, _, _, hft⟩, _⟩, _⟩, _⟩ := hp
          exact hft
      · refine ok_monoB ctx (ok_stepKemFailDeliverPolyE ctx L N hL _ _ _
          (Bt := 0) (Bq := 0) (Bj := 0)
          (ok_trivE ctx _ (B := 0) rfl fun ρ' hp _ => by
            rcases ρ' with _ | ⟨j, _ | ⟨y, _ | ⟨r, _ | ⟨⟨q, jo, rr, tr⟩, ρ⟩⟩⟩⟩
            obtain ⟨⟨⟨⟨_, _, _, _, hft⟩, _⟩, _⟩, _⟩ := hp
            exact hft)
          (ok_trivE ctx _ (B := 0) rfl fun _ _ _ => trivial)
          (ok_trivE ctx _ (B := 0) rfl fun _ _ _ => trivial)) (by omega)

end SpkKemDl

/-! ## §4. Arm 2 Certificate: `spkLeakDlArm_cert` (`spkDlArmHaltedC`) -/

section DlArm

variable (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
  (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
  (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "ESig" => CryptoVerification.E2E.Costed.e2eSig ℓ
local notation "EOps" => CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "LE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam)

local macro "dl_cmax" : tactic => `(tactic| (
  simp only [exprConstMax, liftExpr, Expr.v0, Expr.v1, smRRecvE, e2eGsWin, e2eGsSt, e2eGsTrans,
    boolEq, posSender, otherE, e2eRecPos, pGet, recvResultRejE, recvResultAccE, e2eChallContainsE,
    e2eGsChall, posEq, posEpoch, posIdx, max_le_iff, Nat.zero_le, true_and, and_true]
  first | done | omega | (norm_num; done) | (norm_num at *; omega)))

/-- Inner budget of `spkDlArmC`: in-transit scan + coin + `receiveSpkAtomicC`. -/
abbrev spkLeakDlInB (n q : ℕ) : ℕ := e0IjScanB ℓ q + (6 + (360 * n + 16384 * ℓ + 9 * 2 ^ 36))

/-- Total per-call budget of `spkDlArmHaltedC`. -/
abbrev spkLeakDlB (n q : ℕ) : ℕ := q * e0FindStepB ℓ + spkLeakDlInB ℓ n q + e0KemDlB

/-- `spkLeakDlB ℓ n q ≤ spkSessXS ℓ q n` once `1 ≤ q`. -/
theorem spkLeakDlB_le_XS {n q : ℕ} (hq1 : 1 ≤ q) (hℓ : ℓ < 10 ^ 6) :
    spkLeakDlB ℓ n q ≤ spkSessXS ℓ q n := by
  have hs := e0IjScanB_le ℓ (q := q) hℓ
  have hf : q * e0FindStepB ℓ ≤ q * 2 ^ 38 :=
    Nat.mul_le_mul_left q (by simp only [e0FindStepB, e0Blob]; omega)
  calc spkLeakDlB ℓ n q
      ≤ q * 2 ^ 38 + (2 ^ 29 * q + (6 + (360 * n + 16384 * ℓ + 9 * 2 ^ 36))) + e0KemDlB :=
        Nat.add_le_add_right (Nat.add_le_add hf (Nat.add_le_add_right hs _)) _
    _ ≤ spkSessXS ℓ q n := by clear hf hs; unfold e0KemDlB spkSessXS; omega

private abbrev dlPreInT : Ty ESig :=
  .prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))

private abbrev dlPostInT : Ty ESig :=
  .prod (dlPreInT ℓ) (.prod posTy (drRecvOutT ℓ))

private abbrev dlQuadT : Ty ESig :=
  .prod CryptoVerification.E2E.Costed.GhostStT
    (.prod .nat (.prod .nat CryptoVerification.E2E.Costed.PlainT))

variable {ℓ w Pt C K Dh encPt encT decT lam} in
private theorem ok_dlPreE2EE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {n q e N : ℕ} (hq : q < 2 ^ 40) (hℓ : ℓ < 10 ^ 6) (hnW : Fits w (16 * w * (n + 2 ^ 20))) :
    CtxOK ctx
      (fun (ρ : Env [liftTy (Pt := Pt) (dlPreInT ℓ)]) =>
        E0GsFit ℓ Pt e N (envHd ρ).1 ∧ (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2).length ≤ n)
      (.ret (LE (dlPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)))
      (fun _ v => match v with
        | .inl x => E0RespFit ℓ Pt x.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) x.2
        | .inr y => GhostSnapTightW ℓ Pt e y.1 ∧ y.2.2.1 ≤ N ∧ y.2.2.2 ≤ N)
      (e0IjScanB ℓ q) := by
  have hw64 := ctx.hw64
  have hw192 := ctx.hw192
  dsimp only [dlPreE2EE, liftExpr]
  refine ok_monoB ctx (B := 0 + (e0IjScanB ℓ q + 0)) (ok_iteE ctx _ _ _
    (Bb := 0) (Bbody := e0IjScanB ℓ q + 0)
    (ok_noOpE ctx _ rfl fun _ _ _ =>
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by dl_cmax)) _, trivial⟩)
    (ok_monoB ctx (ok_noOpE ctx _ (B := 0) rfl fun ρ hP _ => by
      rcases ρ with _ | ⟨⟨g, p, c⟩, _⟩
      exact ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by dl_cmax)) _,
        fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
          (by intro _ h; cases h) (by intro _ h; cases h),
        hP.1.mono (Nat.le_succ e) (Nat.le_add_right N e0Grow)⟩) (Nat.zero_le _))
    (ok_caseOptE ctx _ _ _ (Pn := fun _ => True)
      (Qa := fun _ (r : (liftTy (Pt := Pt) (e2eRecTy ℓ)).denote) => E0RecFit ℓ Pt N r)
      (Be := e0IjScanB ℓ q) (Bbody := 0) ?_ ?_ ?_)) (by omega)
  · refine ok_pureE ctx _ rfl rfl fun ρ hP _ => ?_
    rcases ρ with _ | ⟨⟨g, p, c⟩, ρ0⟩
    obtain ⟨⟨_, _, _, _, _, _, _, _, hTrans, _⟩, hcl⟩ := hP
    have hs := fw_inTransitScan ctx hq hℓ hnW (Bg := 0) (Bp := 0) (Bc := 0)
      (Γ := [dlPreInT ℓ]) (.fst .v0) (otherE (.fst (.snd .v0))) (.snd (.snd .v0))
      (.cons (g, p, c) ρ0)
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by dl_cmax)) _,
        exprWork_le_zero_of_noOp _ _ rfl _⟩
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by dl_cmax)) _,
        exprWork_le_zero_of_noOp _ _ rfl _⟩
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by dl_cmax)) _,
        exprWork_le_zero_of_noOp _ _ rfl _⟩
      (fun r hr => (hTrans r hr).2.2.2) hcl
    refine ⟨hs.1, hs.2.trans (by omega), ?_⟩
    split
    · trivial
    · rename_i r hr
      exact hTrans r (e0_inTransit_mem q (Γ := [dlPreInT ℓ])
        (.fst .v0) (otherE (.fst (.snd .v0))) (.snd (.snd .v0)) (.cons (g, p, c) ρ0) r hr)
  · exact ok_noOpE ctx _ rfl fun ρ hP _ => by
      rcases ρ with _ | ⟨⟨g, p, c⟩, _⟩
      exact ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by dl_cmax)) _,
        fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
          (by intro _ h; cases h) (by intro _ h; cases h),
        hP.1.1.mono (Nat.le_succ e) (Nat.le_add_right N e0Grow)⟩
  · exact ok_noOpE ctx _ rfl fun ρ' hP _ => by
      rcases ρ' with _ | ⟨r, _ | ⟨⟨g, p, c⟩, _⟩⟩
      refine ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by dl_cmax)) _, ?_, hP.2.1, hP.2.2.1⟩
      cases p
      · exact hP.1.1.1
      · exact hP.1.1.2.1

variable {ℓ w Pt C K Dh encPt encT decT lam} in
private theorem ok_dlPostE2EE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {q e N : ℕ} (hq : q < 2 ^ 40) :
    CtxOK ctx
      (fun (ρ : Env [liftTy (Pt := Pt) (dlPostInT ℓ)]) =>
        E0GsFit ℓ Pt e N (envHd ρ).1.1 ∧ (envHd ρ).2.1.2.1 ≤ N ∧ (envHd ρ).2.1.2.2 ≤ N ∧
        ∀ v, (envHd ρ).2.2 = some v →
          GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
      (.ret (LE (dlPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)))
      (fun _ z => E0RespFit ℓ Pt z.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) z.2) 0 := by
  have hw64 := ctx.hw64
  have hw192 := ctx.hw192
  have hEq : LE (dlPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q) =
      .caseOpt (LE (.snd (.snd .v0) : Expr EOps [dlPostInT ℓ] _))
        (LE (.pair (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
            (.some recvResultRejE)) (.fst (.fst .v0)) : Expr EOps [dlPostInT ℓ] _))
        (.pair
          (LE (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
            (.some (recvResultAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
              (.ite (e2eChallContainsE q (.fst (.fst .v1)) (.fst (.snd .v1))) .none
                (.some (.snd (.snd (.snd .v0)))))))
            : Expr EOps [dlQuadT ℓ, dlPostInT ℓ] _))
          (LE (e2eAcceptE q (.fst (.fst .v1)) (.fst (.snd (.fst .v1))) (.fst .v0)
            (.fst (.snd .v1)) : Expr EOps [dlQuadT ℓ, dlPostInT ℓ] _))) := rfl
  rw [hEq]
  refine ok_monoB ctx (B := 0 + 0) (ok_caseOptE ctx _ _ _ (Pn := fun _ => True)
    (Qa := fun _ (v : (liftTy (Pt := Pt) (dlQuadT ℓ)).denote) =>
      GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
    (Be := 0) (Bbody := 0) ?_ ?_ ?_) le_rfl
  · refine ok_trivE ctx _ rfl fun ρ hP _ => ?_
    rcases ρ with _ | ⟨u, ρ0⟩
    have hv : (LE (.snd (.snd .v0) : Expr EOps [dlPostInT ℓ] _)).eval (.cons u ρ0) = u.2.2 := by
      simp only [liftExpr, Expr.v0,
        Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval,
        env_get_zero]
    rw [hv]
    cases ho : u.2.2 with
    | none => trivial
    | some v => exact hP.2.2.2 v ho
  · refine ok_noOpE ctx _ rfl fun ρ hP _ => ?_
    rcases ρ with _ | ⟨⟨⟨g, p, c⟩, rPos, out⟩, _⟩
    exact ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by dl_cmax)) _,
      fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
        (by intro _ h; cases h) (by intro _ h; cases h),
      hP.1.1.mono (Nat.le_succ e) (Nat.le_add_right N e0Grow)⟩
  · refine ok_noOpE ctx _ rfl fun ρ' hP hρ' => ?_
    rcases ρ' with _ | ⟨v, _ | ⟨u, ρ0⟩⟩
    obtain ⟨⟨hG, hpe, hpi, -⟩, hv⟩ := hP
    have hfr := exprFitsW_of_shapeOK (w := w) (aEnc ℓ Pt)
      (LE (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
        (.some (recvResultAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
          (.ite (e2eChallContainsE q (.fst (.fst .v1)) (.fst (.snd .v1))) .none
            (.some (.snd (.snd (.snd .v0)))))))
        : Expr EOps [dlQuadT ℓ, dlPostInT ℓ] _))
      rfl (fits_le40 hw64 (by dl_cmax)) (.cons v (.cons u ρ0))
    have hacc := fw_e2eAcceptE ctx (Γ := [dlQuadT ℓ, dlPostInT ℓ]) q (by omega)
      (.fst (.fst .v1)) (.fst (.snd (.fst .v1))) (.fst .v0) (.fst (.snd .v1))
      (.cons v (.cons u ρ0))
      (exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by dl_cmax)) _)
      (exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by dl_cmax)) _)
      (exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by dl_cmax)) _)
      (exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by dl_cmax)) _)
      (e := e) (e' := e + 1) (N := N) (Nat.le_succ e) hG hv.1 hpe
      (hpi.trans (Nat.le_add_right _ _))
    exact ⟨⟨hfr, hacc.1⟩,
      fun t => smRBits_length_le_spkSessRespCap hw192 t _
        (exprFitsW_val w (aEnc ℓ Pt) _ _ hρ' hfr)
        (by intro _ h; cases h) (by intro _ h; cases h),
      hacc.2.mono le_rfl (Nat.le_add_right N e0Grow)⟩

/-- Closed 1-variable `SessOK` certificate for `spkDlArmC`. -/
theorem ok_spkDlArmC {n q e N : ℕ} (he1 : 1 ≤ e) (hN : N < 2 ^ 40) (he : e ≤ N)
    (hq : q < 2 ^ 40) (hℓ : ℓ < 10 ^ 6) (hnW : Fits w (16 * w * (n + 2 ^ 20))) :
    CtxOK (spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun (ρ : Env [.prod BV256 (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32)))]) =>
        E0GsFit ℓ Pt e N (envHd ρ).2.1 ∧ (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2.2).length ≤ n)
      (spkDlArmC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q)
      (fun _ (y : (Ty.prod (smRATy ℓ Pt) (.prod BV256 (liftTy (Pt := Pt) (e2eGsTy ℓ)))).denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2.2)
      (spkLeakDlInB ℓ n q) := by
  let ctx := spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hw64 := ctx.hw64
  have hepFit1 : Fits w (e + 1) := fits_le40 hw64 (by omega)
  have hep144 : e + 1 ≤ 2 ^ 144 := by
    have : (2 : ℕ) ^ 40 ≤ 2 ^ 144 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    omega
  have hWFit : Fits w (16 * w * (n + 64)) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hnW
  dsimp only [spkDlArmC, atomicDraw256]
  let dlSumL : Ty (atomicSig ℓ Pt) :=
    .prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))
  let dlSumR : Ty (atomicSig ℓ Pt) :=
    .prod GhostStT (liftTy (Pt := Pt) posTy)
  let dlOutT : Ty (atomicSig ℓ Pt) :=
    .prod (smRATy ℓ Pt) (.prod BV256 (liftTy (Pt := Pt) (e2eGsTy ℓ)))
  refine ok_caseSum ctx (a := dlSumL) (b := dlSumR) (t := dlOutT) _ _ _
    (Qa := fun _ (x : dlSumL.denote) => E0RespFit ℓ Pt x.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) x.2)
    (Qb := fun _ (y : dlSumR.denote) => GhostSnapTightW ℓ Pt e y.1 ∧ y.2.2.1 ≤ N ∧ y.2.2.2 ≤ N)
    (Be := e0IjScanB ℓ q) (Bbody := 6 + (360 * n + 16384 * ℓ + 9 * 2 ^ 36))
    ?_ ?_ ?_ (by simp only [spkLeakDlInB]; omega)
  · refine ok_letE ctx
      (Γ := [.prod BV256 (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32)))])
      (a := liftTy (Pt := Pt) (dlPreInT ℓ)) (u := .sum dlSumL dlSumR)
      (P := fun ρ => E0GsFit ℓ Pt e N (envHd ρ).2.1 ∧
        (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2.2).length ≤ n)
      (.snd .v0) (wk1Expr (LE (dlPreE2EE q)))
      (Qa := fun _ (u : (liftTy (Pt := Pt) (dlPreInT ℓ)).denote) =>
        E0GsFit ℓ Pt e N u.1 ∧ (aEnc ℓ Pt (.bytes 32) u.2.2).length ≤ n)
      (Ba := 0) (Bb := e0IjScanB ℓ q) (B := e0IjScanB ℓ q)
      (ok_trivE ctx (.snd .v0) rfl fun ρ hP _ => by rcases ρ with _ | ⟨_, _⟩; exact hP)
      (ctx.ok_wk1Comp (a := liftTy (Pt := Pt) (dlPreInT ℓ))
        (.ret (LE (dlPreE2EE q)))
        (P := fun u => E0GsFit ℓ Pt e N u.1 ∧ (aEnc ℓ Pt (.bytes 32) u.2.2).length ≤ n)
        (Q := fun _ v => match v with
          | .inl x => E0RespFit ℓ Pt x.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) x.2
          | .inr y => GhostSnapTightW ℓ Pt e y.1 ∧ y.2.2.1 ≤ N ∧ y.2.2.2 ≤ N)
        (SessOK.conseq (ok_dlPreE2EE ctx hq hℓ hnW)
          (fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp) (fun _ _ _ hy => hy) le_rfl)
        (fun _ hp => hp.2) (fun _ v _ hy => by rcases v with _ | _ <;> exact hy))
      (by omega)
  · exact ok_monoB ctx (ok_trivE ctx _ (B := 0) rfl fun ρ' hP _ => by
      rcases ρ' with _ | ⟨x, _ | ⟨_, _⟩⟩
      exact hP.2) (Nat.zero_le _)
  · refine ok_bind ctx (Qa := fun _ _ => True) (Bc := 6)
      (Bk := 0 + 0 + 0 + 0 + 360 * n + 16384 * ℓ + 9 * 2 ^ 36) ctx.ok_draw256 ?_ (by omega)
    refine ok_bind ctx
      (Qa := fun _ (out : (liftTy (Pt := Pt) (drRecvOutT ℓ)).denote) =>
        ∀ v, out = some v →
          GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
      (Bc := 0 + 0 + 0 + 0 + 360 * n + 16384 * ℓ + 9 * 2 ^ 36) (Bk := 0)
      (ok_receiveSpkAtomicC hLaw hWin hPt768 hCapFit he1 hepFit1 hep144 hWFit
        (.fst .v2) (.fst .v1) (.snd (.snd (.snd .v2))) .v0
        (Bs := 0) (Bg := 0) (Bc := 0) (Brc := 0)
        (ok_trivE ctx _ rfl fun _ _ _ => trivial)
        (ok_trivE ctx _ rfl fun ρ hP _ => by
          rcases ρ with _ | ⟨_, _ | ⟨y, _⟩⟩
          exact hP.1.2.1)
        (ok_trivE ctx _ rfl fun ρ hP _ => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩
          exact hP.1.1.2)
        (ok_trivE ctx _ rfl fun _ _ _ => trivial))
      ?_ (by omega)
    refine ok_letE ctx (a := liftTy (Pt := Pt) (dlPostInT ℓ)) (u := dlOutT) _ _
      (Qa := fun _ (u : (liftTy (Pt := Pt) (dlPostInT ℓ)).denote) =>
        E0GsFit ℓ Pt e N u.1.1 ∧ u.2.1.2.1 ≤ N ∧ u.2.1.2.2 ≤ N ∧
        ∀ v, u.2.2 = some v →
          GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
      (Qu := fun _ (y : dlOutT.denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2.2)
      (Ba := 0) (Bb := 0) (B := 0)
      (ok_trivE ctx _ rfl fun ρ hP _ => by
        rcases ρ with _ | ⟨out, _ | ⟨_, _ | ⟨y, _ | ⟨v0, _⟩⟩⟩⟩
        exact ⟨hP.1.1.1.1, hP.1.1.2.2.1, hP.1.1.2.2.2, hP.2⟩)
      ?_ le_rfl
    refine ok_letE ctx (a := dlSumL) (u := dlOutT) _ _
      (Qa := fun _ (z : dlSumL.denote) =>
        E0RespFit ℓ Pt z.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) z.2)
      (Qu := fun _ (y : dlOutT.denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2.2)
      (Ba := 0) (Bb := 0) (B := 0)
      (ctx.ok_wk1Comp (a := liftTy (Pt := Pt) (dlPostInT ℓ))
        (.ret (LE (dlPostE2EE q)))
        (P := fun u => E0GsFit ℓ Pt e N u.1.1 ∧ u.2.1.2.1 ≤ N ∧ u.2.1.2.2 ≤ N ∧
          ∀ v, u.2.2 = some v →
            GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
        (Q := fun _ z => E0RespFit ℓ Pt z.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) z.2)
        (SessOK.conseq (ok_dlPostE2EE ctx hq)
          (fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp) (fun _ _ _ hy => hy) le_rfl)
        (fun _ hp => hp.2) (fun _ _ _ hy => hy))
      (ok_trivE ctx _ rfl fun ρ' hP _ => by
        rcases ρ' with _ | ⟨z, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩
        exact hP.2)
      le_rfl

/-- **Arm 2 certificate** (`spkDlArmHaltedC`) for `#27` at budget `spkLeakDlB ℓ n q`. -/
theorem spkLeakDlArm_cert {n q : ℕ} (hq : q < 2 ^ 40) (hℓ : ℓ < 10 ^ 6)
    (hnW : Fits w (16 * w * (n + 2 ^ 20))) :
    SpkLeakDlArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q
      (spkLeakDlB ℓ n q) := by
  intro e N he1 hN he
  let ctx := spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hw64 := ctx.hw64
  dsimp only [spkDlArmHaltedC]
  refine ok_bind ctx
    (Qa := fun _ (j : Option ℕ) => ∀ i, j = some i → i < q)
    (Bc := 0 + (0 + 0) + q * e0FindStepB ℓ) (Bk := spkLeakDlInB ℓ n q + e0KemDlB) ?_ ?_
    (by simp only [spkLeakDlB]; omega)
  · refine ok_pureE ctx _ rfl rfl fun ρ hp _ => ?_
    rcases ρ with _ | ⟨v, ρ0⟩
    exact fw_spkFindRevHonestWiresIdxE ctx (q := q) (n := n) hq hℓ hnW
      (Bl := 0) (Bq := 0) (Bw := 0)
      (.snd (.snd (.fst .v0))) (.fst (.snd .v0)) (.snd (.snd .v0)) (.cons v ρ0)
      ⟨exprFitsW_of_trivFits hw64 _ _ rfl _, exprWork_le_zero_of_noOp _ _ rfl _,
        e0TrackFit_blob hp.1.2⟩
      ⟨exprFitsW_of_trivFits hw64 _ _ rfl _, exprWork_le_zero_of_noOp _ _ rfl _⟩
      ⟨exprFitsW_of_trivFits hw64 _ _ rfl _, exprWork_le_zero_of_noOp _ _ rfl _, hp.2⟩
  refine ok_bind ctx
    (Qa := fun _ (u : (Ty.prod BV256 (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ))
      (.prod .bool (B 32)))).denote) =>
      E0GsFit ℓ Pt e N u.2.1 ∧ (aEnc ℓ Pt (.bytes 32) u.2.2.2).length ≤ n)
    (Bc := 0) (Bk := spkLeakDlInB ℓ n q + e0KemDlB)
    (ok_trivE ctx _ rfl fun ρ hp _ => by
      rcases ρ with _ | ⟨_, _ | ⟨v, _⟩⟩
      exact ⟨hp.1.1.1, hp.1.2⟩)
    ?_ (by omega)
  refine ok_bind ctx
    (Qa := fun _ (y : (Ty.prod (smRATy ℓ Pt) (.prod BV256
      (liftTy (Pt := Pt) (e2eGsTy ℓ)))).denote) =>
      E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2.2)
    (Bc := spkLeakDlInB ℓ n q) (Bk := e0KemDlB)
    (ctx.ok_wk1Comp
      (a := .prod BV256 (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32))))
      (spkDlArmC C K Dh encPt encT decT lam q)
      (P := fun u => E0GsFit ℓ Pt e N u.2.1 ∧ (aEnc ℓ Pt (.bytes 32) u.2.2.2).length ≤ n)
      (Q := fun _ y => E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2.2)
      (SessOK.conseq (ok_spkDlArmC ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
          he1 hN he hq hℓ hnW)
        (fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp) (fun _ _ _ hy => hy) le_rfl)
      (fun _ hp => hp.2) (fun _ _ _ hy => hy))
    ?_ le_rfl
  refine ok_postQ (B' := e0KemDlB) ctx
    (ok_pairE ctx _ _
      (ok_trivE ctx _ (B := 0) (Q := fun _ x => E0RespFit ℓ Pt x) rfl fun ρ hp _ => by
        rcases ρ with _ | ⟨y, _⟩; exact hp.2.1)
      (ok_pairE ctx _ _
        (ok_trivE ctx _ (B := 0)
          (Q := fun _ (x : (Ty.prod BV256 (liftTy (Pt := Pt) (e2eGsTy ℓ))).denote) =>
            E0GsFit ℓ Pt (e + 1) (N + e0Grow) x.2)
          rfl fun ρ hp _ => by rcases ρ with _ | ⟨y, _⟩; exact hp.2.2)
        (ok_pairE ctx _ _
          (ok_kemOnDeliverPostPolyE ctx q N hq _ _ _ _ (Bq := 0) (Bj := 0) (Br := 0) (Bt := 0)
            (ok_trivE ctx _ (B := 0) rfl fun _ _ _ => trivial)
            (ok_trivE ctx _ (B := 0) rfl fun _ _ _ => trivial)
            (ok_trivE ctx _ (B := 0) rfl fun _ _ _ => trivial)
            (ok_trivE ctx _ (B := 0) rfl fun ρ hp _ => by
              rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨v, _⟩⟩⟩⟩
              exact e0KemTrFit_of_trackFit hp.1.1.1.1.2))
          (ok_trivE ctx _ (B := 0)
            (Q := fun _ ws => ∃ tr : (kemSessionTrackT ℓ Pt).denote,
              SpkEpoch0SimReach.E0TrackFit ℓ Pt w N tr ∧ ws = tr.2) rfl
            fun ρ hp _ => by
              rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨v, _⟩⟩⟩⟩
              exact ⟨_, hp.1.1.1.1.2, rfl⟩))))
    (fun _ out _ ⟨hr, hg, hk, tr, htr, hws⟩ =>
      ⟨hr, hg, (e0TrackFit_post htr hk hws).mono (Nat.le_add_right N e0Grow)⟩)
    (by omega)

end DlArm

/-! ## §5. Arm 3 Certificate: `spkLeakIjArm_cert` (`spkIjArmC`) -/

section IjArm

variable (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
  (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
  (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "ESig" => CryptoVerification.E2E.Costed.e2eSig ℓ
local notation "EOps" => CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "LE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam)

local macro "ij_cmax" : tactic => `(tactic| (
  simp only [ijConstMax, liftExpr, Expr.v0, Expr.v1, smRRecvE, recvResultRejE, recvResultAccE,
    e2eGsWin, e2eGsSt, e2eGsSetWin, e2eGsMk, e2eGsB, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
    e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, e2eCompContainsE, e2eRecPos,
    posEq, posEpoch, pGet, orE, otherE, boolEq, posSender, posIdx, max_le_iff, Nat.zero_le,
    true_and, and_true]
  first | done | omega | (norm_num; done) | (norm_num at *; omega)))

/-- Total per-call budget of `spkIjArmC`: `e0IjRefuseB ℓ n q` + coin + `receiveSpkAtomicC`. -/
abbrev spkLeakIjB (n q : ℕ) : ℕ :=
  e0IjRefuseB ℓ n q + (6 + (360 * n + 16384 * ℓ + 9 * 2 ^ 36))

/-- `spkLeakIjB ℓ n q ≤ spkSessXS ℓ q n` once `1 ≤ q`. -/
theorem spkLeakIjB_le_XS {n q : ℕ} (hq1 : 1 ≤ q) (hℓ : ℓ < 10 ^ 6) :
    spkLeakIjB ℓ n q ≤ spkSessXS ℓ q n := by
  have hs := e0IjScanB_le ℓ (q := q) hℓ
  show e0IjScanB ℓ q + (97 * n + 2 ^ 21) + (6 + (360 * n + 16384 * ℓ + 9 * 2 ^ 36)) ≤
    640 * n + 2 ^ 17 * ℓ + 2 ^ 39 * (q + 1)
  generalize e0IjScanB ℓ q = S at hs ⊢
  omega

private abbrev ijPreInT : Ty ESig :=
  .prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))

private abbrev ijPostInT : Ty ESig :=
  .prod (ijPreInT ℓ) (drRecvOutT ℓ)

private abbrev ijQuadT : Ty ESig :=
  .prod CryptoVerification.E2E.Costed.GhostStT
    (.prod .nat (.prod .nat CryptoVerification.E2E.Costed.PlainT))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
variable {ℓ Pt} in
private theorem e0GsFit_setWin {e N : ℕ} {g g' : (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote}
    (h1 : g'.1 = g.1) (h2 : g'.2.2.2 = g.2.2.2) (h : E0GsFit ℓ Pt e N g) :
    E0GsFit ℓ Pt e N g' := by
  unfold E0GsFit at h ⊢
  rw [h1, h2]
  exact h

omit [BitCodec Pt] [SampleableType Pt] in
variable {ℓ Pt C K Dh encPt encT decT lam} in
private theorem setWin_rest {Γ : List (Ty ESig)}
    (s : Expr EOps Γ (e2eGsTy ℓ)) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    ((LE (e2eGsSetWin s (.bool true))).eval ρ).1 = ((LE s).eval ρ).1 ∧
    ((LE (e2eGsSetWin s (.bool true))).eval ρ).2.2.2 = ((LE s).eval ρ).2.2.2 :=
  ⟨rfl, rfl⟩

variable {ℓ w Pt C K Dh encPt encT decT lam} in
private theorem ok_ijPreE2EE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {n q e N : ℕ} (hN : N < 2 ^ 40) (hq : q < 2 ^ 40) (hℓ : ℓ < 10 ^ 6)
    (hnW : Fits w (16 * w * (n + 2 ^ 20))) :
    CtxOK ctx
      (fun (ρ : Env [liftTy (Pt := Pt) (ijPreInT ℓ)]) =>
        E0GsFit ℓ Pt e N (envHd ρ).1 ∧ (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2).length ≤ n)
      (.ret (LE (ijPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1))))
      (fun _ v => match v with
        | .inl x => E0RespFit ℓ Pt x.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) x.2
        | .inr stP => GhostSnapTightW ℓ Pt e stP)
      (e0IjRefuseB ℓ n q) := by
  have hw64 := ctx.hw64
  have hw192 := ctx.hw192
  have hEq : LE (ijPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1)) =
      .ite
        (LE (SpkEpoch0InjRefuse.e0IjRefuseCondE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
          (encT := encT) (decT := decT) q (2 + 1) []))
        (LE (.inl (.pair (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT) .none)
          (.fst .v0)) : Expr EOps [ijPreInT ℓ] _))
        (LE (.inr (pGet (e2eGsSt (.fst .v0)) (.fst (.snd .v0))) : Expr EOps [ijPreInT ℓ] _)) := rfl
  rw [hEq]
  refine ok_monoB ctx (B := e0IjRefuseB ℓ n q + 0) (ok_iteE ctx _ _ _
    (Bb := e0IjRefuseB ℓ n q) (Bbody := 0)
    (e0IjRefuse_ok ctx (n := n) (q := q) (Δ := 2 + 1) (e := e) (N := N) (Γ := [])
      hq hℓ hnW hN (by norm_num) fun _ h => h)
    (ok_noOpE ctx _ rfl fun ρ hP _ => by
      rcases ρ with _ | ⟨⟨g, p, c⟩, _⟩
      exact ⟨ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by ij_cmax)) _,
        fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
          (by intro _ h; cases h) (by intro _ h; cases h),
        hP.1.mono (Nat.le_succ e) (Nat.le_add_right N e0Grow)⟩)
    (ok_noOpE ctx _ rfl fun ρ hP _ => by
      rcases ρ with _ | ⟨⟨g, p, c⟩, _⟩
      refine ⟨ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by ij_cmax)) _, ?_⟩
      cases p
      · exact hP.1.1
      · exact hP.1.2.1))
    (by omega)

variable {ℓ w Pt C K Dh encPt encT decT lam} in
private theorem ok_ijPostE2EE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {q qep e N : ℕ} (hN : N < 2 ^ 40) (he : e ≤ N) (hq : q < 2 ^ 39) (hqep : qep < 2 ^ 39) :
    CtxOK ctx
      (fun (ρ : Env [liftTy (Pt := Pt) (ijPostInT ℓ)]) =>
        E0GsFit ℓ Pt e N (envHd ρ).1.1 ∧
        ∀ v, (envHd ρ).2 = some v →
          GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
      (.ret (LE (ijPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)
        q (2 + 1) qep)))
      (fun _ z => E0RespFit ℓ Pt z.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) z.2) 0 := by
  have hw64 := ctx.hw64
  have hw192 := ctx.hw192
  have hEq : LE (ijPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)
        q (2 + 1) qep) =
      .caseOpt (LE (.snd .v0 : Expr EOps [ijPostInT ℓ] _))
        (LE (.pair (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
            (.some recvResultRejE)) (.fst (.fst .v0)) : Expr EOps [ijPostInT ℓ] _))
        (.ite
          (LE (.lt (.nat (qep + 1)) (.fst (.snd .v0)) : Expr EOps [ijQuadT ℓ, ijPostInT ℓ] _))
          (LE (.pair (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
              (.some recvResultRejE)) (.fst (.fst .v1)) : Expr EOps [ijQuadT ℓ, ijPostInT ℓ] _))
          (.ite
            (LE (e2eTrivialE q (2 + 1) (.fst (.fst .v1))
              (.pair (otherE (.fst (.snd (.fst .v1))))
                (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
              : Expr EOps [ijQuadT ℓ, ijPostInT ℓ] _))
            (.pair
              (LE (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
                (.some (recvResultAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
                  (.some (.snd (.snd (.snd .v0))))))
                : Expr EOps [ijQuadT ℓ, ijPostInT ℓ] _))
              (LE (e2eAcceptE q (.fst (.fst .v1)) (.fst (.snd (.fst .v1))) (.fst .v0)
                (.pair (otherE (.fst (.snd (.fst .v1))))
                  (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
                : Expr EOps [ijQuadT ℓ, ijPostInT ℓ] _)))
            (LE (.pair (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
                (.some recvResultRejE))
              (e2eGsSetWin (.fst (.fst .v1)) (.bool true))
              : Expr EOps [ijQuadT ℓ, ijPostInT ℓ] _)))) := rfl
  rw [hEq]
  refine ok_monoB ctx (B := 0 + 0) (ok_caseOptE ctx _ _ _ (Pn := fun _ => True)
    (Qa := fun _ (v : (liftTy (Pt := Pt) (ijQuadT ℓ)).denote) =>
      GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
    (Be := 0) (Bbody := 0) ?_ ?_ ?_) le_rfl
  · refine ok_trivE ctx _ rfl fun ρ hP _ => ?_
    rcases ρ with _ | ⟨u, ρ0⟩
    have hv : (LE (.snd .v0 : Expr EOps [ijPostInT ℓ] _)).eval (.cons u ρ0) = u.2 := by
      simp only [liftExpr, Expr.v0,
        Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval,
        env_get_zero]
    rw [hv]
    cases ho : u.2 with
    | none => trivial
    | some v => exact hP.2 v ho
  · refine ok_noOpE ctx _ rfl fun ρ hP _ => ?_
    rcases ρ with _ | ⟨⟨⟨g, p, c⟩, out⟩, _⟩
    exact ⟨ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by ij_cmax)) _,
      fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
        (by intro _ h; cases h) (by intro _ h; cases h),
      hP.1.1.mono (Nat.le_succ e) (Nat.le_add_right N e0Grow)⟩
  · refine ok_monoB ctx (B := 0 + 0) (ok_iteE ctx _ _ _
      (Bb := 0) (Bbody := 0)
      (ok_noOpE ctx _ rfl fun _ _ _ =>
        ⟨ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by ij_cmax)) _, trivial⟩)
      (ok_noOpE ctx _ rfl fun ρ' hP _ => by
        rcases ρ' with _ | ⟨_, _ | ⟨⟨⟨g, p, c⟩, out⟩, _⟩⟩
        exact ⟨ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by ij_cmax)) _,
          fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
            (by intro _ h; cases h) (by intro _ h; cases h),
          hP.1.1.mono (Nat.le_succ e) (Nat.le_add_right N e0Grow)⟩)
      (ok_monoB ctx (B := 0 + 0) (ok_iteE ctx _ _ _
        (Bb := 0) (Bbody := 0) ?_ ?_ ?_) le_rfl)) le_rfl
    · refine ok_noOpE ctx _ rfl fun ρ' hP _ => ⟨?_, trivial⟩
      rcases ρ' with _ | ⟨v, _ | ⟨u, ρ0⟩⟩
      exact fw_e2eTrivialA (Γ := [ijQuadT ℓ, ijPostInT ℓ]) hw64 q (2 + 1) (by omega)
        (by norm_num) (.fst (.fst .v1))
        (.pair (otherE (.fst (.snd (.fst .v1)))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
        (.cons v (.cons u ρ0)) trivial
        (ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by ij_cmax)) _)
        (fun t ht => (hP.1.1.2.2.2.2.2.2.1 t ht).trans (Nat.le_of_lt hN))
    · refine ok_noOpE ctx _ rfl fun ρ' hP hEnv => ?_
      rcases ρ' with _ | ⟨⟨st', t', i', m'⟩, _ | ⟨u, ρ0⟩⟩
      have hG1 : E0GsFit ℓ Pt e (N + 1) u.1.1 := hP.1.1.mono le_rfl (by omega)
      have hAcc := fw_e2eAcceptE ctx (Γ := [ijQuadT ℓ, ijPostInT ℓ]) q (by omega)
        (.fst (.fst .v1)) (.fst (.snd (.fst .v1))) (.fst .v0)
        (.pair (otherE (.fst (.snd (.fst .v1)))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
        (.cons (st', t', i', m') (.cons u ρ0)) trivial trivial trivial
        (ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by ij_cmax)) _) (Nat.le_succ e) hG1 hP.2.1
        (hP.2.2.1.trans (Nat.add_le_add_right he 1))
        (hP.2.2.2.trans (Nat.le_add_left _ _))
      refine ⟨⟨ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by ij_cmax)) _, hAcc.1⟩, ?_, ?_⟩
      · intro t
        exact smRBits_length_le_spkSessRespCap hw192 t _
          ⟨trivial, ⟨hEnv.1.2.1, hEnv.1.2.2.1, hEnv.1.2.2.2⟩, trivial⟩
          (by intro _ h; cases h) (by intro _ h; cases h)
      · exact hAcc.2.mono le_rfl (by simp only [e0Grow]; omega)
    · refine ok_noOpE ctx _ rfl fun ρ' hP _ =>
        ⟨ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by ij_cmax)) _, ?_⟩
      rcases ρ' with _ | ⟨v, _ | ⟨u, ρ0⟩⟩
      have hG' : E0GsFit ℓ Pt (e + 1) (N + e0Grow) u.1.1 :=
        hP.1.1.mono (Nat.le_succ e) (Nat.le_add_right N e0Grow)
      rw [eval_liftExpr_pair]
      have hW := setWin_rest (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (Γ := [ijQuadT ℓ, ijPostInT ℓ])
        (.fst (.fst .v1)) (.cons v (.cons u ρ0))
      exact ⟨fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
          (by intro _ h; cases h) (by intro _ h; cases h),
        e0GsFit_setWin hW.1 hW.2 hG'⟩

/-- **Arm 3 certificate** (`spkIjArmC`) for `#27` at budget `spkLeakIjB ℓ n q`. -/
theorem spkLeakIjArm_cert {n q qep : ℕ} (hq : q < 2 ^ 39) (hqep : qep < 2 ^ 39) (hℓ : ℓ < 10 ^ 6)
    (hnW : Fits w (16 * w * (n + 2 ^ 20))) :
    SpkLeakIjArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q qep
      (spkLeakIjB ℓ n q) := by
  intro e N he1 hN he
  let ctx := spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hw64 := ctx.hw64
  have hepFit1 : Fits w (e + 1) := fits_le40 hw64 (by omega)
  have hep144 : e + 1 ≤ 2 ^ 144 := by
    have : (2 : ℕ) ^ 40 ≤ 2 ^ 144 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    omega
  have hWFit : Fits w (16 * w * (n + 64)) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hnW
  dsimp only [spkIjArmC, atomicDraw256]
  let ijSumL : Ty (atomicSig ℓ Pt) :=
    .prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))
  let ijOutT : Ty (atomicSig ℓ Pt) :=
    .prod (smRATy ℓ Pt) (.prod BV256 (liftTy (Pt := Pt) (e2eGsTy ℓ)))
  refine ok_caseSum ctx (a := ijSumL) (b := GhostStT) (t := ijOutT) _ _ _
    (Qa := fun _ (x : ijSumL.denote) => E0RespFit ℓ Pt x.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) x.2)
    (Qb := fun _ (stP : GhostStT.denote) => GhostSnapTightW ℓ Pt e stP)
    (Be := e0IjRefuseB ℓ n q) (Bbody := 6 + (360 * n + 16384 * ℓ + 9 * 2 ^ 36))
    ?_ ?_ ?_ (by simp only [spkLeakIjB]; omega)
  · refine ok_letE ctx
      (Γ := [.prod BV256 (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32)))])
      (a := liftTy (Pt := Pt) (ijPreInT ℓ)) (u := .sum ijSumL GhostStT)
      (P := fun ρ => E0GsFit ℓ Pt e N (envHd ρ).2.1 ∧
        (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2.2).length ≤ n)
      (.snd .v0) (wk1Expr (LE (ijPreE2EE q (2 + 1))))
      (Qa := fun _ (u : (liftTy (Pt := Pt) (ijPreInT ℓ)).denote) =>
        E0GsFit ℓ Pt e N u.1 ∧ (aEnc ℓ Pt (.bytes 32) u.2.2).length ≤ n)
      (Ba := 0) (Bb := e0IjRefuseB ℓ n q) (B := e0IjRefuseB ℓ n q)
      (ok_trivE ctx (.snd .v0) rfl fun ρ hP _ => by rcases ρ with _ | ⟨_, _⟩; exact hP)
      (ctx.ok_wk1Comp (a := liftTy (Pt := Pt) (ijPreInT ℓ))
        (.ret (LE (ijPreE2EE q (2 + 1))))
        (P := fun u => E0GsFit ℓ Pt e N u.1 ∧ (aEnc ℓ Pt (.bytes 32) u.2.2).length ≤ n)
        (Q := fun _ v => match v with
          | .inl x => E0RespFit ℓ Pt x.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) x.2
          | .inr stP => GhostSnapTightW ℓ Pt e stP)
        (SessOK.conseq (ok_ijPreE2EE ctx hN (by omega) hℓ hnW)
          (fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp) (fun _ _ _ hy => hy) le_rfl)
        (fun _ hp => hp.2) (fun _ v _ hy => by rcases v with _ | _ <;> exact hy))
      (by omega)
  · exact ok_monoB ctx (ok_trivE ctx _ (B := 0) rfl fun ρ' hP _ => by
      rcases ρ' with _ | ⟨x, _ | ⟨_, _⟩⟩
      exact hP.2) (Nat.zero_le _)
  · refine ok_bind ctx (Qa := fun _ _ => True) (Bc := 6)
      (Bk := 0 + 0 + 0 + 0 + 360 * n + 16384 * ℓ + 9 * 2 ^ 36) ctx.ok_draw256 ?_ (by omega)
    refine ok_bind ctx
      (Qa := fun _ (out : (liftTy (Pt := Pt) (drRecvOutT ℓ)).denote) =>
        ∀ v, out = some v →
          GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
      (Bc := 0 + 0 + 0 + 0 + 360 * n + 16384 * ℓ + 9 * 2 ^ 36) (Bk := 0)
      (ok_receiveSpkAtomicC hLaw hWin hPt768 hCapFit he1 hepFit1 hep144 hWFit
        (.fst .v2) .v1 (.snd (.snd (.snd .v2))) .v0
        (Bs := 0) (Bg := 0) (Bc := 0) (Brc := 0)
        (ok_trivE ctx _ rfl fun _ _ _ => trivial)
        (ok_trivE ctx _ rfl fun ρ hP _ => by
          rcases ρ with _ | ⟨_, _ | ⟨stP, _⟩⟩
          exact hP.1.2)
        (ok_trivE ctx _ rfl fun ρ hP _ => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩
          exact hP.1.1.2)
        (ok_trivE ctx _ rfl fun _ _ _ => trivial))
      ?_ (by omega)
    refine ok_letE ctx (a := liftTy (Pt := Pt) (ijPostInT ℓ)) (u := ijOutT) _ _
      (Qa := fun _ (u : (liftTy (Pt := Pt) (ijPostInT ℓ)).denote) =>
        E0GsFit ℓ Pt e N u.1.1 ∧
        ∀ v, u.2 = some v →
          GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
      (Qu := fun _ (y : ijOutT.denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2.2)
      (Ba := 0) (Bb := 0) (B := 0)
      (ok_trivE ctx _ rfl fun ρ hP _ => by
        rcases ρ with _ | ⟨out, _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩⟩
        exact ⟨hP.1.1.1.1, hP.2⟩)
      ?_ le_rfl
    refine ok_letE ctx (a := ijSumL) (u := ijOutT) _ _
      (Qa := fun _ (z : ijSumL.denote) =>
        E0RespFit ℓ Pt z.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) z.2)
      (Qu := fun _ (y : ijOutT.denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2.2)
      (Ba := 0) (Bb := 0) (B := 0)
      (ctx.ok_wk1Comp (a := liftTy (Pt := Pt) (ijPostInT ℓ))
        (.ret (LE (ijPostE2EE q (2 + 1) qep)))
        (P := fun u => E0GsFit ℓ Pt e N u.1.1 ∧
          ∀ v, u.2 = some v →
            GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
        (Q := fun _ z => E0RespFit ℓ Pt z.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) z.2)
        (SessOK.conseq (ok_ijPostE2EE ctx hN he hq hqep)
          (fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp) (fun _ _ _ hy => hy) le_rfl)
        (fun _ hp => hp.2) (fun _ _ _ hy => hy))
      (ok_trivE ctx _ rfl fun ρ' hP _ => by
        rcases ρ' with _ | ⟨z, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩
        exact hP.2)
      le_rfl

end IjArm

end Computational.Proofs.WordRAM.Session.SpkLeakDlInjCrArms
