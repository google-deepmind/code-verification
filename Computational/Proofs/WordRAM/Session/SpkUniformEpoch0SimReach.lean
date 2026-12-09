/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach  -- proof-setup: allow-public-import E0Reach, E0StFit, E0GsFit, E0InitCert, E0GsArmCert, E0KemDeliverPostSpec, and e0Ctx appear in public SessOK theorems here
public import Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Prog  -- proof-setup: allow-public-import uniformStartRedHaltedReal, sessionHaltedStTy, and uniformStartHaltedFinishE appear in public SessOK theorems here
public import Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrCost  -- proof-setup: allow-public-import stepKemFailSendAtomicC appears in E0KemSendStepSpec
public import Computational.Proofs.WordRAM.Session.SpkEpoch0InjArm  -- proof-setup: allow-public-import e0IjElseB appears in public u0DlGsArm_cert budget
public import Computational.Proofs.WordRAM.Session.SpkEpoch0InjRefuse  -- proof-setup: allow-public-import e0IjScanB appears in public u0DlGsArm_cert budget
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
import Computational.Proofs.E2E.Dsl.SpqrSim
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog
import Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step
import Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init
import Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Step
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.SpecLemmas.Session.ACD19.SM.CostedTables
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkDrSimCombinators
import Computational.Proofs.WordRAM.Session.SpkDrSimDrRecv
import Computational.Proofs.WordRAM.Session.SpkDrSimSpqr
import Computational.Proofs.WordRAM.Session.SpkEpoch0CorrArm
import Computational.Proofs.WordRAM.Session.SpkEpoch0DlArm
import Computational.Proofs.WordRAM.Session.SpkEpoch0GsBookkeeping
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
import Computational.Proofs.WordRAM.Session.SpkSessCodec
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `Session/SpkUniformEpoch0SimReach`

**Not trusted.** Companion of `Session/SpkEpoch0SimReach` for ledger leaf #26
(`v1SessionRedsHaltedClamped.uniformStartRed` `SessCoinTightRuntimeBounds`):

* **§1 AST & `.eval` coincidence lemmas** between `HaltedUniformEpoch0{Init,Step,Prog}` and
  `HaltedEpoch0{Step,Prog}`: `sessionHaltedStTy = epoch0HaltedStTy` (`rfl`),
  `HaltedUniformEpoch0Init.initEpoch0GsTrackC = HaltedEpoch0Prog.initEpoch0GsTrackC` (`rfl`), and
  `.eval` agreement of the two `findRevHonestWiresIdxE` definitions.
* **§2 `callSub1C` & op-free shape combinators** (`ok_callSub1C`, `u0ShapeOK`).
* **§3 Unconditional init/finish certificates (`u0InitCert`, `u0FinCert`), `U0StepCert`, and S5
  assemblies** (`uniformStartRed_tightRuntime_of_certs`,
  `uniformStartRed_tightRuntime_of_stepCert`).
* **§4 `#26`-specific arm & step certificates** (`u0CrArm_cert`, `fw_u0FindRevHonestWiresIdxE`,
  `u0DlArm_of_shared`, and shared-subcert step reduction).
* **§5 Named Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`) witnesses** on
  concrete `Pt = BitVec 256` with zero `n ≤ ramWireMax` assumption.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey)
open CryptoGames.SM (boolEq leN maxN maxOptE orE otherE partyEnc pGet posSender sendsInE)
open CryptoVerification.E2E (Bytes v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.Costed (e2eOps e2eSig smQT smRT)
open CryptoVerification.E2E.RAM (SessG sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicPureOp B BV256 BV512 Comp CostedReduction Env Expr GhostStT Iface Ops
  PlainT Sig Ty Var atomicSessionOps atomicSig bits coinOnlyIface e2eSessionCodec)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drDlArmC)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eAfterCorrAllowedE e2eCorrAllowedE
  e2eGsB e2eGsChall e2eGsComp e2eGsCorrs e2eGsEpoch e2eGsIdx e2eGsLeaks e2eGsMaxAcc e2eGsMk
  e2eGsSt e2eGsTL e2eGsTrans e2eGsTy e2eGsWin e2eInWindowE e2eLeakE e2eRecComp e2eRecPos smRCorrE)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (coinE2EIface
  coinE2ESamplers liftCompCoins liftCtx liftExpr liftTy liftVar sessPureOp zeroPqxdhPrims)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step (epoch0HaltedStTy smRATy)
open Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init (callSub1C noAliceBelow10E
  r1CrArmC sessionHaltedStTy sub1Ren)
open Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Prog (uniformStartHaltedFinishE
  uniformStartRedHalted uniformStartRedHaltedReal)
open Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Step (r1OracleStepTrackC)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length lawfulBitCodec_bitVec)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX)
open Computational.Proofs.SessionCostedHalt (qepClamp)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (sessPureOpSz)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (witness_regimeA_fig8XS
  witness_regimeB_fig8XS)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (withAtomicSmp)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (CtxOK env_get_succ env_get_zero
  exprNoOp exprTrivFits exprTrivFits_liftExpr exprWork_le_zero_of_noOp fitsW_of_lt64 ok_bind
  ok_ite ok_monoB ok_noOpE ok_pairE ok_postQ ok_trivE)
open Computational.Proofs.WordRAM.Session.SpkEpoch0CorrArm (e0CrAccept_ok)
open Computational.Proofs.WordRAM.Session.SpkEpoch0DlArm (e0DlArm_inner e0_bytesEq32_ioFit
  e0_bytesEq32_wf e0_iteSome_lt e0_iteTT fw_foldrB_mem)
open Computational.Proofs.WordRAM.Session.SpkEpoch0InjRefuse (exprConstMax exprFitsW_of_shapeOK)
open Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach (E0GsArmCert E0GsFit E0InitCert
 E0KemDeliverPostSpec E0KemTrFit E0Reach E0RespFit E0StFit E0TrackFit e0Blob e0Ctx e0Grow
 e0InitCert e0KemDlB e0Reach_valFitsW e0_bv256_fit e0_capFit e0_qenc_valFitsW
 exprTrivFits_renExpr_aops)
open Computational.Proofs.WordRAM.Session.SpkExtCode (v1SessionRedsHaltedClamped_uniformStartRed)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
  (v1SessionRedsHaltedClamped_uniformStartRed_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (smRBits)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SessCoinTightRuntimeBounds SpkLiftCtx
  renComp_eq_renameM sessCoinTightRuntimeBounds_of_sessOK smRBits_length_le_spkSessRespCap)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (spkSessRespCap spkSessXF spkSessXI
  spkSessXS)

namespace Computational.Proofs.WordRAM.Session.SpkUniformEpoch0SimReach

/-! ## §1. AST & `.eval` Coincidence with `HaltedEpoch0{Step,Prog}` -/

section Coincidence

end Coincidence

/-! ## §2. `callSub1C` & Op-Free Shape Combinators -/

section Combinators

/-- Generic `CtxOK` transfer across `HaltedUniformEpoch0Init.callSub1C`. -/
theorem ok_callSub1C {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Pa : a.denote → Prop}
    (sub : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) [a] b)
    (arg : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ a)
    {Qa : a.denote → b.denote → Prop} {Q : Env Γ → b.denote → Prop}
    {Barg Bsub B : ℕ}
    (harg : CtxOK ctx P (.ret arg) (fun _ x => Pa x) Barg)
    (hsub : CtxOK ctx (fun ρ₀ => Pa (envHd ρ₀)) sub
      (fun ρ₀ y => Qa (envHd ρ₀) y) Bsub)
    (hQ : ∀ ρ x y, P ρ → Pa x → Qa x y → Q ρ y)
    (hB : Barg + Bsub ≤ B := by omega) :
    CtxOK ctx P (callSub1C sub arg) Q B := by
  unfold callSub1C
  rw [renComp_eq_renameM]
  refine ok_bind ctx (Qa := fun _ x => Pa x) harg ?_ hB
  exact ctx.ok_renameM (fun ⦃_⦄ v => sub1Ren v) hsub fun ρ' hp' hρ' => by
    rcases ρ' with _ | ⟨x, ρ⟩
    exact ⟨.cons x .nil, hp'.2, ⟨hρ'.1, trivial⟩,
      (fun ⦃_⦄ v => by rcases v with _ | w; rfl; exact nomatch w),
      fun y hy => hQ ρ x y hp'.1 hp'.2 hy⟩

end Combinators

/-! ## §3. `#26` Certificate Contracts, Unconditional Init/Finish, & S5 Assembly -/

section CertsAndAssembly

variable (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
  (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
  (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

/-- **S2 step contract for `#26` (`uniformStartRed`)** on `r1OracleStepTrackC`. -/
@[expose] def U0StepCert (n q qep : ℕ) : Prop :=
  ∀ (x : (ReductionDsl.Ty.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (BV256 (ℓ := ℓ) (Pt := Pt))).denote)
    (k : ℕ) (t : (SessG ℓ).Domain), k < q → (BitCodec.encode t).length ≤ n →
    CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun ρ => E0Reach ℓ Pt w q x (k + 1) (ρ.get .zero) ∧
        ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t)
      (r1OracleStepTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q (2 + 1) qep)
      (fun _ (v : (ReductionDsl.Ty.prod (smRATy ℓ Pt) (sessionHaltedStTy ℓ Pt)).denote) =>
        (smRBits t v.1).length ≤ spkSessRespCap ℓ ∧ E0Reach ℓ Pt w q x k v.2)
      (spkSessXS ℓ q n)

/-- **S1 finish contract for `#26` (`uniformStartRed`)** on `uniformStartHaltedFinishE`. -/
@[expose] def U0FinCert (n q : ℕ) : Prop :=
  ∀ (x : (ReductionDsl.Ty.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (BV256 (ℓ := ℓ) (Pt := Pt))).denote)
    (k : ℕ) (b : Bool), k ≤ q →
    CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun ρ => E0Reach ℓ Pt w q x k (ρ.get .zero) ∧ ρ.get (.succ .zero) = b)
      (.ret (uniformStartHaltedFinishE C K (Pt := Pt) Dh encPt encT decT lam ℓ))
      (fun _ _ => True) (spkSessXF ℓ q n)

omit [BitCodec Pt] [SampleableType Pt] in
/-- `uniformStartHaltedFinishE` is unconditionally an op-free trivially-fitting expression. -/
theorem exprTrivFits_uniformStartHaltedFinishE :
    exprTrivFits (uniformStartHaltedFinishE C K (Pt := Pt) Dh encPt encT decT lam ℓ) = true := by
  unfold uniformStartHaltedFinishE
  rw [exprTrivFits, exprTrivFits_renExpr_aops]
  refine Bool.and_eq_true_iff.mpr ⟨rfl, ?_⟩
  exact exprTrivFits_liftExpr _ rfl

/-- **Unconditional S1 finish certificate (`#26`).** -/
theorem u0FinCert {n q : ℕ} :
    U0FinCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q :=
  fun _ _ _ _ => ok_trivE _ _
    (exprTrivFits_uniformStartHaltedFinishE ℓ Pt C K Dh encPt encT decT lam)
    fun _ _ _ => trivial

/-- **Unconditional S1 init certificate (`#26`)**, reusing `SpkEpoch0SimReach.e0InitCert` verbatim
since `HaltedUniformEpoch0Init.initEpoch0GsTrackC = HaltedEpoch0Prog.initEpoch0GsTrackC` is
`rfl`. -/
theorem u0InitCert (idA idB : IdentityKey) {n q : ℕ} :
    E0InitCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam idA idB n q :=
  e0InitCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam idA idB

/-- **S5 assembly (`#26`, tight runtime of `uniformStartRed`, 3-certificate form mirroring
`epoch0Red_tightRuntime_of_certs`).** -/
def uniformStartRed_tightRuntime_of_certs (idA idB : IdentityKey) {n qep q : ℕ}
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hInit : E0InitCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam idA idB n q)
    (hStep : U0StepCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q
      (min qep (q + 4)))
    (hFin : U0FinCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q) :
    SessCoinTightRuntimeBounds n q hLaw hWin
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q).uniformStartRed := by
  have hOps := v1SessionRedsHaltedClamped_uniformStartRed_redOps_spqrSplit (ℓ := ℓ) (Pt := Pt)
    C K idA idB Dh encPt encT decT lam qep q
  rw [v1SessionRedsHaltedClamped_uniformStartRed] at hOps ⊢
  unfold uniformStartRedHalted at hOps ⊢
  simp only [hℓ, ↓reduceIte] at hOps ⊢
  unfold qepClamp at hOps ⊢
  have hq : q < 2 ^ 31 := by omega
  have hIn : ∀ x : (ReductionDsl.Ty.prod (BV256 (ℓ := ℓ) (Pt := Pt))
      (BV256 (ℓ := ℓ) (Pt := Pt))).denote,
      ValFitsW w (aEnc ℓ Pt) (ReductionDsl.Ty.prod (BV256 (ℓ := ℓ) (Pt := Pt))
        (BV256 (ℓ := ℓ) (Pt := Pt))) x :=
    fun x => ⟨e0_bv256_fit ℓ w Pt hWin.1 x.1, e0_bv256_fit ℓ w Pt hWin.1 x.2⟩
  exact sessCoinTightRuntimeBounds_of_sessOK hLaw hWin hIn
    (fun t ht => e0_qenc_valFitsW ℓ w Pt hWin.1 hW t ht)
    _ hOps (E0Reach ℓ Pt w q)
    (fun x k _ _ hR => e0Reach_valFitsW ℓ w Pt hCapFit hWin.1 hq x k hR)
    hInit hStep hFin

/-- **S5 assembly (`#26`) with `e0InitCert`, `u0FinCert`, and `e0_capFit` pre-discharged:**
only `U0StepCert` at `min qep (q + 4)` remains. -/
def uniformStartRed_tightRuntime_of_stepCert (idA idB : IdentityKey) {n qep q : ℕ}
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hStep : U0StepCert ℓ w Pt hLaw hWin hPt768 (e0_capFit ℓ w hWin.1 hℓ)
      C K Dh encPt encT decT lam n q (min qep (q + 4))) :
    SessCoinTightRuntimeBounds n q hLaw hWin
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q).uniformStartRed :=
  uniformStartRed_tightRuntime_of_certs ℓ w Pt hLaw hWin hPt768 (e0_capFit ℓ w hWin.1 hℓ)
    C K Dh encPt encT decT lam idA idB hℓ hq32 hW
    (u0InitCert ℓ w Pt hLaw hWin hPt768 (e0_capFit ℓ w hWin.1 hℓ) C K Dh encPt encT decT lam
      idA idB)
    hStep
    (u0FinCert ℓ w Pt hLaw hWin hPt768 (e0_capFit ℓ w hWin.1 hℓ) C K Dh encPt encT decT lam)

/-- Fixed (n-free, q-free) per-call budget for `stepKemFailSendAtomicC` (shared between `#25` and
`#26`). -/
abbrev e0KemSendB : ℕ := 2 ^ 36

/-- **Shared send-tracker step interface (`stepKemFailSendAtomicC`, shared by `#25` and `#26`).**
From `E0KemTrFit N` (`N < 2 ^ 40`, append bound `L < 2 ^ 40`), both returned tracker states
`(trFull, trCandOnly)` satisfy `E0KemTrFit (N + 1)` within `Bt + Bq + Br + e0KemSendB`. -/
@[expose] def E0KemSendStepSpec : Prop :=
  ∀ (L N : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (trE : Expr AOps Γ
      (Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit.kemTrackT ℓ Pt))
    (qBE : Expr AOps Γ .bool) (rqE : Expr AOps Γ BV512)
    {Bt Bq Br : ℕ},
    L < 2 ^ 40 → N < 2 ^ 40 →
    CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P (.ret trE)
      (fun _ t => E0KemTrFit ℓ w Pt N t) Bt →
    CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P (.ret qBE)
      (fun _ _ => True) Bq →
    CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P (.ret rqE)
      (fun _ _ => True) Br →
    CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P
      (Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrCost.stepKemFailSendAtomicC
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        L trE qBE rqE)
      (fun _ out => E0KemTrFit ℓ w Pt (N + 1) out.1 ∧ E0KemTrFit ℓ w Pt (N + 1) out.2)
      (Bt + Bq + Br + e0KemSendB)

end CertsAndAssembly

/-! ## §4A. `#26`-Specific Corrupt-Arm Certificate (`r1CrArmC`) -/

section CorrArm

private theorem fits_le40 {w x : ℕ} (hw : 64 ≤ w) (h : x ≤ 2 ^ 40) : Fits w x :=
  lt_of_le_of_lt h (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw))

local macro "u0_cr_cmax" : tactic => `(tactic| (
  simp only [exprConstMax, liftExpr, Expr.v0, Expr.v1, smRCorrE, e2eGsWin, e2eGsEpoch,
    e2eGsChall, e2eGsTrans, e2eGsSt, e2eCorrAllowedE, e2eInWindowE, noAliceBelow10E, sendsInE,
    pGet, boolEq, posSender, otherE, e2eRecPos, e2eRecComp, orE, max_le_iff, Nat.zero_le,
    true_and, and_true]
  first | done | omega | (norm_num; done) | (norm_num at *; omega)))

variable (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
  (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
  (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

/-- The lifted `r1CrArmC` payload of `r1OracleStepTrackC`. -/
noncomputable abbrev u0CrArmA (q : ℕ) :
    Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool]
      (.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))) :=
  liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
    (r1CrArmC (C := C) (K := K) (decT := decT) (encT := encT)
      (I := coinE2EIface (coinOnlyIface ℓ Pt)) q
      (Γ := [.prod (e2eGsTy ℓ) .bool]) (.fst .v0) (.snd .v0))

/-- **Corrupt-arm certificate for `#26` (`r1CrArmC`):** op-free refusal + `e2eAfterCorrAllowedE`,
valid within budget `2 ^ 34` (even `0` dynamic work; `2 ^ 34` matches `#25`'s `e0CrB`). -/
theorem u0CrArm_cert {q : ℕ} (hq : q < 2 ^ 40) :
    E0GsArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      (u0CrArmA ℓ Pt C K Dh encPt encT decT lam q) (fun _ => True) (2 ^ 34) := by
  intro e N hN _
  have hw64 := (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).hw64
  have hw192 := (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).hw192
  set ctx := e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  dsimp only [u0CrArmA, r1CrArmC, liftCompCoins]
  refine ok_bind ctx
    (Qa := fun _ (v : (liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) .bool)).denote) =>
      E0GsFit ℓ Pt e N v.1) (Bc := 0) (Bk := 0) ?_ ?_ (by norm_num)
  · refine ok_noOpE ctx _ rfl fun ρ hP _ => ⟨⟨trivial, trivial⟩, ?_⟩
    rcases ρ with _ | ⟨⟨g, _⟩, _⟩
    exact hP.1
  refine ok_ite ctx _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True)
    (Bb := 0) (Bbody := 0) ?_ ?_ ?_ (by norm_num)
  · refine ok_noOpE ctx _ rfl fun _ _ _ => ⟨?_, by split <;> trivial⟩
    exact exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by u0_cr_cmax)) _
  · refine ok_noOpE ctx _ rfl fun ρ hP _ => ⟨?_, ?_⟩
    · exact exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by u0_cr_cmax)) _
    rcases ρ with _ | ⟨⟨g, _⟩, _⟩
    exact ⟨fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
      (by intro _ h; cases h) (by intro _ h; cases h), hP.1.2.mono (by omega) (by omega)⟩
  · exact e0CrAccept_ok ctx hN fun ρ hP => hP.1.2

end CorrArm

/-! ## §4B. `#26` Honest-Wire Scan (`findRevHonestWiresIdxE`) & Deliver Arm -/

section DeliverArm

open Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init
  (findRevHonestWiresIdxE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub
  (kemOnDeliverPostAtomicE)

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

/-- Per-wire work charge of `bytesEq 32 32` against a stored honest wire of `aEnc` length
`≤ e0Blob ℓ`. -/
abbrev e0FindStepB (ℓ : ℕ) : ℕ := 1600 * 64 + 1600 * (e0Blob ℓ + 1)

/-- Fold body of `HaltedUniformEpoch0Init.findRevHonestWiresIdxE` (`Option ℕ × ℕ` accumulator). -/
@[expose] def u0FindRevBodyE {Γ : List (Ty (atomicSig ℓ Pt))} :
    Expr AOps
      (.prod (B 32) .bool :: .prod (.opt .nat) .nat ::
        .prod (.list (.prod (B 32) .bool)) (.prod .bool (B 32)) :: Γ)
      (.prod (.opt .nat) .nat) :=
  let qOther := otherE (.fst (.snd .v2))
  let w := Expr.snd (.snd .v2)
  let wEntry := Expr.fst .v0
  let pEntry := Expr.snd .v0
  let eqW := sessPureOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (.bytesEq 32 32) (.pair wEntry w)
  let eqSender := boolEq pEntry qOther
  let matched := Expr.and eqW eqSender
  let prevOpt := Expr.fst .v1
  let cnt := Expr.snd .v1
  let nextOpt := Expr.caseOpt prevOpt (.ite matched (.some cnt) .none) (.some .v0)
  .pair nextOpt (.add cnt (.nat 1))

@[expose] def u0FindInv (m : ℕ) (acc : Option ℕ × ℕ) : Prop :=
  acc.2 = m ∧ ∀ j, acc.1 = some j → j < m

/-- Per-call `exprFitsW` + n-free `exprWork` + `< q` range for
`HaltedUniformEpoch0Init.findRevHonestWiresIdxE`. -/
theorem fw_u0FindRevHonestWiresIdxE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {q n : ℕ} (hq : q < 2 ^ 40) (hℓ : ℓ < 10 ^ 6)
    (hnW : Fits w (16 * w * (n + 2 ^ 20)))
    (wiresE : Expr AOps Γ (.list (.prod (B 32) .bool))) (qBE : Expr AOps Γ .bool)
    (wE : Expr AOps Γ (B 32)) (ρ : Env Γ) {Bl Bq Bw : ℕ}
    (hl : exprFitsW w (aEnc ℓ Pt) wiresE ρ ∧ exprWork ctx.W.f wiresE ρ ≤ Bl ∧
      ∀ x ∈ wiresE.eval ρ, (aEnc ℓ Pt (.bytes 32) x.1).length ≤ e0Blob ℓ)
    (hqB : exprFitsW w (aEnc ℓ Pt) qBE ρ ∧ exprWork ctx.W.f qBE ρ ≤ Bq)
    (hwE : exprFitsW w (aEnc ℓ Pt) wE ρ ∧ exprWork ctx.W.f wE ρ ≤ Bw ∧
      (aEnc ℓ Pt (.bytes 32) (wE.eval ρ)).length ≤ n) :
    let e :=
      Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init.findRevHonestWiresIdxE
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        q wiresE qBE wE
    exprFitsW w (aEnc ℓ Pt) e ρ ∧
      exprWork ctx.W.f e ρ ≤ Bl + Bq + Bw + q * e0FindStepB ℓ ∧
      ∀ j, e.eval ρ = some j → j < q := by
  intro e
  have hw := ctx.hw64
  obtain ⟨hlF, hlW, hlQ⟩ := hl
  let ρ0 := Env.cons ((Expr.pair wiresE (.pair qBE wE)).eval ρ) ρ
  have H := fw_foldrB_mem ctx q (by omega) (.fst .v0) (.pair .none (.nat 0))
    (u0FindRevBodyE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam))
    ρ0 (fun x => (aEnc ℓ Pt (.bytes 32) x.1).length ≤ e0Blob ℓ) u0FindInv
    (Bl := 0) (Bz := 0) (Bf := e0FindStepB ℓ)
    ⟨trivial, le_rfl, fun x hx => hlQ x (List.mem_of_mem_take hx)⟩
    ⟨⟨trivial, fitsW_of_lt64 hw (by decide)⟩, le_rfl, rfl, fun _ hj => nomatch hj⟩
    (by
      rintro x hx ⟨o, m⟩
      rcases o with _ | j
      · simp only [u0FindRevBodyE, exprWork, Expr.eval, Option.elim, Expr.v0, Expr.v1, Expr.v2,
          env_get_zero, env_get_succ, sessPureOp, boolEq, otherE, Nat.zero_add, Nat.add_zero,
          max_self]
        exact e0_bytesEq32_wf ctx _ hx
      · simp only [u0FindRevBodyE, exprWork, Expr.eval, Option.elim, Expr.v0, Expr.v1, Expr.v2,
          env_get_zero, env_get_succ]
        omega)
    (by
      rintro k hk x hx ⟨o, m⟩ ⟨hm, ho⟩
      dsimp only at hm ho
      subst hm
      refine ⟨?_, ?_⟩
      · rcases o with _ | j
        · simp only [u0FindRevBodyE, exprFitsW, Expr.eval, Expr.v0, Expr.v1, Expr.v2,
            env_get_zero, env_get_succ, sessPureOp, boolEq, otherE]
          refine ⟨⟨trivial, ⟨⟨⟨trivial, trivial⟩, trivial,
            e0_bytesEq32_ioFit ctx hℓ hnW _ hx hwE.2.2⟩, ?_⟩, ?_⟩,
            trivial, fitsW_of_lt64 hw (by decide), fitsW_of_lt64 hw (by omega)⟩
          all_goals (try simp only [true_and])
          all_goals exact e0_iteTT
        · simp only [u0FindRevBodyE, exprFitsW, Expr.eval, Expr.v0, Expr.v1, Expr.v2,
            env_get_zero, env_get_succ]
          exact ⟨⟨trivial, trivial⟩, trivial, fitsW_of_lt64 hw (by decide),
            fitsW_of_lt64 hw (by omega)⟩
      · rcases o with _ | j
        · refine ⟨rfl, fun j hj => ?_⟩
          simp only [u0FindRevBodyE, Expr.eval, Expr.v0, Expr.v1, Expr.v2, env_get_zero,
            env_get_succ] at hj
          exact e0_iteSome_lt hj
        · refine ⟨rfl, fun j' hj' => ?_⟩
          simp only [u0FindRevBodyE, Expr.eval, Expr.v0, Expr.v1, Expr.v2, env_get_zero,
            env_get_succ, Option.some.injEq] at hj'
          cases hj'
          exact Nat.lt_succ_of_lt (ho _ rfl))
  refine ⟨⟨⟨hlF, hqB.1, hwE.1⟩, H.1⟩, ?_, fun j hj =>
    lt_of_lt_of_le (H.2.2.2 j hj) (List.length_take_le _ _)⟩
  dsimp only [e,
    Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init.findRevHonestWiresIdxE,
    exprWork]
  have h1 := H.2.1
  dsimp only [ρ0, u0FindRevBodyE, exprWork] at h1
  have := hlW; have := hqB.2; have := hwE.2.1
  omega

/-- Environment of the deliver branch inside `r1OracleStepTrackC`. -/
abbrev u0DlEnvT (ℓ : ℕ) (Pt : Type) : List (Ty (atomicSig ℓ Pt)) :=
  [.prod .bool (B 32),
   .sum (.prod .bool (B 32)) (.sum (.prod .bool (B 32)) .bool),
   sessionHaltedStTy ℓ Pt, liftTy (Pt := Pt) smQT]

/-- Lifted `drDlArmC` payload shared with `#25` S3 (`dlArmTrackC`). -/
noncomputable abbrev u0DlGsArmA (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (q : ℕ) :
    Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ))
        (liftTy (Pt := Pt) (.prod .bool (CryptoVerification.E2E.Costed.B 32)))]
      (.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))) :=
  liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
    (drDlArmC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT)
      (coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) (coinOnlyIface ℓ Pt)) q
      (Γ := [.prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))])
      (.fst .v0) (.snd .v0))

/-- **Unconditional `drDlArmC` gs-certificate** (`e0IjScanB ℓ q + e0IjElseB ℓ n`):
delegates directly to `SpkEpoch0DlArm.e0DlArm_inner`. -/
theorem u0DlGsArm_cert (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    {n q : ℕ} (hq : q < 2 ^ 40) (hℓ : ℓ < 10 ^ 6)
    (hnW : Fits w (16 * w * (n + 2 ^ 20))) :
    E0GsArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      (u0DlGsArmA ℓ Pt C K Dh encPt encT decT lam q)
      (fun a => (aEnc ℓ Pt (.bytes 32) a.2).length ≤ n)
      (SpkEpoch0InjRefuse.e0IjScanB ℓ q + SpkEpoch0InjArm.e0IjElseB ℓ n) :=
  e0DlArm_inner (ℓ := ℓ) (w := w) (Pt := Pt) (hLaw := hLaw) (hWin := hWin) (hPt768 := hPt768)
    (hCapFit := hCapFit) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (q := q) hq hℓ hnW

/-- **Deliver-arm certificate for `#26`** (the exact deliver branch of `r1OracleStepTrackC`),
reduced to the shared `drDlArmC` gs-certificate `hDlGs` and `E0KemDeliverPostSpec` `hKemDl`. -/
theorem u0DlArm_of_shared (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    {n q Bdl : ℕ} (hq : q < 2 ^ 40) (hℓ : ℓ < 10 ^ 6)
    (hnW : Fits w (16 * w * (n + 2 ^ 20)))
    (hDlGs : E0GsArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      (u0DlGsArmA ℓ Pt C K Dh encPt encT decT lam q)
      (fun a => (aEnc ℓ Pt (.bytes 32) a.2).length ≤ n) Bdl)
    (hKemDl : E0KemDeliverPostSpec ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) :
    ∀ e N, N < 2 ^ 40 → e ≤ N →
      CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
        (Γ := u0DlEnvT ℓ Pt)
        (fun ρ => E0StFit ℓ Pt w e N (envHd (envTl (envTl ρ))) ∧
          (aEnc ℓ Pt (.bytes 32) (envHd ρ).2).length ≤ n)
        (.bind
          (.ret (findRevHonestWiresIdxE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) q (.snd (.snd .v2)) (.fst .v0) (.snd .v0)))
          (.bind
            (callSub1C (u0DlGsArmA ℓ Pt C K Dh encPt encT decT lam q) (.pair (.fst .v3) .v1))
            (.ret (.pair (.fst .v0) (.pair (.snd .v0)
              (.pair
                (kemOnDeliverPostAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                  (encT := encT) (decT := decT) (lam := lam)
                  q (.fst .v2) .v1 (.fst (.snd (.fst .v0))) (.fst (.snd .v4)))
                (.snd (.snd .v4))))))))
        (fun _ (y : (ReductionDsl.Ty.prod (smRATy ℓ Pt) (sessionHaltedStTy ℓ Pt)).denote) =>
          E0RespFit ℓ Pt y.1 ∧ E0StFit ℓ Pt w (e + 1) (N + e0Grow) y.2)
        (q * e0FindStepB ℓ + Bdl + e0KemDlB) := by
  intro e N hN he
  set ctx := e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  refine ok_bind ctx (Qa := fun _ _ => True) (Bc := q * e0FindStepB ℓ) (Bk := Bdl + e0KemDlB)
    ?_ ?_ (by omega)
  · refine SpkDrSimCombinators.ok_pureE ctx _ rfl rfl fun ρ hP _ => ?_
    have hF := fw_u0FindRevHonestWiresIdxE ctx hq hℓ hnW (.snd (.snd .v2)) (.fst .v0) (.snd .v0)
      ρ (Bl := 0) (Bq := 0) (Bw := 0)
      ⟨trivial, le_rfl, by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, hwL⟩, _⟩⟩⟩
        exact hP.1.2.2.2.2.2.2.2.1⟩
      ⟨trivial, le_rfl⟩
      ⟨trivial, le_rfl, by
        rcases ρ with _ | ⟨⟨_, cw⟩, _⟩
        exact hP.2⟩
    exact ⟨hF.1, hF.2.1.trans (by omega), trivial⟩
  · refine ok_bind ctx
      (Qa := fun _ (y : (ReductionDsl.Ty.prod (smRATy ℓ Pt)
          (liftTy (Pt := Pt) (e2eGsTy ℓ))).denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2)
      (Bc := Bdl) (Bk := e0KemDlB) ?_ ?_ (by omega)
    · refine ok_callSub1C ctx
        (Pa := fun (p : (Ty.prod (liftTy (Pt := Pt) (e2eGsTy ℓ))
            (liftTy (Pt := Pt) (.prod .bool (CryptoVerification.E2E.Costed.B 32)))).denote) =>
          E0GsFit ℓ Pt e N p.1 ∧ (aEnc ℓ Pt (.bytes 32) p.2.2).length ≤ n)
        (u0DlGsArmA ℓ Pt C K Dh encPt encT decT lam q) (.pair (.fst .v3) .v1)
        (Barg := 0) (Bsub := Bdl)
        (ok_trivE ctx _ rfl fun ρ' hP' _ => by
          rcases ρ' with _ | ⟨_, _ | ⟨⟨pB, cw⟩, _ | ⟨_, _ | ⟨⟨g, _⟩, _⟩⟩⟩⟩
          exact ⟨hP'.1.1.1, hP'.1.2⟩)
        (hDlGs e N hN he)
        (fun _ _ _ _ _ hy => hy) (by omega)
    · have hKem := hKemDl q N
        (Γ := .prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ)) :: .opt .nat :: u0DlEnvT ℓ Pt)
        (P := fun ρ'' =>
          ((E0StFit ℓ Pt w e N (envHd (envTl (envTl (envTl (envTl ρ''))))) ∧
            (aEnc ℓ Pt (.bytes 32) (envHd (envTl (envTl ρ''))).2).length ≤ n) ∧ True) ∧
          E0RespFit ℓ Pt (envHd ρ'').1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) (envHd ρ'').2)
        (.fst .v2) .v1 (.fst (.snd (.fst .v0))) (.fst (.snd .v4))
        (Bq := 0) (Bj := 0) (Br := 0) (Bt := 0) hq hN
        (ok_trivE ctx _ rfl fun _ _ _ => trivial)
        (ok_trivE ctx _ rfl fun _ _ _ => trivial)
        (ok_trivE ctx _ rfl fun _ _ _ => trivial)
        (ok_trivE ctx _ rfl fun ρ'' hP'' _ => by
          rcases ρ'' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, tr, hwL⟩, _⟩⟩⟩⟩⟩
          have hT : E0TrackFit ℓ Pt w N (tr, hwL) := hP''.1.1.1.2
          exact ⟨hT.1.1, hT.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1,
            hT.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2⟩)
      refine ok_postQ ctx
        (ok_pairE ctx (.fst .v0) _
          (ok_trivE (B := 0) (Q := fun _ r => E0RespFit ℓ Pt r) ctx _ rfl fun ρ'' hP'' _ => by
            rcases ρ'' with _ | ⟨⟨r, _⟩, _⟩; exact hP''.2.1)
          (ok_pairE ctx (.snd .v0) _
            (ok_trivE (B := 0) (Q := fun _ g' => E0GsFit ℓ Pt (e + 1) (N + e0Grow) g') ctx _ rfl
              fun ρ'' hP'' _ => by rcases ρ'' with _ | ⟨⟨_, g'⟩, _⟩; exact hP''.2.2)
            (ok_pairE ctx _ (.snd (.snd .v4)) hKem
              (ok_trivE (B := 0)
                (Q := fun _ hwL =>
                  ValFitsW w (aEnc ℓ Pt) (.list (.prod (B 32) .bool)) hwL ∧
                  hwL.length ≤ N ∧ ∀ x ∈ hwL, (aEnc ℓ Pt (.bytes 32) x.1).length ≤ e0Blob ℓ)
                ctx _ rfl fun ρ'' hP'' _ => by
                rcases ρ'' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, tr, hwL⟩, _⟩⟩⟩⟩⟩
                have hT : E0TrackFit ℓ Pt w N (tr, hwL) := hP''.1.1.1.2
                exact ⟨hT.1.2, hT.2.2.1, hT.2.2.2.2.2.2.1⟩))))
        (fun _ _ _ h => ?_) (by omega)
      obtain ⟨hR, hG', hTr', hHwV, hHwL, hHwB⟩ := h
      have h04 : N ≤ N + e0Grow := Nat.le_add_right N e0Grow
      exact ⟨hR, hG', ⟨hTr'.1, hHwV⟩, hTr'.2.1.trans h04,
        hHwL.trans h04,
        hTr'.2.2.1, hTr'.2.2.2.1, hTr'.2.2.2.2.1, hHwB,
        fun i => (hTr'.2.2.2.2.2.1 i).trans h04,
        fun i => (hTr'.2.2.2.2.2.2 i).trans h04⟩

/-- **Deliver-arm certificate for `#26` reduced to `E0KemDeliverPostSpec` ONLY** (`u0DlGsArm_cert`
discharges `drDlArmC` unconditionally). -/
theorem u0DlArm_of_kem (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    {n q : ℕ} (hq : q < 2 ^ 40) (hℓ : ℓ < 10 ^ 6)
    (hnW : Fits w (16 * w * (n + 2 ^ 20)))
    (hKemDl : E0KemDeliverPostSpec ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) :
    ∀ e N, N < 2 ^ 40 → e ≤ N →
      CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
        (Γ := u0DlEnvT ℓ Pt)
        (fun ρ => E0StFit ℓ Pt w e N (envHd (envTl (envTl ρ))) ∧
          (aEnc ℓ Pt (.bytes 32) (envHd ρ).2).length ≤ n)
        (.bind
          (.ret (findRevHonestWiresIdxE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) q (.snd (.snd .v2)) (.fst .v0) (.snd .v0)))
          (.bind
            (callSub1C (u0DlGsArmA ℓ Pt C K Dh encPt encT decT lam q) (.pair (.fst .v3) .v1))
            (.ret (.pair (.fst .v0) (.pair (.snd .v0)
              (.pair
                (kemOnDeliverPostAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                  (encT := encT) (decT := decT) (lam := lam)
                  q (.fst .v2) .v1 (.fst (.snd (.fst .v0))) (.fst (.snd .v4)))
                (.snd (.snd .v4))))))))
        (fun _ (y : (ReductionDsl.Ty.prod (smRATy ℓ Pt) (sessionHaltedStTy ℓ Pt)).denote) =>
          E0RespFit ℓ Pt y.1 ∧ E0StFit ℓ Pt w (e + 1) (N + e0Grow) y.2)
        (q * e0FindStepB ℓ + (SpkEpoch0InjRefuse.e0IjScanB ℓ q + SpkEpoch0InjArm.e0IjElseB ℓ n) +
          e0KemDlB) :=
  u0DlArm_of_shared hLaw hWin hPt768 hCapFit hq hℓ hnW
    (u0DlGsArm_cert hLaw hWin hPt768 hCapFit hq hℓ hnW) hKemDl

end DeliverArm

/-! ## §5. Named Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`) Witnesses -/

section SatisfiabilityWitnesses

end SatisfiabilityWitnesses

end Computational.Proofs.WordRAM.Session.SpkUniformEpoch0SimReach
