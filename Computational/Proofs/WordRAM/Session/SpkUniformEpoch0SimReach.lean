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

variable {S : Sig} {O : Ops S}

/-- Op-, `add`-, `mulK`- and `cons`-free expressions (symbolic loop bounds allowed). -/
@[expose] def u0ShapeOK : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil | _, _, .nat _ => true
  | _, _, .divK _ a | _, _, .modK _ a
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => u0ShapeOK a
  | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b =>
      u0ShapeOK a && u0ShapeOK b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c
  | _, _, .foldrB _ a b c => (u0ShapeOK a && u0ShapeOK b) && u0ShapeOK c
  | _, _, .add _ _ | _, _, .mulK _ _ | _, _, .cons _ _ | _, _, .op _ _ => false

/-- Maximum static constant (literal, `divK`/`modK` factor, loop bound) of an expression. -/
@[expose] def u0ConstMax : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => 0
  | _, _, .nat n => n
  | _, _, .divK k a | _, _, .modK k a | _, _, .mulK k a => max k (u0ConstMax a)
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => u0ConstMax a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b | _, _, .cons a b =>
      max (u0ConstMax a) (u0ConstMax b)
  | _, _, .appendL K a b | _, _, .findB K a b | _, _, .anyB K a b | _, _, .mapB K a b =>
      max K (max (u0ConstMax a) (u0ConstMax b))
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c =>
      max (max (u0ConstMax a) (u0ConstMax b)) (u0ConstMax c)
  | _, _, .foldrB K a b c => max K (max (max (u0ConstMax a) (u0ConstMax b)) (u0ConstMax c))
  | _, _, .op _ a => u0ConstMax a

private theorem fits_of_le {w a b : ℕ} (h : Fits w a) (hle : b ≤ a) : Fits w b :=
  lt_of_le_of_lt hle h

theorem exprFitsW_of_u0ShapeOK {w : ℕ} (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      u0ShapeOK e = true → Fits w (u0ConstMax e) → ∀ (ρ : Env Γ), exprFitsW w enc e ρ
  | _, _, .var _, _, _, _ | _, _, .unit, _, _, _ | _, _, .bool _, _, _, _
  | _, _, .none, _, _, _ | _, _, .nil, _, _, _ => by simp only [exprFitsW]
  | _, _, .nat n, _, hc, _ => by simp only [exprFitsW]; exact hc
  | _, _, .divK k a, h, hc, ρ | _, _, .modK k a, h, hc, ρ => by
      simp only [exprFitsW, u0ConstMax] at hc ⊢
      exact ⟨fits_of_le hc (le_max_left _ _),
        exprFitsW_of_u0ShapeOK enc a h (fits_of_le hc (le_max_right _ _)) ρ⟩
  | _, _, .not a, h, hc, ρ | _, _, .fst a, h, hc, ρ | _, _, .snd a, h, hc, ρ
  | _, _, .inl a, h, hc, ρ | _, _, .inr a, h, hc, ρ | _, _, .some a, h, hc, ρ
  | _, _, .len a, h, hc, ρ | _, _, .tconst a, h, hc, ρ => by
      simp only [exprFitsW]; exact exprFitsW_of_u0ShapeOK enc a h hc ρ
  | _, _, .sub a b, h, hc, ρ | _, _, .lt a b, h, hc, ρ | _, _, .eqN a b, h, hc, ρ
  | _, _, .and a b, h, hc, ρ | _, _, .pair a b, h, hc, ρ | _, _, .take a b, h, hc, ρ
  | _, _, .tget a b, h, hc, ρ => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      simp only [exprFitsW, u0ConstMax] at hc ⊢
      exact ⟨exprFitsW_of_u0ShapeOK enc a ha (fits_of_le hc (le_max_left _ _)) ρ,
        exprFitsW_of_u0ShapeOK enc b hb (fits_of_le hc (le_max_right _ _)) ρ⟩
  | _, _, .letE a b, h, hc, ρ => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      simp only [exprFitsW, u0ConstMax] at hc ⊢
      exact ⟨exprFitsW_of_u0ShapeOK enc a ha (fits_of_le hc (le_max_left _ _)) ρ,
        exprFitsW_of_u0ShapeOK enc b hb (fits_of_le hc (le_max_right _ _)) _⟩
  | _, _, .appendL K a b, h, hc, ρ => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      simp only [exprFitsW, u0ConstMax] at hc ⊢
      exact ⟨fits_of_le hc (le_max_left _ _),
        exprFitsW_of_u0ShapeOK enc a ha (fits_of_le hc (by omega)) ρ,
        exprFitsW_of_u0ShapeOK enc b hb (fits_of_le hc (by omega)) ρ⟩
  | _, _, .findB K l p, h, hc, ρ | _, _, .anyB K l p, h, hc, ρ | _, _, .mapB K l p, h, hc, ρ => by
      obtain ⟨hl, hp⟩ := Bool.and_eq_true_iff.mp h
      simp only [exprFitsW, u0ConstMax] at hc ⊢
      exact ⟨fits_of_le hc (le_max_left _ _),
        exprFitsW_of_u0ShapeOK enc l hl (fits_of_le hc (by omega)) ρ,
        fun _ _ => exprFitsW_of_u0ShapeOK enc p hp (fits_of_le hc (by omega)) _⟩
  | _, _, .ite a b c, h, hc, ρ => by
      obtain ⟨hab, hc'⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
      simp only [exprFitsW, u0ConstMax] at hc ⊢
      refine ⟨exprFitsW_of_u0ShapeOK enc a ha (fits_of_le hc (by omega)) ρ, ?_⟩
      cases a.eval ρ
      · exact exprFitsW_of_u0ShapeOK enc c hc' (fits_of_le hc (by omega)) ρ
      · exact exprFitsW_of_u0ShapeOK enc b hb (fits_of_le hc (by omega)) ρ
  | _, _, .caseOpt a b c, h, hc, ρ => by
      obtain ⟨hab, hc'⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
      simp only [exprFitsW, u0ConstMax] at hc ⊢
      refine ⟨exprFitsW_of_u0ShapeOK enc a ha (fits_of_le hc (by omega)) ρ, ?_⟩
      cases a.eval ρ with
      | none => exact exprFitsW_of_u0ShapeOK enc b hb (fits_of_le hc (by omega)) ρ
      | some _ => exact exprFitsW_of_u0ShapeOK enc c hc' (fits_of_le hc (by omega)) _
  | _, _, .caseSum a b c, h, hc, ρ => by
      obtain ⟨hab, hc'⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
      simp only [exprFitsW, u0ConstMax] at hc ⊢
      refine ⟨exprFitsW_of_u0ShapeOK enc a ha (fits_of_le hc (by omega)) ρ, ?_⟩
      cases a.eval ρ with
      | inl _ => exact exprFitsW_of_u0ShapeOK enc b hb (fits_of_le hc (by omega)) _
      | inr _ => exact exprFitsW_of_u0ShapeOK enc c hc' (fits_of_le hc (by omega)) _
  | _, _, .tset a b c, h, hc, ρ => by
      obtain ⟨hab, hc'⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
      simp only [exprFitsW, u0ConstMax] at hc ⊢
      exact ⟨exprFitsW_of_u0ShapeOK enc a ha (fits_of_le hc (by omega)) ρ,
        exprFitsW_of_u0ShapeOK enc b hb (fits_of_le hc (by omega)) ρ,
        exprFitsW_of_u0ShapeOK enc c hc' (fits_of_le hc (by omega)) ρ⟩
  | _, _, .foldrB K l z f, h, hc, ρ => by
      obtain ⟨hlz, hf⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨hl, hz⟩ := Bool.and_eq_true_iff.mp hlz
      simp only [exprFitsW, u0ConstMax] at hc ⊢
      exact ⟨fits_of_le hc (le_max_left _ _),
        exprFitsW_of_u0ShapeOK enc l hl (fits_of_le hc (by omega)) ρ,
        exprFitsW_of_u0ShapeOK enc z hz (fits_of_le hc (by omega)) ρ,
        fun _ _ _ => exprFitsW_of_u0ShapeOK enc f hf (fits_of_le hc (by omega)) _⟩
  | _, _, .add _ _, h, _, _ | _, _, .mulK _ _, h, _, _ | _, _, .cons _ _, h, _, _
  | _, _, .op _ _, h, _, _ => Bool.noConfusion h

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

private theorem fw_maxN {S' : Sig} {O' : Ops S'} {w : ℕ}
    {enc : (b : S'.Base) → S'.den b → List Bool}
    {Γ : List (Ty S')} (a b : Expr O' Γ .nat) (ρ : Env Γ) :
    exprFitsW w enc (maxN a b) ρ ↔ exprFitsW w enc a ρ ∧ exprFitsW w enc b ρ := by
  simp only [maxN, leN, exprFitsW, Expr.v0, and_true, ite_self]

private theorem fw_maxOptE {S' : Sig} {O' : Ops S'} {w : ℕ}
    {enc : (b : S'.Base) → S'.den b → List Bool}
    {Γ : List (Ty S')} (a : Expr O' Γ (.opt .nat)) (b : Expr O' Γ .nat) (ρ : Env Γ) :
    exprFitsW w enc (maxOptE a b) ρ ↔ exprFitsW w enc a ρ ∧ exprFitsW w enc b ρ := by
  simp only [maxOptE, exprFitsW, fw_maxN, Expr.v0, Expr.v1, and_true, true_and]
  exact ⟨fun h => h.1, fun h => ⟨h, by split <;> trivial⟩⟩

private theorem fw_pGet {S' : Sig} {O' : Ops S'} {w : ℕ}
    {enc : (b : S'.Base) → S'.den b → List Bool}
    {Γ : List (Ty S')} {t : Ty S'} (m : Expr O' Γ (.prod t t)) (b : Expr O' Γ .bool)
    (ρ : Env Γ) :
    exprFitsW w enc (pGet m b) ρ ↔ exprFitsW w enc m ρ ∧ exprFitsW w enc b ρ := by
  simp only [pGet, exprFitsW, Expr.v0, and_true, ite_self]

private theorem maxOpt_le {tL : Option ℕ} {x N : ℕ} (htL : ∀ t, tL = some t → t ≤ N) (hx : x ≤ N) :
    CryptoGames.SM.maxOpt tL x ≤ N := by
  cases tL with
  | none => exact hx
  | some l => exact max_le (htL l rfl) hx

private theorem pGet_evalB {S' : Sig} {O' : Ops S'} {Γ : List (Ty S')} {t : Ty S'}
    (m : Expr O' Γ (.prod t t)) (b : Expr O' Γ .bool) (ρ : Env Γ) :
    (pGet m b).eval ρ = if b.eval ρ then (m.eval ρ).2 else (m.eval ρ).1 := rfl

private theorem liftExpr_maxN {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (e2eSig ℓ))}
    (a b : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ .nat) :
    liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (maxN a b) =
    maxN (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) a)
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) b) := rfl

private theorem liftExpr_maxOptE {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ (.opt .nat))
    (b : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ .nat) :
    liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (maxOptE a b) =
    maxOptE (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) a)
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) b) := rfl

private theorem liftExpr_pGet {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (m : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ (.prod t t))
    (b : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ .bool) :
    liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (pGet m b) =
    pGet (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) m)
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) b) := rfl

private theorem eval_afterCorrA {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ρ0 : Env [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool])
    (g : (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote) (p : Bool) :
    (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (Γ := [.prod (e2eGsTy ℓ) .bool, .prod (e2eGsTy ℓ) .bool])
      (e2eAfterCorrAllowedE (ℓ := ℓ) (.fst .v0) (.snd .v0))).eval
      (Env.cons (t := .prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool) (g, p) ρ0) =
    (g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1,
      some (CryptoGames.SM.maxOpt g.2.2.2.2.2.1 (max g.2.2.2.1.1 g.2.2.2.1.2)),
      g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.1,
      CryptoGames.SM.maxOpt g.2.2.2.2.2.1 (max g.2.2.2.1.1 g.2.2.2.1.2) ::
        g.2.2.2.2.2.2.2.2.2.2.1,
      (p, if p then g.2.2.2.1.2 else g.2.2.2.1.1) :: g.2.2.2.2.2.2.2.2.2.2.2) := by
  simp only [e2eAfterCorrAllowedE, e2eLeakE, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin,
    e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks,
    e2eGsCorrs, liftExpr, liftExpr_maxN, liftExpr_maxOptE, liftExpr_pGet, Expr.v0, Expr.v1,
    liftVar]
  simp only [Expr.eval, CryptoGames.SM.maxOptE_eval, CryptoGames.SM.maxN_eval, pGet_evalB]
  rfl

private theorem fw_afterCorrA {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ρ0 : Env [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool])
    (g : (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote) (p : Bool)
    (hlk : Fits w (g.2.2.2.2.2.2.2.2.2.2.1.length + 1))
    (hcr : Fits w (g.2.2.2.2.2.2.2.2.2.2.2.length + 1)) :
    exprFitsW w (aEnc ℓ Pt) (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
      (Γ := [.prod (e2eGsTy ℓ) .bool, .prod (e2eGsTy ℓ) .bool])
      (e2eAfterCorrAllowedE (ℓ := ℓ) (.fst .v0) (.snd .v0)))
      (Env.cons (t := .prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool) (g, p) ρ0) := by
  simp only [e2eAfterCorrAllowedE, e2eLeakE, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin,
    e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks,
    e2eGsCorrs, liftExpr, liftExpr_maxN, liftExpr_maxOptE, liftExpr_pGet, Expr.v0, Expr.v1,
    liftVar, exprFitsW, fw_maxN, fw_maxOptE, fw_pGet, and_true, true_and]
  exact ⟨hlk, hcr⟩

local macro "u0_cr_cmax" : tactic => `(tactic| (
  simp only [u0ConstMax, liftExpr, Expr.v0, Expr.v1, smRCorrE, e2eGsWin, e2eGsEpoch,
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
  intro e N hN he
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
    exact exprFitsW_of_u0ShapeOK _ _ rfl (fits_le40 hw64 (by u0_cr_cmax)) _
  · refine ok_noOpE ctx _ rfl fun ρ hP _ => ⟨?_, ?_⟩
    · exact exprFitsW_of_u0ShapeOK _ _ rfl (fits_le40 hw64 (by u0_cr_cmax)) _
    rcases ρ with _ | ⟨⟨g, _⟩, _⟩
    exact ⟨fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
      (by intro _ h; cases h) (by intro _ h; cases h), hP.1.2.mono (by omega) (by omega)⟩
  · refine ok_noOpE ctx _ rfl fun ρ hP hEnv => ?_
    rcases ρ with _ | ⟨⟨g, p⟩, ρ0⟩
    have hG : E0GsFit ℓ Pt e N g := hP.1.2
    obtain ⟨hA, hB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
      h17⟩ := hG
    refine ⟨⟨exprFitsW_of_u0ShapeOK _ _ rfl (fits_le40 hw64 (by u0_cr_cmax)) _,
      fw_afterCorrA ρ0 g p (fits_le40 hw64 (by omega)) (fits_le40 hw64 (by omega))⟩, ?_⟩
    have hpair :
        (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam)
          (Γ := [.prod (e2eGsTy ℓ) .bool, .prod (e2eGsTy ℓ) .bool])
          (.pair (smRCorrE (.some (pGet (e2eGsSt (.fst .v0)) (.snd .v0))))
            (e2eAfterCorrAllowedE (.fst .v0) (.snd .v0)))).eval
            (Env.cons (t := .prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool) (g, p) ρ0) =
        ((none, none, some (if p then g.1.2 else g.1.1)),
         (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
           (decT := decT) (lam := lam)
           (Γ := [.prod (e2eGsTy ℓ) .bool, .prod (e2eGsTy ℓ) .bool])
           (e2eAfterCorrAllowedE (.fst .v0) (.snd .v0))).eval
           (Env.cons (t := .prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool) (g, p) ρ0)) := rfl
    rw [hpair, eval_afterCorrA]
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
        Nat.le_trans h4 (by omega), fun t ht => ?_, by omega, fun r hr => ?_, by omega,
        fun p' hp' => ⟨Nat.le_trans (h9 p' hp').1 (by omega),
          Nat.le_trans (h9 p' hp').2 (by omega)⟩,
        by omega, fun p' hp' => ⟨Nat.le_trans (h11 p' hp').1 (by omega),
          Nat.le_trans (h11 p' hp').2 (by omega)⟩,
        fun i => Nat.le_trans (h12 i) (Nat.add_le_add_right (Nat.le_add_right N 4) _),
        fun i => Nat.le_trans (h13 i) (Nat.add_le_add_right (Nat.le_add_right N 4) _),
        by simp only [List.length_cons]; omega, fun n' hn' => ?_,
        by simp only [List.length_cons]; omega, fun pe hpe => ?_⟩
      · cases ht; exact Nat.le_trans hmx (by omega)
      · obtain ⟨r1, r2, r3, r4⟩ := h7 r hr
        exact ⟨Nat.le_trans r1 (by omega), Nat.le_trans r2 (by omega), r3, r4⟩
      · rcases List.mem_cons.mp hn' with rfl | hn'
        · exact Nat.le_trans hmx (by omega)
        · exact Nat.le_trans (h15 n' hn') (by omega)
      · rcases List.mem_cons.mp hpe with rfl | hpe
        · cases p
          · exact Nat.le_trans h1 (by omega)
          · exact Nat.le_trans h2 (by omega)
        · exact Nat.le_trans (h17 pe hpe) (by omega)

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

private theorem foldrX_le_mem {α β : Type} (f : α → β → β) {g : α → β → ℕ} (Qx : α → Prop) (c : ℕ)
    (hg : ∀ x, Qx x → ∀ acc, g x acc ≤ c) :
    ∀ (xs : List α) (z : β), (∀ x ∈ xs, Qx x) → foldrX f g xs z ≤ xs.length * c
  | [], _, _ => Nat.zero_le _
  | x :: xs, z, h => by
      have ih := foldrX_le_mem f Qx c hg xs z (fun y hy => h y (List.mem_cons_of_mem x hy))
      have hx := hg x (h x List.mem_cons_self) (xs.foldr f z)
      simp only [foldrX, List.length_cons, Nat.succ_mul]; omega

private theorem foldr_inv_suffix {α β : Type} (F : α → β → β) {Qx : α → Prop}
    {Inv : ℕ → β → Prop} {Kc : ℕ} (z : β) (hz : Inv 0 z)
    (hstep : ∀ m < Kc, ∀ x, Qx x → ∀ acc, Inv m acc → Inv (m + 1) (F x acc)) :
    ∀ (ys : List α), ys.length ≤ Kc → (∀ x ∈ ys, Qx x) → Inv ys.length (ys.foldr F z)
  | [], _, _ => hz
  | y :: ys, hlen, hqx =>
      hstep ys.length (by simp only [List.length_cons] at hlen; omega) y
        (hqx y List.mem_cons_self) (ys.foldr F z)
        (foldr_inv_suffix F z hz hstep ys
          (by simp only [List.length_cons] at hlen; omega)
          (fun u hu => hqx u (List.mem_cons_of_mem y hu)))

private theorem fw_foldrB_mem (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)}
    (K_cap : ℕ) (hK : K_cap < 2 ^ 64)
    (l : Expr AOps Γ (.list a)) (z : Expr AOps Γ u) (fn : Expr AOps (a :: u :: Γ) u)
    (ρ : Env Γ) (Qx : a.denote → Prop) (Inv : ℕ → u.denote → Prop)
    {Bl Bz Bf : ℕ}
    (hl : exprFitsW w (aEnc ℓ Pt) l ρ ∧ exprWork ctx.W.f l ρ ≤ Bl ∧
      ∀ x ∈ (l.eval ρ).take K_cap, Qx x)
    (hz : exprFitsW w (aEnc ℓ Pt) z ρ ∧ exprWork ctx.W.f z ρ ≤ Bz ∧ Inv 0 (z.eval ρ))
    (hfn_work : ∀ x, Qx x → ∀ acc, exprWork ctx.W.f fn (.cons x (.cons acc ρ)) ≤ Bf)
    (hfn_step : ∀ m < K_cap, ∀ x, Qx x → ∀ acc, Inv m acc →
      exprFitsW w (aEnc ℓ Pt) fn (.cons x (.cons acc ρ)) ∧
      Inv (m + 1) (fn.eval (.cons x (.cons acc ρ)))) :
    exprFitsW w (aEnc ℓ Pt) (.foldrB K_cap l z fn) ρ ∧
      exprWork ctx.W.f (.foldrB K_cap l z fn) ρ ≤ Bl + Bz + K_cap * Bf ∧
      Inv ((l.eval ρ).take K_cap).length ((Expr.foldrB K_cap l z fn).eval ρ) := by
  have hKFit := fitsW_of_lt64 ctx.hw64 hK
  let ys := (l.eval ρ).take K_cap
  have hys_len : ys.length ≤ K_cap := List.length_take_le K_cap _
  refine ⟨⟨hKFit, hl.1, hz.1, fun j x hj => ?_⟩, ?_, ?_⟩
  · have hj_lt : j < ys.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hj
      cases hj
    have hx_mem : x ∈ ys := List.mem_of_getElem? hj
    have hdrop_len : (ys.drop (j + 1)).length < K_cap := by rw [List.length_drop]; omega
    have hacc_inv : Inv (ys.drop (j + 1)).length
        ((ys.drop (j + 1)).foldr (fun y acc => fn.eval (.cons y (.cons acc ρ))) (z.eval ρ)) :=
      foldr_inv_suffix (fun y acc => fn.eval (.cons y (.cons acc ρ))) (z.eval ρ) hz.2.2
        (fun m hm y hy acc hacc => (hfn_step m hm y hy acc hacc).2)
        (ys.drop (j + 1)) (Nat.le_of_lt hdrop_len)
        (fun u hu => hl.2.2 u (List.mem_of_mem_drop hu))
    exact (hfn_step (ys.drop (j + 1)).length hdrop_len x (hl.2.2 x hx_mem) _ hacc_inv).1
  · dsimp only [exprWork]
    have hfx := foldrX_le_mem
      (fun y acc => fn.eval (.cons y (.cons acc ρ))) Qx Bf hfn_work ys (z.eval ρ) hl.2.2
    exact Nat.add_le_add (Nat.add_le_add hl.2.1 hz.2.1)
      (hfx.trans (Nat.mul_le_mul_right Bf hys_len))
  · exact foldr_inv_suffix (fun y acc => fn.eval (.cons y (.cons acc ρ))) (z.eval ρ) hz.2.2
      (fun m hm y hy acc hacc => (hfn_step m hm y hy acc hacc).2) ys hys_len hl.2.2

private theorem u0_bytesEq32_wf (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (x : ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom
      (.inl (.inl (.inl (.inl (.bytesEq 32 32)))))).denote)
    (hx : (aEnc ℓ Pt (.bytes 32) x.1).length ≤ e0Blob ℓ) :
    ctx.W.f (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) x ≤ e0FindStepB ℓ := by
  have h := ctx.wf_le_nonPtEq (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) (by intro h; nomatch h) x
  have hc : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cost
      (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) = 64 := rfl
  have hs : sessPureOpSz ℓ Pt (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) x =
      min x.1.length x.2.length / w + 1 := rfl
  rw [hc, hs] at h
  have hl := aEnc_bytes_length ℓ Pt 32 x.1
  have h1 : min x.1.length x.2.length / w ≤ x.1.length :=
    (Nat.div_le_self _ _).trans (min_le_left _ _)
  have hlen : x.1.length ≤ e0Blob ℓ := by
    generalize (aEnc ℓ Pt (.bytes 32) x.1).length = A at hl hx
    generalize x.1.length = L at hl ⊢
    omega
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 1600
    (Nat.succ_le_succ (h1.trans hlen))) _)

private theorem u0_bytesEq32_ioFit (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam) {n : ℕ}
    (hℓ : ℓ < 10 ^ 6) (hnW : Fits w (16 * w * (n + 2 ^ 20)))
    (x : ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom
      (.inl (.inl (.inl (.inl (.bytesEq 32 32)))))).denote)
    (hx1 : (aEnc ℓ Pt (.bytes 32) x.1).length ≤ e0Blob ℓ)
    (hx2 : (aEnc ℓ Pt (.bytes 32) x.2).length ≤ n) :
    Fits w (opFitsK * w *
      ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).ioW
        (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) x + 1)) := by
  have hw := ctx.hw64
  have hw192 := ctx.hw192
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hl1 := aEnc_bytes_length ℓ Pt 32 x.1
  have hl2 := aEnc_bytes_length ℓ Pt 32 x.2
  have hio : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).ioW
      (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) x =
      1 + ((x.1.length + 31) / 32 + 1) + ((x.2.length + 31) / 32 + 1) + 1 := rfl
  rw [hio]
  generalize (aEnc ℓ Pt (.bytes 32) x.1).length = A1 at hl1 hx1
  generalize (aEnc ℓ Pt (.bytes 32) x.2).length = A2 at hl2 hx2
  generalize x.1.length = L1 at hl1 ⊢
  generalize x.2.length = L2 at hl2 ⊢
  have hb : 32 * (1 + ((L1 + 31) / 32 + 1) + ((L2 + 31) / 32 + 1) + 1 + 1) ≤ n + 10 ^ 8 := by
    dsimp only [e0Blob] at hx1; omega
  generalize 1 + ((L1 + 31) / 32 + 1) + ((L2 + 31) / 32 + 1) + 1 = io at hb ⊢
  have hm : 32 * (16 * w * (io + 1)) ≤ 16 * w * (n + 2 ^ 20) + 2 ^ 39 := by
    nlinarith [Nat.mul_le_mul_left (16 * w) hb]
  show 16 * w * (io + 1) < 2 ^ w
  have hY : 16 * w * (n + 2 ^ 20) < 2 ^ w := hnW
  generalize 16 * w * (io + 1) = X at hm ⊢
  generalize 16 * w * (n + 2 ^ 20) = Y at hm hY
  generalize 2 ^ w = P at hY h2pow ⊢
  omega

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

private theorem u0_iteTT {c : Prop} [Decidable c] : if c then True else True := by
  split <;> trivial

private theorem u0_iteSome_lt {c : Prop} [Decidable c] {m j : ℕ}
    (h : (if c then some m else none) = some j) : j < m + 1 := by
  split at h
  · cases h; omega
  · cases h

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
        exact u0_bytesEq32_wf ctx _ hx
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
            u0_bytesEq32_ioFit ctx hℓ hnW _ hx hwE.2.2⟩, ?_⟩, ?_⟩,
            trivial, fitsW_of_lt64 hw (by decide), fitsW_of_lt64 hw (by omega)⟩
          all_goals (try simp only [true_and])
          all_goals exact u0_iteTT
        · simp only [u0FindRevBodyE, exprFitsW, Expr.eval, Expr.v0, Expr.v1, Expr.v2,
            env_get_zero, env_get_succ]
          exact ⟨⟨trivial, trivial⟩, trivial, fitsW_of_lt64 hw (by decide),
            fitsW_of_lt64 hw (by omega)⟩
      · rcases o with _ | j
        · refine ⟨rfl, fun j hj => ?_⟩
          simp only [u0FindRevBodyE, Expr.eval, Expr.v0, Expr.v1, Expr.v2, env_get_zero,
            env_get_succ] at hj
          exact u0_iteSome_lt hj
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
composes `SpkEpoch0InjRefuse.fw_inTransitScan`, `SpkDrSimDrRecv.ok_drReceiveC`, and
`SpkEpoch0GsBookkeeping.fw_e2eAcceptE`. -/
theorem u0DlGsArm_cert (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    {n q : ℕ} (hq : q < 2 ^ 40) (hℓ : ℓ < 10 ^ 6)
    (hnW : Fits w (16 * w * (n + 2 ^ 20))) :
    E0GsArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      (u0DlGsArmA ℓ Pt C K Dh encPt encT decT lam q)
      (fun a => (aEnc ℓ Pt (.bytes 32) a.2).length ≤ n)
      (SpkEpoch0InjRefuse.e0IjScanB ℓ q + SpkEpoch0InjArm.e0IjElseB ℓ n) := by
  intro e N hN he
  set ctx := e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hw64 := ctx.hw64
  have hw192 := ctx.hw192
  have hWFit : Fits w (16 * w * (n + 64)) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hnW
  let dlInT : Ty (e2eSig ℓ) := .prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))
  dsimp only [u0DlGsArmA, drDlArmC, liftCompCoins]
  refine ok_bind ctx
    (Qa := fun _ (v : (liftTy (Pt := Pt) dlInT).denote) =>
      E0GsFit ℓ Pt e N v.1 ∧ (aEnc ℓ Pt (.bytes 32) v.2.2).length ≤ n)
    (Bc := 0) (Bk := SpkEpoch0InjRefuse.e0IjScanB ℓ q + SpkEpoch0InjArm.e0IjElseB ℓ n)
    ?_ ?_ (by omega)
  · refine ok_noOpE ctx _ rfl fun ρ hP _ => ⟨⟨trivial, trivial⟩, ?_⟩
    rcases ρ with _ | ⟨⟨g, p, c⟩, _⟩
    exact hP
  refine ok_ite ctx _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True)
    (Bb := 0) (Bbody := SpkEpoch0InjRefuse.e0IjScanB ℓ q + SpkEpoch0InjArm.e0IjElseB ℓ n)
    ?_ ?_ ?_ (by omega)
  · exact ok_noOpE ctx _ rfl fun _ _ _ => ⟨trivial, by split <;> trivial⟩
  · refine ok_noOpE ctx _ rfl fun ρ hP _ => ⟨⟨⟨trivial, trivial, trivial⟩, trivial⟩, ?_⟩
    rcases ρ with _ | ⟨⟨g, p, c⟩, _⟩
    exact ⟨fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
      (by intro _ h; cases h) (by intro _ h; cases h), hP.1.2.1.mono (by omega) (by omega)⟩
  refine SpkDrSimCombinators.ok_caseOpt ctx _ _ _ (Pn := fun _ => True)
    (Qa := fun _ (r : (liftTy (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecTy ℓ)).denote) =>
      SpkEpoch0SimReach.E0RecFit ℓ Pt N r)
    (Be := SpkEpoch0InjRefuse.e0IjScanB ℓ q) (Bbody := SpkEpoch0InjArm.e0IjElseB ℓ n)
    ?_ ?_ ?_ (by omega)
  · refine SpkDrSimCombinators.ok_pureE ctx _ rfl rfl fun ρ hP _ => ?_
    rcases ρ with _ | ⟨⟨g, p, c⟩, ρ0⟩
    have hG : E0GsFit ℓ Pt e N g := hP.1.2.1
    have hc : (aEnc ℓ Pt (.bytes 32) c).length ≤ n := hP.1.2.2
    have hScan := SpkEpoch0InjRefuse.fw_inTransitScan ctx hq hℓ hnW
      (Γ := [dlInT, dlInT]) (.fst .v0) (otherE (.fst (.snd .v0))) (.snd (.snd .v0))
      (Env.cons (t := liftTy (Pt := Pt) dlInT) (g, (p, c)) ρ0)
      (Bg := 0) (Bp := 0) (Bc := 0)
      ⟨trivial, le_rfl⟩
      ⟨exprFitsW_of_u0ShapeOK _ _ rfl (fits_le40 hw64 (by
        simp only [u0ConstMax, liftExpr, otherE, Expr.v0]; norm_num)) _, le_rfl⟩
      ⟨trivial, le_rfl⟩
      (fun r hr => (hG.2.2.2.2.2.2.2.2.1 r hr).2.2.2) hc
    refine ⟨hScan.1, hScan.2.trans (by omega), ?_⟩
    cases hEv : (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (Γ := [dlInT, dlInT])
        (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eInTransitE q (.fst .v0)
          (otherE (.fst (.snd .v0))) (.snd (.snd .v0)))).eval
        (Env.cons (t := liftTy (Pt := Pt) dlInT) (g, (p, c)) ρ0) with
    | none => exact trivial
    | some r =>
        dsimp only [Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eInTransitE,
          e2eGsTrans, liftExpr, Expr.eval, Expr.v0, liftVar] at hEv
        exact hG.2.2.2.2.2.2.2.2.1 r (List.mem_of_mem_take (List.mem_of_find?_eq_some hEv))
  · refine ok_noOpE ctx _ rfl fun ρ hP _ => ⟨⟨⟨trivial, trivial, trivial⟩, trivial⟩, ?_⟩
    rcases ρ with _ | ⟨⟨g, p, c⟩, _⟩
    exact ⟨fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
      (by intro _ h; cases h) (by intro _ h; cases h), hP.1.1.2.1.mono (by omega) (by omega)⟩
  refine ok_bind ctx (Qa := fun _ _ => True) (Bc := 6)
    (Bk := 0 + 330 * n + 8192 * ℓ + 8 * 2 ^ 36) ctx.ok_draw256 ?_
    (by simp only [SpkEpoch0InjArm.e0IjElseB]; omega)
  refine ok_bind ctx
    (Qa := fun _ y => ∀ v, y = some v →
      SpkDrSimCombinators.GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
    (Bc := 0 + 330 * n + 8192 * ℓ + 8 * 2 ^ 36) (Bk := 0) ?_ ?_ (by omega)
  · refine SpkDrSimDrRecv.ok_drReceiveC ctx (epMax := e) (W_c := n)
      (fits_le40 hw64 (by omega)) (by omega) hWFit
      (SpkDrSimSpqr.coinE2ECompLift (coinOnlyIface ℓ Pt) rfl)
      (Γ := [CryptoVerification.E2E.Costed.BV256,
             Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecTy ℓ, dlInT, dlInT])
      (.pair (pGet (e2eGsSt (.fst .v2)) (.fst (.snd .v2))) (.pair (.snd (.snd .v2)) .v0)) ?_
    refine ok_noOpE ctx _ rfl fun ρ hP _ => ⟨?_, ?_⟩
    · exact exprFitsW_of_u0ShapeOK _ _ rfl (fits_le40 hw64 (by
        simp only [u0ConstMax, liftExpr, pGet, e2eGsSt, Expr.v0, Expr.v2, max_self]; norm_num)) _
    rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨g, p, c⟩, _⟩⟩⟩
    have hG : E0GsFit ℓ Pt e N g := hP.1.1.1.2.1
    refine ⟨?_, hP.1.1.1.2.2⟩
    cases p
    · exact hG.1
    · exact hG.2.1
  refine SpkDrSimCombinators.ok_caseOpt ctx _ _ _ (Pn := fun _ => True)
    (Qa := fun _ (v : (liftTy (Pt := Pt) (.prod CryptoVerification.E2E.Costed.GhostStT
        (.prod .nat (.prod .nat (CryptoVerification.E2E.Costed.PlainT (ℓ := ℓ)))))).denote) =>
      SpkDrSimCombinators.GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
    (Be := 0) (Bbody := 0) ?_ ?_ ?_ (by omega)
  · refine ok_noOpE ctx _ rfl fun ρ hP _ => ⟨trivial, ?_⟩
    rcases ρ with _ | ⟨y, _⟩
    cases y with
    | none => exact trivial
    | some v => exact hP.2 v rfl
  · refine ok_noOpE ctx _ rfl fun ρ hP _ => ⟨⟨⟨trivial, trivial, trivial⟩, trivial⟩, ?_⟩
    rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨g, _⟩, _⟩⟩⟩⟩
    exact ⟨fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
      (by intro _ h; cases h) (by intro _ h; cases h), hP.1.1.1.1.1.2.1.mono (by omega) (by omega)⟩
  · refine ok_noOpE ctx _ rfl fun ρ hP hEnv => ?_
    rcases ρ with _ | ⟨⟨st', t', i', m'⟩, _ | ⟨y, _ | ⟨rv, _ | ⟨r, _ | ⟨⟨g, p, c⟩, ρ0⟩⟩⟩⟩⟩
    have hG : E0GsFit ℓ Pt e N g := hP.1.1.1.1.1.2.1
    have hR : SpkEpoch0SimReach.E0RecFit ℓ Pt N r := hP.1.1.1.2
    have hst : SpkDrSimCombinators.GhostSnapTightW ℓ Pt (e + 1) st' := hP.2.1
    have hpi : r.1.2.2 ≤ N + 2 ^ 32 := hR.2.1.trans (Nat.le_add_right N (2 ^ 32))
    refine ⟨⟨⟨trivial, ⟨trivial, trivial,
      SpkEpoch0GsBookkeeping.fw_e2eChallContainsE ctx q (by omega) _ _ _ trivial trivial,
      by split <;> trivial⟩, trivial⟩,
      And.left (SpkEpoch0GsBookkeeping.fw_e2eAcceptE ctx q (by omega) _ _ _ _ _
        (by trivial) (by trivial) (by trivial) (by trivial) (N := N) (Nat.le_succ e)
        (by exact hG) (by exact hst) (by exact hR.1) (by exact hpi))⟩, ?_⟩
    refine ⟨?_, E0GsFit.mono (Pt := Pt) le_rfl (Nat.le_add_right N e0Grow)
      (And.right (SpkEpoch0GsBookkeeping.fw_e2eAcceptE ctx q (by omega) _ _ _ _ _
        (by trivial) (by trivial) (by trivial) (by trivial) (N := N) (Nat.le_succ e)
        (by exact hG) (by exact hst) (by exact hR.1) (by exact hpi)))⟩
    intro t
    refine smRBits_length_le_spkSessRespCap hw192 t _
      ⟨trivial, ⟨hEnv.1.2.1, hEnv.1.2.2.1, ?_⟩, trivial⟩
      (by intro _ h; cases h) (by intro _ h; cases h)
    dsimp only [liftExpr, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.smRRecvE,
      Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.recvResultAccE, Expr.eval,
      Expr.v0, liftVar, env_get_zero]
    split
    · exact trivial
    · exact hEnv.1.2.2.2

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
