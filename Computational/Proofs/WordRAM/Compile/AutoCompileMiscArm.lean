/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (parametric arm/assembly theorems & macros)
public import Computational.Proofs.WordRAM.Compile.PqResid1S
-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.SigArmPrelude
-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.AuthGlueH
-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ShcrSyncAH
-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRangeCutSplit
-- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs

/-!
# Shared Parametric Combinators & Macros for KeyInd/Auth Handler Arms (`AutoCompileMiscArm`)

Untrusted internal helper library factoring repeated 14-arm `KeyInd` (`Sig`/`Gdh`) and 12-arm
`Auth` (`Shcr`) dispatch/glue/assembly boilerplate across `Compile/{Sig,Gdh,Shcr}*.lean`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm

open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec RAMMacros)
open _root_.ReductionDsl (Ty Env Expr Comp Iface CostedReduction pqAtomicSig pqAtomicOps)
open _root_.SignalPqxdh (Setup QueryBudget keyIndSpec)
open _root_.SignalPqxdh.Costed (pqKeyIndCodec pqSigAndDdhIface pqAuthPrimIface authCodec PB)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface B)
open _root_.SignalPqxdh.Security.ReductionDsl (authStateTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (shcrStTy sendQTy pauseTy RS SCS letV)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy mapComp compRename tlSigDdhKeyInd tlAuthPrim aiAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (dispatchKeyIndQ wkRen1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (AuthKindFuels roBothAvlTy authSendQAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (liftAuthPrim1 shcrBaseArmC syncShcrShadowRespC shcrSendKC)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (liftSigDdhNoFgArm liftSigDdhSessArm)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.Phase (WidthOK InOK)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv aExpr EnvSat OpHooks Sat Shp Caps le_refl)
open Computational.Proofs.WordRAM.Compile.NatRangeReach (NatReach Shp.snd)
open Computational.Proofs.WordRAM.Compile.NatRangeCut
  (SOK sok_cons_le sok_out_le sok_caseOpt sok_ret sok_rename sok_caseSum)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (genIfHooks)
open Computational.Proofs.WordRAM.Compile.NatRangePq (pqOpHooks)
open Computational.Proofs.WordRAM.Compile.NatRangeUnif (Shp.unif caps_of_le unif_mono)
open Computational.Proofs.WordRAM.Compile.PqHeadlineT1 (FitsL)
open Computational.Proofs.WordRAM.Compile.PqHeadlineT1Wire (PqResid1W)
open Computational.Proofs.WordRAM.Compile.PqResid1S (PqResid1W.of_rangeSOKB)
open Computational.Proofs.WordRAM.Compile.SigArmPrelude (SigArmHyp)
open Computational.Proofs.WordRAM.Compile.AuthArmPrelude (AuthArmHyp)
open Computational.Proofs.WordRAM.Compile.AuthGlueH
  (sok_liftAuthPrim1_bind sok_shcrBaseArm sok_shcrGenSpkArm sok_wrapInl zero_le')
open Computational.Proofs.WordRAM.Compile.ShcrSyncAH (AuthArmHyp.shift sok_syncShcrShadowResp)

/-! ## §1. Parametric 14-arm KeyInd `PqResid1W` (`SigResid1SH` / `GdhResid1SH`) -/

section KeyIndResid

private theorem sok_wk1 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : Nat} {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty pqAtomicSig)} {X Y t : Ty pqAtomicSig} {p : Shp X} {x : Shp Y}
    {ε : AEnv Γ} {c : Comp pqAtomicOps I (X :: Γ) t} {U : Shp t} (h : SOK w enc A (.cons p ε) c U) :
    SOK w enc A (.cons p (.cons x ε)) (compRename wkRen1 c) U :=
  sok_rename wkRen1 (fun ρ' hρ' => match ρ', hρ' with
    | .cons a (.cons _ ρ), h3 => ⟨.cons a ρ, show EnvSat enc (.cons p ε) (.cons a ρ) from ⟨h3.1, h3.2.2⟩, fun v => by cases v <;> rfl⟩) h

theorem sok_dispatchKeyIndQ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : Nat} {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool} {A : AnsPred I}
    (H : OpHooks pqAtomicOps) (hH : H.Sound enc) (S : Setup)
    {Γ : List (Ty pqAtomicSig)} {R : Ty pqAtomicSig}
    (ε : AEnv Γ) (qE : Expr pqAtomicOps Γ ((pqKeyIndCodec S).Q)) (U : Shp R)
    (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14)
    (hq : (aExpr w H ε qE).2)
    (h1 : SOK w enc A (.cons (aExpr w H ε qE).1.1 ε) c1 U)
    (h2 : SOK w enc A (.cons (aExpr w H ε qE).1.2.1 ε) c2 U)
    (h3 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.1 ε) c3 U)
    (h4 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.1 ε) c4 U)
    (h5 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.1 ε) c5 U)
    (h6 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.1 ε) c6 U)
    (h7 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.1 ε) c7 U)
    (h8 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.1 ε) c8 U)
    (h9 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.1 ε) c9 U)
    (h10 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.1 ε) c10 U)
    (h11 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.2.1 ε) c11 U)
    (h12 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.2.2.1 ε) c12 U)
    (h13 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.2.2.2.1 ε) c13 U)
    (h14 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.2.2.2.2 ε) c14 U) :
    SOK w enc A ε (dispatchKeyIndQ S qE c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14) U := by
  unfold dispatchKeyIndQ
  exact sok_caseSum H hH hq h1
    (sok_caseSum H hH trivial (sok_wk1 h2)
    (sok_caseSum H hH trivial (sok_wk1 (sok_wk1 h3))
    (sok_caseSum H hH trivial (sok_wk1 (sok_wk1 (sok_wk1 h4)))
    (sok_caseSum H hH trivial (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 h5))))
    (sok_caseSum H hH trivial (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 h6)))))
    (sok_caseSum H hH trivial (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 h7))))))
    (sok_caseSum H hH trivial (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 h8)))))))
    (sok_caseSum H hH trivial (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 h9))))))))
    (sok_caseSum H hH trivial (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 h10)))))))))
    (sok_caseSum H hH trivial (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 h11))))))))))
    (sok_caseSum H hH trivial (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 h12)))))))))))
    (sok_caseSum H hH trivial (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 h13))))))))))))
    (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 (sok_wk1 h14))))))))))))))))))))))))

variable {w : Nat} {A : AnsPred pqSigAndDdhIface}

theorem keyInd_stepSOKH {S : Setup} {rIn aIn aOut out : Ty pqAtomicSig}
    (R : CostedReduction pqAtomicOps pqSigAndDdhIface (keyIndSpec S) (pqKeyIndCodec S) rIn aIn aOut out)
    (H : OpHooks pqAtomicOps) (hH : H.Sound sEnc)
    ⦃qE : Expr pqAtomicOps [R.σ, (pqKeyIndCodec S).Q] (pqKeyIndCodec S).Q⦄
    ⦃c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14⦄
    (hdef : R.handle = dispatchKeyIndQ S qE c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14)
    (ε : AEnv [R.σ, (pqKeyIndCodec S).Q]) (U : Shp (.prod (pqKeyIndCodec S).R R.σ))
    (hq : (aExpr w H ε qE).2)
    (h1 : SOK w sEnc A (.cons (aExpr w H ε qE).1.1 ε) c1 U)
    (h2 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.1 ε) c2 U)
    (h3 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.1 ε) c3 U)
    (h4 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.2.1 ε) c4 U)
    (h5 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.2.2.1 ε) c5 U)
    (h6 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.1 ε) c6 U)
    (h7 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.1 ε) c7 U)
    (h8 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.1 ε) c8 U)
    (h9 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.1 ε) c9 U)
    (hRo : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.1 ε) c10 U)
    (h11 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.2.1 ε) c11 U)
    (h12 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.2.2.1 ε) c12 U)
    (h13 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.2.2.2.1 ε) c13 U)
    (h14 : SOK w sEnc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.2.2.2.2 ε) c14 U) :
    SOK w sEnc A ε R.handle U := by
  rw [hdef]
  exact sok_dispatchKeyIndQ H hH S ε qE U c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 hq
    h1 h2 h3 h4 h5 h6 h7 h8 h9 hRo h11 h12 h13 h14

theorem keyInd_armGlueH ⦃Γ : List (Ty pqAtomicSig)⦄ ⦃a t : Ty pqAtomicSig⦄ ⦃ε : AEnv Γ⦄
    ⦃c : Comp pqAtomicOps pqSigAndDdhIface (a :: Γ) t⦄ ⦃s P : Shp a⦄ ⦃U' U : Shp t⦄
    (hP : Shp.Le a s P) (hU : Shp.Le t U' U) (h : SOK w sEnc A (.cons P ε) c U') :
    SOK w sEnc A (.cons s ε) c U :=
  sok_out_le hU (sok_cons_le hP h)

theorem keyInd_pqResid1H {S : Setup} {rIn aIn out : Ty pqAtomicSig}
    (R : CostedReduction pqAtomicOps pqSigAndDdhIface (keyIndSpec S) (pqKeyIndCodec S) rIn aIn .bool out)
    (H : OpHooks pqAtomicOps) (hH : H.Sound sEnc)
    ⦃M : RAMMacros⦄ ⦃Q_in : (keyIndSpec S).Domain → Prop⦄ ⦃E : ExtCode pqAtomicOps⦄
    ⦃EC : ExtCodeC pqAtomicOps pqSigAndDdhIface⦄ ⦃cc : CodecCode pqAtomicSig⦄
    ⦃HB xI xS xF Δ : Nat⦄ ⦃x : rIn.denote⦄ ⦃qFuel Wb L Kb : Nat⦄
    (σA : Nat → Shp R.σ) (xA : Shp rIn) (qA : Shp (pqKeyIndCodec S).Q)
    (bA : Shp Ty.bool) (Ur : Shp (pqKeyIndCodec S).R) (Uo : Shp out)
    ⦃qE : Expr pqAtomicOps [R.σ, (pqKeyIndCodec S).Q] (pqKeyIndCodec S).Q⦄
    ⦃c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14⦄
    (hdef : R.handle = dispatchKeyIndQ S qE c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14)
    (hInit : ∃ U, SOK w sEnc A (.cons xA .nil) R.init U ∧ Shp.Le R.σ (Shp.snd U) (σA 0))
    (hFin : ∀ k, k ≤ qFuel → SOK w sEnc A (.cons (σA k) (.cons bA .nil)) R.finish Uo)
    (hq : ∀ k, k < qFuel → (aExpr w H (.cons (σA k) (.cons qA .nil)) qE).2)
    (h1 : ∀ k, k < qFuel → SOK w sEnc A (.cons (aExpr w H (.cons (σA k) (.cons qA .nil)) qE).1.1 (.cons (σA k) (.cons qA .nil))) c1 (show Shp (.prod (pqKeyIndCodec S).R R.σ) from (Ur, σA (k + 1))))
    (h2 : ∀ k, k < qFuel → SOK w sEnc A (.cons (aExpr w H (.cons (σA k) (.cons qA .nil)) qE).1.2.1 (.cons (σA k) (.cons qA .nil))) c2 (show Shp (.prod (pqKeyIndCodec S).R R.σ) from (Ur, σA (k + 1))))
    (h3 : ∀ k, k < qFuel → SOK w sEnc A (.cons (aExpr w H (.cons (σA k) (.cons qA .nil)) qE).1.2.2.1 (.cons (σA k) (.cons qA .nil))) c3 (show Shp (.prod (pqKeyIndCodec S).R R.σ) from (Ur, σA (k + 1))))
    (h4 : ∀ k, k < qFuel → SOK w sEnc A (.cons (aExpr w H (.cons (σA k) (.cons qA .nil)) qE).1.2.2.2.1 (.cons (σA k) (.cons qA .nil))) c4 (show Shp (.prod (pqKeyIndCodec S).R R.σ) from (Ur, σA (k + 1))))
    (h5 : ∀ k, k < qFuel → SOK w sEnc A (.cons (aExpr w H (.cons (σA k) (.cons qA .nil)) qE).1.2.2.2.2.1 (.cons (σA k) (.cons qA .nil))) c5 (show Shp (.prod (pqKeyIndCodec S).R R.σ) from (Ur, σA (k + 1))))
    (h6 : ∀ k, k < qFuel → SOK w sEnc A (.cons (aExpr w H (.cons (σA k) (.cons qA .nil)) qE).1.2.2.2.2.2.1 (.cons (σA k) (.cons qA .nil))) c6 (show Shp (.prod (pqKeyIndCodec S).R R.σ) from (Ur, σA (k + 1))))
    (h7 : ∀ k, k < qFuel → SOK w sEnc A (.cons (aExpr w H (.cons (σA k) (.cons qA .nil)) qE).1.2.2.2.2.2.2.1 (.cons (σA k) (.cons qA .nil))) c7 (show Shp (.prod (pqKeyIndCodec S).R R.σ) from (Ur, σA (k + 1))))
    (h8 : ∀ k, k < qFuel → SOK w sEnc A (.cons (aExpr w H (.cons (σA k) (.cons qA .nil)) qE).1.2.2.2.2.2.2.2.1 (.cons (σA k) (.cons qA .nil))) c8 (show Shp (.prod (pqKeyIndCodec S).R R.σ) from (Ur, σA (k + 1))))
    (h9 : ∀ k, k < qFuel → SOK w sEnc A (.cons (aExpr w H (.cons (σA k) (.cons qA .nil)) qE).1.2.2.2.2.2.2.2.2.1 (.cons (σA k) (.cons qA .nil))) c9 (show Shp (.prod (pqKeyIndCodec S).R R.σ) from (Ur, σA (k + 1))))
    (hRo : ∀ k, k < qFuel → SOK w sEnc A (.cons (aExpr w H (.cons (σA k) (.cons qA .nil)) qE).1.2.2.2.2.2.2.2.2.2.1 (.cons (σA k) (.cons qA .nil))) c10 (show Shp (.prod (pqKeyIndCodec S).R R.σ) from (Ur, σA (k + 1))))
    (h11 : ∀ k, k < qFuel → SOK w sEnc A (.cons (aExpr w H (.cons (σA k) (.cons qA .nil)) qE).1.2.2.2.2.2.2.2.2.2.2.1 (.cons (σA k) (.cons qA .nil))) c11 (show Shp (.prod (pqKeyIndCodec S).R R.σ) from (Ur, σA (k + 1))))
    (h12 : ∀ k, k < qFuel → SOK w sEnc A (.cons (aExpr w H (.cons (σA k) (.cons qA .nil)) qE).1.2.2.2.2.2.2.2.2.2.2.2.1 (.cons (σA k) (.cons qA .nil))) c12 (show Shp (.prod (pqKeyIndCodec S).R R.σ) from (Ur, σA (k + 1))))
    (h13 : ∀ k, k < qFuel → SOK w sEnc A (.cons (aExpr w H (.cons (σA k) (.cons qA .nil)) qE).1.2.2.2.2.2.2.2.2.2.2.2.2.1 (.cons (σA k) (.cons qA .nil))) c13 (show Shp (.prod (pqKeyIndCodec S).R R.σ) from (Ur, σA (k + 1))))
    (h14 : ∀ k, k < qFuel → SOK w sEnc A (.cons (aExpr w H (.cons (σA k) (.cons qA .nil)) qE).1.2.2.2.2.2.2.2.2.2.2.2.2.2 (.cons (σA k) (.cons qA .nil))) c14 (show Shp (.prod (pqKeyIndCodec S).R R.σ) from (Ur, σA (k + 1))))
    (hx : Sat sEnc rIn xA x) (hQ : ∀ t, Q_in t → Sat sEnc (pqKeyIndCodec S).Q qA ((pqKeyIndCodec S).qenc t))
    (hb : ∀ b' : Ty.bool.denote, Sat sEnc Ty.bool bA b')
    (hUr : ∀ v, Sat sEnc (pqKeyIndCodec S).R Ur v → FitsL Wb L (pqKeyIndCodec S).R v)
    (hUo : ∀ v, Sat sEnc out Uo v → FitsL Wb L out v)
    (envInit : ∃ W0, W0 ≤ Wb ∧ Env.Fits W0 (.cons x .nil))
    (envStep : ∀ k (s : R.σ.denote) t, k < qFuel → Sat sEnc R.σ (σA k) s → Q_in t →
      ∃ W0, W0 ≤ Wb ∧ Env.Fits W0 (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))
    (envFin : ∀ k (s : R.σ.denote) (b' : Ty.bool.denote), k ≤ qFuel →
      Sat sEnc R.σ (σA k) s → ∃ W0, W0 ≤ Wb ∧ Env.Fits W0 (.cons s (.cons b' .nil)))
    (width : WidthOK w HB Δ qFuel cc.tS)
    (ΔInit : cc.tD + (35 * R.init.cost + xI) ≤ Δ)
    (ΔStep : cc.tD + (35 * R.handle.cost + xS) ≤ Δ)
    (ΔFin : cc.tD + (35 * R.finish.cost + xF) ≤ Δ)
    (inX : ValFitsW w sEnc rIn x ∧ InOK w HB (@BitCodec.encode _ (rIn.wordCodec w) x))
    (blobInit : Ty.BaseFits Kb rIn x)
    (blobStep : ∀ k (s : R.σ.denote) t, k < qFuel → Sat sEnc R.σ (σA k) s → Q_in t →
      R.σ.BaseFits Kb s ∧ (pqKeyIndCodec S).Q.BaseFits Kb ((pqKeyIndCodec S).qenc t))
    (blobFin : ∀ k (s : R.σ.denote) (b' : (Ty.bool : Ty pqAtomicSig).denote), k ≤ qFuel → Sat sEnc R.σ (σA k) s →
      R.σ.BaseFits Kb s ∧ (Ty.bool : Ty pqAtomicSig).BaseFits Kb b') :
    PqResid1W w M A Q_in E EC R cc HB xI xS xF Δ (NatReach sEnc R qFuel σA) x qFuel Wb L Kb :=
  PqResid1W.of_rangeSOKB σA xA qA bA Ur Uo
    { init := hInit
      step := fun k hk => keyInd_stepSOKH R H hH hdef _ _ (hq k hk) (h1 k hk) (h2 k hk) (h3 k hk)
        (h4 k hk) (h5 k hk) (h6 k hk) (h7 k hk) (h8 k hk) (h9 k hk) (hRo k hk) (h11 k hk)
        (h12 k hk) (h13 k hk) (h14 k hk)
      fin := hFin }
    hx hQ hb hUr hUo envInit envStep envFin width ΔInit ΔStep ΔFin inX blobInit blobStep blobFin

end KeyIndResid

/-! ## §2. Shared arithmetic & uniform `Caps` helpers -/

theorem arm_stepLe (k q δ : Nat) (hk : k < q) (B0 : Nat) : B0 + k * δ + δ ≤ B0 + q * δ := by
  have := Nat.mul_le_mul_right δ (show k + 1 ≤ q from hk); rw [Nat.succ_mul] at this; omega

theorem arm_stepEq (k δ B0 : Nat) : B0 + k * δ + δ ≤ B0 + (k + 1) * δ := by
  rw [Nat.succ_mul]; omega

theorem keyInd_outLe (cap : pqAtomicSig.Base → Nat → Nat)
    (hm : ∀ x B B', B ≤ B' → cap x B ≤ cap x B')
    (S : Setup) (stTy : Ty pqAtomicSig) (Bk0 Nk0 δ qFuel k : Nat) (hk : k < qFuel) :
    Shp.Le (.prod (pqKeyIndCodec S).R stTy)
      (Shp.unif cap (Bk0 + k * δ + δ) (Nk0 + k * δ + δ) (.prod (pqKeyIndCodec S).R stTy))
      (Shp.unif cap (Bk0 + qFuel * δ) (Nk0 + qFuel * δ) (pqKeyIndCodec S).R,
       Shp.unif cap (Bk0 + (k + 1) * δ) (Nk0 + (k + 1) * δ) stTy) :=
  ⟨unif_mono cap hm (arm_stepLe k qFuel δ hk Bk0) (arm_stepLe k qFuel δ hk Nk0) _,
   unif_mono cap hm (arm_stepEq k δ Bk0) (arm_stepEq k δ Nk0) _⟩

theorem auth_caps_unif {w : Nat} {cap : pqAtomicSig.Base → Nat → Nat} {B_A : Nat}
    {S : Setup} {b : QueryBudget} {Bp Np Bk Nk δ Bm Nm Kio : Nat}
    (h : AuthArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio)
    (t : Ty pqAtomicSig) (ht : Computational.Proofs.WordRAM.Compile.NatRangeUnif.Ty.maxW
      Computational.Proofs.WordRAM.Compile.NatRangePq.pbW t ≤ 65536)
    {B' N' : Nat} (hB : B' ≤ Bm) (hN : N' ≤ Nm) :
    Caps w t (Shp.unif cap B' N' t) :=
  caps_of_le w _ _ _ (unif_mono cap h.hm hB hN _) (h.hCM t ht)

/-! ## §3. Parametric `Shcr` Pre/Post Arm Combinators -/

theorem shcr_preWrapInl_unif (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat)
    (S : Setup) (b : QueryBudget) (Bp Np Bk Nk δ Bm Nm Kio : Nat)
    (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (A : AnsPred pqAuthPrimIface)
    (h : AuthArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio)
    (hH : (pqOpHooks cap).Sound enc)
    {Γ : List (Ty pqAtomicSig)} {ε : AEnv Γ}
    {m : Comp pqAtomicOps pqAuthPrimIface Γ
      (.prod _root_.SignalPqxdh.Costed.authRT (.prod (embedTy shcrStTy) roBothAvlTy))}
    (hm : SOK w enc A ε m
      (Shp.unif cap (Bk + δ) (Nk + δ)
        (.prod _root_.SignalPqxdh.Costed.authRT (.prod (embedTy shcrStTy) roBothAvlTy)))) :
    SOK w enc A ε
      ((Comp.bind m (.ret (.inl .v0))) :
        Comp pqAtomicOps pqAuthPrimIface Γ
          (.sum (.prod _root_.SignalPqxdh.Costed.authRT (.prod (embedTy shcrStTy) roBothAvlTy))
            (.prod (PB 1568) (.prod (embedTy pauseTy) (.prod (embedTy shcrStTy) roBothAvlTy)))))
      (Shp.unif cap (Bk + δ) (Nk + δ)
        (.sum (.prod _root_.SignalPqxdh.Costed.authRT (.prod (embedTy shcrStTy) roBothAvlTy))
          (.prod (PB 1568) (.prod (embedTy pauseTy) (.prod (embedTy shcrStTy) roBothAvlTy))))) :=
  sok_wrapInl (pqOpHooks cap) hH
    (Shp.unif cap (Bk + δ) (Nk + δ)
      (.prod _root_.SignalPqxdh.Costed.authRT (.prod (embedTy shcrStTy) roBothAvlTy)))
    (Shp.unif cap (Bk + δ) (Nk + δ)
      (.prod (PB 1568) (.prod (embedTy pauseTy) (.prod (embedTy shcrStTy) roBothAvlTy))))
    (auth_caps_unif h _ (by decide) (by have := h.hBk; omega) (by have := h.hNk; omega)) hm

theorem shcr_postBase_unif (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat)
    (S : Setup) (b : QueryBudget) (Bp Np Bk Nk δ Bm Nm Kio : Nat)
    (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (A : AnsPred pqAuthPrimIface)
    (h : AuthArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio)
    (hH : (pqOpHooks cap).Sound enc)
    {arg : Ty pqSig}
    (hArgW : Computational.Proofs.WordRAM.Compile.NatRangeUnif.Ty.maxW
      Computational.Proofs.WordRAM.Compile.NatRangePq.pbW (embedTy (.prod authStateTy arg)) ≤ 65536)
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₂ Δ],
      _root_.ReductionDsl.Var Γ₁ authStateTy → _root_.ReductionDsl.Var Γ₂ arg →
      Comp pqxdhOps pqPrimIface Δ RS)
    (hLeg : SOK w enc A (.cons (Shp.unif cap Bk Nk (embedTy (.prod authStateTy arg))) .nil)
      (mapComp tlAuthPrim
        ((_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun st =>
         _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
         step st x) : Comp pqxdhOps pqPrimIface [.prod authStateTy arg] RS) :
        Comp pqAtomicOps pqAuthPrimIface [embedTy (.prod authStateTy arg)] _)
      (Shp.unif cap (Bk + δ) (Nk + δ) (embedTy RS)))
    (q : Shp (authCodec S).Q) :
    SOK w enc A
      (.cons (Shp.unif cap Bp Np (embedTy arg))
        (.cons (Shp.unif cap Bk Nk (.prod (embedTy shcrStTy) roBothAvlTy)) (.cons q .nil)))
      ((shcrBaseArmC (S := S) step) :
        Comp pqAtomicOps pqAuthPrimIface [embedTy arg, .prod (embedTy shcrStTy) roBothAvlTy, (authCodec S).Q]
          (.prod _root_.SignalPqxdh.Costed.authRT (.prod (embedTy shcrStTy) roBothAvlTy)))
      (Shp.unif cap (Bk + δ) (Nk + δ)
        (.prod _root_.SignalPqxdh.Costed.authRT (.prod (embedTy shcrStTy) roBothAvlTy))) := by
  refine sok_cons_le (s' := Shp.unif cap Bk Nk (embedTy arg))
    (unif_mono cap h.hm h.hBp h.hNp (embedTy arg)) ?_
  refine sok_out_le ?_
    (sok_shcrBaseArm (pqOpHooks cap) hH S step
      (Shp.unif cap Bk Nk (embedTy arg))
      (Shp.unif cap Bk Nk (embedTy shcrStTy))
      (Shp.unif cap Bk Nk roBothAvlTy)
      (Shp.unif cap (Bk + δ) (Nk + δ) (embedTy RS))
      (auth_caps_unif h _ hArgW (by have := h.hBk; omega) (by have := h.hNk; omega))
      (auth_caps_unif h _ (by decide) (by have := h.hBk; omega) (by have := h.hNk; omega)) hLeg)
  exact ⟨le_refl _ _, ⟨⟨le_refl _ _, unif_mono cap h.hm (by omega) (by omega) _⟩,
    unif_mono cap h.hm (by omega) (by omega) _⟩⟩

theorem shcr_postGenSpk_unif (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat)
    (S : Setup) (b : QueryBudget) (Bp Np Bk Nk δ Bm Nm Kio : Nat)
    (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (A : AnsPred pqAuthPrimIface)
    (h : AuthArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio)
    (hH : (pqOpHooks cap).Sound enc)
    {c : Comp pqxdhOps pqPrimIface [.prod shcrStTy (.prod .nat .nat)] SCS}
    (hLeg : SOK w enc A (.cons (Shp.unif cap Bk Nk (embedTy (.prod shcrStTy (.prod .nat .nat)))) .nil)
      (mapComp tlAuthPrim c) (Shp.unif cap (Bk + δ) (Nk + δ) (embedTy SCS)))
    (q : Shp (authCodec S).Q) :
    SOK w enc A
      (.cons (Shp.unif cap Bp Np (.prod .nat .nat))
        (.cons (Shp.unif cap Bk Nk (.prod (embedTy shcrStTy) roBothAvlTy)) (.cons q .nil)))
      ((.bind (liftAuthPrim1 c (.pair (.fst .v1) .v0))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2))))) :
        Comp pqAtomicOps pqAuthPrimIface [.prod .nat .nat, .prod (embedTy shcrStTy) roBothAvlTy, (authCodec S).Q]
          (.prod _root_.SignalPqxdh.Costed.authRT (.prod (embedTy shcrStTy) roBothAvlTy)))
      (Shp.unif cap (Bk + δ) (Nk + δ)
        (.prod _root_.SignalPqxdh.Costed.authRT (.prod (embedTy shcrStTy) roBothAvlTy))) := by
  refine sok_cons_le (s' := Shp.unif cap Bk Nk (embedTy (.prod .nat .nat)))
    (unif_mono cap h.hm h.hBp h.hNp (embedTy (.prod .nat .nat))) ?_
  refine sok_out_le ?_
    (sok_shcrGenSpkArm (pqOpHooks cap) hH
      (Shp.unif cap Bk Nk (embedTy (.prod .nat .nat)))
      (Shp.unif cap Bk Nk (embedTy shcrStTy))
      (Shp.unif cap Bk Nk roBothAvlTy)
      (Shp.unif cap (Bk + δ) (Nk + δ) (embedTy SCS))
      (auth_caps_unif h _ (by decide) (by have := h.hBk; omega) (by have := h.hNk; omega))
      (auth_caps_unif h _ (by decide) (by have := h.hBk; omega) (by have := h.hNk; omega)) hLeg)
  exact ⟨le_refl _ _, ⟨le_refl _ _, unif_mono cap h.hm (by omega) (by omega) _⟩⟩

theorem shcr_postSess_unif (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat)
    (S : Setup) (b : QueryBudget) (Bp Np Bk Nk δ Bm Nm Kio : Nat)
    (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (A : AnsPred pqAuthPrimIface)
    (h : AuthArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio)
    (E : Nat) (hE : 16384 ≤ E) (hEδ : 131072 * E ≤ δ)
    (hH : (pqOpHooks cap).Sound enc)
    (hS : (genIfHooks pqAuthPrimIface cap B_A).SmpSound enc)
    (hA : (genIfHooks pqAuthPrimIface cap B_A).AnsSound enc A)
    {qTy : Ty pqSig}
    (hQW : Computational.Proofs.WordRAM.Compile.NatRangeUnif.Ty.maxW
      Computational.Proofs.WordRAM.Compile.NatRangePq.pbW (embedTy (.prod shcrStTy qTy)) ≤ 65536)
    {c : Comp pqxdhOps pqPrimIface [.prod shcrStTy qTy] SCS}
    (hLeg : AuthArmHyp w cap B_A S b Bp Np Bk Nk (65536 * E) Bm Nm Kio →
      SOK w enc A (.cons (Shp.unif cap Bk Nk (embedTy (.prod shcrStTy qTy))) .nil)
        (mapComp tlAuthPrim c) (Shp.unif cap (Bk + 65536 * E) (Nk + 65536 * E) (embedTy SCS)))
    (q : Shp (authCodec S).Q) :
    SOK w enc A
      (.cons (Shp.unif cap Bp Np (embedTy qTy))
        (.cons (Shp.unif cap Bk Nk (.prod (embedTy shcrStTy) roBothAvlTy)) (.cons q .nil)))
      ((.bind (liftAuthPrim1 c (.pair (.fst .v1) .v0))
        (syncShcrShadowRespC (AuthKindFuels.ofBudget S b).K_cap .v0 (.snd .v2))) :
        Comp pqAtomicOps pqAuthPrimIface
          [embedTy qTy, .prod (embedTy shcrStTy) roBothAvlTy, (authCodec S).Q]
          (.prod _root_.SignalPqxdh.Costed.authRT (.prod (embedTy shcrStTy) roBothAvlTy)))
      (Shp.unif cap (Bk + δ) (Nk + δ)
        (.prod _root_.SignalPqxdh.Costed.authRT (.prod (embedTy shcrStTy) roBothAvlTy))) := by
  let δ₁ := 65536 * E
  let δ₂ := δ - δ₁
  have h1 : AuthArmHyp w cap B_A S b Bp Np Bk Nk δ₁ Bm Nm Kio := by
    simpa only [Nat.add_zero] using AuthArmHyp.shift h (d := 0) (δ' := δ₁) (by omega) (by omega)
  have h2 : AuthArmHyp w cap B_A S b Bp Np (Bk + δ₁) (Nk + δ₁) δ₂ Bm Nm Kio :=
    AuthArmHyp.shift h (d := δ₁) (δ' := δ₂) (by omega) (by omega)
  refine sok_cons_le (s' := Shp.unif cap Bk Nk (embedTy qTy))
    (unif_mono cap h.hm h.hBp h.hNp (embedTy qTy)) ?_
  refine sok_out_le (unif_mono cap h.hm (show Bk + δ₁ + δ₂ ≤ Bk + δ by omega)
    (show Nk + δ₁ + δ₂ ≤ Nk + δ by omega) _) ?_
  refine sok_liftAuthPrim1_bind (pqOpHooks cap) hH
    (Shp.unif cap Bk Nk (embedTy (.prod shcrStTy qTy)))
    (Shp.unif cap (Bk + δ₁) (Nk + δ₁) (embedTy SCS))
    ⟨trivial, trivial⟩ (le_refl _ _)
    (auth_caps_unif h _ hQW (by have := h.hBk; omega) (by have := h.hNk; omega))
    (hLeg h1)
    (auth_caps_unif h _ (by decide) (by have := h.hBk; omega) (by have := h.hNk; omega)) ?_
  exact sok_syncShcrShadowResp w cap B_A S b Bp Np (Bk + δ₁) (Nk + δ₁) δ₂ Bm Nm Kio enc A h2
    E hE (by omega) hH hS hA .v0 (.snd .v2) ⟨trivial, trivial⟩
    ⟨le_refl _ _, unif_mono cap h.hm (by omega) (by omega) roBothAvlTy⟩

theorem shcr_preSend_unif (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat)
    (S : Setup) (b : QueryBudget) (Bp Np Bk Nk δ Bm Nm Kio : Nat)
    (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (A : AnsPred pqAuthPrimIface)
    (h : AuthArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio)
    (E : Nat) (hE : 16384 ≤ E) (hEδ : 131072 * E ≤ δ)
    (hH : (pqOpHooks cap).Sound enc)
    (hS : (genIfHooks pqAuthPrimIface cap B_A).SmpSound enc)
    (hA : (genIfHooks pqAuthPrimIface cap B_A).AnsSound enc A)
    (useOpk : Bool)
    (hPause : AuthArmHyp w cap B_A S b Bp Np Bk Nk (65536 * E) Bm Nm Kio →
      SOK w enc A (.cons (Shp.unif cap Bk Nk (embedTy (.prod shcrStTy sendQTy))) .nil)
        (mapComp tlAuthPrim
          ((_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
           _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
           _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV
             (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.tryPauseC S
               (AuthKindFuels.ofBudget S b).K_on useOpk s x) fun p =>
           .ret (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.eCaseOpt
             (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v p) .noneE fun d =>
             .someE (.pair (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.buPqspkB
               (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.pdBu
                 (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v d)))
               (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v d)))) :
            Comp pqxdhOps pqPrimIface [.prod shcrStTy sendQTy] (.opt (.prod (B 1568) pauseTy))) :
          Comp pqAtomicOps pqAuthPrimIface [embedTy (.prod shcrStTy sendQTy)] _)
        (Shp.unif cap (Bk + 65536 * E) (Nk + 65536 * E) (embedTy (.opt (.prod (B 1568) pauseTy)))))
    (hSend : AuthArmHyp w cap B_A S b Bp Np Bk Nk (65536 * E) Bm Nm Kio →
      SOK w enc A (.cons (Shp.unif cap Bk Nk (embedTy (.prod shcrStTy sendQTy))) .nil)
        (mapComp tlAuthPrim
          ((_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
           _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
           shcrSendKC S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro useOpk s x) :
            Comp pqxdhOps pqPrimIface [.prod shcrStTy sendQTy] SCS) :
          Comp pqAtomicOps pqAuthPrimIface [embedTy (.prod shcrStTy sendQTy)] _)
        (Shp.unif cap (Bk + 65536 * E) (Nk + 65536 * E) (embedTy SCS)))
    (q : Shp (authCodec S).Q) :
    SOK w enc A
      (.cons (Shp.unif cap Bp Np authSendQAtomicTy)
        (.cons (Shp.unif cap Bk Nk (.prod (embedTy shcrStTy) roBothAvlTy)) (.cons q .nil)))
      ((.bind (liftAuthPrim1
          (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
           _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
           _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV
             (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.tryPauseC S
               (AuthKindFuels.ofBudget S b).K_on useOpk s x) fun p =>
           .ret (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.eCaseOpt
             (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v p) .noneE fun d =>
             .someE (.pair (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.buPqspkB
               (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.pdBu
                 (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v d)))
               (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v d))))
          (.pair (.fst .v1) .v0))
        (.caseOpt .v0
          (.bind (.bind (liftAuthPrim1
              (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
               _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
               shcrSendKC S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro useOpk s x)
              (.pair (.fst .v2) .v1))
            (syncShcrShadowRespC (AuthKindFuels.ofBudget S b).K_cap .v0 (.snd .v3)))
            (.ret (.inl .v0)))
          (.ret (.inr (.pair (.fst .v0) (.pair (.snd .v0) .v3)))))) :
        Comp pqAtomicOps pqAuthPrimIface
          [authSendQAtomicTy, .prod (embedTy shcrStTy) roBothAvlTy, (authCodec S).Q]
          (.sum (.prod _root_.SignalPqxdh.Costed.authRT (.prod (embedTy shcrStTy) roBothAvlTy))
            (.prod (PB 1568) (.prod (embedTy pauseTy) (.prod (embedTy shcrStTy) roBothAvlTy)))))
      (Shp.unif cap (Bk + δ) (Nk + δ)
        (.sum (.prod _root_.SignalPqxdh.Costed.authRT (.prod (embedTy shcrStTy) roBothAvlTy))
          (.prod (PB 1568) (.prod (embedTy pauseTy) (.prod (embedTy shcrStTy) roBothAvlTy))))) := by
  let δ₁ := 65536 * E
  let δ₂ := δ - δ₁
  have h1 : AuthArmHyp w cap B_A S b Bp Np Bk Nk δ₁ Bm Nm Kio := by
    simpa only [Nat.add_zero] using AuthArmHyp.shift h (d := 0) (δ' := δ₁) (by omega) (by omega)
  have h2 : AuthArmHyp w cap B_A S b Bp Np (Bk + δ₁) (Nk + δ₁) δ₂ Bm Nm Kio :=
    AuthArmHyp.shift h (d := δ₁) (δ' := δ₂) (by omega) (by omega)
  refine sok_cons_le (s' := Shp.unif cap Bk Nk authSendQAtomicTy)
    (unif_mono cap h.hm h.hBp h.hNp authSendQAtomicTy) ?_
  refine sok_liftAuthPrim1_bind (pqOpHooks cap) hH
    (Shp.unif cap Bk Nk (embedTy (.prod shcrStTy sendQTy)))
    (Shp.unif cap (Bk + δ₁) (Nk + δ₁) (embedTy (.opt (.prod (B 1568) pauseTy))))
    ⟨trivial, trivial⟩ (le_refl _ _)
    (auth_caps_unif h _ (by decide) (by have := h.hBk; omega) (by have := h.hNk; omega))
    (hPause h1)
    (auth_caps_unif h _ (by decide) (by have := h.hBk; omega) (by have := h.hNk; omega)) ?_
  refine sok_caseOpt (pqOpHooks cap) hH trivial ?_ ?_
  · refine shcr_preWrapInl_unif w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio enc A h hH ?_
    refine sok_out_le (unif_mono cap h.hm (show Bk + δ₁ + δ₂ ≤ Bk + δ by omega)
      (show Nk + δ₁ + δ₂ ≤ Nk + δ by omega) _) ?_
    refine sok_liftAuthPrim1_bind (pqOpHooks cap) hH
      (Shp.unif cap Bk Nk (embedTy (.prod shcrStTy sendQTy)))
      (Shp.unif cap (Bk + δ₁) (Nk + δ₁) (embedTy SCS))
      ⟨trivial, trivial⟩ (le_refl _ _)
      (auth_caps_unif h _ (by decide) (by have := h.hBk; omega) (by have := h.hNk; omega))
      (hSend h1)
      (auth_caps_unif h _ (by decide) (by have := h.hBk; omega) (by have := h.hNk; omega)) ?_
    exact sok_syncShcrShadowResp w cap B_A S b Bp Np (Bk + δ₁) (Nk + δ₁) δ₂ Bm Nm Kio enc A h2
      E hE (by omega) hH hS hA .v0 (.snd .v3) ⟨trivial, trivial⟩
      ⟨le_refl _ _, unif_mono cap h.hm (by omega) (by omega) roBothAvlTy⟩
  · refine sok_ret (pqOpHooks cap) hH ⟨trivial, ⟨trivial, trivial⟩⟩ ⟨zero_le' _ _, ?_⟩
    exact ⟨unif_mono cap h.hm (by omega) (by omega) (PB 1568),
      ⟨unif_mono cap h.hm (by omega) (by omega) (embedTy pauseTy),
       unif_mono cap h.hm (by omega) (by omega) (.prod (embedTy shcrStTy) roBothAvlTy)⟩⟩

/-! ## §4. Command Macros for Repeated `sok_split` and Assembly Arm Theorems -/

/-- Emit a `sok_split` arm theorem for `SigArmsSmall`/`SigArmsSessH`/`GdhArmsSmallH`/`GdhArmsSessH`. -/
macro "sig_sok_arm" name:ident stTy:term:max payTy:term:max outTy:term:max leg:term:max : command => do
  let S := Lean.mkIdent `S; let b := Lean.mkIdent `b
  `(
  sok_split $name (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat) ($S : Setup) ($b : QueryBudget)
      (Bp Np Bk Nk δ Bm Nm Kio : Nat)
      (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
      (A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred pqSigAndDdhIface)
      (h : SigArmHyp w cap B_A $S $b Bp Np Bk Nk δ Bm Nm Kio)
      (E : Nat) (hE : 1024 ≤ E) (hEδ : 65536 * E ≤ δ)
      (hH : (pqOpHooks cap).Sound enc)
      (hS : (genIfHooks pqSigAndDdhIface cap B_A).SmpSound enc)
      (hA : (genIfHooks pqSigAndDdhIface cap B_A).AnsSound enc A) :
      SOK w enc A
        (.cons (Shp.unif cap Bk Nk (embedTy $stTy)) (.cons (Shp.unif cap Bp Np (embedTy $payTy)) .nil))
        (mapComp tlSigDdhKeyInd $leg)
        (Shp.unif cap (Bk + δ) (Nk + δ) (embedTy $outTy))
    sok_pre (have h' := h; cases h'; try natr_unfold_local [])
    sok_with (pqOpHooks cap) hH cap Bk Nk E
      using sig_wleaf h cap Bm Nm ; sig_sexpr h cap Bm Nm ; sig_uclose h cap Bm Nm sok_depth 1000
  )

/-- Emit a `sig_arm_c*` / `gdh_arm_c*` dispatch-branch theorem lifted by `liftLem` from `legSOK`. -/
macro "sig_assembly_arm" name:ident stKindTy:term:max liftLem:ident armExpr:term:max legSOK:ident : command => do
  let S := Lean.mkIdent `S; let b := Lean.mkIdent `b
  `(
  theorem $name (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat) ($S : Setup) ($b : QueryBudget)
      (Bk Nk δ Bm Nm Kio : Nat) (A : AnsPred pqSigAndDdhIface)
      (h : SigArmHyp w cap B_A $S $b Bk Nk Bk Nk δ Bm Nm Kio)
      (E : Nat) (hE : 1024 ≤ E) (hEδ : 65536 * E ≤ δ)
      (hH : (pqOpHooks cap).Sound sEnc)
      (hS : (genIfHooks pqSigAndDdhIface cap B_A).SmpSound sEnc)
      (hA : (genIfHooks pqSigAndDdhIface cap B_A).AnsSound sEnc A)
      (q : Shp (pqKeyIndCodec $S).Q) :
      SOK w sEnc A
        (.cons (Shp.unif cap Bk Nk _) (.cons (Shp.unif cap Bk Nk $stKindTy) (.cons q .nil)))
        $armExpr
        (Shp.unif cap (Bk + δ) (Nk + δ) (.prod (pqKeyIndCodec $S).R $stKindTy)) := by
    refine $liftLem (pqOpHooks cap) hH $S (Shp.unif cap Bk Nk _) ?_ ?_ ?_ ?_ ?_
      ($legSOK w cap B_A $S $b Bk Nk Bk Nk δ Bm Nm Kio sEnc A h E hE hEδ hH hS hA) ?_
    · have h' := h; cases h'; sig_sexpr h cap Bm Nm
    · have h' := h; cases h'; sig_sexpr h cap Bm Nm
    · exact caps_of_le w _ _ _ (unif_mono cap h.hm (by have := h.hBk; omega) (by have := h.hNk; omega) _) (h.hCM _ (by decide))
    · exact caps_of_le w _ _ _ (unif_mono cap h.hm (by have := h.hBk; omega) (by have := h.hNk; omega) _) (h.hCM _ (by decide))
    · exact caps_of_le w _ _ _ (unif_mono cap h.hm (by have := h.hBk; omega) (by have := h.hNk; omega) _) (h.hCM _ (by decide))
    · exact unif_mono cap h.hm (by omega) (by omega) _
  )

/-- Emit a `sok_split_sel` base leg theorem for `ShcrArmsAH`. -/
macro "auth_sok_base_arm" name:ident inTy:term:max outTy:term:max comp:term:max : command => do
  let S := Lean.mkIdent `S; let b := Lean.mkIdent `b
  `(
  sok_split_sel $name (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat) ($S : Setup) ($b : QueryBudget)
      (Bp Np Bk Nk δ Bm Nm Kio : Nat)
      (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
      (A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred pqAuthPrimIface)
      (h : AuthArmHyp w cap B_A $S $b Bp Np Bk Nk δ Bm Nm Kio)
      (E : Nat) (hE : 16384 ≤ E) (hEδ : 65536 * E ≤ δ)
      (hH : (pqOpHooks cap).Sound enc)
      (hS : (genIfHooks pqAuthPrimIface cap B_A).SmpSound enc)
      (hA : (genIfHooks pqAuthPrimIface cap B_A).AnsSound enc A) :
      SOK w enc A
        (.cons (Shp.unif cap Bk Nk (embedTy $inTy)) .nil)
        (mapComp tlAuthPrim ($comp : Comp pqxdhOps pqPrimIface [$inTy] $outTy) :
          Comp pqAtomicOps pqAuthPrimIface [embedTy $inTy] _)
        (Shp.unif cap (Bk + δ) (Nk + δ) (embedTy $outTy))
    sok_pre (have h' := h; cases h'; try natr_unfold_local [])
    sok_with (pqOpHooks cap) hH cap Bk Nk E
      using auth_wleaf h cap Bm Nm ; auth_sexpr h cap Bm Nm ; auth_uclose h cap Bm Nm sok_depth 1000
  )

/-- Emit a `postC*` theorem wrapping a `shcrBaseArmC` leg via `shcr_postBase_unif`. -/
macro "shcr_post_base_arm" name:ident argTy:term:max step:term:max legSOK:ident : command => do
  let S := Lean.mkIdent `S; let b := Lean.mkIdent `b
  `(
  theorem $name (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat) ($S : Setup) ($b : QueryBudget)
      (Bp Np Bk Nk δ Bm Nm Kio : Nat)
      (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
      (A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred pqAuthPrimIface)
      (h : AuthArmHyp w cap B_A $S $b Bp Np Bk Nk δ Bm Nm Kio)
      (E : Nat) (hE : 16384 ≤ E) (hEδ : 65536 * E ≤ δ)
      (hH : (pqOpHooks cap).Sound enc)
      (hS : (genIfHooks pqAuthPrimIface cap B_A).SmpSound enc)
      (hA : (genIfHooks pqAuthPrimIface cap B_A).AnsSound enc A)
      (q : Shp (authCodec $S).Q) :
      SOK w enc A
        (.cons (Shp.unif cap Bp Np (embedTy $argTy))
          (.cons (Shp.unif cap Bk Nk (.prod (embedTy shcrStTy) roBothAvlTy)) (.cons q .nil)))
        ((shcrBaseArmC (S := $S) $step) :
          Comp pqAtomicOps pqAuthPrimIface [embedTy $argTy, .prod (embedTy shcrStTy) roBothAvlTy, (authCodec $S).Q]
            (.prod _root_.SignalPqxdh.Costed.authRT (.prod (embedTy shcrStTy) roBothAvlTy)))
        (Shp.unif cap (Bk + δ) (Nk + δ)
          (.prod _root_.SignalPqxdh.Costed.authRT (.prod (embedTy shcrStTy) roBothAvlTy))) :=
    shcr_postBase_unif w cap B_A $S $b Bp Np Bk Nk δ Bm Nm Kio enc A h hH (by decide) $step
      ($legSOK w cap B_A $S $b Bp Np Bk Nk δ Bm Nm Kio enc A h E hE hEδ hH hS hA) q
  )

/-- Emit a `preCkC*` theorem wrapping a `postC*` theorem via `shcr_preWrapInl_unif`. -/
macro "shcr_pre_inl_arm" name:ident payTy:term:max eMul:term:max body:term:max postLem:ident : command => do
  let S := Lean.mkIdent `S; let b := Lean.mkIdent `b
  `(
  theorem $name (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat) ($S : Setup) ($b : QueryBudget)
      (Bp Np Bk Nk δ Bm Nm Kio : Nat)
      (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
      (A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred pqAuthPrimIface)
      (h : AuthArmHyp w cap B_A $S $b Bp Np Bk Nk δ Bm Nm Kio)
      (E : Nat) (hE : 16384 ≤ E) (hEδ : $eMul * E ≤ δ)
      (hH : (pqOpHooks cap).Sound enc)
      (hS : (genIfHooks pqAuthPrimIface cap B_A).SmpSound enc)
      (hA : (genIfHooks pqAuthPrimIface cap B_A).AnsSound enc A)
      (q : Shp (authCodec $S).Q) :
      SOK w enc A
        (.cons (Shp.unif cap Bp Np $payTy)
          (.cons (Shp.unif cap Bk Nk (.prod (embedTy shcrStTy) roBothAvlTy)) (.cons q .nil)))
        ((Comp.bind $body (.ret (.inl .v0))) :
          Comp pqAtomicOps pqAuthPrimIface [$payTy, .prod (embedTy shcrStTy) roBothAvlTy, (authCodec $S).Q]
            (.sum (.prod _root_.SignalPqxdh.Costed.authRT (.prod (embedTy shcrStTy) roBothAvlTy))
              (.prod (PB 1568) (.prod (embedTy pauseTy) (.prod (embedTy shcrStTy) roBothAvlTy)))))
        (Shp.unif cap (Bk + δ) (Nk + δ)
          (.sum (.prod _root_.SignalPqxdh.Costed.authRT (.prod (embedTy shcrStTy) roBothAvlTy))
            (.prod (PB 1568) (.prod (embedTy pauseTy) (.prod (embedTy shcrStTy) roBothAvlTy))))) :=
    shcr_preWrapInl_unif w cap B_A $S $b Bp Np Bk Nk δ Bm Nm Kio enc A h hH
      ($postLem w cap B_A $S $b Bp Np Bk Nk δ Bm Nm Kio enc A h E hE hEδ hH hS hA q)
  )

/-- Emit a `postC5..C8` session theorem via `shcr_postSess_unif`. -/
macro "shcr_post_sess_arm" name:ident qTy:term:max legComp:term:max legSOK:ident : command => do
  let S := Lean.mkIdent `S; let b := Lean.mkIdent `b
  `(
  theorem $name (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat) ($S : Setup)
      ($b : QueryBudget) (Bp Np Bk Nk δ Bm Nm Kio : Nat)
      (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
      (A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred pqAuthPrimIface)
      (h : AuthArmHyp w cap B_A $S $b Bp Np Bk Nk δ Bm Nm Kio)
      (E : Nat) (hE : 16384 ≤ E) (hEδ : 131072 * E ≤ δ)
      (hH : (pqOpHooks cap).Sound enc)
      (hS : (genIfHooks pqAuthPrimIface cap B_A).SmpSound enc)
      (hA : (genIfHooks pqAuthPrimIface cap B_A).AnsSound enc A)
      (q : Shp (authCodec $S).Q) :
      SOK w enc A
        (.cons (Shp.unif cap Bp Np (embedTy $qTy))
          (.cons (Shp.unif cap Bk Nk (.prod (embedTy shcrStTy) roBothAvlTy)) (.cons q .nil)))
        ((.bind (liftAuthPrim1 $legComp (.pair (.fst .v1) .v0))
          (syncShcrShadowRespC (AuthKindFuels.ofBudget $S $b).K_cap .v0 (.snd .v2))) :
          Comp pqAtomicOps pqAuthPrimIface
            [embedTy $qTy, .prod (embedTy shcrStTy) roBothAvlTy, (authCodec $S).Q]
            (.prod _root_.SignalPqxdh.Costed.authRT (.prod (embedTy shcrStTy) roBothAvlTy)))
        (Shp.unif cap (Bk + δ) (Nk + δ)
          (.prod _root_.SignalPqxdh.Costed.authRT (.prod (embedTy shcrStTy) roBothAvlTy))) :=
    shcr_postSess_unif w cap B_A $S $b Bp Np Bk Nk δ Bm Nm Kio enc A h E hE hEδ hH hS hA (by decide)
      (fun h1 => $legSOK w cap B_A $S $b Bp Np Bk Nk (65536 * E) Bm Nm Kio enc A h1 E hE (Nat.le_refl _) hH hS hA) q
  )

/-- Emit a `sok_split` RO arm theorem (`gdh_arm_c10` / `sig_arm_c10` directly in dispatch context). -/
macro "sig_sok_ro_arm" name:ident stKindTy:term:max armExpr:term:max : command => do
  let S := Lean.mkIdent `S; let b := Lean.mkIdent `b
  `(
  sok_split $name (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat) ($S : Setup) ($b : QueryBudget)
      (Bk Nk δ Bm Nm Kio : Nat) (A : AnsPred pqSigAndDdhIface)
      (h : SigArmHyp w cap B_A $S $b Bk Nk Bk Nk δ Bm Nm Kio)
      (E : Nat) (hE : 1024 ≤ E) (hEδ : 65536 * E ≤ δ)
      (hH : (pqOpHooks cap).Sound sEnc)
      (hS : (genIfHooks pqSigAndDdhIface cap B_A).SmpSound sEnc)
      (hA : (genIfHooks pqSigAndDdhIface cap B_A).AnsSound sEnc A)
      (q : Shp (pqKeyIndCodec $S).Q) :
      SOK w sEnc A
        (.cons (Shp.unif cap Bk Nk (PB 192)) (.cons (Shp.unif cap Bk Nk $stKindTy) (.cons q .nil)))
        $armExpr
        (Shp.unif cap (Bk + δ) (Nk + δ) (.prod (pqKeyIndCodec $S).R $stKindTy))
    sok_pre (have h' := h; cases h'; try natr_unfold_local [])
    sok_with (pqOpHooks cap) hH cap Bk Nk E
      using sig_wleaf3 h cap Bm Nm ; sig_sexpr h cap Bm Nm ; sig_uclose h cap Bm Nm sok_depth 1000 let_split
  )

/-- Emit `postC9` / `postC10` directly via `sok_split_sel`. -/
macro "shcr_post_ro_arm" name:ident payTy:term:max armFn:ident : command => do
  let S := Lean.mkIdent `S; let b := Lean.mkIdent `b
  `(
  sok_split_sel $name (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat) ($S : Setup) ($b : QueryBudget)
      (Bp Np Bk Nk δ Bm Nm Kio : Nat)
      (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
      (A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred pqAuthPrimIface)
      (h : AuthArmHyp w cap B_A $S $b Bp Np Bk Nk δ Bm Nm Kio)
      (E : Nat) (hE : 16384 ≤ E) (hEδ : 65536 * E ≤ δ)
      (hH : (pqOpHooks cap).Sound enc)
      (hS : (genIfHooks pqAuthPrimIface cap B_A).SmpSound enc)
      (hA : (genIfHooks pqAuthPrimIface cap B_A).AnsSound enc A)
      (q : Shp (authCodec $S).Q) :
      SOK w enc A
        (.cons (Shp.unif cap Bp Np $payTy) (.cons (Shp.unif cap Bk Nk (.prod (embedTy shcrStTy) roBothAvlTy)) (.cons q .nil)))
        ((.bind ($armFn aiAuthPrim (AuthKindFuels.ofBudget $S $b).K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
          (.ret (.pair (.fst .v0)
            (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0)))))) :
          Comp pqAtomicOps pqAuthPrimIface [$payTy, .prod (embedTy shcrStTy) roBothAvlTy, (authCodec $S).Q]
            (.prod _root_.SignalPqxdh.Costed.authRT (.prod (embedTy shcrStTy) roBothAvlTy)))
        (Shp.unif cap (Bk + δ) (Nk + δ) (.prod _root_.SignalPqxdh.Costed.authRT (.prod (embedTy shcrStTy) roBothAvlTy)))
    sok_pre (have h' := h; cases h'; try ck_clearLitLB δ; try natr_unfold_local [])
    sok_with (pqOpHooks cap) hH cap Bk Nk E
      using auth_wleafB h cap Bm Nm E ; auth_sexprB h cap Bm Nm E ; auth_ucloseB h cap Bm Nm E sok_depth 1000 let_split
  )

/-- Emit `tryPauseOpkSOKA` / `tryPauseNoOpkSOKA` via `sok_split_sel`. -/
macro "shcr_try_pause_arm" name:ident useOpk:term:max wleaf:tactic : command => do
  let S := Lean.mkIdent `S; let b := Lean.mkIdent `b
  let h := Lean.mkIdent `h; let cap := Lean.mkIdent `cap
  let Bm := Lean.mkIdent `Bm; let Nm := Lean.mkIdent `Nm
  `(
  set_option sok_walk.wideCut true in
  sok_split_sel $name (w : Nat) ($cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat) ($S : Setup) ($b : QueryBudget)
      (Bp Np Bk Nk δ $Bm $Nm Kio : Nat)
      (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
      (A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred pqAuthPrimIface)
      ($h : AuthArmHyp w $cap B_A $S $b Bp Np Bk Nk δ $Bm $Nm Kio)
      (E : Nat) (hE : 16384 ≤ E) (hEδ : 65536 * E ≤ δ)
      (hH : (pqOpHooks $cap).Sound enc)
      (hS : (genIfHooks pqAuthPrimIface $cap B_A).SmpSound enc)
      (hA : (genIfHooks pqAuthPrimIface $cap B_A).AnsSound enc A) :
      SOK w enc A
        (.cons (Shp.unif $cap Bk Nk (embedTy (.prod shcrStTy sendQTy))) .nil)
        (mapComp tlAuthPrim
          ((_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
           _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
           _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV
             (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.tryPauseC $S
               (AuthKindFuels.ofBudget $S $b).K_on $useOpk s x) fun p =>
           .ret (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.eCaseOpt
             (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v p) .noneE fun d =>
             .someE (.pair (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.buPqspkB
               (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.pdBu
                 (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v d)))
               (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v d)))) :
            Comp pqxdhOps pqPrimIface [.prod shcrStTy sendQTy] (.opt (.prod (B 1568) pauseTy))) :
          Comp pqAtomicOps pqAuthPrimIface [embedTy (.prod shcrStTy sendQTy)] _)
        (Shp.unif $cap (Bk + δ) (Nk + δ) (embedTy (.opt (.prod (B 1568) pauseTy))))
    sok_pre (have h' := $h; cases h'; try ck_clearLitLB δ; try natr_unfold_local [])
    sok_with (pqOpHooks $cap) hH $cap Bk Nk E
      using $wleaf ; auth_sexprB $h $cap $Bm $Nm E ; auth_ucloseB $h $cap $Bm $Nm E sok_depth 1000 let_split
  )

/-- Emit `preCkC5` / `preCkC6` via `shcr_preSend_unif`. -/
macro "shcr_pre_send_arm" name:ident useOpk:term:max pauseSOK:ident sendSOK:ident : command => do
  let S := Lean.mkIdent `S; let b := Lean.mkIdent `b
  `(
  theorem $name (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat) ($S : Setup)
      ($b : QueryBudget) (Bp Np Bk Nk δ Bm Nm Kio : Nat)
      (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
      (A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred pqAuthPrimIface)
      (h : AuthArmHyp w cap B_A $S $b Bp Np Bk Nk δ Bm Nm Kio)
      (E : Nat) (hE : 16384 ≤ E) (hEδ : 131072 * E ≤ δ)
      (hH : (pqOpHooks cap).Sound enc)
      (hS : (genIfHooks pqAuthPrimIface cap B_A).SmpSound enc)
      (hA : (genIfHooks pqAuthPrimIface cap B_A).AnsSound enc A)
      (q : Shp (authCodec $S).Q) :
      SOK w enc A
        (.cons (Shp.unif cap Bp Np authSendQAtomicTy)
          (.cons (Shp.unif cap Bk Nk (.prod (embedTy shcrStTy) roBothAvlTy)) (.cons q .nil)))
        ((.bind (liftAuthPrim1
            (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
             _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV
               (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.tryPauseC $S
                 (AuthKindFuels.ofBudget $S $b).K_on $useOpk s x) fun p =>
             .ret (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.eCaseOpt
               (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v p) .noneE fun d =>
               .someE (.pair (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.buPqspkB
                 (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.pdBu
                   (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v d)))
                 (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v d))))
            (.pair (.fst .v1) .v0))
          (.caseOpt .v0
            (.bind (.bind (liftAuthPrim1
                (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
                 shcrSendKC $S (AuthKindFuels.ofBudget $S $b).K_on (AuthKindFuels.ofBudget $S $b).K_ro $useOpk s x)
                (.pair (.fst .v2) .v1))
              (syncShcrShadowRespC (AuthKindFuels.ofBudget $S $b).K_cap .v0 (.snd .v3)))
              (.ret (.inl .v0)))
            (.ret (.inr (.pair (.fst .v0) (.pair (.snd .v0) .v3)))))) :
          Comp pqAtomicOps pqAuthPrimIface
            [authSendQAtomicTy, .prod (embedTy shcrStTy) roBothAvlTy, (authCodec $S).Q]
            (.sum (.prod _root_.SignalPqxdh.Costed.authRT (.prod (embedTy shcrStTy) roBothAvlTy))
              (.prod (PB 1568) (.prod (embedTy pauseTy) (.prod (embedTy shcrStTy) roBothAvlTy)))))
        (Shp.unif cap (Bk + δ) (Nk + δ)
          (.sum (.prod _root_.SignalPqxdh.Costed.authRT (.prod (embedTy shcrStTy) roBothAvlTy))
            (.prod (PB 1568) (.prod (embedTy pauseTy) (.prod (embedTy shcrStTy) roBothAvlTy))))) :=
    shcr_preSend_unif w cap B_A $S $b Bp Np Bk Nk δ Bm Nm Kio enc A h E hE hEδ hH hS hA $useOpk
      (fun h1 => $pauseSOK w cap B_A $S $b Bp Np Bk Nk (65536 * E) Bm Nm Kio enc A h1 E hE (Nat.le_refl _) hH hS hA)
      (fun h1 => $sendSOK w cap B_A $S $b Bp Np Bk Nk (65536 * E) Bm Nm Kio enc A h1 E hE (Nat.le_refl _) hH hS hA) q
  )

end Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm
