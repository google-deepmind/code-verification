/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.PrefixRedHalted  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSuppBase
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixStartSem  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds

/-!
# Unconditional `handlePost` Stage-2 Closer for `#67` (`HaltedPrefixPostClosed`, H-A)

Untrusted, proofs only (`Computational/Proofs/`). Instantiates `HaltedPrefixPostSem` at the
`drvSt` invariant `R_st := PrefixKiRespLenInv` and discharges both arm hypotheses:

* `prefixKiPostArm_kiRespLen` (`PrefixKiPostArm`) from
  `HaltedPrefixKiSem.prefixKiStepHaltedC_prefixSem` at
  `u := qTot + 1 + (qTot - (m + 1))`, `u' := qTot + 1 + (qTot - m)`.
* `prefixStartPostArm_kiRespLen` (`PrefixStartPostArm`) from
  `HaltedPrefixStartSem.localStartHaltedClampedC_prefixSem` (state, `KindGsInv`, answer; the
  `insts` length side condition comes from the `PrefixReach2` shape) combined with
  `HaltedPrefixKiSem.localStartHaltedClampedC_pres_kiRespLen`.

Exports (zero arm hypotheses):
1. `handlePost_closed_post` (`PrefixPostOKFor` on `Rp'.handlePost`),
2. `handlePost_closed_reach2Sem`,
3. `handlePost_closed_honest_ans`,
4. bundle `PrefixPostClosedOK` / `prefixPostClosedOK` and four closed `X25519Pt` witnesses.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPostClosed

section PostSemPart

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMWordWindow ShortAnsAt)
open _root_.SignalPqxdh (KeyIndQuery QueryBudget Setup)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs SessG)
open _root_.ReductionDsl (Comp Env Expr Ty atomicPureOps atomicSig e2eSessionTargetIface)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (prefixSubprogramsHalted redsHalted)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (haltedStepLocalSmGenC)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvTy extSmStepHaltedC
  localStartHaltedClampedC)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (prefixKiStepHaltedC)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (e2eKeyIndStateTy)
open Computational.Proofs.ReductionDsl.OpQuery (liftC qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (eq_of_mem_gsupp_retW)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR2)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat bhAnsBudgetTight)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPurePrefixRed2Sat withCodec2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsInvDef (KindGsInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (KO stOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK
  (bhAns_of_prefixHandleAnsPost prefixHandleAnsPost_guard_dflt prefixQTot)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim (Bundle32OkProp
  haltedPurePrefixRed2Guarded qEncBundle32OkPureE qEncBundle32OkPureE_eval)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem (PSuppNF
  gsupp_liftPureRed2_phases lowerPrefixOpC lowerPrefixOpC_caseSum_of_qFree
  lowerPrefixOpC_ite_of_qFree prefixOpIface)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit (PrefixHandleAnsPost
  PrefixReach2 PrefixReach2Sem PrefixStateSem prefixReach2_iff prefixStateSem_mono)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem (ExtSmDrvPost MPrimGuardOn
  PrefixSessHonestAns extSmDrvPost_preserves extSmStepHaltedC_drvPost extSmStepHaltedC_honest_resp
  haltedStepLocalSm_prefixSmSem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn prefixLiftIface)
open Computational.Proofs.WordRAM.Session.FsSim2Base (AnsPred.inl)

/-! ## §1. Arm Hypotheses -/

section Arms

/-- `.ki` arm obligation on `prefixKiStepHaltedC subs0 (onlineClampedBudget b) σHE kqE` for
`qFree` arguments (proved in `HaltedPrefixKiSem`). -/
@[expose] def PrefixKiPostArm {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hWin : RAMWordWindow w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin)))
    (b : QueryBudget) (qStart qTot : ℕ)
    (R_st : (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote → Prop) : Prop :=
  MPrimGuardOn A → ∀ m, m < qTot →
  ∀ {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (KO ℓ MP) Γ (PrefixExecSigmaTy S ℓ Pt))
    (kqE : Expr (KO ℓ MP) Γ (_root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S)),
    qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σHE = true →
    qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) kqE = true →
  ∀ kq : KeyIndQuery S,
    PSuppNF ℓ Pt MP w (hwPos hWin) A
      (fun ρ =>
        kqE.eval ρ = _root_.ReductionDsl.keyIndQenc kq ∧
        Bundle32OkProp (S := S) (ℓ := ℓ) (.inl (.inl kq)) ∧
        (BitCodec.encode (Sum.inl (Sum.inl kq) : (BhG S ℓ).Domain)).length ≤ nIO ∧
        PrefixReach2 S ℓ nIO b qStart qTot (m + 1) (σHE.eval ρ) ∧
        KindGsInv S ℓ (σHE.eval ρ) ∧
        R_st (σHE.eval ρ).1.2.2.2.2.2.1)
      (prefixKiStepHaltedC
        (prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart)
        (onlineClampedBudget b) σHE kqE)
      (fun _ rs =>
        PrefixReach2Sem S ℓ b qStart qTot m rs.2 ∧
        KindGsInv S ℓ rs.2 ∧
        R_st rs.2.1.2.2.2.2.2.1 ∧
        PrefixHandleAnsPost ℓ (Pt := Pt) (qTot + 1 + (qTot - m)) rs.1)

/-- `.ctl` arm obligation on
`localStartHaltedClampedC (onlineClampedBudget b) qStart false σHE sidE` for `qFree`
arguments (proved in `HaltedPrefixStartSem`). -/
@[expose] def PrefixStartPostArm {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hWin : RAMWordWindow w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin)))
    (b : QueryBudget) (qStart qTot : ℕ)
    (R_st : (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote → Prop) : Prop :=
  MPrimGuardOn A → ∀ m, m < qTot →
  ∀ {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (KO ℓ MP) Γ (PrefixExecSigmaTy S ℓ Pt))
    (sidE : Expr (KO ℓ MP) Γ (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S)),
    qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σHE = true →
    qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) sidE = true →
    PSuppNF ℓ Pt MP w (hwPos hWin) A
      (fun ρ =>
        PrefixReach2 S ℓ nIO b qStart qTot (m + 1) (σHE.eval ρ) ∧
        KindGsInv S ℓ (σHE.eval ρ) ∧
        R_st (σHE.eval ρ).1.2.2.2.2.2.1)
      (localStartHaltedClampedC (S := S) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (onlineClampedBudget b) qStart false σHE sidE)
      (fun _ y =>
        PrefixReach2Sem S ℓ b qStart qTot m y.2 ∧
        KindGsInv S ℓ y.2 ∧
        R_st y.2.1.2.2.2.2.2.1 ∧
        PrefixHandleAnsPost ℓ (Pt := Pt) (qTot + 1 + (qTot - m)) (.inl (.inr y.1)))

end Arms

/-! ## §2. `handlePost` Closer -/

section HandlePost

private theorem liftC_withCodec2Sat_reSampR2_handlePost {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (R : _root_.ReductionDsl.TwoStageCostedReduction
      (_root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt)
      (CryptoVerification.E2E.bhTargetGameSpec S ℓ (BitVec 512))
      (CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt)
      rIn aIn aOut ch rIn2 out)
    (A0 : AnsPred (prefixOpIface ℓ Pt MP w hw0))
    (ρ : Env [R.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]) :
    let I_rs := Computational.Proofs.WordRAM.Compile.ReSamp.reSampI
      (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0)
    gsupp (withOpQ I_rs (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I_rs)) A0
      (wireEval (liftC I_rs (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I_rs)
        (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R)).handlePost) ρ) =
    gsupp (prefixOpIface ℓ Pt MP w hw0) A0
      (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 R.handlePost) ρ) := rfl

/-- Combined `handlePost` post-condition (state invariants + conditional honest answer bound). -/
@[expose] def PrefixPostOut {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (b : QueryBudget) (qStart qTot m : ℕ)
    (R_st : (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote → Prop)
    (t : (BhG S ℓ).Domain)
    (rs : (Ty.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt)).denote) : Prop :=
  PrefixReach2Sem S ℓ b qStart qTot m rs.2 ∧
  KindGsInv S ℓ rs.2 ∧
  R_st rs.2.1.2.2.2.2.2.1 ∧
  (PrefixSessHonestAns A → 2 * qTot + 4 < 2 ^ (w - 32) →
    ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t ((e2eTargetGameCodecSat S ℓ Pt w).rdec t rs.1) ∧
    BhAnsWordWFSat w S ℓ t ((e2eTargetGameCodecSat S ℓ Pt w).rdec t rs.1))

/-- `handlePost` obligation over a generic `cPost` (callers never unfold the guarded reduction). -/
@[expose] def PrefixPostOKFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (b : QueryBudget) (qStart qTot : ℕ)
    (R_st : (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote → Prop)
    (cPost : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))) : Prop :=
  ∀ m, m < qTot → ∀ (s : (PrefixExecSigmaTy S ℓ Pt).denote) (t : (BhG S ℓ).Domain),
    PrefixReach2 S ℓ nIO b qStart qTot (m + 1) s → KindGsInv S ℓ s →
    R_st s.1.2.2.2.2.2.1 → (BitCodec.encode t).length ≤ nIO →
    ∀ rs ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
      (wireEval cPost (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
      PrefixPostOut S ℓ MP w hw0 A b qStart qTot m R_st t rs

/-- **Generic `handlePost` closer** over opaque guard `gE`, body `cPost0`, and arm computations
`cKi`, `cStep`, `cExtStep`, `cLocStep` (never unfolds the guarded reduction; mirrors
`handlePre_inr_pausedT_for`). -/
theorem handlePost_post_for {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qTot : ℕ)
    (R_st : (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote → Prop)
    (hu144 : 2 * qTot + 2 ≤ 2 ^ 144)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))) (kNat : ℕ)
    {gE : Expr (atomicPureOps ℓ Pt)
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q] .bool}
    {cPost cPost0 : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))}
    {cKi : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      [_root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S,
        .sum (_root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S)
          (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S),
        PrefixExecSigmaTy S ℓ Pt, (CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).Q]
      (.prod (CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).R (PrefixExecSigmaTy S ℓ Pt))}
    {cStep : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      [_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S,
        .sum (_root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S)
          (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S),
        PrefixExecSigmaTy S ℓ Pt, (CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).Q]
      (.prod (.opt .nat) (PrefixExecSigmaTy S ℓ Pt))}
    {cExtStep : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      [.prod .nat (_root_.ReductionDsl.smQT (ℓ := ℓ) (Pt := Pt)),
        PrefixExecSigmaTy S ℓ Pt, (CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).Q]
      (.prod (_root_.ReductionDsl.smRT (ℓ := ℓ) (Pt := Pt) _root_.ReductionDsl.GhostStT)
        (drvTy S ℓ Pt))}
    {cLocStep : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      [.prod .nat (_root_.ReductionDsl.smQT (ℓ := ℓ) (Pt := Pt)),
        PrefixExecSigmaTy S ℓ Pt, (CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).Q]
      (.prod (_root_.ReductionDsl.smRT (ℓ := ℓ) (Pt := Pt) _root_.ReductionDsl.GhostStT)
        (PrefixExecSigmaTy S ℓ Pt))}
    (hguard : cPost = .ite gE cPost0 (.ret (.pair (.inl (.inl (.inl .unit))) (.var .zero))))
    (hgE : ∀ (s : (PrefixExecSigmaTy S ℓ Pt).denote) (t : (BhG S ℓ).Domain),
      gE.eval (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) =
        decide (Bundle32OkProp t))
    (hgs : ∀ ρ : Env [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q],
      gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) A (wireEval cPost0 ρ) =
        gsupp (prefixOpIface ℓ Pt MP w (hwPos hWin)) (AnsPred.inl A)
          (wireEval (lowerPrefixOpC ℓ Pt MP w (hwPos hWin)
            (.caseSum .v1
              (.caseSum .v0 cKi (.bind cStep (.ret (.pair (.inl (.inr (.fst .v0))) (.snd .v0)))))
              (.ite (.eqN (.fst .v0) (.nat kNat))
                (.bind cExtStep (.ret (.pair (.inr (.fst .v0)) (.pair (.snd .v0) (.snd .v2)))))
                (.bind cLocStep (.ret (.pair (.inr (.fst .v0)) (.snd .v0))))))) ρ))
    (hKi : ∀ m, m < qTot → ∀ kq : KeyIndQuery S,
      PSuppNF ℓ Pt MP w (hwPos hWin) A
        (fun ρ =>
          (Expr.v0 : Expr (KO ℓ MP) _ _).eval ρ = _root_.ReductionDsl.keyIndQenc kq ∧
          Bundle32OkProp (S := S) (ℓ := ℓ) (.inl (.inl kq)) ∧
          (BitCodec.encode (Sum.inl (Sum.inl kq) : (BhG S ℓ).Domain)).length ≤ nIO ∧
          PrefixReach2 S ℓ nIO b qStart qTot (m + 1) ((Expr.v2 : Expr (KO ℓ MP) _ _).eval ρ) ∧
          KindGsInv S ℓ ((Expr.v2 : Expr (KO ℓ MP) _ _).eval ρ) ∧
          R_st ((Expr.v2 : Expr (KO ℓ MP) _ _).eval ρ).1.2.2.2.2.2.1)
        cKi
        (fun _ rs =>
          PrefixReach2Sem S ℓ b qStart qTot m rs.2 ∧
          KindGsInv S ℓ rs.2 ∧
          R_st rs.2.1.2.2.2.2.2.1 ∧
          PrefixHandleAnsPost ℓ (Pt := Pt) (qTot + 1 + (qTot - m)) rs.1))
    (hSt : ∀ m, m < qTot →
      PSuppNF ℓ Pt MP w (hwPos hWin) A
        (fun ρ =>
          PrefixReach2 S ℓ nIO b qStart qTot (m + 1) ((Expr.v2 : Expr (KO ℓ MP) _ _).eval ρ) ∧
          KindGsInv S ℓ ((Expr.v2 : Expr (KO ℓ MP) _ _).eval ρ) ∧
          R_st ((Expr.v2 : Expr (KO ℓ MP) _ _).eval ρ).1.2.2.2.2.2.1)
        cStep
        (fun _ y =>
          PrefixReach2Sem S ℓ b qStart qTot m y.2 ∧
          KindGsInv S ℓ y.2 ∧
          R_st y.2.1.2.2.2.2.2.1 ∧
          PrefixHandleAnsPost ℓ (Pt := Pt) (qTot + 1 + (qTot - m)) (.inl (.inr y.1))))
    (hExtDrv : PSuppNF ℓ Pt MP w (hwPos hWin) A (fun _ => True) cExtStep
      (fun ρ y => ExtSmDrvPost ((Expr.fst (Expr.v1 : Expr (KO ℓ MP) _ _)).eval ρ) y.2))
    (hExtHon : PrefixSessHonestAns A → ∀ t : (BhG S ℓ).Domain,
      PSuppNF ℓ Pt MP w (hwPos hWin) A (fun _ => True) cExtStep
        (fun _ y =>
          ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t
            ((e2eTargetGameCodecSat S ℓ Pt w).rdec t (.inr y.1)) ∧
          BhAnsWordWFSat w S ℓ t ((e2eTargetGameCodecSat S ℓ Pt w).rdec t (.inr y.1))))
    (hLoc : ∀ u, u + 1 ≤ 2 ^ 144 →
      ∀ {P : Env [.prod .nat (_root_.ReductionDsl.smQT (ℓ := ℓ) (Pt := Pt)),
        PrefixExecSigmaTy S ℓ Pt, (CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).Q] → Prop},
      (∀ ρ, P ρ → PrefixStateSem S ℓ b qStart u ((Expr.v1 : Expr (KO ℓ MP) _ _).eval ρ)) →
      (∀ ρ, P ρ → KindGsInv S ℓ ((Expr.v1 : Expr (KO ℓ MP) _ _).eval ρ)) →
      PSuppNF ℓ Pt MP w (hwPos hWin) A P cLocStep
        (fun ρ y =>
          PrefixStateSem S ℓ b qStart (u + 1) y.2 ∧
          KindGsInv S ℓ y.2 ∧
          PrefixHandleAnsPost ℓ (u + 1) (.inr y.1) ∧
          y.2.1.2.2.2.2.2 = ((Expr.v1 : Expr (KO ℓ MP) _ _).eval ρ).1.2.2.2.2.2)) :
    PrefixPostOKFor S ℓ MP w nIO (hwPos hWin) A b qStart qTot R_st cPost := by
  intro m hm s t hR2 hGs hRs hLen rs hrs
  have hw0 := hwPos hWin
  have hSem := ((prefixReach2_iff S ℓ nIO b qStart qTot (m + 1) s).1 hR2).2.2
  have hAns : ∀ r, PrefixHandleAnsPost ℓ (Pt := Pt) (qTot + 1 + (qTot - m)) r →
      2 * qTot + 4 < 2 ^ (w - 32) →
      ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r) ∧
      BhAnsWordWFSat w S ℓ t ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r) :=
    fun r hr hW => bhAns_of_prefixHandleAnsPost S ℓ w _ hWin (by omega) t r hr
  subst hguard
  dsimp only [wireEval] at hrs
  cases hg : gE.eval (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))
  · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hrs
    obtain rfl := mem_gsupp_pure hrs
    exact ⟨⟨by omega, prefixStateSem_mono (by omega) hSem⟩, hGs, hRs,
      fun _ hW => hAns _ (prefixHandleAnsPost_guard_dflt ℓ _) hW⟩
  simp only [hg, ↓reduceIte] at hrs
  have hb : Bundle32OkProp t := of_decide_eq_true ((hgE s t).symm.trans hg)
  rw [hgs, lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w hw0 .v1 _ _ rfl,
    lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w hw0 .v0 _ _ rfl,
    lowerPrefixOpC_ite_of_qFree ℓ Pt MP w hw0 (.eqN (.fst .v0) (.nat kNat)) _ _ rfl] at hrs
  rcases t with (kq | cq) | ⟨i, sq⟩
  · -- `.ki` arm.
    have hp : rs ∈ gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
        (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 cKi)
          (.cons (_root_.ReductionDsl.keyIndQenc kq)
            (.cons (Sum.inl (_root_.ReductionDsl.keyIndQenc kq))
              (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl kq))) .nil))))) :=
      hrs
    obtain ⟨hA1, hA2, hA3, hA4⟩ :=
      hKi m hm kq _ (by exact ⟨rfl, hb, hLen, hR2, hGs, hRs⟩) rs hp
    exact ⟨hA1, hA2, hA3, fun _ hW => hAns _ hA4 hW⟩
  · -- `.ctl` (`startDR`) arm.
    obtain ⟨sv, hsv⟩ : ∃ sv, (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inr cq)) =
        Sum.inl (Sum.inr sv) := ⟨_, rfl⟩
    rw [hsv] at hrs
    obtain ⟨y, hy, hv⟩ := mem_gsupp_bind
      (oa := wireEval (lowerPrefixOpC ℓ Pt MP w hw0 cStep)
        (.cons sv (.cons (Sum.inr sv) (.cons s (.cons (Sum.inl (Sum.inr sv)) .nil))))) hrs
    obtain rfl := eq_of_mem_gsupp_retW (AnsPred.inl A) hv
    obtain ⟨hA1, hA2, hA3, hA4⟩ := hSt m hm _ (by exact ⟨hR2, hGs, hRs⟩) y hy
    exact ⟨hA1, hA2, hA3, fun _ hW => hAns _ hA4 hW⟩
  · -- `.sm` arm.
    obtain ⟨sm, hsm⟩ : ∃ sm, (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inr ⟨i, sq⟩) =
        Sum.inr sm := by
      rcases sq with (((_ | _) | _) | _) | _ <;> exact ⟨_, rfl⟩
    rw [hsm] at hrs
    let ρs : Env [.prod .nat (_root_.ReductionDsl.smQT (ℓ := ℓ) (Pt := Pt)),
        PrefixExecSigmaTy S ℓ Pt, (CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).Q] :=
      .cons sm (.cons s (.cons (Sum.inr sm) .nil))
    have huIn : qTot + 1 + (qTot - (m + 1)) ≤ qTot + 1 + (qTot - m) := by omega
    have hp : rs ∈ gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
        (wireEval (Comp.ite (.eqN (.fst .v0) (.nat kNat))
          (lowerPrefixOpC ℓ Pt MP w hw0
            (.bind cExtStep (.ret (.pair (.inr (.fst .v0)) (.pair (.snd .v0) (.snd .v2))))))
          (lowerPrefixOpC ℓ Pt MP w hw0
            (.bind cLocStep (.ret (.pair (.inr (.fst .v0)) (.snd .v0)))))) ρs) := hrs
    dsimp only [wireEval] at hp
    split at hp
    · -- Promoted external session.
      obtain ⟨y, hy, hv⟩ := mem_gsupp_bind
        (oa := wireEval (lowerPrefixOpC ℓ Pt MP w hw0 cExtStep) ρs) hp
      obtain rfl := eq_of_mem_gsupp_retW (AnsPred.inl A) hv
      have hPost : ExtSmDrvPost s.1 y.2 := hExtDrv ρs trivial y hy
      have hPres := extSmDrvPost_preserves (nIO := nIO) (b := b) (qStart := qStart) huIn hPost
      have hdrv : y.2.2.2.2.2.2.1 = s.1.2.2.2.2.2.1 := congrArg Prod.fst hPost.2.2.2.2.1
      refine ⟨⟨by omega, hPres.1 hSem⟩, hPres.2.1 hGs, ?_,
        fun hHon _ => hExtHon hHon _ ρs trivial y hy⟩
      show R_st y.2.2.2.2.2.2.1
      rw [hdrv]; exact hRs
    · -- Local session.
      obtain ⟨y, hy, hv⟩ := mem_gsupp_bind
        (oa := wireEval (lowerPrefixOpC ℓ Pt MP w hw0 cLocStep) ρs) hp
      obtain rfl := eq_of_mem_gsupp_retW (AnsPred.inl A) hv
      have hLoc' := hLoc (qTot + 1 + (qTot - (m + 1))) (by omega) (P := fun ρ => ρ = ρs)
        (fun ρ h => by subst h; exact hSem) (fun ρ h => by subst h; exact hGs) ρs rfl y hy
      have huEq : qTot + 1 + (qTot - (m + 1)) + 1 = qTot + 1 + (qTot - m) := by omega
      rw [huEq] at hLoc'
      obtain ⟨hL1, hL2, hL3, hL4⟩ := hLoc'
      have hdrv : y.2.1.2.2.2.2.2.1 = s.1.2.2.2.2.2.1 := congrArg Prod.fst hL4
      refine ⟨⟨by omega, hL1⟩, hL2, ?_, fun _ hW => hAns _ hL3 hW⟩
      show R_st y.2.1.2.2.2.2.2.1
      rw [hdrv]; exact hRs

/-- **Core `handlePost` closer** on `Rp' := haltedPurePrefixRed2Guarded`. -/
theorem handlePost_post_of_arms {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    (R_st : (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote → Prop)
    (hu144 : 2 * qTot + 2 ≤ 2 ^ 144)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (hMPrim : MPrimGuardOn A)
    (hKiPost : PrefixKiPostArm S ℓ MP w nIO hWin A b qStart qTot R_st)
    (hStartPost : PrefixStartPostArm S ℓ MP w nIO hWin A b qStart qTot R_st) :
    PrefixPostOKFor S ℓ MP w nIO (hwPos hWin) A b qStart qTot R_st
      (haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k).handlePost := by
  have hw0 := hwPos hWin
  let b_on := onlineClampedBudget b
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
    qStart
  let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
    b qStart qDR qInst).prefixRed k
  let R0_sat := withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig)
  let Γ0 : List (Ty (atomicSig ℓ Pt)) :=
    [PrefixExecSigmaTy S ℓ Pt, (CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).Q]
  let KQ := _root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S
  let SID := _root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S
  let SMQ : Ty (atomicSig ℓ Pt) := .prod .nat (_root_.ReductionDsl.smQT (ℓ := ℓ) (Pt := Pt))
  let cKi := prefixKiStepHaltedC subs0 b_on (Γ := KQ :: .sum KQ SID :: Γ0) .v2 .v0
  let cStep := localStartHaltedClampedC (S := S) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT) b_on qStart false
    (Γ := SID :: .sum KQ SID :: Γ0) .v2 .v0
  let cExtStep := extSmStepHaltedC (S := S) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT) b_on nInst (Γ := SMQ :: Γ0)
    (.nat (min k nInst)) (.fst .v1) (.snd .v0)
  let cLocStep := haltedStepLocalSmGenC (stOps ℓ MP) (e2eSessionTargetIface ℓ Pt) rfl
    b_on qStart qInst qep (Γ := SMQ :: Γ0) .v1 (.fst .v0) (.snd .v0)
  have hPostEq : R_orig.handlePost =
      .caseSum .v1
        (.caseSum .v0 cKi (.bind cStep (.ret (.pair (.inl (.inr (.fst .v0))) (.snd .v0)))))
        (.ite (.eqN (.fst .v0) (.nat (min k nInst)))
          (.bind cExtStep (.ret (.pair (.inr (.fst .v0)) (.pair (.snd .v0) (.snd .v2)))))
          (.bind cLocStep (.ret (.pair (.inr (.fst .v0)) (.snd .v0))))) := rfl
  exact handlePost_post_for S ℓ MP w nIO hWin b qStart qTot R_st hu144 A (min k nInst)
    (gE := qEncBundle32OkPureE S ℓ Pt (σ := PrefixExecSigmaTy S ℓ Pt))
    (cPost0 := (haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k).handlePost)
    (cKi := cKi) (cStep := cStep) (cExtStep := cExtStep) (cLocStep := cLocStep) rfl
    (fun s t => qEncBundle32OkPureE_eval S ℓ w (σ := PrefixExecSigmaTy S ℓ Pt) s t)
    (fun ρ =>
      (((gsupp_liftPureRed2_phases (W := SessG ℓ) MP R0_sat A).2.2.2.2.1 ρ).trans
        (liftC_withCodec2Sat_reSampR2_handlePost S ℓ MP w hw0 R_orig (AnsPred.inl A) ρ)).trans
        (congrArg (fun c => gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
          (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 c) ρ)) hPostEq))
    (fun m hm kq => hKiPost hMPrim m hm .v2 .v0 rfl rfl kq)
    (fun m hm => hStartPost hMPrim m hm .v2 .v0 rfl rfl)
    (extSmStepHaltedC_drvPost A b_on nInst _ _ _ rfl rfl rfl)
    (fun hHon t => extSmStepHaltedC_honest_resp S ℓ w MP hWin hHon t b_on nInst _ _ _ rfl rfl rfl)
    (fun u hu {_} hS hG => haltedStepLocalSm_prefixSmSem S ℓ MP qep w hWin hMPrim b qStart qInst
      u hu _ _ _ rfl rfl rfl hS hG)

end HandlePost

end PostSemPart

section PostClosedPart

open _root_.MainSecurity (BitCodec RAMWordWindow ShortAnsAt)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs)
open _root_.ReductionDsl (Comp atomicPureOps)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat bhAnsBudgetTight)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsInvDef (KindGsInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim
  (haltedPurePrefixRed2Guarded)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSuppBase (PrefixKiRespLenInv
  localStartHaltedClampedC_pres_kiRespLen prefixKiStepHaltedC_prefixSem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit (PrefixReach2
  PrefixReach2Sem prefixReach2_iff)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem (MPrimGuardOn
  PrefixSessHonestAns)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixStartSem
  (localStartHaltedClampedC_prefixSem)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (prefixLiftIface)

/-! ## §1. Arm Discharges at `R_st := PrefixKiRespLenInv` -/

section Arms

/-- **`.ki` arm** (`PrefixKiPostArm`) at `R_st := PrefixKiRespLenInv`, from
`prefixKiStepHaltedC_prefixSem`. -/
theorem prefixKiPostArm_kiRespLen {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hWin : RAMWordWindow w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin)))
    (b : QueryBudget) (qStart qTot : ℕ) :
    PrefixKiPostArm S ℓ MP w nIO hWin A b qStart qTot
      (PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt)) := by
  intro hMPrim m hm Γ σHE kqE hqS _ kq ρ hp y hy
  have hK := prefixKiStepHaltedC_prefixSem S ℓ MP w hWin hMPrim
    (b := b) (qStart := qStart) (u := qTot + 1 + (qTot - (m + 1)))
    (u' := qTot + 1 + (qTot - m)) (by omega) _ σHE kqE hqS (P := fun ρ' => ρ' = ρ)
    (fun ρ' hρ' => by
      subst hρ'
      exact ⟨((prefixReach2_iff S ℓ nIO b qStart qTot (m + 1) _).1 hp.2.2.2.1).2.2,
        hp.2.2.2.2.2, hp.2.2.2.2.1⟩)
    ρ rfl y hy
  exact ⟨⟨Nat.le_of_lt hm, hK.2.1.1⟩, hK.2.1.2.2, hK.2.1.2.1, hK.2.2⟩

/-- **`.ctl` arm** (`PrefixStartPostArm`) at `R_st := PrefixKiRespLenInv`, from
`localStartHaltedClampedC_prefixSem` and `localStartHaltedClampedC_pres_kiRespLen`. -/
theorem prefixStartPostArm_kiRespLen {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hWin : RAMWordWindow w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin)))
    (b : QueryBudget) (qStart qTot : ℕ) :
    PrefixStartPostArm S ℓ MP w nIO hWin A b qStart qTot
      (PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt)) := by
  intro hMPrim m hm Γ σHE sidE hqS hqSid ρ hp y hy
  have hR2 := (prefixReach2_iff S ℓ nIO b qStart qTot (m + 1) _).1 hp.1
  have hSt := localStartHaltedClampedC_prefixSem S ℓ w MP hWin hMPrim le_rfl qStart false
    (u := qTot + 1 + (qTot - (m + 1))) (u' := qTot + 1 + (qTot - m)) (by omega)
    σHE sidE hqS hqSid (P := fun ρ' => ρ' = ρ)
    (fun ρ' hρ' => by subst hρ'; exact hR2.2.2)
    (fun ρ' hρ' => by subst hρ'; exact hp.2.1)
    ρ rfl y hy
  have hKi := localStartHaltedClampedC_pres_kiRespLen S ℓ MP w (hwPos hWin)
    (onlineClampedBudget b) qStart false A σHE sidE hqS (P := fun ρ' => ρ' = ρ)
    (fun ρ' hρ' => by subst hρ'; exact hp.2.2)
    ρ rfl y hy
  have hInstLen : (σHE.eval ρ).1.2.2.2.1.length ≤ qTot + 1 + (qTot - (m + 1)) :=
    hR2.1.1.2.2.2.1.1
  exact ⟨⟨Nat.le_of_lt hm, hSt.1⟩, hSt.2.1, hKi, hSt.2.2.2.2 (by omega)⟩

end Arms

/-! ## §2. Unconditional `handlePost` Closers -/

section HandlePost

/-- **Core unconditional `handlePost` closer** on `Rp' := haltedPurePrefixRed2Guarded` at
`R_st := PrefixKiRespLenInv` (zero arm hypotheses). -/
theorem handlePost_closed_post {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    (hu144 : 2 * qTot + 2 ≤ 2 ^ 144)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (hMPrim : MPrimGuardOn A) :
    PrefixPostOKFor S ℓ MP w nIO (hwPos hWin) A b qStart qTot
      (PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt))
      (haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k).handlePost :=
  handlePost_post_of_arms S ℓ MP qep w nIO hWin b qStart qDR qInst k qTot _ hu144 hMPrim
    (prefixKiPostArm_kiRespLen S ℓ MP w nIO hWin A b qStart qTot)
    (prefixStartPostArm_kiRespLen S ℓ MP w nIO hWin A b qStart qTot)

/-- **Unconditional Stage-2 `handlePost` reachability closer** (only `MPrimGuardOn A`). -/
theorem handlePost_closed_reach2Sem {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    (hu144 : 2 * qTot + 2 ≤ 2 ^ 144)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (hMPrim : MPrimGuardOn A) :
    let cPost : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
        [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
        (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt)) :=
      (haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k).handlePost
    ∀ m, m < qTot → ∀ (s : (PrefixExecSigmaTy S ℓ Pt).denote) (t : (BhG S ℓ).Domain),
      PrefixReach2 S ℓ nIO b qStart qTot (m + 1) s → KindGsInv S ℓ s →
      PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) s.1.2.2.2.2.2.1 →
      (BitCodec.encode t).length ≤ nIO →
      ∀ rs ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) A
        (wireEval cPost (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
        PrefixReach2Sem S ℓ b qStart qTot m rs.2 ∧ KindGsInv S ℓ rs.2 ∧
          PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) rs.2.1.2.2.2.2.2.1 :=
  fun m hm s t hR2 hGs hRs hLen rs hrs =>
    let h := handlePost_closed_post S ℓ MP qep w nIO hWin b qStart qDR qInst k qTot hu144 hMPrim
      m hm s t hR2 hGs hRs hLen rs hrs
    ⟨h.1, h.2.1, h.2.2.1⟩

/-- **Unconditional Stage-2 `handlePost` honest-answer closer** (`PrefixAnsOK.2.2`). -/
theorem handlePost_closed_honest_ans {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    (hu144 : 2 * qTot + 2 ≤ 2 ^ 144) (huW : 2 * qTot + 4 < 2 ^ (w - 32))
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (hMPrim : MPrimGuardOn A)
    (hHon : PrefixSessHonestAns A) :
    let cPost : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
        [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
        (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt)) :=
      (haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k).handlePost
    ∀ m, m < qTot → ∀ (s : (PrefixExecSigmaTy S ℓ Pt).denote) (t : (BhG S ℓ).Domain),
      PrefixReach2 S ℓ nIO b qStart qTot (m + 1) s → KindGsInv S ℓ s →
      PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) s.1.2.2.2.2.2.1 →
      (BitCodec.encode t).length ≤ nIO →
      ∀ rs ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) A
        (wireEval cPost (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
        ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t
            ((e2eTargetGameCodecSat S ℓ Pt w).rdec t rs.1) ∧
          BhAnsWordWFSat w S ℓ t ((e2eTargetGameCodecSat S ℓ Pt w).rdec t rs.1) :=
  fun m hm s t hR2 hGs hRs hLen rs hrs =>
    (handlePost_closed_post S ℓ MP qep w nIO hWin b qStart qDR qInst k qTot hu144 hMPrim
      m hm s t hR2 hGs hRs hLen rs hrs).2.2.2 hHon huW

end HandlePost

end PostClosedPart

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPostClosed
