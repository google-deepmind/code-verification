/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`PqResid1W`, `gdh_pqResid1H` in the statements)
public import Computational.Proofs.WordRAM.Compile.GdhResid1SH
-- proof-setup: allow-public-import (`SigArmHyp`, `sok_liftNoFg`, `sok_liftSess`)
public import Computational.Proofs.WordRAM.Compile.SigAssembly
import Computational.Proofs.WordRAM.Compile.GdhArmsSessH
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm

/-!
# Concrete glue of the 14 hoisted gdh handler arms (`GdhAssemblyH`)
-/

public section

set_option autoImplicit false

open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (liftSigDdhNoFgArm liftSigDdhSessArm gdh1KeyActiveKindStateTy gdhKindInitPrinLeg
   gdhKindGenOpkLeg gdhKindRoArm gdhWrapDelegNoFgLeg)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (gdhKindGenSpkLegH gdhKindAcceptNoOpkSessLegH gdhKindAcceptOpkSessLegH gdhKindInitiateSessLegH)
open Computational.Proofs.WordRAM.Compile.NatRangeUnif (Shp.unif caps_of_le unif_mono)
open MainSecurity (RAMMacros)
open ReductionDsl (Ty pqAtomicOps pqAtomicSig pqKeyIndCodec pqSigAndDdhIface)
open SignalPqxdh (QueryBudget Setup keyIndSpec)
open SignalPqxdh.Costed (PB)
open SignalPqxdh.Security.ReductionDsl.KeyInd
  (keyIndRespTy corruptB registerGdhB revealB revealSpkB testB wrapBase2 wrapSim2)

namespace Computational.Proofs.WordRAM.Compile.GdhAssemblyH

open Computational.Proofs.WordRAM.Compile.SigArmPrelude (SigArmHyp)
open Computational.Proofs.WordRAM.Compile.GdhArmsSessH
  (accNoOpkSOKG accOpkSOKG initNoOpkSOKG initOpkSOKG)
open Computational.Proofs.WordRAM.Compile.SigAssembly (sok_liftNoFg sok_liftSess)
open Computational.Proofs.WordRAM.Compile.GdhResid1SH (gdhRH gdh_armGlueH gdh_pqResid1H)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (SOK sok_ret)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW)
open Computational.Proofs.WordRAM.Compile.NatRangePq (pqOpHooks)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (genIfHooks)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.Phase (WidthOK InOK)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.NatRangeReach (NatReach Shp.snd)
open Computational.Proofs.WordRAM.Compile.PqHeadlineT1 (FitsL)
open Computational.Proofs.WordRAM.Compile.PqHeadlineT1Wire (PqResid1W)
open Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm (arm_stepLe arm_stepEq keyInd_outLe)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy mapComp tlSigDdhKeyInd finSidToNatExpr)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (gdh1KeyActiveStateTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK
  (keyIndKFuelsOfBudget fgSessCtrTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (aop)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (atomicRNoneE finPairToNatE finTripleToNatE initPayToNatE accPayToNatE)

sig_sok_arm initPrinSOKG gdh1KeyActiveStateTy .nat (.prod keyIndRespTy gdh1KeyActiveStateTy)
  (gdhKindInitPrinLeg (keyIndKFuelsOfBudget S b).kOn)
sig_sok_arm corruptSOKG gdh1KeyActiveStateTy .nat (.prod keyIndRespTy gdh1KeyActiveStateTy)
  (gdhWrapDelegNoFgLeg fun pa2 sm bSt u => wrapBase2 pa2 sm (corruptB (keyIndKFuelsOfBudget S b).kOn bSt u))
sig_sok_arm genOpkSOKG gdh1KeyActiveStateTy (.prod .nat (.prod .nat .nat)) (.prod keyIndRespTy gdh1KeyActiveStateTy)
  (gdhKindGenOpkLeg (keyIndKFuelsOfBudget S b).kOn)
sig_sok_arm testSOKG gdh1KeyActiveStateTy _root_.SignalPqxdh.LegacyCosted.sidT (.prod keyIndRespTy gdh1KeyActiveStateTy)
  (gdhWrapDelegNoFgLeg fun pa2 sm bSt sid => wrapBase2 pa2 sm (testB (keyIndKFuelsOfBudget S b).kOn bSt sid))
sig_sok_arm revealSOKG gdh1KeyActiveStateTy _root_.SignalPqxdh.LegacyCosted.sidT (.prod keyIndRespTy gdh1KeyActiveStateTy)
  (gdhWrapDelegNoFgLeg fun pa2 sm bSt sid => wrapBase2 pa2 sm (revealB (keyIndKFuelsOfBudget S b).kOn bSt sid))
sig_sok_arm registerSOKG gdh1KeyActiveStateTy (_root_.SignalPqxdh.LegacyCosted.B 32) (.prod keyIndRespTy gdh1KeyActiveStateTy)
  (gdhWrapDelegNoFgLeg fun pa2 sm bSt sk => wrapSim2 pa2 (registerGdhB sm bSt sk))
sig_sok_arm revealSpkSOKG gdh1KeyActiveStateTy (.prod .nat .nat) (.prod keyIndRespTy gdh1KeyActiveStateTy)
  (gdhWrapDelegNoFgLeg fun pa2 sm bSt x => wrapBase2 pa2 sm (revealSpkB (keyIndKFuelsOfBudget S b).kOn bSt x))
sig_sok_arm genSpkSOKG gdh1KeyActiveStateTy (.prod .nat .nat) (.prod keyIndRespTy gdh1KeyActiveStateTy)
  (gdhKindGenSpkLegH (keyIndKFuelsOfBudget S b).kOn)

sig_assembly_arm gdh_arm_c1 gdh1KeyActiveKindStateTy sok_liftNoFg
  (liftSigDdhNoFgArm S (aop (.finVal S.N_id) .v0) (gdhKindInitPrinLeg (keyIndKFuelsOfBudget S b).kOn))
  initPrinSOKG

sig_assembly_arm gdh_arm_c2 gdh1KeyActiveKindStateTy sok_liftNoFg
  (liftSigDdhNoFgArm S (aop (.finVal S.N_id) .v0)
    (gdhWrapDelegNoFgLeg fun pa2 sm bSt u => wrapBase2 pa2 sm (corruptB (keyIndKFuelsOfBudget S b).kOn bSt u)))
  corruptSOKG

sig_assembly_arm gdh_arm_c3 gdh1KeyActiveKindStateTy sok_liftNoFg
  (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0) (gdhKindGenSpkLegH (keyIndKFuelsOfBudget S b).kOn))
  genSpkSOKG

sig_assembly_arm gdh_arm_c4 gdh1KeyActiveKindStateTy sok_liftNoFg
  (liftSigDdhNoFgArm S (finTripleToNatE S.N_id S.N_recv S.N_opk .v0)
    (gdhKindGenOpkLeg (keyIndKFuelsOfBudget S b).kOn))
  genOpkSOKG

sig_assembly_arm gdh_arm_c5 gdh1KeyActiveKindStateTy sok_liftSess
  (liftSigDdhSessArm S (initPayToNatE S.N_send_opk S .v0) (gdhKindInitiateSessLegH S (keyIndKFuelsOfBudget S b) true))
  initOpkSOKG

sig_assembly_arm gdh_arm_c6 gdh1KeyActiveKindStateTy sok_liftSess
  (liftSigDdhSessArm S (initPayToNatE S.N_send_no_opk S .v0) (gdhKindInitiateSessLegH S (keyIndKFuelsOfBudget S b) false))
  initNoOpkSOKG

sig_assembly_arm gdh_arm_c7 gdh1KeyActiveKindStateTy sok_liftSess
  (liftSigDdhSessArm S (accPayToNatE S.N_opk S .v0) (gdhKindAcceptOpkSessLegH S (keyIndKFuelsOfBudget S b)))
  accOpkSOKG

sig_assembly_arm gdh_arm_c8 gdh1KeyActiveKindStateTy sok_liftSess
  (liftSigDdhSessArm S (accPayToNatE S.N_no_opk S .v0) (gdhKindAcceptNoOpkSessLegH S (keyIndKFuelsOfBudget S b)))
  accNoOpkSOKG

sig_assembly_arm gdh_arm_c9 gdh1KeyActiveKindStateTy sok_liftNoFg
  (liftSigDdhNoFgArm S (finSidToNatExpr S .v0)
    (gdhWrapDelegNoFgLeg fun pa2 sm bSt sid => wrapBase2 pa2 sm (testB (keyIndKFuelsOfBudget S b).kOn bSt sid)))
  testSOKG

sig_sok_ro_arm gdh_arm_c10 gdh1KeyActiveKindStateTy (gdhKindRoArm S (keyIndKFuelsOfBudget S b))

/-- Arm `c11` in its dispatch-branch context at state shape `unif Bk Nk`. -/
theorem gdh_arm_c11 (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat) (S : Setup) (b : QueryBudget)
    (Bk Nk δ Bm Nm Kio : Nat) (A : AnsPred pqSigAndDdhIface)
    (h : SigArmHyp w cap B_A S b Bk Nk Bk Nk δ Bm Nm Kio)
    (E : Nat) (hE : 1024 ≤ E) (hEδ : 65536 * E ≤ δ)
    (hH : (pqOpHooks cap).Sound sEnc)
    (q : Shp (pqKeyIndCodec S).Q) :
    SOK w sEnc A (.cons (Shp.unif cap Bk Nk ReductionDsl.Ty.unit) (.cons (Shp.unif cap Bk Nk gdh1KeyActiveKindStateTy) (.cons q .nil)))
      (.ret (.pair atomicRNoneE .v1))
      (Shp.unif cap (Bk + δ) (Nk + δ) (.prod (pqKeyIndCodec S).R gdh1KeyActiveKindStateTy)) := by
  refine sok_ret (pqOpHooks cap) hH ?_ ?_
  · have h' := h; cases h'; sig_sexpr h cap Bm Nm
  · refine ⟨?_, unif_mono cap h.hm (by omega) (by omega) _⟩
    have h' := h; cases h'; sig_sexpr h cap Bm Nm

sig_assembly_arm gdh_arm_c12 gdh1KeyActiveKindStateTy sok_liftNoFg
  (liftSigDdhNoFgArm S (finSidToNatExpr S .v0)
    (gdhWrapDelegNoFgLeg fun pa2 sm bSt sid => wrapBase2 pa2 sm (revealB (keyIndKFuelsOfBudget S b).kOn bSt sid)))
  revealSOKG

sig_assembly_arm gdh_arm_c13 gdh1KeyActiveKindStateTy sok_liftNoFg
  (liftSigDdhNoFgArm S .v0
    (gdhWrapDelegNoFgLeg fun pa2 sm bSt sk => wrapSim2 pa2 (registerGdhB sm bSt sk)))
  registerSOKG

sig_assembly_arm gdh_arm_c14 gdh1KeyActiveKindStateTy sok_liftNoFg
  (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0)
    (gdhWrapDelegNoFgLeg fun pa2 sm bSt x => wrapBase2 pa2 sm (revealSpkB (keyIndKFuelsOfBudget S b).kOn bSt x)))
  revealSpkSOKG

/-- The state shape after `k` handler steps: uniform at `(Bk0 + k * δ, Nk0 + k * δ)`. -/
abbrev gdhσA (cap : pqAtomicSig.Base → Nat → Nat) (Bk0 Nk0 δ : Nat) (k : Nat) :
    Shp gdh1KeyActiveKindStateTy :=
  Shp.unif cap (Bk0 + k * δ) (Nk0 + k * δ) gdh1KeyActiveKindStateTy

theorem gdh_stepLe (k q δ : Nat) (hk : k < q) (B0 : Nat) : B0 + k * δ + δ ≤ B0 + q * δ :=
  arm_stepLe k q δ hk B0

theorem gdh_stepEq (k δ B0 : Nat) : B0 + k * δ + δ ≤ B0 + (k + 1) * δ :=
  arm_stepEq k δ B0

/-- Output glue: the arm output `unif (Bk + δ)` sits below `(Ur, σA (k + 1))`. -/
theorem gdh_outLe (cap : pqAtomicSig.Base → Nat → Nat) (hm : ∀ x B B', B ≤ B' → cap x B ≤ cap x B')
    (S : Setup) (Bk0 Nk0 δ qFuel k : Nat) (hk : k < qFuel) :
    Shp.Le (.prod (pqKeyIndCodec S).R gdh1KeyActiveKindStateTy)
      (Shp.unif cap (Bk0 + k * δ + δ) (Nk0 + k * δ + δ) (.prod (pqKeyIndCodec S).R gdh1KeyActiveKindStateTy))
      (Shp.unif cap (Bk0 + qFuel * δ) (Nk0 + qFuel * δ) (pqKeyIndCodec S).R, gdhσA cap Bk0 Nk0 δ (k + 1)) :=
  keyInd_outLe cap hm S gdh1KeyActiveKindStateTy Bk0 Nk0 δ qFuel k hk

/-- **`PqResid1W` for the hoisted gdh reduction, all 14 arms discharged.** -/
theorem gdh_pqResid1FH (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat) (S : Setup)
    (b : QueryBudget) (Bk0 Nk0 δ Bm Nm Kio : Nat) (A : AnsPred pqSigAndDdhIface)
    (E : Nat) (hE : 1024 ≤ E) (hEδ : 65536 * E ≤ δ)
    (hH : (pqOpHooks cap).Sound sEnc)
    (hS : (genIfHooks pqSigAndDdhIface cap B_A).SmpSound sEnc)
    (hA : (genIfHooks pqSigAndDdhIface cap B_A).AnsSound sEnc A)
    {M : RAMMacros} {Q_in : (keyIndSpec S).Domain → Prop} {EX : ExtCode pqAtomicOps}
    {EC : ExtCodeC pqAtomicOps pqSigAndDdhIface} {cc : CodecCode pqAtomicSig}
    {HB xI xS xF Δ : Nat} {x : (_root_.ReductionDsl.Ty.prod (PB 32) (PB 32)).denote} {qFuel Wb L Kb : Nat}
    {Bq Nq : Nat} (hBq : Bq ≤ Bk0) (hNq : Nq ≤ Nk0)
    (xA : Shp (_root_.ReductionDsl.Ty.prod (PB 32) (PB 32))) (bA : Shp ReductionDsl.Ty.bool) (Uo : Shp (PB 32))
    (hArm : ∀ k, k < qFuel →
      SigArmHyp w cap B_A S b (Bk0 + k * δ) (Nk0 + k * δ) (Bk0 + k * δ) (Nk0 + k * δ) δ Bm Nm Kio)
    (hInit : ∃ U, SOK w sEnc A (.cons xA .nil) (gdhRH S b).init U ∧
      Shp.Le (gdhRH S b).σ (Shp.snd U) (gdhσA cap Bk0 Nk0 δ 0))
    (hFin : ∀ k, k ≤ qFuel →
      SOK w sEnc A (.cons (gdhσA cap Bk0 Nk0 δ k) (.cons bA .nil)) (gdhRH S b).finish Uo)
    (hx : Sat sEnc (_root_.ReductionDsl.Ty.prod (PB 32) (PB 32)) xA x)
    (hQ : ∀ t, Q_in t → Sat sEnc (pqKeyIndCodec S).Q (Shp.unif cap Bq Nq _) ((pqKeyIndCodec S).qenc t))
    (hb : ∀ b' : ReductionDsl.Ty.bool.denote, Sat sEnc ReductionDsl.Ty.bool bA b')
    (hUr : ∀ v, Sat sEnc (pqKeyIndCodec S).R
      (Shp.unif cap (Bk0 + qFuel * δ) (Nk0 + qFuel * δ) _) v → FitsL Wb L (pqKeyIndCodec S).R v)
    (hUo : ∀ v, Sat sEnc (PB 32) Uo v → FitsL Wb L (PB 32) v)
    (envInit : ∃ W0, W0 ≤ Wb ∧ ReductionDsl.Env.Fits W0 (.cons x .nil))
    (envStep : ∀ k (s : (gdhRH S b).σ.denote) t, k < qFuel →
      Sat sEnc (gdhRH S b).σ (gdhσA cap Bk0 Nk0 δ k) s → Q_in t →
      ∃ W0, W0 ≤ Wb ∧ ReductionDsl.Env.Fits W0 (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))
    (envFin : ∀ k (s : (gdhRH S b).σ.denote) (b' : ReductionDsl.Ty.bool.denote), k ≤ qFuel →
      Sat sEnc (gdhRH S b).σ (gdhσA cap Bk0 Nk0 δ k) s → ∃ W0, W0 ≤ Wb ∧ ReductionDsl.Env.Fits W0 (.cons s (.cons b' .nil)))
    (width : WidthOK w HB Δ qFuel cc.tS)
    (ΔInit : cc.tD + (35 * (gdhRH S b).init.cost + xI) ≤ Δ)
    (ΔStep : cc.tD + (35 * (gdhRH S b).handle.cost + xS) ≤ Δ)
    (ΔFin : cc.tD + (35 * (gdhRH S b).finish.cost + xF) ≤ Δ)
    (inX : ValFitsW w sEnc (_root_.ReductionDsl.Ty.prod (PB 32) (PB 32)) x ∧ InOK w HB (@MainSecurity.BitCodec.encode _ ((_root_.ReductionDsl.Ty.prod (PB 32) (PB 32)).wordCodec w) x))
    (blobInit : ReductionDsl.Ty.BaseFits Kb (_root_.ReductionDsl.Ty.prod (PB 32) (PB 32)) x)
    (blobStep : ∀ k (s : (gdhRH S b).σ.denote) t, k < qFuel → Sat sEnc (gdhRH S b).σ (gdhσA cap Bk0 Nk0 δ k) s → Q_in t →
      (gdhRH S b).σ.BaseFits Kb s ∧ (pqKeyIndCodec S).Q.BaseFits Kb ((pqKeyIndCodec S).qenc t))
    (blobFin : ∀ k (s : (gdhRH S b).σ.denote) (b' : (ReductionDsl.Ty.bool : Ty pqAtomicSig).denote), k ≤ qFuel → Sat sEnc (gdhRH S b).σ (gdhσA cap Bk0 Nk0 δ k) s →
      (gdhRH S b).σ.BaseFits Kb s ∧ (ReductionDsl.Ty.bool : Ty pqAtomicSig).BaseFits Kb b') :
    PqResid1W w M A Q_in EX EC (gdhRH S b) cc HB xI xS xF Δ
      (NatReach sEnc (gdhRH S b) qFuel (gdhσA cap Bk0 Nk0 δ)) x qFuel Wb L Kb := by
  let g := fun k hk {Γ} {a : Ty pqAtomicSig} {ε} {c} h =>
    gdh_armGlueH (w := w) (A := A) (Γ := Γ) (ε := ε) (c := c) (unif_mono cap (hArm k hk).hm (show Bq ≤ Bk0 + k * δ by omega) (show Nq ≤ Nk0 + k * δ by omega) a)
      (gdh_outLe cap (hArm k hk).hm S Bk0 Nk0 δ qFuel k hk) h
  exact gdh_pqResid1H (pqOpHooks cap) hH S b (gdhσA cap Bk0 Nk0 δ) xA (Shp.unif cap Bq Nq _) bA
    (Shp.unif cap (Bk0 + qFuel * δ) (Nk0 + qFuel * δ) _) Uo rfl hInit hFin (fun _ _ => trivial)
    (fun k hk => g k hk (gdh_arm_c1 w cap B_A S b _ _ δ Bm Nm Kio A (hArm k hk) E hE hEδ hH hS hA _))
    (fun k hk => g k hk (gdh_arm_c2 w cap B_A S b _ _ δ Bm Nm Kio A (hArm k hk) E hE hEδ hH hS hA _))
    (fun k hk => g k hk (gdh_arm_c3 w cap B_A S b _ _ δ Bm Nm Kio A (hArm k hk) E hE hEδ hH hS hA _))
    (fun k hk => g k hk (gdh_arm_c4 w cap B_A S b _ _ δ Bm Nm Kio A (hArm k hk) E hE hEδ hH hS hA _))
    (fun k hk => g k hk (gdh_arm_c5 w cap B_A S b _ _ δ Bm Nm Kio A (hArm k hk) E hE hEδ hH hS hA _))
    (fun k hk => g k hk (gdh_arm_c6 w cap B_A S b _ _ δ Bm Nm Kio A (hArm k hk) E hE hEδ hH hS hA _))
    (fun k hk => g k hk (gdh_arm_c7 w cap B_A S b _ _ δ Bm Nm Kio A (hArm k hk) E hE hEδ hH hS hA _))
    (fun k hk => g k hk (gdh_arm_c8 w cap B_A S b _ _ δ Bm Nm Kio A (hArm k hk) E hE hEδ hH hS hA _))
    (fun k hk => g k hk (gdh_arm_c9 w cap B_A S b _ _ δ Bm Nm Kio A (hArm k hk) E hE hEδ hH hS hA _))
    (fun k hk => g k hk (gdh_arm_c10 w cap B_A S b _ _ δ Bm Nm Kio A (hArm k hk) E hE hEδ hH hS hA _))
    (fun k hk => g k hk (gdh_arm_c11 w cap B_A S b _ _ δ Bm Nm Kio A (hArm k hk) E hE hEδ hH _))
    (fun k hk => g k hk (gdh_arm_c12 w cap B_A S b _ _ δ Bm Nm Kio A (hArm k hk) E hE hEδ hH hS hA _))
    (fun k hk => g k hk (gdh_arm_c13 w cap B_A S b _ _ δ Bm Nm Kio A (hArm k hk) E hE hEδ hH hS hA _))
    (fun k hk => g k hk (gdh_arm_c14 w cap B_A S b _ _ δ Bm Nm Kio A (hArm k hk) E hE hEδ hH hS hA _))
    hx hQ hb hUr hUo envInit envStep envFin width ΔInit ΔStep ΔFin inX blobInit blobStep blobFin

end Computational.Proofs.WordRAM.Compile.GdhAssemblyH
