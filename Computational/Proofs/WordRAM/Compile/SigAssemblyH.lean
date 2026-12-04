/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`PqResid1W`, `sig_pqResid1H` in the statements)
public import Computational.Proofs.WordRAM.Compile.SigResid1SH
-- proof-setup: allow-public-import (`sigσA`, `SigArmHyp`, the reused arm theorems)
public import Computational.Proofs.WordRAM.Compile.SigAssembly
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm

/-!
# Concrete glue of the 14 hoisted sig handler arms (`SigAssemblyH`)
-/

public section

set_option autoImplicit false

open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (liftSigDdhNoFgArm liftSigDdhSessArm sig1KeyActiveKindStTy)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (sigKindGenSpkLegH sigKindAcceptNoOpkSessLegH sigKindAcceptOpkSessLegH sigKindInitiateSessLegH)
open Computational.Proofs.WordRAM.Compile.NatRangeUnif (Shp.unif caps_of_le unif_mono)
open MainSecurity (RAMMacros)
open ReductionDsl (Ty pqAtomicOps pqAtomicSig pqKeyIndCodec pqSigAndDdhIface)
open SignalPqxdh (QueryBudget Setup keyIndSpec)
open SignalPqxdh.Costed (PB)

namespace Computational.Proofs.WordRAM.Compile.SigAssemblyH

open Computational.Proofs.WordRAM.Compile.SigArmPrelude (SigArmHyp)
open Computational.Proofs.WordRAM.Compile.SigAssembly
  (sok_liftNoFg sok_liftSess sig_arm_c1 sig_arm_c2 sig_arm_c4 sig_arm_c9 sig_arm_c10 sig_arm_c11
   sig_arm_c12 sig_arm_c13 sig_arm_c14 sigσA sig_outLe)
open Computational.Proofs.WordRAM.Compile.SigResid1SH (sigRH sig_armGlueH sig_pqResid1H)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (SOK)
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
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy mapComp tlSigDdhKeyInd)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (sig1KeyActiveStTy S1ARS)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK
  (keyIndKFuelsOfBudget fgSessCtrTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (finPairToNatE initPayToNatE accPayToNatE)

sig_sok_arm initOpkSOKH (.prod sig1KeyActiveStTy fgSessCtrTy) _ _
  (sigKindInitiateSessLegH S (keyIndKFuelsOfBudget S b) true)
sig_sok_arm initNoOpkSOKH (.prod sig1KeyActiveStTy fgSessCtrTy) _ _
  (sigKindInitiateSessLegH S (keyIndKFuelsOfBudget S b) false)
sig_sok_arm accOpkSOKH (.prod sig1KeyActiveStTy fgSessCtrTy) _ _
  (sigKindAcceptOpkSessLegH S (keyIndKFuelsOfBudget S b))
sig_sok_arm accNoOpkSOKH (.prod sig1KeyActiveStTy fgSessCtrTy) _ _
  (sigKindAcceptNoOpkSessLegH S (keyIndKFuelsOfBudget S b))
sig_sok_arm genSpkSOKH sig1KeyActiveStTy (.prod .nat .nat) S1ARS
  (sigKindGenSpkLegH (keyIndKFuelsOfBudget S b).kOn)

sig_assembly_arm sig_arm_c3H sig1KeyActiveKindStTy sok_liftNoFg
  (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0) (sigKindGenSpkLegH (keyIndKFuelsOfBudget S b).kOn))
  genSpkSOKH

sig_assembly_arm sig_arm_c5H sig1KeyActiveKindStTy sok_liftSess
  (liftSigDdhSessArm S (initPayToNatE S.N_send_opk S .v0) (sigKindInitiateSessLegH S (keyIndKFuelsOfBudget S b) true))
  initOpkSOKH

sig_assembly_arm sig_arm_c6H sig1KeyActiveKindStTy sok_liftSess
  (liftSigDdhSessArm S (initPayToNatE S.N_send_no_opk S .v0) (sigKindInitiateSessLegH S (keyIndKFuelsOfBudget S b) false))
  initNoOpkSOKH

sig_assembly_arm sig_arm_c7H sig1KeyActiveKindStTy sok_liftSess
  (liftSigDdhSessArm S (accPayToNatE S.N_opk S .v0) (sigKindAcceptOpkSessLegH S (keyIndKFuelsOfBudget S b)))
  accOpkSOKH

sig_assembly_arm sig_arm_c8H sig1KeyActiveKindStTy sok_liftSess
  (liftSigDdhSessArm S (accPayToNatE S.N_no_opk S .v0) (sigKindAcceptNoOpkSessLegH S (keyIndKFuelsOfBudget S b)))
  accNoOpkSOKH

/-- **`PqResid1W` for the hoisted sig reduction, all 14 arms discharged.** -/
theorem sig_pqResid1FH (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat) (S : Setup)
    (b : QueryBudget) (Bk0 Nk0 δ Bm Nm Kio : Nat) (A : AnsPred pqSigAndDdhIface)
    (E : Nat) (hE : 1024 ≤ E) (hEδ : 65536 * E ≤ δ)
    (hH : (pqOpHooks cap).Sound sEnc)
    (hS : (genIfHooks pqSigAndDdhIface cap B_A).SmpSound sEnc)
    (hA : (genIfHooks pqSigAndDdhIface cap B_A).AnsSound sEnc A)
    {M : RAMMacros} {Q_in : (keyIndSpec S).Domain → Prop} {EX : ExtCode pqAtomicOps}
    {EC : ExtCodeC pqAtomicOps pqSigAndDdhIface} {cc : CodecCode pqAtomicSig}
    {HB xI xS xF Δ : Nat} {x : (PB 32).denote} {qFuel Wb L Kb : Nat}
    {Bq Nq : Nat} (hBq : Bq ≤ Bk0) (hNq : Nq ≤ Nk0)
    (xA : Shp (PB 32)) (bA : Shp ReductionDsl.Ty.bool) (Uo : Shp (.prod (PB 1569) (PB 64)))
    (hArm : ∀ k, k < qFuel →
      SigArmHyp w cap B_A S b (Bk0 + k * δ) (Nk0 + k * δ) (Bk0 + k * δ) (Nk0 + k * δ) δ Bm Nm Kio)
    (hInit : ∃ U, SOK w sEnc A (.cons xA .nil) (sigRH S b).init U ∧
      Shp.Le (sigRH S b).σ (Shp.snd U) (sigσA cap Bk0 Nk0 δ 0))
    (hFin : ∀ k, k ≤ qFuel →
      SOK w sEnc A (.cons (sigσA cap Bk0 Nk0 δ k) (.cons bA .nil)) (sigRH S b).finish Uo)
    (hx : Sat sEnc (PB 32) xA x)
    (hQ : ∀ t, Q_in t → Sat sEnc (pqKeyIndCodec S).Q (Shp.unif cap Bq Nq _) ((pqKeyIndCodec S).qenc t))
    (hb : ∀ b' : ReductionDsl.Ty.bool.denote, Sat sEnc ReductionDsl.Ty.bool bA b')
    (hUr : ∀ v, Sat sEnc (pqKeyIndCodec S).R
      (Shp.unif cap (Bk0 + qFuel * δ) (Nk0 + qFuel * δ) _) v → FitsL Wb L (pqKeyIndCodec S).R v)
    (hUo : ∀ v, Sat sEnc (.prod (PB 1569) (PB 64)) Uo v → FitsL Wb L (.prod (PB 1569) (PB 64)) v)
    (envInit : ∃ W0, W0 ≤ Wb ∧ ReductionDsl.Env.Fits W0 (.cons x .nil))
    (envStep : ∀ k (s : (sigRH S b).σ.denote) t, k < qFuel →
      Sat sEnc (sigRH S b).σ (sigσA cap Bk0 Nk0 δ k) s → Q_in t →
      ∃ W0, W0 ≤ Wb ∧ ReductionDsl.Env.Fits W0 (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))
    (envFin : ∀ k (s : (sigRH S b).σ.denote) (b' : ReductionDsl.Ty.bool.denote), k ≤ qFuel →
      Sat sEnc (sigRH S b).σ (sigσA cap Bk0 Nk0 δ k) s → ∃ W0, W0 ≤ Wb ∧ ReductionDsl.Env.Fits W0 (.cons s (.cons b' .nil)))
    (width : WidthOK w HB Δ qFuel cc.tS)
    (ΔInit : cc.tD + (35 * (sigRH S b).init.cost + xI) ≤ Δ)
    (ΔStep : cc.tD + (35 * (sigRH S b).handle.cost + xS) ≤ Δ)
    (ΔFin : cc.tD + (35 * (sigRH S b).finish.cost + xF) ≤ Δ)
    (inX : ValFitsW w sEnc (PB 32) x ∧ InOK w HB (@MainSecurity.BitCodec.encode _ ((PB 32).wordCodec w) x))
    (blobInit : ReductionDsl.Ty.BaseFits Kb (PB 32) x)
    (blobStep : ∀ k (s : (sigRH S b).σ.denote) t, k < qFuel → Sat sEnc (sigRH S b).σ (sigσA cap Bk0 Nk0 δ k) s → Q_in t →
      (sigRH S b).σ.BaseFits Kb s ∧ (pqKeyIndCodec S).Q.BaseFits Kb ((pqKeyIndCodec S).qenc t))
    (blobFin : ∀ k (s : (sigRH S b).σ.denote) (b' : (ReductionDsl.Ty.bool : Ty pqAtomicSig).denote), k ≤ qFuel → Sat sEnc (sigRH S b).σ (sigσA cap Bk0 Nk0 δ k) s →
      (sigRH S b).σ.BaseFits Kb s ∧ (ReductionDsl.Ty.bool : Ty pqAtomicSig).BaseFits Kb b') :
    PqResid1W w M A Q_in EX EC (sigRH S b) cc HB xI xS xF Δ
      (NatReach sEnc (sigRH S b) qFuel (sigσA cap Bk0 Nk0 δ)) x qFuel Wb L Kb := by
  let g := fun k hk {Γ} {a : Ty pqAtomicSig} {ε} {c} h =>
    sig_armGlueH (w := w) (A := A) (Γ := Γ) (ε := ε) (c := c) (unif_mono cap (hArm k hk).hm (show Bq ≤ Bk0 + k * δ by omega) (show Nq ≤ Nk0 + k * δ by omega) a)
      (sig_outLe cap (hArm k hk).hm S Bk0 Nk0 δ qFuel k hk) h
  exact sig_pqResid1H (pqOpHooks cap) hH S b (sigσA cap Bk0 Nk0 δ) xA (Shp.unif cap Bq Nq _) bA
    (Shp.unif cap (Bk0 + qFuel * δ) (Nk0 + qFuel * δ) _) Uo rfl hInit hFin (fun _ _ => trivial)
    (fun k hk => g k hk (sig_arm_c1 w cap B_A S b _ _ δ Bm Nm Kio A (hArm k hk) E hE hEδ hH hS hA _))
    (fun k hk => g k hk (sig_arm_c2 w cap B_A S b _ _ δ Bm Nm Kio A (hArm k hk) E hE hEδ hH hS hA _))
    (fun k hk => g k hk (sig_arm_c3H w cap B_A S b _ _ δ Bm Nm Kio A (hArm k hk) E hE hEδ hH hS hA _))
    (fun k hk => g k hk (sig_arm_c4 w cap B_A S b _ _ δ Bm Nm Kio A (hArm k hk) E hE hEδ hH hS hA _))
    (fun k hk => g k hk (sig_arm_c5H w cap B_A S b _ _ δ Bm Nm Kio A (hArm k hk) E hE hEδ hH hS hA _))
    (fun k hk => g k hk (sig_arm_c6H w cap B_A S b _ _ δ Bm Nm Kio A (hArm k hk) E hE hEδ hH hS hA _))
    (fun k hk => g k hk (sig_arm_c7H w cap B_A S b _ _ δ Bm Nm Kio A (hArm k hk) E hE hEδ hH hS hA _))
    (fun k hk => g k hk (sig_arm_c8H w cap B_A S b _ _ δ Bm Nm Kio A (hArm k hk) E hE hEδ hH hS hA _))
    (fun k hk => g k hk (sig_arm_c9 w cap B_A S b _ _ δ Bm Nm Kio A (hArm k hk) E hE hEδ hH hS hA _))
    (fun k hk => g k hk (sig_arm_c10 w cap B_A S b _ _ δ Bm Nm Kio A (hArm k hk) E hE hEδ hH hS hA _))
    (fun k hk => g k hk (sig_arm_c11 w cap B_A S b _ _ δ Bm Nm Kio A (hArm k hk) E hE hEδ hH _))
    (fun k hk => g k hk (sig_arm_c12 w cap B_A S b _ _ δ Bm Nm Kio A (hArm k hk) E hE hEδ hH hS hA _))
    (fun k hk => g k hk (sig_arm_c13 w cap B_A S b _ _ δ Bm Nm Kio A (hArm k hk) E hE hEδ hH hS hA _))
    (fun k hk => g k hk (sig_arm_c14 w cap B_A S b _ _ δ Bm Nm Kio A (hArm k hk) E hE hEδ hH hS hA _))
    hx hQ hb hUr hUo envInit envStep envFin width ΔInit ΔStep ΔFin inX blobInit blobStep blobFin

end Computational.Proofs.WordRAM.Compile.SigAssemblyH
