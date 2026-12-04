/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaAllFits  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.LenAIRfl

/-!
# Per-Arm Machine Checks: Recv/Ro/RoRoot/RevealDh/Register Arms (`PqCanonAuthCpaAllFitsChkD`)

**Not trusted.** Untrusted proof module (`std3` axioms only).

`checkPostB … = true` kernel checks split out of `PqCanonAuthCpaAllFits` for build time.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaAllFitsChkD

set_option linter.constructorNameAsVariable false

open _root_.ReductionDsl (Comp Env Expr PB Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (QueryBudget Setup authMaxAdLen authMaxMsgLen)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (cpaPayloadTy cpaStTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (authStateTy idealAuthSessionTy)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim embedTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authFixedAtomicTy authQueryAtomicTy authRecvQAtomicTy authRespAtomicTy
  authSendQAtomicTy corruptFixedKB fixedRoCacheE fixedRootRoCacheE genOpkFixedKB genSpkFixedKB
  initPrin1KeyFixedKB registerFixedKB roBothAvlTy roFixedShadowArmC roRootFixedShadowArmC
  syncRoBothC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBindC shadowFstC shadowInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (cpaBaseArmC
  cpaKindChDoneC cpaKindInitC cpaKindResumeC cpaRebuildE cpaRecvArmC cpaSendSlotKB liftAuthPrim1 shA)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaLev (BLen BLen.const compGrow CtxLev
  evalCompLev tyAllowedB TyLev tyLevConst tyLevLeNormB tyLevOkB tyLevZero)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaAllFits (auCpaPostOutShp auCpaRecvQShp checkPostB cpaArmCtx cpaArmRegister cpaArmRevealDh cpaArmRo
  cpaArmRoRoot gInB)

section ShapesAndChecks

theorem check_armRecv_true_932068 (S : Setup) (F : AuthKindFuels) :
    checkPostB 932068 false (cpaArmCtx 932068 auCpaRecvQShp)
      (cpaRecvArmC S F true) (auCpaPostOutShp 932068) = true := by kernel_rfl
theorem check_armRecv_true_33334 (S : Setup) (F : AuthKindFuels) :
    checkPostB 33334 true (cpaArmCtx 33334 auCpaRecvQShp)
      (cpaRecvArmC S F true) (auCpaPostOutShp 33334) = true := by kernel_rfl

theorem check_armRecv_false_932068 (S : Setup) (F : AuthKindFuels) :
    checkPostB 932068 false (cpaArmCtx 932068 auCpaRecvQShp)
      (cpaRecvArmC S F false) (auCpaPostOutShp 932068) = true := by kernel_rfl
theorem check_armRecv_false_33334 (S : Setup) (F : AuthKindFuels) :
    checkPostB 33334 true (cpaArmCtx 33334 auCpaRecvQShp)
      (cpaRecvArmC S F false) (auCpaPostOutShp 33334) = true := by kernel_rfl

theorem check_armRo_932068 (S : Setup) (F : AuthKindFuels) :
    checkPostB 932068 false (cpaArmCtx 932068 gInB) (cpaArmRo S F) (auCpaPostOutShp 932068) = true := by kernel_rfl
theorem check_armRo_33334 (S : Setup) (F : AuthKindFuels) :
    checkPostB 33334 true (cpaArmCtx 33334 gInB) (cpaArmRo S F) (auCpaPostOutShp 33334) = true := by kernel_rfl

theorem check_armRoRoot_932068 (S : Setup) (F : AuthKindFuels) :
    checkPostB 932068 false (cpaArmCtx 932068 (gInB, gInB)) (cpaArmRoRoot S F) (auCpaPostOutShp 932068) = true := by kernel_rfl
theorem check_armRoRoot_33334 (S : Setup) (F : AuthKindFuels) :
    checkPostB 33334 true (cpaArmCtx 33334 (gInB, gInB)) (cpaArmRoRoot S F) (auCpaPostOutShp 33334) = true := by kernel_rfl

theorem check_armRevealDh_932068 (S : Setup) :
    checkPostB 932068 false (cpaArmCtx 932068 ()) (cpaArmRevealDh S) (auCpaPostOutShp 932068) = true := by kernel_rfl
theorem check_armRevealDh_33334 (S : Setup) :
    checkPostB 33334 true (cpaArmCtx 33334 ()) (cpaArmRevealDh S) (auCpaPostOutShp 33334) = true := by kernel_rfl

theorem check_armRegister_932068 (S : Setup) :
    checkPostB 932068 false (cpaArmCtx 932068 gInB) (cpaArmRegister S) (auCpaPostOutShp 932068) = true := by kernel_rfl
theorem check_armRegister_33334 (S : Setup) :
    checkPostB 33334 true (cpaArmCtx 33334 gInB) (cpaArmRegister S) (auCpaPostOutShp 33334) = true := by kernel_rfl

end ShapesAndChecks

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaAllFitsChkD
