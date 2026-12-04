/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXStep  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhRespEnc  -- proof-setup: allow-public-import

/-!
# `canonAuTGdhR` handle: per-kind encoded response length (`AuthGdhRespStep`)

Untrusted, proof-side only.

Re-certifies the 12 `handle` arms at a tight state shape `auGdhTightStShp` (root-KDF / RO-cache
`(rk1, ck1)` outputs at `32` bytes) with the `O(1)` response shape `auGdhRespShpK 30000 932068`
(no `L4` dependence), plus the two random-oracle arms at `auGdhRespShpK 0 0`. The encoded
`authRdec` length then follows constructor-wise (`authRdec_encode_le_of_valLev`).
-/

public section

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhRespStep

open _root_.SignalPqxdh (QueryBudget Setup)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authQueryAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2ShadowStTy
  a1gArm_initPrin a1gArm_corrupt a1gArm_genOPK a1gArm_recv a1gArm_roQuery a1gArm_revealDh
  a1gArm_registerKey)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1gArm_sendH
  a1gArm_genSPKH a1gArm_roRootQueryH a1g2KindProgH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (BLen CheckPostGen EnvLevShp TyLev
  auSigQShp checkCompPost tyLevConst envLevCapOk)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (checkPostGen_dispatchAuthQ_gdh)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhRespEnc (auGdhRespShpK)

/-! ## Tight shapes -/

section Shapes

/-- Tight post-fixed-point `TyLev` shape on `a1g2ShadowStTy`: as `auGdhStShp`, but with the
`rootL`, `fgRootSess`, and `fgRootRoAvl` `(rk1, ck1)` outputs at `BLen.const 32`. -/
@[expose] def auGdhTightStShp : TyLev a1g2ShadowStTy :=
  let c0 : BLen := BLen.const 0
  let c32 : BLen := BLen.const 32
  let c15k : BLen := BLen.const 14564
  let g30k : BLen := ⟨30000, 0, 0, 0, 1⟩
  let g100k : BLen := ⟨100000, 0, 0, 0, 1⟩
  let dkShp : BLen × (BLen × BLen) := (c32, (c32, c32))
  let fgPosShp := tyLevConst g30k
    (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      _root_.SignalPqxdh.Security.ReductionDsl.fgPosTy)
  let fgPatchShp := (fgPosShp, (fgPosShp, (fgPosShp, (fgPosShp, (g30k, dkShp)))))
  let rootEntryShp : TyLev (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.rootEntryTy) :=
    (g30k, (fgPosShp, (c32, c32)))
  let authStShp : TyLev (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      _root_.SignalPqxdh.Security.ReductionDsl.authStateTy) :=
    (tyLevConst c0 _, (tyLevConst c0 _, ((tyLevConst c0 _, tyLevConst c15k _),
      (tyLevConst g30k _, (tyLevConst g30k _, (tyLevConst g30k _, (tyLevConst g30k _,
        (tyLevConst g30k _, (tyLevConst g30k _, (tyLevConst g30k _,
          (tyLevConst g30k _, (tyLevConst g30k _, (tyLevConst g30k _, (tyLevConst g30k _,
            ((g100k, dkShp), (tyLevConst g30k _, tyLevConst g30k _))))))))))))))))
  let fgSimShp : TyLev (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgSimTy) :=
    (authStShp, (fgPatchShp, (rootEntryShp,
      ((g100k, dkShp), (g100k, (tyLevConst g30k _, tyLevConst g30k _))))))
  let fgRoAvlShp : TyLev Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgRoAvlTy :=
    (tyLevConst c0 _, (tyLevConst c0 _, ((g100k, (dkShp, tyLevConst c0 _)), tyLevConst c0 _)))
  let fgRootRoAvlShp : TyLev Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgRootRoAvlTy :=
    (tyLevConst c0 _, (tyLevConst c0 _, (((g30k, g30k), ((c32, c32), tyLevConst c0 _)), tyLevConst c0 _)))
  let rawAvlShp : TyLev Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.rawAvlTy :=
    (tyLevConst c0 _, (tyLevConst c0 _, ((g100k, dkShp), tyLevConst c0 _)))
  let auxShp : TyLev Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgAuthShadowAuxTy :=
    ((tyLevConst c0 _, fgPatchShp),
      (tyLevConst c0 _, (fgRoAvlShp, ((tyLevConst c0 _, rootEntryShp),
        (tyLevConst c0 _, (fgRootRoAvlShp, rawAvlShp))))))
  (((tyLevConst c32 _, fgSimShp), tyLevConst c0 _), auxShp)

/-- Tight `handle` post shape (all arms). -/
@[expose] def auGdhTightHdlPostShp :
    TyLev (.prod Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRespAtomicTy
      a1g2ShadowStTy) :=
  (auGdhRespShpK 30000 932068, auGdhTightStShp)

/-- Random-oracle arm post shape (`roQuery` / `roRootQuery`). -/
@[expose] def auGdhRoHdlPostShp :
    TyLev (.prod Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRespAtomicTy
      a1g2ShadowStTy) :=
  (auGdhRespShpK 0 0, auGdhTightStShp)

end Shapes

/-! ## Tight arm certificates -/

section Certs

theorem auGdh_certR_arm1 (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auSigQShp.1 (.cons auGdhTightStShp (.cons auSigQShp .nil)))
      (a1gArm_initPrin (AuthKindFuels.ofBudget S b)) auGdhTightHdlPostShp = true := by
  kernel_rfl

theorem auGdh_certR_arm2 (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auSigQShp.2.1 (.cons auGdhTightStShp (.cons auSigQShp .nil)))
      (a1gArm_corrupt (AuthKindFuels.ofBudget S b)) auGdhTightHdlPostShp = true := by
  kernel_rfl

theorem auGdh_certR_arm3 (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auSigQShp.2.2.1 (.cons auGdhTightStShp (.cons auSigQShp .nil)))
      (a1gArm_genSPKH (AuthKindFuels.ofBudget S b)) auGdhTightHdlPostShp = true := by
  kernel_rfl

theorem auGdh_certR_arm4 (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auSigQShp.2.2.2.1 (.cons auGdhTightStShp (.cons auSigQShp .nil)))
      (a1gArm_genOPK (AuthKindFuels.ofBudget S b)) auGdhTightHdlPostShp = true := by
  kernel_rfl

theorem auGdh_certR_arm5 (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auSigQShp.2.2.2.2.1 (.cons auGdhTightStShp (.cons auSigQShp .nil)))
      (a1gArm_sendH S (AuthKindFuels.ofBudget S b) true) auGdhTightHdlPostShp = true := by
  kernel_rfl

theorem auGdh_certR_arm6 (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auSigQShp.2.2.2.2.2.1 (.cons auGdhTightStShp (.cons auSigQShp .nil)))
      (a1gArm_sendH S (AuthKindFuels.ofBudget S b) false) auGdhTightHdlPostShp = true := by
  kernel_rfl

theorem auGdh_certR_arm7 (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auSigQShp.2.2.2.2.2.2.1 (.cons auGdhTightStShp (.cons auSigQShp .nil)))
      (a1gArm_recv S (AuthKindFuels.ofBudget S b) true) auGdhTightHdlPostShp = true := by
  kernel_rfl

theorem auGdh_certR_arm8 (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auSigQShp.2.2.2.2.2.2.2.1 (.cons auGdhTightStShp (.cons auSigQShp .nil)))
      (a1gArm_recv S (AuthKindFuels.ofBudget S b) false) auGdhTightHdlPostShp = true := by
  kernel_rfl

theorem auGdh_certR_arm9 (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auSigQShp.2.2.2.2.2.2.2.2.1 (.cons auGdhTightStShp (.cons auSigQShp .nil)))
      (a1gArm_roQuery (AuthKindFuels.ofBudget S b)) auGdhTightHdlPostShp = true := by
  kernel_rfl

theorem auGdh_certR_arm10 (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auSigQShp.2.2.2.2.2.2.2.2.2.1 (.cons auGdhTightStShp (.cons auSigQShp .nil)))
      (a1gArm_roRootQueryH (AuthKindFuels.ofBudget S b)) auGdhTightHdlPostShp = true := by
  kernel_rfl

theorem auGdh_certR_arm11 (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auSigQShp.2.2.2.2.2.2.2.2.2.2.1 (.cons auGdhTightStShp (.cons auSigQShp .nil)))
      (a1gArm_revealDh (AuthKindFuels.ofBudget S b)) auGdhTightHdlPostShp = true := by
  kernel_rfl

theorem auGdh_certR_arm12 (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auSigQShp.2.2.2.2.2.2.2.2.2.2.2 (.cons auGdhTightStShp (.cons auSigQShp .nil)))
      (a1gArm_registerKey (AuthKindFuels.ofBudget S b)) auGdhTightHdlPostShp = true := by
  kernel_rfl

theorem auGdh_certRo_arm9 (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auSigQShp.2.2.2.2.2.2.2.2.1 (.cons auGdhTightStShp (.cons auSigQShp .nil)))
      (a1gArm_roQuery (AuthKindFuels.ofBudget S b)) auGdhRoHdlPostShp = true := by
  kernel_rfl

theorem auGdh_certRo_arm10 (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auSigQShp.2.2.2.2.2.2.2.2.2.1 (.cons auGdhTightStShp (.cons auSigQShp .nil)))
      (a1gArm_roRootQueryH (AuthKindFuels.ofBudget S b)) auGdhRoHdlPostShp = true := by
  kernel_rfl

/-- Tight `CheckPostGen` for the whole `a1g2KindProgH` `handle`. -/
theorem auGdh_checkPostGenR_handle (S : Setup) (b : QueryBudget) :
    CheckPostGen 932068 false (.cons auGdhTightStShp (.cons auSigQShp .nil))
      (clampIn1 (a1g2KindProgH S b)).handle auGdhTightHdlPostShp :=
  checkPostGen_dispatchAuthQ_gdh
    (.leaf (auGdh_certR_arm1 S b)) (.leaf (auGdh_certR_arm2 S b)) (.leaf (auGdh_certR_arm3 S b)) (.leaf (auGdh_certR_arm4 S b)) (.leaf (auGdh_certR_arm5 S b)) (.leaf (auGdh_certR_arm6 S b)) (.leaf (auGdh_certR_arm7 S b)) (.leaf (auGdh_certR_arm8 S b)) (.leaf (auGdh_certR_arm9 S b)) (.leaf (auGdh_certR_arm10 S b)) (.leaf (auGdh_certR_arm11 S b)) (.leaf (auGdh_certR_arm12 S b))

theorem auGdh_envLevCapOkR_handle :
    envLevCapOk (EnvLevShp.cons auGdhTightStShp (EnvLevShp.cons (t := authQueryAtomicTy) auSigQShp
      .nil)) = true := by
  kernel_rfl

end Certs

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhRespStep
