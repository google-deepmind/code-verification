/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn

/-!
# Tight `O(1)`-Response `CheckPostGen` Arm Certificates for `a1s2KindProgH` (`AuthSigTruncArmCerts`)

Untrusted proof module (`std3` axioms only, `0` raises). Minimal imports (`AuthSigValLev` +
`PqCanonClampIn`) for fast `kernel_rfl` elaboration across `init`, `finish`, and all 12
`a1s2KindHandleH` arms at `(932068, false)` and `(30000, true)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncArmCerts

open _root_.ReductionDsl (Comp Expr PB Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open Computational.Proofs.SignalPqxdh.AtomicLift (exprRename)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1s2ShadowStTy
  a1sArm_corrupt a1sArm_genOPK a1sArm_initPrin a1sArm_recv a1sArm_registerKey a1sArm_revealDh
  a1sArm_roQuery)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1s2KindHandleH
  a1s2KindProgH a1sArm_genSPKH a1sArm_roRootQueryH a1sArm_sendH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (BLen CheckPostGen EnvLevShp TyLev
  auSigFinShp auSigPaShp auSigQShp checkCompPost checkPostGen_dispatchAuthQ checkPostGen_liftCs1
  checkPostGen_liftGdh1 compLNOk compLNOk_dispatchAuthQ evalExprLev tyLevCapOk tyLevConst)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1)

section ArmCerts

/-- Tight post-fixed-point `TyLev` shape on `a1s2ShadowStTy` refining `rootL`, `fgRootSess`, and
`fgRootRoAvl` `(rk1, ck1)` outputs to `BLen.const 32` (`c32`). -/
@[expose] def auSigTightStShp : TyLev a1s2ShadowStTy :=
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
  let a1sStShp : TyLev (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1sStTy) :=
    (((tyLevConst c32 _, fgSimShp), tyLevConst c0 _), (tyLevConst c0 _, (c32, (g30k, g30k))))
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
  (a1sStShp, auxShp)

/-- Tight `O(1)` (`0 * L4`) response shape on `authRespAtomicTy`:
- Arms 0..8 bounded by constants (`30000` on headers/keys, `932068` on `spqrMsg`/`ct`/`pt`,
  giving `< 20,000,000` encoded bits `≤ n + 8 * 2 ^ 23 + 2048` for ALL `n`);
- Arms 9..10 (`roQuery`, `roRootQuery`) bounded by `BLen.const 32` (`< 900 ≤ 3000` bits for ALL `n`). -/
@[expose] def auSigTightRespShp :
    TyLev Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRespAtomicTy :=
  let c0 := BLen.const 0
  let c32 := BLen.const 32
  let c30k := BLen.const 30000
  let cMax := BLen.const 932068
  let pkmShp : TyLev _root_.SignalPqxdh.Costed.preKeyMsgT :=
    (tyLevConst c30k _, (c30k, (cMax, cMax)))
  ((),
  ((c30k, c30k),
  (c30k,
  ((c30k, c30k),
  (tyLevConst c30k _,
  (pkmShp,
  ((tyLevConst c32 _, (c32, (c30k, pkmShp))),
  ((),
  ((tyLevConst c32 _, (c30k, (c30k, cMax))),
  (tyLevConst c32 _,
  ((c32, c32),
   tyLevConst c0 _)))))))))))

@[expose] def auSigTightHdlPostShp :
    TyLev (.prod Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRespAtomicTy
      a1s2ShadowStTy) :=
  (auSigTightRespShp, auSigTightStShp)

@[expose] def auSigTightSimShp :
    TyLev (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgSimTy) :=
  auSigTightStShp.1.1.1.2

@[expose] def auSigTightSessAuxShp :
    TyLev (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.sessAuxLegTy) :=
  (auSigTightStShp.2.1, (false, (auSigTightStShp.2.2.2.2.1, false)))

@[expose] def auSigTightLegOutShp :
    TyLev (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      (.prod _root_.SignalPqxdh.Security.ReductionDsl.authRespTy
        (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgSimTy
          Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.sessAuxLegTy))) :=
  (auSigTightRespShp, (auSigTightSimShp, auSigTightSessAuxShp))

@[expose] def auSigTightCoreOutShp :
    TyLev Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgCoreOutTy :=
  (auSigTightRespShp, ((auSigTightSimShp, false), auSigTightStShp.2))

@[expose] def auSigTightSendChkShp :
    TyLev (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      (.sum _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1sRS .unit)) :=
  ((auSigTightRespShp, auSigTightStShp.1), ())

@[expose] def auSigTightStUnitShp : TyLev (.prod a1s2ShadowStTy .unit) :=
  (auSigTightStShp, ())

@[expose] def auSigTightSigAuxShp :
    TyLev (.prod .nat Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgAuthShadowAuxTy) :=
  (false, auSigTightStShp.2)

@[expose] def auSigTightSendChkArgShp :
    TyLev (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1sStTy
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy)) :=
  (auSigTightStShp.1, auSigQShp.2.2.2.2.1)

@[expose] def auSigTightFgSendArgShp :
    TyLev (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1gParams2Ty
        (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgSimTy
          (.prod Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.sessAuxLegTy
            _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy)))) :=
  (auSigPaShp, (auSigTightSimShp, (auSigTightSessAuxShp, auSigQShp.2.2.2.2.1)))

@[expose] def auSigTightFgRecvArgShp :
    TyLev (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgSimTy
        (.prod Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.sessAuxLegTy
          _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.recvQTy))) :=
  (auSigTightSimShp, (auSigTightSessAuxShp, auSigQShp.2.2.2.2.2.2.1))

private theorem capOk_stShp : tyLevCapOk a1s2ShadowStTy auSigTightStShp = true := by kernel_rfl
private theorem capOk_qShp : tyLevCapOk _root_.SignalPqxdh.Costed.authQT auSigQShp = true := by kernel_rfl
private theorem capOk_stUnit : tyLevCapOk _ auSigTightStUnitShp = true := by kernel_rfl
private theorem capOk_coreOut : tyLevCapOk _ auSigTightCoreOutShp = true := by kernel_rfl
private theorem capOk_legOut : tyLevCapOk _ auSigTightLegOutShp = true := by kernel_rfl
private theorem capOk_sendChk : tyLevCapOk _ auSigTightSendChkShp = true := by kernel_rfl
private theorem capOk_sigAux : tyLevCapOk _ auSigTightSigAuxShp = true := by kernel_rfl

theorem auSigTightStShp_capOk :
    tyLevCapOk a1s2ShadowStTy auSigTightStShp = true ∧
    tyLevCapOk _root_.SignalPqxdh.Costed.authQT auSigQShp = true :=
  ⟨capOk_stShp, capOk_qShp⟩

private theorem init_chk_cap (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons (⟨200000, 0, 0, 0, 1⟩ : TyLev (PB 32)) .nil)
      (clampIn1 (a1s2KindProgH S b)).init ((), auSigTightStShp) = true := by kernel_rfl
private theorem init_ln (S : Setup) (b : QueryBudget) :
    compLNOk (clampIn1 (a1s2KindProgH S b)).init = true := by kernel_rfl

theorem auSig_cert_init_cap (S : Setup) (b : QueryBudget) :
    CheckPostGen 932068 false (.cons (⟨200000, 0, 0, 0, 1⟩ : TyLev (PB 32)) .nil)
      (clampIn1 (a1s2KindProgH S b)).init ((), auSigTightStShp) ∧
    compLNOk (clampIn1 (a1s2KindProgH S b)).init = true :=
  ⟨.leaf (init_chk_cap S b), init_ln S b⟩

private theorem fin_chk_cap (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auSigTightStShp (.cons () .nil))
      (clampIn1 (a1s2KindProgH S b)).finish auSigFinShp = true := by kernel_rfl
private theorem fin_ln (S : Setup) (b : QueryBudget) :
    compLNOk (clampIn1 (a1s2KindProgH S b)).finish = true := by kernel_rfl

theorem auSig_cert_finish_cap (S : Setup) (b : QueryBudget) :
    CheckPostGen 932068 false (.cons auSigTightStShp (.cons () .nil))
      (clampIn1 (a1s2KindProgH S b)).finish auSigFinShp ∧
    compLNOk (clampIn1 (a1s2KindProgH S b)).finish = true :=
  ⟨.leaf (fin_chk_cap S b), fin_ln S b⟩

private theorem ln_arm1 (F : AuthKindFuels) : compLNOk (a1sArm_initPrin F) = true := by kernel_rfl
private theorem ln_arm2 (F : AuthKindFuels) : compLNOk (a1sArm_corrupt F) = true := by kernel_rfl
private theorem ln_arm3 (F : AuthKindFuels) : compLNOk (a1sArm_genSPKH F) = true := by kernel_rfl
private theorem ln_arm4 (F : AuthKindFuels) : compLNOk (a1sArm_genOPK F) = true := by kernel_rfl
private theorem ln_arm5 (S : Setup) (F : AuthKindFuels) : compLNOk (a1sArm_sendH S F true) = true := by kernel_rfl
private theorem ln_arm6 (S : Setup) (F : AuthKindFuels) : compLNOk (a1sArm_sendH S F false) = true := by kernel_rfl
private theorem ln_arm7 (S : Setup) (F : AuthKindFuels) : compLNOk (a1sArm_recv S F true) = true := by kernel_rfl
private theorem ln_arm8 (S : Setup) (F : AuthKindFuels) : compLNOk (a1sArm_recv S F false) = true := by kernel_rfl
private theorem ln_arm9 (F : AuthKindFuels) : compLNOk (a1sArm_roQuery F) = true := by kernel_rfl
private theorem ln_arm10 (F : AuthKindFuels) : compLNOk (a1sArm_roRootQueryH F) = true := by kernel_rfl
private theorem ln_arm11 (F : AuthKindFuels) : compLNOk (a1sArm_revealDh F) = true := by kernel_rfl
private theorem ln_arm12 (F : AuthKindFuels) : compLNOk (a1sArm_registerKey F) = true := by kernel_rfl

theorem auSig_compLNOk_handle (S : Setup) (b : QueryBudget) :
    compLNOk (a1s2KindHandleH S b) = true :=
  compLNOk_dispatchAuthQ rfl (ln_arm1 _) (ln_arm2 _) (ln_arm3 _) (ln_arm4 _)
    (ln_arm5 S _) (ln_arm6 S _) (ln_arm7 S _) (ln_arm8 S _)
    (ln_arm9 _) (ln_arm10 _) (ln_arm11 _) (ln_arm12 _)

private theorem checkPostGen_a1sDelegateCoreArm {spqrSendCap : ℕ} {tight : Bool}
    (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)} {sh : EnvLevShp Γ}
    (stE : Expr pqAtomicOps Γ a1s2ShadowStTy)
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgCoreOutTy)
    (hb : evalExprLev sh
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1gHaltGuard2E F.K_on
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sCaseAPa2AtomicE (.fst stE))
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSimAtomicE (.fst stE))) = some ())
    (h1 : checkCompPost spqrSendCap tight sh
      (.ret (.pair Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.aNoneAtomicE stE))
      auSigTightHdlPostShp = true)
    (h2 : checkCompPost spqrSendCap tight sh (.ret (.pair stE .unit)) auSigTightStUnitShp = true)
    (hcore : CheckPostGen spqrSendCap tight sh core auSigTightCoreOutShp)
    (h3 : checkCompPost spqrSendCap tight (.cons auSigTightCoreOutShp (.cons auSigTightStUnitShp sh))
      (.ret (.pair (.fst .v0)
        (.pair (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sPutSimSigBE
          (.fst (.fst .v1)) (.fst (.snd .v0))) (.snd (.snd .v0)))))
      auSigTightHdlPostShp = true) :
    CheckPostGen spqrSendCap tight sh
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sDelegateCoreArm F stE core)
      auSigTightHdlPostShp :=
  .ite hb (.leaf h1)
    (.bind capOk_stUnit (.leaf h2)
      (.bind capOk_coreOut
        (hcore.rename Var.succ (.cons auSigTightStUnitShp sh) (fun _ => rfl))
        (.leaf h3)))

private theorem checkPostGen_a1sWrapNonSendArm {spqrSendCap : ℕ} {tight : Bool}
    (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)} {sh : EnvLevShp Γ}
    (stE : Expr pqAtomicOps Γ a1s2ShadowStTy)
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgCoreOutTy)
    (hfz : evalExprLev sh
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sIsFrozenE (.fst stE)) = some ())
    (hb : evalExprLev sh
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1gHaltGuard2E F.K_on
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sCaseAPa2AtomicE (.fst stE))
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSimAtomicE (.fst stE))) = some ())
    (h1 : checkCompPost spqrSendCap tight sh
      (.ret (.pair Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.aNoneAtomicE stE))
      auSigTightHdlPostShp = true)
    (h2 : checkCompPost spqrSendCap tight sh (.ret (.pair stE .unit)) auSigTightStUnitShp = true)
    (hcore : CheckPostGen spqrSendCap tight sh core auSigTightCoreOutShp)
    (h3 : checkCompPost spqrSendCap tight (.cons auSigTightCoreOutShp (.cons auSigTightStUnitShp sh))
      (.ret (.pair (.fst .v0)
        (.pair (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sPutSimSigBE
          (.fst (.fst .v1)) (.fst (.snd .v0))) (.snd (.snd .v0)))))
      auSigTightHdlPostShp = true) :
    CheckPostGen spqrSendCap tight sh
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sWrapNonSendArm F stE core)
      auSigTightHdlPostShp :=
  .ite hfz (.leaf h1)
    (checkPostGen_a1sDelegateCoreArm F stE core hb h1 h2 hcore h3)

-- Heavy subroutine certificates (1-variable context, zero compRename, zero 10-way tyLevJoin!)
private theorem chk_sendCheck_cap (S : Setup) (F : AuthKindFuels) :
    checkCompPost 932068 false (.cons auSigTightSendChkArgShp .nil)
      (Computational.Proofs.SignalPqxdh.AtomicLift.mapComp
        Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthSigDdh
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.a1sSendCheckLegCH S F))
      auSigTightSendChkShp = true := by kernel_rfl

private theorem chk_sendCheck_short (S : Setup) (F : AuthKindFuels) :
    checkCompPost 30000 true (.cons auSigTightSendChkArgShp .nil)
      (Computational.Proofs.SignalPqxdh.AtomicLift.mapComp
        Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthSigDdh
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.a1sSendCheckLegCH S F))
      auSigTightSendChkShp = true := by kernel_rfl

private theorem chk_fgSend_true_cap (S : Setup) (F : AuthKindFuels) :
    checkCompPost 932068 false (.cons auSigTightFgSendArgShp .nil)
      (Computational.Proofs.SignalPqxdh.AtomicLift.mapComp
        Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthSigDdh
        (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
          (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.fgSend2ShadowCH S F true)))
      auSigTightLegOutShp = true := by kernel_rfl

private theorem chk_fgSend_true_short (S : Setup) (F : AuthKindFuels) :
    checkCompPost 30000 true (.cons auSigTightFgSendArgShp .nil)
      (Computational.Proofs.SignalPqxdh.AtomicLift.mapComp
        Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthSigDdh
        (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
          (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.fgSend2ShadowCH S F true)))
      auSigTightLegOutShp = true := by kernel_rfl

private theorem chk_fgSend_false_cap (S : Setup) (F : AuthKindFuels) :
    checkCompPost 932068 false (.cons auSigTightFgSendArgShp .nil)
      (Computational.Proofs.SignalPqxdh.AtomicLift.mapComp
        Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthSigDdh
        (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
          (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.fgSend2ShadowCH S F false)))
      auSigTightLegOutShp = true := by kernel_rfl

private theorem chk_fgSend_false_short (S : Setup) (F : AuthKindFuels) :
    checkCompPost 30000 true (.cons auSigTightFgSendArgShp .nil)
      (Computational.Proofs.SignalPqxdh.AtomicLift.mapComp
        Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthSigDdh
        (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
          (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.fgSend2ShadowCH S F false)))
      auSigTightLegOutShp = true := by kernel_rfl

private theorem chk_fgRecv_true_cap (S : Setup) (F : AuthKindFuels) :
    checkCompPost 932068 false (.cons auSigTightFgRecvArgShp .nil)
      (Computational.Proofs.SignalPqxdh.AtomicLift.mapComp
        Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthSigDdh
        (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
          (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgRecvShadowB S F true)))
      auSigTightLegOutShp = true := by kernel_rfl

private theorem chk_fgRecv_true_short (S : Setup) (F : AuthKindFuels) :
    checkCompPost 30000 true (.cons auSigTightFgRecvArgShp .nil)
      (Computational.Proofs.SignalPqxdh.AtomicLift.mapComp
        Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthSigDdh
        (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
          (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgRecvShadowB S F true)))
      auSigTightLegOutShp = true := by kernel_rfl

private theorem chk_fgRecv_false_cap (S : Setup) (F : AuthKindFuels) :
    checkCompPost 932068 false (.cons auSigTightFgRecvArgShp .nil)
      (Computational.Proofs.SignalPqxdh.AtomicLift.mapComp
        Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthSigDdh
        (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
          (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgRecvShadowB S F false)))
      auSigTightLegOutShp = true := by kernel_rfl

private theorem chk_fgRecv_false_short (S : Setup) (F : AuthKindFuels) :
    checkCompPost 30000 true (.cons auSigTightFgRecvArgShp .nil)
      (Computational.Proofs.SignalPqxdh.AtomicLift.mapComp
        Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthSigDdh
        (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
          (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgRecvShadowB S F false)))
      auSigTightLegOutShp = true := by kernel_rfl

-- Non-send core arms (1..4, 9..12) for both `(932068, false)` and `(30000, true)`
private theorem chk_core1_cap (F : AuthKindFuels) :
    checkCompPost 932068 false (.cons auSigQShp.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgCoreArm_initPrin F
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sCaseAPa2AtomicE (.fst .v1))
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSimAtomicE (.fst .v1))
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSigBAtomicE (.fst .v1))
        (.snd .v1) .v0) auSigTightCoreOutShp = true := by kernel_rfl

private theorem chk_core1_short (F : AuthKindFuels) :
    checkCompPost 30000 true (.cons auSigQShp.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgCoreArm_initPrin F
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sCaseAPa2AtomicE (.fst .v1))
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSimAtomicE (.fst .v1))
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSigBAtomicE (.fst .v1))
        (.snd .v1) .v0) auSigTightCoreOutShp = true := by kernel_rfl

private theorem chk_core2_cap (F : AuthKindFuels) :
    checkCompPost 932068 false (.cons auSigQShp.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgCoreArm_corrupt F
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSimAtomicE (.fst .v1))
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSigBAtomicE (.fst .v1))
        (.snd .v1) .v0) auSigTightCoreOutShp = true := by kernel_rfl

private theorem chk_core2_short (F : AuthKindFuels) :
    checkCompPost 30000 true (.cons auSigQShp.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgCoreArm_corrupt F
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSimAtomicE (.fst .v1))
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSigBAtomicE (.fst .v1))
        (.snd .v1) .v0) auSigTightCoreOutShp = true := by kernel_rfl

private theorem chk_core3_cap (F : AuthKindFuels) :
    checkCompPost 932068 false (.cons auSigQShp.2.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.fgCoreArm_genSPKH F
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sCaseAPa2AtomicE (.fst .v1))
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSimAtomicE (.fst .v1))
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSigBAtomicE (.fst .v1))
        (.snd .v1) .v0) auSigTightCoreOutShp = true := by kernel_rfl

private theorem chk_core3_short (F : AuthKindFuels) :
    checkCompPost 30000 true (.cons auSigQShp.2.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.fgCoreArm_genSPKH F
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sCaseAPa2AtomicE (.fst .v1))
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSimAtomicE (.fst .v1))
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSigBAtomicE (.fst .v1))
        (.snd .v1) .v0) auSigTightCoreOutShp = true := by kernel_rfl

private theorem chk_core4_cap (F : AuthKindFuels) :
    checkCompPost 932068 false (.cons auSigQShp.2.2.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgCoreArm_genOPK F
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSimAtomicE (.fst .v1))
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSigBAtomicE (.fst .v1))
        (.snd .v1) .v0) auSigTightCoreOutShp = true := by kernel_rfl

private theorem chk_core4_short (F : AuthKindFuels) :
    checkCompPost 30000 true (.cons auSigQShp.2.2.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgCoreArm_genOPK F
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSimAtomicE (.fst .v1))
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSigBAtomicE (.fst .v1))
        (.snd .v1) .v0) auSigTightCoreOutShp = true := by kernel_rfl

private theorem chk_core9_cap (F : AuthKindFuels) :
    checkCompPost 932068 false (.cons auSigQShp.2.2.2.2.2.2.2.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgCoreArm_roQuery F
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSimAtomicE (.fst .v1))
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSigBAtomicE (.fst .v1))
        (.snd .v1) .v0) auSigTightCoreOutShp = true := by kernel_rfl

private theorem chk_core9_short (F : AuthKindFuels) :
    checkCompPost 30000 true (.cons auSigQShp.2.2.2.2.2.2.2.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgCoreArm_roQuery F
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSimAtomicE (.fst .v1))
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSigBAtomicE (.fst .v1))
        (.snd .v1) .v0) auSigTightCoreOutShp = true := by kernel_rfl

private theorem chk_core10_cap (F : AuthKindFuels) :
    checkCompPost 932068 false (.cons auSigQShp.2.2.2.2.2.2.2.2.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.fgCoreArm_roRootQueryH F
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSimAtomicE (.fst .v1))
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSigBAtomicE (.fst .v1))
        (.snd .v1) .v0) auSigTightCoreOutShp = true := by kernel_rfl

private theorem chk_core10_short (F : AuthKindFuels) :
    checkCompPost 30000 true (.cons auSigQShp.2.2.2.2.2.2.2.2.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.fgCoreArm_roRootQueryH F
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSimAtomicE (.fst .v1))
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSigBAtomicE (.fst .v1))
        (.snd .v1) .v0) auSigTightCoreOutShp = true := by kernel_rfl

private theorem chk_core11_cap :
    checkCompPost 932068 false (.cons auSigQShp.2.2.2.2.2.2.2.2.2.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgCoreArm_revealDh
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSimAtomicE (.fst .v1))
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSigBAtomicE (.fst .v1))
        (.snd .v1)) auSigTightCoreOutShp = true := by kernel_rfl

private theorem chk_core11_short :
    checkCompPost 30000 true (.cons auSigQShp.2.2.2.2.2.2.2.2.2.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgCoreArm_revealDh
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSimAtomicE (.fst .v1))
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSigBAtomicE (.fst .v1))
        (.snd .v1)) auSigTightCoreOutShp = true := by kernel_rfl

private theorem chk_core12_cap :
    checkCompPost 932068 false (.cons auSigQShp.2.2.2.2.2.2.2.2.2.2.2 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgCoreArm_registerKey
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSimAtomicE (.fst .v1))
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSigBAtomicE (.fst .v1))
        (.snd .v1) .v0) auSigTightCoreOutShp = true := by kernel_rfl

private theorem chk_core12_short :
    checkCompPost 30000 true (.cons auSigQShp.2.2.2.2.2.2.2.2.2.2.2 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgCoreArm_registerKey
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSimAtomicE (.fst .v1))
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSigBAtomicE (.fst .v1))
        (.snd .v1) .v0) auSigTightCoreOutShp = true := by kernel_rfl

-- Glue certificates for `fgCoreArm_sendH` and `fgCoreArm_recv`
private theorem chk_coreSend (S : Setup) (F : AuthKindFuels) (opk : Bool) {spqrSendCap : ℕ} {tight : Bool}
    {payShp : TyLev Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authSendQAtomicTy}
    (h_sa : checkCompPost spqrSendCap tight
      (EnvLevShp.cons (t := .unit) () (.cons auSigTightSendChkShp (.cons payShp (.cons auSigTightStShp (.cons auSigQShp .nil)))))
      (.ret (.pair (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSigBAtomicE (.fst .v3)) (.snd .v3)))
      auSigTightSigAuxShp = true)
    (h_arg : evalExprLev
      (.cons auSigTightSigAuxShp (EnvLevShp.cons (t := .unit) () (.cons auSigTightSendChkShp (.cons payShp (.cons auSigTightStShp (.cons auSigQShp .nil))))))
      (.pair (exprRename Var.succ (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sCaseAPa2AtomicE (.fst .v3)))
        (.pair (exprRename Var.succ (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSimAtomicE (.fst .v3)))
          (.pair (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.auxSessSliceE (.snd .v0))
            (exprRename Var.succ .v2)))) = some auSigTightFgSendArgShp)
    (h_leg : checkCompPost spqrSendCap tight
      (.cons auSigTightFgSendArgShp .nil)
      (Computational.Proofs.SignalPqxdh.AtomicLift.mapComp
        Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthSigDdh
        (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
          (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.fgSend2ShadowCH S F opk)))
      auSigTightLegOutShp = true)
    (h_ret : checkCompPost spqrSendCap tight
      (.cons auSigTightLegOutShp (.cons auSigTightSigAuxShp
        (EnvLevShp.cons (t := .unit) () (.cons auSigTightSendChkShp (.cons payShp (.cons auSigTightStShp (.cons auSigQShp .nil)))))))
      (.ret (.pair (.fst .v0)
        (.pair (.pair (.fst (.snd .v0)) (.fst .v1))
          (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.auxPutSessSliceE
            (.snd .v1) (.snd (.snd .v0))))))
      auSigTightCoreOutShp = true) :
    CheckPostGen spqrSendCap tight
      (EnvLevShp.cons (t := .unit) () (.cons auSigTightSendChkShp (.cons payShp (.cons auSigTightStShp (.cons auSigQShp .nil)))))
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.fgCoreArm_sendH S F opk
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sCaseAPa2AtomicE (.fst .v3))
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSimAtomicE (.fst .v3))
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSigBAtomicE (.fst .v3))
        (.snd .v3) .v2)
      auSigTightCoreOutShp :=
  .bind capOk_sigAux (.leaf h_sa)
    (.bind capOk_legOut
      (checkPostGen_liftGdh1 _ _ h_arg h_leg)
      (.leaf h_ret))

private theorem chk_coreRecv (S : Setup) (F : AuthKindFuels) (opk : Bool) {spqrSendCap : ℕ} {tight : Bool}
    {payShp : TyLev Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRecvQAtomicTy}
    (h_sa : checkCompPost spqrSendCap tight
      (.cons payShp (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (.ret (.pair (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSigBAtomicE (.fst .v1)) (.snd .v1)))
      auSigTightSigAuxShp = true)
    (h_arg : evalExprLev
      (.cons auSigTightSigAuxShp (.cons payShp (.cons auSigTightStShp (.cons auSigQShp .nil))))
      (.pair (exprRename Var.succ (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSimAtomicE (.fst .v1)))
        (.pair (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.auxSessSliceE (.snd .v0))
          (exprRename Var.succ .v0))) = some auSigTightFgRecvArgShp)
    (h_leg : checkCompPost spqrSendCap tight
      (.cons auSigTightFgRecvArgShp .nil)
      (Computational.Proofs.SignalPqxdh.AtomicLift.mapComp
        Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthSigDdh
        (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
          (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgRecvShadowB S F opk)))
      auSigTightLegOutShp = true)
    (h_ret : checkCompPost spqrSendCap tight
      (.cons auSigTightLegOutShp (.cons auSigTightSigAuxShp
        (.cons payShp (.cons auSigTightStShp (.cons auSigQShp .nil)))))
      (.ret (.pair (.fst .v0)
        (.pair (.pair (.fst (.snd .v0)) (.fst .v1))
          (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.auxPutSessSliceE
            (.snd .v1) (.snd (.snd .v0))))))
      auSigTightCoreOutShp = true) :
    CheckPostGen spqrSendCap tight
      (.cons payShp (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgCoreArm_recv S F opk
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSimAtomicE (.fst .v1))
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1sSigBAtomicE (.fst .v1))
        (.snd .v1) .v0)
      auSigTightCoreOutShp :=
  .bind capOk_sigAux (.leaf h_sa)
    (.bind capOk_legOut
      (checkPostGen_liftGdh1 _ _ h_arg h_leg)
      (.leaf h_ret))

-- Assemble all 12 arms (`cap`)
private theorem chk_arm1_cap (F : AuthKindFuels) :
    CheckPostGen 932068 false (.cons auSigQShp.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (a1sArm_initPrin F) auSigTightHdlPostShp :=
  checkPostGen_a1sWrapNonSendArm F .v1 _ (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (.leaf (chk_core1_cap F)) (by kernel_rfl)

private theorem chk_arm2_cap (F : AuthKindFuels) :
    CheckPostGen 932068 false (.cons auSigQShp.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (a1sArm_corrupt F) auSigTightHdlPostShp :=
  checkPostGen_a1sWrapNonSendArm F .v1 _ (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (.leaf (chk_core2_cap F)) (by kernel_rfl)

private theorem chk_arm3_cap (F : AuthKindFuels) :
    CheckPostGen 932068 false (.cons auSigQShp.2.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (a1sArm_genSPKH F) auSigTightHdlPostShp :=
  checkPostGen_a1sWrapNonSendArm F .v1 _ (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (.leaf (chk_core3_cap F)) (by kernel_rfl)

private theorem chk_arm4_cap (F : AuthKindFuels) :
    CheckPostGen 932068 false (.cons auSigQShp.2.2.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (a1sArm_genOPK F) auSigTightHdlPostShp :=
  checkPostGen_a1sWrapNonSendArm F .v1 _ (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (.leaf (chk_core4_cap F)) (by kernel_rfl)

private theorem chk_arm5_cap (S : Setup) (F : AuthKindFuels) :
    CheckPostGen 932068 false (.cons auSigQShp.2.2.2.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (a1sArm_sendH S F true) auSigTightHdlPostShp :=
  .ite (by kernel_rfl) (.leaf (by kernel_rfl))
    (.bind capOk_sendChk
      (checkPostGen_liftCs1 _ _ (by kernel_rfl) (chk_sendCheck_cap S F))
      (.caseSum rfl (.leaf (by kernel_rfl))
        (checkPostGen_a1sDelegateCoreArm F .v3 _ (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
          (chk_coreSend S F true (by kernel_rfl) (by kernel_rfl) (chk_fgSend_true_cap S F) (by kernel_rfl))
          (by kernel_rfl))))

private theorem chk_arm6_cap (S : Setup) (F : AuthKindFuels) :
    CheckPostGen 932068 false (.cons auSigQShp.2.2.2.2.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (a1sArm_sendH S F false) auSigTightHdlPostShp :=
  .ite (by kernel_rfl) (.leaf (by kernel_rfl))
    (.bind capOk_sendChk
      (checkPostGen_liftCs1 _ _ (by kernel_rfl) (chk_sendCheck_cap S F))
      (.caseSum rfl (.leaf (by kernel_rfl))
        (checkPostGen_a1sDelegateCoreArm F .v3 _ (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
          (chk_coreSend S F false (by kernel_rfl) (by kernel_rfl) (chk_fgSend_false_cap S F) (by kernel_rfl))
          (by kernel_rfl))))

private theorem chk_arm7_cap (S : Setup) (F : AuthKindFuels) :
    CheckPostGen 932068 false (.cons auSigQShp.2.2.2.2.2.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (a1sArm_recv S F true) auSigTightHdlPostShp :=
  checkPostGen_a1sWrapNonSendArm F .v1 _ (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl)
    (chk_coreRecv S F true (by kernel_rfl) (by kernel_rfl) (chk_fgRecv_true_cap S F) (by kernel_rfl))
    (by kernel_rfl)

private theorem chk_arm8_cap (S : Setup) (F : AuthKindFuels) :
    CheckPostGen 932068 false (.cons auSigQShp.2.2.2.2.2.2.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (a1sArm_recv S F false) auSigTightHdlPostShp :=
  checkPostGen_a1sWrapNonSendArm F .v1 _ (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl)
    (chk_coreRecv S F false (by kernel_rfl) (by kernel_rfl) (chk_fgRecv_false_cap S F) (by kernel_rfl))
    (by kernel_rfl)

private theorem chk_arm9_cap (F : AuthKindFuels) :
    CheckPostGen 932068 false (.cons auSigQShp.2.2.2.2.2.2.2.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (a1sArm_roQuery F) auSigTightHdlPostShp :=
  checkPostGen_a1sWrapNonSendArm F .v1 _ (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (.leaf (chk_core9_cap F)) (by kernel_rfl)

private theorem chk_arm10_cap (F : AuthKindFuels) :
    CheckPostGen 932068 false (.cons auSigQShp.2.2.2.2.2.2.2.2.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (a1sArm_roRootQueryH F) auSigTightHdlPostShp :=
  checkPostGen_a1sWrapNonSendArm F .v1 _ (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (.leaf (chk_core10_cap F)) (by kernel_rfl)

private theorem chk_arm11_cap (F : AuthKindFuels) :
    CheckPostGen 932068 false (.cons auSigQShp.2.2.2.2.2.2.2.2.2.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (a1sArm_revealDh F) auSigTightHdlPostShp :=
  checkPostGen_a1sWrapNonSendArm F .v1 _ (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (.leaf chk_core11_cap) (by kernel_rfl)

private theorem chk_arm12_cap (F : AuthKindFuels) :
    CheckPostGen 932068 false (.cons auSigQShp.2.2.2.2.2.2.2.2.2.2.2 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (a1sArm_registerKey F) auSigTightHdlPostShp :=
  checkPostGen_a1sWrapNonSendArm F .v1 _ (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (.leaf chk_core12_cap) (by kernel_rfl)

theorem auSig_cert_handle_cap (S : Setup) (b : QueryBudget) :
    CheckPostGen 932068 false (.cons auSigTightStShp (.cons auSigQShp .nil))
      (a1s2KindHandleH S b) auSigTightHdlPostShp ∧
    compLNOk (a1s2KindHandleH S b) = true :=
  ⟨checkPostGen_dispatchAuthQ
    (chk_arm1_cap _) (chk_arm2_cap _) (chk_arm3_cap _) (chk_arm4_cap _)
    (chk_arm5_cap S _) (chk_arm6_cap S _) (chk_arm7_cap S _) (chk_arm8_cap S _)
    (chk_arm9_cap _) (chk_arm10_cap _) (chk_arm11_cap _) (chk_arm12_cap _),
   auSig_compLNOk_handle S b⟩

-- Assemble all 12 arms (`short`, `spqrSendCap = 30000`, `tight = true`)
private theorem chk_arm1_short (F : AuthKindFuels) :
    CheckPostGen 30000 true (.cons auSigQShp.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (a1sArm_initPrin F) auSigTightHdlPostShp :=
  checkPostGen_a1sWrapNonSendArm F .v1 _ (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (.leaf (chk_core1_short F)) (by kernel_rfl)

private theorem chk_arm2_short (F : AuthKindFuels) :
    CheckPostGen 30000 true (.cons auSigQShp.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (a1sArm_corrupt F) auSigTightHdlPostShp :=
  checkPostGen_a1sWrapNonSendArm F .v1 _ (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (.leaf (chk_core2_short F)) (by kernel_rfl)

private theorem chk_arm3_short (F : AuthKindFuels) :
    CheckPostGen 30000 true (.cons auSigQShp.2.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (a1sArm_genSPKH F) auSigTightHdlPostShp :=
  checkPostGen_a1sWrapNonSendArm F .v1 _ (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (.leaf (chk_core3_short F)) (by kernel_rfl)

private theorem chk_arm4_short (F : AuthKindFuels) :
    CheckPostGen 30000 true (.cons auSigQShp.2.2.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (a1sArm_genOPK F) auSigTightHdlPostShp :=
  checkPostGen_a1sWrapNonSendArm F .v1 _ (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (.leaf (chk_core4_short F)) (by kernel_rfl)

private theorem chk_arm5_short (S : Setup) (F : AuthKindFuels) :
    CheckPostGen 30000 true (.cons auSigQShp.2.2.2.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (a1sArm_sendH S F true) auSigTightHdlPostShp :=
  .ite (by kernel_rfl) (.leaf (by kernel_rfl))
    (.bind capOk_sendChk
      (checkPostGen_liftCs1 _ _ (by kernel_rfl) (chk_sendCheck_short S F))
      (.caseSum rfl (.leaf (by kernel_rfl))
        (checkPostGen_a1sDelegateCoreArm F .v3 _ (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
          (chk_coreSend S F true (by kernel_rfl) (by kernel_rfl) (chk_fgSend_true_short S F) (by kernel_rfl))
          (by kernel_rfl))))

private theorem chk_arm6_short (S : Setup) (F : AuthKindFuels) :
    CheckPostGen 30000 true (.cons auSigQShp.2.2.2.2.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (a1sArm_sendH S F false) auSigTightHdlPostShp :=
  .ite (by kernel_rfl) (.leaf (by kernel_rfl))
    (.bind capOk_sendChk
      (checkPostGen_liftCs1 _ _ (by kernel_rfl) (chk_sendCheck_short S F))
      (.caseSum rfl (.leaf (by kernel_rfl))
        (checkPostGen_a1sDelegateCoreArm F .v3 _ (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
          (chk_coreSend S F false (by kernel_rfl) (by kernel_rfl) (chk_fgSend_false_short S F) (by kernel_rfl))
          (by kernel_rfl))))

private theorem chk_arm7_short (S : Setup) (F : AuthKindFuels) :
    CheckPostGen 30000 true (.cons auSigQShp.2.2.2.2.2.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (a1sArm_recv S F true) auSigTightHdlPostShp :=
  checkPostGen_a1sWrapNonSendArm F .v1 _ (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl)
    (chk_coreRecv S F true (by kernel_rfl) (by kernel_rfl) (chk_fgRecv_true_short S F) (by kernel_rfl))
    (by kernel_rfl)

private theorem chk_arm8_short (S : Setup) (F : AuthKindFuels) :
    CheckPostGen 30000 true (.cons auSigQShp.2.2.2.2.2.2.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (a1sArm_recv S F false) auSigTightHdlPostShp :=
  checkPostGen_a1sWrapNonSendArm F .v1 _ (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl)
    (chk_coreRecv S F false (by kernel_rfl) (by kernel_rfl) (chk_fgRecv_false_short S F) (by kernel_rfl))
    (by kernel_rfl)

private theorem chk_arm9_short (F : AuthKindFuels) :
    CheckPostGen 30000 true (.cons auSigQShp.2.2.2.2.2.2.2.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (a1sArm_roQuery F) auSigTightHdlPostShp :=
  checkPostGen_a1sWrapNonSendArm F .v1 _ (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (.leaf (chk_core9_short F)) (by kernel_rfl)

private theorem chk_arm10_short (F : AuthKindFuels) :
    CheckPostGen 30000 true (.cons auSigQShp.2.2.2.2.2.2.2.2.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (a1sArm_roRootQueryH F) auSigTightHdlPostShp :=
  checkPostGen_a1sWrapNonSendArm F .v1 _ (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (.leaf (chk_core10_short F)) (by kernel_rfl)

private theorem chk_arm11_short (F : AuthKindFuels) :
    CheckPostGen 30000 true (.cons auSigQShp.2.2.2.2.2.2.2.2.2.2.1 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (a1sArm_revealDh F) auSigTightHdlPostShp :=
  checkPostGen_a1sWrapNonSendArm F .v1 _ (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (.leaf chk_core11_short) (by kernel_rfl)

private theorem chk_arm12_short (F : AuthKindFuels) :
    CheckPostGen 30000 true (.cons auSigQShp.2.2.2.2.2.2.2.2.2.2.2 (.cons auSigTightStShp (.cons auSigQShp .nil)))
      (a1sArm_registerKey F) auSigTightHdlPostShp :=
  checkPostGen_a1sWrapNonSendArm F .v1 _ (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (.leaf chk_core12_short) (by kernel_rfl)

theorem auSig_cert_handle_short (S : Setup) (b : QueryBudget) :
    CheckPostGen 30000 true (.cons auSigTightStShp (.cons auSigQShp .nil))
      (a1s2KindHandleH S b) auSigTightHdlPostShp ∧
    compLNOk (a1s2KindHandleH S b) = true :=
  ⟨checkPostGen_dispatchAuthQ
    (chk_arm1_short _) (chk_arm2_short _) (chk_arm3_short _) (chk_arm4_short _)
    (chk_arm5_short S _) (chk_arm6_short S _) (chk_arm7_short S _) (chk_arm8_short S _)
    (chk_arm9_short _) (chk_arm10_short _) (chk_arm11_short _) (chk_arm12_short _),
   auSig_compLNOk_handle S b⟩

end ArmCerts

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncArmCerts
