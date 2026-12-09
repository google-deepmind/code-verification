/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.StepSim -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.AtomicLift -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySigWire -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhWire -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSend -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimBase -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindProgs -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5GapDhRecv -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyGapDhIdComb -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimA
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvBound
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindEqBase

public section

set_option autoImplicit false

/-!
# Forgetful-Simulation Bridges for One-Key Auth `sig` and `gdh` Kind-Split Reductions

**Checked by Lean.**

Transfers `ForgetSim` simulation instances for the shadow-indexed one-key Auth `sig`
(`a1s2KindProg`) and `gdh` (`a1g2KindProg`) reductions to `CostedReduction.eval` equality,
semantic query bounds, and `GapSigEufCma` / `GapDhWithSign` advantage bounds on
`pqxdhAuth1KeyKindCostedSims`.
-/

open OracleComp OracleSpec
open SignalPqxdh (Setup QueryBudget BoundedAdv AuthAdversary QueryBounded Primitives Bytes
  AuthQuery authSpec isAuthOnlineQuery isAuthRoQuery isAuthRoRootQuery isGameQuery
  GapSigEufCma GapDhWithSign GapSigEufCmaAdv GapDhWithSignAdv)
open SignalPqxdh.Costed (PB pqAtomicSig pqAtomicOps authCodec pqAuthSigAndDdhIface)
open SignalPqxdh.LegacyCosted (B)
open SignalPqxdh.Security (authGdhQueryBudget gdhPrimQueryBudget Auth1KeyCostedReductionFamily)
open ReductionDsl (Ty CostedReduction)
open Computational.Proofs.ReductionDsl.StepSim (ForgetSim isGamePred instDecidablePredIsGamePred
  isQueryBoundP_min)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
  (authSimPred authSimBounds instDecidablePredAuthSimPred)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
  (a1g2KindProg a1s2KindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSend
  (a1g2SendKindProg gdhSendOldAtomicProg a1g2SendKindProg_forgetSim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv
  (a1g2RecvKindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvBound
  (a1g2RecvKindDslAdv a1g2RecvKindDslAdv_bounded a1g2RecvKindDslAdv_gapDhWithSign_eq)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindProgs
  (pqxdhAuth1KeyKindCostedSims)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimBase
  (gdhOldAtomicProg sigOldAtomicProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimA
  (a1g2KindProg_forgetSim a1s2KindProg_forgetSim)
open Computational.Proofs.SignalPqxdh.AtomicLift (tlAuthSigDdh liftAuth1Stage
  liftAuth1Stage_eval embedVal)
open SignalPqxdh.Security.ReductionDsl.AuthHs (sigAuth1KeyDslProg sigAuth1KeyDslAdv
  sigAuth1Key_sig_le sigAuth1KeyDslAdv_bounded fgAuth1KeyGapDhProg fgAuth1KeyGapDhDslAdv
  fgAuth1KeyGapDhDslAdv_bounded fgAuth1KeyGapDhSendProg fgAuth1KeyGapDhSendDslAdv
  fgAuth1KeyGapDhSendDslAdv_bounded fgAuth1KeyGapDhSendProg_gapDhWithSign_eq)
open Proofs.SignalPqxdh.Security (sigReductionAuth1Key fgAuth1KeyGapDhSendAdv
  fgAuth1KeyGapDhRecvAdv)

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSiggdhEq

private theorem sigOldAtomicProg_eval_eq (S : Setup) (b : QueryBudget)
    (adv : Unit → OracleComp (unifSpec + authSpec S) Bool) (pk : Bytes) :
    (sigOldAtomicProg S b).eval adv pk = (sigAuth1KeyDslProg S b).eval adv pk := by
  have h := liftAuth1Stage_eval tlAuthSigDdh S (fun _ => rfl) (sigAuth1KeyDslProg S b) adv pk
  have hId : embedVal (.prod (B 1569) (B 64)) = id := by
    funext ⟨x, y⟩
    rfl
  rw [hId, id_map] at h
  exact h

private theorem gdhOldAtomicProg_eval_eq (S : Setup) (b : QueryBudget)
    (adv : Unit → OracleComp (unifSpec + authSpec S) Bool) (U V : Bytes) :
    (gdhOldAtomicProg S b).eval adv (U, V) =
      (fgAuth1KeyGapDhProg S b.q_total).eval adv (U, V) := by
  have h := liftAuth1Stage_eval tlAuthSigDdh S (fun _ => rfl)
    (fgAuth1KeyGapDhProg S b.q_total) adv (U, V)
  have hId : embedVal (B 32) = id := rfl
  rw [hId, id_map] at h
  exact h

/-- Converts `BoundedAdv (AuthAdversary S) b` into the 4-slot `IsQueryBoundP` hypotheses for `authSimPred`. -/
theorem boundedAdv_isQueryBoundP_auth (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    ∀ (_ : Unit) (j : Fin 4),
      A.1.run.IsQueryBoundP
        (isGamePred (G := authSpec S) (authSimPred S j))
        (authSimBounds b j) :=
  Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindEqBase.boundedAdv_isQueryBoundP_auth S b A

theorem a1s2KindProg_eval_eq (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (pk : Bytes) :
    (a1s2KindProg S b).eval (fun _ => A.1.run) pk =
      (sigOldAtomicProg S b).eval (fun _ => A.1.run) pk :=
  (a1s2KindProg_forgetSim S b pk).eval_eq (fun _ => A.1.run)
    (boundedAdv_isQueryBoundP_auth S b A)

theorem a1g2KindProg_eval_eq (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (uv : Bytes × Bytes) :
    (a1g2KindProg S b).eval (fun _ => A.1.run) uv =
      (gdhOldAtomicProg S b).eval (fun _ => A.1.run) uv :=
  (a1g2KindProg_forgetSim S b uv).eval_eq (fun _ => A.1.run)
    (boundedAdv_isQueryBoundP_auth S b A)

/-- Semantic query compliance for the 4-branch `a1g2KindProg` adversary (used by `Auth1KeyKindSigGdhBoundsH`). -/
theorem a1g2KindProg_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    ({ run := fun U V => (a1g2KindProg S b).eval (fun _ => A.1.run) (U, V),
       q_ddh := authGdhQueryBudget S b,
       q_sig := 2 * min S.N_spk_tot S.N_recv,
       q_prim := gdhPrimQueryBudget S b } : GapDhWithSignAdv).Bounded := by
  have hEq : ({ run := fun U V => (a1g2KindProg S b).eval (fun _ => A.1.run) (U, V),
                q_ddh := authGdhQueryBudget S b,
                q_sig := 2 * min S.N_spk_tot S.N_recv,
                q_prim := gdhPrimQueryBudget S b } : GapDhWithSignAdv) =
      fgAuth1KeyGapDhDslAdv S b A := by
    refine congrArg (fun r =>
      ({ run := r, q_ddh := authGdhQueryBudget S b, q_sig := 2 * min S.N_spk_tot S.N_recv,
         q_prim := gdhPrimQueryBudget S b } : GapDhWithSignAdv)) (funext fun U => funext fun V => ?_)
    rw [a1g2KindProg_eval_eq S b A (U, V), gdhOldAtomicProg_eval_eq S b (fun _ => A.1.run) U V]
  rw [hEq]
  exact fgAuth1KeyGapDhDslAdv_bounded S b A

theorem eval_sig_eq_dslAdv (S : Setup) (b : QueryBudget)
    (R_new : Auth1KeyCostedReductionFamily S) (hSig : R_new.sig b = a1s2KindProg S b)
    (A : BoundedAdv (AuthAdversary S) b) :
    R_new.eval.sig b A = sigAuth1KeyDslAdv S b A := by
  refine congrArg (fun r =>
    ({ run := r, q_sig := 2 * min S.N_spk_tot S.N_recv, q_ddh := authGdhQueryBudget S b,
       q_prim := gdhPrimQueryBudget S b } : GapSigEufCmaAdv)) (funext fun pk => ?_)
  rw [hSig, a1s2KindProg_eval_eq S b A pk, sigOldAtomicProg_eval_eq S b (fun _ => A.1.run) pk]

theorem a1s2KindProg_sig_bounded (S : Setup) (b : QueryBudget)
    (R_new : Auth1KeyCostedReductionFamily S) (hSig : R_new.sig b = a1s2KindProg S b)
    (A : BoundedAdv (AuthAdversary S) b) :
    (R_new.eval.sig b A).Bounded := by
  rw [eval_sig_eq_dslAdv S b R_new hSig A]
  exact sigAuth1KeyDslAdv_bounded S b A

theorem a1s2KindProg_sig_le (Prim : Primitives) (S : Setup) (b : QueryBudget)
    (R_new : Auth1KeyCostedReductionFamily S) (hSig : R_new.sig b = a1s2KindProg S b)
    (A : BoundedAdv (AuthAdversary S) b) :
    GapSigEufCma Prim Prim.isValidDhTriple (sigReductionAuth1Key S b A) ≤
      GapSigEufCma Prim Prim.isValidDhTriple (R_new.eval.sig b A) := by
  rw [eval_sig_eq_dslAdv S b R_new hSig A]
  exact sigAuth1Key_sig_le Prim Prim.isValidDhTriple S b A

private theorem gdhSendOldAtomicProg_eval_eq (S : Setup) (b : QueryBudget)
    (adv : Unit → OracleComp (unifSpec + authSpec S) Bool) (U V : Bytes) :
    (gdhSendOldAtomicProg S b).eval adv (U, V) =
      (fgAuth1KeyGapDhSendProg S b.q_total).eval adv (U, V) := by
  have h := liftAuth1Stage_eval tlAuthSigDdh S (fun _ => rfl)
    (fgAuth1KeyGapDhSendProg S b.q_total) adv (U, V)
  have hId : embedVal (B 32) = id := rfl
  rw [hId, id_map] at h
  exact h

theorem a1g2SendKindProg_eval_eq (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (uv : Bytes × Bytes) :
    (a1g2SendKindProg S b).eval (fun _ => A.1.run) uv =
      (gdhSendOldAtomicProg S b).eval (fun _ => A.1.run) uv :=
  (a1g2SendKindProg_forgetSim S b uv).eval_eq (fun _ => A.1.run)
    (boundedAdv_isQueryBoundP_auth S b A)

theorem eval_gdhSend_eq_dslAdv (S : Setup) (b : QueryBudget)
    (R_new : Auth1KeyCostedReductionFamily S) (hGdh : R_new.gdhSend b = a1g2SendKindProg S b)
    (A : BoundedAdv (AuthAdversary S) b) :
    R_new.eval.gdhSend b A = fgAuth1KeyGapDhSendDslAdv S b A := by
  refine congrArg (fun r =>
    ({ run := r, q_ddh := authGdhQueryBudget S b, q_sig := 2 * min S.N_spk_tot S.N_recv,
       q_prim := gdhPrimQueryBudget S b } : GapDhWithSignAdv)) (funext fun U => funext fun V => ?_)
  rw [hGdh, a1g2SendKindProg_eval_eq S b A (U, V),
    gdhSendOldAtomicProg_eval_eq S b (fun _ => A.1.run) U V]

theorem a1g2SendKindProg_gdhSend_bounded (S : Setup) (b : QueryBudget)
    (R_new : Auth1KeyCostedReductionFamily S) (hGdh : R_new.gdhSend b = a1g2SendKindProg S b)
    (A : BoundedAdv (AuthAdversary S) b) :
    (R_new.eval.gdhSend b A).Bounded := by
  rw [eval_gdhSend_eq_dslAdv S b R_new hGdh A]
  exact fgAuth1KeyGapDhSendDslAdv_bounded S b A

theorem a1g2SendKindProg_gdhSend_le (Prim : Primitives) (S : Setup) (b : QueryBudget)
    (R_new : Auth1KeyCostedReductionFamily S) (hGdh : R_new.gdhSend b = a1g2SendKindProg S b)
    (A : BoundedAdv (AuthAdversary S) b) :
    GapDhWithSign Prim Prim.isValidDhTriple Prim.pow8 (fgAuth1KeyGapDhSendAdv S b A) ≤
      GapDhWithSign Prim Prim.isValidDhTriple Prim.pow8 (R_new.eval.gdhSend b A) := by
  rw [eval_gdhSend_eq_dslAdv S b R_new hGdh A]
  exact (fgAuth1KeyGapDhSendProg_gapDhWithSign_eq Prim Prim.isValidDhTriple Prim.pow8 S b A).ge

/-- Semantic query compliance for `(pqxdhAuth1KeyKindCostedSims S).eval.sig`. -/
theorem pqxdhAuth1KeyKind_sig_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    ((pqxdhAuth1KeyKindCostedSims S).eval.sig b A).Bounded :=
  a1s2KindProg_sig_bounded S b (pqxdhAuth1KeyKindCostedSims S) rfl A

/-- Shallow-to-DSL `GapSigEufCma` advantage bound for `(pqxdhAuth1KeyKindCostedSims S).eval.sig`. -/
theorem pqxdhAuth1KeyKind_sig_le (Prim : Primitives) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    GapSigEufCma Prim Prim.isValidDhTriple (sigReductionAuth1Key S b A) ≤
      GapSigEufCma Prim Prim.isValidDhTriple ((pqxdhAuth1KeyKindCostedSims S).eval.sig b A) :=
  a1s2KindProg_sig_le Prim S b (pqxdhAuth1KeyKindCostedSims S) rfl A

/-- Semantic query compliance for `(pqxdhAuth1KeyKindCostedSims S).eval.gdhSend`. -/
theorem pqxdhAuth1KeyKind_gdhSend_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    ((pqxdhAuth1KeyKindCostedSims S).eval.gdhSend b A).Bounded :=
  a1g2SendKindProg_gdhSend_bounded S b (pqxdhAuth1KeyKindCostedSims S) rfl A

/-- Shallow-to-DSL `GapDhWithSign` advantage bound for `(pqxdhAuth1KeyKindCostedSims S).eval.gdhSend`. -/
theorem pqxdhAuth1KeyKind_gdhSend_le (Prim : Primitives) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    GapDhWithSign Prim Prim.isValidDhTriple Prim.pow8 (fgAuth1KeyGapDhSendAdv S b A) ≤
      GapDhWithSign Prim Prim.isValidDhTriple Prim.pow8
        ((pqxdhAuth1KeyKindCostedSims S).eval.gdhSend b A) :=
  a1g2SendKindProg_gdhSend_le Prim S b (pqxdhAuth1KeyKindCostedSims S) rfl A

/-- Semantic query compliance for `(pqxdhAuth1KeyKindCostedSims S).eval.gdhRecv`. -/
theorem pqxdhAuth1KeyKind_gdhRecv_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    ((pqxdhAuth1KeyKindCostedSims S).eval.gdhRecv b A).Bounded :=
  a1g2RecvKindDslAdv_bounded S b A

/-- Shallow-to-DSL `GapDhWithSign` advantage bound for `(pqxdhAuth1KeyKindCostedSims S).eval.gdhRecv`. -/
theorem pqxdhAuth1KeyKind_gdhRecv_le (Prim : Primitives) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    GapDhWithSign Prim Prim.isValidDhTriple Prim.pow8 (fgAuth1KeyGapDhRecvAdv S b A) ≤
      GapDhWithSign Prim Prim.isValidDhTriple Prim.pow8
        ((pqxdhAuth1KeyKindCostedSims S).eval.gdhRecv b A) :=
  (a1g2RecvKindDslAdv_gapDhWithSign_eq Prim Prim.isValidDhTriple Prim.pow8 S b A).ge

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSiggdhEq
