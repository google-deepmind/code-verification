/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqMFAuthM5GdhRecv  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXShort  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonCertsN  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhRespStep  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.LenAIRfl

/-!
# `ValLev` / `CheckPostGen` / `CheckPostGenQN` / `compNoDhB` Certificates for Audit-M5 `Auth.gdhRecv`

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
Isolates all `kernel_rfl` static abstract-interpretation certificates for `a1g2RecvKindProgH`:
* `auGdhRecvStShp`, `auGdhRecvTightStShp`, `auGdhRecvHonStShp`, `auGdhRecvHonStShpRecv`;
* Structural lifting lemmas `checkPostGen_a1gRecvLiftA1gArm` and `checkPostGenQN_a1gRecvLiftA1gArm`
  reusing all 8 unchanged arms from `AuthGdhDynXArms`, `AuthGdhDynXShort`, `AuthGdhRespStep`, and
  `AuthGdhHonCertsN` without re-evaluating them in the kernel;
* `auGdhRecv_checkPostGen_handle` (`932068 false` fits/reach);
* `auGdhRecv_checkPostGenT_handle` (`29300 true` `AuSigShortDom`);
* `auGdhRecv_checkPostGenR_handle` + `auGdhRecv_certRo_{arm9,arm10}` (`respStep`);
* `auGdhRecv_certHonN_arm*` (`qOutHon` honest-run bounds, with `auGdhRecvHonStShpRecv` placing
  `iasMsgPlain` at `L1` for `a1gRecvArm_recvH`);
* `auGdhRecv_compLNOk_{init,handle,finish}` and `auGdhRecv_noDh_handle`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhRecvReachCerts

open _root_.ReductionDsl (Comp Expr Iface Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authQueryAtomicTy authRespAtomicTy dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2ShadowStTy
  a1gArm_corrupt a1gArm_genOPK a1gArm_initPrin a1gArm_registerKey a1gArm_revealDh a1gArm_roQuery)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1gArm_genSPKH
  a1gArm_roRootQueryH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv
  (a1g2RecvInitDsl a1g2RecvKindFinish a1g2RecvKindInit a1g2RecvShadowStTy a1gRecvLiftA1gArm
  fgInitRecv2Dsl m5RecvExtraTy sampleRoleRecv2C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvH
  (a1g2RecvKindHandleH a1g2RecvKindProgH a1gRecvArm_recvH a1gRecvArm_sendH)
open Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets (compNoDhB compNoDhB_rename
  containsDhSecretsB exprNoDhB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (auGdhFinShp auGdhHdlPostShp
  auGdhInShp auGdhStShp auGdh_cert_arm1 auGdh_cert_arm2 auGdh_cert_arm3 auGdh_cert_arm4
  auGdh_cert_arm9 auGdh_cert_arm10 auGdh_cert_arm11 auGdh_cert_arm12)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXShort (auGdh_certT_arm1 auGdh_certT_arm2
  auGdh_certT_arm3 auGdh_certT_arm4 auGdh_certT_arm9 auGdh_certT_arm10 auGdh_certT_arm11
  auGdh_certT_arm12)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonCertsN (auGdhHonHdlPostShpN
  auGdhHonRespShpN auGdh_certHonN_arm1 auGdh_certHonN_arm2 auGdh_certHonN_arm3 auGdh_certHonN_arm4
  auGdh_certHonN_arm9 auGdh_certHonN_arm10 auGdh_certHonN_arm11 auGdh_certHonN_arm12)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonQOut (qOutHon)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonQShp (auHonHdrShp auHonQShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonest (auGdhHonStShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhRespEnc (auGdhRespShpK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhRespStep (auGdhRoHdlPostShp
  auGdhTightHdlPostShp auGdhTightStShp auGdh_certR_arm1 auGdh_certR_arm2 auGdh_certR_arm3
  auGdh_certR_arm4 auGdh_certR_arm9 auGdh_certR_arm10 auGdh_certR_arm11 auGdh_certR_arm12
  auGdh_certRo_arm9 auGdh_certRo_arm10)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (BLen CheckPostGen EnvLevShp TyLev
  auSigQShp auSigRespShp checkCompPost compLNOk envLevCapOk tyLevCapOk tyLevConst tyLevLeB
  tyLevNormL4)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLevQN (CheckPostGenQN checkCompPostQN
  tyLevLeBN tyLevNoL123)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1)

/-! ## §1. Shapes on `a1g2RecvShadowStTy` & Responses -/

/-- `TyLev` shape for `embedTy m5RecvExtraTy` (`(idealSessions, sendRecs)`) in general/tight runs. -/
@[expose] def auGdhRecvExtraShp : TyLev (embedTy m5RecvExtraTy) :=
  let c0 : BLen := BLen.const 0
  let c32 : BLen := BLen.const 32
  let c1568 : BLen := BLen.const 1568
  let c15k : BLen := BLen.const 14564
  let c30k : BLen := BLen.const 29128
  let cCap : BLen := BLen.const 932068
  let cAd : BLen := BLen.const 1000000
  let bL4 : BLen := ⟨0, 0, 0, 0, 1⟩
  let dkShp : BLen × (BLen × BLen) := (c32, (c32, c32))
  let iasShp :=
    (tyLevConst c0 _,
      (c15k, (c32, (c32, (c32, (c15k, (c1568, (c30k, (c15k, (cCap,
        (cCap, (cAd, (cCap, (bL4, (dkShp,
          (c32, (c32, (c32, (c32, dkShp)))))))))))))))))))
  (iasShp, (false, c32))

/-- Standard post-fixed-point `TyLev` shape on `a1g2RecvShadowStTy`. -/
@[expose] def auGdhRecvStShp : TyLev a1g2RecvShadowStTy :=
  (auGdhStShp, auGdhRecvExtraShp)

/-- Standard `handle` post shape `(resp, st)`. -/
@[expose] def auGdhRecvHdlPostShp : TyLev (.prod authRespAtomicTy a1g2RecvShadowStTy) :=
  (auSigRespShp, auGdhRecvStShp)

/-- Tight state shape on `a1g2RecvShadowStTy` (root-KDF `(rk1, ck1)` at `32` bytes). -/
@[expose] def auGdhRecvTightStShp : TyLev a1g2RecvShadowStTy :=
  (auGdhTightStShp, auGdhRecvExtraShp)

/-- Kind-0 response shape for `respStep`: as `auGdhRespShpK 30000 932068`, with `aRecvUnfresh`
plaintext at `932068 + L4` (covers `iasMsgPlainWireG` from `idealSessions`). -/
@[expose] def auGdhRecvRespShpK0 : TyLev authRespAtomicTy :=
  let c0 := BLen.const 0
  let c32 := BLen.const 32
  let c30k := BLen.const 30000
  let cMax := BLen.const 932068
  let cPt : BLen := ⟨932068, 0, 0, 0, 1⟩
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
  ((tyLevConst c32 _, (c30k, (c30k, cPt))),
  (tyLevConst c32 _,
  ((c32, c32),
   tyLevConst c0 _)))))))))))

/-- Tight `handle` post shape (all arms). -/
@[expose] def auGdhRecvTightHdlPostShp : TyLev (.prod authRespAtomicTy a1g2RecvShadowStTy) :=
  (auGdhRecvRespShpK0, auGdhRecvTightStShp)

/-- Tight random-oracle arm post shape (`roQuery` / `roRootQuery`). -/
@[expose] def auGdhRecvRoHdlPostShp : TyLev (.prod authRespAtomicTy a1g2RecvShadowStTy) :=
  (auGdhRespShpK 0 0, auGdhRecvTightStShp)

/-- Honest-run `TyLev` shape on `embedTy m5RecvExtraTy` (`tyLevNoL123 = true`): `iasMsgPlain` at
`L4`, `iasAeadCt` at `64 + L4`, `spqrMsg ≤ 16384`, `ad ≤ 30000`, all keys at canonical widths. -/
@[expose] def auGdhRecvHonExtraShp : TyLev (embedTy m5RecvExtraTy) :=
  let c0 : BLen := BLen.const 0
  let c32 : BLen := BLen.const 32
  let c1568 : BLen := BLen.const 1568
  let cPq : BLen := BLen.const 16384
  let cAd : BLen := BLen.const 30000
  let bAe : BLen := ⟨64, 0, 0, 0, 1⟩
  let bPt : BLen := ⟨0, 0, 0, 0, 1⟩
  let dkShp : BLen × (BLen × BLen) := (c32, (c32, c32))
  let iasShp :=
    (tyLevConst c0 _,
      (c32, (c32, (c32, (c32, (c32, (c1568, (c1568, (c32, (c32,
        (cPq, (cAd, (bAe, (bPt, (dkShp,
          (c32, (c32, (c32, (c32, dkShp)))))))))))))))))))
  (iasShp, (false, c32))

/-- Honest-run state shape on `a1g2RecvShadowStTy` (`tyLevNoL123 = true`). -/
@[expose] def auGdhRecvHonStShp : TyLev a1g2RecvShadowStTy :=
  (auGdhHonStShp, auGdhRecvHonExtraShp)

/-- Honest-run extra shape for `a1gRecvArm_recvH` input, sharpening `iasMsgPlain` to `L1` (supplied
by the `IdealPlainLe q_cap` invariant with `q_cap / 18 ≤ L1`). -/
@[expose] def auGdhRecvHonExtraShpL1 : TyLev (embedTy m5RecvExtraTy) :=
  let c0 : BLen := BLen.const 0
  let c32 : BLen := BLen.const 32
  let c1568 : BLen := BLen.const 1568
  let cPq : BLen := BLen.const 16384
  let cAd : BLen := BLen.const 30000
  let bAe : BLen := ⟨64, 0, 0, 0, 1⟩
  let bPt : BLen := ⟨0, 1, 0, 0, 0⟩
  let dkShp : BLen × (BLen × BLen) := (c32, (c32, c32))
  let iasShp :=
    (tyLevConst c0 _,
      (c32, (c32, (c32, (c32, (c32, (c1568, (c1568, (c32, (c32,
        (cPq, (cAd, (bAe, (bPt, (dkShp,
          (c32, (c32, (c32, (c32, dkShp)))))))))))))))))))
  (iasShp, (false, c32))

/-- Honest-run state shape for `a1gRecvArm_recvH` input (`iasMsgPlain` at `L1`). -/
@[expose] def auGdhRecvHonStShpRecv : TyLev a1g2RecvShadowStTy :=
  (auGdhHonStShp, auGdhRecvHonExtraShpL1)

/-- Honest `handle` post shape for non-recv arms. -/
@[expose] def auGdhRecvHonHdlPostShpN : TyLev (.prod authRespAtomicTy a1g2RecvShadowStTy) :=
  (auGdhHonRespShpN, auGdhRecvHonStShp)

/-- Honest `preKeyMsgT` shape for `recv` queries with `aeadCt` placed at `L1` (matching `iasMsgPlain`
so the join of `aeadDec` output and `iasMsgPlainWireG` stays linear `≤ 64 + L1`). -/
@[expose] def auRecvHonPkmShp : TyLev _root_.SignalPqxdh.Costed.preKeyMsgT :=
  (auHonHdrShp, (⟨0, 0, 0, 0, 1⟩, (⟨0, 0, 0, 0, 1⟩, ⟨0, 1, 0, 0, 0⟩)))

/-- Honest `recv` query payload shape (`(k, j, o/l, preKeyMsg)` with `aeadCt` at `L1`). -/
@[expose] def auRecvHonArgShp :
    TyLev Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRecvQAtomicTy :=
  (tyLevConst (.const 0) _, (tyLevConst (.const 0) _, (tyLevConst (.const 0) _, auRecvHonPkmShp)))

/-- Honest `AuthQuery` shape for `recv` queries (both recv arms place `aeadCt` at `L1`). -/
@[expose] def auRecvHonQShp : TyLev authQueryAtomicTy :=
  let L4b : BLen := ⟨0, 0, 0, 0, 1⟩
  let L1b : BLen := ⟨0, 1, 0, 0, 0⟩
  (tyLevConst L4b _, (tyLevConst L4b _, (tyLevConst L4b _, (tyLevConst L4b _,
    ((tyLevConst L4b _, (tyLevConst L4b _, (tyLevConst L4b _, (L1b, L1b)))),
    ((tyLevConst L4b _, (tyLevConst L4b _, (tyLevConst L4b _, (L1b, L1b)))),
    (auRecvHonArgShp,
    (auRecvHonArgShp,
    (tyLevConst L4b _, (tyLevConst L4b _, (tyLevConst L4b _, tyLevConst L4b _)))))))))))

/-- Honest response shape for `recv` arms: `aRecvUnfresh` plaintext at `64 + L1`, no `L4`. -/
@[expose] def auGdhRecvHonRespShpRecv : TyLev authRespAtomicTy :=
  let c0 := BLen.const 0
  let c32 := BLen.const 32
  let c30k := BLen.const 2048
  let cPq := BLen.const 16384
  let bPt : BLen := ⟨64, 1, 0, 0, 0⟩
  let pkmShp : TyLev _root_.SignalPqxdh.Costed.preKeyMsgT :=
    (tyLevConst c30k _, (c30k, (cPq, c0)))
  ((),
  ((c30k, c30k),
  (c30k,
  ((c30k, c30k),
  (tyLevConst c30k _,
  (pkmShp,
  ((tyLevConst c32 _, (c32, (c32, pkmShp))),
  ((),
  ((tyLevConst c32 _, (c32, (c32, bPt))),
  (tyLevConst c32 _,
  ((c32, c32),
   tyLevConst c0 _)))))))))))

/-- Honest `recv` arm post shape. -/
@[expose] def auGdhRecvHonHdlPostShpRecv : TyLev (.prod authRespAtomicTy a1g2RecvShadowStTy) :=
  (auGdhRecvHonRespShpRecv, auGdhRecvHonStShp)

/-! ## §2. `envLevCapOk`, `tyLevNoL123`, `containsDhSecretsB`, `compLNOk`, and `compNoDhB` -/

theorem auGdhRecv_envLevCapOk_handle :
    envLevCapOk (.cons auGdhRecvStShp (.cons (t := authQueryAtomicTy) auSigQShp .nil)) = true := by
  kernel_rfl

theorem auGdhRecv_envLevCapOk_tightHandle :
    envLevCapOk (.cons auGdhRecvTightStShp (.cons (t := authQueryAtomicTy) auSigQShp .nil)) = true := by
  kernel_rfl

theorem auGdhRecv_envLevCapOk_finish :
    envLevCapOk (.cons auGdhRecvStShp (.cons (t := .bool) () .nil)) = true := by
  kernel_rfl

theorem auGdhRecvHonStShp_noL123 : tyLevNoL123 a1g2RecvShadowStTy auGdhRecvHonStShp = true := by
  kernel_rfl

theorem containsDh_a1g2RecvShadowStTy : containsDhSecretsB a1g2RecvShadowStTy = false := by
  decide

theorem auGdhRecv_compLNOk_init (S : Setup) (b : QueryBudget) :
    compLNOk (clampIn1 (a1g2RecvKindProgH S b)).init = true := by
  simp only [clampIn1, a1g2RecvKindProgH, a1g2RecvKindInit, a1g2RecvInitDsl, fgInitRecv2Dsl,
    sampleRoleRecv2C, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleSpkPair2C,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV]
  repeat' split
  all_goals as_aux_lemma => kernel_rfl

theorem auGdhRecv_compLNOk_handle (S : Setup) (b : QueryBudget) :
    compLNOk (clampIn1 (a1g2RecvKindProgH S b)).handle = true := by
  kernel_rfl

theorem auGdhRecv_compLNOk_finish (S : Setup) (b : QueryBudget) :
    compLNOk (clampIn1 (a1g2RecvKindProgH S b)).finish = true := by
  kernel_rfl

private theorem compNoDhB_dispatchAuthQ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {σ out : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {qE : Expr pqAtomicOps (σ :: Γ) authQueryAtomicTy}
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11}
    (hq : exprNoDhB qE = true)
    (h0 : compNoDhB (I := I) a0 = true) (h1 : compNoDhB (I := I) a1 = true)
    (h2 : compNoDhB (I := I) a2 = true) (h3 : compNoDhB (I := I) a3 = true)
    (h4 : compNoDhB (I := I) a4 = true) (h5 : compNoDhB (I := I) a5 = true)
    (h6 : compNoDhB (I := I) a6 = true) (h7 : compNoDhB (I := I) a7 = true)
    (h8 : compNoDhB (I := I) a8 = true) (h9 : compNoDhB (I := I) a9 = true)
    (h10 : compNoDhB (I := I) a10 = true) (h11 : compNoDhB (I := I) a11 = true) :
    compNoDhB (dispatchAuthQ (out := out) qE a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) = true := by
  simp only [dispatchAuthQ, compNoDhB, compNoDhB_rename, exprNoDhB, _root_.ReductionDsl.Expr.v0,
    hq, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, Bool.and_self]

theorem auGdhRecv_noDh_handle (S : Setup) (b : QueryBudget) :
    compNoDhB (a1g2RecvKindProgH S b).handle = true := by
  show compNoDhB (a1g2RecvKindHandleH S b) = true
  refine compNoDhB_dispatchAuthQ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals as_aux_lemma => kernel_rfl

/-! ## §3. Dispatch & Arm-Lifting Helpers for `CheckPostGen` / `CheckPostGenQN` -/

theorem checkPostGen_dispatchAuthQ_recv {spqrSendCap : ℕ} {tight : Bool}
    {out : Ty pqAtomicSig} {stShp : TyLev a1g2RecvShadowStTy}
    {qShp : TyLev authQueryAtomicTy} {post : TyLev out}
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12}
    (h1 : CheckPostGen spqrSendCap tight (.cons qShp.1 (.cons stShp (.cons qShp .nil))) a1 post)
    (h2 : CheckPostGen spqrSendCap tight (.cons qShp.2.1 (.cons stShp (.cons qShp .nil))) a2 post)
    (h3 : CheckPostGen spqrSendCap tight (.cons qShp.2.2.1 (.cons stShp (.cons qShp .nil))) a3 post)
    (h4 : CheckPostGen spqrSendCap tight (.cons qShp.2.2.2.1 (.cons stShp (.cons qShp .nil))) a4 post)
    (h5 : CheckPostGen spqrSendCap tight (.cons qShp.2.2.2.2.1 (.cons stShp (.cons qShp .nil))) a5 post)
    (h6 : CheckPostGen spqrSendCap tight (.cons qShp.2.2.2.2.2.1 (.cons stShp (.cons qShp .nil))) a6 post)
    (h7 : CheckPostGen spqrSendCap tight (.cons qShp.2.2.2.2.2.2.1 (.cons stShp (.cons qShp .nil))) a7 post)
    (h8 : CheckPostGen spqrSendCap tight (.cons qShp.2.2.2.2.2.2.2.1 (.cons stShp (.cons qShp .nil))) a8 post)
    (h9 : CheckPostGen spqrSendCap tight (.cons qShp.2.2.2.2.2.2.2.2.1 (.cons stShp (.cons qShp .nil))) a9 post)
    (h10 : CheckPostGen spqrSendCap tight (.cons qShp.2.2.2.2.2.2.2.2.2.1 (.cons stShp (.cons qShp .nil))) a10 post)
    (h11 : CheckPostGen spqrSendCap tight (.cons qShp.2.2.2.2.2.2.2.2.2.2.1 (.cons stShp (.cons qShp .nil))) a11 post)
    (h12 : CheckPostGen spqrSendCap tight (.cons qShp.2.2.2.2.2.2.2.2.2.2.2 (.cons stShp (.cons qShp .nil))) a12 post) :
    CheckPostGen spqrSendCap tight (.cons stShp (.cons qShp .nil))
      (dispatchAuthQ .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) post := by
  dsimp only [dispatchAuthQ]
  refine .caseSum rfl h1 (.caseSum rfl ?_ (.caseSum rfl ?_
    (.caseSum rfl ?_ (.caseSum rfl ?_ (.caseSum rfl ?_
    (.caseSum rfl ?_ (.caseSum rfl ?_ (.caseSum rfl ?_
    (.caseSum rfl ?_ (.caseSum rfl ?_ ?_))))))))))
  all_goals exact (by
    first
    | exact h2.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
    | exact h3.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
    | exact h4.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
    | exact h5.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
    | exact h6.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
    | exact h7.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
    | exact h8.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
    | exact h9.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
    | exact h10.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
    | exact h11.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
    | exact h12.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v))

private theorem checkPostGen_lift_core {spqrSendCap : ℕ} {tight : Bool}
    {qTy st1Ty exTy respTy fullQTy : Ty pqAtomicSig}
    {qSh : TyLev qTy} {st1Sh : TyLev st1Ty} {exSh : TyLev exTy}
    {respSh respPostSh : TyLev respTy} {fullQSh : TyLev fullQTy}
    {arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, st1Ty, fullQTy] (.prod respTy st1Ty)}
    (hcap : tyLevCapOk (.prod respTy st1Ty) (respSh, st1Sh) = true)
    (hle : tyLevLeB (.prod respTy (.prod st1Ty exTy))
      (tyLevNormL4 (.prod respTy (.prod st1Ty exTy)) (respSh, (st1Sh, exSh)))
      (respPostSh, (st1Sh, exSh)) = true)
    (hArm : CheckPostGen spqrSendCap tight (.cons qSh (.cons st1Sh (.cons fullQSh .nil)))
      arm (respSh, st1Sh)) :
    CheckPostGen spqrSendCap tight
      (.cons qSh (.cons (t := .prod st1Ty exTy) (st1Sh, exSh) (.cons fullQSh .nil)))
      (.bind (.ret (.fst .v1))
        (.bind (Computational.Proofs.SignalPqxdh.AtomicLift.compRename
            (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv.liftA1gArmRen
              (a := qTy) (b := st1Ty) (c := .prod st1Ty exTy) (d := fullQTy)) arm)
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd (.var (.succ (.succ (.succ .zero))))))))))
      (respPostSh, (st1Sh, exSh)) := by
  refine .letExpr rfl (.bind hcap ?_ (.leaf hle))
  refine hArm.rename _ _ (fun v => ?_)
  cases v with
  | zero => rfl
  | succ v =>
    cases v with
    | zero => rfl
    | succ v =>
      cases v with
      | zero => rfl
      | succ v => nomatch v

/-- Structural lifting of a `CheckPostGen` certificate across `a1gRecvLiftA1gArm`. -/
theorem checkPostGen_a1gRecvLiftA1gArm {spqrSendCap : ℕ} {tight : Bool}
    {qTy : Ty pqAtomicSig} {qSh : TyLev qTy} {fullQSh : TyLev authQueryAtomicTy}
    {st1Sh : TyLev a1g2ShadowStTy} {exSh : TyLev (embedTy m5RecvExtraTy)}
    {respSh respPostSh : TyLev authRespAtomicTy}
    {arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy)}
    (hcap : tyLevCapOk (.prod authRespAtomicTy a1g2ShadowStTy) (respSh, st1Sh) = true)
    (hle : tyLevLeB (.prod authRespAtomicTy a1g2RecvShadowStTy)
      (tyLevNormL4 (.prod authRespAtomicTy a1g2RecvShadowStTy) (respSh, (st1Sh, exSh)))
      (respPostSh, (st1Sh, exSh)) = true)
    (hArm : CheckPostGen spqrSendCap tight (.cons qSh (.cons st1Sh (.cons fullQSh .nil)))
      arm (respSh, st1Sh)) :
    CheckPostGen spqrSendCap tight (.cons qSh (.cons (st1Sh, exSh) (.cons fullQSh .nil)))
      (a1gRecvLiftA1gArm arm) (respPostSh, (st1Sh, exSh)) :=
  checkPostGen_lift_core hcap hle hArm

private theorem checkPostGenQN_lift_core
    {qOut : Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLevQ.QOut}
    {qTy st1Ty exTy respTy fullQTy : Ty pqAtomicSig}
    {qSh : TyLev qTy} {st1Sh : TyLev st1Ty} {exSh : TyLev exTy}
    {respSh respPostSh : TyLev respTy} {fullQSh : TyLev fullQTy}
    {arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, st1Ty, fullQTy] (.prod respTy st1Ty)}
    (hle : tyLevLeBN (.prod respTy (.prod st1Ty exTy))
      (respSh, (st1Sh, exSh)) (respPostSh, (st1Sh, exSh)) = true)
    (hArm : CheckPostGenQN qOut (.cons qSh (.cons st1Sh (.cons fullQSh .nil)))
      arm (respSh, st1Sh)) :
    CheckPostGenQN qOut
      (.cons qSh (.cons (t := .prod st1Ty exTy) (st1Sh, exSh) (.cons fullQSh .nil)))
      (.bind (.ret (.fst .v1))
        (.bind (Computational.Proofs.SignalPqxdh.AtomicLift.compRename
            (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv.liftA1gArmRen
              (a := qTy) (b := st1Ty) (c := .prod st1Ty exTy) (d := fullQTy)) arm)
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd (.var (.succ (.succ (.succ .zero))))))))))
      (respPostSh, (st1Sh, exSh)) := by
  have hR := hArm.rename
    (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv.liftA1gArmRen
      (a := qTy) (b := st1Ty) (c := .prod st1Ty exTy) (d := fullQTy))
    (.cons st1Sh (.cons qSh (.cons (t := .prod st1Ty exTy) (st1Sh, exSh) (.cons fullQSh .nil))))
    (fun v => by
      cases v with
      | zero => rfl
      | succ v =>
        cases v with
        | zero => rfl
        | succ v =>
          cases v with
          | zero => rfl
          | succ v => nomatch v)
  exact .letExpr rfl (.bind hR (.leaf hle))

/-- Structural lifting of a `CheckPostGenQN` certificate across `a1gRecvLiftA1gArm`. -/
theorem checkPostGenQN_a1gRecvLiftA1gArm {qOut : Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLevQ.QOut}
    {qTy : Ty pqAtomicSig} {qSh : TyLev qTy} {fullQSh : TyLev authQueryAtomicTy}
    {st1Sh : TyLev a1g2ShadowStTy} {exSh : TyLev (embedTy m5RecvExtraTy)}
    {respSh respPostSh : TyLev authRespAtomicTy}
    {arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy)}
    (hle : tyLevLeBN (.prod authRespAtomicTy a1g2RecvShadowStTy)
      (respSh, (st1Sh, exSh)) (respPostSh, (st1Sh, exSh)) = true)
    (hArm : CheckPostGenQN qOut (.cons qSh (.cons st1Sh (.cons fullQSh .nil)))
      arm (respSh, st1Sh)) :
    CheckPostGenQN qOut (.cons qSh (.cons (st1Sh, exSh) (.cons fullQSh .nil)))
      (a1gRecvLiftA1gArm arm) (respPostSh, (st1Sh, exSh)) :=
  checkPostGenQN_lift_core hle hArm

private theorem capOk_std :
    tyLevCapOk (.prod authRespAtomicTy a1g2ShadowStTy) auGdhHdlPostShp = true := by kernel_rfl

private theorem leB_std :
    tyLevLeB (.prod authRespAtomicTy a1g2RecvShadowStTy)
      (tyLevNormL4 (.prod authRespAtomicTy a1g2RecvShadowStTy)
        (auSigRespShp, (auGdhStShp, auGdhRecvExtraShp)))
      auGdhRecvHdlPostShp = true := by kernel_rfl

private theorem capOk_tight :
    tyLevCapOk (.prod authRespAtomicTy a1g2ShadowStTy) auGdhTightHdlPostShp = true := by kernel_rfl

private theorem leB_tight :
    tyLevLeB (.prod authRespAtomicTy a1g2RecvShadowStTy)
      (tyLevNormL4 (.prod authRespAtomicTy a1g2RecvShadowStTy)
        (auGdhRespShpK 30000 932068, (auGdhTightStShp, auGdhRecvExtraShp)))
      auGdhRecvTightHdlPostShp = true := by kernel_rfl

private theorem capOk_ro :
    tyLevCapOk (.prod authRespAtomicTy a1g2ShadowStTy) auGdhRoHdlPostShp = true := by kernel_rfl

private theorem leB_ro :
    tyLevLeB (.prod authRespAtomicTy a1g2RecvShadowStTy)
      (tyLevNormL4 (.prod authRespAtomicTy a1g2RecvShadowStTy)
        (auGdhRespShpK 0 0, (auGdhTightStShp, auGdhRecvExtraShp)))
      auGdhRecvRoHdlPostShp = true := by kernel_rfl

private theorem leBN_hon :
    tyLevLeBN (.prod authRespAtomicTy a1g2RecvShadowStTy)
      (auGdhHonRespShpN, (auGdhHonStShp, auGdhRecvHonExtraShp))
      auGdhRecvHonHdlPostShpN = true := by kernel_rfl

/-! ## §4. `init` and `finish` Certificates (`kernel_rfl`) -/

theorem auGdhRecv_cert_init_st (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false auGdhInShp (clampIn1 (a1g2RecvKindProgH S b)).init
      ((), auGdhRecvStShp) = true := by
  simp only [clampIn1, a1g2RecvKindProgH, a1g2RecvKindInit, a1g2RecvInitDsl, fgInitRecv2Dsl,
    sampleRoleRecv2C, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleSpkPair2C,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV]
  repeat' split
  all_goals as_aux_lemma => kernel_rfl

theorem auGdhRecv_cert_init_tight (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false auGdhInShp (clampIn1 (a1g2RecvKindProgH S b)).init
      ((), auGdhRecvTightStShp) = true := by
  simp only [clampIn1, a1g2RecvKindProgH, a1g2RecvKindInit, a1g2RecvInitDsl, fgInitRecv2Dsl,
    sampleRoleRecv2C, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleSpkPair2C,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV]
  repeat' split
  all_goals as_aux_lemma => kernel_rfl

theorem auGdhRecv_cert_init_hon (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false auGdhInShp (clampIn1 (a1g2RecvKindProgH S b)).init
      ((), auGdhRecvHonStShp) = true := by
  simp only [clampIn1, a1g2RecvKindProgH, a1g2RecvKindInit, a1g2RecvInitDsl, fgInitRecv2Dsl,
    sampleRoleRecv2C, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleSpkPair2C,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV]
  repeat' split
  all_goals as_aux_lemma => kernel_rfl

theorem auGdhRecv_cert_finish (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auGdhRecvStShp (.cons () .nil))
      (clampIn1 (a1g2RecvKindProgH S b)).finish auGdhFinShp = true := by
  as_aux_lemma => kernel_rfl

/-! ## §5. Standard `handle` Certificates (`932068 false`, `auGdhRecvStShp`) -/

private theorem auGdhRecv_cert_arm5 (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auSigQShp.2.2.2.2.1 (.cons auGdhRecvStShp (.cons auSigQShp .nil)))
      (a1gRecvArm_sendH S (AuthKindFuels.ofBudget S b) true) auGdhRecvHdlPostShp = true := by
  as_aux_lemma => kernel_rfl

private theorem auGdhRecv_cert_arm6 (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auSigQShp.2.2.2.2.2.1 (.cons auGdhRecvStShp (.cons auSigQShp .nil)))
      (a1gRecvArm_sendH S (AuthKindFuels.ofBudget S b) false) auGdhRecvHdlPostShp = true := by
  as_aux_lemma => kernel_rfl

private theorem auGdhRecv_cert_arm7 (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auSigQShp.2.2.2.2.2.2.1 (.cons auGdhRecvStShp (.cons auSigQShp .nil)))
      (a1gRecvArm_recvH S (AuthKindFuels.ofBudget S b) true) auGdhRecvHdlPostShp = true := by
  as_aux_lemma => kernel_rfl

private theorem auGdhRecv_cert_arm8 (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auSigQShp.2.2.2.2.2.2.2.1 (.cons auGdhRecvStShp (.cons auSigQShp .nil)))
      (a1gRecvArm_recvH S (AuthKindFuels.ofBudget S b) false) auGdhRecvHdlPostShp = true := by
  as_aux_lemma => kernel_rfl

theorem auGdhRecv_checkPostGen_handle (S : Setup) (b : QueryBudget) :
    CheckPostGen 932068 false (.cons auGdhRecvStShp (.cons auSigQShp .nil))
      (clampIn1 (a1g2RecvKindProgH S b)).handle auGdhRecvHdlPostShp := by
  show CheckPostGen _ _ _ (a1g2RecvKindHandleH S b) _
  unfold a1g2RecvKindHandleH
  exact checkPostGen_dispatchAuthQ_recv
    (checkPostGen_a1gRecvLiftA1gArm capOk_std leB_std (.leaf (auGdh_cert_arm1 S b)))
    (checkPostGen_a1gRecvLiftA1gArm capOk_std leB_std (.leaf (auGdh_cert_arm2 S b)))
    (checkPostGen_a1gRecvLiftA1gArm capOk_std leB_std (.leaf (auGdh_cert_arm3 S b)))
    (checkPostGen_a1gRecvLiftA1gArm capOk_std leB_std (.leaf (auGdh_cert_arm4 S b)))
    (.leaf (auGdhRecv_cert_arm5 S b))
    (.leaf (auGdhRecv_cert_arm6 S b))
    (.leaf (auGdhRecv_cert_arm7 S b))
    (.leaf (auGdhRecv_cert_arm8 S b))
    (checkPostGen_a1gRecvLiftA1gArm capOk_std leB_std (.leaf (auGdh_cert_arm9 S b)))
    (checkPostGen_a1gRecvLiftA1gArm capOk_std leB_std (.leaf (auGdh_cert_arm10 S b)))
    (checkPostGen_a1gRecvLiftA1gArm capOk_std leB_std (.leaf (auGdh_cert_arm11 S b)))
    (checkPostGen_a1gRecvLiftA1gArm capOk_std leB_std (.leaf (auGdh_cert_arm12 S b)))

/-! ## §6. Short-Domain `handle` Certificates (`29300 true`, `auGdhRecvStShp`) -/

private theorem auGdhRecv_certT_arm5 (S : Setup) (b : QueryBudget) :
    checkCompPost 29300 true (.cons auSigQShp.2.2.2.2.1 (.cons auGdhRecvStShp (.cons auSigQShp .nil)))
      (a1gRecvArm_sendH S (AuthKindFuels.ofBudget S b) true) auGdhRecvHdlPostShp = true := by
  as_aux_lemma => kernel_rfl

private theorem auGdhRecv_certT_arm6 (S : Setup) (b : QueryBudget) :
    checkCompPost 29300 true (.cons auSigQShp.2.2.2.2.2.1 (.cons auGdhRecvStShp (.cons auSigQShp .nil)))
      (a1gRecvArm_sendH S (AuthKindFuels.ofBudget S b) false) auGdhRecvHdlPostShp = true := by
  as_aux_lemma => kernel_rfl

private theorem auGdhRecv_certT_arm7 (S : Setup) (b : QueryBudget) :
    checkCompPost 29300 true (.cons auSigQShp.2.2.2.2.2.2.1 (.cons auGdhRecvStShp (.cons auSigQShp .nil)))
      (a1gRecvArm_recvH S (AuthKindFuels.ofBudget S b) true) auGdhRecvHdlPostShp = true := by
  as_aux_lemma => kernel_rfl

private theorem auGdhRecv_certT_arm8 (S : Setup) (b : QueryBudget) :
    checkCompPost 29300 true (.cons auSigQShp.2.2.2.2.2.2.2.1 (.cons auGdhRecvStShp (.cons auSigQShp .nil)))
      (a1gRecvArm_recvH S (AuthKindFuels.ofBudget S b) false) auGdhRecvHdlPostShp = true := by
  as_aux_lemma => kernel_rfl

theorem auGdhRecv_checkPostGenT_handle (S : Setup) (b : QueryBudget) :
    CheckPostGen 29300 true (.cons auGdhRecvStShp (.cons auSigQShp .nil))
      (clampIn1 (a1g2RecvKindProgH S b)).handle auGdhRecvHdlPostShp := by
  show CheckPostGen _ _ _ (a1g2RecvKindHandleH S b) _
  unfold a1g2RecvKindHandleH
  exact checkPostGen_dispatchAuthQ_recv
    (checkPostGen_a1gRecvLiftA1gArm capOk_std leB_std (.leaf (auGdh_certT_arm1 S b)))
    (checkPostGen_a1gRecvLiftA1gArm capOk_std leB_std (.leaf (auGdh_certT_arm2 S b)))
    (checkPostGen_a1gRecvLiftA1gArm capOk_std leB_std (.leaf (auGdh_certT_arm3 S b)))
    (checkPostGen_a1gRecvLiftA1gArm capOk_std leB_std (.leaf (auGdh_certT_arm4 S b)))
    (.leaf (auGdhRecv_certT_arm5 S b))
    (.leaf (auGdhRecv_certT_arm6 S b))
    (.leaf (auGdhRecv_certT_arm7 S b))
    (.leaf (auGdhRecv_certT_arm8 S b))
    (checkPostGen_a1gRecvLiftA1gArm capOk_std leB_std (.leaf (auGdh_certT_arm9 S b)))
    (checkPostGen_a1gRecvLiftA1gArm capOk_std leB_std (.leaf (auGdh_certT_arm10 S b)))
    (checkPostGen_a1gRecvLiftA1gArm capOk_std leB_std (.leaf (auGdh_certT_arm11 S b)))
    (checkPostGen_a1gRecvLiftA1gArm capOk_std leB_std (.leaf (auGdh_certT_arm12 S b)))

/-! ## §7. Tight-Response `handle` Certificates (`932068 false`, `auGdhRecvTightStShp`) -/

private theorem auGdhRecv_certR_arm5 (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auSigQShp.2.2.2.2.1 (.cons auGdhRecvTightStShp (.cons auSigQShp .nil)))
      (a1gRecvArm_sendH S (AuthKindFuels.ofBudget S b) true) auGdhRecvTightHdlPostShp = true := by
  as_aux_lemma => kernel_rfl

private theorem auGdhRecv_certR_arm6 (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auSigQShp.2.2.2.2.2.1 (.cons auGdhRecvTightStShp (.cons auSigQShp .nil)))
      (a1gRecvArm_sendH S (AuthKindFuels.ofBudget S b) false) auGdhRecvTightHdlPostShp = true := by
  as_aux_lemma => kernel_rfl

private theorem auGdhRecv_certR_arm7 (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auSigQShp.2.2.2.2.2.2.1 (.cons auGdhRecvTightStShp (.cons auSigQShp .nil)))
      (a1gRecvArm_recvH S (AuthKindFuels.ofBudget S b) true) auGdhRecvTightHdlPostShp = true := by
  as_aux_lemma => kernel_rfl

private theorem auGdhRecv_certR_arm8 (S : Setup) (b : QueryBudget) :
    checkCompPost 932068 false (.cons auSigQShp.2.2.2.2.2.2.2.1 (.cons auGdhRecvTightStShp (.cons auSigQShp .nil)))
      (a1gRecvArm_recvH S (AuthKindFuels.ofBudget S b) false) auGdhRecvTightHdlPostShp = true := by
  as_aux_lemma => kernel_rfl

theorem auGdhRecv_checkPostGenR_handle (S : Setup) (b : QueryBudget) :
    CheckPostGen 932068 false (.cons auGdhRecvTightStShp (.cons auSigQShp .nil))
      (clampIn1 (a1g2RecvKindProgH S b)).handle auGdhRecvTightHdlPostShp := by
  show CheckPostGen _ _ _ (a1g2RecvKindHandleH S b) _
  unfold a1g2RecvKindHandleH
  exact checkPostGen_dispatchAuthQ_recv
    (checkPostGen_a1gRecvLiftA1gArm capOk_tight leB_tight (.leaf (auGdh_certR_arm1 S b)))
    (checkPostGen_a1gRecvLiftA1gArm capOk_tight leB_tight (.leaf (auGdh_certR_arm2 S b)))
    (checkPostGen_a1gRecvLiftA1gArm capOk_tight leB_tight (.leaf (auGdh_certR_arm3 S b)))
    (checkPostGen_a1gRecvLiftA1gArm capOk_tight leB_tight (.leaf (auGdh_certR_arm4 S b)))
    (.leaf (auGdhRecv_certR_arm5 S b))
    (.leaf (auGdhRecv_certR_arm6 S b))
    (.leaf (auGdhRecv_certR_arm7 S b))
    (.leaf (auGdhRecv_certR_arm8 S b))
    (checkPostGen_a1gRecvLiftA1gArm capOk_tight leB_tight (.leaf (auGdh_certR_arm9 S b)))
    (checkPostGen_a1gRecvLiftA1gArm capOk_tight leB_tight (.leaf (auGdh_certR_arm10 S b)))
    (checkPostGen_a1gRecvLiftA1gArm capOk_tight leB_tight (.leaf (auGdh_certR_arm11 S b)))
    (checkPostGen_a1gRecvLiftA1gArm capOk_tight leB_tight (.leaf (auGdh_certR_arm12 S b)))

theorem auGdhRecv_checkPostGenRo_arm9 (S : Setup) (b : QueryBudget) :
    CheckPostGen 932068 false
      (.cons auSigQShp.2.2.2.2.2.2.2.2.1 (.cons auGdhRecvTightStShp (.cons auSigQShp .nil)))
      (a1gRecvLiftA1gArm (a1gArm_roQuery (AuthKindFuels.ofBudget S b))) auGdhRecvRoHdlPostShp :=
  checkPostGen_a1gRecvLiftA1gArm capOk_ro leB_ro (.leaf (auGdh_certRo_arm9 S b))

theorem auGdhRecv_checkPostGenRo_arm10 (S : Setup) (b : QueryBudget) :
    CheckPostGen 932068 false
      (.cons auSigQShp.2.2.2.2.2.2.2.2.2.1 (.cons auGdhRecvTightStShp (.cons auSigQShp .nil)))
      (a1gRecvLiftA1gArm (a1gArm_roRootQueryH (AuthKindFuels.ofBudget S b))) auGdhRecvRoHdlPostShp :=
  checkPostGen_a1gRecvLiftA1gArm capOk_ro leB_ro (.leaf (auGdh_certRo_arm10 S b))

/-! ## §8. Honest-Run `CheckPostGenQN qOutHon` Arm Certificates -/

theorem auGdhRecv_certHonN_arm1 (S : Setup) (b : QueryBudget) :
    CheckPostGenQN qOutHon (.cons auHonQShp.1 (.cons auGdhRecvHonStShp (.cons auHonQShp .nil)))
      (a1gRecvLiftA1gArm (a1gArm_initPrin (AuthKindFuels.ofBudget S b))) auGdhRecvHonHdlPostShpN :=
  checkPostGenQN_a1gRecvLiftA1gArm leBN_hon (.leaf (auGdh_certHonN_arm1 S b))

theorem auGdhRecv_certHonN_arm2 (S : Setup) (b : QueryBudget) :
    CheckPostGenQN qOutHon (.cons auHonQShp.2.1 (.cons auGdhRecvHonStShp (.cons auHonQShp .nil)))
      (a1gRecvLiftA1gArm (a1gArm_corrupt (AuthKindFuels.ofBudget S b))) auGdhRecvHonHdlPostShpN :=
  checkPostGenQN_a1gRecvLiftA1gArm leBN_hon (.leaf (auGdh_certHonN_arm2 S b))

theorem auGdhRecv_certHonN_arm3 (S : Setup) (b : QueryBudget) :
    CheckPostGenQN qOutHon (.cons auHonQShp.2.2.1 (.cons auGdhRecvHonStShp (.cons auHonQShp .nil)))
      (a1gRecvLiftA1gArm (a1gArm_genSPKH (AuthKindFuels.ofBudget S b))) auGdhRecvHonHdlPostShpN :=
  checkPostGenQN_a1gRecvLiftA1gArm leBN_hon (.leaf (auGdh_certHonN_arm3 S b))

theorem auGdhRecv_certHonN_arm4 (S : Setup) (b : QueryBudget) :
    CheckPostGenQN qOutHon (.cons auHonQShp.2.2.2.1 (.cons auGdhRecvHonStShp (.cons auHonQShp .nil)))
      (a1gRecvLiftA1gArm (a1gArm_genOPK (AuthKindFuels.ofBudget S b))) auGdhRecvHonHdlPostShpN :=
  checkPostGenQN_a1gRecvLiftA1gArm leBN_hon (.leaf (auGdh_certHonN_arm4 S b))

theorem auGdhRecv_certHonN_arm5 (S : Setup) (b : QueryBudget) :
    CheckPostGenQN qOutHon (.cons auHonQShp.2.2.2.2.1 (.cons auGdhRecvHonStShp (.cons auHonQShp .nil)))
      (a1gRecvArm_sendH S (AuthKindFuels.ofBudget S b) true) auGdhRecvHonHdlPostShpN :=
  .leaf (by as_aux_lemma => kernel_rfl)

theorem auGdhRecv_certHonN_arm6 (S : Setup) (b : QueryBudget) :
    CheckPostGenQN qOutHon (.cons auHonQShp.2.2.2.2.2.1 (.cons auGdhRecvHonStShp (.cons auHonQShp .nil)))
      (a1gRecvArm_sendH S (AuthKindFuels.ofBudget S b) false) auGdhRecvHonHdlPostShpN :=
  .leaf (by as_aux_lemma => kernel_rfl)

theorem auGdhRecv_certHonN_arm7 (S : Setup) (b : QueryBudget) :
    CheckPostGenQN qOutHon (.cons auRecvHonArgShp (.cons auGdhRecvHonStShpRecv (.cons auRecvHonQShp .nil)))
      (a1gRecvArm_recvH S (AuthKindFuels.ofBudget S b) true) auGdhRecvHonHdlPostShpRecv :=
  .leaf (by as_aux_lemma => kernel_rfl)

theorem auGdhRecv_certHonN_arm8 (S : Setup) (b : QueryBudget) :
    CheckPostGenQN qOutHon (.cons auRecvHonArgShp (.cons auGdhRecvHonStShpRecv (.cons auRecvHonQShp .nil)))
      (a1gRecvArm_recvH S (AuthKindFuels.ofBudget S b) false) auGdhRecvHonHdlPostShpRecv :=
  .leaf (by as_aux_lemma => kernel_rfl)

theorem auGdhRecv_certHonN_arm9 (S : Setup) (b : QueryBudget) :
    CheckPostGenQN qOutHon (.cons auHonQShp.2.2.2.2.2.2.2.2.1 (.cons auGdhRecvHonStShp (.cons auHonQShp .nil)))
      (a1gRecvLiftA1gArm (a1gArm_roQuery (AuthKindFuels.ofBudget S b))) auGdhRecvHonHdlPostShpN :=
  checkPostGenQN_a1gRecvLiftA1gArm leBN_hon (.leaf (auGdh_certHonN_arm9 S b))

theorem auGdhRecv_certHonN_arm10 (S : Setup) (b : QueryBudget) :
    CheckPostGenQN qOutHon (.cons auHonQShp.2.2.2.2.2.2.2.2.2.1 (.cons auGdhRecvHonStShp (.cons auHonQShp .nil)))
      (a1gRecvLiftA1gArm (a1gArm_roRootQueryH (AuthKindFuels.ofBudget S b))) auGdhRecvHonHdlPostShpN :=
  checkPostGenQN_a1gRecvLiftA1gArm leBN_hon (.leaf (auGdh_certHonN_arm10 S b))

theorem auGdhRecv_certHonN_arm11 (S : Setup) (b : QueryBudget) :
    CheckPostGenQN qOutHon (.cons auHonQShp.2.2.2.2.2.2.2.2.2.2.1 (.cons auGdhRecvHonStShp (.cons auHonQShp .nil)))
      (a1gRecvLiftA1gArm (a1gArm_revealDh (AuthKindFuels.ofBudget S b))) auGdhRecvHonHdlPostShpN :=
  checkPostGenQN_a1gRecvLiftA1gArm leBN_hon (.leaf (auGdh_certHonN_arm11 S b))

theorem auGdhRecv_certHonN_arm12 (S : Setup) (b : QueryBudget) :
    CheckPostGenQN qOutHon (.cons auHonQShp.2.2.2.2.2.2.2.2.2.2.2 (.cons auGdhRecvHonStShp (.cons auHonQShp .nil)))
      (a1gRecvLiftA1gArm (a1gArm_registerKey (AuthKindFuels.ofBudget S b))) auGdhRecvHonHdlPostShpN :=
  checkPostGenQN_a1gRecvLiftA1gArm leBN_hon (.leaf (auGdh_certHonN_arm12 S b))

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhRecvReachCerts
