/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaIntBase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynArgs -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynCaps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReach -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntRespMax -- proof-setup: allow-public-import

/-!
# Audit-M5 `Auth.int` Fixed-Point Shape `intM5FpSt`, Shared `m5CompParamsFit`, and 12-Arm `.worst`+`respMax` Certificates (`AuthM5WIntReach`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntReach

open OracleComp OracleSpec
open _root_.MainSecurity (Fits)
open _root_.ReductionDsl (Comp PB Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec pqPrfHmacIface)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiPrfHmac)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authRecvQAtomicTy authSendQAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  m5CorruptB m5GenOpkB m5GenSpkB m5InitPrin1KeyB m5RegisterB roM5ShadowArmC roRootM5ShadowArmC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt (
  addNonB2IfSBAtomicE m5IntBaseArmC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntH (
  intShadowStHTy m5IntRecvArmHC m5IntSendArmHC prfHmacM5FinishHC prfHmacM5InitHC
  prfHmacM5_1KeyKindProgH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonPrfHmacC tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachEval (AnsMode B_ad_worst B_byte0
  EvalParams Lin10 VShp VShpOK evalCompShp leShp r01FreeB shiftU0Shp shiftU1Shp
  shpFitsB w14FreeB wfShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachSound (CompParamsFit
  evalCompShp_canonPrfHmacC queriesInTightB queriesIn_of_queriesInTightB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReach (B_ad_short B_dom0 B_mk0
  B_pend_arg B_pend_expr B_resp_off_worst B_resp_on_worst B_resp_ro32 L_list0 N_nat0 intFpSt
  nat32Shp qFullShp qRecvArgShp qSendArgShp sndShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntRespMax (checkRespShpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim (AuIntSide)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonTSplit pqCanonTUnif)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (canonSpace_lt_two_pow_w_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (authNIO)

/-! ## §1. Shared Audit-M5 `m5Kmax`, `intM5N0`, and `m5CompParamsFit` -/

/-- Uniform loop-cap ceiling covering both `prfHmacM5_1KeyKindProgH` and `aeadCpaM5_1KeyKindProgH`
(including `4 * min F.K_on S.N_dh` in `finalizeAuthM5BodyKC`). -/
@[expose] def m5Kmax (b : QueryBudget) : Nat :=
  max 400 (4 * b.q_total + 1)

/-- Sampler index scale for `prfHmacM5_1KeyKindProgH` (`2 * intM5N0 S b ≥ 3 * b.q_total ≥ M_A + M_S + M_B`). -/
@[expose] def intM5N0 (_S : Setup) (b : QueryBudget) : Nat :=
  2 * max 1 b.q_total

private theorem m5_q_total_mul_lt_two_pow_w {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hSide : AuIntSide S b w n) :
    2 ^ 20 * (b.q_total + 1) + 2 ^ 40 < 2 ^ w := by
  have h64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hSide.1.1
  by_cases hq : b.q_total ≤ 2 ^ 30
  · have hlt : 2 ^ 20 * (b.q_total + 1) + 2 ^ 40 < 2 ^ 64 := by omega
    exact lt_of_lt_of_le hlt h64
  · have hsp := canonSpace_lt_two_pow_w_of_ramWidthOK hSide.2.2.2
    have hnIO : 2 ^ 20 ≤ authNIO n := le_max_right _ _
    have hmul : 500 * ((b.q_total + 1) * (2 ^ 20 + 1)) ≤
        500 * ((b.q_total + 1) * (authNIO n + 1)) :=
      Nat.mul_le_mul_left 500 (Nat.mul_le_mul_left (b.q_total + 1) (by omega))
    have hmin : 500 * ((b.q_total + 1) * (authNIO n + 1)) ≤
        min (pqCanonTUnif S b (authNIO n)) (pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO n)) :=
      le_min (by unfold pqCanonTUnif; omega) (by unfold pqCanonTSplit; omega)
    have hcs : 500 * ((b.q_total + 1) * (2 ^ 20 + 1)) < 2 ^ w := by
      unfold canonSpace at hsp; omega
    omega

/-- Generalized `CompParamsFit` for Audit-M5 (`m5Kmax b` and any `P.N0 ≤ 2 * (b.q_total + 1)`). -/
theorem m5CompParamsFit {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 ≤ b.q_total)
    {B_byte B_ad B_arg : Lin10}
    (hBm : B_byte.m0 = 0 ∧ B_byte.m1 = 0)
    (hBeval : ∀ (P' : EvalParams), P'.W0 ≤ 116508 → B_byte.eval P' ≤ 2500000)
    (hAm : B_ad.m0 = 0 ∧ B_ad.m1 = 0)
    (hGm : B_arg.m0 = 0 ∧ B_arg.m1 = 0)
    (P : EvalParams)
    (hu0 : P.u0 = c0) (hu1 : P.u1 = c1) (hN0 : P.N0 ≤ 2 * (b.q_total + 1))
    (hW0 : P.W0 = q_cap / 9) (hr0 : P.r0 = 0) (hr1 : P.r1 = 0)
    (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0) :
    CompParamsFit w (m5Kmax b) B_byte B_mk0 B_dom0 B_ad B_arg L_list0 N_nat0 P := by
  have hw192 : w ≤ 192 := hSide.1.2
  have h64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hSide.1.1
  have hqBound := m5_q_total_mul_lt_two_pow_w hSide
  have hW0_le : P.W0 ≤ 116508 := by omega
  have hKm_le : m5Kmax b ≤ 4 * b.q_total + 400 := by unfold m5Kmax; omega
  have hFitsK : Fits w (m5Kmax b) := by unfold Fits; omega
  have hBp : B_byte.eval P ≤ 2500000 := hBeval P hW0_le
  have hFitsB : Fits w (16 * w * (32 * (B_byte.eval P / 32 + 2) + 1) + 9 * B_byte.eval P + 1536) := by
    unfold Fits
    have hm : 16 * w * (32 * (B_byte.eval P / 32 + 2) + 1) ≤
        16 * 192 * (32 * (2500000 / 32 + 2) + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw192) (by omega)
    exact lt_of_lt_of_le (by omega) h64
  refine ⟨⟨hSide.1.1, hw192, hW, hFitsK, hBm, hFitsB, le_max_left 400 _, by omega, by omega,
    fun r0' r1' hr0' hr1' => ⟨?_, ?_⟩⟩,
    ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hAm, hGm, by unfold Fits; omega, fun r0' r1' => ?_⟩
  · unfold Fits; dsimp only [L_list0, Lin10.eval]; omega
  · unfold Fits; dsimp only [N_nat0, Lin10.eval]; omega
  · dsimp only [N_nat0, Lin10.eval]; omega

/-! ## §2. Fixed-Point Shape `intM5FpSt` and Metadata Proofs -/

@[expose] def fstS : VShp → VShp | .prod a _ => a | _ => .fixed
@[expose] def sndS : VShp → VShp | .prod _ b => b | _ => .fixed

@[expose] def u0Lin : Lin10 := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
@[expose] def u01Lin : Lin10 := ⟨1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
@[expose] def n3Lin : Lin10 := ⟨0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0⟩
@[expose] def b32S : VShp := .bytes (Lin10.const 32)
@[expose] def b16S : VShp := .bytes (Lin10.const 16)
@[expose] def bPkS : VShp := .bytes (Lin10.const 14563)
@[expose] def bKemS : VShp := .bytes (Lin10.const 29127)
@[expose] def bW0S : VShp := .bytes (Lin10.wireW 1)
@[expose] def bW32S : VShp := .bytes ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 32⟩
@[expose] def bWPkS : VShp := .bytes ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 14563⟩
@[expose] def bSpqrS : VShp := .bytes (Lin10.const 932067)
@[expose] def bWSpqrS : VShp := .bytes ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 932067⟩

@[expose] def sidFpS : VShp :=
  .sum (.prod nat32Shp nat32Shp)
  (.sum (.prod nat32Shp nat32Shp)
  (.sum (.prod (.nat Lin10.zero) (.prod (.nat Lin10.zero) (.nat Lin10.zero)))
        (.prod (.nat Lin10.zero) (.prod (.nat Lin10.zero) (.nat Lin10.zero)))))

@[expose] def patchEventsBase (s : VShp) : VShp :=
  let f0 := fstS s; let r1 := sndS s
  let f1 := fstS r1; let r2 := sndS r1
  let f2 := fstS r2; let r3 := sndS r2
  let f3 := fstS r3; let r4 := sndS r3
  let f4 := fstS r4; let r5 := sndS r4
  let f5 := fstS r5; let r6 := sndS r5
  let f6 := fstS r6; let r7 := sndS r6
  let f7 := fstS r7; let r8 := sndS r7
  let f8 := fstS r8; let r9 := sndS r8
  let f9 := fstS r9; let r10 := sndS r9
  let r14 := sndS (sndS (sndS (sndS r10)))
  let sentOPKS : VShp := .list u0Lin
    (.prod bPkS (.prod bPkS (.prod bW0S (.prod bW0S (.prod bPkS (.prod bW0S (.prod bKemS (.prod bW0S .fixed))))))))
  let sentNoOPKS : VShp := .list u0Lin
    (.prod bPkS (.prod bPkS (.prod bW0S (.prod bPkS (.prod bW0S (.prod bKemS (.prod bW0S .fixed)))))))
  let recvdOPKS : VShp := .list u0Lin
    (.prod .fixed (.prod bW0S (.prod bPkS (.prod bPkS (.prod bPkS (.prod bW0S (.prod bKemS (.prod bW0S bWSpqrS))))))))
  let recvdNoOPKS : VShp := .list u0Lin
    (.prod .fixed (.prod bW0S (.prod bPkS (.prod bPkS (.prod bW0S (.prod bKemS (.prod bW0S bWSpqrS)))))))
  .prod f0 (.prod f1 (.prod f2 (.prod f3 (.prod f4 (.prod f5 (.prod f6 (.prod f7
    (.prod f8 (.prod f9 (.prod sentOPKS (.prod sentNoOPKS (.prod recvdOPKS (.prod recvdNoOPKS r14)))))))))))))

@[expose] def hybOldFpS : VShp := fstS (fstS (sndS (fstS (fstS intFpSt))))
@[expose] def hybM5FpS : VShp := .prod (patchEventsBase (fstS hybOldFpS)) (sndS hybOldFpS)

@[expose] def muStOldFpS : VShp := sndS (sndS (fstS (fstS intFpSt)))
@[expose] def muStM5FpS : VShp :=
  let m0 := fstS muStOldFpS
  let m1 := fstS (sndS muStOldFpS)
  let m2 := sndS (sndS muStOldFpS)
  let m1' := match m1 with
    | .list l (.prod (.sum sl _) v) => .list l (.prod (.sum sl (.nat u0Lin)) v)
    | x => x
  .prod m0 (.prod m1' m2)

@[expose] def roBothAvlFpS : VShp := sndS (fstS intFpSt)
@[expose] def shFpS : VShp := sndS intFpSt
@[expose] def ircFpS : VShp := .list u0Lin (.prod (.prod sidFpS bWPkS) (.prod b32S b32S))
@[expose] def mkcFpS : VShp := .list u0Lin (.prod (.prod sidFpS bSpqrS) (.prod b32S (.prod b32S b16S)))
@[expose] def m5BaseFpS : VShp := .prod hybM5FpS (.prod ircFpS mkcFpS)
@[expose] def m5ShFpS : VShp := .prod m5BaseFpS roBothAvlFpS
@[expose] def bKeyFpS : VShp := .sum (.prod sidFpS bWPkS) (.prod bW32S bWPkS)
@[expose] def mkKeyFpS : VShp := .prod bKeyFpS bSpqrS

@[expose] def armAFpS : VShp :=
  .prod (.nat n3Lin)
  (.prod (.list u0Lin (.prod sidFpS (.nat u0Lin)))
  (.prod (.list u0Lin (.prod (.prod sidFpS b32S) (.nat u0Lin)))
  (.prod (.nat u0Lin) muStM5FpS)))
@[expose] def armSFpS : VShp :=
  .prod (.nat n3Lin) (.prod (.nat u0Lin) (.prod (.list u01Lin bW32S) .fixed))
@[expose] def armBFpS : VShp :=
  .prod (.nat n3Lin) (.prod (.list u01Lin bW32S) (.prod (.list u0Lin mkKeyFpS) (.prod (.opt mkKeyFpS) .fixed)))
@[expose] def intArmFpS : VShp := .sum armAFpS (.sum armSFpS armBFpS)

/-- Fixed-point abstract state shape for `prfHmacM5_1KeyKindProgH S b`. -/
@[expose] def intM5FpSt : VShp := .prod (.prod m5ShFpS intArmFpS) shFpS

theorem intM5FpSt_meta_ok :
    wfShp intShadowStHTy intM5FpSt = true ∧
    shpFitsB B_byte0 L_list0 N_nat0 intM5FpSt = true ∧
    w14FreeB intM5FpSt = true ∧
    r01FreeB intM5FpSt = true := by
  decide

theorem wf_shiftU0_intM5Fp : wfShp intShadowStHTy (shiftU0Shp intM5FpSt) = true := by decide
theorem wf_shiftU1_intM5Fp : wfShp intShadowStHTy (shiftU1Shp intM5FpSt) = true := by decide
theorem w14Free_shiftU0_intM5Fp : w14FreeB (shiftU0Shp intM5FpSt) = true := by decide
theorem w14Free_shiftU1_intM5Fp : w14FreeB (shiftU1Shp intM5FpSt) = true := by decide

/-! ## §3. The 12 Individual `dispatchAuthQ` Arms of `prfHmacM5HandleHC` -/

@[expose] def m5IntArm1 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfHmacIface [.nat, intShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R intShadowStHTy) :=
  shadowArmC (sh := shA) (m5IntBaseArmC S (fun mst u => m5InitPrin1KeyB false F.K_on mst u))

@[expose] def m5IntArm2 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfHmacIface [.nat, intShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R intShadowStHTy) :=
  shadowArmC (sh := shA) (m5IntBaseArmC S (fun mst u => m5CorruptB false F.K_on mst u))

@[expose] def m5IntArm3 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfHmacIface [.prod .nat .nat, intShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R intShadowStHTy) :=
  shadowArmC (sh := shA) (m5IntBaseArmC S (fun mst x => m5GenSpkB false F.K_on mst x))

@[expose] def m5IntArm4 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfHmacIface [.prod .nat (.prod .nat .nat), intShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R intShadowStHTy) :=
  shadowArmC (sh := shA) (m5IntBaseArmC S (fun mst x => m5GenOpkB false F.K_on mst x))

@[expose] def m5IntArm5 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfHmacIface [authSendQAtomicTy, intShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R intShadowStHTy) :=
  m5IntSendArmHC S F true

@[expose] def m5IntArm6 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfHmacIface [authSendQAtomicTy, intShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R intShadowStHTy) :=
  m5IntSendArmHC S F false

@[expose] def m5IntArm7 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfHmacIface [authRecvQAtomicTy, intShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R intShadowStHTy) :=
  m5IntRecvArmHC S F true

@[expose] def m5IntArm8 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfHmacIface [authRecvQAtomicTy, intShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R intShadowStHTy) :=
  m5IntRecvArmHC S F false

@[expose] def m5IntArm9 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfHmacIface [PB 192, intShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R intShadowStHTy) :=
  shadowArmC (sh := shA)
    (.bind (roM5ShadowArmC aiPrfHmac false F.K_cap (.fst .v1) .v0)
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2)))))

@[expose] def m5IntArm10 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfHmacIface [.prod (PB 32) (PB 32), intShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R intShadowStHTy) :=
  shadowArmC (sh := shA)
    (.bind (roRootM5ShadowArmC aiPrfHmac false F.K_cap (.fst .v1) .v0)
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (addNonB2IfSBAtomicE (.snd .v2) (.fst .v1))))))

@[expose] def m5IntArm11 (S : Setup) :
    Comp pqAtomicOps pqPrfHmacIface [.unit, intShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R intShadowStHTy) :=
  .ret (.pair aNoneAtomicE .v1)

@[expose] def m5IntArm12 (S : Setup) :
    Comp pqAtomicOps pqPrfHmacIface [PB 32, intShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R intShadowStHTy) :=
  shadowArmC (sh := shA) (m5IntBaseArmC S (fun mst sk => m5RegisterB false mst sk))

/-! ## §4. Checkers & `canonPrfHmacC` Transfer Lemmas -/

@[expose] def checkInitM5B (mode : AnsMode) (B_byte : Lin10) (st : VShp)
    (c : Comp pqAtomicOps pqPrfHmacIface [.unit] (.prod .unit intShadowStHTy)) : Bool :=
  let r := evalCompShp false mode B_byte B_mk0 B_dom0 B_byte B_byte L_list0 N_nat0 [.fixed] c
  r.1 && leShp (sndShp r.2) st

/-- Single-pass `.worst` + `checkRespShpB` arm checker (runs `evalCompShp` once per arm). -/
@[expose] def checkArmWorstRespM5B (st_in st_out : VShp) (B_resp : Lin10) (capResp : Nat)
    (argShp : VShp) {argT : Ty pqAtomicSig} {S : Setup}
    (c : Comp pqAtomicOps pqPrfHmacIface [argT, intShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R intShadowStHTy)) : Bool :=
  let r := evalCompShp false .worst B_byte0 B_mk0 B_dom0 B_ad_worst B_byte0 L_list0 N_nat0
    [argShp, st_in, qFullShp] c
  match r.2 with
  | .prod rShp sOut =>
      r.1 && leShp sOut st_out && shpFitsB B_resp L_list0 N_nat0 rShp && checkRespShpB capResp rShp
  | _ => false

@[expose] def checkArmShortM5B (st_in st_out : VShp) (B_resp : Lin10)
    (argShp : VShp) {argT : Ty pqAtomicSig} {S : Setup}
    (c : Comp pqAtomicOps pqPrfHmacIface [argT, intShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R intShadowStHTy)) : Bool :=
  let r := evalCompShp false .short B_byte0 B_mk0 B_dom0 B_ad_short B_byte0 L_list0 N_nat0
    [argShp, st_in, qFullShp] c
  match r.2 with
  | .prod rShp sOut =>
      r.1 && leShp sOut st_out && shpFitsB B_resp L_list0 N_nat0 rShp
  | _ => false

@[expose] def checkFinM5B (mode : AnsMode) (B_byte B_arg : Lin10) (st_in : VShp)
    (c : Comp pqAtomicOps pqPrfHmacIface [intShadowStHTy, .bool] .bool) : Bool :=
  (evalCompShp false mode B_byte B_mk0 B_dom0 B_byte B_arg L_list0 N_nat0 [st_in, .fixed] c).1

theorem checkInitM5B_canon {mode : AnsMode} (hmode : mode = .worst ∨ mode = .short)
    {B_byte : Lin10} {st : VShp}
    {c : Comp pqAtomicOps pqPrfHmacIface [.unit] (.prod .unit intShadowStHTy)}
    (hq : queriesInTightB c = true) (hok : checkInitM5B mode B_byte st c = true) :
    checkInitM5B mode B_byte st (canonPrfHmacC tightWidths c) = true := by
  have h1 : (evalCompShp false mode B_byte B_mk0 B_dom0 B_byte B_byte L_list0 N_nat0
      [.fixed] c).1 = true := by
    simp only [checkInitM5B, Bool.and_eq_true] at hok; exact hok.1
  have hEq := evalCompShp_canonPrfHmacC tightWidths hmode c false [.fixed]
    (queriesIn_of_queriesInTightB c hq) h1
  dsimp only [checkInitM5B] at hok ⊢
  rwa [hEq]

theorem checkFinM5B_canon {mode : AnsMode} (hmode : mode = .worst ∨ mode = .short)
    {B_byte B_arg : Lin10} {st_in : VShp}
    {c : Comp pqAtomicOps pqPrfHmacIface [intShadowStHTy, .bool] .bool}
    (hq : queriesInTightB c = true) (hok : checkFinM5B mode B_byte B_arg st_in c = true) :
    checkFinM5B mode B_byte B_arg st_in (canonPrfHmacC tightWidths c) = true := by
  have hEq := evalCompShp_canonPrfHmacC tightWidths hmode c false [st_in, .fixed]
    (queriesIn_of_queriesInTightB c hq) hok
  dsimp only [checkFinM5B] at hok ⊢
  rwa [hEq]

theorem checkArmWorstRespM5B_canon {st_in st_out : VShp} {B_resp : Lin10} {capResp : Nat}
    {argShp : VShp} {argT : Ty pqAtomicSig} {S : Setup}
    {c : Comp pqAtomicOps pqPrfHmacIface [argT, intShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R intShadowStHTy)}
    (hq : queriesInTightB c = true)
    (hok : checkArmWorstRespM5B st_in st_out B_resp capResp argShp c = true) :
    checkArmWorstRespM5B st_in st_out B_resp capResp argShp (canonPrfHmacC tightWidths c) = true := by
  have h1 : (evalCompShp false .worst B_byte0 B_mk0 B_dom0 B_ad_worst B_byte0 L_list0 N_nat0
      [argShp, st_in, qFullShp] c).1 = true := by
    dsimp only [checkArmWorstRespM5B] at hok
    split at hok
    · simp only [Bool.and_eq_true] at hok; exact hok.1.1.1
    · exact Bool.noConfusion hok
  have hEq := evalCompShp_canonPrfHmacC tightWidths (Or.inl rfl) c false [argShp, st_in, qFullShp]
    (queriesIn_of_queriesInTightB c hq) h1
  dsimp only [checkArmWorstRespM5B] at hok ⊢
  rwa [hEq]

theorem checkArmShortM5B_canon {st_in st_out : VShp} {B_resp : Lin10}
    {argShp : VShp} {argT : Ty pqAtomicSig} {S : Setup}
    {c : Comp pqAtomicOps pqPrfHmacIface [argT, intShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R intShadowStHTy)}
    (hq : queriesInTightB c = true)
    (hok : checkArmShortM5B st_in st_out B_resp argShp c = true) :
    checkArmShortM5B st_in st_out B_resp argShp (canonPrfHmacC tightWidths c) = true := by
  have h1 : (evalCompShp false .short B_byte0 B_mk0 B_dom0 B_ad_short B_byte0 L_list0 N_nat0
      [argShp, st_in, qFullShp] c).1 = true := by
    dsimp only [checkArmShortM5B] at hok
    split at hok
    · simp only [Bool.and_eq_true] at hok; exact hok.1.1
    · exact Bool.noConfusion hok
  have hEq := evalCompShp_canonPrfHmacC tightWidths (Or.inr rfl) c false [argShp, st_in, qFullShp]
    (queriesIn_of_queriesInTightB c hq) h1
  dsimp only [checkArmShortM5B] at hok ⊢
  rwa [hEq]

/-! ## §5. Kernel-Checked `queriesInTightB`, `init`, `finish`, and 12-Arm `.worst` + `respMax` -/

theorem m5IntInit_queriesInTightB (S : Setup) (b : QueryBudget) :
    queriesInTightB (prfHmacM5_1KeyKindProgH S b).init = true := by
  as_aux_lemma => kernel_rfl

theorem m5IntFinish_queriesInTightB (F : AuthKindFuels) :
    queriesInTightB (prfHmacM5FinishHC F) = true := by
  as_aux_lemma => kernel_rfl

theorem m5IntArms_queriesInTightB (S : Setup) (F : AuthKindFuels) :
    queriesInTightB (m5IntArm1 S F) = true ∧
    queriesInTightB (m5IntArm2 S F) = true ∧
    queriesInTightB (m5IntArm3 S F) = true ∧
    queriesInTightB (m5IntArm4 S F) = true ∧
    queriesInTightB (m5IntArm5 S F) = true ∧
    queriesInTightB (m5IntArm6 S F) = true ∧
    queriesInTightB (m5IntArm7 S F) = true ∧
    queriesInTightB (m5IntArm8 S F) = true ∧
    queriesInTightB (m5IntArm9 S F) = true ∧
    queriesInTightB (m5IntArm10 S F) = true ∧
    queriesInTightB (m5IntArm11 S) = true ∧
    queriesInTightB (m5IntArm12 S) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (as_aux_lemma => kernel_rfl)

theorem m5IntFinish_raw_tight_ok (F : AuthKindFuels) :
    checkFinM5B .worst B_pend_expr B_pend_arg intM5FpSt (prfHmacM5FinishHC F) = true := by
  as_aux_lemma => kernel_rfl

theorem m5IntFinish_tight_ok (F : AuthKindFuels) :
    checkFinM5B .worst B_pend_expr B_pend_arg intM5FpSt (prfHmacM5FinishHC F) = true ∧
    checkFinM5B .worst B_pend_expr B_pend_arg intM5FpSt
      (canonPrfHmacC tightWidths (prfHmacM5FinishHC F)) = true :=
  ⟨m5IntFinish_raw_tight_ok F,
    checkFinM5B_canon (Or.inl rfl) (m5IntFinish_queriesInTightB F) (m5IntFinish_raw_tight_ok F)⟩

private theorem m5IntArms_light_raw_worst_ok (S : Setup) (F : AuthKindFuels) :
    let s1 := shiftU0Shp intM5FpSt
    let s2 := shiftU1Shp intM5FpSt
    checkArmWorstRespM5B intM5FpSt s1 B_resp_off_worst 67108864 nat32Shp (m5IntArm1 S F) = true ∧
    checkArmWorstRespM5B intM5FpSt s1 B_resp_off_worst 67108864 nat32Shp (m5IntArm2 S F) = true ∧
    checkArmWorstRespM5B intM5FpSt s1 B_resp_off_worst 67108864 (.prod nat32Shp nat32Shp) (m5IntArm3 S F) = true ∧
    checkArmWorstRespM5B intM5FpSt s1 B_resp_off_worst 67108864 (.prod nat32Shp (.prod nat32Shp nat32Shp)) (m5IntArm4 S F) = true ∧
    checkArmWorstRespM5B intM5FpSt s2 B_resp_ro32 3000 (.bytes (Lin10.wireW 1)) (m5IntArm9 S F) = true ∧
    checkArmWorstRespM5B intM5FpSt s2 B_resp_ro32 3000 (.prod (.bytes (Lin10.wireW 1)) (.bytes (Lin10.wireW 1))) (m5IntArm10 S F) = true ∧
    checkArmWorstRespM5B intM5FpSt s1 B_resp_off_worst 67108864 .fixed (m5IntArm11 S) = true ∧
    checkArmWorstRespM5B intM5FpSt s1 B_resp_off_worst 67108864 (.bytes (Lin10.wireW 1)) (m5IntArm12 S) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (as_aux_lemma => kernel_rfl)

private theorem m5IntArm5_raw_worst_ok (S : Setup) (F : AuthKindFuels) :
    checkArmWorstRespM5B intM5FpSt (shiftU0Shp intM5FpSt) B_resp_on_worst 67108864
      qSendArgShp (m5IntArm5 S F) = true := by
  as_aux_lemma => kernel_rfl

private theorem m5IntArm6_raw_worst_ok (S : Setup) (F : AuthKindFuels) :
    checkArmWorstRespM5B intM5FpSt (shiftU0Shp intM5FpSt) B_resp_on_worst 67108864
      qSendArgShp (m5IntArm6 S F) = true := by
  as_aux_lemma => kernel_rfl

private theorem m5IntArm7_raw_worst_ok (S : Setup) (F : AuthKindFuels) :
    checkArmWorstRespM5B intM5FpSt (shiftU0Shp intM5FpSt) B_resp_on_worst 67108864
      qRecvArgShp (m5IntArm7 S F) = true := by
  as_aux_lemma => kernel_rfl

private theorem m5IntArm8_raw_worst_ok (S : Setup) (F : AuthKindFuels) :
    checkArmWorstRespM5B intM5FpSt (shiftU0Shp intM5FpSt) B_resp_on_worst 67108864
      qRecvArgShp (m5IntArm8 S F) = true := by
  as_aux_lemma => kernel_rfl

theorem m5IntArms_worst_ok (S : Setup) (F : AuthKindFuels) :
    let s1 := shiftU0Shp intM5FpSt
    let s2 := shiftU1Shp intM5FpSt
    checkArmWorstRespM5B intM5FpSt s1 B_resp_off_worst 67108864 nat32Shp (canonPrfHmacC tightWidths (m5IntArm1 S F)) = true ∧
    checkArmWorstRespM5B intM5FpSt s1 B_resp_off_worst 67108864 nat32Shp (canonPrfHmacC tightWidths (m5IntArm2 S F)) = true ∧
    checkArmWorstRespM5B intM5FpSt s1 B_resp_off_worst 67108864 (.prod nat32Shp nat32Shp) (canonPrfHmacC tightWidths (m5IntArm3 S F)) = true ∧
    checkArmWorstRespM5B intM5FpSt s1 B_resp_off_worst 67108864 (.prod nat32Shp (.prod nat32Shp nat32Shp)) (canonPrfHmacC tightWidths (m5IntArm4 S F)) = true ∧
    checkArmWorstRespM5B intM5FpSt s1 B_resp_on_worst 67108864 qSendArgShp (canonPrfHmacC tightWidths (m5IntArm5 S F)) = true ∧
    checkArmWorstRespM5B intM5FpSt s1 B_resp_on_worst 67108864 qSendArgShp (canonPrfHmacC tightWidths (m5IntArm6 S F)) = true ∧
    checkArmWorstRespM5B intM5FpSt s1 B_resp_on_worst 67108864 qRecvArgShp (canonPrfHmacC tightWidths (m5IntArm7 S F)) = true ∧
    checkArmWorstRespM5B intM5FpSt s1 B_resp_on_worst 67108864 qRecvArgShp (canonPrfHmacC tightWidths (m5IntArm8 S F)) = true ∧
    checkArmWorstRespM5B intM5FpSt s2 B_resp_ro32 3000 (.bytes (Lin10.wireW 1)) (canonPrfHmacC tightWidths (m5IntArm9 S F)) = true ∧
    checkArmWorstRespM5B intM5FpSt s2 B_resp_ro32 3000 (.prod (.bytes (Lin10.wireW 1)) (.bytes (Lin10.wireW 1))) (canonPrfHmacC tightWidths (m5IntArm10 S F)) = true ∧
    checkArmWorstRespM5B intM5FpSt s1 B_resp_off_worst 67108864 .fixed (canonPrfHmacC tightWidths (m5IntArm11 S)) = true ∧
    checkArmWorstRespM5B intM5FpSt s1 B_resp_off_worst 67108864 (.bytes (Lin10.wireW 1)) (canonPrfHmacC tightWidths (m5IntArm12 S)) = true := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12⟩ := m5IntArms_queriesInTightB S F
  obtain ⟨r1, r2, r3, r4, r9, r10, r11, r12⟩ := m5IntArms_light_raw_worst_ok S F
  exact ⟨checkArmWorstRespM5B_canon q1 r1, checkArmWorstRespM5B_canon q2 r2,
    checkArmWorstRespM5B_canon q3 r3, checkArmWorstRespM5B_canon q4 r4,
    checkArmWorstRespM5B_canon q5 (m5IntArm5_raw_worst_ok S F),
    checkArmWorstRespM5B_canon q6 (m5IntArm6_raw_worst_ok S F),
    checkArmWorstRespM5B_canon q7 (m5IntArm7_raw_worst_ok S F),
    checkArmWorstRespM5B_canon q8 (m5IntArm8_raw_worst_ok S F),
    checkArmWorstRespM5B_canon q9 r9, checkArmWorstRespM5B_canon q10 r10,
    checkArmWorstRespM5B_canon q11 r11, checkArmWorstRespM5B_canon q12 r12⟩

/-! ## §6. Shared 2-Kind State Invariant `IntM5Reach2` -/

@[expose] def intM5BaseParams (S : Setup) (b : QueryBudget) (q_cap c0 c1 : Nat) : EvalParams :=
  { u0 := c0, u1 := c1, N0 := intM5N0 S b,
    w1 := 0, w2 := 0, w3 := 0, w4 := 0,
    W0 := q_cap / 9, r0 := 0, r1 := 0 }

@[expose] def IntM5Reach2 (S : Setup) (b : QueryBudget) (q_cap c0 c1 : Nat)
    (s : intShadowStHTy.denote) : Prop :=
  VShpOK (intM5BaseParams S b q_cap c0 c1) intShadowStHTy s intM5FpSt

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntReach
