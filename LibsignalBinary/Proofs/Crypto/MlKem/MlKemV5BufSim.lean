/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
public import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridges
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesExt

/-!
# Tier-1 Symbolic NEON Block-Execution Engine for ML-KEM (`MlKemV5BufSim`)

Reusable symbolic stepper over ProofLib V5 Tier-1 `BufFuncMReaches` / `BufReaches`
(`arm64BufRawSem`, `Mem2RegPlan.empty` / `keptAllocaPlan`) for ML-KEM NEON basic blocks,
covering all 125 `MlKemV5SimdBridges` (46) + `MlKemV5SimdBridgesExt` (79) NEON raw IDs.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim

public section

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Entails emp ptsTo ptsToUninit)
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane8 lane16 lane32 lane64 pack16x8 pack4x32 dup8x16 dup4hLow)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (simdAdd8h simdSub8h simdMul8h simdMla8h simdMls8h simdSqdmulh8h simdSqdmulh4s simdSshr8h simdSshl8h simdUshl8h simdUshr8h simdSli4s simdSli2d simdCmeqZero8h simdCmltZero8h simdCmhs8h simdCmge8h simdRev64_8h simdTbl16b simdExt16b simdTrn1_8h simdTrn2_8h simdTrn1_4s simdTrn2_4s simdUzp1_8h simdUzp2_8h simdZip1_8h simdZip2_8h simdSmull4s simdSmlal4s simdUmull4s simdUminv8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (simdAddv4h simdAddv8h)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (simdAdd4s simdShl4s simdUshr4s simdRev64_4s simdUzp1_4s simdZip1_2d simdZip2_2d dup4x32 dup2x64 simdIns16 simdIns32 simdTbl2_16b simdAddhn4h simdAddhn2_8h simdUmlal4s simdFneg2d)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (simdAdd2d simdXtn4h simdShrn4h16)

/-! ## 1. ML-KEM Raw NEON Dispatcher (`evalMlKemRaw`, `evalMlKemRawExt`) -/

/-- Extended `Op.isaRaw` dispatcher for the 79 companion `MlKemV5SimdBridgesExt` NEON raw IDs,
    kept separate from `evalMlKemRaw` so base Encaps2 WHNF reduction stays fast, falling back
    to `arm64RawSimdEval` for all other deterministic SIMD/FP raw IDs. -/
@[expose] def evalMlKemRawExt (id : RawId) (ins : List Val) : Option (List Val) :=
  match id with
  | 0x0104 => match ins with | [.v128 v] => some [.int .w8 (v.truncate 8)] | _ => none
  | 0x0105 => match ins with | [.v128 v] => some [.int .w16 (v.truncate 16)] | _ => none
  | 0x0106 => match ins with | [.v128 v] => some [.int .w32 (v.truncate 32)] | _ => none
  | 0x0107 => match ins with | [.v128 v] => some [.int .w64 (v.truncate 64)] | _ => none
  | 0x0111 => match ins with | [.v128 vn] => some [.int .w64 (vn.truncate 64)] | _ => none
  | 0x0137 => match ins with | [.int .w64 v] => some [.v128 (dup2x64 v)] | _ => none
  | 0x0327 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdCmge8h vn vm)] | _ => none
  | 0x0370 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdAdd2d vn vm)] | _ => none
  | 0x0383 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (vn ^^^ vm)] | _ => none
  | 0x03a3 => match ins with | [.v128 vd, .v128 vn, .v128 vm] => some [.v128 (((vn ^^^ vm) &&& vd) ^^^ vm)] | _ => none
  | 0x03a7 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdCmhs8h vn vm)] | _ => none
  | 0x03b2 => match ins with | [.v128 vd, .v128 vn, .v128 vm] => some [.v128 (simdMls8h vd vn vm)] | _ => none
  | 0x03c3 => match ins with | [.v128 vd, .v128 vn, .v128 vm] => some [.v128 (vd ^^^ ((vd ^^^ vn) &&& vm))] | _ => none
  | 0x0432 => match ins with | [.v128 vn] => some [.v128 (simdXtn4h vn)] | _ => none
  | 0x0520 => match ins with | [.v128 vn] => some [.v128 (simdRev64_8h vn)] | _ => none
  | 0x05ef => match ins with | [.v128 vn] => some [.v128 (simdFneg2d vn)] | _ => none
  | 0x073b => match ins with | [.v128 vn] => some [.v128 ((simdAddv8h vn).zeroExtend 128)] | _ => none
  | 0x07ba => match ins with | [.v128 vn] => some [.v128 ((simdUminv8h vn).zeroExtend 128)] | _ => none
  | 0x0801 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (pack16x8 fun i => if h : i.val < 4 then lane8 vn ⟨2 * i.val, by omega⟩ else if h2 : i.val < 8 then lane8 vm ⟨2 * (i.val - 4), by omega⟩ else 0#8)] | _ => none
  | 0x080b => match ins with | [.v128 vn, .v128 vm] => some [.v128 (((simdZip1_8h vn vm).truncate 64).zeroExtend 128)] | _ => none
  | 0x0813 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (pack4x32 fun i => if i.val = 0 then lane32 vn 0 else if i.val = 1 then lane32 vm 0 else 0#32)] | _ => none
  | 0x0829 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdUzp1_8h vn vm)] | _ => none
  | 0x082b => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdZip1_8h vn vm)] | _ => none
  | 0x082d => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdUzp2_8h vn vm)] | _ => none
  | 0x082f => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdZip2_8h vn vm)] | _ => none
  | 0x088a => match ins with | [.v128 t0, .v128 t1, .v128 vm] => some [.v128 (simdTbl2_16b t0 t1 vm)] | _ => none
  | 0x08a9 => match ins with | [.v128 vn] => some [.v128 ((lane8 vn 4).zeroExtend 128)] | _ => none
  | 0x08aa => match ins with | [.v128 vn] => some [.v128 ((lane16 vn 2).zeroExtend 128)] | _ => none
  | 0x08b8 => match ins with | [.v128 vn] => some [.v128 ((lane64 vn 1).zeroExtend 128)] | _ => none
  | 0x08b9 => match ins with | [.v128 vn] => some [.v128 ((lane8 vn 12).zeroExtend 128)] | _ => none
  | 0x0914 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdAddhn4h vn vm)] | _ => none
  | 0x0958 => match ins with | [.v128 vd, .v128 vn, .v128 vm] => some [.v128 (simdUmlal4s vd vn vm)] | _ => none
  | 0x095c => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdUmull4s false vn vm)] | _ => none
  | 0x0994 => match ins with | [.v128 vd, .v128 vn, .v128 vm] => some [.v128 (simdAddhn2_8h vd vn vm)] | _ => none
  | 0x09dc => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdUmull4s true vn vm)] | _ => none
  | 0x1021 => match ins with | [.int .w64 xn] => some [.v128 (dup4hLow (xn.truncate 16))] | _ => none
  | 0x1041 => match ins with | [.int .w64 xn] => some [.v128 (pack4x32 fun i => if i.val < 2 then xn.truncate 32 else 0#32)] | _ => none
  | 0x1067 => match ins with | [.v128 vn] => some [.int .w64 ((lane16 vn 1).zeroExtend 64)] | _ => none
  | 0x10a7 => match ins with | [.v128 vn] => some [.int .w64 ((lane16 vn 2).zeroExtend 64)] | _ => none
  | 0x10e7 => match ins with | [.v128 vn] => some [.int .w64 ((lane16 vn 3).zeroExtend 64)] | _ => none
  | 0x1127 => match ins with | [.v128 vn] => some [.int .w64 ((lane16 vn 4).zeroExtend 64)] | _ => none
  | 0x1167 => match ins with | [.v128 vn] => some [.int .w64 ((lane16 vn 5).zeroExtend 64)] | _ => none
  | 0x11a7 => match ins with | [.v128 vn] => some [.int .w64 ((lane16 vn 6).zeroExtend 64)] | _ => none
  | 0x11e7 => match ins with | [.v128 vn] => some [.int .w64 ((lane16 vn 7).zeroExtend 64)] | _ => none
  | 0x1480 => match ins with | [.v128 vn] => some [.v128 (dup2x64 (lane64 vn 0))] | _ => none
  | 0x1580 => match ins with | [.v128 vn] => some [.v128 (dup2x64 (lane64 vn 1))] | _ => none
  | 0x1587 => match ins with | [.v128 vn] => some [.int .w64 (lane64 vn 1)] | _ => none
  | 0x4210 => match ins with | [.v128 vn] => some [.v128 (simdShrn4h16 vn)] | _ => none
  | 0x64aa => match ins with | [.v128 vn] => some [.v128 (simdShl4s vn 5)] | _ => none
  | 0x650a => match ins with | [.v128 vn] => some [.v128 (simdShl4s vn 8)] | _ => none
  | 0x654a => match ins with | [.v128 vn] => some [.v128 (simdShl4s vn 10)] | _ => none
  | 0x656a => match ins with | [.v128 vn] => some [.v128 (simdShl4s vn 11)] | _ => none
  | 0x660a => match ins with | [.v128 vn] => some [.v128 (simdShl4s vn 16)] | _ => none
  | 0x670a => match ins with | [.v128 vn] => some [.v128 (simdShl4s vn 24)] | _ => none
  | 0x7240 => match ins with | [.v128 vn] => some [.v128 (simdUshr8h vn 14)] | _ => none
  | 0x7280 => match ins with | [.v128 vn] => some [.v128 (simdUshr8h vn 12)] | _ => none
  | 0x72c0 => match ins with | [.v128 vn] => some [.v128 (simdUshr8h vn 10)] | _ => none
  | 0x7300 => match ins with | [.v128 vn] => some [.v128 (simdUshr8h vn 8)] | _ => none
  | 0x7340 => match ins with | [.v128 vn] => some [.v128 (simdUshr8h vn 6)] | _ => none
  | 0x7380 => match ins with | [.v128 vn] => some [.v128 (simdUshr8h vn 4)] | _ => none
  | 0x73c0 => match ins with | [.v128 vn] => some [.v128 (simdUshr8h vn 2)] | _ => none
  | 0x754a => match ins with | [.v128 vd, .v128 vn] => some [.v128 (simdSli4s vd vn 10)] | _ => none
  | 0x758a => match ins with | [.v128 vd, .v128 vn] => some [.v128 (simdSli4s vd vn 12)] | _ => none
  | 0x76a0 => match ins with | [.v128 vn] => some [.v128 (simdUshr4s vn 11)] | _ => none
  | 0x76c0 => match ins with | [.v128 vn] => some [.v128 (simdUshr4s vn 10)] | _ => none
  | 0x7740 => match ins with | [.v128 vn] => some [.v128 (simdUshr4s vn 6)] | _ => none
  | 0x7760 => match ins with | [.v128 vn] => some [.v128 (simdUshr4s vn 5)] | _ => none
  | 0x77e0 => match ins with | [.v128 vn] => some [.v128 (simdUshr4s vn 1)] | _ => none
  | 0x7a8a => match ins with | [.v128 vd, .v128 vn] => some [.v128 (simdSli2d vd vn 20)] | _ => none
  | 0x7b0a => match ins with | [.v128 vd, .v128 vn] => some [.v128 (simdSli2d vd vn 24)] | _ => none
  | 0xb11f => match ins with | [.v128 vd] => some [.v128 (vd &&& dup4x32 0xffffffe0#32)] | _ => none
  | 0xb7f8 => match ins with | [.v128 vd] => some [.v128 (vd &&& dup4x32 0x07ffffff#32)] | _ => none
  | 0xb7fc => match ins with | [.v128 vd] => some [.v128 (vd &&& dup4x32 0x03ffffff#32)] | _ => none
  | 0xb90c => match ins with | [.v128 vd] => some [.v128 (vd &&& dup8x16 0xfff3#16)] | _ => none
  | 0xb93c => match ins with | [.v128 vd] => some [.v128 (vd &&& dup8x16 0xffc3#16)] | _ => none
  | 0xb9fc => match ins with | [.v128 vd] => some [.v128 (vd &&& dup8x16 0xff03#16)] | _ => none
  | 0xbb0d => match ins with | [.v128 vd] => some [.v128 (vd &&& dup8x16 0xf2ff#16)] | _ => none
  | 0xbbf8 => match ins with | [.v128 vd] => some [.v128 (vd &&& dup8x16 0x07ff#16)] | _ => none
  | 0xbbfc => match ins with | [.v128 vd] => some [.v128 (vd &&& dup8x16 0x03ff#16)] | _ => none
  | _ =>
    match MlKemV5SimdBridgesWave4.evalMlKemRawWave4 id ins with
    | some outs => some outs
    | none => if Nat.ble 0x100 id && !Nat.beq id 0x118 then arm64RawSimdEval id ins else none

private theorem evalMlKemRawExt_eq_arm64RawSimdEval (id : RawId) (ins outs : List Val)
    (h : evalMlKemRawExt id ins = some outs) :
    0x100 ≤ id ∧ arm64RawSimdEval id ins = some outs := by
  unfold evalMlKemRawExt at h; split at h
  case h_80 =>
    cases hW : MlKemV5SimdBridgesWave4.evalMlKemRawWave4 id ins with
    | some outs' =>
      rw [hW] at h; cases h
      exact MlKemV5SimdBridgesWave4.evalMlKemRawWave4_eq_arm64RawSimdEval id ins outs hW
    | none =>
      rw [hW] at h
      by_cases hC : (Nat.ble 0x100 id && !Nat.beq id 0x118) = true
      · simp only [hC, ↓reduceIte] at h
        simp only [Bool.and_eq_true, Nat.ble_eq] at hC
        exact ⟨hC.1, h⟩
      · simp only [hC, Bool.false_eq_true, ↓reduceIte] at h; cases h
  all_goals ((split at h <;> cases h); refine ⟨by decide, ?_⟩)
  all_goals simp only [
    MlKemV5SimdBridgesExt.arm64RawSimdEval_v128ToScalar_w8, MlKemV5SimdBridgesExt.arm64RawSimdEval_v128ToScalar_w16, MlKemV5SimdBridgesExt.arm64RawSimdEval_v128ToScalar_w32, MlKemV5SimdBridgesExt.arm64RawSimdEval_v128ToScalar_w64,
    MlKemV5SimdBridgesExt.arm64RawSimdEval_fmovXFromD, MlKemV5SimdBridgesExt.arm64RawSimdEval_simdReplicate_2d, MlKemV5SimdBridgesExt.arm64RawSimdEval_cmge8h, MlKemV5SimdBridgesExt.arm64RawSimdEval_add2d,
    MlKemV5SimdBridgesExt.arm64RawSimdEval_eor16b, MlKemV5SimdBridgesExt.arm64RawSimdEval_bsl16b, MlKemV5SimdBridgesExt.arm64RawSimdEval_cmhs8h, MlKemV5SimdBridgesExt.arm64RawSimdEval_mls8h,
    MlKemV5SimdBridgesExt.arm64RawSimdEval_bit16b, MlKemV5SimdBridgesExt.arm64RawSimdEval_xtn4h, MlKemV5SimdBridgesExt.arm64RawSimdEval_rev64_8h, MlKemV5SimdBridgesExt.arm64RawSimdEval_fneg2d,
    MlKemV5SimdBridgesExt.arm64RawSimdEval_addv8h, MlKemV5SimdBridgesExt.arm64RawSimdEval_uminv8h, MlKemV5SimdBridgesExt.arm64RawSimdEval_uzp1_8b, MlKemV5SimdBridgesExt.arm64RawSimdEval_zip1_4h,
    MlKemV5SimdBridgesExt.arm64RawSimdEval_zip1_2s, MlKemV5SimdBridgesExt.arm64RawSimdEval_uzp1_8h, MlKemV5SimdBridgesExt.arm64RawSimdEval_zip1_8h, MlKemV5SimdBridgesExt.arm64RawSimdEval_uzp2_8h,
    MlKemV5SimdBridgesExt.arm64RawSimdEval_zip2_8h, MlKemV5SimdBridgesExt.arm64RawSimdEval_tbl2_16b, MlKemV5SimdBridgesExt.arm64RawSimdEval_dupScalar_b4, MlKemV5SimdBridgesExt.arm64RawSimdEval_dupScalar_h2,
    MlKemV5SimdBridgesExt.arm64RawSimdEval_dupScalar_d1, MlKemV5SimdBridgesExt.arm64RawSimdEval_dupScalar_b12, MlKemV5SimdBridgesExt.arm64RawSimdEval_addhn4h, MlKemV5SimdBridgesExt.arm64RawSimdEval_umlal4s,
    MlKemV5SimdBridgesExt.arm64RawSimdEval_umull4s, MlKemV5SimdBridgesExt.arm64RawSimdEval_addhn2_8h, MlKemV5SimdBridgesExt.arm64RawSimdEval_umull2_4s, MlKemV5SimdBridgesExt.arm64RawSimdEval_dup4h,
    MlKemV5SimdBridgesExt.arm64RawSimdEval_dup2s, MlKemV5SimdBridgesExt.arm64RawSimdEval_umov16_1, MlKemV5SimdBridgesExt.arm64RawSimdEval_umov16_2, MlKemV5SimdBridgesExt.arm64RawSimdEval_umov16_3,
    MlKemV5SimdBridgesExt.arm64RawSimdEval_umov16_4, MlKemV5SimdBridgesExt.arm64RawSimdEval_umov16_5, MlKemV5SimdBridgesExt.arm64RawSimdEval_umov16_6, MlKemV5SimdBridgesExt.arm64RawSimdEval_umov16_7,
    MlKemV5SimdBridgesExt.arm64RawSimdEval_dup2d_0, MlKemV5SimdBridgesExt.arm64RawSimdEval_dup2d_1, MlKemV5SimdBridgesExt.arm64RawSimdEval_umov64_1, MlKemV5SimdBridgesExt.arm64RawSimdEval_shrn4h_16,
    MlKemV5SimdBridgesExt.arm64RawSimdEval_shl4s_5, MlKemV5SimdBridgesExt.arm64RawSimdEval_shl4s_8, MlKemV5SimdBridgesExt.arm64RawSimdEval_shl4s_10, MlKemV5SimdBridgesExt.arm64RawSimdEval_shl4s_11,
    MlKemV5SimdBridgesExt.arm64RawSimdEval_shl4s_16, MlKemV5SimdBridgesExt.arm64RawSimdEval_shl4s_24, MlKemV5SimdBridgesExt.arm64RawSimdEval_ushr8h_14, MlKemV5SimdBridgesExt.arm64RawSimdEval_ushr8h_12,
    MlKemV5SimdBridgesExt.arm64RawSimdEval_ushr8h_10, MlKemV5SimdBridgesExt.arm64RawSimdEval_ushr8h_8, MlKemV5SimdBridgesExt.arm64RawSimdEval_ushr8h_6, MlKemV5SimdBridgesExt.arm64RawSimdEval_ushr8h_4,
    MlKemV5SimdBridgesExt.arm64RawSimdEval_ushr8h_2, MlKemV5SimdBridgesExt.arm64RawSimdEval_sli4s_10, MlKemV5SimdBridgesExt.arm64RawSimdEval_sli4s_12, MlKemV5SimdBridgesExt.arm64RawSimdEval_ushr4s_11,
    MlKemV5SimdBridgesExt.arm64RawSimdEval_ushr4s_10, MlKemV5SimdBridgesExt.arm64RawSimdEval_ushr4s_6, MlKemV5SimdBridgesExt.arm64RawSimdEval_ushr4s_5, MlKemV5SimdBridgesExt.arm64RawSimdEval_ushr4s_1,
    MlKemV5SimdBridgesExt.arm64RawSimdEval_sli2d_20, MlKemV5SimdBridgesExt.arm64RawSimdEval_sli2d_24, MlKemV5SimdBridgesExt.arm64RawSimdEval_bic4s_0x1f, MlKemV5SimdBridgesExt.arm64RawSimdEval_bic4s_0xf8_lsl24,
    MlKemV5SimdBridgesExt.arm64RawSimdEval_bic4s_0xfc_lsl24, MlKemV5SimdBridgesExt.arm64RawSimdEval_bic8h_0x0c, MlKemV5SimdBridgesExt.arm64RawSimdEval_bic8h_0x3c, MlKemV5SimdBridgesExt.arm64RawSimdEval_bic8h_0xfc,
    MlKemV5SimdBridgesExt.arm64RawSimdEval_bic8h_0x0d_lsl8, MlKemV5SimdBridgesExt.arm64RawSimdEval_bic8h_0xf8_lsl8, MlKemV5SimdBridgesExt.arm64RawSimdEval_bic8h_0xfc_lsl8]

/-- Pure ML-KEM `Op.isaRaw` dispatcher mapping the 46 base `MlKemV5SimdBridges` NEON raw IDs
    directly to `Poly.{SimdOps,Lane16,Serialize.Common}` / `Ntt768SimdBase` operators, delegating
    the 79 companion `MlKemV5SimdBridgesExt` IDs and fallback to `evalMlKemRawExt`. -/
@[expose] def evalMlKemRaw (id : RawId) (ins : List Val) : Option (List Val) :=
  match id with
  | 0x0102 => match ins with | [.int .w32 v] => some [.v128 (v.zeroExtend 128)] | _ => none
  | 0x0103 => match ins with | [.int .w64 v] => some [.v128 (v.zeroExtend 128)] | _ => none
  | 0x0110 => match ins with | [.v128 vn] => some [.int .w64 ((vn.truncate 32).zeroExtend 64)] | _ => none
  | 0x0113 => match ins with | [.int .w64 xn] => some [.v128 ((xn.truncate 32).zeroExtend 128)] | _ => none
  | 0x0303 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (vn &&& vm)] | _ => none
  | 0x0323 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (vn &&& ~~~vm)] | _ => none
  | 0x0328 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdSshl8h vn vm)] | _ => none
  | 0x0330 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdAdd8h vn vm)] | _ => none
  | 0x0332 => match ins with | [.v128 vd, .v128 vn, .v128 vm] => some [.v128 (simdMla8h vd vn vm)] | _ => none
  | 0x0333 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdMul8h vn vm)] | _ => none
  | 0x0336 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdSqdmulh8h vn vm)] | _ => none
  | 0x0343 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (vn ||| vm)] | _ => none
  | 0x0350 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdAdd4s vn vm)] | _ => none
  | 0x0356 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdSqdmulh4s vn vm)] | _ => none
  | 0x03a8 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdUshl8h vn vm)] | _ => none
  | 0x03b0 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdSub8h vn vm)] | _ => none
  | 0x0529 => match ins with | [.v128 vn] => some [.v128 (simdCmeqZero8h vn)] | _ => none
  | 0x052a => match ins with | [.v128 vn] => some [.v128 (simdCmltZero8h vn)] | _ => none
  | 0x0540 => match ins with | [.v128 vn] => some [.v128 (simdRev64_4s vn)] | _ => none
  | 0x063b => match ins with | [.v128 vn] => some [.v128 ((simdAddv4h vn).zeroExtend 128)] | _ => none
  | 0x082a => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdTrn1_8h vn vm)] | _ => none
  | 0x082e => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdTrn2_8h vn vm)] | _ => none
  | 0x0831 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdUzp1_4s vn vm)] | _ => none
  | 0x0832 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdTrn1_4s vn vm)] | _ => none
  | 0x0836 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdTrn2_4s vn vm)] | _ => none
  | 0x083b => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdZip1_2d vn vm)] | _ => none
  | 0x083f => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdZip2_2d vn vm)] | _ => none
  | 0x0858 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdExt16b vn vm 8)] | _ => none
  | 0x0888 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdTbl16b vn vm)] | _ => none
  | 0x0918 => match ins with | [.v128 vd, .v128 vn, .v128 vm] => some [.v128 (simdSmlal4s false vd vn vm)] | _ => none
  | 0x091c => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdSmull4s false vn vm)] | _ => none
  | 0x0998 => match ins with | [.v128 vd, .v128 vn, .v128 vm] => some [.v128 (simdSmlal4s true vd vn vm)] | _ => none
  | 0x099c => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdSmull4s true vn vm)] | _ => none
  | 0x0a22 => match ins with | [.v128 vt, .int .w32 v] => some [.v128 (simdIns32 vt 2 v)] | _ => none
  | 0x1421 => match ins with | [.int .w64 xn] => some [.v128 (dup8x16 (xn.truncate 16))] | _ => none
  | 0x1441 => match ins with | [.int .w64 xn] => some [.v128 (dup4x32 (xn.truncate 32))] | _ => none
  | 0x1463 => match ins with | [.v128 vd, .int .w64 xn] => some [.v128 (simdIns16 vd 1 (xn.truncate 16))] | _ => none
  | 0x14a3 => match ins with | [.v128 vd, .int .w64 xn] => some [.v128 (simdIns16 vd 2 (xn.truncate 16))] | _ => none
  | 0x14e3 => match ins with | [.v128 vd, .int .w64 xn] => some [.v128 (simdIns16 vd 3 (xn.truncate 16))] | _ => none
  | 0x62a0 => match ins with | [.v128 vn] => some [.v128 (simdSshr8h vn 11)] | _ => none
  | 0x63e0 => match ins with | [.v128 vn] => some [.v128 (simdSshr8h vn 1)] | _ => none
  | 0x648a => match ins with | [.v128 vn] => some [.v128 (simdShl4s vn 4)] | _ => none
  | 0x7680 => match ins with | [.v128 vn] => some [.v128 (simdUshr4s vn 12)] | _ => none
  | 0x7780 => match ins with | [.v128 vn] => some [.v128 (simdUshr4s vn 4)] | _ => none
  | 0xb10f => match ins with | [.v128 vd] => some [.v128 (vd &&& dup4x32 0xfffffff0#32)] | _ => none
  | 0xbbf0 => match ins with | [.v128 vd] => some [.v128 (vd &&& dup8x16 0x0fff#16)] | _ => none
  | _ => evalMlKemRawExt id ins

private theorem evalMlKemRaw_eq_arm64RawSimdEval (id : RawId) (ins outs : List Val)
    (h : evalMlKemRaw id ins = some outs) :
    0x100 ≤ id ∧ arm64RawSimdEval id ins = some outs := by
  unfold evalMlKemRaw at h; split at h
  case h_47 => exact evalMlKemRawExt_eq_arm64RawSimdEval id ins outs h
  all_goals ((split at h <;> cases h); refine ⟨by decide, ?_⟩)
  all_goals simp only [
    MlKemV5SimdBridges.arm64RawSimdEval_scalarToV128_w32, MlKemV5SimdBridges.arm64RawSimdEval_scalarToV128_w64, MlKemV5SimdBridges.arm64RawSimdEval_fmovWFromS, MlKemV5SimdBridges.arm64RawSimdEval_fmovSFromW,
    MlKemV5SimdBridges.arm64RawSimdEval_and16b, MlKemV5SimdBridges.arm64RawSimdEval_bic16b, MlKemV5SimdBridges.arm64RawSimdEval_sshl8h, MlKemV5SimdBridges.arm64RawSimdEval_add8h,
    MlKemV5SimdBridges.arm64RawSimdEval_mla8h, MlKemV5SimdBridges.arm64RawSimdEval_mul8h, MlKemV5SimdBridges.arm64RawSimdEval_sqdmulh8h, MlKemV5SimdBridges.arm64RawSimdEval_orr16b,
    MlKemV5SimdBridges.arm64RawSimdEval_add4s, MlKemV5SimdBridges.arm64RawSimdEval_sqdmulh4s, MlKemV5SimdBridges.arm64RawSimdEval_ushl8h, MlKemV5SimdBridges.arm64RawSimdEval_sub8h,
    MlKemV5SimdBridges.arm64RawSimdEval_cmeqZero8h, MlKemV5SimdBridges.arm64RawSimdEval_cmltZero8h, MlKemV5SimdBridges.arm64RawSimdEval_rev64_4s, MlKemV5SimdBridges.arm64RawSimdEval_addv4h,
    MlKemV5SimdBridges.arm64RawSimdEval_trn1_8h, MlKemV5SimdBridges.arm64RawSimdEval_trn2_8h, MlKemV5SimdBridges.arm64RawSimdEval_uzp1_4s, MlKemV5SimdBridges.arm64RawSimdEval_trn1_4s,
    MlKemV5SimdBridges.arm64RawSimdEval_trn2_4s, MlKemV5SimdBridges.arm64RawSimdEval_zip1_2d, MlKemV5SimdBridges.arm64RawSimdEval_zip2_2d, MlKemV5SimdBridges.arm64RawSimdEval_ext16b_8,
    MlKemV5SimdBridges.arm64RawSimdEval_tbl16b, MlKemV5SimdBridges.arm64RawSimdEval_smlal4s, MlKemV5SimdBridges.arm64RawSimdEval_smull4s, MlKemV5SimdBridges.arm64RawSimdEval_smlal2_4s,
    MlKemV5SimdBridges.arm64RawSimdEval_smull2_4s, MlKemV5SimdBridges.arm64RawSimdEval_ins32_2, MlKemV5SimdBridges.arm64RawSimdEval_dup8h, MlKemV5SimdBridges.arm64RawSimdEval_dup4s,
    MlKemV5SimdBridges.arm64RawSimdEval_ins16_1, MlKemV5SimdBridges.arm64RawSimdEval_ins16_2, MlKemV5SimdBridges.arm64RawSimdEval_ins16_3, MlKemV5SimdBridges.arm64RawSimdEval_sshr8h_11,
    MlKemV5SimdBridges.arm64RawSimdEval_sshr8h_1, MlKemV5SimdBridges.arm64RawSimdEval_shl4s_4, MlKemV5SimdBridges.arm64RawSimdEval_ushr4s_12, MlKemV5SimdBridges.arm64RawSimdEval_ushr4s_4,
    MlKemV5SimdBridges.arm64RawSimdEval_bic4s_0xf, MlKemV5SimdBridges.arm64RawSimdEval_bic8h_0xf0_lsl8]

private theorem arm64RawSimdTable_isSome_of_eval {id : RawId} {ins outs : List Val}
    (h : arm64RawSimdEval id ins = some outs) :
    ∃ eff timing retTys, arm64RawSimdTable id = some (eff, timing, retTys) := by
  unfold arm64RawSimdEval at h; unfold arm64RawSimdTable
  cases hk : SimdRawKey.ofRawId? id with
  | none => rw [hk] at h; cases h
  | some k =>
      rw [hk] at h; cases k
      all_goals try exact ⟨_, _, _, rfl⟩
      all_goals try cases h
      all_goals
        dsimp only at h ⊢
        split at h <;> (first | (rename_i hv; simp only [hv, ↓reduceIte]; exact ⟨_, _, _, rfl⟩) | cases h)

/-- Master soundness theorem for `evalMlKemRaw`: every successful dispatch is defined in
    `arm64RawTable` and uniquely determines `arm64RawRel` outputs. -/
theorem evalMlKemRaw_sound (id : RawId) (ins outs : List Val)
    (h : evalMlKemRaw id ins = some outs) :
    ∃ eff timing retTys,
      arm64RawTable id = some (eff, timing, retTys) ∧
      ∀ c outs', arm64RawRel c id ins outs' → outs' = outs := by
  have ⟨hGe, hEv⟩ := evalMlKemRaw_eq_arm64RawSimdEval id ins outs h
  have ⟨eff, timing, retTys, hTab⟩ := arm64RawSimdTable_isSome_of_eval hEv
  exact ⟨eff, timing, retTys, arm64RawTable_of_ge_0x100 hGe ▸ hTab,
    fun c outs' hRel => arm64RawRel_simd_eq_of_eval c hGe hRel hEv⟩

/-! ## 2. Pointer-Aware & 16-Byte-Cached Symbolic Buffer State -/

inductive SymVal where
  | val (v : Val)
  | ptr (bufIdx : Nat) (off : Nat)
  | ptrPage (bufIdx : Nat) (off : Nat)
  | ptrPageOff (bufIdx : Nat) (off : Nat)

@[expose] def SymVal.eval (bases : Nat → BitVec 64) : SymVal → Val
  | .val v => v
  | .ptr i 0 => .int .w64 (bases i)
  | .ptr i off => .int .w64 (bases i + BitVec.ofNat 64 off)
  | .ptrPage i off => .int .w64 ((bases i + BitVec.ofNat 64 off) &&& 18446744073709547520#64)
  | .ptrPageOff i off => .int .w64 ((bases i + BitVec.ofNat 64 off) &&& 4095#64)

private theorem SymVal.eval_ptr (bases : Nat → BitVec 64) (i off : Nat) :
    (SymVal.ptr i off).eval bases = .int .w64 (bases i + BitVec.ofNat 64 off) := by
  cases off with | zero => simp [SymVal.eval] | succ _ => rfl

@[expose] def lookupNat {α : Type} : List (Nat × α) → Nat → Option α
  | [], _ => none
  | (k, v) :: rest, key => if Nat.beq k key then some v else lookupNat rest key

@[expose] def disjointRange (a la b lb : Nat) : Bool := Nat.ble (a + la) b || Nat.ble (b + lb) a
@[expose] def isDfracFull : AtomSep.Dfrac → Bool | .full => true | _ => false

/-- Abstract 16-byte / 8-byte cached view of an initialized buffer `BufCell.init base dq bs`. -/
structure SymBuf where
  base : BitVec 64
  len : Nat
  dq : AtomSep.Dfrac := .full
  constBytes : Option (List (BitVec 8)) := none
  chunk16 : Option (Nat → BitVec 128) := none
  cache16 : List (Nat × BitVec 128) := []
  cache8 : List (Nat × BitVec 64) := []

@[expose] def symBases (sbufs : List SymBuf) (i : Nat) : BitVec 64 :=
  match sbufs[i]? with | some sb => sb.base | none => 0#64

theorem symBases_agree (sbufs : List SymBuf) :
    ∀ i sb, sbufs[i]? = some sb → sb.base = symBases sbufs i := fun i sb h => by simp [symBases, h]

/-- Invariant tying a symbolic buffer view `sb` to a concrete `BufCell`. -/
@[expose] def SymBuf.Matches (sb : SymBuf) (cell : BufCell) : Prop :=
  ∃ bs : List (BitVec 8),
    cell = .init sb.base sb.dq bs ∧ bs.length = sb.len ∧ sb.len ≤ 2 ^ 64 ∧
    (∀ cb, sb.constBytes = some cb → bs = cb) ∧
    (∀ off v, lookupNat sb.cache16 off = some v →
      off % 16 = 0 ∧ off + 16 ≤ sb.len ∧ (bs.drop off).take 16 = Val.encodeLE .w128 (.v128 v)) ∧
    (∀ off v, lookupNat sb.cache8 off = some v →
      off % 8 = 0 ∧ off + 8 ≤ sb.len ∧ (bs.drop off).take 8 = Val.encodeLE .w64 (.int .w64 v)) ∧
    (∀ f k, sb.chunk16 = some f → lookupNat sb.cache16 (16 * k) = none →
      16 * k + 16 ≤ sb.len → (bs.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (f k)))

/-- Exact pointwise matching of symbolic buffers `sbufs` against `BufMem` `m`. -/
@[expose] def SymBufsMatch (sbufs : List SymBuf) (m : BufMem) : Prop :=
  m.length = sbufs.length ∧
  ∀ (i : Nat) (sb : SymBuf), sbufs[i]? = some sb → ∃ c, m[i]? = some c ∧ sb.Matches c

theorem symBufsMatch_nil : SymBufsMatch [] [] := ⟨rfl, fun _ _ h => nomatch h⟩

theorem symBufsMatch_cons {sb : SymBuf} {sbufs : List SymBuf} {c : BufCell} {m : BufMem}
    (hHead : sb.Matches c) (hTail : SymBufsMatch sbufs m) : SymBufsMatch (sb :: sbufs) (c :: m) :=
  ⟨by simp [hTail.1], fun i sb' h => by cases i with
    | zero => simp at h; subst h; exact ⟨c, rfl, hHead⟩
    | succ n => exact hTail.2 n sb' h⟩

theorem symBufsMatch_nil_elim {m : BufMem} (h : SymBufsMatch [] m) : m = [] :=
  List.eq_nil_of_length_eq_zero h.1

theorem symBufsMatch_cons_elim {sb : SymBuf} {sbufs : List SymBuf} {m : BufMem}
    (h : SymBufsMatch (sb :: sbufs) m) :
    ∃ c rest, m = c :: rest ∧ sb.Matches c ∧ SymBufsMatch sbufs rest := by
  cases m with
  | nil => cases h.1
  | cons c rest =>
      have ⟨c0, h0, hM0⟩ := h.2 0 sb rfl; cases h0
      exact ⟨c, rest, rfl, hM0, Nat.succ.inj h.1, fun i sb' hi => h.2 (i + 1) sb' hi⟩

theorem SymBuf.Matches.init_constBytes {base : BitVec 64} {dq : AtomSep.Dfrac}
    {bs : List (BitVec 8)} (hB : bs.length ≤ 2 ^ 64) :
    SymBuf.Matches { base := base, len := bs.length, dq := dq, constBytes := some bs } (.init base dq bs) :=
  ⟨bs, rfl, rfl, hB, fun _ h => (by cases h; rfl), fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩

theorem SymBuf.Matches.init_chunk16 {base : BitVec 64} {dq : AtomSep.Dfrac}
    {bs : List (BitVec 8)} {f : Nat → BitVec 128} (hB : bs.length ≤ 2 ^ 64)
    (hC : ∀ k, 16 * k + 16 ≤ bs.length → (bs.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (f k))) :
    SymBuf.Matches { base := base, len := bs.length, dq := dq, constBytes := some bs, chunk16 := some f } (.init base dq bs) :=
  ⟨bs, rfl, rfl, hB, fun _ h => (by cases h; rfl), fun _ _ h => (by cases h), fun _ _ h => (by cases h),
    fun _ k h _ hLt => (by cases h; exact hC k hLt)⟩

theorem SymBuf.Matches.init_scratch {base : BitVec 64} {bs : List (BitVec 8)} (hB : bs.length ≤ 2 ^ 64) :
    SymBuf.Matches { base := base, len := bs.length } (.init base .full bs) :=
  ⟨bs, rfl, rfl, hB, fun _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩

theorem SymBuf.Matches.get_constBytes {sb : SymBuf} {base : BitVec 64} {dq : AtomSep.Dfrac}
    {bs cb : List (BitVec 8)} (hM : sb.Matches (.init base dq bs)) (hCb : sb.constBytes = some cb) : bs = cb := by
  rcases hM with ⟨_, hEq, _, _, hConst, _⟩; cases hEq; exact hConst cb hCb

theorem SymBuf.Matches.get_cache16 {sb : SymBuf} {base : BitVec 64} {dq : AtomSep.Dfrac}
    {bs : List (BitVec 8)} {off : Nat} {v : BitVec 128}
    (hM : sb.Matches (.init base dq bs)) (hLk : lookupNat sb.cache16 off = some v) :
    off % 16 = 0 ∧ off + 16 ≤ bs.length ∧ (bs.drop off).take 16 = Val.encodeLE .w128 (.v128 v) := by
  rcases hM with ⟨_, hEq, hLen, _, _, hC16, _⟩; cases hEq; rw [hLen]; exact hC16 off v hLk

theorem SymBuf.Matches.get_cache8 {sb : SymBuf} {base : BitVec 64} {dq : AtomSep.Dfrac}
    {bs : List (BitVec 8)} {off : Nat} {v : BitVec 64}
    (hM : sb.Matches (.init base dq bs)) (hLk : lookupNat sb.cache8 off = some v) :
    off % 8 = 0 ∧ off + 8 ≤ bs.length ∧ (bs.drop off).take 8 = Val.encodeLE .w64 (.int .w64 v) := by
  rcases hM with ⟨_, hEq, hLen, _, _, _, hC8, _⟩; cases hEq; rw [hLen]; exact hC8 off v hLk

theorem SymBuf.Matches.get_chunk16 {sb : SymBuf} {base : BitVec 64} {dq : AtomSep.Dfrac}
    {bs : List (BitVec 8)} {f : Nat → BitVec 128} {k : Nat}
    (hM : sb.Matches (.init base dq bs)) (hCh : sb.chunk16 = some f)
    (hMiss : lookupNat sb.cache16 (16 * k) = none) (hLt : 16 * k + 16 ≤ sb.len) :
    (bs.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (f k)) := by
  rcases hM with ⟨_, hEq, _, _, _, _, _, hChunk⟩; cases hEq; exact hChunk f k hCh hMiss hLt

/-! ## 3. Symbolic Op & Block Stepper (`stepMlKemOp`, `stepMlKemOps`) -/

@[expose] def symEnvGet (senv : List SymVal) (v : VarId) : SymVal := senv.getD v (.val (.int .w64 0#64))

@[expose] def extractVals : List SymVal → Option (List Val)
  | [] => some [] | .val v :: rest => (extractVals rest).map (v :: ·) | _ :: _ => none

@[expose] def addPtrInt : SymVal → Int → Option SymVal
  | .ptr i off, .ofNat n => some (.ptr i (off + n))
  | .ptr i off, .negSucc n => if Nat.ble (n + 1) off then some (.ptr i (off - (n + 1))) else none
  | .val (.int .w64 a), delta => some (.val (.int .w64 (a + BitVec.ofInt 64 delta)))
  | _, _ => none

@[expose] def addPtrU64 (i off : Nat) (k : BitVec 64) : SymVal :=
  if Nat.ble 0x8000000000000000 k.toNat then
    let neg := 0x10000000000000000 - k.toNat
    if Nat.ble neg off then .ptr i (off - neg) else .ptr i (off + k.toNat)
  else .ptr i (off + k.toNat)

/-- Symbolic load: `cache16` → `chunk16` → `constBytes` (`.w128`), `cache8` → `constBytes` (`.w64`). -/
@[expose] def symBufLoad (sb : SymBuf) (w : MemW) (off : Nat) : Option Val :=
  if Nat.ble (off + w.bytes) sb.len then
    let fromConst := sb.constBytes.map fun cb => Val.decodeLE w ((cb.drop off).take w.bytes)
    match w with
    | .w128 =>
        if Nat.beq (off % 16) 0 then
          match lookupNat sb.cache16 off with
          | some v => some (.v128 v)
          | none => match sb.chunk16 with | some f => some (.v128 (f (off / 16))) | none => fromConst
        else fromConst
    | .w64 =>
        if Nat.beq (off % 8) 0 then
          match lookupNat sb.cache8 off with | some v => some (.int .w64 v) | none => fromConst
        else fromConst
    | .w8 | .w16 | .w32 => fromConst
  else none

/-- Symbolic store preserving untouched `chunk16` slots across aligned 16-byte writes. -/
@[expose] def symBufStore (sb : SymBuf) (w : MemW) (off : Nat) (sval : SymVal) : Option SymBuf :=
  if isDfracFull sb.dq && Nat.ble (off + w.bytes) sb.len then
    let f16 := sb.cache16.filter (fun p => disjointRange p.1 16 off w.bytes)
    let f8 := sb.cache8.filter (fun p => disjointRange p.1 8 off w.bytes)
    let fallback := { sb with constBytes := none, chunk16 := none, cache16 := f16, cache8 := f8 }
    match w, sval with
    | .w128, .val (.v128 v) =>
        if Nat.beq (off % 16) 0 then
          some { sb with constBytes := none, cache16 := (off, v) :: sb.cache16.filter (fun p => !Nat.beq p.1 off), cache8 := f8 }
        else some fallback
    | .w64, .val (.int .w64 v) =>
        if Nat.beq (off % 8) 0 then
          some { sb with constBytes := none, chunk16 := none, cache16 := f16,
                         cache8 := (off, v) :: sb.cache8.filter (fun p => !Nat.beq p.1 off) }
        else some fallback
    | _, _ => some fallback
  else none

/-- Symbolic evaluation of a single `CorePureOp` (pointer-aware for add/sub/eq/ne). -/
@[expose] def stepMlKemPure
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (p : CorePureOp) (sargs : List SymVal) : Option SymVal :=
  let evalVals := (extractVals sargs).map fun vals => .val (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 p vals)
  match p with
  | .symAddr s addend => (symMap s).bind (fun sv => addPtrInt sv addend)
  | .allocaAddr slot off => (allocaMap slot).bind (fun sv => addPtrInt sv off)
  | .tlsBase => none
  | .bin .add .w64 => match sargs with
      | [.ptr i off, .val (.int .w64 k)] | [.val (.int .w64 k), .ptr i off] => some (addPtrU64 i off k)
      | [.ptrPage i o1, .ptrPageOff j o2] | [.ptrPageOff j o2, .ptrPage i o1] =>
          if Nat.beq i j && Nat.beq o1 o2 then some (.ptr i o1) else none
      | _ => evalVals
  | .bin .and .w64 => match sargs with
      | [.ptr i off, .val (.int .w64 k)] | [.val (.int .w64 k), .ptr i off] =>
          if k == 18446744073709547520#64 then some (.ptrPage i off)
          else if k == 4095#64 then some (.ptrPageOff i off)
          else none
      | _ => evalVals
  | .bin .sub .w64 => match sargs with
      | [.ptr i off, .val (.int .w64 k)] => if Nat.ble k.toNat off then some (.ptr i (off - k.toNat)) else none
      | [.ptr i o1, .ptr j o2] => if Nat.beq i j then some (.val (.int .w64 (BitVec.ofNat 64 o1 - BitVec.ofNat 64 o2))) else none
      | _ => evalVals
  | .cmp .eq .w64 => match sargs with
      | [.ptr i o1, .ptr j o2] => if Nat.beq i j then some (.val (.bool (BitVec.ofNat 64 o1 == BitVec.ofNat 64 o2))) else none
      | _ => evalVals
  | .cmp .ne .w64 => match sargs with
      | [.ptr i o1, .ptr j o2] => if Nat.beq i j then some (.val (.bool (BitVec.ofNat 64 o1 != BitVec.ofNat 64 o2))) else none
      | _ => evalVals
  | _ => evalVals

/-- Step a single V4 `Op` symbolically over `(senv, sbufs)`. -/
@[expose] def stepMlKemOp
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (op : Op) (senv : List SymVal) (sbufs : List SymBuf) : Option (List SymVal × List SymBuf) :=
  match op with
  | .pure p argVars => (stepMlKemPure symMap allocaMap p (argVars.map (symEnvGet senv))).map fun sv => (sv :: senv, sbufs)
  | .assert condVar => match symEnvGet senv condVar with | .val (.bool true) => some (senv, sbufs) | _ => none
  | .isaRaw id argVars =>
      (extractVals (argVars.map (symEnvGet senv))).bind fun vals =>
        (evalMlKemRaw id vals).map fun outs => (outs.reverse.map .val ++ senv, sbufs)
  | .load w addrVar => match symEnvGet senv addrVar with
      | .ptr i off => (sbufs[i]?).bind fun sb => (symBufLoad sb w off).map fun v => (.val v :: senv, sbufs) | _ => none
  | .store w addrVar valVar => match symEnvGet senv addrVar with
      | .ptr i off => (sbufs[i]?).bind fun sb => (symBufStore sb w off (symEnvGet senv valVar)).map fun sb' => (senv, sbufs.set i sb')
      | _ => none
  | _ => none

/-- Step a list of V4 `Op`s symbolically over `(senv, sbufs)`. -/
@[expose] def stepMlKemOps (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal) :
    List Op → List SymVal → List SymBuf → Option (List SymVal × List SymBuf)
  | [], senv, sbufs => some (senv, sbufs)
  | op :: rest, senv, sbufs => (stepMlKemOp symMap allocaMap op senv sbufs).bind fun (senv', sbufs') =>
      stepMlKemOps symMap allocaMap rest senv' sbufs'

/-- CPS-strict forcing helpers avoiding `2^k` WHNF record-update blowup in `stepMlKemOpsFast`. -/
@[expose] def strictList {α β : Type} : List α → (List α → β) → β | [], k => k [] | x :: xs, k => strictList xs fun xs' => k (x :: xs')
@[expose] def strictSymBuf {β : Type} (sb : SymBuf) (k : SymBuf → β) : β :=
  match sb with | ⟨base, len, dq, cb, ch, c16, c8⟩ => strictList c16 fun c16' => strictList c8 fun c8' => k ⟨base, len, dq, cb, ch, c16', c8'⟩
@[expose] def strictSymBufs {β : Type} : List SymBuf → (List SymBuf → β) → β
  | [], k => k [] | sb :: rest, k => strictSymBuf sb fun sb' => strictSymBufs rest fun rest' => k (sb' :: rest')
@[expose] def strictHead {β : Type} (senv : List SymVal) (k : List SymVal → β) : β :=
  match senv with
  | [] => k [] | .val v :: r => k (.val v :: r) | .ptr i o :: r => k (.ptr i o :: r)
  | .ptrPage i o :: r => k (.ptrPage i o :: r) | .ptrPageOff i o :: r => k (.ptrPageOff i o :: r)

/-- CPS-strict linear-time variant of `stepMlKemOps`, preventing `2^k` WHNF record-update
    blowup when reducing long op sequences by `rfl`. -/
@[expose] def stepMlKemOpsFast (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal) :
    List Op → List SymVal → List SymBuf → Option (List SymVal × List SymBuf)
  | [], senv, sbufs => some (senv, sbufs)
  | op :: rest, senv, sbufs =>
      match stepMlKemOp symMap allocaMap op senv sbufs with
      | none => none
      | some (senv', sbufs') => match op with
          | .store _ _ _ => strictSymBufs sbufs' fun sbufs'' => stepMlKemOpsFast symMap allocaMap rest senv' sbufs''
          | _ => strictHead senv' fun senv'' => stepMlKemOpsFast symMap allocaMap rest senv'' sbufs'

/-- Step one straight-line `Term.br` block using `stepMlKemOpsFast`. -/
@[expose] def stepBlockBrFast (fn : V4Fn) (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (b : BlockId) (sargs : List SymVal) (sbufs : List SymBuf) : Option (BlockId × List SymVal × List SymBuf) :=
  match fn.blocks[b]? with
  | some blk => match blk.term with
      | .br nextBlk nextArgs => (stepMlKemOpsFast symMap allocaMap blk.ops sargs.reverse sbufs).map fun (e', b') => (nextBlk, nextArgs.map (symEnvGet e'), b')
      | _ => none
  | none => none

/-- Chain `n` consecutive `Term.br` blocks in one shot using `stepBlockBrFast`. -/
@[expose] def runBrChain (fn : V4Fn) (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal) :
    Nat → BlockId → List SymVal → List SymBuf → Option (BlockId × List SymVal × List SymBuf)
  | 0, b, sargs, sbufs => some (b, sargs, sbufs)
  | n + 1, b, sargs, sbufs => (stepBlockBrFast fn symMap allocaMap b sargs sbufs).bind fun (b', a', s') => runBrChain fn symMap allocaMap n b' a' s'

private theorem strictList_eq {α β : Type} (l : List α) (k : List α → β) : strictList l k = k l := by
  induction l generalizing k with | nil => rfl | cons x xs ih => exact ih (fun xs' => k (x :: xs'))
private theorem strictSymBuf_eq {β : Type} (sb : SymBuf) (k : SymBuf → β) : strictSymBuf sb k = k sb := by
  cases sb; simp [strictSymBuf, strictList_eq]
private theorem strictSymBufs_eq {β : Type} (sbufs : List SymBuf) (k : List SymBuf → β) : strictSymBufs sbufs k = k sbufs := by
  induction sbufs generalizing k with | nil => rfl | cons _ _ ih => dsimp only [strictSymBufs]; rw [strictSymBuf_eq, ih]
private theorem strictHead_eq {β : Type} (senv : List SymVal) (k : List SymVal → β) : strictHead senv k = k senv := by
  cases senv with | nil => rfl | cons sv _ => cases sv <;> rfl

/-- `stepMlKemOpsFast` is extensionally equal to `stepMlKemOps`. -/
theorem stepMlKemOpsFast_eq (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (ops : List Op) (senv : List SymVal) (sbufs : List SymBuf) :
    stepMlKemOpsFast symMap allocaMap ops senv sbufs = stepMlKemOps symMap allocaMap ops senv sbufs := by
  induction ops generalizing senv sbufs with
  | nil => rfl
  | cons op rest ih =>
      dsimp only [stepMlKemOpsFast, stepMlKemOps]; cases h : stepMlKemOp symMap allocaMap op senv sbufs with
      | none => rfl | some p => rcases p with ⟨e', b'⟩; dsimp only [Option.bind]; cases op <;> simp only [strictSymBufs_eq, strictHead_eq] <;> exact ih _ _

theorem stepMlKemOps_append {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    (ops₁ ops₂ : List Op) (senv : List SymVal) (sbufs : List SymBuf) :
    stepMlKemOps symMap allocaMap (ops₁ ++ ops₂) senv sbufs =
      (stepMlKemOps symMap allocaMap ops₁ senv sbufs).bind fun (e₁, b₁) => stepMlKemOps symMap allocaMap ops₂ e₁ b₁ := by
  induction ops₁ generalizing senv sbufs with
  | nil => rfl
  | cons op rest ih => simp only [List.cons_append, stepMlKemOps]; cases stepMlKemOp symMap allocaMap op senv sbufs with | none => rfl | some p => exact ih p.1 p.2

theorem stepMlKemOpsFast_append {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    (ops₁ ops₂ : List Op) (senv : List SymVal) (sbufs : List SymBuf) :
    stepMlKemOpsFast symMap allocaMap (ops₁ ++ ops₂) senv sbufs =
      (stepMlKemOpsFast symMap allocaMap ops₁ senv sbufs).bind fun (e₁, b₁) => stepMlKemOpsFast symMap allocaMap ops₂ e₁ b₁ := by
  simp only [stepMlKemOpsFast_eq, stepMlKemOps_append]

theorem stepMlKemOpsFast_split_eq {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {ops ops₁ ops₂ : List Op} {senv senv₁ senv₂ : List SymVal} {sbufs sbufs₁ sbufs₂ : List SymBuf}
    (hSplit : ops = ops₁ ++ ops₂) (hAll : stepMlKemOpsFast symMap allocaMap ops senv sbufs = some (senv₂, sbufs₂))
    (hPre : stepMlKemOpsFast symMap allocaMap ops₁ senv sbufs = some (senv₁, sbufs₁)) :
    stepMlKemOpsFast symMap allocaMap ops₂ senv₁ sbufs₁ = some (senv₂, sbufs₂) := by
  rw [hSplit, stepMlKemOpsFast_append, hPre] at hAll; exact hAll

theorem symBufStore_base {sb0 sb1 : SymBuf} {w : MemW} {off : Nat} {sv : SymVal}
    (h : symBufStore sb0 w off sv = some sb1) : sb1.base = sb0.base := by
  unfold symBufStore at h; split at h
  · dsimp only at h; split at h
    · split at h <;> (cases h; rfl)
    · split at h <;> (cases h; rfl)
    · cases h; rfl
  · cases h

theorem stepMlKemOp_preserves_bases {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {op : Op} {senv senv' : List SymVal} {sbufs sbufs' : List SymBuf} {bases : Nat → BitVec 64}
    (hStep : stepMlKemOp symMap allocaMap op senv sbufs = some (senv', sbufs'))
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i) :
    ∀ i sb, sbufs'[i]? = some sb → sb.base = bases i := by
  cases op with
  | store w addrVar valVar =>
      dsimp only [stepMlKemOp] at hStep; cases hA : symEnvGet senv addrVar <;> rw [hA] at hStep <;> try cases hStep
      rename_i idx off; simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hStep
      rcases hStep with ⟨sb0, hGet, sb1, hSt, hEq⟩; cases hEq; intro i sb hi
      by_cases hEq : i = idx
      · subst hEq; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hGet).1] at hi; cases hi; exact (symBufStore_base hSt).trans (hBases i sb0 hGet)
      · rw [List.getElem?_set_ne (Ne.symm hEq)] at hi; exact hBases i sb hi
  | pure _ _ => simp only [stepMlKemOp, Option.map_eq_some_iff] at hStep; rcases hStep with ⟨_, _, hEq⟩; cases hEq; exact hBases
  | assert condVar =>
      dsimp only [stepMlKemOp] at hStep; cases hC : symEnvGet senv condVar with
      | val v => rw [hC] at hStep; cases v with | bool b => cases b <;> cases hStep; exact hBases | _ => cases hStep
      | _ => rw [hC] at hStep; cases hStep
  | isaRaw _ _ => simp only [stepMlKemOp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hStep; rcases hStep with ⟨_, _, _, _, hEq⟩; cases hEq; exact hBases
  | load _ addrVar =>
      dsimp only [stepMlKemOp] at hStep; cases hA : symEnvGet senv addrVar <;> rw [hA] at hStep <;> try cases hStep
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hStep; rcases hStep with ⟨_, _, _, _, hEq⟩; cases hEq; exact hBases
  | _ => cases hStep

theorem stepMlKemOps_preserves_bases {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {ops : List Op} {senv senv' : List SymVal} {sbufs sbufs' : List SymBuf} {bases : Nat → BitVec 64}
    (hStep : stepMlKemOps symMap allocaMap ops senv sbufs = some (senv', sbufs'))
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i) : ∀ i sb, sbufs'[i]? = some sb → sb.base = bases i := by
  induction ops generalizing senv sbufs with
  | nil => cases hStep; exact hBases
  | cons op rest ih => simp only [stepMlKemOps, Option.bind_eq_some_iff] at hStep; rcases hStep with ⟨⟨e1, b1⟩, h1, h2⟩; exact ih h2 (stepMlKemOp_preserves_bases h1 hBases)

theorem stepMlKemOpsFast_preserves_bases {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {ops : List Op} {senv senv' : List SymVal} {sbufs sbufs' : List SymBuf} {bases : Nat → BitVec 64}
    (hStep : stepMlKemOpsFast symMap allocaMap ops senv sbufs = some (senv', sbufs'))
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i) : ∀ i sb, sbufs'[i]? = some sb → sb.base = bases i :=
  stepMlKemOps_preserves_bases (stepMlKemOpsFast_eq symMap allocaMap ops senv sbufs ▸ hStep) hBases

/-! ## 4. Byte-Slice, Cache, & Soundness Lemmas -/

theorem envGet_map_symVal (bases : Nat → BitVec 64) (senv : List SymVal) (v : VarId) :
    envGet (senv.map (SymVal.eval bases)) v = (symEnvGet senv v).eval bases := by
  simp only [envGet, symEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]; cases senv[v]? <;> rfl

theorem envGetList_map_symVal (bases : Nat → BitVec 64) (senv : List SymVal) (vs : List VarId) :
    envGetList (senv.map (SymVal.eval bases)) vs = (vs.map (symEnvGet senv)).map (SymVal.eval bases) := by
  simp only [envGetList, List.map_map]; exact List.map_congr_left fun v _ => envGet_map_symVal bases senv v

private theorem extractVals_sound (bases : Nat → BitVec 64) :
    ∀ {sargs : List SymVal} {vals : List Val}, extractVals sargs = some vals → sargs.map (SymVal.eval bases) = vals
  | [], _, h => by cases h; rfl
  | .val v :: rest, _, h => by
      simp only [extractVals, Option.map_eq_some_iff] at h; rcases h with ⟨vs, hR, rfl⟩
      simp only [List.map_cons, SymVal.eval, extractVals_sound bases hR]
  | .ptr _ _ :: _, _, h => by cases h

private theorem nat_beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false :=
  match hb : Nat.beq a b with | false => rfl | true => absurd (Nat.beq_eq.mp hb) h

private theorem lookupNat_filter_key {α : Type} (xs : List (Nat × α)) (pred : Nat → Bool) (key : Nat) :
    lookupNat (xs.filter (fun p => pred p.1)) key = if pred key then lookupNat xs key else none := by
  induction xs with
  | nil => simp [lookupNat]
  | cons p rest ih =>
      rcases p with ⟨k, v⟩; simp only [List.filter_cons]
      by_cases hk : k = key
      · subst hk; cases hp : pred k <;> simp [lookupNat, ih, hp]
      · have hne := nat_beq_false hk; cases hp : pred k <;> simp [lookupNat, hne, ih]

private theorem updateBytes_length {bs patch : List (BitVec 8)} {off : Nat} (hR : off + patch.length ≤ bs.length) :
    (updateBytes bs off patch).length = bs.length := by
  unfold updateBytes; simp only [List.length_append, List.length_take, List.length_drop]; omega

private theorem updateBytes_slice_eq {bs patch : List (BitVec 8)} {off : Nat} (hR : off + patch.length ≤ bs.length) :
    ((updateBytes bs off patch).drop off).take patch.length = patch := by
  unfold updateBytes; have hT : (bs.take off).length = off := by simp; omega
  rw [List.append_assoc, List.drop_append, hT, Nat.sub_self, List.drop_zero,
    List.drop_eq_nil_of_le (by omega), List.nil_append, List.take_left' rfl]

private theorem updateBytes_slice_disjoint {bs patch : List (BitVec 8)} {off off' len' : Nat}
    (hR : off + patch.length ≤ bs.length) (hD : off' + len' ≤ off ∨ off + patch.length ≤ off') :
    ((updateBytes bs off patch).drop off').take len' = (bs.drop off').take len' := by
  unfold updateBytes; have hT : (bs.take off).length = off := by simp; omega
  rcases hD with hL | hG
  · rw [List.append_assoc, List.drop_append, show off' - (bs.take off).length = 0 by omega,
      List.take_append, show ((bs.take off).drop off').length = off - off' by simp; omega,
      show len' - (off - off') = 0 by omega, List.take_zero, List.append_nil,
      List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  · rw [List.drop_append, show (bs.take off ++ patch).length = off + patch.length by simp [hT],
      List.drop_eq_nil_of_le (by simp [hT]; omega), List.nil_append,
      List.drop_drop, show off + patch.length + (off' - (off + patch.length)) = off' by omega]

private theorem addPtrInt_sound (bases : Nat → BitVec 64) {sv sv' : SymVal} {a : BitVec 64} {delta : Int}
    (hSv : sv.eval bases = .int .w64 a) (hAdd : addPtrInt sv delta = some sv') :
    sv'.eval bases = .int .w64 (a + BitVec.ofInt 64 delta) := by
  cases sv with
  | ptr i off =>
      rw [SymVal.eval_ptr] at hSv; injection hSv with _ hA; subst hA
      cases delta with
      | ofNat n =>
          simp only [addPtrInt, Option.some.injEq] at hAdd; subst hAdd; rw [SymVal.eval_ptr]
          apply congrArg (Val.int .w64); apply BitVec.eq_of_toNat_eq
          simp [BitVec.ofInt_natCast, BitVec.toNat_add, BitVec.toNat_ofNat]
      | negSucc n =>
          simp only [addPtrInt] at hAdd; split at hAdd
          · rename_i hLe; simp only [Nat.ble_eq] at hLe; cases hAdd; rw [SymVal.eval_ptr]
            apply congrArg (Val.int .w64); rw [Int.negSucc_eq, ← Nat.cast_succ, ← BitVec.neg_ofNat_eq_ofInt_neg]
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat]; omega
          · cases hAdd
  | val v =>
      cases v with
      | int w x =>
          cases w
          case w64 => simp only [SymVal.eval] at hSv; cases hSv; cases hAdd; rfl
          all_goals simp [addPtrInt] at hAdd
      | _ => cases hAdd
  | ptrPage _ _ => cases hAdd
  | ptrPageOff _ _ => cases hAdd

private theorem addPtrU64_sound (bases : Nat → BitVec 64) (i off : Nat) (k : BitVec 64) :
    (addPtrU64 i off k).eval bases = .int .w64 ((bases i + BitVec.ofNat 64 off) + k) := by
  unfold addPtrU64; have hk := k.isLt; split
  · rename_i hM; dsimp only; split <;>
      (rename_i hL; simp only [Nat.ble_eq] at hM hL; rw [SymVal.eval_ptr]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  · rw [SymVal.eval_ptr]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem evalCorePureOp_indep (s1 s2 : SymId → BitVec 64) (a1 a2 : AllocaId → BitVec 64)
    (t1 t2 : BitVec 64) (p : CorePureOp) (vals : List Val)
    (h1 : ∀ s o, p ≠ .symAddr s o) (h2 : ∀ s o, p ≠ .allocaAddr s o) (h3 : p ≠ .tlsBase) :
    evalCorePureOp s1 a1 t1 p vals = evalCorePureOp s2 a2 t2 p vals := by
  cases p with
  | symAddr s o => exact absurd rfl (h1 s o)
  | allocaAddr s o => exact absurd rfl (h2 s o)
  | tlsBase => exact absurd rfl h3
  | _ => rfl

private theorem isDfracFull_eq_true {dq : AtomSep.Dfrac} (h : isDfracFull dq = true) : dq = .full := by
  unfold isDfracFull at h; split at h <;> first | rfl | cases h

private theorem stepMlKemPure_sound
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (bases : Nat → BitVec 64) (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    {p : CorePureOp} {sargs : List SymVal} {sv' : SymVal}
    (hStep : stepMlKemPure symMap allocaMap p sargs = some sv') :
    evalCorePureOp symAddr ab tls p (sargs.map (SymVal.eval bases)) = sv'.eval bases := by
  have hFb : ∀ (h1 : ∀ s a, p ≠ .symAddr s a) (h2 : ∀ s o, p ≠ .allocaAddr s o) (h3 : p ≠ .tlsBase),
      ((extractVals sargs).map fun vals => .val (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 p vals)) = some sv' →
      evalCorePureOp symAddr ab tls p (sargs.map (SymVal.eval bases)) = sv'.eval bases := fun h1 h2 h3 hEv => by
    simp only [Option.map_eq_some_iff] at hEv; rcases hEv with ⟨vals, hEx, rfl⟩
    rw [extractVals_sound bases hEx]; exact evalCorePureOp_indep _ _ _ _ _ _ _ _ h1 h2 h3
  have hSub : ∀ a b : BitVec 64, evalCorePureOp symAddr ab tls (.bin .sub .w64) [.int .w64 a, .int .w64 b] = .int .w64 (a - b) := fun _ _ => rfl
  have hEqOp : ∀ a b : BitVec 64, evalCorePureOp symAddr ab tls (.cmp .eq .w64) [.int .w64 a, .int .w64 b] = .bool (a == b) := fun _ _ => rfl
  have hNeOp : ∀ a b : BitVec 64, evalCorePureOp symAddr ab tls (.cmp .ne .w64) [.int .w64 a, .int .w64 b] = .bool (a != b) := fun _ _ => rfl
  have hCancel : ∀ (a b c : BitVec 64), (a + b == a + c) = (b == c) := fun a b c => by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
    exact ⟨fun h => by have := congrArg BitVec.toNat h; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add] at this; omega, fun h => by rw [h]⟩
  have hPageRejoin : ∀ a : BitVec 64, (a &&& 18446744073709547520#64) + (a &&& 4095#64) = a := fun a => by
    have hDisj : (a &&& 18446744073709547520#64) &&& (a &&& 4095#64) = 0#64 := by
      rw [BitVec.and_assoc, ← BitVec.and_assoc 18446744073709547520#64 a 4095#64, BitVec.and_comm 18446744073709547520#64 a, BitVec.and_assoc a]
      rw [show (18446744073709547520#64 &&& 4095#64 : BitVec 64) = 0#64 by decide, BitVec.and_zero, BitVec.and_zero]
    have hOr : (a &&& 18446744073709547520#64) ||| (a &&& 4095#64) = a := by
      rw [← BitVec.and_or_distrib_left, show (18446744073709547520#64 ||| 4095#64 : BitVec 64) = BitVec.allOnes 64 by decide, BitVec.and_allOnes]
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ hDisj, hOr]
  unfold stepMlKemPure at hStep; dsimp only at hStep; split at hStep
  · simp only [Option.bind_eq_some_iff] at hStep; rcases hStep with ⟨sv, hM, hA⟩; exact (addPtrInt_sound bases (hSym _ sv hM) hA).symm
  · simp only [Option.bind_eq_some_iff] at hStep; rcases hStep with ⟨sv, hM, hA⟩; exact (addPtrInt_sound bases (hAlloca _ sv hM) hA).symm
  · cases hStep
  · split at hStep
    · cases hStep; rw [addPtrU64_sound, List.map_cons, List.map_cons, List.map_nil, SymVal.eval_ptr]; rfl
    · cases hStep; rw [addPtrU64_sound, List.map_cons, List.map_cons, List.map_nil, SymVal.eval_ptr]; simp only [evalCorePureOp, evalBinOp, argAt, List.getD, Val.asInt, SymVal.eval]; congr 1; exact BitVec.add_comm _ _
    · split at hStep
      · rename_i i o1 j o2 hEq; simp only [Bool.and_eq_true, Nat.beq_eq] at hEq; rcases hEq with ⟨rfl, rfl⟩; cases hStep
        rw [List.map_cons, List.map_cons, List.map_nil, SymVal.eval_ptr]; simp only [evalCorePureOp, evalBinOp, argAt, List.getD, Val.asInt, SymVal.eval]; congr 1; exact hPageRejoin _
      · cases hStep
    · split at hStep
      · rename_i j o2 i o1 hEq; simp only [Bool.and_eq_true, Nat.beq_eq] at hEq; rcases hEq with ⟨rfl, rfl⟩; cases hStep
        rw [List.map_cons, List.map_cons, List.map_nil, SymVal.eval_ptr]; simp only [evalCorePureOp, evalBinOp, argAt, List.getD, Val.asInt, SymVal.eval]; congr 1; rw [BitVec.add_comm]; exact hPageRejoin _
      · cases hStep
    · exact hFb (by simp) (by simp) (by simp) hStep
  · split at hStep
    · split at hStep
      · rename_i _ _ _ hk; simp only [beq_iff_eq] at hk; subst hk; cases hStep; rw [List.map_cons, List.map_cons, List.map_nil, SymVal.eval_ptr]; rfl
      · split at hStep
        · rename_i _ _ _ _ hk; simp only [beq_iff_eq] at hk; subst hk; cases hStep; rw [List.map_cons, List.map_cons, List.map_nil, SymVal.eval_ptr]; rfl
        · cases hStep
    · split at hStep
      · rename_i _ _ _ hk; simp only [beq_iff_eq] at hk; subst hk; cases hStep; rw [List.map_cons, List.map_cons, List.map_nil, SymVal.eval_ptr]; simp only [evalCorePureOp, evalBinOp, argAt, List.getD, Val.asInt, SymVal.eval]; congr 1; exact BitVec.and_comm _ _
      · split at hStep
        · rename_i _ _ _ _ hk; simp only [beq_iff_eq] at hk; subst hk; cases hStep; rw [List.map_cons, List.map_cons, List.map_nil, SymVal.eval_ptr]; simp only [evalCorePureOp, evalBinOp, argAt, List.getD, Val.asInt, SymVal.eval]; congr 1; exact BitVec.and_comm _ _
        · cases hStep
    · exact hFb (by simp) (by simp) (by simp) hStep
  · split at hStep
    · split at hStep
      · rename_i i off k hLe; simp only [Nat.ble_eq] at hLe; cases hStep; rw [List.map_cons, List.map_cons, List.map_nil, SymVal.eval_ptr, SymVal.eval_ptr, SymVal.eval, hSub]
        apply congrArg (Val.int .w64); apply BitVec.eq_of_toNat_eq; have hk := k.isLt; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, W.bits] at hk ⊢; omega
      · cases hStep
    · split at hStep
      · rename_i i o1 j o2 hEq; simp only [Nat.beq_eq] at hEq; subst hEq; cases hStep; rw [List.map_cons, List.map_cons, List.map_nil, SymVal.eval_ptr, SymVal.eval_ptr, SymVal.eval, hSub]
        apply congrArg (Val.int .w64); apply BitVec.eq_of_toNat_eq; have hb := (bases i).isLt; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at hb ⊢; omega
      · cases hStep
    · exact hFb (by simp) (by simp) (by simp) hStep
  · split at hStep
    · split at hStep
      · rename_i i o1 j o2 hEq; simp only [Nat.beq_eq] at hEq; subst hEq; cases hStep; rw [List.map_cons, List.map_cons, List.map_nil, SymVal.eval_ptr, SymVal.eval_ptr, SymVal.eval, hEqOp]; exact congrArg Val.bool (hCancel (bases i) _ _)
      · cases hStep
    · exact hFb (by simp) (by simp) (by simp) hStep
  · split at hStep
    · split at hStep
      · rename_i i o1 j o2 hEq; simp only [Nat.beq_eq] at hEq; subst hEq; cases hStep; rw [List.map_cons, List.map_cons, List.map_nil, SymVal.eval_ptr, SymVal.eval_ptr, SymVal.eval, hNeOp]; exact congrArg Val.bool (by simp only [bne, hCancel (bases i) _ _])
      · cases hStep
    · exact hFb (by simp) (by simp) (by simp) hStep
  · rename_i hN1 hN2 hN3 _ _ _ _ _; exact hFb (fun s a h => hN1 s a h) (fun s o h => hN2 s o h) hN3 hStep

private theorem symBufLoad_sound {sb : SymBuf} {c : BufCell} {w : MemW} {off : Nat} {v : Val}
    (hM : sb.Matches c) (hLoad : symBufLoad sb w off = some v) : c.read (sb.base + BitVec.ofNat 64 off) w = some v := by
  rcases hM with ⟨bs, rfl, hLen, hBound, hConst, hC16, hC8, hChunk⟩; unfold symBufLoad at hLoad; split at hLoad
  · rename_i hRange; simp only [Nat.ble_eq] at hRange
    rw [BufCell.read_init_at sb.base sb.dq bs off w (hLen ▸ hBound) (hLen ▸ hRange)]; congr 1; dsimp only at hLoad
    have hFC : sb.constBytes.map (fun cb => Val.decodeLE w ((cb.drop off).take w.bytes)) = some v → Val.decodeLE w ((bs.drop off).take w.bytes) = v := by
      intro hC; simp only [Option.map_eq_some_iff] at hC; rcases hC with ⟨cb, hCb, rfl⟩; rw [hConst cb hCb]
    cases w with
    | w128 =>
        dsimp only [MemW.bytes] at hLoad hRange ⊢; split at hLoad
        · rename_i hMod; simp only [Nat.beq_eq] at hMod; cases hLk : lookupNat sb.cache16 off with
          | some v128 => rw [hLk] at hLoad; cases hLoad; rw [(hC16 off v128 hLk).2.2]; exact Val.decodeLE_encodeLE .w128 rfl
          | none =>
              rw [hLk] at hLoad; cases hCh : sb.chunk16 with
              | some f =>
                  rw [hCh] at hLoad; cases hLoad; have hMul : 16 * (off / 16) = off := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hMod)
                  have hSl := hChunk f (off / 16) hCh (hMul.symm ▸ hLk) (by omega); rw [hMul] at hSl; rw [hSl]; exact Val.decodeLE_encodeLE .w128 rfl
              | none => rw [hCh] at hLoad; exact hFC hLoad
        · exact hFC hLoad
    | w64 =>
        dsimp only [MemW.bytes] at hLoad hRange ⊢; split at hLoad
        · cases hLk : lookupNat sb.cache8 off with
          | some v64 => rw [hLk] at hLoad; cases hLoad; rw [(hC8 off v64 hLk).2.2]; exact Val.decodeLE_encodeLE .w64 rfl
          | none => rw [hLk] at hLoad; exact hFC hLoad
        · exact hFC hLoad
    | w8 | w16 | w32 => exact hFC hLoad
  · cases hLoad

private theorem cache_filt_sound {α : Type} {bs patch : List (BitVec 8)} {len off wBytes stride : Nat} {enc : α → List (BitVec 8)} {cache : List (Nat × α)}
    (hBsRange : off + patch.length ≤ bs.length) (hPLen : patch.length = wBytes)
    (hOld : ∀ off' v', lookupNat cache off' = some v' → off' % stride = 0 ∧ off' + stride ≤ len ∧ (bs.drop off').take stride = enc v') :
    ∀ off' v', lookupNat (cache.filter (fun p => disjointRange p.1 stride off wBytes)) off' = some v' →
      off' % stride = 0 ∧ off' + stride ≤ len ∧ ((updateBytes bs off patch).drop off').take stride = enc v' := by
  intro off' v' hLk; rw [lookupNat_filter_key cache (fun k => disjointRange k stride off wBytes)] at hLk; split at hLk
  · rename_i hD; simp only [disjointRange, Bool.or_eq_true, Nat.ble_eq] at hD; have ⟨hM', hR', hS'⟩ := hOld off' v' hLk
    exact ⟨hM', hR', by rw [updateBytes_slice_disjoint hBsRange (by omega), hS']⟩
  · cases hLk

private theorem cache_ins_sound {α : Type} {bs patch : List (BitVec 8)} {len off stride : Nat} {enc : α → List (BitVec 8)} {cache : List (Nat × α)} {v : α}
    (hBsRange : off + patch.length ≤ bs.length) (hPLen : patch.length = stride) (hMod : off % stride = 0) (hRange : off + stride ≤ len) (hPatch : patch = enc v)
    (hOld : ∀ off' v', lookupNat cache off' = some v' → off' % stride = 0 ∧ off' + stride ≤ len ∧ (bs.drop off').take stride = enc v') :
    ∀ off' v', lookupNat ((off, v) :: cache.filter (fun p => !Nat.beq p.1 off)) off' = some v' →
      off' % stride = 0 ∧ off' + stride ≤ len ∧ ((updateBytes bs off patch).drop off').take stride = enc v' := by
  intro off' v' hLk; simp only [lookupNat] at hLk; by_cases hEq : off = off'
  · subst hEq; simp only [Nat.beq_refl, ↓reduceIte, Option.some.injEq] at hLk; subst hLk; exact ⟨hMod, hRange, by rw [← hPLen, updateBytes_slice_eq hBsRange, hPatch]⟩
  · rw [nat_beq_false hEq] at hLk; simp only [Bool.false_eq_true, ↓reduceIte] at hLk
    rw [lookupNat_filter_key cache (fun k => !Nat.beq k off), nat_beq_false (Ne.symm hEq)] at hLk; simp only [Bool.not_false, ↓reduceIte] at hLk
    have ⟨hM', hR', hS'⟩ := hOld off' v' hLk
    have hStep : ∀ a b, a % stride = 0 → b % stride = 0 → a < b → a + stride ≤ b := fun a b ha hb hlt => by
      have h1 := Nat.div_add_mod a stride; have h2 := Nat.div_add_mod b stride
      have hq : a / stride + 1 ≤ b / stride := by by_contra hle; have := Nat.mul_le_mul_left stride (show b / stride ≤ a / stride by omega); omega
      have := Nat.mul_le_mul_left stride hq; rw [Nat.mul_add, Nat.mul_one] at this; omega
    have hDisj : off' + stride ≤ off ∨ off + patch.length ≤ off' := by
      rcases Nat.lt_or_gt_of_ne hEq with h | h
      · exact Or.inr (hPLen ▸ hStep off off' hMod hM' h)
      · exact Or.inl (hStep off' off hM' hMod h)
    exact ⟨hM', hR', by rw [updateBytes_slice_disjoint hBsRange hDisj, hS']⟩

private theorem symBufStore_sound (bases : Nat → BitVec 64) {sb sb' : SymBuf} {c : BufCell} {w : MemW} {off : Nat} {sval : SymVal}
    (hM : sb.Matches c) (hSt : symBufStore sb w off sval = some sb') :
    ∃ c', c.write (sb.base + BitVec.ofNat 64 off) w (sval.eval bases) = some [c'] ∧ sb'.Matches c' ∧ sb'.base = sb.base := by
  rcases hM with ⟨bs, rfl, hLen, hBound, _, hC16, hC8, hChunk⟩; unfold symBufStore at hSt; split at hSt
  · rename_i hCond; simp only [Bool.and_eq_true, Nat.ble_eq] at hCond; rcases hCond with ⟨hFull, hRange⟩
    have hDq : sb.dq = .full := isDfracFull_eq_true hFull
    let patch := Val.encodeLE w (sval.eval bases); have hPLen : patch.length = w.bytes := Val.encodeLE_length w _
    have hBsRange : off + patch.length ≤ bs.length := by omega
    let bs' := updateBytes bs off patch; have hLen' : bs'.length = sb.len := (updateBytes_length hBsRange).trans hLen
    have hF16 := cache_filt_sound hBsRange hPLen hC16; have hF8 := cache_filt_sound hBsRange hPLen hC8
    have hFbM : SymBuf.Matches { sb with constBytes := none, chunk16 := none, cache16 := sb.cache16.filter (fun p => disjointRange p.1 16 off w.bytes), cache8 := sb.cache8.filter (fun p => disjointRange p.1 8 off w.bytes) } (.init sb.base .full bs') :=
      ⟨bs', by rw [hDq], hLen', hBound, fun _ h => (by cases h), hF16, hF8, fun _ _ h => (by cases h)⟩
    refine ⟨.init sb.base .full bs', by rw [hDq]; exact BufCell.write_init_at sb.base bs off w (sval.eval bases) (hLen ▸ hBound) (hLen ▸ hRange), ?_⟩
    dsimp only at hSt; split at hSt
    · rename_i v; split at hSt
      · rename_i hMod; simp only [Nat.beq_eq] at hMod; cases hSt
        refine ⟨⟨bs', by rw [hDq], hLen', hBound, fun _ h => (by cases h), cache_ins_sound hBsRange hPLen hMod hRange rfl hC16, hF8, ?_⟩, rfl⟩
        intro f k hCh hLk hK; simp only [lookupNat] at hLk; by_cases hEq : off = 16 * k
        · simp [hEq] at hLk
        · rw [nat_beq_false hEq] at hLk; simp only [Bool.false_eq_true, ↓reduceIte] at hLk
          rw [lookupNat_filter_key sb.cache16 (fun j => !Nat.beq j off), nat_beq_false (Ne.symm hEq)] at hLk
          simp only [Bool.not_false, ↓reduceIte] at hLk; dsimp only [bs']; rw [updateBytes_slice_disjoint hBsRange (by simp [MemW.bytes] at hPLen; omega), hChunk f k hCh hLk hK]
      · cases hSt; exact ⟨hFbM, rfl⟩
    · rename_i v; split at hSt
      · rename_i hMod; simp only [Nat.beq_eq] at hMod; cases hSt
        exact ⟨⟨bs', by rw [hDq], hLen', hBound, fun _ h => (by cases h), hF16, cache_ins_sound hBsRange hPLen hMod hRange rfl hC8, fun _ _ h => (by cases h)⟩, rfl⟩
      · cases hSt; exact ⟨hFbM, rfl⟩
    · cases hSt; exact ⟨hFbM, rfl⟩
  · cases hSt

private theorem replaceAt_singleton_eq_set {m : BufMem} {i : Nat} {c c' : BufCell} (hAt : m[i]? = some c) : BufMem.replaceAt m i [c'] = m.set i c' := by
  induction m generalizing i with
  | nil => simp at hAt
  | cons _ _ ih => cases i with | zero => rfl | succ n => simp only [BufMem.replaceAt_singleton_succ, List.set_cons_succ, ih hAt]

/-! ## 5. Master Soundness Theorems (`BufFuncMReaches` & `BufReaches`) -/

section MasterTheorems

variable {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
  {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}

private theorem stepMlKemOp_sound {α : Type} {op : Op} {rest : List PromotedOp} {senv senv' : List SymVal} {sbufs sbufs' : List SymBuf}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop} {m : BufMem}
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepMlKemOp symMap allocaMap op senv sbufs = some (senv', sbufs')) (hMatch : SymBufsMatch sbufs m)
    (hCont : ∀ m', SymBufsMatch sbufs' m' → (∀ i sb, sbufs'[i]? = some sb → sb.base = bases i) →
      BufFuncMReaches m' (evalPromotedOps symAddr ab tls rest (senv'.map (SymVal.eval bases)) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig op :: rest) (senv.map (SymVal.eval bases)) regs k) Q arm64BufRawSem := by
  cases op with
  | pure p argVars =>
      simp only [stepMlKemOp, Option.map_eq_some_iff] at hStep; rcases hStep with ⟨sv, hP, hEq⟩; cases hEq
      simp only [evalPromotedOps, envGetList_map_symVal, stepMlKemPure_sound symAddr ab tls bases symMap allocaMap hSym hAlloca hP]; exact hCont m hMatch hBases
  | assert condVar =>
      simp only [stepMlKemOp] at hStep; cases hG : symEnvGet senv condVar with
      | ptr _ _ | ptrPage _ _ | ptrPageOff _ _ => simp only [hG] at hStep; cases hStep
      | val v => cases v with
          | bool b => cases b with
              | false => simp only [hG] at hStep; cases hStep
              | true => simp only [hG] at hStep; cases hStep; simp only [evalPromotedOps, envGet_map_symVal, hG, SymVal.eval, Val.asBool]; exact BufFuncMReaches.assert rfl (hCont m hMatch hBases)
          | _ => simp only [hG] at hStep; cases hStep
  | isaRaw id argVars =>
      simp only [stepMlKemOp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hStep; rcases hStep with ⟨vals, hEx, outs, hRaw, hEq⟩; cases hEq
      have ⟨_, _, _, hTab, hDet⟩ := evalMlKemRaw_sound id vals outs hRaw; simp only [evalPromotedOps, envGetList_map_symVal, extractVals_sound bases hEx]
      refine BufFuncMReaches.isaRaw_det (raw := arm64BufRawSem) hTab (fun outs' ⟨c, hRel⟩ => hDet c outs' hRel) ?_
      have hME : outs.reverse ++ senv.map (SymVal.eval bases) = (outs.reverse.map SymVal.val ++ senv).map (SymVal.eval bases) := by simp [List.map_append, List.map_map, Function.comp_def, SymVal.eval]
      rw [hME]; exact hCont m hMatch hBases
  | load w addrVar =>
      simp only [stepMlKemOp] at hStep; cases hG : symEnvGet senv addrVar with
      | val _ | ptrPage _ _ | ptrPageOff _ _ => simp only [hG] at hStep; cases hStep
      | ptr i off =>
          simp only [hG, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hStep; rcases hStep with ⟨sb, hSb, v, hLd, hEq⟩; cases hEq
          have ⟨c, hAt, hM⟩ := hMatch.2 i sb hSb; simp only [evalPromotedOps, envGet_map_symVal, hG, SymVal.eval_ptr, Val.as64, ← hBases i sb hSb]
          exact BufFuncMReaches.load_at hAt (symBufLoad_sound hM hLd) (hCont m hMatch hBases)
  | store w addrVar valVar =>
      simp only [stepMlKemOp] at hStep; cases hG : symEnvGet senv addrVar with
      | val _ | ptrPage _ _ | ptrPageOff _ _ => simp only [hG] at hStep; cases hStep
      | ptr i off =>
          simp only [hG, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hStep; rcases hStep with ⟨sb, hSb, sb', hSt, hEq⟩; cases hEq
          have ⟨c, hAt, hM⟩ := hMatch.2 i sb hSb; have ⟨c', hWr, hM', hBase'⟩ := symBufStore_sound bases hM hSt
          have hBase := hBases i sb hSb; have hILtS : i < sbufs.length := (List.getElem?_eq_some_iff.mp hSb).1; have hILtM : i < m.length := (List.getElem?_eq_some_iff.mp hAt).1
          simp only [evalPromotedOps, envGet_map_symVal, hG, SymVal.eval_ptr, Val.as64, ← hBase]
          refine BufFuncMReaches.store_at hAt hWr ?_; rw [replaceAt_singleton_eq_set hAt]
          refine hCont (m.set i c') ⟨by simp [hMatch.1], fun j sbj hJ => ?_⟩ fun j sbj hJ => ?_
          · by_cases hEq : j = i
            · subst hEq; rw [List.getElem?_set_self hILtS] at hJ; cases hJ; exact ⟨c', List.getElem?_set_self hILtM, hM'⟩
            · rw [List.getElem?_set_ne (Ne.symm hEq)] at hJ; have ⟨cj, hAtj, hMj⟩ := hMatch.2 j sbj hJ; exact ⟨cj, by rw [List.getElem?_set_ne (Ne.symm hEq)]; exact hAtj, hMj⟩
          · by_cases hEq : j = i
            · subst hEq; rw [List.getElem?_set_self hILtS] at hJ; cases hJ; exact hBase'.trans hBase
            · rw [List.getElem?_set_ne (Ne.symm hEq)] at hJ; exact hBases j sbj hJ
  | _ => simp [stepMlKemOp] at hStep

/-- Master `BufFuncMReaches` soundness theorem for `stepMlKemOps`. -/
theorem bufFuncMReaches_of_stepMlKemOps {α : Type}
    {ops : List Op} {rest : List PromotedOp} {senv senv' : List SymVal} {sbufs sbufs' : List SymBuf}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop} {m : BufMem}
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepMlKemOps symMap allocaMap ops senv sbufs = some (senv', sbufs')) (hMatch : SymBufsMatch sbufs m)
    (hCont : ∀ m', SymBufsMatch sbufs' m' →
      BufFuncMReaches m' (evalPromotedOps symAddr ab tls rest (senv'.map (SymVal.eval bases)) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (ops.map .orig ++ rest) (senv.map (SymVal.eval bases)) regs k) Q arm64BufRawSem := by
  induction ops generalizing senv sbufs m with
  | nil => cases hStep; exact hCont m hMatch
  | cons op ops ih =>
      simp only [stepMlKemOps, Option.bind_eq_some_iff] at hStep; rcases hStep with ⟨⟨senv1, sbufs1⟩, h1, hRest⟩
      simp only [List.map_cons, List.cons_append]
      exact stepMlKemOp_sound hBases hSym hAlloca h1 hMatch fun m1 hM1 hB1 => ih hB1 hRest hM1

private theorem bufReaches_blk_of_stepMlKemOps
    {fn : V4Fn} {Stop : StepOutcome → BufMem → Prop} {b : BlockId} {blk : V4Block}
    {sargs senv' : List SymVal} {sbufs sbufs' : List SymBuf} {rs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[b]? = some blk)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepMlKemOps symMap allocaMap blk.ops sargs.reverse sbufs = some (senv', sbufs')) (hMatch : SymBufsMatch sbufs m)
    (hTermStep : ∀ m', SymBufsMatch sbufs' m' →
      BufFuncMReaches m' (evalPromotedTerm blk.term (senv'.map (SymVal.eval bases)) rs)
        (fun out m₁ => match out with
          | .ret vals nrs => Stop (.ret vals nrs) m₁
          | .jump nb nvs nrs => BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop nb nvs nrs m₁ arm64BufRawSem)
        arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem := by
  refine BufReaches.step_blk_eq hBlk (promoteBlock_ops_empty Mem2RegPlan.empty b blk rfl rfl) ?_
  rw [← List.append_nil (blk.ops.map PromotedOp.orig), ← List.map_reverse]
  exact bufFuncMReaches_of_stepMlKemOps hBases hSym hAlloca hStep hMatch hTermStep

/-- Step a whole `V4Block` ending in `Term.br nextBlk nextArgs` inside `BufReaches` in one shot. -/
theorem bufReaches_br_of_stepMlKemOps
    {fn : V4Fn} {Stop : StepOutcome → BufMem → Prop} {b nextBlk : BlockId} {blk : V4Block}
    {nextArgs : List VarId} {sargs senv' : List SymVal} {sbufs sbufs' : List SymBuf} {rs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[b]? = some blk) (hTerm : blk.term = .br nextBlk nextArgs)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepMlKemOps symMap allocaMap blk.ops sargs.reverse sbufs = some (senv', sbufs')) (hMatch : SymBufsMatch sbufs m)
    (hNext : ∀ m', SymBufsMatch sbufs' m' →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop
        nextBlk ((nextArgs.map (symEnvGet senv')).map (SymVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem :=
  bufReaches_blk_of_stepMlKemOps hBlk hBases hSym hAlloca hStep hMatch fun m' hM' => by
    simp only [hTerm, evalPromotedTerm, envGetList_map_symVal]; exact BufFuncMReaches.ret (hNext m' hM')

/-- Step a whole `V4Block` ending in `Term.condBr` inside `BufReaches` in one shot. -/
theorem bufReaches_condBr_of_stepMlKemOps
    {fn : V4Fn} {Stop : StepOutcome → BufMem → Prop} {b tb eb : BlockId} {blk : V4Block}
    {condVar : VarId} {tArgs eArgs : List VarId} {cond : Bool}
    {sargs senv' : List SymVal} {sbufs sbufs' : List SymBuf} {rs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[b]? = some blk) (hTerm : blk.term = .condBr condVar tb tArgs eb eArgs)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepMlKemOps symMap allocaMap blk.ops sargs.reverse sbufs = some (senv', sbufs'))
    (hCond : (symEnvGet senv' condVar).eval bases = .bool cond) (hMatch : SymBufsMatch sbufs m)
    (hNext : ∀ m', SymBufsMatch sbufs' m' →
      if cond then BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop tb ((tArgs.map (symEnvGet senv')).map (SymVal.eval bases)) rs m' arm64BufRawSem
      else BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop eb ((eArgs.map (symEnvGet senv')).map (SymVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem :=
  bufReaches_blk_of_stepMlKemOps hBlk hBases hSym hAlloca hStep hMatch fun m' hM' => by
    simp only [hTerm, evalPromotedTerm, envGet_map_symVal, hCond, Val.asBool, envGetList_map_symVal]
    have hN := hNext m' hM'; cases cond <;> (simp only [↓reduceIte, Bool.false_eq_true] at hN; exact BufFuncMReaches.ret hN)

/-- Step a whole `V4Block` ending in `Term.ret retVars` inside `BufReaches` in one shot. -/
theorem bufReaches_ret_of_stepMlKemOps
    {fn : V4Fn} {Stop : StepOutcome → BufMem → Prop} {b : BlockId} {blk : V4Block} {retVars : List VarId}
    {sargs senv' : List SymVal} {sbufs sbufs' : List SymBuf} {rs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[b]? = some blk) (hTerm : blk.term = .ret retVars)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepMlKemOps symMap allocaMap blk.ops sargs.reverse sbufs = some (senv', sbufs')) (hMatch : SymBufsMatch sbufs m)
    (hRet : ∀ m', SymBufsMatch sbufs' m' → Stop (.ret ((retVars.map (symEnvGet senv')).map (SymVal.eval bases)) rs) m') :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem :=
  bufReaches_blk_of_stepMlKemOps hBlk hBases hSym hAlloca hStep hMatch fun m' hM' => by
    simp only [hTerm, evalPromotedTerm, envGetList_map_symVal]; exact BufFuncMReaches.ret (hRet m' hM')

/-- Fast CPS-strict variants of `bufFuncMReaches_of_stepMlKemOps` and `bufReaches_{br,condBr,ret}_of_stepMlKemOps`. -/
theorem bufFuncMReaches_of_stepMlKemOpsFast {α : Type} {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List SymVal} {sbufs sbufs' : List SymBuf} {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop} {m : BufMem}
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepMlKemOpsFast symMap allocaMap ops senv sbufs = some (senv', sbufs')) (hMatch : SymBufsMatch sbufs m)
    (hCont : ∀ m', SymBufsMatch sbufs' m' → BufFuncMReaches m' (evalPromotedOps symAddr ab tls rest (senv'.map (SymVal.eval bases)) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (ops.map .orig ++ rest) (senv.map (SymVal.eval bases)) regs k) Q arm64BufRawSem :=
  bufFuncMReaches_of_stepMlKemOps hBases hSym hAlloca (stepMlKemOpsFast_eq symMap allocaMap ops senv sbufs ▸ hStep) hMatch hCont

theorem bufReaches_br_of_stepMlKemOpsFast {fn : V4Fn} {Stop : StepOutcome → BufMem → Prop} {b nextBlk : BlockId} {blk : V4Block} {nextArgs : List VarId}
    {sargs senv' : List SymVal} {sbufs sbufs' : List SymBuf} {rs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[b]? = some blk) (hTerm : blk.term = .br nextBlk nextArgs)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepMlKemOpsFast symMap allocaMap blk.ops sargs.reverse sbufs = some (senv', sbufs')) (hMatch : SymBufsMatch sbufs m)
    (hNext : ∀ m', SymBufsMatch sbufs' m' → BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop nextBlk ((nextArgs.map (symEnvGet senv')).map (SymVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem :=
  bufReaches_br_of_stepMlKemOps hBlk hTerm hBases hSym hAlloca (stepMlKemOpsFast_eq symMap allocaMap blk.ops sargs.reverse sbufs ▸ hStep) hMatch hNext

theorem bufReaches_condBr_of_stepMlKemOpsFast {fn : V4Fn} {Stop : StepOutcome → BufMem → Prop} {b tb eb : BlockId} {blk : V4Block}
    {condVar : VarId} {tArgs eArgs : List VarId} {cond : Bool} {sargs senv' : List SymVal} {sbufs sbufs' : List SymBuf} {rs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[b]? = some blk) (hTerm : blk.term = .condBr condVar tb tArgs eb eArgs)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepMlKemOpsFast symMap allocaMap blk.ops sargs.reverse sbufs = some (senv', sbufs'))
    (hCond : (symEnvGet senv' condVar).eval bases = .bool cond) (hMatch : SymBufsMatch sbufs m)
    (hNext : ∀ m', SymBufsMatch sbufs' m' →
      if cond then BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop tb ((tArgs.map (symEnvGet senv')).map (SymVal.eval bases)) rs m' arm64BufRawSem
      else BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop eb ((eArgs.map (symEnvGet senv')).map (SymVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem :=
  bufReaches_condBr_of_stepMlKemOps hBlk hTerm hBases hSym hAlloca (stepMlKemOpsFast_eq symMap allocaMap blk.ops sargs.reverse sbufs ▸ hStep) hCond hMatch hNext

theorem bufReaches_ret_of_stepMlKemOpsFast {fn : V4Fn} {Stop : StepOutcome → BufMem → Prop} {b : BlockId} {blk : V4Block} {retVars : List VarId}
    {sargs senv' : List SymVal} {sbufs sbufs' : List SymBuf} {rs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[b]? = some blk) (hTerm : blk.term = .ret retVars)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepMlKemOpsFast symMap allocaMap blk.ops sargs.reverse sbufs = some (senv', sbufs')) (hMatch : SymBufsMatch sbufs m)
    (hRet : ∀ m', SymBufsMatch sbufs' m' → Stop (.ret ((retVars.map (symEnvGet senv')).map (SymVal.eval bases)) rs) m') :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem :=
  bufReaches_ret_of_stepMlKemOps hBlk hTerm hBases hSym hAlloca (stepMlKemOpsFast_eq symMap allocaMap blk.ops sargs.reverse sbufs ▸ hStep) hMatch hRet

/-- Step `n` straight-line `Term.br` blocks in one shot via `runBrChain`. -/
theorem bufReaches_runBrChain {fn : V4Fn} {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} :
    ∀ (n : Nat) {b bEnd : BlockId} {sargs sargsEnd : List SymVal} {sbufs sbufsEnd : List SymBuf} {m : BufMem},
      (∀ i sb, sbufs[i]? = some sb → sb.base = bases i) →
      (∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s)) →
      (∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot)) →
      runBrChain fn symMap allocaMap n b sargs sbufs = some (bEnd, sargsEnd, sbufsEnd) → SymBufsMatch sbufs m →
      (∀ m', SymBufsMatch sbufsEnd m' → BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop bEnd (sargsEnd.map (SymVal.eval bases)) rs m' arm64BufRawSem) →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem
  | 0, _, _, _, _, _, _, m, _, _, _, hRun, hMatch, hNext => by cases hRun; exact hNext m hMatch
  | n + 1, b, _, sargs, _, sbufs, _, m, hBases, hSym, hAlloca, hRun, hMatch, hNext => by
      simp only [runBrChain, Option.bind_eq_some_iff] at hRun; rcases hRun with ⟨⟨b1, sargs1, sbufs1⟩, hStep, hRest⟩
      dsimp only [stepBlockBrFast] at hStep; cases hBlk : fn.blocks[b]? with
      | none => rw [hBlk] at hStep; cases hStep
      | some blk =>
          rw [hBlk] at hStep; dsimp only at hStep; cases hTerm : blk.term <;> rw [hTerm] at hStep <;> try cases hStep
          rename_i nextBlk nextArgs; simp only [Option.map_eq_some_iff] at hStep; rcases hStep with ⟨⟨senv', sbufs'⟩, hOps, hEq⟩; cases hEq
          exact bufReaches_br_of_stepMlKemOpsFast hBlk hTerm hBases hSym hAlloca hOps hMatch
            fun m1 hM1 => bufReaches_runBrChain n (stepMlKemOpsFast_preserves_bases hOps hBases) hSym hAlloca hRest hM1 hNext

/-! ### `keptAllocaPlan`, Block-Equality Transport, & Tier-2 Bridge Helpers -/

/-- `Mem2RegPlan` keeping the full `sz`-byte stack frame (slot `0`) in memory. -/
@[expose] def keptAllocaPlan (sz : Nat) : Mem2RegPlan := { kept := [{ slot := 0, off := 0, len := sz }] }

theorem promoteFn_keptAllocaPlan_blocks (fn : V4Fn) (sz : Nat) :
    (promoteFn fn Mem2RegPlan.empty).blocks = (promoteFn fn (keptAllocaPlan sz)).blocks := by
  simp only [promoteFn, promoteBlock, entryAbsAt, keptAllocaPlan, Mem2RegPlan.empty]

/-- Transport `BufReaches` across two `PromotedFn`s with identical `.blocks`. -/
theorem bufReaches_of_blocks_eq {pfn₁ pfn₂ : PromotedFn} (hBlocks : pfn₁.blocks = pfn₂.blocks)
    {Stop : StepOutcome → BufMem → Prop} {b : BlockId} {vs : List Val} {rs : RegEnv} {m : BufMem} {raw : BufRawSem}
    (h : BufReaches pfn₁ symAddr ab tls Stop b vs rs m raw) : BufReaches pfn₂ symAddr ab tls Stop b vs rs m raw := by
  induction h with
  | done b vs rs m h => exact .done b vs rs m h
  | stepMid b vs rs m Mid hStep hRet _ ih => refine .stepMid b vs rs m Mid ?_ hRet ih; simpa [evalPromotedBlockStep, hBlocks] using hStep

theorem bufReaches_keptAllocaPlan {fn : V4Fn} {sz : Nat} {Stop : StepOutcome → BufMem → Prop} {b : BlockId} {vs : List Val} {rs : RegEnv} {m : BufMem}
    (h : BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b vs rs m arm64BufRawSem) :
    BufReaches (promoteFn fn (keptAllocaPlan sz)) symAddr ab tls Stop b vs rs m arm64BufRawSem :=
  bufReaches_of_blocks_eq (promoteFn_keptAllocaPlan_blocks fn sz) h

theorem evalPromotedOps_append_bind {α : Type} (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ops : List Op) (rest : List PromotedOp) (env : List Val) (regs : RegEnv) (k : List Val → RegEnv → FuncM α) :
    evalPromotedOps symAddr ab tls (ops.map .orig ++ rest) env regs k =
      (evalPromotedOps symAddr ab tls (ops.map .orig) env regs (fun e r => .ret (e, r))).bind (fun p => evalPromotedOps symAddr ab tls rest p.1 p.2 k) := by
  induction ops generalizing env regs with
  | nil => rfl
  | cons op tl ih => simp only [List.map_cons, List.cons_append, evalPromotedOps]; cases op <;> simp only [FuncM.bind] <;> first | exact ih _ _ | (congr 1; funext _; exact ih _ _)

/-- Lift a `stepMlKemOpsFast` prefix directly into Tier-2 `arm64WpFuncM` (for blocks with external calls). -/
theorem arm64WpFuncM_of_stepMlKemOpsFast {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {onExit : ProcessOutcome → Prop}
    {Q : α → SepProp} {Qtail : List Val → SepProp} {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List SymVal} {sbufs sbufs' : List SymBuf} {m : BufMem} {F : SepProp} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepMlKemOpsFast symMap allocaMap ops senv sbufs = some (senv', sbufs')) (hMatch : SymBufsMatch sbufs m)
    (hCont : ∀ m', SymBufsMatch sbufs' m' → (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (senv'.map (SymVal.eval bases)) regs k)) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest) (senv.map (SymVal.eval bases)) regs k) := by
  rw [evalPromotedOps_append_bind]; dsimp only [arm64WpFuncM]; rw [wpFuncM_bind arm64V4Arch envCtx cfg (fun o _ => onExit o)]
  have hReach : BufFuncMReaches m (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ []) (senv.map (SymVal.eval bases)) regs (fun e r => .ret (e, r)))
      (fun p m' => p = (senv'.map (SymVal.eval bases), regs) ∧ SymBufsMatch sbufs' m') arm64BufRawSem :=
    bufFuncMReaches_of_stepMlKemOpsFast hBases hSym hAlloca hStep hMatch fun m' hM' => BufFuncMReachesAux.ret ⟨rfl, hM'⟩
  rw [List.append_nil] at hReach; exact wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o) hReach fun _ m' ⟨hp, hM'⟩ => by subst hp; exact hCont m' hM'

section WpOpsUninit
variable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
  {rest : List Op} {env : List Val} {k : List Val → SepProp}

/-- Reusable erased `wpOps` uninit-prefix steppers for block-0 stack-probe/zero-init prologues. -/
theorem wpOps_cons_pure_arm64 {op : CorePureOp} {argVars : List VarId} {P : SepProp}
    (h : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (evalCorePureOp envCtx.symAddr ab cfg.tlsBase op (envGetList env argVars) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure op argVars :: rest) env k := by
  dsimp only [wpOps, wpOp]; cases op with
  | bin bop _ => by_cases hd : bop.isDiv <;> simp only [hd, ↓reduceIte, arm64V4Arch.emitLeak_erased, arm64V4Arch.logic.emp_sepConj] <;> exact h
  | _ => exact h

theorem wpOps_cons_pure_val_arm64 {op : CorePureOp} {argVars : List VarId} {P : SepProp}
    (v : Val) (hv : evalCorePureOp envCtx.symAddr ab cfg.tlsBase op (envGetList env argVars) = v)
    (h : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (v :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure op argVars :: rest) env k := by
  rw [← hv] at h; exact wpOps_cons_pure_arm64 h

theorem wpOps_cons_load_materialize_arm64 {w : MemW} {addrVar : VarId} {uAddr : BitVec 64} {uLen : Nat} {R : SepProp}
    (h : ∀ bs : List (BitVec 8), bs.length = uLen → (ptsTo uAddr .full bs ∗ R) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k) :
    (ptsToUninit uAddr uLen ∗ R) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k :=
  wpOp_load_materialize_uninit arm64V4Arch envCtx cfg ab onExit w addrVar env (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) uAddr uLen R h

theorem wpOps_cons_store_uninit_arm64 {w : MemW} {addrVar valVar : VarId} {P : SepProp} {addr : BitVec 64} {v : Val}
    (hAddr : (envGet env addrVar).as64 = addr) (hVal : envGet env valVar = v)
    (hK : (P ∗ ptsTo addr .full (Val.encodeLE w v)) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToUninit addr w.bytes ∗ P) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k := by
  have h := wpOp_store_intro_uninit arm64V4Arch .erased envCtx cfg ab onExit w addrVar valVar env
    (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) (P := P) (by rw [hAddr, hVal]; exact hK)
  dsimp only at h; rw [arm64V4Arch.emitLeak_erased, arm64V4Arch.logic.emp_sepConj, hAddr] at h; exact h

end WpOpsUninit

end MasterTheorems

/-! ## 6. Reduction Smoke Tests -/

private example (sp : BitVec 64) (v0 v1 v2 : BitVec 128) :
    let buf0 : SymBuf := { base := sp, len := 64, chunk16 := some (fun k => if k == 0 then v0 else v1) }
    let ops : List Op := [
      .pure (.allocaAddr 0 0) [], .pure (.allocaAddr 0 16) [],
      .load .w128 1, .load .w128 1, .isaRaw 0x0330 [1, 0], .isaRaw 0x03b2 [0, 2, 1], .store .w128 5 0, .load .w128 5 ]
    stepMlKemOpsFast (fun _ => none) (fun s => if s == 0 then some (.ptr 0 0) else none) ops [.val (.v128 v2)] [buf0] =
      some ([.val (.v128 (simdMls8h (simdAdd8h v0 v1) v0 v1)), .val (.v128 (simdMls8h (simdAdd8h v0 v1) v0 v1)),
             .val (.v128 (simdAdd8h v0 v1)), .val (.v128 v1), .val (.v128 v0), .ptr 0 16, .ptr 0 0, .val (.v128 v2)],
            [{ buf0 with cache16 := [(0, simdMls8h (simdAdd8h v0 v1) v0 v1)] }]) := rfl

end

end LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim
