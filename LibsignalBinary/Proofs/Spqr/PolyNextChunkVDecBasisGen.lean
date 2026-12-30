/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V5.MidProg.Rules
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecBase
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecEnum -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecTables -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Spqr.PolyInterpPrep
import LibsignalBinary.Proofs.Spqr.PolyInterp
import LibsignalBinary.Proofs.Spqr.PolyNextChunkPure
import GeneratedLean.VDec.SpqrV5PolyNextChunkDecomp
import LibsignalBinary.Proofs.Common.FastSep

/-!
# SPQR v1.6.0 `PolyEncoder::next_chunk` V5 General-`N` Basis Generation (`B80..B82`, `B155..B183 → B104`)

Proves the general-`N` Lagrange basis path (`n ≥ 2`, `n ∉ {3, 5, 30, 34, 36}`):
1. Allocates `ones : Vec<Pt>` (`B80`) and builds `ones = pts.map (fun pt => { x := pt.x, y := 1 })`
   via the 16-wide (`B157..B159`), 4-wide (`B160..B161`), and scalar (`B162..B163`) loops.
2. Restores `OnesSimdSlots` (`B165`), allocates `basis : Vec<Poly>` (`B164..B169`), runs the
   `lagrange_interpolate_prepare` + `lagrange_interpolate_complete` + head-strip loop (`B170..B182`),
   frees `ones`, allocates `sumBuf`, and joins `BasisDoneCont` at `B104` (`B183`).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecBasisGen
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_zero ptsToUninit_add
  sepConj_emp emp_sepConj sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  bupd_intro bupd_mono bupd_frame_l bupd_frame_r bupd_sepConj
  pure_sepConj_intro_left pure_sepConj_elim_left sepExists_elim sepExists_intro
  length_leBytes16 length_leBytes32 length_leBytes64 length_leBytes128
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalSpqrV1 (GF16 Pt Poly PolyEncoder)
open LibsignalBinary.Proofs.Spqr.Defs (
  gf16ListLeBytes gf16ListLeBytes_length ptListLeBytes ptListLeBytes_length
  PolyOwn PolySliceOwn
)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (
  SpqrOnceStorageInv SpqrCpuStorageHwReady spqrOnceStorageInv_of_ready
)
open LibsignalBinary.Proofs.Spqr.PolyInterpPrep (
  polyLagrangePrepVal polyLagrangePrepVal_length PolyLagrangePrepRawPost
)
open LibsignalBinary.Proofs.Spqr.PolyInterp (
  polyLagrangeCompVal polyLagrangeCompVal_length
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkPure (
  polyLagrangePtVal polyLagrangePtVal_length completeBasisPolys enumeratePts_length
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecBase (
  pnCtx pnExt pnRegsOfGpr pnV4GprSpec pnRetPost
  pnExt_noAlloc pnExt_alloc pnExt_dealloc pnExt_memcpy pnExt_lagrangePrep pnExt_lagrangeComp
  SimdRegsOk simdRegsOk_of_preserveLow64 bv_add_ofNat_add ptsTo_u64_pair polySliceOwn_append
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecEnum (
  pack4h pack8h lane16 pack8h_lane16 pack4h_lane16
  eq_pack8h_of_lane16 trunc64_eq_pack4h_of_lane16
  leBytes32_bvInsertBits_16
  leBytes128_interleave_8h leBytes64_interleave_4h
  enumeratePts_append ptListLeBytes_append
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecTables (
  basisMaxPhysCost basisMaxSlotsCost BasisDoneCont
  ptsToU64_weaken_uninit ptsToU64_3_weaken_uninit polyOwn_of_exact
)
open ProofLib.V4 (Val bvInsertBits)

/-! ## 0. Private `@[local prog_isa_raw]` Rules for NEON Gather & ST2 Interleave -/

private def insElem16 (vd vn : BitVec 128) (dst src : Nat) : BitVec 128 :=
  (vd &&& ~~~(0xffff#128 <<< (dst * 16))) ||| (getSimdLane vn 16 src <<< (dst * 16))

private def insGpr16 (vd : BitVec 128) (w : BitVec 64) (dst : Nat) : BitVec 128 :=
  (vd &&& ~~~(0xffff#128 <<< (dst * 16))) ||| ((w.zeroExtend 128 &&& 0xffff#128) <<< (dst * 16))

section LocalRawRules
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V5

variable {A : V4Arch SepProp} [HasArm64Raw A] {envCtx : A.EnvCtx} {cfg : A.CallCfg}
  {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
  {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}

@[local prog_isa_raw 0xa22]
private theorem wpOps_isaRaw_laneInsert32_2 {vt : BitVec 128} {v : BitVec 32}
    (hIns : envGetList env argVars = [.v128 vt, .int .w32 v])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (setSimdLane vt 32 2 (v.zeroExtend 128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0xa22 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_simd_eval1 (by decide) (by decide) rfl hIns (by
    change arm64RawSimdEval (SimdRawKey.simdLaneInsert .w32 2#4).toRawId [.v128 vt, .int .w32 v] = _
    simp [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, W.bits]) hCont

@[local prog_isa_raw 0x1664]
private theorem wpOps_isaRaw_insElem16_1_2 {vd vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vd, .v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (insElem16 vd vn 1 2) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x1664 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_simd_eval1 (by decide) (by decide) rfl hIns (by
    change arm64RawSimdEval (SimdRawKey.insDup true true 6#5 4#4).toRawId [.v128 vd, .v128 vn] = _
    simp only [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, insElem16]
    have hk : simdInsDupKind? true true 6#5 4#4 = some .insElem := by decide
    have he : simdInsDupEsize 6#5 = 16 := by decide
    have hd : simdInsDupDstIdx 6#5 = 1 := by decide
    simp [hk, he, hd]) hCont

@[local prog_isa_raw 0x16a8]
private theorem wpOps_isaRaw_insElem16_2_4 {vd vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vd, .v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (insElem16 vd vn 2 4) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x16a8 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_simd_eval1 (by decide) (by decide) rfl hIns (by
    change arm64RawSimdEval (SimdRawKey.insDup true true 10#5 8#4).toRawId [.v128 vd, .v128 vn] = _
    simp only [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, insElem16]
    have hk : simdInsDupKind? true true 10#5 8#4 = some .insElem := by decide
    have he : simdInsDupEsize 10#5 = 16 := by decide
    have hd : simdInsDupDstIdx 10#5 = 2 := by decide
    simp [hk, he, hd]) hCont

@[local prog_isa_raw 0x16ec]
private theorem wpOps_isaRaw_insElem16_3_6 {vd vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vd, .v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (insElem16 vd vn 3 6) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x16ec argVars :: rest) env k :=
  wpOps_isaRaw_arm64_simd_eval1 (by decide) (by decide) rfl hIns (by
    change arm64RawSimdEval (SimdRawKey.insDup true true 14#5 12#4).toRawId [.v128 vd, .v128 vn] = _
    simp only [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, insElem16]
    have hk : simdInsDupKind? true true 14#5 12#4 = some .insElem := by decide
    have he : simdInsDupEsize 14#5 = 16 := by decide
    have hd : simdInsDupDstIdx 14#5 = 3 := by decide
    simp [hk, he, hd]) hCont

@[local prog_isa_raw 0x1764]
private theorem wpOps_isaRaw_insElem16_5_2 {vd vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vd, .v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (insElem16 vd vn 5 2) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x1764 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_simd_eval1 (by decide) (by decide) rfl hIns (by
    change arm64RawSimdEval (SimdRawKey.insDup true true 22#5 4#4).toRawId [.v128 vd, .v128 vn] = _
    simp only [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, insElem16]
    have hk : simdInsDupKind? true true 22#5 4#4 = some .insElem := by decide
    have he : simdInsDupEsize 22#5 = 16 := by decide
    have hd : simdInsDupDstIdx 22#5 = 5 := by decide
    simp [hk, he, hd]) hCont

@[local prog_isa_raw 0x17a8]
private theorem wpOps_isaRaw_insElem16_6_4 {vd vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vd, .v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (insElem16 vd vn 6 4) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x17a8 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_simd_eval1 (by decide) (by decide) rfl hIns (by
    change arm64RawSimdEval (SimdRawKey.insDup true true 26#5 8#4).toRawId [.v128 vd, .v128 vn] = _
    simp only [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, insElem16]
    have hk : simdInsDupKind? true true 26#5 8#4 = some .insElem := by decide
    have he : simdInsDupEsize 26#5 = 16 := by decide
    have hd : simdInsDupDstIdx 26#5 = 6 := by decide
    simp [hk, he, hd]) hCont

@[local prog_isa_raw 0x14e3]
private theorem wpOps_isaRaw_insGpr16_3 {vd : BitVec 128} {w : BitVec 64}
    (hIns : envGetList env argVars = [.v128 vd, .int .w64 w])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (insGpr16 vd w 3) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x14e3 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_simd_eval1 (by decide) (by decide) rfl hIns (by
    change arm64RawSimdEval (SimdRawKey.insDup true false 14#5 3#4).toRawId [.v128 vd, .int .w64 w] = _
    simp only [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, insGpr16]
    have hk : simdInsDupKind? true false 14#5 3#4 = some .insGpr := by decide
    have he : simdInsDupEsize 14#5 = 16 := by decide
    have hd : simdInsDupDstIdx 14#5 = 3 := by decide
    simp [hk, he, hd]) hCont

@[local prog_isa_raw 0x15e3]
private theorem wpOps_isaRaw_insGpr16_7 {vd : BitVec 128} {w : BitVec 64}
    (hIns : envGetList env argVars = [.v128 vd, .int .w64 w])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (insGpr16 vd w 7) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x15e3 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_simd_eval1 (by decide) (by decide) rfl hIns (by
    change arm64RawSimdEval (SimdRawKey.insDup true false 30#5 3#4).toRawId [.v128 vd, .int .w64 w] = _
    simp only [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, insGpr16]
    have hk : simdInsDupKind? true false 30#5 3#4 = some .insGpr := by decide
    have he : simdInsDupEsize 30#5 = 16 := by decide
    have hd : simdInsDupDstIdx 30#5 = 7 := by decide
    simp [hk, he, hd]) hCont

@[local prog_isa_raw 0xbd0]
private theorem wpOps_isaRaw_st2_8h_0 {v0 v1 : BitVec 128}
    (hIns : envGetList env argVars = [.v128 v0, .v128 v1])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (simdInterleaveChunkVals true 1#2 2 v0 v1 0#128 0#128 0) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0xbd0 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_simd_eval1 (by decide) (by decide) rfl hIns (by
    change arm64RawSimdEval (SimdRawKey.simdInterleave true 1#2 0#2 0#2).toRawId [.v128 v0, .v128 v1] = _
    simp [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, simdMultiStructValid]) hCont

@[local prog_isa_raw 0xbd1]
private theorem wpOps_isaRaw_st2_8h_1 {v0 v1 : BitVec 128}
    (hIns : envGetList env argVars = [.v128 v0, .v128 v1])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (simdInterleaveChunkVals true 1#2 2 v0 v1 0#128 0#128 1) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0xbd1 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_simd_eval1 (by decide) (by decide) rfl hIns (by
    change arm64RawSimdEval (SimdRawKey.simdInterleave true 1#2 0#2 1#2).toRawId [.v128 v0, .v128 v1] = _
    simp [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, simdMultiStructValid]) hCont

@[local prog_isa_raw 0xb90]
private theorem wpOps_isaRaw_st2_4h_0 {v0 v1 : BitVec 128}
    (hIns : envGetList env argVars = [.v128 v0, .v128 v1])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (simdInterleaveChunkVals false 1#2 2 v0 v1 0#128 0#128 0) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0xb90 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_simd_eval1 (by decide) (by decide) rfl hIns (by
    change arm64RawSimdEval (SimdRawKey.simdInterleave false 1#2 0#2 0#2).toRawId [.v128 v0, .v128 v1] = _
    simp [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, simdMultiStructValid]) hCont

@[local prog_isa_raw 0xb91]
private theorem wpOps_isaRaw_st2_4h_1 {v0 v1 : BitVec 128}
    (hIns : envGetList env argVars = [.v128 v0, .v128 v1])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (simdInterleaveChunkVals false 1#2 2 v0 v1 0#128 0#128 1) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0xb91 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_simd_eval1 (by decide) (by decide) rfl hIns (by
    change arm64RawSimdEval (SimdRawKey.simdInterleave false 1#2 0#2 1#2).toRawId [.v128 v0, .v128 v1] = _
    simp [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, simdMultiStructValid]) hCont

end LocalRawRules

public section

/-! ## 1. Pure `completeOnes`, `OnesSimdSlots`, & NEON Gather Algebra -/

/-- `[{x := start, y := 1}, ..., {x := start + m - 1, y := 1}]`. -/
@[expose] def completeOnes (start : Nat) : Nat → List Pt
  | 0 => []
  | m + 1 => { x := GF16.new (BitVec.ofNat 16 start), y := GF16.ONE } :: completeOnes (start + 1) m

theorem completeOnes_length : ∀ (start m : Nat), (completeOnes start m).length = m
  | _, 0 => rfl
  | s, m + 1 => by simp [completeOnes, completeOnes_length (s + 1) m]

theorem enumeratePts_map_ones :
    ∀ (start : Nat) (ys : List GF16),
      (PolyEncoder.enumeratePts start ys).map (fun pt => { x := pt.x, y := GF16.ONE }) =
        completeOnes start ys.length
  | _, [] => rfl
  | s, _ :: rest => by simp [PolyEncoder.enumeratePts, completeOnes, enumeratePts_map_ones (s + 1) rest]

theorem completeOnes_append :
    ∀ (start a b : Nat),
      completeOnes start (a + b) = completeOnes start a ++ completeOnes (start + a) b
  | _, 0, _ => by simp [completeOnes]
  | s, a + 1, b => by
    simp only [Nat.succ_add, completeOnes, List.cons_append,
      completeOnes_append (s + 1) a b, show s + 1 + a = s + (a + 1) by omega]

/-- Stack-saved NEON `{v2, v3=1.8h}` at `[ab 0 + 208..240]` and `{v0, v1=1.4h}` at `[ab 0 + 240..272]`. -/
@[expose] def OnesSimdSlots (a0 : BitVec 64) : SepProp :=
  (∃ₛ q0 : BitVec 128, ptsToU128 (a0 + 208#64) .full q0) ∗
  ptsToU128 (a0 + 224#64) .full (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16) ∗
  (∃ₛ q2 : BitVec 128, ptsToU128 (a0 + 240#64) .full q2) ∗
  ptsToU128 (a0 + 256#64) .full (pack4h 1#16 1#16 1#16 1#16)

private theorem ptsTo_u128_pair64 (addr : BitVec 64) (lo hi : BitVec 64) :
    ptsToU128 addr .full (hi ++ lo) = (ptsToU64 addr .full lo ∗ ptsToU64 (addr + 8#64) .full hi) := by
  have hbytes : leBytes128 (hi ++ lo) = leBytes64 lo ++ leBytes64 hi := by
    simp only [leBytes128, leBytes64, List.cons_append, List.nil_append]
    repeat' apply congrArg₂ List.cons
    all_goals try rfl
    all_goals
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hb, decide_true, Bool.true_and]
      simp [show b < 64 by omega, show 8 + b < 64 by omega, show 16 + b < 64 by omega,
        show 24 + b < 64 by omega, show 32 + b < 64 by omega, show 40 + b < 64 by omega,
        show 48 + b < 64 by omega, show 56 + b < 64 by omega,
        show ¬ (64 + b < 64) by omega, show ¬ (64 + (8 + b) < 64) by omega,
        show ¬ (64 + (16 + b) < 64) by omega, show ¬ (64 + (24 + b) < 64) by omega,
        show ¬ (64 + (32 + b) < 64) by omega, show ¬ (64 + (40 + b) < 64) by omega,
        show ¬ (64 + (48 + b) < 64) by omega, show ¬ (64 + (56 + b) < 64) by omega]
  unfold ptsToU128 ptsToU64
  rw [hbytes, ptsTo_append (by simp), length_leBytes64]

private theorem mask16_getLsbD (m : Nat) :
    (0xffff#128 : BitVec 128).getLsbD m = decide (m < 16) := by
  by_cases h128 : m < 128
  · have : ∀ k : Fin 128, (0xffff#128 : BitVec 128).getLsbD k.val = decide (k.val < 16) := by decide
    exact this ⟨m, h128⟩
  · rw [BitVec.getLsbD_of_ge 0xffff#128 m (by omega)]
    simp [show ¬ (m < 16) by omega]

private theorem mask16_getElem (m : Nat) (hm : m < 128) :
    (0xffff#128 : BitVec 128)[m] = decide (m < 16) := by
  rw [← BitVec.getLsbD_eq_getElem hm]; exact mask16_getLsbD m

private theorem lane16_insElem16 (vd vn : BitVec 128) (dst src i : Nat) (hi : i < 8) :
    lane16 (insElem16 vd vn dst src) i =
      if i = dst then lane16 vn src else lane16 vd i := by
  unfold insElem16
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [lane16, getSimdLane, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    hk, decide_true, Bool.true_and]
  by_cases hid : i = dst
  · subst hid
    simp [show i * 16 + k < 128 by omega, show ¬ (i * 16 + k < i * 16) by omega,
      show i * 16 + k - i * 16 = k by omega, mask16_getLsbD, hk]
  · simp only [hid, ↓reduceIte]
    by_cases hlt : i * 16 + k < dst * 16
    · simp [show i * 16 + k < 128 by omega, hlt, hk]
    · simp [show i * 16 + k < 128 by omega, hlt, mask16_getLsbD,
        show ¬ (i * 16 + k - dst * 16 < 16) by omega, hk]

private theorem lane16_insGpr16 (vd : BitVec 128) (w : BitVec 64) (x : BitVec 16)
    (hw : ∀ k < 16, w.getLsbD k = x.getLsbD k) (dst i : Nat) (hi : i < 8) :
    lane16 (insGpr16 vd w dst) i =
      if i = dst then x else lane16 vd i := by
  unfold insGpr16
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [lane16, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    hk, decide_true, Bool.true_and]
  by_cases hid : i = dst
  · subst hid
    simp only [show i * 16 + k < 128 by omega, show ¬ (i * 16 + k < i * 16) by omega,
      show i * 16 + k - i * 16 = k by omega, mask16_getLsbD, hk,
      show k < 128 by omega, decide_true, Bool.not_true, Bool.and_false, Bool.false_or,
      Bool.true_and, Bool.and_true, decide_false, Bool.not_false]
    exact hw k hk
  · simp only [hid, ↓reduceIte]
    by_cases hlt : i * 16 + k < dst * 16
    · simp [show i * 16 + k < 128 by omega, hlt, hk]
    · simp [show i * 16 + k < 128 by omega, hlt, mask16_getLsbD,
        show ¬ (i * 16 + k - dst * 16 < 16) by omega, hk]

private theorem lane16_bvInsertBits_64_16 (old vn : BitVec 128) (i : Nat) (hi : i < 8) :
    lane16 (bvInsertBits 64 16 old vn) i =
      if i = 4 then lane16 vn 0 else lane16 old i := by
  change lane16 (old &&& ~~~(0xffff#128 <<< 64) ||| (vn &&& 0xffff#128) <<< 64) i = _
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [lane16, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    hk, decide_true, Bool.true_and]
  by_cases hi4 : i = 4
  · subst hi4
    simp [show 4 * 16 + k < 128 by omega, show ¬ (4 * 16 + k < 64) by omega,
      show 4 * 16 + k - 64 = k by omega, mask16_getLsbD, hk]
  · simp only [hi4, ↓reduceIte]
    by_cases hlt : i * 16 + k < 64
    · simp [show i * 16 + k < 128 by omega, hlt, hk]
    · simp [show i * 16 + k < 128 by omega, hlt, mask16_getLsbD,
        show ¬ (i * 16 + k - 64 < 16) by omega, hk]

private theorem mask32_getLsbD (m : Nat) :
    (0xffffffff#128 : BitVec 128).getLsbD m = decide (m < 32) := by
  by_cases h128 : m < 128
  · have : ∀ k : Fin 128, (0xffffffff#128 : BitVec 128).getLsbD k.val = decide (k.val < 32) := by decide
    exact this ⟨m, h128⟩
  · rw [BitVec.getLsbD_of_ge 0xffffffff#128 m (by omega)]
    simp [show ¬ (m < 32) by omega]

private theorem lane16_setSimdLane32_2 (old : BitVec 128) (x y : BitVec 16) (i : Nat) (hi : i < 8) :
    lane16 (setSimdLane old 32 2 ((y ++ x).zeroExtend 128)) i =
      if i = 4 then x else if i = 5 then y else lane16 old i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [lane16, setSimdLane, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    hk, decide_true, Bool.true_and]
  by_cases hi4 : i = 4
  · subst hi4
    have hstep : ((old.getLsbD (4 * 16 + k) &&
        !(0xffffffff#128 : BitVec 128).getLsbD k ||
        (y ++ x).getLsbD k && (0xffffffff#128 : BitVec 128).getLsbD k)) = x.getLsbD k := by
      simp only [mask32_getLsbD, show k < 32 by omega, decide_true, Bool.not_true,
        Bool.and_false, Bool.false_or, Bool.and_true]
      rw [BitVec.getLsbD_append]; simp [hk]
    simpa [show 4 * 16 + k < 128 by omega, show ¬ (4 * 16 + k < 2 * 32) by omega,
      show 4 * 16 + k - 2 * 32 = k by omega, show k < 128 by omega, show k < 32 by omega,
      show ((1#128 <<< 32) - 1#128 : BitVec 128) = 0xffffffff#128 by decide, hk] using hstep
  · by_cases hi5 : i = 5
    · subst hi5
      have hstep : ((old.getLsbD (5 * 16 + k) &&
          !(0xffffffff#128 : BitVec 128).getLsbD (16 + k) ||
          (y ++ x).getLsbD (16 + k) && (0xffffffff#128 : BitVec 128).getLsbD (16 + k))) = y.getLsbD k := by
        simp only [mask32_getLsbD, show 16 + k < 32 by omega, decide_true, Bool.not_true,
          Bool.and_false, Bool.false_or, Bool.and_true]
        rw [BitVec.getLsbD_append]; simp [show ¬ (16 + k < 16) by omega, show 16 + k - 16 = k by omega]
      simpa [hi4, show 5 * 16 + k < 128 by omega, show ¬ (5 * 16 + k < 2 * 32) by omega,
        show 5 * 16 + k - 2 * 32 = 16 + k by omega, show 16 + k < 128 by omega, show 16 + k < 32 by omega,
        show ((1#128 <<< 32) - 1#128 : BitVec 128) = 0xffffffff#128 by decide, hk] using hstep
    · simp only [hi4, hi5, ↓reduceIte]
      by_cases hlt : i * 16 + k < 2 * 32
      · simp [show i * 16 + k < 128 by omega, hlt, hk]
      · simp [show i * 16 + k < 128 by omega, hlt, mask32_getLsbD,
          show ¬ (i * 16 + k - 2 * 32 < 32) by omega, hk]

private theorem lane16_zext64_pack4h (a0 a1 a2 a3 : BitVec 16) (i : Nat) (hi : i < 4) :
    lane16 ((pack4h a0 a1 a2 a3).truncate 64 |>.zeroExtend 128) i =
      match i with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3 := by
  have h1 : lane16 ((pack4h a0 a1 a2 a3).truncate 64 |>.zeroExtend 128) i = lane16 (pack4h a0 a1 a2 a3) i := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [lane16, BitVec.truncate_eq_setWidth, BitVec.getLsbD_ushiftRight, hk,
      show i * 16 + k < 64 by omega, show i * 16 + k < 128 by omega]
  rw [h1]
  have hp := pack4h_lane16 a0 a1 a2 a3
  rcases i with _ | _ | _ | _ | i <;> (try omega) <;> simp [hp]

private theorem gather4h_v5_eq (x0 y0 x1 y1 x2 y2 x3 : BitVec 16) :
    let v0 := setSimdLane ((pack4h x0 y0 x1 y1).truncate 64 |>.zeroExtend 128)
      32 2 ((y2 ++ x2).zeroExtend 128)
    let v1 := v0 ||| v0
    let v2 := insElem16 v1 v0 1 2
    let v3 := insElem16 v2 v0 2 4
    let w := (BitVec.signExtend 32 x3).zeroExtend 64
    let v4 := insGpr16 v3 w 3
    v4.truncate 64 = (pack4h x0 x1 x2 x3).truncate 64 := by
  intro v0 v1 v2 v3 w v4
  have hw : ∀ k < 16, w.getLsbD k = x3.getLsbD k := by
    intro k hk
    have h1 : w.getLsbD k = (BitVec.signExtend 32 x3).getLsbD k := by
      simp [w, show k < 64 by omega]
    rw [h1, BitVec.getLsbD_signExtend]; simp [hk, show k < 32 by omega]
  have hlane : ∀ i < 4, lane16 v4 i = match i with | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3 := by
    intro i hi
    have hi8 : i < 8 := by omega
    rw [show v4 = insGpr16 v3 w 3 from rfl, lane16_insGpr16 v3 w x3 hw 3 i hi8]
    by_cases h3 : i = 3
    · subst h3; simp
    · simp only [h3, ↓reduceIte]
      rw [show v3 = insElem16 v2 v0 2 4 from rfl, lane16_insElem16 v2 v0 2 4 i hi8]
      by_cases h2 : i = 2
      · subst h2; dsimp only [v0]; rw [lane16_setSimdLane32_2 _ _ _ 4 (by omega)]; rfl
      · simp only [h2, ↓reduceIte]
        rw [show v2 = insElem16 v1 v0 1 2 from rfl, lane16_insElem16 v1 v0 1 2 i hi8]
        by_cases h1 : i = 1
        · subst h1; simp only [↓reduceIte]; dsimp only [v0]
          rw [lane16_setSimdLane32_2 _ _ _ 2 (by omega)]
          simp only [show (2 : Nat) ≠ 4 by omega, show (2 : Nat) ≠ 5 by omega, ↓reduceIte,
            lane16_zext64_pack4h _ _ _ _ 2 (by omega)]
        · have h0 : i = 0 := by omega
          subst h0; simp only [h1, ↓reduceIte]; dsimp only [v1]; rw [BitVec.or_self]; dsimp only [v0]
          rw [lane16_setSimdLane32_2 _ _ _ 0 (by omega)]
          simp only [show (0 : Nat) ≠ 4 by omega, show (0 : Nat) ≠ 5 by omega, ↓reduceIte,
            lane16_zext64_pack4h _ _ _ _ 0 (by omega)]
  exact trunc64_eq_pack4h_of_lane16 (hlane 0 (by omega)) (hlane 1 (by omega)) (hlane 2 (by omega)) (hlane 3 (by omega))

private theorem gather8h_v5_eq (x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 : BitVec 16) :
    let q0 := pack8h x0 y0 x1 y1 x2 y2 x3 y3
    let q1 := q0 ||| q0
    let vm := setSimdLane ((pack4h x4 y4 x5 y5).truncate 64 |>.zeroExtend 128)
      32 2 ((y6 ++ x6).zeroExtend 128)
    let s1 := insElem16 q1 q1 1 2
    let s2 := insElem16 s1 q0 2 4
    let s3 := insElem16 s2 q0 3 6
    let s4 := bvInsertBits 64 16 s3 vm
    let s5 := insElem16 s4 vm 5 2
    let s6 := insElem16 s5 vm 6 4
    let w := (BitVec.signExtend 32 x7).zeroExtend 64
    let s7 := insGpr16 s6 w 7
    s7 = pack8h x0 x1 x2 x3 x4 x5 x6 x7 := by
  intro q0 q1 vm s1 s2 s3 s4 s5 s6 w s7
  have hw : ∀ k < 16, w.getLsbD k = x7.getLsbD k := by
    intro k hk
    have h1 : w.getLsbD k = (BitVec.signExtend 32 x7).getLsbD k := by
      simp [w, show k < 64 by omega]
    rw [h1, BitVec.getLsbD_signExtend]; simp [hk, show k < 32 by omega]
  have hq1 : q1 = q0 := BitVec.or_self
  have hlane : ∀ i < 8, lane16 s7 i =
      match i with | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | 6 => x6 | _ => x7 := by
    intro i hi
    rw [show s7 = insGpr16 s6 w 7 from rfl, lane16_insGpr16 s6 w x7 hw 7 i hi]
    by_cases h7 : i = 7; · subst h7; simp
    simp only [h7, ↓reduceIte]
    rw [show s6 = insElem16 s5 vm 6 4 from rfl, lane16_insElem16 s5 vm 6 4 i hi]
    by_cases h6 : i = 6; · subst h6; dsimp only [vm]; rw [lane16_setSimdLane32_2 _ _ _ 4 (by omega)]; rfl
    simp only [h6, ↓reduceIte]
    rw [show s5 = insElem16 s4 vm 5 2 from rfl, lane16_insElem16 s4 vm 5 2 i hi]
    by_cases h5 : i = 5
    · subst h5; simp only [↓reduceIte]; dsimp only [vm]
      rw [lane16_setSimdLane32_2 _ _ _ 2 (by omega)]
      simp only [show (2 : Nat) ≠ 4 by omega, show (2 : Nat) ≠ 5 by omega, ↓reduceIte,
        lane16_zext64_pack4h _ _ _ _ 2 (by omega)]
    simp only [h5, ↓reduceIte]
    rw [show s4 = bvInsertBits 64 16 s3 vm from rfl, lane16_bvInsertBits_64_16 s3 vm i hi]
    by_cases h4 : i = 4
    · subst h4; simp only [↓reduceIte]; dsimp only [vm]
      rw [lane16_setSimdLane32_2 _ _ _ 0 (by omega)]
      simp only [show (0 : Nat) ≠ 4 by omega, show (0 : Nat) ≠ 5 by omega, ↓reduceIte,
        lane16_zext64_pack4h _ _ _ _ 0 (by omega)]
    simp only [h4, ↓reduceIte]
    rw [show s3 = insElem16 s2 q0 3 6 from rfl, lane16_insElem16 s2 q0 3 6 i hi]
    by_cases h3 : i = 3; · subst h3; simp [q0, pack8h_lane16]
    simp only [h3, ↓reduceIte]
    rw [show s2 = insElem16 s1 q0 2 4 from rfl, lane16_insElem16 s1 q0 2 4 i hi]
    by_cases h2 : i = 2; · subst h2; simp [q0, pack8h_lane16]
    simp only [h2, ↓reduceIte]
    rw [show s1 = insElem16 q1 q1 1 2 from rfl, lane16_insElem16 q1 q1 1 2 i hi]
    by_cases h1 : i = 1; · subst h1; simp [hq1, q0, pack8h_lane16]
    have h0 : i = 0 := by omega
    subst h0; simp [hq1, q0, pack8h_lane16]
  exact eq_pack8h_of_lane16 (hlane 0 (by omega)) (hlane 1 (by omega)) (hlane 2 (by omega)) (hlane 3 (by omega))
    (hlane 4 (by omega)) (hlane 5 (by omega)) (hlane 6 (by omega)) (hlane 7 (by omega))

private theorem leBytes32_pair16 (lo hi : BitVec 16) :
    leBytes32 (hi ++ lo) = leBytes16 lo ++ leBytes16 hi := by
  simp only [leBytes32, leBytes16, List.cons_append, List.nil_append]
  repeat' apply congrArg₂ List.cons
  all_goals try rfl
  all_goals
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hb, decide_true, Bool.true_and]
    simp [show b < 16 by omega, show 8 + b < 16 by omega,
      show ¬ (16 + b < 16) by omega, show ¬ (24 + b < 16) by omega,
      show 24 + b - 16 = 8 + b by omega]

private theorem pt4_ptsTo_split (addr : BitVec 64) (x0 y0 x1 y1 x2 y2 x3 y3 : BitVec 16) :
    ptsTo addr .full (ptListLeBytes [⟨⟨x0⟩, ⟨y0⟩⟩, ⟨⟨x1⟩, ⟨y1⟩⟩, ⟨⟨x2⟩, ⟨y2⟩⟩, ⟨⟨x3⟩, ⟨y3⟩⟩]) =
    (ptsToU64 addr .full ((pack4h x0 y0 x1 y1).truncate 64) ∗
     ptsToU32 (addr + 8#64) .full (y2 ++ x2) ∗
     ptsToU16 (addr + 12#64) .full x3 ∗
     ptsToU16 (addr + 14#64) .full y3) := by
  have hb : ptListLeBytes [⟨⟨x0⟩, ⟨y0⟩⟩, ⟨⟨x1⟩, ⟨y1⟩⟩, ⟨⟨x2⟩, ⟨y2⟩⟩, ⟨⟨x3⟩, ⟨y3⟩⟩] =
      leBytes64 ((pack4h x0 y0 x1 y1).truncate 64) ++ leBytes32 (y2 ++ x2) ++ leBytes16 x3 ++ leBytes16 y3 := by
    rw [PolyNextChunkVDecEnum.leBytes64_pack4h, leBytes32_pair16]
    simp [ptListLeBytes, List.append_assoc]
  unfold ptsToU64 ptsToU32 ptsToU16
  rw [hb, List.append_assoc, List.append_assoc,
      ptsTo_append (by simp), length_leBytes64,
      ptsTo_append (by simp), length_leBytes32,
      ptsTo_append (by simp), length_leBytes16,
      BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
  rfl

private theorem pt8_ptsTo_split (addr : BitVec 64)
    (x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 y7 : BitVec 16) :
    ptsTo addr .full (ptListLeBytes
      [⟨⟨x0⟩, ⟨y0⟩⟩, ⟨⟨x1⟩, ⟨y1⟩⟩, ⟨⟨x2⟩, ⟨y2⟩⟩, ⟨⟨x3⟩, ⟨y3⟩⟩,
       ⟨⟨x4⟩, ⟨y4⟩⟩, ⟨⟨x5⟩, ⟨y5⟩⟩, ⟨⟨x6⟩, ⟨y6⟩⟩, ⟨⟨x7⟩, ⟨y7⟩⟩]) =
    (ptsToU128 addr .full (pack8h x0 y0 x1 y1 x2 y2 x3 y3) ∗
     ptsToU64 (addr + 16#64) .full ((pack4h x4 y4 x5 y5).truncate 64) ∗
     ptsToU32 (addr + 24#64) .full (y6 ++ x6) ∗
     ptsToU16 (addr + 28#64) .full x7 ∗
     ptsToU16 (addr + 30#64) .full y7) := by
  have hb : ptListLeBytes
      [⟨⟨x0⟩, ⟨y0⟩⟩, ⟨⟨x1⟩, ⟨y1⟩⟩, ⟨⟨x2⟩, ⟨y2⟩⟩, ⟨⟨x3⟩, ⟨y3⟩⟩,
       ⟨⟨x4⟩, ⟨y4⟩⟩, ⟨⟨x5⟩, ⟨y5⟩⟩, ⟨⟨x6⟩, ⟨y6⟩⟩, ⟨⟨x7⟩, ⟨y7⟩⟩] =
      leBytes128 (pack8h x0 y0 x1 y1 x2 y2 x3 y3) ++
      ptListLeBytes [⟨⟨x4⟩, ⟨y4⟩⟩, ⟨⟨x5⟩, ⟨y5⟩⟩, ⟨⟨x6⟩, ⟨y6⟩⟩, ⟨⟨x7⟩, ⟨y7⟩⟩] := by
    rw [PolyNextChunkVDecEnum.leBytes128_pack8h]
    simp [ptListLeBytes, List.append_assoc]
  rw [hb, ptsTo_append (by simp [ptListLeBytes]), length_leBytes128, pt4_ptsTo_split]
  unfold ptsToU128
  simp only [BitVec.add_assoc,
    show (16#64 + 8#64 : BitVec 64) = 24#64 from rfl,
    show (16#64 + 12#64 : BitVec 64) = 28#64 from rfl,
    show (16#64 + 14#64 : BitVec 64) = 30#64 from rfl]

private theorem ptsTo_gf16_head_tail (addr : BitVec 64) (hd : GF16) (tl : List GF16)
    (hbnd : addr.toNat + 2 * (tl.length + 1) ≤ 2 ^ 64) :
    ptsTo addr .full (gf16ListLeBytes (hd :: tl)) =
      (ptsToU16 addr .full hd.value ∗ ptsTo (addr + 2#64) .full (gf16ListLeBytes tl)) := by
  simp only [gf16ListLeBytes, List.flatMap_cons, ptsToU16]
  rw [ptsTo_append (by rw [length_leBytes16]; change 2 + (gf16ListLeBytes tl).length ≤ 2 ^ 64; rw [gf16ListLeBytes_length]; omega),
      length_leBytes16]

private theorem polySliceOwn_take_succ {block : BitVec 64 → Nat → SepProp} {base : BitVec 64}
    {ps : List Poly} {i : Nat} (hi : i < ps.length) :
    (PolySliceOwn block base .full (ps.take i) ∗
     PolyOwn block (base + BitVec.ofNat 64 (24 * i)) .full (ps[i]'hi)) ⊢
    PolySliceOwn block base .full (ps.take (i + 1)) := by
  have h1 : ps.take (i + 1) = ps.take i ++ [ps[i]'hi] := List.take_succ_eq_append_getElem hi
  rw [h1, polySliceOwn_append, List.length_take_of_le (by omega)]
  simp only [PolySliceOwn, sepConj_emp]; exact Entails.rfl

/-! ## 2. Fast External-Call Helpers (`alloc`, `dealloc`, `memcpy`) & Basis-Gen Loop (`B170..B183 → B104`) -/

section Blocks
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  (m : MallocngIface onExit pl) (allocSN deallocSN reallocSN : Nat)
  (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
  (hwcapStackNeed : Nat) (hwcapInv : SepProp)
  (ab : ProofLib.V4.AllocaId → BitVec 64) (post : SepProp)

private theorem bg_call_alloc {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp}
    (pa sa : Nat) (sz al : BitVec 64) (szN : Nat) {F : SepProp}
    (hargs : ProofLib.V4.envGetList env argVars = [sz, al].map (Val.int .w64))
    (hszN : sz.toNat = szN)
    (h1 : 1 ≤ szN) (h2 : szN ≤ MAX_MALLOC_REQ)
    (h3 : al.toNat ≤ 16) (h4 : al.toNat ≤ szN)
    (h5 : mallocPhysCost szN ≤ pa) (h6 : mallocSlotsCost szN ≤ sa)
    (hcont : ∀ ptr : BitVec 64,
      ptr ≠ 0#64 → ptr.toNat % 16 = 0 →
      ptr.toNat + szN ≤ USER_VA_LIMIT ∧ ptr.toNat + szN ≤ 2 ^ 64 →
      (ptsToUninit ptr szN ∗ m.Block ptr szN ∗
       m.Heap (pa - mallocPhysCost szN) (sa - mallocSlotsCost szN) ∗ F) ⊢
      ProofLib.V4.wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased
        PolyNextChunkVDecBase.pnProg
        (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
        {} (fun o _ => onExit o))
        .erased (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
        {} ab (fun o _ => onExit o) rest (.int .w64 ptr :: env) k) :
    (m.Heap pa sa ∗ F) ⊢
    ProofLib.V4.wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased
      PolyNextChunkVDecBase.pnProg
      (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
      {} (fun o _ => onExit o))
      .erased (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
      {} ab (fun o _ => onExit o) (.call 1 2 argVars :: rest) env k := by
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 rfl
    (pnExt_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv pa sa)
    (xs := [sz, al]) hargs rfl
    (by
      simp only [pnRegsOfGpr, VerifiedLibraries.RustStd.rdlAllocSpec, List.getD_cons_zero, List.getD_cons_succ, hszN]
      exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6⟩ Entails.rfl))
    (fun ptr => ?_)
  simp only [pnRegsOfGpr, VerifiedLibraries.RustStd.rdlAllocSpec, List.getD_cons_zero, List.getD_cons_succ, hszN, sepConj_assoc]
  exact pure_sepConj_elim_left (fun ⟨hp1, hp2, hp3⟩ => hcont ptr hp1 hp2 hp3)

private theorem bg_call_dealloc {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp}
    (ptr sz al : BitVec 64) (req pa sa : Nat) {F : SepProp}
    (hargs : ProofLib.V4.envGetList env argVars = [ptr, sz, al].map (Val.int .w64))
    (hptr_ne : ptr ≠ 0#64)
    (hcont :
      (m.Heap (pa + VerifiedLibraries.Mallocng.Pure.freePhysRefund req) sa ∗ F) ⊢
      ProofLib.V4.wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased
        PolyNextChunkVDecBase.pnProg
        (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
        {} (fun o _ => onExit o))
        .erased (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
        {} ab (fun o _ => onExit o) rest env k) :
    (ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa ∗ F) ⊢
    ProofLib.V4.wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased
      PolyNextChunkVDecBase.pnProg
      (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
      {} (fun o _ => onExit o))
      .erased (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
      {} ab (fun o _ => onExit o) (.call 22 6 argVars :: rest) env k := by
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa) ∗ F) ?_
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl
    (pnExt_dealloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ptr req pa sa)
    (xs := [ptr, sz, al]) hargs rfl
    (by
      simp only [pnRegsOfGpr, VerifiedLibraries.Mallocng.freeBlockBudgetSpec, List.getD_cons_zero, List.getD_cons_succ]
      exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨trivial, hptr_ne⟩ Entails.rfl))
    ?_
  simp only [pnRegsOfGpr, VerifiedLibraries.Mallocng.freeBlockBudgetSpec, List.getD_cons_zero, List.getD_cons_succ]
  exact hcont

private theorem bg_call_memcpy {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp}
    (dst src lenW : BitVec 64) (dq : Dfrac) (srcBs : List (BitVec 8)) {F : SepProp}
    (hargs : ProofLib.V4.envGetList env argVars = [dst, src, lenW].map (Val.int .w64))
    (hlen : srcBs.length = lenW.toNat)
    (hdst : dst.toNat + lenW.toNat ≤ 2 ^ 64) (hsrc : src.toNat + lenW.toNat ≤ 2 ^ 64)
    (hcont : ∀ mcRet : BitVec 64,
      (ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ F) ⊢
      ProofLib.V4.wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased
        PolyNextChunkVDecBase.pnProg
        (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
        {} (fun o _ => onExit o))
        .erased (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
        {} ab (fun o _ => onExit o) rest (.int .w64 mcRet :: env) k) :
    (ptsToUninit dst lenW.toNat ∗ ptsTo src dq srcBs ∗ F) ⊢
    ProofLib.V4.wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased
      PolyNextChunkVDecBase.pnProg
      (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
      {} (fun o _ => onExit o))
      .erased (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
      {} ab (fun o _ => onExit o) (.call 23 3 argVars :: rest) env k := by
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit dst lenW.toNat ∗ ptsTo src dq srcBs) ∗ F) ?_
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 rfl
    (pnExt_memcpy m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv dq srcBs)
    (xs := [dst, src, lenW]) hargs rfl
    (by
      simp only [pnRegsOfGpr, VerifiedLibraries.MuslRust.memcpyUninitSpec, List.getD_cons_zero, List.getD_cons_succ]
      exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hlen, hdst, hsrc⟩ Entails.rfl))
    (fun mcRet => ?_)
  simp only [pnRegsOfGpr, VerifiedLibraries.MuslRust.memcpyUninitSpec, List.getD_cons_zero, List.getD_cons_succ, sepConj_assoc]
  exact Entails.trans (by sep_perm : _ ⊢ ⌜mcRet = dst⌝ ∗ _) (pure_sepConj_elim_left (fun _ => hcont mcRet))

private theorem v5_basis_gen_loop_170 (fp : BitVec 64) (hfp : fp = ab 0 + 1360#64)
    (j : Nat) (ys : List GF16) (ptPtr onesPtr basisPtr : BitVec 64)
    (v8 v9 v10 : BitVec 128) (pa sa : Nat) (R : SepProp)
    (hn2 : 2 ≤ ys.length) (hn65536 : ys.length ≤ 65536)
    (hne3 : ys.length ≠ 3) (hne5 : ys.length ≠ 5) (hne30 : ys.length ≠ 30)
    (hne34 : ys.length ≠ 34) (hne36 : ys.length ≠ 36)
    (hpa : basisMaxPhysCost ys.length ≤ pa) (hsa : basisMaxSlotsCost ys.length ≤ sa)
    (hones_ne : onesPtr ≠ 0#64) (_hones_al : onesPtr.toNat % 2 = 0)
    (_hones_bnd : onesPtr.toNat + 4 * ys.length ≤ 2 ^ 64)
    (hb_ne : basisPtr ≠ 0#64) (hb_al : basisPtr.toNat % 8 = 0)
    (hb_bnd : basisPtr.toNat + 24 * ys.length ≤ 2 ^ 64)
    (hsimd : SimdRegsOk v8 v9 v10)
    (hk104 : BasisDoneCont m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      ab post fp j ys ptPtr pa sa
      (ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToUninit (ab 0 + 280#64) 8 ∗
       ptsToUninit (ab 0 + 432#64) 8 ∗ ptsToUninit (ab 0 + 1264#64) 24 ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ R)) :
    let n := ys.length
    let ones := completeOnes 0 n
    (ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 n) ∗
     ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 j) ∗
     ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 n) ∗
     ptsToU64 (ab 0 + 280#64) .full basisPtr ∗
     ptsToUninit (ab 0 + 432#64) 8 ∗
     ptsToUninit (ab 0 + 880#64) 24 ∗
     ptsToUninit (ab 0 + 1264#64) 24 ∗
     ptsTo onesPtr .full (ptListLeBytes ones) ∗ m.Block onesPtr (4 * n) ∗
     ptsToUninit basisPtr (24 * n) ∗ m.Block basisPtr (24 * n) ∗
     ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
     m.Heap (pa - mallocPhysCost (4 * n) - mallocPhysCost (24 * n))
            (sa - mallocSlotsCost (4 * n) - mallocSlotsCost (24 * n)) ∗ R) ⊢
    (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 170
      [.int .w64 onesPtr, .int .w64 0x7ffffffffffffffe#64, .int .w64 (BitVec.ofNat 64 (4 * n)),
       .int .w64 fp, .int .w64 0#64, .int .w64 basisPtr, .int .w64 24#64,
       .v128 v8, .v128 v9, .v128 v10, .int .w64 (BitVec.ofNat 64 n), .int .w64 ptPtr] := by
  intro n ones
  let genPolys := (List.range n).map (fun k => polyLagrangePtVal ones k)
  have hcb : genPolys = completeBasisPolys (PolyEncoder.enumeratePts 0 ys) := by
    unfold completeBasisPolys
    simp only [enumeratePts_length, enumeratePts_map_ones,
      show (ys.length == 0) = false by simp only [beq_eq_false_iff_ne]; omega,
      show (ys.length == 1) = false by simp only [beq_eq_false_iff_ne]; omega,
      show (ys.length == 3) = false by simp [hne3],
      show (ys.length == 5) = false by simp [hne5],
      show (ys.length == 30) = false by simp [hne30],
      show (ys.length == 34) = false by simp [hne34],
      show (ys.length == 36) = false by simp [hne36],
      Bool.false_eq_true, ↓reduceIte]
    rfl
  have hones_len : ones.length = n := completeOnes_length 0 n
  have hgen_len : genPolys.length = n := by simp [genPolys]
  suffices hloop : ∀ (rem i pCur sCur : Nat) (v8c v9c v10c : BitVec 128),
      1 ≤ rem → i + rem = n →
      mallocPhysCost (2 * n) + rem * (mallocPhysCost (2 * (n + 1)) + mallocPhysCost (2 * n)) ≤ pCur →
      mallocSlotsCost (2 * n) + rem * (mallocSlotsCost (2 * (n + 1)) + mallocSlotsCost (2 * n)) ≤ sCur →
      pa - basisMaxPhysCost n ≤
        pCur - mallocPhysCost (2 * n) - rem * (mallocPhysCost (2 * (n + 1)) + mallocPhysCost (2 * n)) →
      sa - basisMaxSlotsCost n ≤
        sCur - mallocSlotsCost (2 * n) - rem * (mallocSlotsCost (2 * (n + 1)) + mallocSlotsCost (2 * n)) →
      SimdRegsOk v8c v9c v10c →
      (ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 n) ∗
       ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 j) ∗
       ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 n) ∗
       ptsToU64 (ab 0 + 280#64) .full basisPtr ∗
       ptsToUninit (ab 0 + 432#64) 8 ∗
       ptsToUninit (ab 0 + 880#64) 24 ∗
       ptsToUninit (ab 0 + 1264#64) 24 ∗
       ptsTo onesPtr .full (ptListLeBytes ones) ∗ m.Block onesPtr (4 * n) ∗
       PolySliceOwn m.Block basisPtr .full (genPolys.take i) ∗
       ptsToUninit (basisPtr + BitVec.ofNat 64 (24 * i)) (24 * rem) ∗
       m.Block basisPtr (24 * n) ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap pCur sCur ∗ R) ⊢
      (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 170
        [.int .w64 onesPtr, .int .w64 0x7ffffffffffffffe#64, .int .w64 (BitVec.ofNat 64 (4 * n)),
         .int .w64 fp, .int .w64 (BitVec.ofNat 64 i), .int .w64 (basisPtr + BitVec.ofNat 64 (24 * i)),
         .int .w64 24#64, .v128 v8c, .v128 v9c, .v128 v10c,
         .int .w64 (BitVec.ofNat 64 n), .int .w64 ptPtr] by
    rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
        show basisPtr = basisPtr + BitVec.ofNat 64 (24 * 0) by simp]
    refine Entails.trans ?_ (hloop n 0
      (pa - mallocPhysCost (4 * n) - mallocPhysCost (24 * n))
      (sa - mallocSlotsCost (4 * n) - mallocSlotsCost (24 * n))
      v8 v9 v10 (by omega) (by omega)
      (by dsimp [n] at *; unfold basisMaxPhysCost at hpa; omega)
      (by dsimp [n] at *; unfold basisMaxSlotsCost at hsa; omega)
      (by dsimp [n] at *; unfold basisMaxPhysCost; omega)
      (by dsimp [n] at *; unfold basisMaxSlotsCost; omega) hsimd)
    simp only [Nat.mul_zero, BitVec.add_zero, List.take_zero, PolySliceOwn]; sep_perm
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ h1; omega
  | succ rem' ih =>
    intro i pCur sCur v8c v9c v10c _ hsum hp_r hs_r hp_f hs_f hsimd_c
    simp only [Nat.add_mul, Nat.one_mul] at hp_r hs_r hp_f hs_f
    have hi_lt : i < n := by omega
    have hi_gen : i < genPolys.length := by omega
    prog_steps_block
    -- Call sym 34 cc 3: lagrange_interpolate_prepare(ab 0 + 880, onesPtr, n)
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToUninit (ab 0 + 880#64) 24 ∗ ptsTo onesPtr .full (ptListLeBytes ones) ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ m.Heap pCur sCur) ∗ _) ?_
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 rfl
      (pnExt_lagrangePrep m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
        (ab 0 + 880#64) onesPtr .full ones pCur sCur)
      (xs := [ab 0 + 880#64, onesPtr, BitVec.ofNat 64 n]) rfl rfl
      (by
        simp only [pnRegsOfGpr, PolyInterpPrep.polyLagrangePrepRawOnceInvSpec,
          List.getD_cons_zero, List.getD_cons_succ]
        exact sepConj_mono_left _ (pure_sepConj_intro_left
          ⟨trivial, trivial, by rw [hones_len], by rw [hones_len]; simp [MAX_MALLOC_REQ]; omega,
           by rw [hones_len]; omega, by rw [hones_len]; omega⟩ (by sep_perm)))
      (fun _prepRet => ?_)
    simp only [pnRegsOfGpr, PolyInterpPrep.polyLagrangePrepRawOnceInvSpec,
      List.getD_cons_zero, List.getD_cons_succ, sepConj_assoc]
    -- Unpack PolyLagrangePrepRawPost
    have hunpack_prep : PolyLagrangePrepRawPost m (ab 0 + 880#64) ones =
        (∃ₛ tmplPtr : BitVec 64,
          ⌜(ab 0 + 880#64).toNat + 24 ≤ 2 ^ 64 ∧ tmplPtr ≠ 0#64 ∧
           tmplPtr.toNat % 16 = 0 ∧ tmplPtr.toNat + 2 * (ones.length + 1) ≤ 2 ^ 64⌝ ∗
          ptsToU64 (ab 0 + 880#64) .full (BitVec.ofNat 64 (ones.length + 1)) ∗
          ptsToU64 ((ab 0 + 880#64) + 8#64) .full tmplPtr ∗
          ptsToU64 ((ab 0 + 880#64) + 16#64) .full (BitVec.ofNat 64 (ones.length + 1)) ∗
          ptsTo tmplPtr .full (gf16ListLeBytes (polyLagrangePrepVal ones).coefficients) ∗
          m.Block tmplPtr (2 * (ones.length + 1))) := rfl
    rw [hunpack_prep]
    simp only [AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun tmplPtr => ?_
    simp only [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hsret_b, htmpl_ne, htmpl_al, htmpl_bnd⟩ => ?_
    simp only [hones_len]
    rw [show (ab 0 + 880#64) + 8#64 = ab 0 + 888#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 880#64) + 16#64 = ab 0 + 896#64 by rw [BitVec.add_assoc]; rfl]
    prog_steps_block
    rename_i v8_1 hv8_1 v9_1 hv9_1 v10_1 hv10_1
    have hsc1 := simdRegsOk_of_preserveLow64 hsimd_c hv8_1 hv9_1 hv10_1
    -- Call sym 35 cc 8: lagrange_interpolate_complete(tmplPtr, n + 1, onesPtr, n, i)
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo tmplPtr .full (gf16ListLeBytes (polyLagrangePrepVal ones).coefficients) ∗
       ptsTo onesPtr .full (ptListLeBytes ones) ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv) ∗ _) ?_
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl
      (pnExt_lagrangeComp m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
        tmplPtr onesPtr .full (polyLagrangePrepVal ones) ones i)
      (xs := [tmplPtr, BitVec.ofNat 64 (n + 1), onesPtr, BitVec.ofNat 64 n, BitVec.ofNat 64 i]) rfl rfl
      (by
        simp only [pnRegsOfGpr, PolyInterp.polyLagrangeCompOnceInvSpec,
          List.getD_cons_zero, List.getD_cons_succ]
        exact sepConj_mono_left _ (pure_sepConj_intro_left
          ⟨trivial, by rw [polyLagrangePrepVal_length, hones_len], trivial, by rw [hones_len], trivial,
           by rw [hones_len]; exact hi_lt⟩ Entails.rfl))
      ?_
    simp only [pnRegsOfGpr, PolyInterp.polyLagrangeCompOnceInvSpec,
      List.getD_cons_zero, List.getD_cons_succ, sepConj_assoc]
    refine Entails.trans (Entails.trans (by sep_perm) (sepConj_mono_left _ (spqrOnceStorageInv_of_ready pl))) ?_
    prog_steps_block
    rename_i v8_2 hv8_2 v9_2 hv9_2 v10_2 hv10_2
    have hsc2 := simdRegsOk_of_preserveLow64 hsc1 hv8_2 hv9_2 hv10_2
    prog_branch_false by
      simp only [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
    prog_steps_block
    have hsub1 : BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp; omega
    prog_branch_false by
      rw [hsub1]; simp only [BitVec.slt_eq_decide, decide_eq_false_iff_not, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]; omega
    prog_steps_block
    have h2n_bv : (BitVec.ofNat 64 (n + 1) - 1#64) <<< 1 = BitVec.ofNat 64 (2 * n) := by
      rw [hsub1]; apply BitVec.eq_of_toNat_eq; simp; omega
    prog_branch_false by
      rw [h2n_bv]; simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat]; omega
    prog_steps_block
    prog_branch_false by
      rw [h2n_bv]; simp only [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
    prog_steps_block
    prog_ext_call! (pnExt_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) => _
    prog_steps_block
    rename_i v8_3 hv8_3 v9_3 hv9_3 v10_3 hv10_3
    have hsc3 := simdRegsOk_of_preserveLow64 hsc2 hv8_3 hv9_3 hv10_3
    rw [h2n_bv, hsub1]
    refine Entails.trans (by sep_perm) (bg_call_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
      hwcapStackNeed hwcapInv ab
      (pCur - mallocPhysCost (2 * (n + 1))) (sCur - mallocSlotsCost (2 * (n + 1)))
      (BitVec.ofNat 64 (2 * n)) 2#64 (2 * n) rfl (by simp; omega)
      (by omega) (by simp [MAX_MALLOC_REQ]; omega) (by decide) (by simp; omega) (by omega) (by omega)
      fun rowPtr hr_ne hr_al hr_bnd => ?_)
    prog_steps_block
    rename_i v8_4 hv8_4 v9_4 hv9_4 v10_4 hv10_4
    have hsc4 := simdRegsOk_of_preserveLow64 hsc3 hv8_4 hv9_4 hv10_4
    prog_branch_false by simp [hr_ne]
    prog_steps_block
    prog_steps_block
    prog_branch_false by
      simp only [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
    prog_steps_block
    -- Split comp coeffs = hd :: tl so memcpy reads from tmplPtr + 2
    have hcomp_len : (polyLagrangeCompVal (polyLagrangePrepVal ones) ones i).coefficients.length = n + 1 := by
      rw [polyLagrangeCompVal_length, polyLagrangePrepVal_length, hones_len]
    rcases hcomp : (polyLagrangeCompVal (polyLagrangePrepVal ones) ones i).coefficients with _ | ⟨hd, tl⟩
    · rw [hcomp] at hcomp_len; simp at hcomp_len
    have htl_len : tl.length = n := by rw [hcomp] at hcomp_len; simp at hcomp_len; omega
    have hpt_val : (polyLagrangePtVal ones i).coefficients = tl := by
      simp [polyLagrangePtVal, hcomp]
    have hsplit_comp : ptsTo tmplPtr .full (gf16ListLeBytes (hd :: tl)) =
        (ptsToU16 tmplPtr .full hd.value ∗ ptsTo (tmplPtr + 2#64) .full (gf16ListLeBytes tl)) :=
      ptsTo_gf16_head_tail tmplPtr hd tl (by rw [hones_len] at htmpl_bnd; omega)
    have h2n_un : ptsToUninit rowPtr (2 * n) = ptsToUninit rowPtr (BitVec.ofNat 64 (2 * n)).toNat := by
      congr 1; simp; omega
    rw [hsplit_comp, h2n_un]
    refine Entails.trans (by sep_perm) (bg_call_memcpy m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
      hwcapStackNeed hwcapInv ab rowPtr (tmplPtr + 2#64) (BitVec.ofNat 64 (2 * n)) .full (gf16ListLeBytes tl) rfl
      (by rw [gf16ListLeBytes_length, htl_len]; simp; omega)
      (by simp; omega)
      (by rw [hones_len] at htmpl_bnd; rw [BitVec.toNat_add_of_lt (by simp; omega)]; simp; omega)
      fun _mcRet => ?_)
    prog_steps_block
    rename_i v8_5 hv8_5 v9_5 hv9_5 v10_5 hv10_5
    have hsc5 := simdRegsOk_of_preserveLow64 hsc4 hv8_5 hv9_5 hv10_5
    prog_steps_block
    prog_branch_false by
      simp only [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
    prog_steps_block
    -- Rejoin tmplPtr and weaken to uninit for dealloc
    have htmpl_un : (ptsToU16 tmplPtr .full hd.value ∗ ptsTo (tmplPtr + 2#64) .full (gf16ListLeBytes tl)) ⊢
        |==> ptsToUninit tmplPtr (2 * (n + 1)) := by
      rw [← hsplit_comp]
      have hl : (gf16ListLeBytes (hd :: tl)).length = 2 * (n + 1) := by
        rw [gf16ListLeBytes_length]; simp [htl_len]; omega
      exact hl ▸ ptsTo_uninit_of_full tmplPtr _
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ htmpl_un)
        (Entails.trans (bupd_frame_r _ _)
          (Entails.trans (bupd_mono ?_)
            (@AtomSep.IPM.ElimBupd.elim_bupd SepProp AtomSep.IPM.instIpmLogicAtomSep _ _))))
    refine Entails.trans (by sep_perm) (bg_call_dealloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
      hwcapStackNeed hwcapInv ab tmplPtr (BitVec.ofNat 64 (n + 1) <<< 1) 2#64 (2 * (n + 1))
      (pCur - mallocPhysCost (2 * (n + 1)) - mallocPhysCost (2 * n))
      (sCur - mallocSlotsCost (2 * (n + 1)) - mallocSlotsCost (2 * n)) rfl htmpl_ne ?_)
    refine Entails.trans (Entails.trans (by sep_perm) (sepConj_mono_left _ (m.Heap_mono
      (phys' := pCur - mallocPhysCost (2 * (n + 1)) - mallocPhysCost (2 * n))
      (phys := pCur - mallocPhysCost (2 * (n + 1)) - mallocPhysCost (2 * n) +
        VerifiedLibraries.Mallocng.Pure.freePhysRefund (2 * (n + 1)))
      (slots' := sCur - mallocSlotsCost (2 * (n + 1)) - mallocSlotsCost (2 * n))
      (slots := sCur - mallocSlotsCost (2 * (n + 1)) - mallocSlotsCost (2 * n))
      (Nat.le_add_right _ _) (Nat.le_refl _)))) ?_
    prog_steps_block
    rename_i v8_6 hv8_6 v9_6 hv9_6 v10_6 hv10_6
    have hsc6 := simdRegsOk_of_preserveLow64 hsc5 hv8_6 hv9_6 hv10_6
    -- B181: uses fp + (-80) = ab 0 + 1280, ab 0 + 480 + 0x190 = ab 0 + 880, ab 0 + 480 + 0x310 = ab 0 + 1264
    have h1264_un : ptsToUninit (ab 0 + 1264#64) 24 =
        (ptsToUninit (ab 0 + 1264#64) 16 ∗ ptsToUninit (ab 0 + 1280#64) 8) := by
      rw [show (24 : Nat) = 16 + 8 from rfl, ptsToUninit_add (by decide), BitVec.add_assoc]; rfl
    have hsl_un : ptsToUninit (basisPtr + BitVec.ofNat 64 (24 * i)) (24 * (rem' + 1)) =
        (ptsToUninit (basisPtr + BitVec.ofNat 64 (24 * i)) 16 ∗
         ptsToUninit ((basisPtr + BitVec.ofNat 64 (24 * i)) + 16#64) 8 ∗
         ptsToUninit (basisPtr + BitVec.ofNat 64 (24 * (i + 1))) (24 * rem')) := by
      have h24 : ((basisPtr + BitVec.ofNat 64 (24 * i)) + 16#64) + 8#64 =
          basisPtr + BitVec.ofNat 64 (24 * (i + 1)) := by
        rw [BitVec.add_assoc, show (16#64 + 8#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
            BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * i + 24 = 24 * (i + 1) by omega]
      rw [show 24 * (rem' + 1) = 16 + (8 + 24 * rem') by omega,
          ptsToUninit_add (by omega), ptsToUninit_add (by omega), h24]
    rw [h1264_un, hsl_un, hfp]
    prog_steps_block
    -- Merge ab 0 + 880 (8B) and ab 0 + 888 (8B) into 16B for load.w128(ab 0 + 480 + 0x190)
    have ha880_pair :
        (ptsTo (ab 0 + 880#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 n))) ∗
         ptsTo (ab 0 + 888#64) .full (Val.encodeLE .w64 (.int .w64 rowPtr))) =
        ptsToU128 (ab 0 + 480#64 + 0x190#64) .full (rowPtr ++ BitVec.ofNat 64 n) := by
      rw [show ab 0 + 480#64 + 0x190#64 = ab 0 + 880#64 by rw [BitVec.add_assoc]; rfl,
          ptsTo_u128_pair64, show ab 0 + 880#64 + 8#64 = ab 0 + 888#64 by rw [BitVec.add_assoc]; rfl]
      rfl
    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (Entails.of_eq ha880_pair)) ?_)
    prog_steps_block
    prog_branch_false by
      simp only [beq_eq_false_iff_ne]
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    prog_steps_block
    -- Split ab 0 + 880 back into two 8B cells
    have ha880_unpair :
        ptsToU128 (ab 0 + 480#64 + 0x190#64) .full (rowPtr ++ BitVec.ofNat 64 n) =
        (ptsToU64 (ab 0 + 880#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU64 (ab 0 + 888#64) .full rowPtr) := by
      rw [show ab 0 + 480#64 + 0x190#64 = ab 0 + 880#64 by rw [BitVec.add_assoc]; rfl,
          ptsTo_u128_pair64, show ab 0 + 880#64 + 8#64 = ab 0 + 888#64 by rw [BitVec.add_assoc]; rfl]
    rw [ha880_unpair]
    -- Build PolyOwn for genPolys[i] and weaken scratch slots back to uninit
    have hslot_bnd : (basisPtr + BitVec.ofNat 64 (24 * i)).toNat + 24 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have hgi : genPolys[i]'hi_gen = polyLagrangePtVal ones i := by simp [genPolys]
    have hstep_own :
        (PolySliceOwn m.Block basisPtr .full (genPolys.take i) ∗
         ptsToU128 (basisPtr + BitVec.ofNat 64 (24 * i)) .full (rowPtr ++ BitVec.ofNat 64 n) ∗
         ptsToU64 ((basisPtr + BitVec.ofNat 64 (24 * i)) + 16#64) .full (BitVec.ofNat 64 n) ∗
         ptsTo rowPtr .full (gf16ListLeBytes tl) ∗
         m.Block rowPtr (2 * n)) ⊢
        PolySliceOwn m.Block basisPtr .full (genPolys.take (i + 1)) := by
      refine Entails.trans ?_ (polySliceOwn_take_succ hi_gen)
      rw [hgi, ptsTo_u128_pair64]
      refine Entails.trans ?_ (sepConj_mono_right _ (polyOwn_of_exact m.Block
        (basisPtr + BitVec.ofNat 64 (24 * i)) rowPtr (polyLagrangePtVal ones i) n
        (by rw [hpt_val]; exact htl_len) (by omega) (by omega) hslot_bnd hr_ne (by omega) hr_bnd.2))
      rw [hpt_val]; sep_perm
    have h880_un := ptsToU64_3_weaken_uninit (ab 0 + 880#64) (BitVec.ofNat 64 n) rowPtr (BitVec.ofNat 64 (n + 1))
    rw [show (ab 0 + 880#64) + 8#64 = ab 0 + 888#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 880#64) + 16#64 = ab 0 + 896#64 by rw [BitVec.add_assoc]; rfl] at h880_un
    have h1264_back : (ptsTo (ab 0 + 1264#64) .full (leBytes128 (rowPtr ++ BitVec.ofNat 64 n)) ∗
        ptsToU64 (ab 0 + 1280#64) .full (BitVec.ofNat 64 n)) ⊢
        |==> ptsToUninit (ab 0 + 1264#64) 24 := by
      have h16 : ptsTo (ab 0 + 1264#64) .full (leBytes128 (rowPtr ++ BitVec.ofNat 64 n)) ⊢
          |==> ptsToUninit (ab 0 + 1264#64) 16 :=
        (length_leBytes128 _).symm ▸ ptsTo_uninit_of_full (ab 0 + 1264#64) _
      have h8 := ptsToU64_weaken_uninit (ab 0 + 1280#64) (BitVec.ofNat 64 n)
      rw [h1264_un]; exact Entails.trans (sepConj_mono h16 h8) (bupd_sepConj _ _)
    have h432_back := ptsToU64_weaken_uninit (ab 0 + 432#64) (BitVec.ofNat 64 n)
    have bjoin : ∀ {A B A' B' : SepProp}, (A ⊢ |==> A') → (B ⊢ |==> B') → (A ∗ B ⊢ |==> (A' ∗ B')) :=
      fun hA hB => Entails.trans (sepConj_mono hA hB) (bupd_sepConj _ _)
    cases rem' with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add] at hp_r hs_r hp_f hs_f
      prog_branch_false by
        simp only [bne_eq_false_iff_eq]
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, show i + 1 = n by omega]
      -- B183: dealloc onesPtr, alloc sumPtr, jump B104
      prog_steps_block
      have hones_un : ptsTo onesPtr .full (ptListLeBytes ones) ⊢ |==> ptsToUninit onesPtr (4 * n) := by
        have hl : (ptListLeBytes ones).length = 4 * n := by rw [ptListLeBytes_length, hones_len]; omega
        exact hl ▸ ptsTo_uninit_of_full onesPtr _
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono_left _ hones_un)
          (Entails.trans (bupd_frame_r _ _)
            (Entails.trans (bupd_mono ?_)
              (@AtomSep.IPM.ElimBupd.elim_bupd SepProp AtomSep.IPM.instIpmLogicAtomSep _ _))))
      refine Entails.trans (by sep_perm) (bg_call_dealloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
        hwcapStackNeed hwcapInv ab onesPtr (BitVec.ofNat 64 (4 * n)) 2#64 (4 * n)
        (pCur - mallocPhysCost (2 * (n + 1)) - mallocPhysCost (2 * n))
        (sCur - mallocSlotsCost (2 * (n + 1)) - mallocSlotsCost (2 * n)) rfl hones_ne ?_)
      refine Entails.trans (Entails.trans (by sep_perm) (sepConj_mono_left _ (m.Heap_mono
        (phys' := pCur - mallocPhysCost (2 * (n + 1)) - mallocPhysCost (2 * n))
        (phys := pCur - mallocPhysCost (2 * (n + 1)) - mallocPhysCost (2 * n) +
          VerifiedLibraries.Mallocng.Pure.freePhysRefund (4 * n))
        (slots' := sCur - mallocSlotsCost (2 * (n + 1)) - mallocSlotsCost (2 * n))
        (slots := sCur - mallocSlotsCost (2 * (n + 1)) - mallocSlotsCost (2 * n))
        (Nat.le_add_right _ _) (Nat.le_refl _)))) ?_
      prog_steps_block
      rename_i v8_7 hv8_7 v9_7 hv9_7 v10_7 hv10_7
      have hsc7 := simdRegsOk_of_preserveLow64 hsc6 hv8_7 hv9_7 hv10_7
      prog_ext_call! (pnExt_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) => _
      prog_steps_block
      rename_i v8_8 hv8_8 v9_8 hv9_8 v10_8 hv10_8
      have hsc8 := simdRegsOk_of_preserveLow64 hsc7 hv8_8 hv9_8 hv10_8
      have h2n_shl : (BitVec.ofNat 64 n <<< 1).toNat = 2 * n := by simp; omega
      refine Entails.trans (by sep_perm) (bg_call_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
        hwcapStackNeed hwcapInv ab
        (pCur - mallocPhysCost (2 * (n + 1)) - mallocPhysCost (2 * n))
        (sCur - mallocSlotsCost (2 * (n + 1)) - mallocSlotsCost (2 * n))
        (BitVec.ofNat 64 n <<< 1) 2#64 (2 * n) rfl h2n_shl
        (by omega) (by simp [MAX_MALLOC_REQ]; omega) (by decide) (by simp; omega) (by omega) (by omega)
        fun sumPtr hs_ne hs_al hs_bnd => ?_)
      prog_steps_block
      rename_i v8_9 hv8_9 v9_9 hv9_9 v10_9 hv10_9
      have hsc9 := simdRegsOk_of_preserveLow64 hsc8 hv8_9 hv9_9 hv10_9
      prog_branch_true by simp [hs_ne]
      have htake_all : genPolys.take (i + 1) = completeBasisPolys (PolyEncoder.enumeratePts 0 ys) := by
        rw [← hcb, show i + 1 = n by omega, List.take_of_length_le (by omega)]
      have h104 := hk104 basisPtr sumPtr v8_9 v9_9 v10_9 hsc9 hb_ne hb_al hb_bnd hs_ne (by omega) hs_bnd.2
      rw [hfp] at h104
      have habs : ProofLib.Core.V5.blockAbsorbsBupd
          GeneratedLean.VDec.SpqrV5PolyNextChunkDecomp.spqrPolyNextChunk_l2 16 104 false = true := by decide
      refine Entails.trans ?_ (Entails.trans (bupd_mono h104)
        (ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (A := ProofLib.Arm64.V4.arm64V4Arch) habs))
      have h40_un := ptsToU64_weaken_uninit (ab 0 + 40#64) (BitVec.ofNat 64 n)
      have h280_un := ptsToU64_weaken_uninit (ab 0 + 280#64) basisPtr
      have hm := m.Heap_mono
        (show pa - basisMaxPhysCost n ≤ pCur - mallocPhysCost (2 * (n + 1)) - mallocPhysCost (2 * n) - mallocPhysCost (2 * n) by omega)
        (show sa - basisMaxSlotsCost n ≤ sCur - mallocSlotsCost (2 * (n + 1)) - mallocSlotsCost (2 * n) - mallocSlotsCost (2 * n) by omega)
      rw [show 24 * 0 = 0 by rfl, ptsToUninit_zero, ← htake_all]
      have hall := bjoin h880_un (bjoin h1264_back (bjoin h432_back (bjoin h40_un (bjoin h280_un
        (Entails.trans (sepConj_mono hstep_own hm) (bupd_intro _))))))
      simp only [Val.encodeLE, Val.as64]
      unfold ptsToU64 ptsToU128 at hall
      unfold ptsToU64
      exact Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono_left _ hall) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))
    | succ rem'' =>
      simp only [Nat.add_mul, Nat.one_mul] at hp_r hs_r hp_f hs_f
      prog_branch_true by
        simp only [bne_iff_ne]
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
        intro h; have := congrArg BitVec.toNat h; simp at this; omega
      rw [show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) by
            rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add],
          show (basisPtr + BitVec.ofNat 64 (24 * i)) + 24#64 = basisPtr + BitVec.ofNat 64 (24 * (i + 1)) by
            rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
                ← BitVec.ofNat_add, show 24 * i + 24 = 24 * (i + 1) by omega]]
      have hih := ih (i + 1)
        (pCur - mallocPhysCost (2 * (n + 1)) - mallocPhysCost (2 * n))
        (sCur - mallocSlotsCost (2 * (n + 1)) - mallocSlotsCost (2 * n))
        v8_6 v9_6 v10_6 (by omega) (by omega)
        (by simp only [Nat.add_mul, Nat.one_mul]; omega)
        (by simp only [Nat.add_mul, Nat.one_mul]; omega)
        (by simp only [Nat.add_mul, Nat.one_mul]; omega)
        (by simp only [Nat.add_mul, Nat.one_mul]; omega) hsc6
      rw [hfp] at hih
      have habs : ProofLib.Core.V5.blockAbsorbsBupd
          GeneratedLean.VDec.SpqrV5PolyNextChunkDecomp.spqrPolyNextChunk_l2 16 170 false = true := by decide
      refine Entails.trans ?_ (Entails.trans (bupd_mono hih)
        (ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (A := ProofLib.Arm64.V4.arm64V4Arch) habs))
      have hall := bjoin h880_un (bjoin h1264_back (bjoin h432_back (Entails.trans hstep_own (bupd_intro _))))
      simp only [Val.encodeLE, Val.as64]
      unfold ptsToU64 ptsToU128 at hall
      unfold ptsToU64
      exact Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono_left _ hall) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))

/-! ## 3. `ones` Construction Loops (`B164..B169`, `B162..B163`, `B160..B161`, `B157..B159`) & Master `B80` -/

private theorem v5_basis_alloc_164 (fp : BitVec 64) (hfp : fp = ab 0 + 1360#64)
    (j : Nat) (ys : List GF16) (ptPtr onesPtr : BitVec 64)
    (q0 q2 v8 v9 v10 : BitVec 128) (pa sa : Nat) (R : SepProp)
    (hn2 : 2 ≤ ys.length) (hn65536 : ys.length ≤ 65536)
    (hne3 : ys.length ≠ 3) (hne5 : ys.length ≠ 5) (hne30 : ys.length ≠ 30)
    (hne34 : ys.length ≠ 34) (hne36 : ys.length ≠ 36)
    (hpa : basisMaxPhysCost ys.length ≤ pa) (hsa : basisMaxSlotsCost ys.length ≤ sa)
    (hones_ne : onesPtr ≠ 0#64) (hones_al : onesPtr.toNat % 2 = 0)
    (hones_bnd : onesPtr.toNat + 4 * ys.length ≤ 2 ^ 64)
    (hsimd : SimdRegsOk v8 v9 v10)
    (hk104 : BasisDoneCont m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      ab post fp j ys ptPtr pa sa
      (OnesSimdSlots (ab 0) ∗
       ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToUninit (ab 0 + 280#64) 8 ∗
       ptsToUninit (ab 0 + 432#64) 8 ∗ ptsToUninit (ab 0 + 1264#64) 24 ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ R)) :
    let n := ys.length
    (ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 n) ∗
     ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 j) ∗
     ptsToUninit (ab 0 + 40#64) 8 ∗
     OnesSimdSlots (ab 0) ∗
     ptsToUninit (ab 0 + 280#64) 8 ∗
     ptsToUninit (ab 0 + 432#64) 8 ∗
     ptsToUninit (ab 0 + 880#64) 24 ∗
     ptsToUninit (ab 0 + 1264#64) 24 ∗
     ptsTo onesPtr .full (ptListLeBytes (completeOnes 0 n)) ∗ m.Block onesPtr (4 * n) ∗
     ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
     m.Heap (pa - mallocPhysCost (4 * n)) (sa - mallocSlotsCost (4 * n)) ∗ R) ⊢
    (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 164
      [.int .w64 onesPtr, .int .w64 0x7ffffffffffffffe#64, .int .w64 (BitVec.ofNat 64 (4 * n)),
       .int .w64 fp, .int .w64 24#64, .v128 v8, .v128 v9, .v128 v10, .int .w64 ptPtr,
       .v128 q2, .v128 (pack4h 1#16 1#16 1#16 1#16),
       .v128 q0, .v128 (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16)] := by
  intro n
  prog_steps_block
  prog_branch_false by
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat]; omega
  rw [show OnesSimdSlots (ab 0) =
      ((∃ₛ q0' : BitVec 128, ptsToU128 (ab 0 + 208#64) .full q0') ∗
       ptsToU128 (ab 0 + 224#64) .full (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16) ∗
       (∃ₛ q2' : BitVec 128, ptsToU128 (ab 0 + 240#64) .full q2') ∗
       ptsToU128 (ab 0 + 256#64) .full (pack4h 1#16 1#16 1#16 1#16)) from rfl]
  simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  refine sepExists_elim fun _q2' => sepExists_elim fun _q0' => ?_
  prog_steps_block
  have h24n : ((BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)) <<< 3) = BitVec.ofNat 64 (24 * n) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  prog_branch_false by
    rw [h24n]; simp only [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
  prog_steps_block
  prog_ext_call! (pnExt_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) => _
  prog_steps_block
  rename_i v8_1 hv8_1 v9_1 hv9_1 v10_1 hv10_1
  have hs1 := simdRegsOk_of_preserveLow64 hsimd hv8_1 hv9_1 hv10_1
  rw [h24n]
  refine Entails.trans (by sep_perm) (bg_call_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
    hwcapStackNeed hwcapInv ab
    (pa - mallocPhysCost (4 * n)) (sa - mallocSlotsCost (4 * n))
    (BitVec.ofNat 64 (24 * n)) 8#64 (24 * n) rfl (by simp; omega)
    (by omega) (by simp [MAX_MALLOC_REQ]; omega) (by decide) (by simp; omega)
    (by dsimp [n] at *; unfold basisMaxPhysCost at hpa; omega)
    (by dsimp [n] at *; unfold basisMaxSlotsCost at hsa; omega)
    fun basisPtr hb_ne hb_al hb_bnd => ?_)
  prog_steps_block
  rename_i v8_2 hv8_2 v9_2 hv9_2 v10_2 hv10_2
  have hs2 := simdRegsOk_of_preserveLow64 hs1 hv8_2 hv9_2 hv10_2
  prog_branch_true by simp [hb_ne]
  prog_steps_block
  have hpack_ones :
      (ptsToU128 (ab 0 + 208#64) .full q0 ∗
       ptsToU128 (ab 0 + 224#64) .full (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16) ∗
       ptsToU128 (ab 0 + 240#64) .full q2 ∗
       ptsToU128 (ab 0 + 256#64) .full (pack4h 1#16 1#16 1#16 1#16)) ⊢
      OnesSimdSlots (ab 0) := by
    unfold OnesSimdSlots
    exact sepConj_mono (sepExists_intro _ q0) (sepConj_mono Entails.rfl (sepConj_mono (sepExists_intro _ q2) Entails.rfl))
  refine Entails.trans ?_ (v5_basis_gen_loop_170 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
    hwcapStackNeed hwcapInv ab post fp hfp j ys ptPtr onesPtr basisPtr v8_2 v9_2 v10_2 pa sa
    (OnesSimdSlots (ab 0) ∗ R)
    hn2 hn65536 hne3 hne5 hne30 hne34 hne36 hpa hsa hones_ne hones_al hones_bnd
    hb_ne (by omega) hb_bnd.2 hs2
    (fun b s v8' v9' v10' hs' hb1 hb2 hb3 hs1 hs2 hs3 =>
      Entails.trans (by sep_perm) (hk104 b s v8' v9' v10' hs' hb1 hb2 hb3 hs1 hs2 hs3)))
  simp only [Val.encodeLE, Val.as64]
  unfold ptsToU64 ptsToU128 at hpack_ones
  unfold ptsToU64
  exact Entails.trans (by sep_perm) (sepConj_mono_left _ hpack_ones) |>.trans (by sep_perm)

private theorem v5_ones_scalar_162 (fp : BitVec 64) (hfp : fp = ab 0 + 1360#64)
    (j idx : Nat) (ys : List GF16) (ptPtr onesPtr : BitVec 64)
    (q0 q2 v8 v9 v10 : BitVec 128) (pa sa : Nat) (R : SepProp)
    (hn2 : 2 ≤ ys.length) (hn65536 : ys.length ≤ 65536) (hidx : idx < ys.length)
    (hne3 : ys.length ≠ 3) (hne5 : ys.length ≠ 5) (hne30 : ys.length ≠ 30)
    (hne34 : ys.length ≠ 34) (hne36 : ys.length ≠ 36)
    (hpa : basisMaxPhysCost ys.length ≤ pa) (hsa : basisMaxSlotsCost ys.length ≤ sa)
    (hones_ne : onesPtr ≠ 0#64) (hones_al : onesPtr.toNat % 2 = 0)
    (hones_bnd : onesPtr.toNat + 4 * ys.length ≤ 2 ^ 64)
    (hsimd : SimdRegsOk v8 v9 v10)
    (hk104 : BasisDoneCont m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      ab post fp j ys ptPtr pa sa
      (ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       OnesSimdSlots (ab 0) ∗
       ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToUninit (ab 0 + 280#64) 8 ∗
       ptsToUninit (ab 0 + 432#64) 8 ∗ ptsToUninit (ab 0 + 1264#64) 24 ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ R)) :
    let n := ys.length
    (ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 n) ∗
     ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 j) ∗
     ptsToUninit (ab 0 + 40#64) 8 ∗
     OnesSimdSlots (ab 0) ∗
     ptsToUninit (ab 0 + 280#64) 8 ∗
     ptsToUninit (ab 0 + 432#64) 8 ∗
     ptsToUninit (ab 0 + 880#64) 24 ∗
     ptsToUninit (ab 0 + 1264#64) 24 ∗
     ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
     ptsTo onesPtr .full (ptListLeBytes (completeOnes 0 idx)) ∗
     ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * idx)) (4 * (n - idx)) ∗
     m.Block onesPtr (4 * n) ∗
     ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
     m.Heap (pa - mallocPhysCost (4 * n)) (sa - mallocSlotsCost (4 * n)) ∗ R) ⊢
    (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 162
      [.int .w64 (BitVec.ofNat 64 idx), .int .w64 onesPtr, .int .w64 0x7ffffffffffffffe#64,
       .int .w64 (BitVec.ofNat 64 (4 * n)), .int .w64 fp, .int .w64 24#64,
       .v128 v8, .v128 v9, .v128 v10, .int .w64 ptPtr,
       .v128 q2, .int .w64 1#64, .v128 (pack4h 1#16 1#16 1#16 1#16),
       .v128 q0, .v128 (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16)] := by
  intro n
  prog_steps_block
  suffices hloop : ∀ (rem k : Nat),
      1 ≤ rem → k + rem = n →
      (ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 n) ∗
       ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 j) ∗
       ptsToUninit (ab 0 + 40#64) 8 ∗
       OnesSimdSlots (ab 0) ∗
       ptsToUninit (ab 0 + 280#64) 8 ∗
       ptsToUninit (ab 0 + 432#64) 8 ∗
       ptsToUninit (ab 0 + 880#64) 24 ∗
       ptsToUninit (ab 0 + 1264#64) 24 ∗
       ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       ptsTo onesPtr .full (ptListLeBytes (completeOnes 0 k)) ∗
       ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * k)) (4 * rem) ∗
       m.Block onesPtr (4 * n) ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap (pa - mallocPhysCost (4 * n)) (sa - mallocSlotsCost (4 * n)) ∗ R) ⊢
      (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 163
        [.int .w64 (BitVec.ofNat 64 rem), .int .w64 onesPtr, .int .w64 0x7ffffffffffffffe#64,
         .int .w64 (BitVec.ofNat 64 (4 * n)), .int .w64 fp,
         .int .w64 (onesPtr + BitVec.ofNat 64 (4 * k) + 2#64),
         .int .w64 24#64, .v128 v8, .v128 v9, .v128 v10, .int .w64 ptPtr,
         .int .w64 (ptPtr + BitVec.ofNat 64 (4 * k)),
         .v128 q2, .int .w64 1#64, .v128 (pack4h 1#16 1#16 1#16 1#16),
         .v128 q0, .v128 (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16)] by
    have h4i : (BitVec.ofNat 64 idx <<< 2) = BitVec.ofNat 64 (4 * idx) := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    have hsub : BitVec.ofNat 64 n - BitVec.ofNat 64 idx = BitVec.ofNat 64 (n - idx) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp; omega
    rw [h4i, hsub]
    exact hloop (n - idx) idx (by omega) (by omega)
  intro rem
  induction rem with
  | zero => intro _ h1; omega
  | succ rem' ih =>
    intro k _ hsum
    have hk_lt : k < ys.length := by omega
    have hys_sp : ys = ys.take k ++ ys[k]'hk_lt :: ys.drop (k + 1) := by
      have h1 := (List.take_append_drop k ys).symm
      rw [List.drop_eq_getElem_cons hk_lt] at h1; exact h1
    have hpt_sp : ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) =
        (ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 (ys.take k))) ∗
         ptsToU16 (ptPtr + BitVec.ofNat 64 (4 * k)) .full (BitVec.ofNat 16 k) ∗
         ptsToU16 (ptPtr + BitVec.ofNat 64 (4 * k) + 2#64) .full (ys[k]'hk_lt).value ∗
         ptsTo (ptPtr + BitVec.ofNat 64 (4 * (k + 1))) .full (ptListLeBytes (PolyEncoder.enumeratePts (k + 1) (ys.drop (k + 1))))) := by
      conv_lhs => rw [hys_sp, enumeratePts_append, ptListLeBytes_append,
        ptsTo_append (by simp [ptListLeBytes_length, enumeratePts_length]; omega)]
      rw [ptListLeBytes_length, enumeratePts_length, List.length_take_of_le (by omega),
          show k * 4 = 4 * k by omega, Nat.zero_add]
      congr 1
      simp only [PolyEncoder.enumeratePts, ptListLeBytes, List.flatMap_cons, List.append_assoc]
      rw [ptsTo_append (by simp [enumeratePts_length]; omega), length_leBytes16,
          ptsTo_append (by simp [enumeratePts_length]; omega), length_leBytes16,
          BitVec.add_assoc (ptPtr + BitVec.ofNat 64 (4 * k)), show (2#64 + 2#64 : BitVec 64) = 4#64 from rfl,
          show (ptPtr + BitVec.ofNat 64 (4 * k)) + 4#64 = ptPtr + BitVec.ofNat 64 (4 * (k + 1)) by
            rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add,
                show 4 * k + 4 = 4 * (k + 1) by omega]]
      rfl
    have hun_sp : ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * k)) (4 * (rem' + 1)) =
        (ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * k)) 4 ∗
         ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * (k + 1))) (4 * rem')) := by
      have h4 : (onesPtr + BitVec.ofNat 64 (4 * k)) + 4#64 = onesPtr + BitVec.ofNat 64 (4 * (k + 1)) := by
        rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add,
            show 4 * k + 4 = 4 * (k + 1) by omega]
      rw [show 4 * (rem' + 1) = 4 + 4 * rem' by omega, ptsToUninit_add (by omega), h4]
    rw [hpt_sp, hun_sp]
    prog_steps_block
    have hjoin_ones :
        (ptsTo onesPtr .full (ptListLeBytes (completeOnes 0 k)) ∗
         ptsTo (onesPtr + BitVec.ofNat 64 (4 * k)) .full
           (leBytes32 (bvInsertBits 16 16 (BitVec.zeroExtend 32 (BitVec.ofNat 16 k)) 1#32))) =
        ptsTo onesPtr .full (ptListLeBytes (completeOnes 0 (k + 1))) := by
      conv_rhs =>
        rw [completeOnes_append 0 k 1, Nat.zero_add, ptListLeBytes_append,
            ptsTo_append (by simp [ptListLeBytes_length, completeOnes_length]; omega),
            ptListLeBytes_length, completeOnes_length, show k * 4 = 4 * k by omega]
      rw [show (1#32 : BitVec 32) = BitVec.zeroExtend 32 1#16 from rfl, leBytes32_bvInsertBits_16]
      simp only [completeOnes, ptListLeBytes, List.flatMap_cons, List.flatMap_nil, GF16.new, GF16.ONE, List.append_nil]
    cases rem' with
    | zero =>
      prog_branch_false by simp
      refine Entails.trans ?_ (v5_basis_alloc_164 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
        hwcapStackNeed hwcapInv ab post fp hfp j ys ptPtr onesPtr q0 q2 v8 v9 v10 pa sa
        (ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗ R)
        hn2 hn65536 hne3 hne5 hne30 hne34 hne36 hpa hsa hones_ne hones_al hones_bnd hsimd
        (fun b s v8' v9' v10' hs' hb1 hb2 hb3 hs1 hs2 hs3 =>
          Entails.trans (by sep_perm) (hk104 b s v8' v9' v10' hs' hb1 hb2 hb3 hs1 hs2 hs3)))
      rw [show k + 1 = n by omega] at hjoin_ones
      simp only [Val.encodeLE, Val.asInt, ↓reduceDIte]
      rw [show 4 * 0 = 0 by rfl, ptsToUninit_zero, hpt_sp, ← hjoin_ones]; sep_perm
    | succ rem'' =>
      prog_branch_true by
        simp only [bne_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
      have hsub : BitVec.ofNat 64 (rem'' + 1 + 1) - 1#64 = BitVec.ofNat 64 (rem'' + 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp; omega
      have hpt_next : (ptPtr + BitVec.ofNat 64 (4 * k)) + 4#64 = ptPtr + BitVec.ofNat 64 (4 * (k + 1)) := by
        rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add,
            show 4 * k + 4 = 4 * (k + 1) by omega]
      have ho_next : onesPtr + BitVec.ofNat 64 (4 * k) + 6#64 = onesPtr + BitVec.ofNat 64 (4 * (k + 1)) + 2#64 := by
        rw [show (6#64 : BitVec 64) = 4#64 + 2#64 from rfl,
            ← BitVec.add_assoc (onesPtr + BitVec.ofNat 64 (4 * k)),
            BitVec.add_assoc onesPtr, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add,
            show 4 * k + 4 = 4 * (k + 1) by omega]
      rw [hsub, hpt_next, ho_next]
      refine Entails.trans ?_ (ih (k + 1) (by omega) (by omega))
      simp only [Val.encodeLE, Val.asInt, ↓reduceDIte]
      rw [hpt_sp, ← hjoin_ones]; sep_perm

private theorem v5_ones_loop4_160 (fp : BitVec 64) (hfp : fp = ab 0 + 1360#64)
    (j idx : Nat) (ys : List GF16) (ptPtr onesPtr : BitVec 64)
    (q0 _q2 v8 v9 v10 : BitVec 128) (pa sa : Nat) (R : SepProp)
    (hn5 : 5 ≤ ys.length) (hn65536 : ys.length ≤ 65536) (hidx_mod : idx % 4 = 0) (hrem_gt4 : 4 < ys.length - idx)
    (hne3 : ys.length ≠ 3) (hne5 : ys.length ≠ 5) (hne30 : ys.length ≠ 30)
    (hne34 : ys.length ≠ 34) (hne36 : ys.length ≠ 36)
    (hpa : basisMaxPhysCost ys.length ≤ pa) (hsa : basisMaxSlotsCost ys.length ≤ sa)
    (hones_ne : onesPtr ≠ 0#64) (hones_al : onesPtr.toNat % 2 = 0)
    (hones_bnd : onesPtr.toNat + 4 * ys.length ≤ 2 ^ 64)
    (hsimd : SimdRegsOk v8 v9 v10)
    (hk104 : BasisDoneCont m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      ab post fp j ys ptPtr pa sa
      (ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       OnesSimdSlots (ab 0) ∗
       ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToUninit (ab 0 + 280#64) 8 ∗
       ptsToUninit (ab 0 + 432#64) 8 ∗ ptsToUninit (ab 0 + 1264#64) 24 ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ R)) :
    let n := ys.length
    (ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 n) ∗
     ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 j) ∗
     ptsToUninit (ab 0 + 40#64) 8 ∗
     OnesSimdSlots (ab 0) ∗
     ptsToUninit (ab 0 + 280#64) 8 ∗
     ptsToUninit (ab 0 + 432#64) 8 ∗
     ptsToUninit (ab 0 + 880#64) 24 ∗
     ptsToUninit (ab 0 + 1264#64) 24 ∗
     ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
     ptsTo onesPtr .full (ptListLeBytes (completeOnes 0 idx)) ∗
     ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * idx)) (4 * (n - idx)) ∗
     m.Block onesPtr (4 * n) ∗
     ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
     m.Heap (pa - mallocPhysCost (4 * n)) (sa - mallocSlotsCost (4 * n)) ∗ R) ⊢
    (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 160
      [.int .w64 (BitVec.ofNat 64 idx), .int .w64 onesPtr, .int .w64 0x7ffffffffffffffe#64,
       .int .w64 (BitVec.ofNat 64 (4 * n)), .int .w64 fp, .int .w64 24#64,
       .v128 v8, .v128 v9, .v128 v10, .int .w64 ptPtr,
       .int .w64 1#64, .v128 (pack4h 1#16 1#16 1#16 1#16),
       .v128 q0, .v128 (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16)] := by
  intro n
  prog_steps_block
  let tail4 : Nat := if n % 4 = 0 then 4 else n % 4
  let end4 : Nat := n - tail4
  have htail_bnd : 1 ≤ tail4 ∧ tail4 ≤ 4 := by dsimp [tail4]; split <;> omega
  have hend4_ge : idx + 4 ≤ end4 := by dsimp [end4, tail4]; split <;> omega
  have hchunks_eq : (end4 - idx) % 4 = 0 := by dsimp [end4, tail4]; split <;> omega
  have hcsel : (if ((BitVec.ofNat 64 n &&& 3#64) == 0#64) = true
      then 4#64 else BitVec.ofNat 64 n &&& 3#64) = BitVec.ofNat 64 tail4 := by
    have hand : (BitVec.ofNat 64 n &&& 3#64) = BitVec.ofNat 64 (n % 4) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat, show (3#64 : BitVec 64).toNat = 3 from rfl,
        Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n % 4 < 2 ^ 64 by omega)]
      simpa using Nat.and_two_pow_sub_one_eq_mod n 2
    rw [hand]; dsimp [tail4]
    by_cases h0 : n % 4 = 0
    · simp [h0]
    · have hne : (BitVec.ofNat 64 (n % 4) == 0#64) = false := by
        simp only [beq_eq_false_iff_ne]; intro heq; have := congrArg BitVec.toNat heq; simp at this; omega
      simp [h0, hne]
  have h4i : (BitVec.ofNat 64 idx <<< 2) = BitVec.ofNat 64 (4 * idx) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hend4_bv : BitVec.ofNat 64 n - BitVec.ofNat 64 tail4 = BitVec.ofNat 64 end4 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp [end4]; omega
  have hneg : BitVec.ofNat 64 tail4 + BitVec.ofNat 64 idx - BitVec.ofNat 64 n =
      -(BitVec.ofNat 64 (end4 - idx)) := by
    apply BitVec.eq_of_toNat_eq
    have h1 : BitVec.ofNat 64 tail4 + BitVec.ofNat 64 idx = BitVec.ofNat 64 (tail4 + idx) := by rw [← BitVec.ofNat_add]
    rw [h1, BitVec.toNat_sub, BitVec.toNat_neg]; simp [end4]; omega
  have hcsel_val : (if ((BitVec.ofNat 64 n &&& 3#64) == 0#64) = true
      then Val.int .w64 4#64 else Val.int .w64 (BitVec.ofNat 64 n &&& 3#64)) =
      Val.int .w64 (BitVec.ofNat 64 tail4) := by
    rw [← hcsel]; split <;> rfl
  -- B160 has `select` inside ops, which splits on `(n &&& 3 == 0)`
  suffices hloop : ∀ (iters k : Nat),
      1 ≤ iters → k + 4 * iters = end4 →
      (ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 n) ∗
       ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 j) ∗
       ptsToUninit (ab 0 + 40#64) 8 ∗
       OnesSimdSlots (ab 0) ∗
       ptsToUninit (ab 0 + 280#64) 8 ∗
       ptsToUninit (ab 0 + 432#64) 8 ∗
       ptsToUninit (ab 0 + 880#64) 24 ∗
       ptsToUninit (ab 0 + 1264#64) 24 ∗
       ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       ptsTo onesPtr .full (ptListLeBytes (completeOnes 0 k)) ∗
       ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * k)) (4 * (n - k)) ∗
       m.Block onesPtr (4 * n) ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap (pa - mallocPhysCost (4 * n)) (sa - mallocSlotsCost (4 * n)) ∗ R) ⊢
      (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 161
        [.int .w64 (BitVec.ofNat 64 end4), .int .w64 onesPtr, .int .w64 0x7ffffffffffffffe#64,
         .int .w64 (BitVec.ofNat 64 (4 * n)), .int .w64 fp,
         .int .w64 (-(BitVec.ofNat 64 (4 * iters))),
         .int .w64 24#64, .v128 v8, .v128 v9, .v128 v10, .int .w64 ptPtr,
         .int .w64 (onesPtr + BitVec.ofNat 64 (4 * k)),
         .int .w64 (ptPtr + BitVec.ofNat 64 (4 * k)),
         .int .w64 1#64, .v128 (pack4h 1#16 1#16 1#16 1#16),
         .v128 q0, .v128 (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16)] by
    rw [hcsel, h4i, hend4_bv, hneg, show end4 - idx = 4 * ((end4 - idx) / 4) by omega]
    exact hloop ((end4 - idx) / 4) idx (by omega) (by omega)
  intro iters
  induction iters with
  | zero => intro _ h1; omega
  | succ it' ih =>
    intro k _ hsum
    have hk4 : k + 4 ≤ ys.length := by omega
    have hys_sp : ys = ys.take k ++ [ys[k], ys[k + 1], ys[k + 2], ys[k + 3]] ++ ys.drop (k + 4) := by
      have h0 := (List.take_append_drop k ys).symm
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
          List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)] at h0
      simp only [List.append_assoc, List.cons_append, List.nil_append] at h0 ⊢; exact h0
    let y0 := (ys[k]'(by omega)).value
    let y1 := (ys[k + 1]'(by omega)).value
    let y2 := (ys[k + 2]'(by omega)).value
    let y3 := (ys[k + 3]'(by omega)).value
    have hpt_sp : ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) =
        (ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 (ys.take k))) ∗
         ptsToU64 (ptPtr + BitVec.ofNat 64 (4 * k)) .full
           ((pack4h (BitVec.ofNat 16 k) y0 (BitVec.ofNat 16 (k + 1)) y1).truncate 64) ∗
         ptsToU32 (ptPtr + BitVec.ofNat 64 (4 * k) + 8#64) .full (y2 ++ BitVec.ofNat 16 (k + 2)) ∗
         ptsToU16 (ptPtr + BitVec.ofNat 64 (4 * k) + 12#64) .full (BitVec.ofNat 16 (k + 3)) ∗
         ptsToU16 (ptPtr + BitVec.ofNat 64 (4 * k) + 14#64) .full y3 ∗
         ptsTo (ptPtr + BitVec.ofNat 64 (4 * (k + 4))) .full
           (ptListLeBytes (PolyEncoder.enumeratePts (k + 4) (ys.drop (k + 4))))) := by
      conv_lhs => rw [hys_sp, List.append_assoc, enumeratePts_append, ptListLeBytes_append,
        ptsTo_append (by simp [ptListLeBytes_length, enumeratePts_length]; omega)]
      rw [ptListLeBytes_length, enumeratePts_length, List.length_take_of_le (by omega),
          show k * 4 = 4 * k by omega, Nat.zero_add]
      congr 1
      rw [enumeratePts_append, ptListLeBytes_append,
          ptsTo_append (by simp [ptListLeBytes_length, enumeratePts_length]; omega),
          ptListLeBytes_length, enumeratePts_length,
          show ([ys[k], ys[k + 1], ys[k + 2], ys[k + 3]] : List GF16).length * 4 = 16 by rfl,
          show (ptPtr + BitVec.ofNat 64 (4 * k)) + 16#64 = ptPtr + BitVec.ofNat 64 (4 * (k + 4)) by
            rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add,
                show 4 * k + 16 = 4 * (k + 4) by omega]]
      simp only [PolyEncoder.enumeratePts, GF16.new]
      rw [pt4_ptsTo_split]
      simp only [Nat.add_assoc, Nat.reduceAdd, sepConj_assoc]; rfl
    have hun_sp : ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * k)) (4 * (n - k)) =
        (ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * k)) 8 ∗
         ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * k) + 8#64) 8 ∗
         ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * (k + 4))) (4 * (n - (k + 4)))) := by
      have h16 : (onesPtr + BitVec.ofNat 64 (4 * k) + 8#64) + 8#64 = onesPtr + BitVec.ofNat 64 (4 * (k + 4)) := by
        rw [BitVec.add_assoc, show (8#64 + 8#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
            BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * k + 16 = 4 * (k + 4) by omega]
      rw [show 4 * (n - k) = 8 + (8 + 4 * (n - (k + 4))) by omega,
          ptsToUninit_add (by omega), ptsToUninit_add (by omega), h16]
    rw [hpt_sp, hun_sp]
    prog_steps_block
    have hgath := gather4h_v5_eq (BitVec.ofNat 16 k) y0 (BitVec.ofNat 16 (k + 1)) y1
      (BitVec.ofNat 16 (k + 2)) y2 (BitVec.ofNat 16 (k + 3))
    have hstore16 :
        (ptsTo (onesPtr + BitVec.ofNat 64 (4 * k)) .full
           (leBytes64 (BitVec.truncate 64 (ProofLib.Arm64.V4.simdInterleaveChunkVals false 1#2 2
             (insGpr16 (insElem16 (insElem16
               (setSimdLane ((pack4h (BitVec.ofNat 16 k) y0 (BitVec.ofNat 16 (k + 1)) y1).truncate 64 |>.zeroExtend 128)
                 32 2 ((y2 ++ BitVec.ofNat 16 (k + 2)).zeroExtend 128) |||
                setSimdLane ((pack4h (BitVec.ofNat 16 k) y0 (BitVec.ofNat 16 (k + 1)) y1).truncate 64 |>.zeroExtend 128)
                 32 2 ((y2 ++ BitVec.ofNat 16 (k + 2)).zeroExtend 128))
               (setSimdLane ((pack4h (BitVec.ofNat 16 k) y0 (BitVec.ofNat 16 (k + 1)) y1).truncate 64 |>.zeroExtend 128)
                 32 2 ((y2 ++ BitVec.ofNat 16 (k + 2)).zeroExtend 128)) 1 2)
               (setSimdLane ((pack4h (BitVec.ofNat 16 k) y0 (BitVec.ofNat 16 (k + 1)) y1).truncate 64 |>.zeroExtend 128)
                 32 2 ((y2 ++ BitVec.ofNat 16 (k + 2)).zeroExtend 128)) 2 4)
               ((BitVec.signExtend 32 (BitVec.ofNat 16 (k + 3))).zeroExtend 64) 3)
             (pack4h 1#16 1#16 1#16 1#16) 0#128 0#128 0))) ∗
         ptsTo (onesPtr + BitVec.ofNat 64 (4 * k) + 8#64) .full
           (leBytes64 (BitVec.truncate 64 (ProofLib.Arm64.V4.simdInterleaveChunkVals false 1#2 2
             (insGpr16 (insElem16 (insElem16
               (setSimdLane ((pack4h (BitVec.ofNat 16 k) y0 (BitVec.ofNat 16 (k + 1)) y1).truncate 64 |>.zeroExtend 128)
                 32 2 ((y2 ++ BitVec.ofNat 16 (k + 2)).zeroExtend 128) |||
                setSimdLane ((pack4h (BitVec.ofNat 16 k) y0 (BitVec.ofNat 16 (k + 1)) y1).truncate 64 |>.zeroExtend 128)
                 32 2 ((y2 ++ BitVec.ofNat 16 (k + 2)).zeroExtend 128))
               (setSimdLane ((pack4h (BitVec.ofNat 16 k) y0 (BitVec.ofNat 16 (k + 1)) y1).truncate 64 |>.zeroExtend 128)
                 32 2 ((y2 ++ BitVec.ofNat 16 (k + 2)).zeroExtend 128)) 1 2)
               (setSimdLane ((pack4h (BitVec.ofNat 16 k) y0 (BitVec.ofNat 16 (k + 1)) y1).truncate 64 |>.zeroExtend 128)
                 32 2 ((y2 ++ BitVec.ofNat 16 (k + 2)).zeroExtend 128)) 2 4)
               ((BitVec.signExtend 32 (BitVec.ofNat 16 (k + 3))).zeroExtend 64) 3)
             (pack4h 1#16 1#16 1#16 1#16) 0#128 0#128 1)))) =
        ptsTo (onesPtr + BitVec.ofNat 64 (4 * k)) .full (ptListLeBytes (completeOnes k 4)) := by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 (leBytes64 _).length by simp, ← ptsTo_append (by simp)]
      congr 1
      rw [leBytes64_interleave_4h _ _ _ _ _ _ _ _ hgath rfl]
      simp only [completeOnes, ptListLeBytes, List.flatMap_cons, List.flatMap_nil, GF16.new, GF16.ONE,
        Nat.add_assoc, List.append_assoc, List.append_nil]
    have hjoin_ones :
        (ptsTo onesPtr .full (ptListLeBytes (completeOnes 0 k)) ∗
         ptsTo (onesPtr + BitVec.ofNat 64 (4 * k)) .full (ptListLeBytes (completeOnes k 4))) =
        ptsTo onesPtr .full (ptListLeBytes (completeOnes 0 (k + 4))) := by
      rw [completeOnes_append 0 k 4, Nat.zero_add, ptListLeBytes_append,
          ptsTo_append (by simp [ptListLeBytes_length, completeOnes_length]; omega),
          ptListLeBytes_length, completeOnes_length, show k * 4 = 4 * k by omega]
    cases it' with
    | zero =>
      prog_branch_true by simp
      refine Entails.trans ?_ (v5_ones_scalar_162 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
        hwcapStackNeed hwcapInv ab post fp hfp j end4 ys ptPtr onesPtr q0 _ v8 v9 v10 pa sa R
        (by omega) hn65536 (by omega) hne3 hne5 hne30 hne34 hne36 hpa hsa hones_ne hones_al hones_bnd hsimd hk104)
      rw [show k + 4 = end4 by omega] at hpt_sp hjoin_ones ⊢
      simp only [Val.encodeLE, Val.as64]
      dsimp +zetaDelta only at hpt_sp hstore16 hjoin_ones ⊢
      rw [hpt_sp, ← hjoin_ones, ← hstore16]; sep_perm
    | succ it'' =>
      have hnext_neg : -(BitVec.ofNat 64 (4 * (it'' + 1 + 1))) + 4#64 = -(BitVec.ofNat 64 (4 * (it'' + 1))) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_neg]; simp; omega
      prog_branch_false by
        rw [hnext_neg]; simp only [beq_eq_false_iff_ne]
        intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_neg] at this; simp at this; omega
      have hpt_next : (ptPtr + BitVec.ofNat 64 (4 * k)) + 16#64 = ptPtr + BitVec.ofNat 64 (4 * (k + 4)) := by
        rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add,
            show 4 * k + 16 = 4 * (k + 4) by omega]
      have ho_next : (onesPtr + BitVec.ofNat 64 (4 * k)) + 16#64 = onesPtr + BitVec.ofNat 64 (4 * (k + 4)) := by
        rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add,
            show 4 * k + 16 = 4 * (k + 4) by omega]
      rw [hnext_neg, hpt_next, ho_next]
      refine Entails.trans ?_ (ih (k + 4) (by omega) (by omega))
      simp only [Val.encodeLE, Val.as64]
      dsimp +zetaDelta only at hpt_sp hstore16 hjoin_ones ⊢
      rw [hpt_sp, ← hjoin_ones, ← hstore16]; sep_perm

private theorem v5_ones_loop16_157 (fp : BitVec 64) (hfp : fp = ab 0 + 1360#64)
    (j : Nat) (ys : List GF16) (ptPtr onesPtr : BitVec 64)
    (q2 v8 v9 v10 : BitVec 128) (pa sa : Nat) (R : SepProp)
    (hn17 : 17 ≤ ys.length) (hn65536 : ys.length ≤ 65536)
    (hne30 : ys.length ≠ 30) (hne34 : ys.length ≠ 34) (hne36 : ys.length ≠ 36)
    (hpa : basisMaxPhysCost ys.length ≤ pa) (hsa : basisMaxSlotsCost ys.length ≤ sa)
    (hones_ne : onesPtr ≠ 0#64) (hones_al : onesPtr.toNat % 2 = 0)
    (hones_bnd : onesPtr.toNat + 4 * ys.length ≤ 2 ^ 64)
    (hsimd : SimdRegsOk v8 v9 v10)
    (hk104 : BasisDoneCont m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      ab post fp j ys ptPtr pa sa
      (ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       OnesSimdSlots (ab 0) ∗
       ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToUninit (ab 0 + 280#64) 8 ∗
       ptsToUninit (ab 0 + 432#64) 8 ∗ ptsToUninit (ab 0 + 1264#64) 24 ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ R)) :
    let n := ys.length
    (ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 n) ∗
     ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 j) ∗
     ptsToUninit (ab 0 + 40#64) 8 ∗
     OnesSimdSlots (ab 0) ∗
     ptsToUninit (ab 0 + 280#64) 8 ∗
     ptsToUninit (ab 0 + 432#64) 8 ∗
     ptsToUninit (ab 0 + 880#64) 24 ∗
     ptsToUninit (ab 0 + 1264#64) 24 ∗
     ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
     ptsToUninit onesPtr (4 * n) ∗ m.Block onesPtr (4 * n) ∗
     ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
     m.Heap (pa - mallocPhysCost (4 * n)) (sa - mallocSlotsCost (4 * n)) ∗ R) ⊢
    (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 157
      [.int .w64 onesPtr, .int .w64 0x7ffffffffffffffe#64, .int .w64 (BitVec.ofNat 64 (4 * n)),
       .int .w64 fp, .int .w64 24#64, .v128 v8, .v128 v9, .v128 v10, .int .w64 ptPtr,
       .int .w64 (BitVec.ofNat 64 n), .v128 q2, .int .w64 1#64,
       .v128 (pack4h 1#16 1#16 1#16 1#16),
       .v128 (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16)] := by
  intro n
  prog_steps_block
  let tail16 : Nat := if n % 16 = 0 then 16 else n % 16
  let n16 : Nat := n - tail16
  have htail_bnd : 1 ≤ tail16 ∧ tail16 ≤ 16 := by dsimp [tail16]; split <;> omega
  have hn16_ge : 16 ≤ n16 ∧ n16 % 16 = 0 := by dsimp [n16, tail16]; split <;> omega
  have hcsel : (if ((BitVec.ofNat 64 n &&& 15#64) == 0#64) = true
      then 16#64 else BitVec.ofNat 64 n &&& 15#64) = BitVec.ofNat 64 tail16 := by
    have hand : (BitVec.ofNat 64 n &&& 15#64) = BitVec.ofNat 64 (n % 16) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat, show (15#64 : BitVec 64).toNat = 15 from rfl,
        Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n % 16 < 2 ^ 64 by omega)]
      simpa using Nat.and_two_pow_sub_one_eq_mod n 4
    rw [hand]; dsimp [tail16]
    by_cases h0 : n % 16 = 0
    · simp [h0]
    · have hne : (BitVec.ofNat 64 (n % 16) == 0#64) = false := by
        simp only [beq_eq_false_iff_ne]; intro heq; have := congrArg BitVec.toNat heq; simp at this; omega
      simp [h0, hne]
  have hn16_bv : BitVec.ofNat 64 n - BitVec.ofNat 64 tail16 = BitVec.ofNat 64 n16 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp [n16]; omega
  suffices hloop : ∀ (iters k : Nat),
      1 ≤ iters → k + 16 * iters = n16 →
      (ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 n) ∗
       ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 j) ∗
       ptsToUninit (ab 0 + 40#64) 8 ∗
       OnesSimdSlots (ab 0) ∗
       ptsToUninit (ab 0 + 280#64) 8 ∗
       ptsToUninit (ab 0 + 432#64) 8 ∗
       ptsToUninit (ab 0 + 880#64) 24 ∗
       ptsToUninit (ab 0 + 1264#64) 24 ∗
       ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       ptsTo onesPtr .full (ptListLeBytes (completeOnes 0 k)) ∗
       ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * k)) (4 * (n - k)) ∗
       m.Block onesPtr (4 * n) ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap (pa - mallocPhysCost (4 * n)) (sa - mallocSlotsCost (4 * n)) ∗ R) ⊢
      (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 158
        [.int .w64 (BitVec.ofNat 64 n16), .int .w64 onesPtr, .int .w64 0x7ffffffffffffffe#64,
         .int .w64 (BitVec.ofNat 64 (4 * n)), .int .w64 fp, .int .w64 (BitVec.ofNat 64 tail16),
         .int .w64 24#64, .v128 v8, .v128 v9, .v128 v10, .int .w64 ptPtr,
         .int .w64 (ptPtr + BitVec.ofNat 64 (4 * k) + 32#64),
         .int .w64 (onesPtr + BitVec.ofNat 64 (4 * k) + 32#64),
         .int .w64 (BitVec.ofNat 64 (16 * iters)),
         .v128 q2, .int .w64 1#64, .v128 (pack4h 1#16 1#16 1#16 1#16),
         .v128 (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16)] by
    rw [hcsel, hn16_bv]
    have h := hloop (n16 / 16) 0 (by omega) (by omega)
    rw [show 16 * (n16 / 16) = n16 by omega] at h
    simp only [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, completeOnes, ptListLeBytes, List.flatMap_nil, ptsTo_nil] at h
    exact Entails.trans (by sep_perm) h
  intro iters
  induction iters with
  | zero => intro _ h1; omega
  | succ it' ih =>
    intro k _ hsum
    have hk16 : k + 16 ≤ ys.length := by omega
    let ysLo := [ys[k]'(by omega), ys[k+1]'(by omega), ys[k+2]'(by omega), ys[k+3]'(by omega),
                 ys[k+4]'(by omega), ys[k+5]'(by omega), ys[k+6]'(by omega), ys[k+7]'(by omega)]
    let ysHi := [ys[k+8]'(by omega), ys[k+9]'(by omega), ys[k+10]'(by omega), ys[k+11]'(by omega),
                 ys[k+12]'(by omega), ys[k+13]'(by omega), ys[k+14]'(by omega), ys[k+15]'(by omega)]
    have hys_sp : ys = ys.take k ++ ysLo ++ ysHi ++ ys.drop (k + 16) := by
      simp [ysLo, ysHi, List.append_assoc]
    let baseP := ptPtr + BitVec.ofNat 64 (4 * k)
    let baseO := onesPtr + BitVec.ofNat 64 (4 * k)
    have hpt_sp : ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) =
        (ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 (ys.take k))) ∗
         ptsToU128 baseP .full (pack8h (BitVec.ofNat 16 k) (ys[k]'(by omega)).value (BitVec.ofNat 16 (k+1)) (ys[k+1]'(by omega)).value
           (BitVec.ofNat 16 (k+2)) (ys[k+2]'(by omega)).value (BitVec.ofNat 16 (k+3)) (ys[k+3]'(by omega)).value) ∗
         ptsToU64 (baseP + 16#64) .full ((pack4h (BitVec.ofNat 16 (k+4)) (ys[k+4]'(by omega)).value (BitVec.ofNat 16 (k+5)) (ys[k+5]'(by omega)).value).truncate 64) ∗
         ptsToU32 (baseP + 24#64) .full ((ys[k+6]'(by omega)).value ++ BitVec.ofNat 16 (k+6)) ∗
         ptsToU16 (baseP + 28#64) .full (BitVec.ofNat 16 (k+7)) ∗
         ptsToU16 (baseP + 30#64) .full (ys[k+7]'(by omega)).value ∗
         ptsToU128 (baseP + 32#64) .full (pack8h (BitVec.ofNat 16 (k+8)) (ys[k+8]'(by omega)).value (BitVec.ofNat 16 (k+9)) (ys[k+9]'(by omega)).value
           (BitVec.ofNat 16 (k+10)) (ys[k+10]'(by omega)).value (BitVec.ofNat 16 (k+11)) (ys[k+11]'(by omega)).value) ∗
         ptsToU64 (baseP + 32#64 + 16#64) .full ((pack4h (BitVec.ofNat 16 (k+12)) (ys[k+12]'(by omega)).value (BitVec.ofNat 16 (k+13)) (ys[k+13]'(by omega)).value).truncate 64) ∗
         ptsToU32 (baseP + 32#64 + 24#64) .full ((ys[k+14]'(by omega)).value ++ BitVec.ofNat 16 (k+14)) ∗
         ptsToU16 (baseP + 32#64 + 28#64) .full (BitVec.ofNat 16 (k+15)) ∗
         ptsToU16 (baseP + 32#64 + 30#64) .full (ys[k+15]'(by omega)).value ∗
         ptsTo (ptPtr + BitVec.ofNat 64 (4 * (k + 16))) .full
           (ptListLeBytes (PolyEncoder.enumeratePts (k + 16) (ys.drop (k + 16))))) := by
      conv_lhs => rw [hys_sp, List.append_assoc, List.append_assoc, enumeratePts_append, ptListLeBytes_append,
        ptsTo_append (by simp [ptListLeBytes_length, enumeratePts_length, ysLo, ysHi]; omega)]
      rw [ptListLeBytes_length, enumeratePts_length, List.length_take_of_le (by omega),
          show k * 4 = 4 * k by omega, Nat.zero_add]
      congr 1
      rw [enumeratePts_append, ptListLeBytes_append,
          ptsTo_append (by simp [ptListLeBytes_length, enumeratePts_length, ysLo, ysHi]; omega),
          ptListLeBytes_length, enumeratePts_length, show ysLo.length = 8 by rfl,
          show (8 * 4 : Nat) = 32 by rfl]
      rw [show ptsTo baseP .full (ptListLeBytes (PolyEncoder.enumeratePts k ysLo)) =
          (ptsToU128 baseP .full (pack8h (BitVec.ofNat 16 k) (ys[k]'(by omega)).value
             (BitVec.ofNat 16 (k+1)) (ys[k+1]'(by omega)).value (BitVec.ofNat 16 (k+2)) (ys[k+2]'(by omega)).value
             (BitVec.ofNat 16 (k+3)) (ys[k+3]'(by omega)).value) ∗
           ptsToU64 (baseP + 16#64) .full ((pack4h (BitVec.ofNat 16 (k+4)) (ys[k+4]'(by omega)).value
             (BitVec.ofNat 16 (k+5)) (ys[k+5]'(by omega)).value).truncate 64) ∗
           ptsToU32 (baseP + 24#64) .full ((ys[k+6]'(by omega)).value ++ BitVec.ofNat 16 (k+6)) ∗
           ptsToU16 (baseP + 28#64) .full (BitVec.ofNat 16 (k+7)) ∗
           ptsToU16 (baseP + 30#64) .full (ys[k+7]'(by omega)).value) by
        simp only [ysLo, PolyEncoder.enumeratePts, GF16.new]; rw [pt8_ptsTo_split baseP]]
      rw [enumeratePts_append, ptListLeBytes_append,
          ptsTo_append (by simp [ptListLeBytes_length, enumeratePts_length, ysHi]; omega),
          ptListLeBytes_length, enumeratePts_length, show ysHi.length = 8 by rfl,
          show (8 * 4 : Nat) = 32 by rfl,
          show (baseP + 32#64) + 32#64 = ptPtr + BitVec.ofNat 64 (4 * (k + 16)) by
            dsimp [baseP]; rw [BitVec.add_assoc, show (32#64 + 32#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl,
              BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * k + 64 = 4 * (k + 16) by omega]]
      rw [show ptsTo (baseP + 32#64) .full (ptListLeBytes (PolyEncoder.enumeratePts (k + 8) ysHi)) =
          (ptsToU128 (baseP + 32#64) .full (pack8h (BitVec.ofNat 16 (k+8)) (ys[k+8]'(by omega)).value
             (BitVec.ofNat 16 (k+9)) (ys[k+9]'(by omega)).value (BitVec.ofNat 16 (k+10)) (ys[k+10]'(by omega)).value
             (BitVec.ofNat 16 (k+11)) (ys[k+11]'(by omega)).value) ∗
           ptsToU64 (baseP + 32#64 + 16#64) .full ((pack4h (BitVec.ofNat 16 (k+12)) (ys[k+12]'(by omega)).value
             (BitVec.ofNat 16 (k+13)) (ys[k+13]'(by omega)).value).truncate 64) ∗
           ptsToU32 (baseP + 32#64 + 24#64) .full ((ys[k+14]'(by omega)).value ++ BitVec.ofNat 16 (k+14)) ∗
           ptsToU16 (baseP + 32#64 + 28#64) .full (BitVec.ofNat 16 (k+15)) ∗
           ptsToU16 (baseP + 32#64 + 30#64) .full (ys[k+15]'(by omega)).value) by
        simp only [ysHi, PolyEncoder.enumeratePts, GF16.new]; rw [pt8_ptsTo_split (baseP + 32#64)]]
      simp only [sepConj_assoc]
    have hun_sp : ptsToUninit baseO (4 * (n - k)) =
        (ptsToUninit baseO 16 ∗ ptsToUninit (baseO + 16#64) 16 ∗
         ptsToUninit (baseO + 32#64) 16 ∗ ptsToUninit (baseO + 32#64 + 16#64) 16 ∗
         ptsToUninit (onesPtr + BitVec.ofNat 64 (4 * (k + 16))) (4 * (n - (k + 16)))) := by
      have h64 : (baseO + 32#64 + 16#64) + 16#64 = onesPtr + BitVec.ofNat 64 (4 * (k + 16)) := by
        dsimp [baseO]; rw [BitVec.add_assoc, show (16#64 + 16#64 : BitVec 64) = 32#64 from rfl,
          BitVec.add_assoc, show (32#64 + 32#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl,
          BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * k + 64 = 4 * (k + 16) by omega]
      rw [show 4 * (n - k) = 16 + (16 + (16 + (16 + 4 * (n - (k + 16))))) by omega,
          ptsToUninit_add (by omega), ptsToUninit_add (by omega),
          ptsToUninit_add (by omega), ptsToUninit_add (by omega),
          BitVec.add_assoc baseO, show (16#64 + 16#64 : BitVec 64) = 32#64 from rfl, h64]
    have ha_48 : baseP + 32#64 + 16#64 = baseP + 48#64 := by rw [BitVec.add_assoc]; rfl
    have ha_56 : baseP + 32#64 + 24#64 = baseP + 56#64 := by rw [BitVec.add_assoc]; rfl
    have ha_60 : baseP + 32#64 + 28#64 = baseP + 60#64 := by rw [BitVec.add_assoc]; rfl
    have ha_62 : baseP + 32#64 + 30#64 = baseP + 62#64 := by rw [BitVec.add_assoc]; rfl
    have ho_48 : baseO + 32#64 + 16#64 = baseO + 48#64 := by rw [BitVec.add_assoc]; rfl
    rw [hpt_sp, hun_sp, ha_48, ha_56, ha_60, ha_62, ho_48]
    prog_steps_block
    rw [← ha_48, ← ha_56, ← ha_60, ← ha_62, ← ho_48]
    have hgLo := gather8h_v5_eq (BitVec.ofNat 16 k) (ys[k]'(by omega)).value
      (BitVec.ofNat 16 (k+1)) (ys[k+1]'(by omega)).value (BitVec.ofNat 16 (k+2)) (ys[k+2]'(by omega)).value
      (BitVec.ofNat 16 (k+3)) (ys[k+3]'(by omega)).value (BitVec.ofNat 16 (k+4)) (ys[k+4]'(by omega)).value
      (BitVec.ofNat 16 (k+5)) (ys[k+5]'(by omega)).value (BitVec.ofNat 16 (k+6)) (ys[k+6]'(by omega)).value
      (BitVec.ofNat 16 (k+7))
    have hgHi := gather8h_v5_eq (BitVec.ofNat 16 (k+8)) (ys[k+8]'(by omega)).value
      (BitVec.ofNat 16 (k+9)) (ys[k+9]'(by omega)).value (BitVec.ofNat 16 (k+10)) (ys[k+10]'(by omega)).value
      (BitVec.ofNat 16 (k+11)) (ys[k+11]'(by omega)).value (BitVec.ofNat 16 (k+12)) (ys[k+12]'(by omega)).value
      (BitVec.ofNat 16 (k+13)) (ys[k+13]'(by omega)).value (BitVec.ofNat 16 (k+14)) (ys[k+14]'(by omega)).value
      (BitVec.ofNat 16 (k+15))
    have hor1 : (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16 |||
        pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16) =
        pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16 := BitVec.or_self
    have hiLo := leBytes128_interleave_8h
      (BitVec.ofNat 16 k) (BitVec.ofNat 16 (k+1)) (BitVec.ofNat 16 (k+2)) (BitVec.ofNat 16 (k+3))
      (BitVec.ofNat 16 (k+4)) (BitVec.ofNat 16 (k+5)) (BitVec.ofNat 16 (k+6)) (BitVec.ofNat 16 (k+7))
      1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16
    have hiHi := leBytes128_interleave_8h
      (BitVec.ofNat 16 (k+8)) (BitVec.ofNat 16 (k+9)) (BitVec.ofNat 16 (k+10)) (BitVec.ofNat 16 (k+11))
      (BitVec.ofNat 16 (k+12)) (BitVec.ofNat 16 (k+13)) (BitVec.ofNat 16 (k+14)) (BitVec.ofNat 16 (k+15))
      1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16
    have hjoin_ones :
        (ptsTo onesPtr .full (ptListLeBytes (completeOnes 0 k)) ∗
         ptsTo baseO .full (ptListLeBytes (completeOnes k 8)) ∗
         ptsTo (baseO + 32#64) .full (ptListLeBytes (completeOnes (k + 8) 8))) =
        ptsTo onesPtr .full (ptListLeBytes (completeOnes 0 (k + 16))) := by
      rw [completeOnes_append 0 k 16, Nat.zero_add, show (16 : Nat) = 8 + 8 from rfl, completeOnes_append k 8 8,
          ptListLeBytes_append, ptListLeBytes_append,
          ptsTo_append (by simp [ptListLeBytes_length, completeOnes_length]; omega),
          ptListLeBytes_length, completeOnes_length, show k * 4 = 4 * k by omega,
          ptsTo_append (by simp [ptListLeBytes_length, completeOnes_length]),
          ptListLeBytes_length, completeOnes_length]
    have hptLo :
        (ptsTo baseO .full (leBytes128 (ProofLib.Arm64.V4.simdInterleaveChunkVals true 1#2 2
           (pack8h (BitVec.ofNat 16 k) (BitVec.ofNat 16 (k+1)) (BitVec.ofNat 16 (k+2)) (BitVec.ofNat 16 (k+3))
             (BitVec.ofNat 16 (k+4)) (BitVec.ofNat 16 (k+5)) (BitVec.ofNat 16 (k+6)) (BitVec.ofNat 16 (k+7)))
           (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16) 0#128 0#128 0)) ∗
         ptsTo (baseO + 16#64) .full (leBytes128 (ProofLib.Arm64.V4.simdInterleaveChunkVals true 1#2 2
           (pack8h (BitVec.ofNat 16 k) (BitVec.ofNat 16 (k+1)) (BitVec.ofNat 16 (k+2)) (BitVec.ofNat 16 (k+3))
             (BitVec.ofNat 16 (k+4)) (BitVec.ofNat 16 (k+5)) (BitVec.ofNat 16 (k+6)) (BitVec.ofNat 16 (k+7)))
           (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16) 0#128 0#128 1))) =
        ptsTo baseO .full (ptListLeBytes (completeOnes k 8)) := by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 (leBytes128 _).length by simp, ← ptsTo_append (by simp), hiLo]
      simp only [completeOnes, ptListLeBytes, List.flatMap_cons, List.flatMap_nil, GF16.new, GF16.ONE,
        Nat.add_assoc, List.append_assoc, List.append_nil]
    have hptHi :
        (ptsTo (baseO + 32#64) .full (leBytes128 (ProofLib.Arm64.V4.simdInterleaveChunkVals true 1#2 2
           (pack8h (BitVec.ofNat 16 (k+8)) (BitVec.ofNat 16 (k+9)) (BitVec.ofNat 16 (k+10)) (BitVec.ofNat 16 (k+11))
             (BitVec.ofNat 16 (k+12)) (BitVec.ofNat 16 (k+13)) (BitVec.ofNat 16 (k+14)) (BitVec.ofNat 16 (k+15)))
           (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16) 0#128 0#128 0)) ∗
         ptsTo (baseO + 32#64 + 16#64) .full (leBytes128 (ProofLib.Arm64.V4.simdInterleaveChunkVals true 1#2 2
           (pack8h (BitVec.ofNat 16 (k+8)) (BitVec.ofNat 16 (k+9)) (BitVec.ofNat 16 (k+10)) (BitVec.ofNat 16 (k+11))
             (BitVec.ofNat 16 (k+12)) (BitVec.ofNat 16 (k+13)) (BitVec.ofNat 16 (k+14)) (BitVec.ofNat 16 (k+15)))
           (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16) 0#128 0#128 1))) =
        ptsTo (baseO + 32#64) .full (ptListLeBytes (completeOnes (k + 8) 8)) := by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 (leBytes128 _).length by simp, ← ptsTo_append (by simp), hiHi]
      simp only [completeOnes, ptListLeBytes, List.flatMap_cons, List.flatMap_nil, GF16.new, GF16.ONE,
        Nat.add_assoc, List.append_assoc, List.append_nil]
    cases it' with
    | zero =>
      prog_branch_true by simp
      prog_steps_block
      by_cases hle4 : tail16 ≤ 4
      · prog_branch_true by simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat]; omega
        refine Entails.trans ?_ (v5_ones_scalar_162 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
          hwcapStackNeed hwcapInv ab post fp hfp j n16 ys ptPtr onesPtr _ q2 v8 v9 v10 pa sa R
          (by omega) hn65536 (by omega) (by omega) (by omega) hne30 hne34 hne36 hpa hsa hones_ne hones_al hones_bnd hsimd hk104)
        rw [show k + 16 = n16 by omega] at hpt_sp hjoin_ones ⊢
        simp only [Val.encodeLE]
        dsimp +zetaDelta only at hpt_sp hgLo hgHi hptLo hptHi hjoin_ones ⊢
        rw [hgLo, hgHi, hor1, hpt_sp, ← hjoin_ones, ← hptLo, ← hptHi]; sep_perm
      · prog_branch_false by simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat]; omega
        refine Entails.trans ?_ (v5_ones_loop4_160 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
          hwcapStackNeed hwcapInv ab post fp hfp j n16 ys ptPtr onesPtr _ q2 v8 v9 v10 pa sa R
          (by omega) hn65536 (by omega) (by omega) (by omega) (by omega) hne30 hne34 hne36 hpa hsa hones_ne hones_al hones_bnd hsimd hk104)
        rw [show k + 16 = n16 by omega] at hpt_sp hjoin_ones ⊢
        simp only [Val.encodeLE]
        dsimp +zetaDelta only at hpt_sp hgLo hgHi hptLo hptHi hjoin_ones ⊢
        rw [hgLo, hgHi, hor1, hpt_sp, ← hjoin_ones, ← hptLo, ← hptHi]; sep_perm
    | succ it'' =>
      have hsub : BitVec.ofNat 64 (16 * (it'' + 1 + 1)) - 16#64 = BitVec.ofNat 64 (16 * (it'' + 1)) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp; omega
      prog_branch_false by
        simp only [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
      have hpt_next : ptPtr + BitVec.ofNat 64 (4 * k) + 96#64 = ptPtr + BitVec.ofNat 64 (4 * (k + 16)) + 32#64 := by
        rw [show (96#64 : BitVec 64) = 64#64 + 32#64 from rfl,
          ← BitVec.add_assoc (ptPtr + BitVec.ofNat 64 (4 * k)), BitVec.add_assoc ptPtr,
          show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, ← BitVec.ofNat_add, show 4 * k + 64 = 4 * (k + 16) by omega]
      have ho_next : onesPtr + BitVec.ofNat 64 (4 * k) + 96#64 = onesPtr + BitVec.ofNat 64 (4 * (k + 16)) + 32#64 := by
        rw [show (96#64 : BitVec 64) = 64#64 + 32#64 from rfl,
          ← BitVec.add_assoc (onesPtr + BitVec.ofNat 64 (4 * k)), BitVec.add_assoc onesPtr,
          show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, ← BitVec.ofNat_add, show 4 * k + 64 = 4 * (k + 16) by omega]
      rw [hsub, hpt_next, ho_next]
      refine Entails.trans ?_ (ih (k + 16) (by omega) (by omega))
      simp only [Val.encodeLE]
      dsimp +zetaDelta only at hpt_sp hgLo hgHi hptLo hptHi hjoin_ones ⊢
      rw [hgLo, hgHi, hor1, hpt_sp, ← hjoin_ones, ← hptLo, ← hptHi]; sep_perm

theorem v5_basis_gen_80 (fp : BitVec 64) (hfp : fp = ab 0 + 1360#64)
    (j : Nat) (ys : List GF16) (ptPtr : BitVec 64)
    (v8 v9 v10 : BitVec 128) (pa sa : Nat) (R : SepProp)
    (hn2 : 2 ≤ ys.length) (hn65536 : ys.length ≤ 65536)
    (hne3 : ys.length ≠ 3) (hne5 : ys.length ≠ 5) (hne30 : ys.length ≠ 30)
    (hne34 : ys.length ≠ 34) (hne36 : ys.length ≠ 36)
    (hpa : basisMaxPhysCost ys.length ≤ pa) (hsa : basisMaxSlotsCost ys.length ≤ sa)
    (hsimd : SimdRegsOk v8 v9 v10)
    (hk104 : BasisDoneCont m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      ab post fp j ys ptPtr pa sa
      (ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       OnesSimdSlots (ab 0) ∗
       ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToUninit (ab 0 + 280#64) 8 ∗
       ptsToUninit (ab 0 + 432#64) 8 ∗ ptsToUninit (ab 0 + 1264#64) 24 ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ R)) :
    let n := ys.length
    (ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 n) ∗
     ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 j) ∗
     ptsToUninit (ab 0 + 40#64) 8 ∗
     OnesSimdSlots (ab 0) ∗
     ptsToUninit (ab 0 + 280#64) 8 ∗
     ptsToUninit (ab 0 + 432#64) 8 ∗
     ptsToUninit (ab 0 + 880#64) 24 ∗
     ptsToUninit (ab 0 + 1264#64) 24 ∗
     ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
     ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
     m.Heap pa sa ∗ R) ⊢
    (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 80
      [.int .w64 0x7ffffffffffffffe#64, .int .w64 (BitVec.ofNat 64 (4 * n)),
       .int .w64 fp, .int .w64 24#64, .v128 v8, .v128 v9, .v128 v10, .int .w64 ptPtr] := by
  intro n
  prog_steps_block
  prog_ext_call! (pnExt_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) => _
  prog_steps_block
  rename_i v8_1 hv8_1 v9_1 hv9_1 v10_1 hv10_1
  have hs1 := simdRegsOk_of_preserveLow64 hsimd hv8_1 hv9_1 hv10_1
  have h4n_nat : (BitVec.ofNat 64 (4 * n)).toNat = 4 * n := by simp; omega
  refine Entails.trans (by sep_perm) (bg_call_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
    hwcapStackNeed hwcapInv ab pa sa (BitVec.ofNat 64 (4 * n)) 2#64 (4 * n) rfl h4n_nat
    (by omega) (by simp [MAX_MALLOC_REQ]; omega) (by decide) (by simp; omega)
    (by dsimp [n] at *; unfold basisMaxPhysCost at hpa; omega)
    (by dsimp [n] at *; unfold basisMaxSlotsCost at hsa; omega)
    fun onesPtr hones_ne hones_al hones_bnd => ?_)
  prog_steps_block
  rename_i v8_2 hv8_2 v9_2 hv9_2 v10_2 hv10_2
  have hs2 := simdRegsOk_of_preserveLow64 hs1 hv8_2 hv9_2 hv10_2
  prog_branch_false by simp [hones_ne]
  rw [show OnesSimdSlots (ab 0) =
      ((∃ₛ q0 : BitVec 128, ptsToU128 (ab 0 + 208#64) .full q0) ∗
       ptsToU128 (ab 0 + 224#64) .full (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16) ∗
       (∃ₛ q2 : BitVec 128, ptsToU128 (ab 0 + 240#64) .full q2) ∗
       ptsToU128 (ab 0 + 256#64) .full (pack4h 1#16 1#16 1#16 1#16)) from rfl]
  simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  refine sepExists_elim fun q2 => sepExists_elim fun q0 => ?_
  have ha224 : ab 0 + 208#64 + 16#64 = ab 0 + 224#64 := by rw [BitVec.add_assoc]; rfl
  have ha256 : ab 0 + 240#64 + 16#64 = ab 0 + 256#64 := by rw [BitVec.add_assoc]; rfl
  rw [← ha224, ← ha256]
  prog_steps_block
  rw [ha224, ha256]
  have hrepack :
      (ptsToU128 (ab 0 + 208#64) .full q0 ∗
       ptsToU128 (ab 0 + 224#64) .full (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16) ∗
       ptsToU128 (ab 0 + 240#64) .full q2 ∗
       ptsToU128 (ab 0 + 256#64) .full (pack4h 1#16 1#16 1#16 1#16)) ⊢
      OnesSimdSlots (ab 0) := by
    unfold OnesSimdSlots
    exact sepConj_mono (sepExists_intro _ q0) (sepConj_mono Entails.rfl (sepConj_mono (sepExists_intro _ q2) Entails.rfl))
  by_cases hlt5 : n < 5
  · prog_branch_false by simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat]; omega
    prog_steps_block
    have h162 := v5_ones_scalar_162 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
      hwcapStackNeed hwcapInv ab post fp hfp j 0 ys ptPtr onesPtr q0 q2 v8_2 v9_2 v10_2 pa sa R
      hn2 hn65536 (by omega) hne3 hne5 hne30 hne34 hne36 hpa hsa hones_ne (by omega) hones_bnd.2 hs2 hk104
    refine Entails.trans ?_ h162
    simp only [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, completeOnes, ptListLeBytes, List.flatMap_nil, ptsTo_nil]
    exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hrepack) (by sep_perm))
  · prog_branch_true by simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat]; omega
    prog_steps_block
    by_cases hge17 : 17 ≤ n
    · prog_branch_true by simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat]; omega
      have h157 := v5_ones_loop16_157 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
        hwcapStackNeed hwcapInv ab post fp hfp j ys ptPtr onesPtr q2 v8_2 v9_2 v10_2 pa sa R
        hge17 hn65536 hne30 hne34 hne36 hpa hsa hones_ne (by omega) hones_bnd.2 hs2 hk104
      refine Entails.trans ?_ h157
      exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hrepack) (by sep_perm))
    · prog_branch_false by simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat]; omega
      prog_steps_block
      have h160 := v5_ones_loop4_160 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
        hwcapStackNeed hwcapInv ab post fp hfp j 0 ys ptPtr onesPtr q0 q2 v8_2 v9_2 v10_2 pa sa R
        (by omega) hn65536 (by omega) (by omega) hne3 hne5 hne30 hne34 hne36 hpa hsa
        hones_ne (by omega) hones_bnd.2 hs2 hk104
      refine Entails.trans ?_ h160
      simp only [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, completeOnes, ptListLeBytes, List.flatMap_nil, ptsTo_nil]
      exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hrepack) (by sep_perm))

end Blocks

end

end LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecBasisGen
