/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import GeneratedLean.VDec.MlKemV5KyberEncDecompShards.Meta -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim -- proof-setup: allow-public-import

import ProofLib.Arm64.Sep.Tactics
import ProofLib.Core.V5.Tier1.FuncBuf
import ProofLib.Arm64.V5.Arm64RawStep
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeMid
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot0
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024SerBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Ser11Aux
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencVPure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2NttMulPure
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4

/-!
# Wave 4C Phase 5 (`b211..b255` → `b256`): `kyber_encapsulate` `u` + `ct1` (ProofLib V5)

Proves blocks `211..255 → 256` of `GeneratedLean.VDec.MlKemV5KyberEncDecomp.mlkemV5KyberEnc_l1`
under `keptAllocaPlan 32992`:
- Part A (`b211..b249 → b250`): copies `e2` (`512` B) from `[12880..13392)` to `[1488..2000)`,
  zeroes `u[0..3]` (`2048` B) at `[28896..30944)` via `memset` (`sym 2`), and runs the 4-row outer
  loop computing `u[i] = Barrett(InvNTT(A^T[i] · rHat) + e1[i])` for `i = 0..3`.
- Part B (`b250..b255 → b256`): copies `u[0..3]` to `[12896..14944)` and runs the 4-poly
  Compress11 + Serialize11 loop writing `ct1` (`4 × 352 = 1408` B) to `[23152..24560)`.
- Preserves every stack byte outside `kyberEncReencUWritten` byte-for-byte via SL framing.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberEncV5ReencU

open _root_.Arm64 _root_.Arm64.Process
open AtomSep (
  Dfrac Entails SepProp emp emp_sepConj ptsTo ptsTo_append
  pure_sepConj_elim_left pure_sepConj_intro_left sepConj_assoc sepConj_emp sepConj_mono
)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open LibsignalBinary.Generated.Crypto (
  cst16_off2720Atom cst16_off2730Atom cst8_off138Atom cst8_off140Atom cst8_off148Atom
  lanon_20fd3809e27370e8d94213001821c248_0Atom
  libcrux_ml_kem_cst16_off3f0Atom libcrux_ml_kem_cst16_off400Atom
)
open GeneratedLean.VDec.MlKemV5KyberEncDecomp (mlkemV5KyberEnc_l1)
open CryptoGames.MLKEM (
  Poly Poly16 polyAdd polyInvNtt compressAndEncode vecDotNtt
  neonBarrettReduce16 neonMontgomeryReduce16 neonMontgomeryMul16
  neonPolyNttMul16 neonInvNttMontgomery16 bytesToPoly16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (zetaTableAt)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane16 lane8 lane32 lane64 pack8x16 pack4x32 pack2x64 pack16x8 dup8x16
  lane16_pack8x16 pack8x16_lane16 lane16_dup8x16 PolyVec128 lane16_polyVec128
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdMla8h simdSqdmulh8h simdSqdmulh4s simdSshr8h
  simdUshlElem16 simdCmltZero8h simdTbl16b simdExt16b simdTrn1_8h simdTrn2_8h
  simdTrn1_4s simdTrn2_4s simdZip1_8h simdSmull4s simdSmlal4s
  lane16_and lane16_simdAdd8h lane16_simdSub8h lane16_simdMul8h
  lane16_simdSqdmulh8h lane16_simdSshr8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (neonBarrettReducePoly16_spec)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents polyAdd16 polyAdd16_spec neonVecDotNtt4_spec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (
  vecDotNtt_canonical lane16_simdBarrett8h neonPolyInvNttFromMontInv16
  neonPolyInvNttFromMontInv16_spec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress (neonCompress8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (byteEncodeChunkVec)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeMid (
  neonSerialize11Half neonSerialize11Bytes neonSerialize11Bytes_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  simdShl4s simdUshr4s simdZip1_2d simdZip2_2d dup4x32 simdIns8 simdIns16 lane16_simdIns16
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot0 (neonPolyNttMul16_size)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (zetaAtom zetaAtom_bytes_len)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024SerBase (
  polyBounded16_imp_compress_bounds chunkPrefixBytes chunkPrefixBytes_succ
  compressChunkVec_flatten_eq_compressAndEncode
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Ser11Aux (
  ser11_compress_eq neonCompress8h_11_mask
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure (
  hwBarrett8h hwBarrett8h_eq hwMontMulVec8h hwMontZeta hwMontZetaTw hwMontMulTwisted8h
  neonInvNttStage16_size hwZetaTblLayer2 hwInvNttLayer2Pair hwZetaTblLayer4
  hwInvNttLayer4Pair Vec32 Vec32.ofFn Vec32.get Vec32.get_ofFn
  hwStage3 hwStage4 hwStage5 hwStage6 hwStage7 hwStage8Barrett
  hwInvNttTailVecs hwInvNttFull_polyVec128
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs (
  poly16ToBytes poly16ToBytes_length word128_eq_polyVec128
  polyVec128_bytesToPoly16_poly16ToBytes bytesToPoly16_poly16ToBytes
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2NttMulPure (
  unshufflePair nttMulChunkVecs nttMulChunkVecs_eq_polyVec128
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (memcpyFullV4Spec)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (
  SymVal SymVal.eval lookupNat SymBuf SymBuf.Matches SymBufsMatch
  symBufsMatch_nil symBufsMatch_cons symBufsMatch_nil_elim symBufsMatch_cons_elim
  SymBuf.Matches.init_constBytes SymBuf.Matches.init_chunk16 SymBuf.Matches.init_scratch
  SymBuf.Matches.get_constBytes SymBuf.Matches.get_cache16 SymBuf.Matches.get_cache8
  SymBuf.Matches.get_chunk16 symEnvGet evalMlKemRaw evalMlKemRaw_sound
  stepMlKemOp stepMlKemOps stepMlKemOpsFast
  strictList strictSymBuf strictSymBufs strictHead
  stepMlKemOpsFast_eq stepMlKemOp_preserves_bases
  envGet_map_symVal envGetList_map_symVal
  bufFuncMReaches_of_stepMlKemOpsFast keptAllocaPlan bufReaches_keptAllocaPlan
  evalPromotedOps_append_bind
)

public section

/-! ## 1. Public Plan, Call Specs, Written Set, and Pure Math Specs -/

/-- Kept-alloca Mem2Reg plan for `mlkemV5KyberEnc_l1` (`alloca 0` = `32992` B). -/
@[expose] def kyberEncPlan : Mem2RegPlan := keptAllocaPlan 32992

theorem checkMem2Reg_kyberEnc :
    checkMem2Reg mlkemV5KyberEnc_l1 kyberEncPlan = true := by
  have hA : mlkemV5KyberEnc_l1.allocas = [{ size := 32992, align := 16 }] := rfl
  simp only [checkMem2Reg, checkPlanValid, checkPlanLayout, checkEntryAbs,
    kyberEncPlan, keptAllocaPlan, hA]
  decide

/-- V4 `memset` specification over initialized destination bytes (`sym 2`, `ccId 1`). -/
@[expose] def kyberEncMemsetFullV4Spec (ccId : CallConvId) (dstBs : List (BitVec 8)) :
    V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    let dst := (args.getD 0 (.int .w64 0#64)).as64
    let n := (args.getD 2 (.int .w64 0#64)).as64
    ⌜dstBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsTo dst .full dstBs
  post := fun args rets =>
    let dst := (args.getD 0 (.int .w64 0#64)).as64
    let c := (args.getD 1 (.int .w64 0#64)).as64
    let n := (args.getD 2 (.int .w64 0#64)).as64
    ptsTo dst .full (List.replicate n.toNat (c.truncate 8)) ∗ ⌜rets = [.int .w64 dst]⌝

/-- External call contracts required by Phase 5 (`b211..b255`):
    `sym 2` = `memset` (`ccId 1`) and `sym 4` = `memcpy` (`ccId 1`). -/
structure KyberEncReencUCallsOk (envCtx : Arm64EnvCtx) : Prop where
  memset_ok : ∀ dstBs : List (BitVec 8),
    envCtx.calls 2 1 (kyberEncMemsetFullV4Spec 1 dstBs)
  memcpy_ok : ∀ dstBs srcBs : List (BitVec 8),
    envCtx.calls 4 1 (memcpyFullV4Spec 1 .full dstBs srcBs)

/-- Read-only constant memory required during Phase 5 (`b211..b255`). -/
@[expose] def kyberEncReencURoSep (envCtx : Arm64EnvCtx) (zetasPtr : BitVec 64)
    (dqZ : Dfrac) : SepProp :=
  ptsTo zetasPtr dqZ zetaAtom.bytes ∗
  ptsTo (envCtx.symAddr 38) .discarded cst16_off2720Atom.bytes ∗
  ptsTo (envCtx.symAddr 39) .discarded cst16_off2730Atom.bytes ∗
  ptsTo (envCtx.symAddr 40) .discarded cst8_off148Atom.bytes ∗
  ptsTo (envCtx.symAddr 41) .discarded cst8_off140Atom.bytes ∗
  ptsTo (envCtx.symAddr 42) .discarded cst8_off138Atom.bytes

/-- Stack byte offsets in `alloca 0` (`[0, 32992)`) written during Phase 5 (`b211..b255`).
    Every index outside `kyberEncReencUWritten` is preserved byte-for-byte from `b211` to `b256`. -/
@[expose] def kyberEncReencUWritten (idx : Nat) : Prop :=
  (1488 ≤ idx ∧ idx < 2480) ∨
  (12880 ≤ idx ∧ idx < 14952) ∨
  (23152 ≤ idx ∧ idx < 24560) ∨
  (28896 ≤ idx ∧ idx < 30944) ∨
  (31456 ≤ idx ∧ idx < 31976) ∨
  (31984 ≤ idx ∧ idx < 32688)

/-- Pure 4-term NTT dot product (unreduced sum of 4 `neonPolyNttMul16` products). -/
@[expose] def kyberEncDot4Poly (a0 a1 a2 a3 r0 r1 r2 r3 : Poly16) : Poly16 :=
  polyAdd16
    (polyAdd16
      (polyAdd16 (neonPolyNttMul16 a0 r0) (neonPolyNttMul16 a1 r1))
      (neonPolyNttMul16 a2 r2))
    (neonPolyNttMul16 a3 r3)

/-- Pure single-row Phase 5 polynomial `u[i] = Barrett(InvNTT(A^T[i] · rHat) + e1[i])`. -/
@[expose] def kyberEncUPoly (a0 a1 a2 a3 r0 r1 r2 r3 e1 : Poly16) : Poly16 :=
  (polyAdd16 (neonPolyInvNttFromMontInv16 (kyberEncDot4Poly a0 a1 a2 a3 r0 r1 r2 r3)) e1).map
    neonBarrettReduce16

theorem kyberEncUPoly_spec
    {a0 a1 a2 a3 r0 r1 r2 r3 e1 : Poly16}
    {fa0 fa1 fa2 fa3 fr0 fr1 fr2 fr3 fe1 : Poly}
    (ha0_b : PolyBounded16 4095 a0) (ha1_b : PolyBounded16 4095 a1)
    (ha2_b : PolyBounded16 4095 a2) (ha3_b : PolyBounded16 4095 a3)
    (hr0_b : PolyBounded16 4095 r0) (hr1_b : PolyBounded16 4095 r1)
    (hr2_b : PolyBounded16 4095 r2) (hr3_b : PolyBounded16 4095 r3)
    (ha0_r : PolyRepresents a0 fa0) (ha1_r : PolyRepresents a1 fa1)
    (ha2_r : PolyRepresents a2 fa2) (ha3_r : PolyRepresents a3 fa3)
    (hr0_r : PolyRepresents r0 fr0) (hr1_r : PolyRepresents r1 fr1)
    (hr2_r : PolyRepresents r2 fr2) (hr3_r : PolyRepresents r3 fr3)
    (he1_b : PolyBounded16 2 e1) (he1_r : PolyRepresents e1 fe1) :
    let fu := polyAdd (polyInvNtt (vecDotNtt 4 #[fa0, fa1, fa2, fa3] #[fr0, fr1, fr2, fr3])) fe1
    PolyBounded16 1664 (kyberEncUPoly a0 a1 a2 a3 r0 r1 r2 r3 e1) ∧
    PolyRepresents (kyberEncUPoly a0 a1 a2 a3 r0 r1 r2 r3 e1) fu := by
  intro fu
  have hDot := neonVecDotNtt4_spec (fa := #[fa0, fa1, fa2, fa3]) (fb := #[fr0, fr1, fr2, fr3])
    ha0_b ha1_b ha2_b ha3_b hr0_b hr1_b hr2_b hr3_b
    (by simpa using ha0_r) (by simpa using ha1_r) (by simpa using ha2_r) (by simpa using ha3_r)
    (by simpa using hr0_r) (by simpa using hr1_r) (by simpa using hr2_r) (by simpa using hr3_r)
  have hDotBnd : PolyBounded16 8704 (kyberEncDot4Poly a0 a1 a2 a3 r0 r1 r2 r3) :=
    ⟨hDot.1.1, fun i hi => by have := hDot.1.2 i hi; dsimp only [kyberEncDot4Poly]; omega⟩
  have hInv := neonPolyInvNttFromMontInv16_spec hDotBnd hDot.2 (vecDotNtt_canonical 4 _ _)
  have hSum := polyAdd16_spec hInv.2.1 he1_b (by omega) hInv.2.2 he1_r
  have hBar := neonBarrettReducePoly16_spec hSum.2
  exact ⟨hBar.1, hBar.2⟩

end

/-! ## 2. Private Pure Helpers & Region-Sliced Symbolic Buffer Engine -/

private def ser11PolyBytes (p : Poly16) : List (BitVec 8) :=
  chunkPrefixBytes (fun c =>
    byteEncodeChunkVec 11
      (neonCompress8h 11 (PolyVec128 p ⟨2 * (c % 16), by omega⟩))
      (neonCompress8h 11 (PolyVec128 p ⟨2 * (c % 16) + 1, by omega⟩))) 16

private theorem ser11PolyBytes_eq_compressAndEncode {B : Int} {p : Poly16} {f : Poly}
    (hf : f.size = 256) (hB : B < 3329) (hbnd : PolyBounded16 B p) (hrep : PolyRepresents p f) :
    ser11PolyBytes p = compressAndEncode 11 f := by
  have hbytes : bytesToPoly16 (poly16ToBytes p) = p :=
    bytesToPoly16_poly16ToBytes hbnd.1
  have hcomp := compressChunkVec_flatten_eq_compressAndEncode (d := 11)
    (Or.inr (Or.inr (Or.inr rfl))) (inBytes := poly16ToBytes p) (f := f) hf
    (by rw [hbytes]; exact polyBounded16_imp_compress_bounds hB hbnd)
    (by rw [hbytes]; exact hrep)
  simpa only [ser11PolyBytes, hbytes] using hcomp

private def allocaSliceLookup (rawIdx : Nat) : List (Nat × Nat × Nat) → Nat → SymVal
  | [], off => .ptr rawIdx off
  | (start, len, bufIdx) :: rest, off =>
      if Nat.ble start off && Nat.ble (off - start) len then
        .ptr bufIdx (off - start)
      else
        allocaSliceLookup rawIdx rest off

private theorem allocaSliceLookup_eval
    {rawIdx : Nat} {regions : List (Nat × Nat × Nat)} {bases : Nat → BitVec 64} {ab0 : BitVec 64}
    {n : Nat}
    (hRaw : bases rawIdx = ab0)
    (hReg : ∀ start len bufIdx, (start, len, bufIdx) ∈ regions →
      bases bufIdx = ab0 + BitVec.ofNat 64 start) :
    (allocaSliceLookup rawIdx regions n).eval bases = .int .w64 (ab0 + BitVec.ofNat 64 n) := by
  induction regions with
  | nil =>
      cases n with
      | zero => simp [allocaSliceLookup, SymVal.eval, hRaw]
      | succ k => simp [allocaSliceLookup, SymVal.eval, hRaw]
  | cons hd tl ih =>
      rcases hd with ⟨start, len, bufIdx⟩
      simp only [allocaSliceLookup]
      split
      · rename_i hCond
        simp only [Bool.and_eq_true, Nat.ble_eq] at hCond
        have hB := hReg start len bufIdx (List.Mem.head _)
        rcases hCond with ⟨hLe, _⟩
        cases hDiff : n - start with
        | zero =>
            have hEq : start = n := by omega
            subst hEq
            simp [SymVal.eval, hB]
        | succ d =>
            have hEq : start + (d + 1) = n := by omega
            simp only [SymVal.eval, hB]
            congr 1
            rw [BitVec.add_assoc, ← BitVec.ofNat_add, hEq]
      · exact ih (fun s l b hm => hReg s l b (List.Mem.tail _ hm))

private def stepOpR (symMap : SymId → Option SymVal) (rawIdx : Nat) (regions : List (Nat × Nat × Nat))
    (op : Op) (senv : List SymVal) (sbufs : List SymBuf) : Option (List SymVal × List SymBuf) :=
  match op with
  | .pure (.allocaAddr 0 (.ofNat n)) [] =>
      some (allocaSliceLookup rawIdx regions n :: senv, sbufs)
  | _ => stepMlKemOp symMap (fun _ => none) op senv sbufs

private def stepOpsRFast (symMap : SymId → Option SymVal) (rawIdx : Nat)
    (regions : List (Nat × Nat × Nat)) :
    List Op → List SymVal → List SymBuf → Option (List SymVal × List SymBuf)
  | [], senv, sbufs => some (senv, sbufs)
  | op :: rest, senv, sbufs =>
      match stepOpR symMap rawIdx regions op senv sbufs with
      | none => none
      | some (senv', sbufs') =>
          match op with
          | .store _ _ _ => strictSymBufs sbufs' fun sbufs'' =>
              stepOpsRFast symMap rawIdx regions rest senv' sbufs''
          | _ => strictHead senv' fun senv'' =>
              stepOpsRFast symMap rawIdx regions rest senv'' sbufs'

private theorem strictHead_eq {β : Type} (senv : List SymVal) (k : List SymVal → β) :
    strictHead senv k = k senv := by
  cases senv with
  | nil => rfl
  | cons sv rest => cases sv <;> rfl

private theorem strictList_eq {α β : Type} (xs : List α) (k : List α → β) :
    strictList xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem strictSymBuf_eq {β : Type} (sb : SymBuf) (k : SymBuf → β) :
    strictSymBuf sb k = k sb := by
  cases sb with
  | mk base len dq cb ch c16 c8 =>
      dsimp only [strictSymBuf]
      rw [strictList_eq, strictList_eq]

private theorem strictSymBufs_eq {β : Type} (sbufs : List SymBuf) (k : List SymBuf → β) :
    strictSymBufs sbufs k = k sbufs := by
  induction sbufs generalizing k with
  | nil => rfl
  | cons sb rest ih =>
      simp only [strictSymBufs, strictSymBuf_eq]
      exact ih _

private theorem stepOpsRFast_append
    {symMap : SymId → Option SymVal} {rawIdx : Nat} {regions : List (Nat × Nat × Nat)}
    (ops₁ ops₂ : List Op) (senv : List SymVal) (sbufs : List SymBuf) :
    stepOpsRFast symMap rawIdx regions (ops₁ ++ ops₂) senv sbufs =
      (stepOpsRFast symMap rawIdx regions ops₁ senv sbufs).bind fun (e₁, b₁) =>
        stepOpsRFast symMap rawIdx regions ops₂ e₁ b₁ := by
  induction ops₁ generalizing senv sbufs with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.cons_append, stepOpsRFast]
      cases hOp : stepOpR symMap rawIdx regions op senv sbufs with
      | none => rfl
      | some p =>
          rcases p with ⟨senv', sbufs'⟩
          cases op <;> simp only [strictHead_eq, strictSymBufs_eq] <;> exact ih senv' sbufs'

private theorem stepOpR_cases
    {symMap : SymId → Option SymVal} {rawIdx : Nat} {regions : List (Nat × Nat × Nat)}
    {op : Op} {senv senv' : List SymVal} {sbufs sbufs' : List SymBuf}
    (hStep : stepOpR symMap rawIdx regions op senv sbufs = some (senv', sbufs')) :
    (∃ n, op = .pure (.allocaAddr 0 (.ofNat n)) [] ∧
        senv' = allocaSliceLookup rawIdx regions n :: senv ∧ sbufs' = sbufs) ∨
    stepMlKemOp symMap (fun _ => none) op senv sbufs = some (senv', sbufs') := by
  unfold stepOpR at hStep
  split at hStep
  · rename_i n
    injection hStep with hEq
    injection hEq with hE hB
    exact Or.inl ⟨n, rfl, hE.symm, hB.symm⟩
  · exact Or.inr hStep

private theorem stepOpR_preserves_bases
    {symMap : SymId → Option SymVal} {rawIdx : Nat} {regions : List (Nat × Nat × Nat)}
    {op : Op} {senv senv' : List SymVal} {sbufs sbufs' : List SymBuf}
    {bases : Nat → BitVec 64}
    (hStep : stepOpR symMap rawIdx regions op senv sbufs = some (senv', sbufs'))
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i) :
    ∀ i sb, sbufs'[i]? = some sb → sb.base = bases i := by
  rcases stepOpR_cases hStep with ⟨_, _, _, hB⟩ | hM
  · subst hB; exact hBases
  · exact stepMlKemOp_preserves_bases hM hBases

private theorem stepOpsRFast_preserves_bases
    {symMap : SymId → Option SymVal} {rawIdx : Nat} {regions : List (Nat × Nat × Nat)}
    {ops : List Op} {senv senv' : List SymVal} {sbufs sbufs' : List SymBuf}
    {bases : Nat → BitVec 64}
    (hStep : stepOpsRFast symMap rawIdx regions ops senv sbufs = some (senv', sbufs'))
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i) :
    ∀ i sb, sbufs'[i]? = some sb → sb.base = bases i := by
  induction ops generalizing senv sbufs with
  | nil => cases hStep; exact hBases
  | cons op tl ih =>
      simp only [stepOpsRFast] at hStep
      cases hOp : stepOpR symMap rawIdx regions op senv sbufs with
      | none => rw [hOp] at hStep; cases hStep
      | some p =>
          rw [hOp] at hStep
          rcases p with ⟨senv1, sbufs1⟩
          have hTl : stepOpsRFast symMap rawIdx regions tl senv1 sbufs1 = some (senv', sbufs') := by
            cases op <;> simpa only [strictHead_eq, strictSymBufs_eq] using hStep
          exact ih hTl (stepOpR_preserves_bases hOp hBases)

private theorem bufFuncMReaches_of_stepOpR
    {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal}
    {rawIdx : Nat} {regions : List (Nat × Nat × Nat)}
    {op : Op} {rest : List PromotedOp}
    {senv senv' : List SymVal} {sbufs sbufs' : List SymBuf}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop} {m : BufMem}
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hRaw : bases rawIdx = ab 0)
    (hReg : ∀ start len bufIdx, (start, len, bufIdx) ∈ regions →
      bases bufIdx = ab 0 + BitVec.ofNat 64 start)
    (hStep : stepOpR symMap rawIdx regions op senv sbufs = some (senv', sbufs'))
    (hMatch : SymBufsMatch sbufs m)
    (hCont : ∀ m', SymBufsMatch sbufs' m' →
      BufFuncMReaches m' (evalPromotedOps symAddr ab tls rest (senv'.map (SymVal.eval bases)) regs k)
        Q arm64BufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (.orig op :: rest) (senv.map (SymVal.eval bases)) regs k)
      Q arm64BufRawSem := by
  rcases stepOpR_cases hStep with ⟨n, hOpEq, hE, hB⟩ | hM
  · subst hOpEq; subst hE; subst hB
    have hEv := allocaSliceLookup_eval (n := n) hRaw hReg
    have hEvalOp : evalCorePureOp symAddr ab tls (.allocaAddr 0 (.ofNat n)) [] =
        (allocaSliceLookup rawIdx regions n).eval bases := by
      rw [hEv]; simp [evalCorePureOp]
    change BufFuncMReaches m
      (evalPromotedOps symAddr ab tls rest
        (evalCorePureOp symAddr ab tls (.allocaAddr 0 (.ofNat n)) [] :: senv.map (SymVal.eval bases))
        regs k) Q arm64BufRawSem
    rw [hEvalOp]
    exact hCont m hMatch
  · have hFast : stepMlKemOpsFast symMap (fun _ => none) [op] senv sbufs = some (senv', sbufs') := by
      rw [stepMlKemOpsFast_eq]
      simp [stepMlKemOps, hM]
    simpa only [List.map_singleton, List.singleton_append] using
      bufFuncMReaches_of_stepMlKemOpsFast (ops := [op]) (rest := rest)
        hBases hSym (fun _ _ h => by cases h) hFast hMatch hCont

private theorem bufFuncMReaches_of_stepOpsRFast
    {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal}
    {rawIdx : Nat} {regions : List (Nat × Nat × Nat)}
    {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List SymVal} {sbufs sbufs' : List SymBuf}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop} {m : BufMem}
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hRaw : bases rawIdx = ab 0)
    (hReg : ∀ start len bufIdx, (start, len, bufIdx) ∈ regions →
      bases bufIdx = ab 0 + BitVec.ofNat 64 start)
    (hStep : stepOpsRFast symMap rawIdx regions ops senv sbufs = some (senv', sbufs'))
    (hMatch : SymBufsMatch sbufs m)
    (hCont : ∀ m', SymBufsMatch sbufs' m' →
      BufFuncMReaches m' (evalPromotedOps symAddr ab tls rest (senv'.map (SymVal.eval bases)) regs k)
        Q arm64BufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (ops.map .orig ++ rest) (senv.map (SymVal.eval bases)) regs k)
      Q arm64BufRawSem := by
  induction ops generalizing senv sbufs m with
  | nil =>
      cases hStep
      exact hCont m hMatch
  | cons op tl ih =>
      simp only [stepOpsRFast] at hStep
      cases hOp : stepOpR symMap rawIdx regions op senv sbufs with
      | none => rw [hOp] at hStep; cases hStep
      | some p =>
          rw [hOp] at hStep
          rcases p with ⟨senv1, sbufs1⟩
          have hTl : stepOpsRFast symMap rawIdx regions tl senv1 sbufs1 = some (senv', sbufs') := by
            cases op <;> simpa only [strictHead_eq, strictSymBufs_eq] using hStep
          have hB1 := stepOpR_preserves_bases hOp hBases
          simp only [List.map_cons, List.cons_append]
          exact bufFuncMReaches_of_stepOpR hBases hSym hRaw hReg hOp hMatch fun m1 hM1 =>
            ih hB1 hTl hM1

private theorem bufReaches_br_of_stepOpsRFast
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal}
    {rawIdx : Nat} {regions : List (Nat × Nat × Nat)}
    {Stop : StepOutcome → BufMem → Prop} {b nextBlk : BlockId} {blk : V4Block}
    {nextArgs : List VarId} {sargs senv' : List SymVal} {sbufs sbufs' : List SymBuf}
    {rs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[b]? = some blk) (hTerm : blk.term = .br nextBlk nextArgs)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hRaw : bases rawIdx = ab 0)
    (hReg : ∀ start len bufIdx, (start, len, bufIdx) ∈ regions →
      bases bufIdx = ab 0 + BitVec.ofNat 64 start)
    (hStep : stepOpsRFast symMap rawIdx regions blk.ops sargs.reverse sbufs = some (senv', sbufs'))
    (hMatch : SymBufsMatch sbufs m)
    (hNext : ∀ m', SymBufsMatch sbufs' m' →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop nextBlk
        ((nextArgs.map (symEnvGet senv')).map (SymVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b
      (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem := by
  refine BufReaches.step_blk_eq (plan := Mem2RegPlan.empty) hBlk rfl ?_
  have hOpsEq : (promoteBlock Mem2RegPlan.empty b blk).ops = blk.ops.map .orig ++ [] := by
    simp [promoteBlock, Mem2RegPlan.empty, promoteOps_empty]
  rw [hOpsEq, ← List.map_reverse]
  refine bufFuncMReaches_of_stepOpsRFast hBases hSym hRaw hReg hStep hMatch fun m' hM' => ?_
  simp only [evalPromotedOps, hTerm, evalPromotedTerm]
  have hEvList : ∀ vs, envGetList (senv'.map (SymVal.eval bases)) vs =
      (vs.map (symEnvGet senv')).map (SymVal.eval bases) := by
    intro vs
    induction vs with
    | nil => rfl
    | cons v vs ih =>
        simp only [envGetList, List.map_cons, ih]
        congr 1
        simp only [envGet, symEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases senv'[v]? <;> rfl
  rw [hEvList nextArgs]
  exact BufFuncMReaches.ret (hNext m' hM')

private theorem bufReaches_condBr_of_stepOpsRFast
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal}
    {rawIdx : Nat} {regions : List (Nat × Nat × Nat)}
    {Stop : StepOutcome → BufMem → Prop} {b tb eb : BlockId} {blk : V4Block}
    {condVar : VarId} {tArgs eArgs : List VarId} {cond : Bool}
    {sargs senv' : List SymVal} {sbufs sbufs' : List SymBuf} {rs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[b]? = some blk) (hTerm : blk.term = .condBr condVar tb tArgs eb eArgs)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hRaw : bases rawIdx = ab 0)
    (hReg : ∀ start len bufIdx, (start, len, bufIdx) ∈ regions →
      bases bufIdx = ab 0 + BitVec.ofNat 64 start)
    (hStep : stepOpsRFast symMap rawIdx regions blk.ops sargs.reverse sbufs = some (senv', sbufs'))
    (hCond : (symEnvGet senv' condVar).eval bases = .bool cond)
    (hMatch : SymBufsMatch sbufs m)
    (hNext : ∀ m', SymBufsMatch sbufs' m' →
      if cond then
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop tb
          ((tArgs.map (symEnvGet senv')).map (SymVal.eval bases)) rs m' arm64BufRawSem
      else
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop eb
          ((eArgs.map (symEnvGet senv')).map (SymVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b
      (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem := by
  refine BufReaches.step_blk_eq (plan := Mem2RegPlan.empty) hBlk rfl ?_
  have hOpsEq : (promoteBlock Mem2RegPlan.empty b blk).ops = blk.ops.map .orig ++ [] := by
    simp [promoteBlock, Mem2RegPlan.empty, promoteOps_empty]
  rw [hOpsEq, ← List.map_reverse]
  refine bufFuncMReaches_of_stepOpsRFast hBases hSym hRaw hReg hStep hMatch fun m' hM' => ?_
  simp only [evalPromotedOps, hTerm, evalPromotedTerm]
  have hEvGet : ∀ v, envGet (senv'.map (SymVal.eval bases)) v = (symEnvGet senv' v).eval bases := by
    intro v
    simp only [envGet, symEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases senv'[v]? <;> rfl
  have hEvList : ∀ vs, envGetList (senv'.map (SymVal.eval bases)) vs =
      (vs.map (symEnvGet senv')).map (SymVal.eval bases) := by
    intro vs
    induction vs with
    | nil => rfl
    | cons v tl ih =>
        simp only [envGetList, List.map_cons, hEvGet]
        congr 1
  rw [hEvGet condVar, hCond]
  cases cond <;> simp only [Val.asBool, Bool.false_eq_true, ↓reduceIte, hEvList]
  · exact BufFuncMReaches.ret (by simpa using hNext m' hM')
  · exact BufFuncMReaches.ret (by simpa using hNext m' hM')

private theorem arm64WpFuncM_of_stepOpsRFast
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {Q : α → SepProp} {Qtail : List Val → SepProp}
    {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal}
    {rawIdx : Nat} {regions : List (Nat × Nat × Nat)}
    {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List SymVal} {sbufs sbufs' : List SymBuf}
    {m : BufMem} {F : SepProp} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s))
    (hRaw : bases rawIdx = ab 0)
    (hReg : ∀ start len bufIdx, (start, len, bufIdx) ∈ regions →
      bases bufIdx = ab 0 + BitVec.ofNat 64 start)
    (hStep : stepOpsRFast symMap rawIdx regions ops senv sbufs = some (senv', sbufs'))
    (hMatch : SymBufsMatch sbufs m)
    (hCont : ∀ m', SymBufsMatch sbufs' m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest
            (senv'.map (SymVal.eval bases)) regs k)) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest)
          (senv.map (SymVal.eval bases)) regs k) := by
  rw [evalPromotedOps_append_bind]
  have hBind := wpFuncM_bind arm64V4Arch envCtx cfg (fun o _ => onExit o) Q Qtail
    (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig)
      (senv.map (SymVal.eval bases)) regs (fun e r => .ret (e, r)))
    (fun p => evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest p.1 p.2 k)
  change (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
    wpFuncM arm64V4Arch envCtx cfg (fun o _ => onExit o) Q Qtail _
  rw [hBind]
  refine wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o)
    (raw := arm64BufRawSem)
    (Q := fun p m' => p = (senv'.map (SymVal.eval bases), regs) ∧ SymBufsMatch sbufs' m') ?_ ?_
  · have hMain := bufFuncMReaches_of_stepOpsRFast (tls := cfg.tlsBase) (rest := []) (k := fun e r => .ret (e, r))
      (Q := fun p m' => p = (senv'.map (SymVal.eval bases), regs) ∧ SymBufsMatch sbufs' m')
      hBases hSym hRaw hReg hStep hMatch (fun m' hM' => BufFuncMReaches.ret ⟨rfl, hM'⟩)
    simpa only [List.append_nil] using hMain
  · intro p m' ⟨hp, hM'⟩
    subst hp
    exact hCont m' hM'

private theorem promoteBlock_keptAllocaPlan_ops (sz : Nat) (b : BlockId) (blk : V4Block) :
    (promoteBlock (keptAllocaPlan sz) b blk).ops = blk.ops.map .orig := by
  simp [promoteBlock, keptAllocaPlan, promoteOps_empty]

private def stepBlockBrR (fn : V4Fn) (symMap : SymId → Option SymVal) (rawIdx : Nat)
    (regions : List (Nat × Nat × Nat)) (b : BlockId) (sargs : List SymVal)
    (sbufs : List SymBuf) : Option (BlockId × List SymVal × List SymBuf) :=
  match fn.blocks[b]? with
  | none => none
  | some blk =>
      match blk.term with
      | .br nextBlk nextArgs =>
          (stepOpsRFast symMap rawIdx regions blk.ops sargs.reverse sbufs).map
            fun (senv', sbufs') => (nextBlk, nextArgs.map (symEnvGet senv'), sbufs')
      | _ => none

private theorem bufReaches_of_stepBlockBrR
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal}
    {rawIdx : Nat} {regions : List (Nat × Nat × Nat)}
    {Stop : StepOutcome → BufMem → Prop} {b nextBlk : BlockId}
    {sargs sargs' : List SymVal} {sbufs sbufs' : List SymBuf} {rs : RegEnv} {m : BufMem}
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hRaw : bases rawIdx = ab 0)
    (hReg : ∀ start len bufIdx, (start, len, bufIdx) ∈ regions →
      bases bufIdx = ab 0 + BitVec.ofNat 64 start)
    (hStep : stepBlockBrR fn symMap rawIdx regions b sargs sbufs = some (nextBlk, sargs', sbufs'))
    (hMatch : SymBufsMatch sbufs m)
    (hNext : ∀ m', SymBufsMatch sbufs' m' →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop nextBlk
        (sargs'.map (SymVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b
      (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem := by
  unfold stepBlockBrR at hStep
  cases hBlk : fn.blocks[b]? with
  | none => rw [hBlk] at hStep; cases hStep
  | some blk =>
      simp only [hBlk] at hStep
      cases hTerm : blk.term with
      | br nb na =>
          simp only [hTerm, Option.map_eq_some_iff] at hStep
          rcases hStep with ⟨⟨senv', sb'⟩, hOps, hEq⟩
          injection hEq with hNb hRest
          injection hRest with hArgs hSb
          subst hNb; subst hArgs; subst hSb
          exact bufReaches_br_of_stepOpsRFast hBlk hTerm hBases hSym hRaw hReg hOps hMatch hNext
      | _ => simp only [hTerm] at hStep; cases hStep

private def stepBlockCondBrR (fn : V4Fn) (symMap : SymId → Option SymVal) (rawIdx : Nat)
    (regions : List (Nat × Nat × Nat)) (b : BlockId) (sargs : List SymVal)
    (sbufs : List SymBuf) : Option (SymVal × BlockId × List SymVal × BlockId × List SymVal × List SymBuf) :=
  match fn.blocks[b]? with
  | none => none
  | some blk =>
      match blk.term with
      | .condBr cv tb ta eb ea =>
          (stepOpsRFast symMap rawIdx regions blk.ops sargs.reverse sbufs).map
            fun (senv', sbufs') =>
              (symEnvGet senv' cv, tb, ta.map (symEnvGet senv'), eb, ea.map (symEnvGet senv'), sbufs')
      | _ => none

private theorem bufReaches_of_stepBlockCondBrR
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal}
    {rawIdx : Nat} {regions : List (Nat × Nat × Nat)}
    {Stop : StepOutcome → BufMem → Prop} {b tb eb : BlockId}
    {condSv : SymVal} {cond : Bool}
    {sargs tSargs eSargs : List SymVal} {sbufs sbufs' : List SymBuf} {rs : RegEnv} {m : BufMem}
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hRaw : bases rawIdx = ab 0)
    (hReg : ∀ start len bufIdx, (start, len, bufIdx) ∈ regions →
      bases bufIdx = ab 0 + BitVec.ofNat 64 start)
    (hStep : stepBlockCondBrR fn symMap rawIdx regions b sargs sbufs =
      some (condSv, tb, tSargs, eb, eSargs, sbufs'))
    (hCond : condSv.eval bases = .bool cond)
    (hMatch : SymBufsMatch sbufs m)
    (hNext : ∀ m', SymBufsMatch sbufs' m' →
      if cond then
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop tb
          (tSargs.map (SymVal.eval bases)) rs m' arm64BufRawSem
      else
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop eb
          (eSargs.map (SymVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b
      (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem := by
  unfold stepBlockCondBrR at hStep
  cases hBlk : fn.blocks[b]? with
  | none => rw [hBlk] at hStep; cases hStep
  | some blk =>
      simp only [hBlk] at hStep
      cases hTerm : blk.term with
      | condBr cv tb' ta eb' ea =>
          simp only [hTerm, Option.map_eq_some_iff] at hStep
          rcases hStep with ⟨⟨senv', sb'⟩, hOps, hEq⟩
          injection hEq with hCv hR1
          injection hR1 with hTb hR2
          injection hR2 with hTa hR3
          injection hR3 with hEb hR4
          injection hR4 with hEa hSb
          subst hCv; subst hTb; subst hTa; subst hEb; subst hEa; subst hSb
          exact bufReaches_condBr_of_stepOpsRFast hBlk hTerm hBases hSym hRaw hReg hOps hCond hMatch hNext
      | _ => simp only [hTerm] at hStep; cases hStep

private theorem promoteBlock_empty_ops (b : BlockId) (blk : V4Block) :
    (promoteBlock Mem2RegPlan.empty b blk).ops = blk.ops.map .orig := by
  simp [promoteBlock, Mem2RegPlan.empty, promoteOps_empty]

private theorem bufReaches_step_blk
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {b : BlockId} {blk : V4Block}
    {vs : List Val} {rs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[b]? = some blk)
    (hOps : BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (blk.ops.map .orig) vs.reverse rs
        (fun e r => evalPromotedTerm blk.term e r))
      (fun out m' => match out with
        | .jump nb nvs nrs =>
            BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop nb nvs nrs m' arm64BufRawSem
        | .ret vals nrs => Stop (.ret vals nrs) m')
      arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b vs rs m arm64BufRawSem := by
  refine BufReaches.stepMid b vs rs m
    (fun out m' => match out with
      | .jump nb nvs nrs =>
          BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop nb nvs nrs m' arm64BufRawSem
      | .ret vals nrs => Stop (.ret vals nrs) m')
    ?_ (fun _ _ _ h => h) (fun _ _ _ _ h => h)
  rw [evalPromotedBlockStep_of_eq fn Mem2RegPlan.empty symAddr ab tls b hBlk, promoteBlock_empty_ops]
  exact hOps

private theorem bufFuncMReaches_pure_sym
    {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {bases : Nat → BitVec 64} {pop : CorePureOp} {argVars : List VarId}
    {rest : List PromotedOp} {senv : List SymVal} {sv : SymVal}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop} {m : BufMem}
    (hVal : evalCorePureOp symAddr ab tls pop ((argVars.map (symEnvGet senv)).map (SymVal.eval bases)) =
      sv.eval bases)
    (hCont : BufFuncMReaches m
      (evalPromotedOps symAddr ab tls rest ((sv :: senv).map (SymVal.eval bases)) regs k)
      Q arm64BufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (.orig (.pure pop argVars) :: rest)
        (senv.map (SymVal.eval bases)) regs k)
      Q arm64BufRawSem := by
  refine buf_step_pure_val ?_ hCont
  rw [envGetList_map_symVal]
  exact hVal

private theorem bufFuncMReaches_condBr_sym
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {bases : Nat → BitVec 64} {Stop : StepOutcome → BufMem → Prop}
    {cv : VarId} {tb eb : BlockId} {ta ea : List VarId} {cond : Bool}
    {senv : List SymVal} {rs : RegEnv} {m : BufMem}
    (hCond : (symEnvGet senv cv).eval bases = .bool cond)
    (hNext : if cond then
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop tb
          ((ta.map (symEnvGet senv)).map (SymVal.eval bases)) rs m arm64BufRawSem
      else
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop eb
          ((ea.map (symEnvGet senv)).map (SymVal.eval bases)) rs m arm64BufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls [] (senv.map (SymVal.eval bases)) rs
        (fun e r => evalPromotedTerm (.condBr cv tb ta eb ea) e r))
      (fun out m' => match out with
        | .jump nb nvs nrs =>
            BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop nb nvs nrs m' arm64BufRawSem
        | .ret vals nrs => Stop (.ret vals nrs) m')
      arm64BufRawSem := by
  simp only [evalPromotedOps, evalPromotedTerm, envGet_map_symVal, hCond, envGetList_map_symVal]
  cases cond
  · exact BufFuncMReaches.ret hNext
  · exact BufFuncMReaches.ret hNext

private theorem bufFuncMReaches_br_sym
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {bases : Nat → BitVec 64} {Stop : StepOutcome → BufMem → Prop}
    {nb : BlockId} {na : List VarId} {senv : List SymVal} {rs : RegEnv} {m : BufMem}
    (hNext : BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop nb
      ((na.map (symEnvGet senv)).map (SymVal.eval bases)) rs m arm64BufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls [] (senv.map (SymVal.eval bases)) rs
        (fun e r => evalPromotedTerm (.br nb na) e r))
      (fun out m' => match out with
        | .jump nb' nvs nrs =>
            BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop nb' nvs nrs m' arm64BufRawSem
        | .ret vals nrs => Stop (.ret vals nrs) m')
      arm64BufRawSem := by
  simp only [evalPromotedOps, evalPromotedTerm, envGetList_map_symVal]
  exact BufFuncMReaches.ret hNext

/-! ## 3. Byte-Slice, `PolyVec128`, and `ptsTo` Splitting Helpers -/

private theorem encodeLE_w128_eq_leBytes128 (v : BitVec 128) :
    Val.encodeLE .w128 (.v128 v) = leBytes128 v := by
  rfl

private theorem encodeLE_w64_eq_leBytes64 (v : BitVec 64) :
    Val.encodeLE .w64 (.int .w64 v) = leBytes64 v := by
  rfl

private theorem list_eq_of_chunks_aux {α : Type} {c : Nat} (hc : 0 < c) :
    ∀ (n : Nat) (xs ys : List α),
      xs.length = c * n → ys.length = c * n →
      (∀ k < n, (xs.drop (c * k)).take c = (ys.drop (c * k)).take c) →
      xs = ys
  | 0, xs, ys, hx, hy, _ => by
      simp only [Nat.mul_zero] at hx hy
      rw [List.eq_nil_of_length_eq_zero hx, List.eq_nil_of_length_eq_zero hy]
  | n + 1, xs, ys, hx, hy, hAll => by
      have h0 : xs.take c = ys.take c := by
        simpa [Nat.mul_zero] using hAll 0 (Nat.zero_lt_succ n)
      have hRest : xs.drop c = ys.drop c := by
        apply list_eq_of_chunks_aux hc n (xs.drop c) (ys.drop c)
        · simp [hx, Nat.mul_succ]
        · simp [hy, Nat.mul_succ]
        · intro k hk
          have hStep := hAll (k + 1) (Nat.succ_lt_succ hk)
          have hEq : c + c * k = c * (k + 1) := by rw [Nat.mul_succ, Nat.add_comm]
          simpa only [List.drop_drop, hEq] using hStep
      rw [← List.take_append_drop c xs, ← List.take_append_drop c ys, h0, hRest]

private theorem list_eq_of_chunks16 {xs ys : List (BitVec 8)} {n : Nat}
    (hx : xs.length = 16 * n) (hy : ys.length = 16 * n)
    (hAll : ∀ k < n, (xs.drop (16 * k)).take 16 = (ys.drop (16 * k)).take 16) :
    xs = ys :=
  list_eq_of_chunks_aux (c := 16) (by decide) n xs ys hx hy hAll

private theorem list_eq_of_chunks32 {xs ys : List (BitVec 8)} {n : Nat}
    (hx : xs.length = 32 * n) (hy : ys.length = 32 * n)
    (hAll : ∀ k < n, (xs.drop (32 * k)).take 32 = (ys.drop (32 * k)).take 32) :
    xs = ys :=
  list_eq_of_chunks_aux (c := 32) (by decide) n xs ys hx hy hAll

private theorem drop_take16_eq_encodeLE_word128 {bs : List (BitVec 8)} {off : Nat}
    (hBnd : off + 16 ≤ bs.length) :
    (bs.drop off).take 16 = Val.encodeLE .w128 (.v128 (word128OfBytesLE bs off)) := by
  rw [encodeLE_w128_eq_leBytes128, AtomSep.Pure.leBytes128_word128OfBytesLE hBnd]

private theorem poly16ToBytes_chunk16 (p : Poly16) (k : Nat) (hk : k < 32) :
    ((poly16ToBytes p).drop (16 * k)).take 16 =
      Val.encodeLE .w128 (.v128 (PolyVec128 p ⟨k, hk⟩)) := by
  have hBnd : 16 * k + 16 ≤ (poly16ToBytes p).length := by rw [poly16ToBytes_length]; omega
  rw [drop_take16_eq_encodeLE_word128 hBnd]
  have hv : word128OfBytesLE (poly16ToBytes p) (16 * k) = PolyVec128 p ⟨k, hk⟩ := by
    rw [word128_eq_polyVec128 (poly16ToBytes p) ⟨k, hk⟩,
      polyVec128_bytesToPoly16_poly16ToBytes]
  rw [hv]

private theorem bytes512_eq_poly16ToBytes_of_chunk16 {bs : List (BitVec 8)} {p : Poly16}
    (hbs : bs.length = 512)
    (hChunk : ∀ (k : Nat) (hk : k < 32),
      (bs.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 p ⟨k, hk⟩))) :
    bs = poly16ToBytes p := by
  apply list_eq_of_chunks16 (n := 32) (by omega) (by rw [poly16ToBytes_length])
  intro k hk
  rw [hChunk k hk, poly16ToBytes_chunk16 p k hk]

private theorem ptsTo_split_prefix {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (k : Nat) (hk : k ≤ bs.length) (hva : base.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take k) ∗ ptsTo (base + BitVec.ofNat 64 k) dq (bs.drop k)) := by
  have hApp : bs = bs.take k ++ bs.drop k := (List.take_append_drop k bs).symm
  have hLen : (bs.take k).length = k := List.length_take_of_le hk
  conv_lhs => rw [hApp]
  rw [ptsTo_append (by simp [List.length_take, List.length_drop]; omega), hLen]

private theorem ptsTo_focus_slice {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (off len : Nat) (hLenPos : 0 < len) (hBnd : off + len ≤ bs.length)
    (hva : base.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take off) ∗
       ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) ∗
       ptsTo (base + BitVec.ofNat 64 (off + len)) dq (bs.drop (off + len))) := by
  rw [ptsTo_split_prefix off (by omega) hva]
  have hDropLen : (bs.drop off).length = bs.length - off := List.length_drop
  have hVaDrop : (base + BitVec.ofNat 64 off).toNat + (bs.drop off).length ≤ 2 ^ 64 := by
    have hOff : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have h1 : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    rw [hOff, hDropLen]; omega
  rw [ptsTo_split_prefix len (by omega) hVaDrop, List.drop_drop,
    BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem ptsTo_unfocus_slice {base : BitVec 64} {dq : Dfrac}
    {pre mid suf : List (BitVec 8)}
    (hva : base.toNat + (pre.length + mid.length + suf.length) ≤ 2 ^ 64) :
    (ptsTo base dq pre ∗
     ptsTo (base + BitVec.ofNat 64 pre.length) dq mid ∗
     ptsTo (base + BitVec.ofNat 64 (pre.length + mid.length)) dq suf) =
    ptsTo base dq (pre ++ mid ++ suf) := by
  have h1 : (ptsTo base dq pre ∗ ptsTo (base + BitVec.ofNat 64 pre.length) dq mid) =
      ptsTo base dq (pre ++ mid) :=
    (ptsTo_append (by simp; omega)).symm
  have h2 : (ptsTo base dq (pre ++ mid) ∗
      ptsTo (base + BitVec.ofNat 64 (pre.length + mid.length)) dq suf) =
      ptsTo base dq ((pre ++ mid) ++ suf) := by
    have hL : (pre ++ mid).length = pre.length + mid.length := List.length_append
    rw [← hL]
    exact (ptsTo_append (by simp; omega)).symm
  rw [← sepConj_assoc, h1, h2]

/-! ## 4. Piece B: Entry `b211..b212 → b213` (Move `e2` + `memset u[0..3]`) -/

private def kyberEncB213Args (ab0 zetasPtr x29Val ro38 ro39 : BitVec 64) : List Val :=
  [ .int .w64 (ro38 &&& 18446744073709547520#64),
    .int .w64 20159#64,
    .int .w64 (ro39 &&& 18446744073709547520#64),
    .int .w64 0#64,
    .int .w64 (ab0 + 28912#64),
    .int .w64 (ab0 + 26832#64),
    .int .w64 (ab0 + 10800#64),
    .int .w64 zetasPtr,
    .int .w64 (ab0 + 28896#64),
    .int .w64 1441#64,
    .int .w64 55457#64,
    .int .w64 x29Val,
    .v128 0#128,
    .int .w64 (ab0 + 2608#64),
    .v128 5316993114016037027336470557871834112#128,
    .v128 323002139300386343124531078118684750591#128,
    .int .w64 16#64,
    .int .w64 0#64,
    .int .w64 (ab0 + 24768#64),
    .int .w64 3329#64,
    .int .w64 62209#64,
    .int .w64 (ab0 + 12880#64),
    .int .w64 (zetasPtr + 134#64) ]

set_option maxRecDepth 4096

private def getKencBlk (b : Nat) : V4Block :=
  mlkemV5KyberEnc_l1.blocks.getD b { params := [], ops := [], term := .unreachable }

private def blk211 : V4Block := getKencBlk 211
private def blk212 : V4Block := getKencBlk 212

private theorem b211_b212_step
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {e2Dst0 e2Bytes uOut0 : List (BitVec 8)} {zetasPtr x29Val : BitVec 64}
    {regs : RegEnv} {F : SepProp}
    (hMemset : ∀ dstBs : List (BitVec 8), envCtx.calls 2 1 (kyberEncMemsetFullV4Spec 1 dstBs))
    (hSym37 : envCtx.symAddr 37 = zetasPtr + 134#64)
    (hAb : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hE2DstLen : e2Dst0.length = 512)
    (hE2Len : e2Bytes.length = 512)
    (hUOutLen : uOut0.length = 2048)
    (hCont :
      (ptsTo (ab 0 + 1488#64) .full e2Bytes ∗
       ptsTo (ab 0 + 12880#64) .full e2Bytes ∗
       ptsTo (ab 0 + 28896#64) .full (List.replicate 2048 0#8) ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost
          213 (kyberEncB213Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39)) regs) :
    (ptsTo (ab 0 + 1488#64) .full e2Dst0 ∗
     ptsTo (ab 0 + 12880#64) .full e2Bytes ∗
     ptsTo (ab 0 + 28896#64) .full uOut0 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost
        211 [.int .w64 zetasPtr, .int .w64 x29Val] regs := by
  let e2Fn : Nat → BitVec 128 := fun k => word128OfBytesLE e2Bytes (16 * k)
  let sbDst0 : SymBuf := { base := ab 0 + 1488#64, len := 512 }
  let sbSrc : SymBuf :=
    { base := ab 0 + 12880#64, len := 512, constBytes := some e2Bytes, chunk16 := some e2Fn }
  let sbufs0 : List SymBuf := [sbDst0, sbSrc]
  let bases : Nat → BitVec 64 := fun i =>
    match i with
    | 0 => ab 0 + 1488#64
    | 1 => ab 0 + 12880#64
    | 2 => envCtx.symAddr 37
    | 3 => envCtx.symAddr 38
    | 4 => envCtx.symAddr 39
    | _ => ab 0
  let symMap : SymId → Option SymVal := fun s =>
    match s with
    | 37 => some (.ptr 2 0)
    | 38 => some (.ptr 3 0)
    | 39 => some (.ptr 4 0)
    | _ => none
  let regions : List (Nat × Nat × Nat) := [(1488, 512, 0), (12880, 512, 1)]
  have hBases0 : ∀ i sb, sbufs0[i]? = some sb → sb.base = bases i := by
    intro i sb hi
    match i with
    | 0 => simp only [sbufs0, List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; rfl
    | 1 => simp only [sbufs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; rfl
    | n + 2 => simp [sbufs0] at hi
  have hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s) := by
    intro s sv hs
    match s with
    | 37 => cases hs; rfl
    | 38 => cases hs; rfl
    | 39 => cases hs; rfl
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
    | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29
    | 30 | 31 | 32 | 33 | 34 | 35 | 36 | _ + 40 => cases hs
  have hRaw : bases 99 = ab 0 := rfl
  have hReg : ∀ start len bufIdx, (start, len, bufIdx) ∈ regions →
      bases bufIdx = ab 0 + BitVec.ofNat 64 start := by
    intro start len bufIdx hm
    simp only [regions, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rfl
  have hMatch0 : SymBufsMatch sbufs0
      [.init (ab 0 + 1488#64) .full e2Dst0, .init (ab 0 + 12880#64) .full e2Bytes] := by
    refine symBufsMatch_cons ?_ (symBufsMatch_cons ?_ symBufsMatch_nil)
    · have hM := SymBuf.Matches.init_scratch (base := ab 0 + 1488#64) (bs := e2Dst0) (by omega)
      simpa only [hE2DstLen] using hM
    · have hM := SymBuf.Matches.init_chunk16 (base := ab 0 + 12880#64) (dq := .full)
        (bs := e2Bytes) (f := e2Fn) (by omega) (fun k hk =>
          drop_take16_eq_encodeLE_word128 (by omega))
      simpa only [hE2Len] using hM
  -- Step b211 in pure Tier-1 BufReaches, stopping at b212
  let sargs211 : List SymVal := [.val (.int .w64 zetasPtr), .val (.int .w64 x29Val)]
  let sbDst211 : SymBuf :=
    { sbDst0 with
      cache16 := ((List.range 29).reverse.map fun k => (16 * k, e2Fn k)) }
  let sargs212 : List SymVal :=
    [.ptr 99 28896, .val (.int .w64 0#64), .val (.int .w64 2048#64),
     .val (.int .w64 zetasPtr), .ptr 99 28896, .val (.int .w64 x29Val)]
  have h211 : stepBlockBrR mlkemV5KyberEnc_l1 symMap 99 regions 211 sargs211 sbufs0 =
      some (212, sargs212, [sbDst211, sbSrc]) := by
    rfl
  have hReach211 : BufReaches (promoteFn mlkemV5KyberEnc_l1 kyberEncPlan)
      envCtx.symAddr ab cfg.tlsBase
      (fun out m' => SymBufsMatch [sbDst211, sbSrc] m' ∧
        out = .jump 212 (sargs212.map (SymVal.eval bases)) regs)
      211 [.int .w64 zetasPtr, .int .w64 x29Val] regs
      [.init (ab 0 + 1488#64) .full e2Dst0, .init (ab 0 + 12880#64) .full e2Bytes]
      arm64BufRawSem := by
    apply bufReaches_keptAllocaPlan
    exact bufReaches_of_stepBlockBrR (bases := bases) (rawIdx := 99)
      hBases0 hSym hRaw hReg h211 hMatch0 (fun m' hM' => BufReaches.done _ _ _ _ ⟨hM', rfl⟩)
  -- Lift b211 to arm64WpPromotedBlock
  have hPreEq : (ptsTo (ab 0 + 1488#64) .full e2Dst0 ∗
      ptsTo (ab 0 + 12880#64) .full e2Bytes ∗
      ptsTo (ab 0 + 28896#64) .full uOut0 ∗ F) ⊢
      (interpBufMem arm64V4Arch.logic
        [.init (ab 0 + 1488#64) .full e2Dst0, .init (ab 0 + 12880#64) .full e2Bytes] ∗
        (ptsTo (ab 0 + 28896#64) .full uOut0 ∗ F)) := by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]
    sep_perm
  refine Entails.trans hPreEq ?_
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_kyberEnc hReach211 ?_
    (fun _ _ _ h => by rcases h with ⟨_, h⟩; cases h)
  intro nb nvs nrs m212 ⟨hM212, hOut⟩
  injection hOut with hNb hNvs hNrs
  subst hNb; subst hNrs
  -- Unfold b212
  refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_kyberEnc)
  have hBlk212 : mlkemV5KyberEnc_l1.blocks[212]? = some blk212 := rfl
  rw [evalPromotedBlockStep_of_eq mlkemV5KyberEnc_l1 kyberEncPlan _ _ _ 212 hBlk212]
  have hOps212 : (promoteBlock kyberEncPlan 212 blk212).ops =
      (blk212.ops.take 12).map .orig ++
      (.orig (.call 2 1 [14, 13, 12]) :: (blk212.ops.drop 13).map .orig) := by
    rw [kyberEncPlan, promoteBlock_keptAllocaPlan_ops]
    have hSp : blk212.ops = blk212.ops.take 12 ++ (.call 2 1 [14, 13, 12] :: blk212.ops.drop 13) := rfl
    conv_lhs => rw [hSp]
    rw [List.map_append, List.map_cons]
  rw [hOps212, hNvs, ← List.map_reverse]
  have hBases211 : ∀ i sb, ([sbDst211, sbSrc] : List SymBuf)[i]? = some sb → sb.base = bases i := by
    intro i sb hi
    match i with
    | 0 => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; rfl
    | 1 => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; rfl
    | n + 2 => simp at hi
  let sbDst212 : SymBuf :=
    { sbDst0 with
      cache16 := ((List.range 32).reverse.map fun k => (16 * k, e2Fn k)) }
  let senv212a : List SymVal :=
    [ .ptr 0 496, .val (.v128 (e2Fn 31)), .ptr 1 496,
      .ptr 0 480, .val (.v128 (e2Fn 30)), .ptr 1 480,
      .ptr 0 464, .val (.v128 (e2Fn 29)), .ptr 1 464,
      .val (.int .w64 x29Val), .ptr 99 28896, .val (.int .w64 zetasPtr),
      .val (.int .w64 2048#64), .val (.int .w64 0#64), .ptr 99 28896 ]
  have hStep212a :
      stepOpsRFast symMap 99 regions (blk212.ops.take 12) sargs212.reverse [sbDst211, sbSrc] =
        some (senv212a, [sbDst212, sbSrc]) := by
    rfl
  refine arm64WpFuncM_of_stepOpsRFast (rawIdx := 99) hBases211 hSym hRaw hReg hStep212a hM212 ?_
  intro m212a hM212a
  -- Extract e2Dst = e2Bytes from [sbDst212, sbSrc]!
  rcases symBufsMatch_cons_elim hM212a with ⟨cDst, mRest1, rfl, hMDst, hMRest1⟩
  rcases symBufsMatch_cons_elim hMRest1 with ⟨cSrc, mRest2, rfl, hMSrc, hMRest2⟩
  have hNil := symBufsMatch_nil_elim hMRest2; subst hNil
  rcases hMDst with ⟨e2Dst1, rfl, hLenDst1, _, _, hC16Dst, _, _⟩
  rcases hMSrc with ⟨e2Src1, rfl, hLenSrc1, _, hConstSrc, _, _, _⟩
  have hSrcEq : e2Src1 = e2Bytes := hConstSrc e2Bytes rfl
  subst e2Src1
  have hDstEq : e2Dst1 = e2Bytes := by
    apply list_eq_of_chunks16 (n := 32) (by omega) (by omega)
    intro k hk
    have hK : ∀ k' < 32, lookupNat sbDst212.cache16 (16 * k') = some (e2Fn k') := by
      intro k' hk'
      match k' with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
      | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => rfl
      | _ + 32 => omega
    have hLk := hC16Dst (16 * k) (e2Fn k) (hK k hk)
    rw [hLk.2.2, drop_take16_eq_encodeLE_word128 (by omega)]
  subst e2Dst1
  -- Now op 12 is Op.call 2 1 [14, 13, 12] = memset(ab 0 + 28896, 0, 2048)
  dsimp only [evalPromotedOps]
  have hCallArgs : envGetList (senv212a.map (SymVal.eval bases)) [14, 13, 12] =
      [.int .w64 (ab 0 + 28896#64), .int .w64 0#64, .int .w64 2048#64] := by
    rfl
  rw [hCallArgs]
  refine arm64WpFuncM_call (kyberEncMemsetFullV4Spec 1 uOut0)
    (F := ptsTo (ab 0 + 1488#64) .full e2Bytes ∗ ptsTo (ab 0 + 12880#64) .full e2Bytes ∗ F)
    (hMemset uOut0) ?_ ?_
  · simp only [kyberEncMemsetFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.as64, interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]
    have hDstBnd : (ab 0 + 28896#64).toNat + (2048#64).toNat ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have h1 : (28896 : Nat) % 2 ^ 64 = 28896 := by decide
      have h2 : (2048#64).toNat = 2048 := by decide
      rw [h1, h2, Nat.mod_eq_of_lt (by omega)]; omega
    refine Entails.trans (pure_sepConj_intro_left
      (φ := uOut0.length = (2048#64).toNat ∧ (ab 0 + 28896#64).toNat + (2048#64).toNat ≤ 2 ^ 64)
      ⟨hUOutLen, hDstBnd⟩ (Entails.refl _)) ?_
    sep_perm
  · intro rets
    simp only [kyberEncMemsetFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.as64]
    refine Entails.trans (Q :=
      ⌜rets = [.int .w64 (ab 0 + 28896#64)]⌝ ∗
      ((ptsTo (ab 0 + 1488#64) .full e2Bytes ∗ ptsTo (ab 0 + 12880#64) .full e2Bytes ∗ F) ∗
        ptsTo (ab 0 + 28896#64) .full (List.replicate (2048#64).toNat ((0#64).truncate 8))))
      (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hRets => ?_
    subst hRets
    -- Step ops 13..56 of b212 (zero memory ops!)
    let senv212b0 : List SymVal := .ptr 99 28896 :: senv212a
    let sargs213 : List SymVal :=
      [ .ptrPage 3 0, .val (.int .w64 20159#64), .ptrPage 4 0, .val (.int .w64 0#64),
        .ptr 99 28912, .ptr 99 26832, .ptr 99 10800, .val (.int .w64 zetasPtr),
        .ptr 99 28896, .val (.int .w64 1441#64), .val (.int .w64 55457#64),
        .val (.int .w64 x29Val), .val (.v128 0#128), .ptr 99 2608,
        .val (.v128 5316993114016037027336470557871834112#128),
        .val (.v128 323002139300386343124531078118684750591#128),
        .val (.int .w64 16#64), .val (.int .w64 0#64), .ptr 99 24768,
        .val (.int .w64 3329#64), .val (.int .w64 62209#64), .ptr 99 12880, .ptr 2 0 ]
    let step212b := (stepOpsRFast symMap 99 regions (blk212.ops.drop 13) senv212b0 []).map
      fun (e, b) => ([11, 9, 4, 35, 30, 26, 28, 56, 55, 2, 0, 54, 23, 42, 8, 7, 24, 32, 21, 16, 18, 14, 20].map (symEnvGet e), b)
    have hStep212b_eq : step212b = some (sargs213, []) := rfl
    rcases Option.map_eq_some_iff.mp hStep212b_eq with ⟨⟨senv212b, sbufs212b⟩, h212b, hProj213⟩
    injection hProj213 with hArgs213S hB212b
    subst hB212b
    have hPreB : ((ptsTo (ab 0 + 1488#64) .full e2Bytes ∗ ptsTo (ab 0 + 12880#64) .full e2Bytes ∗ F) ∗
        ptsTo (ab 0 + 28896#64) .full (List.replicate (2048#64).toNat ((0#64).truncate 8))) ⊢
        (interpBufMem arm64V4Arch.logic [] ∗
          (ptsTo (ab 0 + 1488#64) .full e2Bytes ∗
           ptsTo (ab 0 + 12880#64) .full e2Bytes ∗
           ptsTo (ab 0 + 28896#64) .full (List.replicate 2048 0#8) ∗ F)) := by
      simp only [interpBufMem_arm64_nil, emp_sepConj]
      sep_perm
    refine Entails.trans hPreB ?_
    have hOps212b : (blk212.ops.drop 13).map PromotedOp.orig =
        (blk212.ops.drop 13).map PromotedOp.orig ++ [] :=
      (List.append_nil _).symm
    have hEnvEq : ([Val.int .w64 (ab 0 + 28896#64)].reverse ++ senv212a.map (SymVal.eval bases)) =
        senv212b0.map (SymVal.eval bases) := by
      simp [senv212b0, SymVal.eval, bases]
    rw [hOps212b, hEnvEq]
    refine arm64WpFuncM_of_stepOpsRFast (bases := bases) (rawIdx := 99)
      (fun _ _ h => by cases h) hSym hRaw hReg h212b symBufsMatch_nil ?_
    intro mEnd hMEnd
    have hNilEnd := symBufsMatch_nil_elim hMEnd; subst hNilEnd
    have hTerm212 : blk212.term =
        .br 213 [11, 9, 4, 35, 30, 26, 28, 56, 55, 2, 0, 54, 23, 42, 8, 7, 24, 32, 21, 16, 18, 14, 20] :=
      rfl
    simp only [evalPromotedOps, hTerm212, evalPromotedTerm]
    have hEv213 : envGetList (senv212b.map (SymVal.eval bases))
        [11, 9, 4, 35, 30, 26, 28, 56, 55, 2, 0, 54, 23, 42, 8, 7, 24, 32, 21, 16, 18, 14, 20] =
        sargs213.map (SymVal.eval bases) := by
      rw [← hArgs213S]
      have hEvList : ∀ vs, envGetList (senv212b.map (SymVal.eval bases)) vs =
          (vs.map (symEnvGet senv212b)).map (SymVal.eval bases) := by
        intro vs; induction vs with
        | nil => rfl
        | cons v tl ih =>
            simp only [envGetList, List.map_cons, ih]; congr 1
            simp only [envGet, symEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]
            cases senv212b[v]? <;> rfl
      exact hEvList _
    have hEval213 : sargs213.map (SymVal.eval bases) =
        kyberEncB213Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) := by
      simp only [sargs213, kyberEncB213Args, List.map_cons, List.map_nil, SymVal.eval, bases,
        hSym37, BitVec.add_zero]
    rw [hEv213, hEval213]
    simp only [interpBufMem_arm64_nil, emp_sepConj]
    exact hCont

/-! ## 5. Part A Dot Product (`b213..b221 → b222`) -/

private def kencV11 : BitVec 128 := 5316993114016037027336470557871834112#128
private def kencV23 : BitVec 128 := 323002139300386343124531078118684750591#128

private theorem kencV11_eq : kencV11 = dup8x16 1024#16 := by decide
private theorem kencV23_eq : kencV23 = dup8x16 0xf2ff#16 := by decide

private def leBytes16 (x : BitVec 16) : List (BitVec 8) :=
  Val.encodeLE .w16 (.int .w16 x)

private theorem decodeLE_w16_leBytes16 (x : BitVec 16) :
    Val.decodeLE .w16 (leBytes16 x) = .int .w16 x :=
  Val.decodeLE_encodeLE .w16 rfl

private def zeta8At (c : Nat) : List (BitVec 8) :=
  leBytes16 (zetaTableAt (64 + 4 * c)) ++ leBytes16 (zetaTableAt (64 + 4 * c + 1)) ++
  leBytes16 (zetaTableAt (64 + 4 * c + 2)) ++ leBytes16 (zetaTableAt (64 + 4 * c + 3))

private theorem zetaAtom_slice8_eq_all :
    ((List.range 16).all fun c =>
      ((lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.drop (128 + 8 * c)).take 8 == zeta8At c) &&
      (zetaTableAt (64 + 4 * c) != 0x8000#16) &&
      (zetaTableAt (64 + 4 * c + 1) != 0x8000#16) &&
      (zetaTableAt (64 + 4 * c + 2) != 0x8000#16) &&
      (zetaTableAt (64 + 4 * c + 3) != 0x8000#16)) = true := by
  decide +kernel

private theorem zetaAtom_slice8_props {c : Nat} (hc : c < 16) :
    (lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.drop (128 + 8 * c)).take 8 = zeta8At c ∧
    zetaTableAt (64 + 4 * c) ≠ 0x8000#16 ∧
    zetaTableAt (64 + 4 * c + 1) ≠ 0x8000#16 ∧
    zetaTableAt (64 + 4 * c + 2) ≠ 0x8000#16 ∧
    zetaTableAt (64 + 4 * c + 3) ≠ 0x8000#16 := by
  have h := List.all_eq_true.mp zetaAtom_slice8_eq_all c (List.mem_range.mpr hc)
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private def kencB213Args (ab0 zetasPtr x29Val ro38 ro39 : BitVec 64) (i : Nat) : List Val :=
  [ .int .w64 (ro38 &&& 18446744073709547520#64),
    .int .w64 20159#64,
    .int .w64 (ro39 &&& 18446744073709547520#64),
    .int .w64 (BitVec.ofNat 64 (2048 * i)),
    .int .w64 (ab0 + BitVec.ofNat 64 (28912 + 512 * i)),
    .int .w64 (ab0 + BitVec.ofNat 64 (26832 + 512 * i)),
    .int .w64 (ab0 + 10800#64),
    .int .w64 zetasPtr,
    .int .w64 (ab0 + 28896#64),
    .int .w64 1441#64,
    .int .w64 55457#64,
    .int .w64 x29Val,
    .v128 0#128,
    .int .w64 (ab0 + BitVec.ofNat 64 (2608 + 2048 * i)),
    .v128 kencV11,
    .v128 kencV23,
    .int .w64 (BitVec.ofNat 64 (512 * i + 16)),
    .int .w64 (BitVec.ofNat 64 i),
    .int .w64 (ab0 + 24768#64),
    .int .w64 3329#64,
    .int .w64 62209#64,
    .int .w64 (ab0 + 12880#64),
    .int .w64 (zetasPtr + 134#64) ]

private def kencB214Args (ab0 zetasPtr x29Val ro38 ro39 : BitVec 64) (i j : Nat) : List Val :=
  [ .int .w64 (ro38 &&& 18446744073709547520#64),
    .int .w64 20159#64,
    .int .w64 (ro39 &&& 18446744073709547520#64),
    .int .w64 (ab0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * j)),
    .int .w64 (ab0 + BitVec.ofNat 64 (28912 + 512 * i)),
    .int .w64 (ab0 + BitVec.ofNat 64 (26832 + 512 * i)),
    .int .w64 (ab0 + 10800#64),
    .int .w64 zetasPtr,
    .int .w64 (ab0 + 28896#64),
    .int .w64 1441#64,
    .int .w64 55457#64,
    .int .w64 (ab0 + BitVec.ofNat 64 (28896 + 512 * i)),
    .int .w64 x29Val,
    .v128 0#128,
    .int .w64 (ab0 + BitVec.ofNat 64 (2608 + 2048 * i)),
    .int .w64 (BitVec.ofNat 64 (512 * j)),
    .v128 kencV11,
    .v128 kencV23,
    .int .w64 (BitVec.ofNat 64 (512 * i + 16)),
    .int .w64 (BitVec.ofNat 64 (i + 1)),
    .int .w64 (ab0 + 24768#64),
    .int .w64 3329#64,
    .int .w64 62209#64,
    .int .w64 (ab0 + 12880#64),
    .int .w64 (zetasPtr + 134#64) ]

private def kencB215Args (ab0 zetasPtr x29Val ro38 ro39 : BitVec 64) (i j c : Nat) : List Val :=
  [ .int .w64 (ro38 &&& 18446744073709547520#64),
    .int .w64 20159#64,
    .int .w64 (ro39 &&& 18446744073709547520#64),
    .int .w64 (ab0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * j)),
    .int .w64 (ab0 + BitVec.ofNat 64 (28912 + 512 * i)),
    .int .w64 (ab0 + BitVec.ofNat 64 (26832 + 512 * i)),
    .int .w64 (ab0 + 10800#64),
    .int .w64 zetasPtr,
    .int .w64 (ab0 + 28896#64),
    .int .w64 1441#64,
    .int .w64 55457#64,
    .int .w64 (ab0 + BitVec.ofNat 64 (28896 + 512 * i)),
    .int .w64 x29Val,
    .v128 0#128,
    .int .w64 (ab0 + BitVec.ofNat 64 (2608 + 2048 * i)),
    .int .w64 (BitVec.ofNat 64 (512 * (j + 1))),
    .int .w64 (BitVec.ofNat 64 (32 * c)),
    .v128 kencV11,
    .v128 kencV23,
    .int .w64 (BitVec.ofNat 64 (512 * i + 16)),
    .int .w64 (BitVec.ofNat 64 (i + 1)),
    .int .w64 (ab0 + 24768#64),
    .int .w64 (zetasPtr + BitVec.ofNat 64 (134 + 8 * c)),
    .int .w64 3329#64,
    .int .w64 62209#64,
    .int .w64 (ab0 + 12880#64),
    .int .w64 (ab0 + BitVec.ofNat 64 (24768 + 512 * j)),
    .int .w64 (zetasPtr + 134#64) ]

private def kencB220Args (ab0 zetasPtr x29Val ro38 ro39 : BitVec 64) (i j : Nat) : List Val :=
  [ .int .w64 (ro38 &&& 18446744073709547520#64),
    .int .w64 20159#64,
    .int .w64 (ro39 &&& 18446744073709547520#64),
    .int .w64 (ab0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * j)),
    .int .w64 (ab0 + BitVec.ofNat 64 (28912 + 512 * i)),
    .int .w64 (ab0 + BitVec.ofNat 64 (26832 + 512 * i)),
    .int .w64 (ab0 + 10800#64),
    .int .w64 zetasPtr,
    .int .w64 (ab0 + 28896#64),
    .int .w64 1441#64,
    .int .w64 55457#64,
    .int .w64 (ab0 + BitVec.ofNat 64 (28896 + 512 * i)),
    .int .w64 x29Val,
    .v128 0#128,
    .int .w64 (ab0 + BitVec.ofNat 64 (2608 + 2048 * i)),
    .int .w64 (BitVec.ofNat 64 (512 * (j + 1))),
    .v128 kencV11,
    .v128 kencV23,
    .v128 (dup8x16 3329#16),
    .v128 (dup8x16 62209#16),
    .int .w64 (BitVec.ofNat 64 (512 * i + 16)),
    .int .w64 (BitVec.ofNat 64 (i + 1)),
    .int .w64 (ab0 + 24768#64),
    .int .w64 3329#64,
    .int .w64 62209#64,
    .int .w64 (ab0 + 12880#64),
    .int .w64 (zetasPtr + 134#64) ]

private def blk219 : V4Block := getKencBlk 219

private def step215To219 (sargs215 : List SymVal) (sbufs0 : List SymBuf) :
    Option (SymVal × SymVal × SymVal × SymVal × SymVal ×
      SymVal × SymVal × SymVal × SymVal × SymVal ×
      List SymVal × List SymVal × List SymBuf) :=
  (stepBlockCondBrR mlkemV5KyberEnc_l1 (fun _ => none) 99 [] 215 sargs215 sbufs0).bind
    fun (c15, _, _, _, a16, b16) =>
  (stepBlockCondBrR mlkemV5KyberEnc_l1 (fun _ => none) 99 [] 216 a16 b16).bind
    fun (c16, _, _, _, a17, b17) =>
  (stepBlockCondBrR mlkemV5KyberEnc_l1 (fun _ => none) 99 [] 217 a17 b17).bind
    fun (c17, _, _, _, a18, b18) =>
  (stepBlockCondBrR mlkemV5KyberEnc_l1 (fun _ => none) 99 [] 218 a18 b18).bind
    fun (c18, _, _, _, a19, b19) =>
  let e19 := a19.reverse
  let e19_3 := .ptr 1 0 :: .ptr 1 0 :: .ptr 0 0 :: e19
  (stepOpsRFast (fun _ => none) 99 [] ((blk219.ops.drop 3).take 45) e19_3 b19).bind
    fun (e1, b1) =>
  (stepOpsRFast (fun _ => none) 99 [] (blk219.ops.drop 49) (.ptr 2 0 :: e1) b1).map
    fun (e2, b2) =>
      (c15, c16, c17, c18, symEnvGet e2 0,
       symEnvGet e19 28, symEnvGet e19 15, symEnvGet e19 5,
       symEnvGet e1 54, symEnvGet e1 63,
       [121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 38,
        104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 90].map (symEnvGet e2),
       [121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 104,
        103, 77, 78, 102, 101, 100, 98, 97, 96, 90].map (symEnvGet e2),
       b2)

private def hwNttMulZVec (za zb : BitVec 16) : BitVec 128 :=
  let za64 := za.zeroExtend 64
  let zb64 := zb.zeroExtend 64
  let negZa := (0#32 - za64.truncate 32).zeroExtend 64
  let negZb := (0#32 - zb64.truncate 32).zeroExtend 64
  simdIns16 (simdIns16 (simdIns16 ((za64.truncate 32).zeroExtend 128)
    1 (zb64.truncate 16)) 2 (negZa.truncate 16)) 3 (negZb.truncate 16)

private theorem hwNttMulZVec_eq (za zb : BitVec 16) :
    hwNttMulZVec za zb =
      simdIns16 (simdIns16 (simdIns16 ((za.zeroExtend 32).zeroExtend 128) 1 zb) 2 (-za)) 3 (-zb) := by
  unfold hwNttMulZVec; dsimp only
  have h1 : (za.zeroExtend 64).truncate 32 = za.zeroExtend 32 := by bv_solve
  have h2 : (zb.zeroExtend 64).truncate 16 = zb := by bv_solve
  have h3 : ((0#32 - (za.zeroExtend 64).truncate 32).zeroExtend 64).truncate 16 = -za := by bv_solve
  have h4 : ((0#32 - (zb.zeroExtend 64).truncate 32).zeroExtend 64).truncate 16 = -zb := by bv_solve
  rw [h3, h4, h1, h2]

private def hwNttMul219 (lhs0 lhs1 rhs0 rhs1 : BitVec 128) (z0 z1 z2 z3 : BitVec 16) :
    BitVec 128 × BitVec 128 :=
  let v17 := dup8x16 ((62209#64).truncate 16)
  let v18 := dup8x16 ((3329#64).truncate 16)
  let v20 := hwNttMulZVec z0 z2
  let v21 := hwNttMulZVec z1 z3
  let v6 := simdTrn2_8h lhs0 lhs1
  let v2 := simdTrn1_8h lhs0 lhs1
  let v7 := simdTrn2_8h rhs0 rhs1
  let v4 := simdTrn1_8h rhs0 rhs1
  let v16a := simdMul8h v6 v7
  let v19a := simdSqdmulh8h v6 v7
  let v3a := simdSmull4s false v4 v6
  let v6a := simdSmull4s true v4 v6
  let v16b := simdMul8h v16a v17
  let v19b := simdSshr8h v19a 1
  let v3b := simdSmlal4s false v3a v7 v2
  let v6b := simdSmlal4s true v6a v7 v2
  let v16c := simdSub8h v19b (simdSshr8h (simdSqdmulh8h v16b v18) 1)
  let v5a := simdExt16b v16c v16c 8
  let v16d := simdSmlal4s false (simdSmull4s false v16c v20) v4 v2
  let v5b := simdSmlal4s true (simdSmull4s false v5a v21) v4 v2
  let oddLo := simdTrn1_8h v3b v6b
  let oddHi := simdTrn2_8h v3b v6b
  let evLo := simdTrn1_8h v16d v5b
  let evHi := simdTrn2_8h v16d v5b
  let oddRed := simdSub8h oddHi (simdSshr8h (simdSqdmulh8h (simdMul8h oddLo v17) v18) 1)
  let evRed := simdSub8h evHi (simdSshr8h (simdSqdmulh8h (simdMul8h evLo v17) v18) 1)
  unshufflePair evRed oddRed

private theorem hwNttMul219_eq (lhs0 lhs1 rhs0 rhs1 : BitVec 128) (z0 z1 z2 z3 : BitVec 16) :
    hwNttMul219 lhs0 lhs1 rhs0 rhs1 z0 z1 z2 z3 =
      nttMulChunkVecs lhs0 lhs1 rhs0 rhs1 z0 z1 z2 z3 := by
  unfold hwNttMul219 nttMulChunkVecs
  rw [hwNttMulZVec_eq, hwNttMulZVec_eq]
  rfl

private theorem step215To219_eq
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p17 p18 p19 p20 p21 p25 p26 p27 : SymVal)
    (off baseA baseR baseS baseZ : BitVec 64) (dqZ : Dfrac)
    (cbA cbR : Option (List (BitVec 8)))
    (vA0 vA1 vR0 vR1 : BitVec 128) (z8 : List (BitVec 8)) :
    let sbA : SymBuf := { base := baseA, len := 32, constBytes := cbA, chunk16 := some (fun k => if k == 0 then vA0 else vA1) }
    let sbR : SymBuf := { base := baseR, len := 32, constBytes := cbR, chunk16 := some (fun k => if k == 0 then vR0 else vR1) }
    let sbS : SymBuf := { base := baseS, len := 32 }
    let sbZ : SymBuf := { base := baseZ, len := 8, dq := dqZ, constBytes := some z8 }
    let sargs215 : List SymVal :=
      [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
       .val (.int .w64 off), p17, p18, p19, p20, p21, .ptr 3 6,
       .val (.int .w64 3329#64), .val (.int .w64 62209#64), p25, p26, p27]
    let z0w := AsmCore.word16OfBytesLE ((z8.drop 0).take 2) 0
    let z1w := AsmCore.word16OfBytesLE ((z8.drop 2).take 2) 0
    let z2w := AsmCore.word16OfBytesLE ((z8.drop 4).take 2) 0
    let z3w := AsmCore.word16OfBytesLE ((z8.drop 6).take 2) 0
    let outPair := hwNttMul219 vA0 vA1 vR0 vR1 z0w z1w z2w z3w
    step215To219 sargs215 [sbA, sbR, sbS, sbZ] =
      some (
        .val (.bool (((z0w.zeroExtend 64).truncate 32 - 32768#32) == 0#32)),
        .val (.bool (((z2w.zeroExtend 64).truncate 32 - 32768#32) == 0#32)),
        .val (.bool (((z1w.zeroExtend 64).truncate 32 - 32768#32) == 0#32)),
        .val (.bool (((z3w.zeroExtend 64).truncate 32 - 32768#32) == 0#32)),
        .val (.bool !((off + 32#64 - 512#64) == 0#64)),
        p3, .val (.int .w64 off), p26, p25, .val (.int .w64 off),
        [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
         .val (.int .w64 (off + 32#64)), p17, p18, p19, p20, p21, .ptr 3 14,
         .val (.int .w64 3329#64), .val (.int .w64 62209#64), p25, p26, p27],
        [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
         p17, p18, .val (.v128 (dup8x16 ((3329#64).truncate 16))), .val (.v128 (dup8x16 ((62209#64).truncate 16))),
         p19, p20, p21, .val (.int .w64 3329#64), .val (.int .w64 62209#64), p25, p27],
        [sbA, sbR, { sbS with cache16 := [(16, outPair.2), (0, outPair.1)] }, sbZ]) := by
  rfl

private theorem b215_b219_iter_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {zetasPtr x29Val ro38 ro39 : BitVec 64} {dqZ : Dfrac}
    {i j c : Nat} (hc : c < 16)
    {a32 r32 s32 : List (BitVec 8)} {vA0 vA1 vR0 vR1 : BitVec 128}
    {z0 z1 z2 z3 : BitVec 16}
    (hz0 : z0 ≠ 0x8000#16) (hz1 : z1 ≠ 0x8000#16)
    (hz2 : z2 ≠ 0x8000#16) (hz3 : z3 ≠ 0x8000#16)
    (ha32 : a32.length = 32) (hr32 : r32.length = 32) (hs32 : s32.length = 32)
    (hA0 : (a32.drop 0).take 16 = Val.encodeLE .w128 (.v128 vA0))
    (hA1 : (a32.drop 16).take 16 = Val.encodeLE .w128 (.v128 vA1))
    (hR0 : (r32.drop 0).take 16 = Val.encodeLE .w128 (.v128 vR0))
    (hR1 : (r32.drop 16).take 16 = Val.encodeLE .w128 (.v128 vR1))
    {rs : RegEnv} :
    let outPair := nttMulChunkVecs vA0 vA1 vR0 vR1 z0 z1 z2 z3
    let z8 := leBytes16 z0 ++ leBytes16 z1 ++ leBytes16 z2 ++ leBytes16 z3
    let m0 : BufMem :=
      [ .init (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * j + 32 * c)) .full a32,
        .init (ab 0 + BitVec.ofNat 64 (24768 + 512 * j + 32 * c)) .full r32,
        .init (ab 0 + BitVec.ofNat 64 (12880 + 32 * c)) .full s32,
        .init (zetasPtr + BitVec.ofNat 64 (128 + 8 * c)) dqZ z8 ]
    BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls
      (fun out m' =>
        (∃ s32', m' =
          [ .init (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * j + 32 * c)) .full a32,
            .init (ab 0 + BitVec.ofNat 64 (24768 + 512 * j + 32 * c)) .full r32,
            .init (ab 0 + BitVec.ofNat 64 (12880 + 32 * c)) .full s32',
            .init (zetasPtr + BitVec.ofNat 64 (128 + 8 * c)) dqZ z8 ] ∧
          s32' = Val.encodeLE .w128 (.v128 outPair.1) ++ Val.encodeLE .w128 (.v128 outPair.2)) ∧
        out = if c + 1 < 16 then
                .jump 215 (kencB215Args (ab 0) zetasPtr x29Val ro38 ro39 i j (c + 1)) rs
              else
                .jump 220 (kencB220Args (ab 0) zetasPtr x29Val ro38 ro39 i j) rs)
      215 (kencB215Args (ab 0) zetasPtr x29Val ro38 ro39 i j c) rs m0 arm64BufRawSem := by
  intro outPair z8 m0
  let bases : Nat → BitVec 64 := fun k =>
    match k with
    | 0 => ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * j + 32 * c)
    | 1 => ab 0 + BitVec.ofNat 64 (24768 + 512 * j + 32 * c)
    | 2 => ab 0 + BitVec.ofNat 64 (12880 + 32 * c)
    | 3 => zetasPtr + BitVec.ofNat 64 (128 + 8 * c)
    | _ => ab 0
  let sbA : SymBuf :=
    { base := bases 0, len := 32, constBytes := some a32,
      chunk16 := some (fun k => if k == 0 then vA0 else vA1) }
  let sbR : SymBuf :=
    { base := bases 1, len := 32, constBytes := some r32,
      chunk16 := some (fun k => if k == 0 then vR0 else vR1) }
  let sbS : SymBuf := { base := bases 2, len := 32 }
  let sbZ : SymBuf := { base := bases 3, dq := dqZ, len := 8, constBytes := some z8 }
  let sbufs0 : List SymBuf := [sbA, sbR, sbS, sbZ]
  have hBases0 : ∀ k sb, sbufs0[k]? = some sb → sb.base = bases k := by
    intro k sb hk
    match k with
    | 0 => simp only [sbufs0, List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk; rfl
    | 1 => simp only [sbufs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk; rfl
    | 2 => simp only [sbufs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk; rfl
    | 3 => simp only [sbufs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk; rfl
    | _ + 4 => simp [sbufs0] at hk
  have hSym : ∀ s sv, (fun _ : SymId => (none : Option SymVal)) s = some sv →
      sv.eval bases = .int .w64 (symAddr s) := by
    intro _ _ h; cases h
  have hRaw : bases 99 = ab 0 := rfl
  have hReg : ∀ start len bufIdx, (start, len, bufIdx) ∈ ([] : List (Nat × Nat × Nat)) →
      bases bufIdx = ab 0 + BitVec.ofNat 64 start := by intro _ _ _ h; cases h
  have hz8Len : z8.length = 8 := by
    simp only [z8, leBytes16, List.length_append, Val.encodeLE_length]; rfl
  have hMatch0 : SymBufsMatch sbufs0 m0 := by
    refine symBufsMatch_cons ?_ (symBufsMatch_cons ?_ (symBufsMatch_cons ?_ (symBufsMatch_cons ?_ symBufsMatch_nil)))
    · have hM := SymBuf.Matches.init_chunk16 (base := bases 0) (dq := .full) (bs := a32)
        (f := fun k => if k == 0 then vA0 else vA1) (by omega) (fun k hk => by
          match k with
          | 0 => exact hA0
          | 1 => exact hA1
          | _ + 2 => omega)
      simpa only [sbA, bases, ha32] using hM
    · have hM := SymBuf.Matches.init_chunk16 (base := bases 1) (dq := .full) (bs := r32)
        (f := fun k => if k == 0 then vR0 else vR1) (by omega) (fun k hk => by
          match k with
          | 0 => exact hR0
          | 1 => exact hR1
          | _ + 2 => omega)
      simpa only [sbR, bases, hr32] using hM
    · have hM := SymBuf.Matches.init_scratch (base := bases 2) (bs := s32) (by omega)
      simpa only [sbS, bases, hs32] using hM
    · have hM := SymBuf.Matches.init_constBytes (base := bases 3) (dq := dqZ) (bs := z8) (by omega)
      simpa only [sbZ, bases, hz8Len] using hM
  -- Construct symbolic args matching kencB215Args (with arg 22 = .ptr 3 6)
  let sargs215' : List SymVal :=
    ((kencB215Args (ab 0) zetasPtr x29Val ro38 ro39 i j c).map .val).set 22 (.ptr 3 6)
  have hArgs215Eq : kencB215Args (ab 0) zetasPtr x29Val ro38 ro39 i j c =
      sargs215'.map (SymVal.eval bases) := by
    have h22 : zetasPtr + BitVec.ofNat 64 (128 + 8 * c) + 6#64 =
        zetasPtr + BitVec.ofNat 64 (134 + 8 * c) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have : 128 + 8 * c + 6 = 134 + 8 * c := by omega
      rw [this]
    simp only [kencB215Args, sargs215', List.set, List.map_cons, List.map_nil,
      SymVal.eval, bases, h22]
  rw [hArgs215Eq]
  -- Helper: check z.zeroExtend 32 - 32768 == 0 is false when z ≠ 0x8000#16
  have hZNe : ∀ (z : BitVec 16), z ≠ 0x8000#16 →
      (((z.zeroExtend 64).truncate 32 - 32768#32) == 0#32) = false := by
    intro z hz
    simp only [beq_eq_false_iff_ne]
    intro hEq; apply hz; revert hEq; bv_solve
  have hD0 : AsmCore.word16OfBytesLE ((z8.drop 0).take 2) 0 = z0 := by
    have h1 := decodeLE_w16_leBytes16 z0
    have h2 : (z8.drop 0).take 2 = leBytes16 z0 := rfl
    rw [h2]; simp only [Val.decodeLE] at h1; injection h1
  have hD1 : AsmCore.word16OfBytesLE ((z8.drop 2).take 2) 0 = z1 := by
    have h1 := decodeLE_w16_leBytes16 z1
    have h2 : (z8.drop 2).take 2 = leBytes16 z1 := rfl
    rw [h2]; simp only [Val.decodeLE] at h1; injection h1
  have hD2 : AsmCore.word16OfBytesLE ((z8.drop 4).take 2) 0 = z2 := by
    have h1 := decodeLE_w16_leBytes16 z2
    have h2 : (z8.drop 4).take 2 = leBytes16 z2 := rfl
    rw [h2]; simp only [Val.decodeLE] at h1; injection h1
  have hD3 : AsmCore.word16OfBytesLE ((z8.drop 6).take 2) 0 = z3 := by
    have h1 := decodeLE_w16_leBytes16 z3
    have h2 : (z8.drop 6).take 2 = leBytes16 z3 := rfl
    rw [h2]; simp only [Val.decodeLE] at h1; injection h1
  -- Step b215 -> b216 -> b217 -> b218 -> b219
  let z0w := AsmCore.word16OfBytesLE ((z8.drop 0).take 2) 0
  let z1w := AsmCore.word16OfBytesLE ((z8.drop 2).take 2) 0
  let z2w := AsmCore.word16OfBytesLE ((z8.drop 4).take 2) 0
  let z3w := AsmCore.word16OfBytesLE ((z8.drop 6).take 2) 0
  -- Run all 5 blocks b215..b219 via step215To219_eq!
  have hRun := step215To219_eq
    (.val (.int .w64 (ro38 &&& 18446744073709547520#64)))
    (.val (.int .w64 20159#64))
    (.val (.int .w64 (ro39 &&& 18446744073709547520#64)))
    (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * j))))
    (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (28912 + 512 * i))))
    (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (26832 + 512 * i))))
    (.val (.int .w64 (ab 0 + 10800#64)))
    (.val (.int .w64 zetasPtr))
    (.val (.int .w64 (ab 0 + 28896#64)))
    (.val (.int .w64 1441#64))
    (.val (.int .w64 55457#64))
    (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 512 * i))))
    (.val (.int .w64 x29Val))
    (.val (.v128 0#128))
    (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i))))
    (.val (.int .w64 (BitVec.ofNat 64 (512 * (j + 1)))))
    (.val (.v128 kencV11))
    (.val (.v128 kencV23))
    (.val (.int .w64 (BitVec.ofNat 64 (512 * i + 16))))
    (.val (.int .w64 (BitVec.ofNat 64 (i + 1))))
    (.val (.int .w64 (ab 0 + 24768#64)))
    (.val (.int .w64 (ab 0 + 12880#64)))
    (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (24768 + 512 * j))))
    (.val (.int .w64 (zetasPtr + 134#64)))
    (BitVec.ofNat 64 (32 * c)) (bases 0) (bases 1) (bases 2) (bases 3) dqZ
    (some a32) (some r32) vA0 vA1 vR0 vR1 z8
  dsimp only [step215To219] at hRun
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hRun
  rcases hRun with ⟨⟨c15, tb15, ta15, eb15, a16, b16⟩, h15,
    ⟨⟨c16, tb16, ta16, eb16, a17, b17⟩, h16,
      ⟨⟨c17, tb17, ta17, eb17, a18, b18⟩, h17,
        ⟨⟨c18, tb18, ta18, eb18, a19, b19⟩, h18,
          ⟨⟨e1, bm1⟩, h19a, ⟨⟨e2, bm2⟩, h19b, hEq⟩⟩⟩⟩⟩⟩
  dsimp only at h15 h16 h17 h18 h19a h19b hEq
  injection hEq with hc15 hR1; injection hR1 with hc16 hR2; injection hR2 with hc17 hR3
  injection hR3 with hc18 hR4; injection hR4 with hc19 hR5; injection hR5 with hp3 hR6
  injection hR6 with hoff1 hR7; injection hR7 with hp26 hR8; injection hR8 with hp25 hR9
  injection hR9 with hoff2 hR10; injection hR10 with htArgs hR11; injection hR11 with heArgs hBm2
  have h15' : stepBlockCondBrR mlkemV5KyberEnc_l1 (fun _ => none) 99 [] 215 sargs215' sbufs0 =
      some (c15, tb15, ta15, eb15, a16, b16) := h15
  have hBase16 : ∀ k sb, b16[k]? = some sb → sb.base = bases k := by
    have hS := h15'
    unfold stepBlockCondBrR at hS
    cases hB : mlkemV5KyberEnc_l1.blocks[215]? with
    | none => simp [hB] at hS
    | some blk =>
        simp only [hB] at hS
        cases hT : blk.term with
        | condBr _ _ _ _ _ =>
            simp only [hT, Option.map_eq_some_iff] at hS
            rcases hS with ⟨⟨_, _⟩, hOps, hE⟩
            injection hE with _ h1; injection h1 with _ h2; injection h2 with _ h3
            injection h3 with _ h4; injection h4 with _ hSb; subst hSb
            exact stepOpsRFast_preserves_bases hOps hBases0
        | _ => simp [hT] at hS
  have hBase17 : ∀ k sb, b17[k]? = some sb → sb.base = bases k := by
    have hS := h16; unfold stepBlockCondBrR at hS
    cases hB : mlkemV5KyberEnc_l1.blocks[216]? with
    | none => simp [hB] at hS
    | some blk =>
        simp only [hB] at hS
        cases hT : blk.term with
        | condBr _ _ _ _ _ =>
            simp only [hT, Option.map_eq_some_iff] at hS
            rcases hS with ⟨⟨_, _⟩, hOps, hE⟩
            injection hE with _ h1; injection h1 with _ h2; injection h2 with _ h3
            injection h3 with _ h4; injection h4 with _ hSb; subst hSb
            exact stepOpsRFast_preserves_bases hOps hBase16
        | _ => simp [hT] at hS
  have hBase18 : ∀ k sb, b18[k]? = some sb → sb.base = bases k := by
    have hS := h17; unfold stepBlockCondBrR at hS
    cases hB : mlkemV5KyberEnc_l1.blocks[217]? with
    | none => simp [hB] at hS
    | some blk =>
        simp only [hB] at hS
        cases hT : blk.term with
        | condBr _ _ _ _ _ =>
            simp only [hT, Option.map_eq_some_iff] at hS
            rcases hS with ⟨⟨_, _⟩, hOps, hE⟩
            injection hE with _ h1; injection h1 with _ h2; injection h2 with _ h3
            injection h3 with _ h4; injection h4 with _ hSb; subst hSb
            exact stepOpsRFast_preserves_bases hOps hBase17
        | _ => simp [hT] at hS
  have hBase19 : ∀ k sb, b19[k]? = some sb → sb.base = bases k := by
    have hS := h18; unfold stepBlockCondBrR at hS
    cases hB : mlkemV5KyberEnc_l1.blocks[218]? with
    | none => simp [hB] at hS
    | some blk =>
        simp only [hB] at hS
        cases hT : blk.term with
        | condBr _ _ _ _ _ =>
            simp only [hT, Option.map_eq_some_iff] at hS
            rcases hS with ⟨⟨_, _⟩, hOps, hE⟩
            injection hE with _ h1; injection h1 with _ h2; injection h2 with _ h3
            injection h3 with _ h4; injection h4 with _ hSb; subst hSb
            exact stepOpsRFast_preserves_bases hOps hBase18
        | _ => simp [hT] at hS
  have hBase19a : ∀ k sb, bm1[k]? = some sb → sb.base = bases k :=
    stepOpsRFast_preserves_bases h19a hBase19
  have hEb15 : eb15 = 216 := by
    have hS := h15'; unfold stepBlockCondBrR at hS
    have hB : mlkemV5KyberEnc_l1.blocks[215]? = some (getKencBlk 215) := rfl
    have hT : (getKencBlk 215).term = .condBr 2 305 [] 216
      [39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 8, 12] := rfl
    simp only [hB, hT, Option.map_eq_some_iff] at hS
    rcases hS with ⟨⟨_, _⟩, _, hE⟩
    injection hE with _ h1; injection h1 with _ h2; injection h2 with _ h3; injection h3 with h4 _; exact h4.symm
  have hEb16 : eb16 = 217 := by
    have hS := h16; unfold stepBlockCondBrR at hS
    have hB : mlkemV5KyberEnc_l1.blocks[216]? = some (getKencBlk 216) := rfl
    have hT : (getKencBlk 216).term = .condBr 2 306 [] 217
      [40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 8, 12] := rfl
    simp only [hB, hT, Option.map_eq_some_iff] at hS
    rcases hS with ⟨⟨_, _⟩, _, hE⟩
    injection hE with _ h1; injection h1 with _ h2; injection h2 with _ h3; injection h3 with h4 _; exact h4.symm
  have hEb17 : eb17 = 218 := by
    have hS := h17; unfold stepBlockCondBrR at hS
    have hB : mlkemV5KyberEnc_l1.blocks[217]? = some (getKencBlk 217) := rfl
    have hT : (getKencBlk 217).term = .condBr 2 307 [] 218
      [41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 8, 12] := rfl
    simp only [hB, hT, Option.map_eq_some_iff] at hS
    rcases hS with ⟨⟨_, _⟩, _, hE⟩
    injection hE with _ h1; injection h1 with _ h2; injection h2 with _ h3; injection h3 with h4 _; exact h4.symm
  have hEb18 : eb18 = 219 := by
    have hS := h18; unfold stepBlockCondBrR at hS
    have hB : mlkemV5KyberEnc_l1.blocks[218]? = some (getKencBlk 218) := rfl
    have hT : (getKencBlk 218).term = .condBr 2 308 [] 219
      [42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 10, 19, 18, 17, 16, 15, 14, 8, 13, 12] := rfl
    simp only [hB, hT, Option.map_eq_some_iff] at hS
    rcases hS with ⟨⟨_, _⟩, _, hE⟩
    injection hE with _ h1; injection h1 with _ h2; injection h2 with _ h3; injection h3 with h4 _; exact h4.symm
  subst hEb15; subst hEb16; subst hEb17; subst hEb18
  refine bufReaches_of_stepBlockCondBrR (rawIdx := 99) (cond := false) hBases0 hSym hRaw hReg h15'
    (by rw [hc15]; simp only [SymVal.eval, hD0, hZNe z0 hz0]) hMatch0 fun m1 hM1 => ?_
  simp only [Bool.false_eq_true, ite_false]
  refine bufReaches_of_stepBlockCondBrR (rawIdx := 99) (cond := false) hBase16 hSym hRaw hReg h16
    (by rw [hc16]; simp only [SymVal.eval, hD2, hZNe z2 hz2]) hM1 fun m2 hM2 => ?_
  simp only [Bool.false_eq_true, ite_false]
  refine bufReaches_of_stepBlockCondBrR (rawIdx := 99) (cond := false) hBase17 hSym hRaw hReg h17
    (by rw [hc17]; simp only [SymVal.eval, hD1, hZNe z1 hz1]) hM2 fun m3 hM3 => ?_
  simp only [Bool.false_eq_true, ite_false]
  refine bufReaches_of_stepBlockCondBrR (rawIdx := 99) (cond := false) hBase18 hSym hRaw hReg h18
    (by rw [hc18]; simp only [SymVal.eval, hD3, hZNe z3 hz3]) hM3 fun m4 hM4 => ?_
  simp only [Bool.false_eq_true, ite_false]
  have hBlk219 : mlkemV5KyberEnc_l1.blocks[219]? = some blk219 := rfl
  refine bufReaches_step_blk hBlk219 ?_
  rw [← List.map_reverse]
  have hOps219 : blk219.ops.map PromotedOp.orig =
      .orig (.pure (.bin .add .w64) [28, 15]) ::
      .orig (.pure (.bin .add .w64) [6, 16]) ::
      .orig (.pure (.bin .add .w64) [7, 17]) ::
      (((blk219.ops.drop 3).take 45).map PromotedOp.orig ++
        (.orig (.pure (.bin .add .w64) [54, 63]) ::
          ((blk219.ops.drop 49).map PromotedOp.orig ++ []))) := by
    have hSp : blk219.ops =
        .pure (.bin .add .w64) [28, 15] ::
        .pure (.bin .add .w64) [6, 16] ::
        .pure (.bin .add .w64) [7, 17] ::
        (((blk219.ops.drop 3).take 45) ++
          (.pure (.bin .add .w64) [54, 63] :: blk219.ops.drop 49)) := rfl
    conv_lhs => rw [hSp]
    simp only [List.map_cons, List.map_append, List.append_nil]
  rw [hOps219]
  have hAddA : ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * j) + BitVec.ofNat 64 (32 * c) = bases 0 := by
    simp only [bases, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hAddR : ab 0 + BitVec.ofNat 64 (24768 + 512 * j) + BitVec.ofNat 64 (32 * c) = bases 1 := by
    simp only [bases, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hAddS : ab 0 + 12880#64 + BitVec.ofNat 64 (32 * c) = bases 2 := by
    simp only [bases, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hCons : ∀ (x : SymVal) (xs : List SymVal) (n : Nat),
      symEnvGet (x :: xs) (n + 1) = symEnvGet xs n := fun _ _ _ => rfl
  refine bufFuncMReaches_pure_sym (sv := .ptr 0 0) (by
    simp only [List.map_cons, List.map_nil, hp3, hoff1, SymVal.eval, evalCorePureOp, evalBinOp,
      argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int, hAddA]) ?_
  refine bufFuncMReaches_pure_sym (sv := .ptr 1 0) (by
    simp only [List.map_cons, List.map_nil, hCons, hp26, hoff1,
      SymVal.eval, evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ,
      Val.asInt_int, hAddR]) ?_
  refine bufFuncMReaches_pure_sym (sv := .ptr 1 0) (by
    simp only [List.map_cons, List.map_nil, hCons, hp26, hoff1,
      SymVal.eval, evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ,
      Val.asInt_int, hAddR]) ?_
  refine bufFuncMReaches_of_stepOpsRFast (rawIdx := 99) hBase19 hSym hRaw hReg h19a hM4 fun m5 hM5 => ?_
  refine bufFuncMReaches_pure_sym (sv := .ptr 2 0) (by
    simp only [List.map_cons, List.map_nil, hp25, hoff2, SymVal.eval, evalCorePureOp, evalBinOp,
      argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int, hAddS]) ?_
  refine bufFuncMReaches_of_stepOpsRFast (rawIdx := 99) hBase19a hSym hRaw hReg h19b hM5 fun m6 hM6 => ?_
  have hTerm219 : blk219.term = .condBr 0
      215 [121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 38,
           104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 90]
      220 [121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 104,
           103, 77, 78, 102, 101, 100, 98, 97, 96, 90] := rfl
  rw [hTerm219]
  have hAdd32 : BitVec.ofNat 64 (32 * c) + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) := by
    have hEqNat : 32 * c + 32 = 32 * (c + 1) := by omega
    rw [← hEqNat, BitVec.ofNat_add]
  have hCondVal : (!(BitVec.ofNat 64 (32 * c) + 32#64 - 512#64 == 0#64)) = decide (c + 1 < 16) := by
    rw [hAdd32]
    by_cases hlt : c + 1 < 16
    · simp only [hlt, decide_true, Bool.not_eq_true', beq_eq_false_iff_ne]
      intro hSub
      have hEq : BitVec.ofNat 64 (32 * (c + 1)) = 512#64 := by
        have h := congrArg (· + 512#64) hSub
        simpa [BitVec.sub_add_cancel] using h
      have hNat := congrArg BitVec.toNat hEq
      simp only [BitVec.toNat_ofNat] at hNat
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by decide)] at hNat; omega
    · have hc15 : c = 15 := by omega
      subst hc15; decide
  refine bufFuncMReaches_condBr_sym (cond := decide (c + 1 < 16))
    (by rw [hc19]; dsimp only [SymVal.eval]; exact congrArg Val.bool hCondVal) ?_
  -- Extract final buffer match from hM6 using hBm2
  rw [hBm2] at hM6
  rcases symBufsMatch_cons_elim hM6 with ⟨cA, mR1, rfl, hMA, hMR1⟩
  rcases symBufsMatch_cons_elim hMR1 with ⟨cR, mR2, rfl, hMR, hMR2⟩
  rcases symBufsMatch_cons_elim hMR2 with ⟨cS, mR3, rfl, hMS, hMR3⟩
  rcases symBufsMatch_cons_elim hMR3 with ⟨cZ, mR4, rfl, hMZ, hMR4⟩
  have hNil := symBufsMatch_nil_elim hMR4; subst hNil
  rcases hMA with ⟨a32', rfl, _, _, hConstA, _, _, _⟩
  rcases hMR with ⟨r32', rfl, _, _, hConstR, _, _, _⟩
  rcases hMS with ⟨s32', rfl, hLenS', _, _, hC16S, _, _⟩
  rcases hMZ with ⟨z8', rfl, _, _, hConstZ, _, _, _⟩
  have haEq : a32' = a32 := hConstA a32 rfl; subst a32'
  have hrEq : r32' = r32 := hConstR r32 rfl; subst r32'
  have hzEq : z8' = z8 := hConstZ z8 rfl; subst z8'
  have hsEq : s32' = Val.encodeLE .w128 (.v128 outPair.1) ++ Val.encodeLE .w128 (.v128 outPair.2) := by
    have h0 := (hC16S 0 _ (by rfl)).2.2
    have h1 := (hC16S 16 _ (by rfl)).2.2
    dsimp only [hwNttMul219] at h0 h1
    have hPair : hwNttMul219 vA0 vA1 vR0 vR1 (AsmCore.word16OfBytesLE ((z8.drop 0).take 2) 0)
        (AsmCore.word16OfBytesLE ((z8.drop 2).take 2) 0)
        (AsmCore.word16OfBytesLE ((z8.drop 4).take 2) 0)
        (AsmCore.word16OfBytesLE ((z8.drop 6).take 2) 0) = outPair := by
      rw [hD0, hD1, hD2, hD3, hwNttMul219_eq]
    rw [List.drop_zero] at h0
    have hSplit : s32' = s32'.take 16 ++ s32'.drop 16 := (List.take_append_drop 16 s32').symm
    have hDropTake : (s32'.drop 16).take 16 = s32'.drop 16 :=
      List.take_of_length_le (by simp [hLenS'])
    rw [hDropTake] at h1
    rw [hSplit, h0, h1]
    simp only [← hPair, hwNttMul219]
  by_cases hlt : c + 1 < 16
  · simp only [hlt, decide_true, ite_true]
    refine BufReaches.done _ _ _ _ ⟨⟨s32', rfl, hsEq⟩, ?_⟩
    rw [htArgs]
    have hZNext : zetasPtr + BitVec.ofNat 64 (128 + 8 * c) + 14#64 =
        zetasPtr + BitVec.ofNat 64 (134 + 8 * (c + 1)) := by
      have hEqNat : 128 + 8 * c + 14 = 134 + 8 * (c + 1) := by omega
      have h14 : (14#64 : BitVec 64) = BitVec.ofNat 64 14 := rfl
      rw [BitVec.add_assoc, h14, ← BitVec.ofNat_add, hEqNat]
    simp only [kencB215Args, List.map_cons, List.map_nil, SymVal.eval, bases, hAdd32, hZNext]
  · simp only [hlt, decide_false, ite_false]
    refine BufReaches.done _ _ _ _ ⟨⟨s32', rfl, hsEq⟩, ?_⟩
    rw [heArgs]
    have h3329 : (3329#64).truncate 16 = 3329#16 := rfl
    have h62209 : (62209#64).truncate 16 = 62209#16 := rfl
    simp only [kencB220Args, List.map_cons, List.map_nil, SymVal.eval, bases, h3329, h62209]

private theorem take_replace_chunk {α : Type} {bs tgt chunk : List α} {k w : Nat}
    (hPre : bs.take (w * k) = tgt.take (w * k))
    (hChunk : chunk = (tgt.drop (w * k)).take w)
    (hLenPre : w * k ≤ bs.length) (hLenChunk : chunk.length = w) :
    (bs.take (w * k) ++ chunk ++ bs.drop (w * k + w)).take (w * (k + 1)) =
      tgt.take (w * (k + 1)) := by
  have hL1 : (bs.take (w * k)).length = w * k := List.length_take_of_le hLenPre
  have hMul : w * (k + 1) = w * k + w := Nat.mul_succ w k
  have hL2 : (bs.take (w * k) ++ chunk).length = w * k + w := by simp [hL1, hLenChunk]
  rw [hMul, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
    hPre, hChunk]
  exact (List.take_add (l := tgt) (i := w * k) (j := w)).symm

private theorem poly16ToBytes_drop_take32 (p : Poly16) {c : Nat} (hc : c < 16) :
    ((poly16ToBytes p).drop (32 * c)).take 32 =
      Val.encodeLE .w128 (.v128 (PolyVec128 p ⟨2 * c, by omega⟩)) ++
      Val.encodeLE .w128 (.v128 (PolyVec128 p ⟨2 * c + 1, by omega⟩)) := by
  have hLen := Encaps2Defs.poly16ToBytes_length p
  have h0 := poly16ToBytes_chunk16 p (2 * c) (by omega)
  have h1 := poly16ToBytes_chunk16 p (2 * c + 1) (by omega)
  have hMul0 : 16 * (2 * c) = 32 * c := by omega
  have hMul1 : 16 * (2 * c + 1) = 32 * c + 16 := by omega
  rw [hMul0] at h0; rw [hMul1] at h1
  have hSp : ((poly16ToBytes p).drop (32 * c)).take 32 =
      ((poly16ToBytes p).drop (32 * c)).take 16 ++
      (((poly16ToBytes p).drop (32 * c)).drop 16).take 16 := by
    simpa only [show (32 : Nat) = 16 + 16 from rfl] using List.take_add (l := (poly16ToBytes p).drop (32 * c)) (i := 16) (j := 16)
  rw [hSp, List.drop_drop, h0, h1]

private theorem b215_b219_loop
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetasPtr x29Val : BitVec 64} {dqZ : Dfrac} {i j : Nat}
    (hi : i < 4) (hj : j < 4)
    {aPoly rPoly : Poly16} {sBytes : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hAb : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hZva : zetasPtr.toNat + 256 ≤ 2 ^ 64)
    (hSLen : sBytes.length = 512)
    (hCont :
      (ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * j)) .full (poly16ToBytes aPoly) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 512 * j)) .full (poly16ToBytes rPoly) ∗
       ptsTo (ab 0 + 12880#64) .full (poly16ToBytes (neonPolyNttMul16 aPoly rPoly)) ∗
       ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost
          220 (kencB220Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i j) regs) :
    (ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * j)) .full (poly16ToBytes aPoly) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 512 * j)) .full (poly16ToBytes rPoly) ∗
     ptsTo (ab 0 + 12880#64) .full sBytes ∗
     ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost
        215 (kencB215Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i j 0) regs := by
  let tgt := poly16ToBytes (neonPolyNttMul16 aPoly rPoly)
  have hTgtLen : tgt.length = 512 := Encaps2Defs.poly16ToBytes_length _
  have hALen : (poly16ToBytes aPoly).length = 512 := Encaps2Defs.poly16ToBytes_length _
  have hRLen : (poly16ToBytes rPoly).length = 512 := Encaps2Defs.poly16ToBytes_length _
  have hZLen : lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.length = 256 := by decide
  have hVaA : (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * j)).toNat + 512 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have hVaR : (ab 0 + BitVec.ofNat 64 (24768 + 512 * j)).toNat + 512 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have hVaS : (ab 0 + 12880#64).toNat + 512 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : (12880 : Nat) % 2 ^ 64 = 12880 := by decide
    rw [this, Nat.mod_eq_of_lt (by omega)]; omega
  suffices hGen : ∀ (rem c : Nat) (sb : List (BitVec 8)),
      rem + c = 16 → 0 < rem → sb.length = 512 → sb.take (32 * c) = tgt.take (32 * c) →
      (ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * j)) .full (poly16ToBytes aPoly) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 512 * j)) .full (poly16ToBytes rPoly) ∗
       ptsTo (ab 0 + 12880#64) .full sb ∗
       ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost
          215 (kencB215Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i j c) regs by
    exact hGen 16 0 sBytes rfl (by omega) hSLen (by simp)
  intro rem
  induction rem with
  | zero => intro _ _ _ hPos; omega
  | succ rem' ih =>
    intro c sb hSum _ hSbLen hPre
    have hc : c < 16 := by omega
    have hZProps := zetaAtom_slice8_props hc
    let a32 := ((poly16ToBytes aPoly).drop (32 * c)).take 32
    let r32 := ((poly16ToBytes rPoly).drop (32 * c)).take 32
    let s32 := (sb.drop (32 * c)).take 32
    have hA32Len : a32.length = 32 := by simp [a32, hALen]; omega
    have hR32Len : r32.length = 32 := by simp [r32, hRLen]; omega
    have hS32Len : s32.length = 32 := by simp [s32, hSbLen]; omega
    have hA0 : (a32.drop 0).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 aPoly ⟨2 * c, by omega⟩)) := by
      have h := poly16ToBytes_drop_take32 aPoly hc
      have hL : (Val.encodeLE .w128 (.v128 (PolyVec128 aPoly ⟨2 * c, by omega⟩))).length = 16 := Val.encodeLE_length .w128 _
      rw [List.drop_zero]; change a32.take 16 = _
      rw [show a32 = _ from h, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hA1 : (a32.drop 16).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 aPoly ⟨2 * c + 1, by omega⟩)) := by
      have h := poly16ToBytes_drop_take32 aPoly hc
      have hL0 : (Val.encodeLE .w128 (.v128 (PolyVec128 aPoly ⟨2 * c, by omega⟩))).length = 16 := Val.encodeLE_length .w128 _
      have hL1 : (Val.encodeLE .w128 (.v128 (PolyVec128 aPoly ⟨2 * c + 1, by omega⟩))).length = 16 := Val.encodeLE_length .w128 _
      change (a32.drop 16).take 16 = _
      rw [show a32 = _ from h, List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
        List.nil_append, List.take_of_length_le (by omega)]
    have hR0 : (r32.drop 0).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 rPoly ⟨2 * c, by omega⟩)) := by
      have h := poly16ToBytes_drop_take32 rPoly hc
      have hL : (Val.encodeLE .w128 (.v128 (PolyVec128 rPoly ⟨2 * c, by omega⟩))).length = 16 := Val.encodeLE_length .w128 _
      rw [List.drop_zero]; change r32.take 16 = _
      rw [show r32 = _ from h, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hR1 : (r32.drop 16).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 rPoly ⟨2 * c + 1, by omega⟩)) := by
      have h := poly16ToBytes_drop_take32 rPoly hc
      have hL0 : (Val.encodeLE .w128 (.v128 (PolyVec128 rPoly ⟨2 * c, by omega⟩))).length = 16 := Val.encodeLE_length .w128 _
      have hL1 : (Val.encodeLE .w128 (.v128 (PolyVec128 rPoly ⟨2 * c + 1, by omega⟩))).length = 16 := Val.encodeLE_length .w128 _
      change (r32.drop 16).take 16 = _
      rw [show r32 = _ from h, List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
        List.nil_append, List.take_of_length_le (by omega)]
    have hIter := b215_b219_iter_buf (symAddr := envCtx.symAddr) (ab := ab) (tls := cfg.tlsBase)
      (zetasPtr := zetasPtr) (x29Val := x29Val)
      (ro38 := envCtx.symAddr 38) (ro39 := envCtx.symAddr 39) (dqZ := dqZ) (i := i) (j := j)
      hc hZProps.2.1 hZProps.2.2.1 hZProps.2.2.2.1 hZProps.2.2.2.2
      hA32Len hR32Len hS32Len hA0 hA1 hR0 hR1 (rs := regs)
    have hIterK := bufReaches_keptAllocaPlan (sz := 32992) hIter
    -- Focus the 4 slices
    have hFocA := ptsTo_focus_slice (base := ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * j))
      (dq := .full) (bs := poly16ToBytes aPoly) (32 * c) 32 (by omega) (by omega) (by omega)
    have hFocR := ptsTo_focus_slice (base := ab 0 + BitVec.ofNat 64 (24768 + 512 * j))
      (dq := .full) (bs := poly16ToBytes rPoly) (32 * c) 32 (by omega) (by omega) (by omega)
    have hFocS := ptsTo_focus_slice (base := ab 0 + 12880#64)
      (dq := .full) (bs := sb) (32 * c) 32 (by omega) (by omega) (by omega)
    have hFocZ := ptsTo_focus_slice (base := zetasPtr)
      (dq := dqZ) (bs := lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes)
      (128 + 8 * c) 8 (by omega) (by omega) (by omega)
    have hAddrA : ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * j) + BitVec.ofNat 64 (32 * c) =
        ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * j + 32 * c) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hAddrR : ab 0 + BitVec.ofNat 64 (24768 + 512 * j) + BitVec.ofNat 64 (32 * c) =
        ab 0 + BitVec.ofNat 64 (24768 + 512 * j + 32 * c) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hAddrS : ab 0 + 12880#64 + BitVec.ofNat 64 (32 * c) =
        ab 0 + BitVec.ofNat 64 (12880 + 32 * c) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    let Frest : SepProp :=
      ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * j)) .full ((poly16ToBytes aPoly).take (32 * c)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * j) + BitVec.ofNat 64 (32 * c + 32)) .full ((poly16ToBytes aPoly).drop (32 * c + 32)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 512 * j)) .full ((poly16ToBytes rPoly).take (32 * c)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 512 * j) + BitVec.ofNat 64 (32 * c + 32)) .full ((poly16ToBytes rPoly).drop (32 * c + 32)) ∗
      ptsTo (ab 0 + 12880#64) .full (sb.take (32 * c)) ∗
      ptsTo (ab 0 + 12880#64 + BitVec.ofNat 64 (32 * c + 32)) .full (sb.drop (32 * c + 32)) ∗
      ptsTo zetasPtr dqZ (lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.take (128 + 8 * c)) ∗
      ptsTo (zetasPtr + BitVec.ofNat 64 (128 + 8 * c + 8)) dqZ (lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.drop (128 + 8 * c + 8)) ∗ F
    have hSplitPre :
        (ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * j)) .full (poly16ToBytes aPoly) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 512 * j)) .full (poly16ToBytes rPoly) ∗
         ptsTo (ab 0 + 12880#64) .full sb ∗
         ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗ F) ⊢
        (interpBufMem arm64V4Arch.logic
          [ .init (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * j + 32 * c)) .full a32,
            .init (ab 0 + BitVec.ofNat 64 (24768 + 512 * j + 32 * c)) .full r32,
            .init (ab 0 + BitVec.ofNat 64 (12880 + 32 * c)) .full s32,
            .init (zetasPtr + BitVec.ofNat 64 (128 + 8 * c)) dqZ (zeta8At c) ] ∗ Frest) := by
      rw [hFocA, hFocR, hFocS, hFocZ, hAddrA, hAddrR, hAddrS, hZProps.1]
      simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp, Frest]
      sep_perm
    refine Entails.trans hSplitPre ?_
    refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_kyberEnc hIterK ?_
      (fun _ _ _ h => by rcases h with ⟨_, h⟩; split at h <;> cases h)
    intro nb nvs nrs m' ⟨⟨s32', hm', hs32'⟩, hOut⟩
    subst hm'
    have hPairEq := nttMulChunkVecs_eq_polyVec128 aPoly rPoly c hc
    have hs32'_tgt : s32' = (tgt.drop (32 * c)).take 32 := by
      rw [hs32', hPairEq]
      exact (poly16ToBytes_drop_take32 (neonPolyNttMul16 aPoly rPoly) hc).symm
    let sb' := sb.take (32 * c) ++ s32' ++ sb.drop (32 * c + 32)
    have hS32'Len : s32'.length = 32 := by rw [hs32'_tgt]; simp [hTgtLen]; omega
    have hSb'Len : sb'.length = 512 := by simp [sb', hS32'Len, hSbLen]; omega
    have hPre' : sb'.take (32 * (c + 1)) = tgt.take (32 * (c + 1)) :=
      take_replace_chunk hPre hs32'_tgt (by omega) hS32'Len
    have hRejoin :
        (interpBufMem arm64V4Arch.logic
          [ .init (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * j + 32 * c)) .full a32,
            .init (ab 0 + BitVec.ofNat 64 (24768 + 512 * j + 32 * c)) .full r32,
            .init (ab 0 + BitVec.ofNat 64 (12880 + 32 * c)) .full s32',
            .init (zetasPtr + BitVec.ofNat 64 (128 + 8 * c)) dqZ (zeta8At c) ] ∗ Frest) ⊢
        (ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * j)) .full (poly16ToBytes aPoly) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 512 * j)) .full (poly16ToBytes rPoly) ∗
         ptsTo (ab 0 + 12880#64) .full sb' ∗
         ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗ F) := by
      have hUnS := ptsTo_unfocus_slice (base := ab 0 + 12880#64) (dq := .full)
        (pre := sb.take (32 * c)) (mid := s32') (suf := sb.drop (32 * c + 32))
        (by simp [hSbLen, hS32'Len]; omega)
      have hLpreS : (sb.take (32 * c)).length = 32 * c := List.length_take_of_le (by omega)
      rw [hLpreS, hS32'Len] at hUnS
      rw [hFocA, hFocR, hFocZ, ← hUnS, hAddrA, hAddrR, hAddrS, hZProps.1]
      simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp, Frest]
      sep_perm
    refine Entails.trans hRejoin ?_
    by_cases hlt : c + 1 < 16
    · simp only [hlt, ite_true] at hOut
      injection hOut with hNb hNvs hNrs; subst hNb; subst hNvs; subst hNrs
      exact ih (c + 1) sb' (by omega) (by omega) hSb'Len hPre'
    · simp only [hlt, ite_false] at hOut
      injection hOut with hNb hNvs hNrs; subst hNb; subst hNvs; subst hNrs
      have hc15 : c = 15 := by omega
      have hEqTgt : sb' = tgt := by
        have h := hPre'
        rw [hc15] at h
        have h1 : sb'.take (32 * 16) = sb' := List.take_of_length_le (by omega)
        have h2 : tgt.take (32 * 16) = tgt := List.take_of_length_le (by omega)
        rwa [h1, h2] at h
      rw [hEqTgt]
      exact hCont

private def kencB222Args (ab0 zetasPtr x29Val ro38 ro39 : BitVec 64) (i : Nat) : List Val :=
  [ .int .w64 (ro38 &&& 18446744073709547520#64),
    .int .w64 20159#64,
    .int .w64 (ro39 &&& 18446744073709547520#64),
    .int .w64 (ab0 + BitVec.ofNat 64 (28912 + 512 * i)),
    .int .w64 (ab0 + BitVec.ofNat 64 (26832 + 512 * i)),
    .int .w64 (ab0 + 10800#64),
    .int .w64 zetasPtr,
    .int .w64 (ab0 + 28896#64),
    .int .w64 1441#64,
    .int .w64 55457#64,
    .int .w64 (ab0 + BitVec.ofNat 64 (28896 + 512 * i)),
    .int .w64 x29Val,
    .v128 0#128,
    .int .w64 (ab0 + BitVec.ofNat 64 (2608 + 2048 * i)),
    .v128 kencV11,
    .v128 kencV23,
    .v128 (dup8x16 3329#16),
    .v128 (dup8x16 62209#16),
    .int .w64 (BitVec.ofNat 64 (512 * i + 16)),
    .int .w64 (BitVec.ofNat 64 (i + 1)),
    .int .w64 (ab0 + 24768#64),
    .int .w64 3329#64,
    .int .w64 62209#64,
    .int .w64 (ab0 + 12880#64),
    .int .w64 (zetasPtr + 134#64) ]

private theorem step214_eq
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p14 p16 p17 p18 p19 p21 p22 p23 : SymVal)
    (jOff rBase z134 baseS : BitVec 64) :
    let sbS : SymBuf := { base := baseS, len := 512 }
    let sargs214 : List SymVal :=
      [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, .val (.v128 0#128), p14,
       .val (.int .w64 jOff), p16, p17, p18, p19, .val (.int .w64 rBase), p21, p22, p23,
       .val (.int .w64 z134)]
    stepBlockBrR mlkemV5KyberEnc_l1 (fun _ => none) 99 [(12880, 512, 0)] 214 sargs214 [sbS] =
      some (215,
        [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, .val (.v128 0#128), p14,
         .val (.int .w64 (jOff + 512#64)), .val (.int .w64 0#64),
         p16, p17, p18, p19, .val (.int .w64 rBase), .val (.int .w64 (0#64 ||| z134)),
         p21, p22, p23, .val (.int .w64 (rBase + jOff)), .val (.int .w64 z134)],
        [{ sbS with cache16 := (List.range 32).map fun k => (16 * k, 0#128) }]) := by
  rfl

private def step220To221 (sargs220 : List SymVal) (sbufs0 : List SymBuf) :
    Option (SymVal × List SymVal × List SymVal × List SymBuf) :=
  (stepBlockBrR mlkemV5KyberEnc_l1 (fun _ => none) 99 [(12880, 512, 1)] 220 sargs220 sbufs0).bind
    fun (_, a221, b221) =>
  (stepBlockCondBrR mlkemV5KyberEnc_l1 (fun _ => none) 99 [(12880, 512, 1)] 221 a221 b221).map
    fun (c221, _, ta221, _, ea221, bEnd) => (c221, ta221, ea221, bEnd)

private theorem step220To221_eq
    (p0 p1 p2 p4 p5 p6 p7 p8 p9 p10 p12 p13 p14 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : SymVal)
    (aPtr jNext baseU baseS : BitVec 64)
    (cbU cbS : Option (List (BitVec 8))) (uFn sFn : Nat → BitVec 128) :
    let sbU : SymBuf := { base := baseU, len := 512, constBytes := cbU, chunk16 := some uFn }
    let sbS : SymBuf := { base := baseS, len := 512, constBytes := cbS, chunk16 := some sFn }
    let sargs220 : List SymVal :=
      [p0, p1, p2, .val (.int .w64 aPtr), p4, p5, p6, p7, p8, p9, p10, .ptr 0 0,
       p12, p13, p14, .val (.int .w64 jNext), p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26]
    step220To221 sargs220 [sbU, sbS] =
      some (
        .val (.bool !((jNext - 2048#64) == 0#64)),
        [p0, p1, p2, .val (.int .w64 (aPtr + 512#64)), p4, p5, p6, p7, p8, p9, p10, .ptr 0 0,
         p12, p13, p14, .val (.int .w64 jNext), p16, p17, p20, p21, p22, p23, p24, p25, p26],
        [p0, p1, p2, p4, p5, p6, p7, p8, p9, p10, .ptr 0 0,
         p12, p13, p14, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26],
        [{ base := baseU, len := 512, constBytes := none, chunk16 := some uFn,
           cache16 := ((List.range 32).reverse.map fun k => (16 * k, simdAdd8h (sFn k) (uFn k))) },
         sbS]) := by
  rfl

private theorem poly16ToBytes_zero :
    poly16ToBytes (Array.replicate 256 0#16) = List.replicate 512 0#8 := by
  decide +kernel

private theorem polyAdd16_zero_left {p : Poly16} (hp : p.size = 256) :
    polyAdd16 (Array.replicate 256 0#16) p = p := by
  apply Array.ext
  · simp [polyAdd16, hp]
  · intro idx h1 h2
    simp [polyAdd16, Array.getD, h2]

private theorem b214_b221_loop
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetasPtr x29Val : BitVec 64} {dqZ : Dfrac} {i : Nat} (hi : i < 4)
    {a0 a1 a2 a3 r0 r1 r2 r3 : Poly16} {sBytes : List (BitVec 8)}
    {regs : RegEnv} {F : SepProp}
    (hAb : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hZva : zetasPtr.toNat + 256 ≤ 2 ^ 64)
    (hSLen : sBytes.length = 512)
    (hCont : ∀ sEnd : List (BitVec 8), sEnd.length = 512 →
      (ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i)) .full (poly16ToBytes a0) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512)) .full (poly16ToBytes a1) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 1024)) .full (poly16ToBytes a2) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 1536)) .full (poly16ToBytes a3) ∗
       ptsTo (ab 0 + 24768#64) .full (poly16ToBytes r0) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 512)) .full (poly16ToBytes r1) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 1024)) .full (poly16ToBytes r2) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 1536)) .full (poly16ToBytes r3) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full
         (poly16ToBytes (kyberEncDot4Poly a0 a1 a2 a3 r0 r1 r2 r3)) ∗
       ptsTo (ab 0 + 12880#64) .full sEnd ∗
       ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost
          222 (kencB222Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i) regs) :
    (ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i)) .full (poly16ToBytes a0) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512)) .full (poly16ToBytes a1) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 1024)) .full (poly16ToBytes a2) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 1536)) .full (poly16ToBytes a3) ∗
     ptsTo (ab 0 + 24768#64) .full (poly16ToBytes r0) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 512)) .full (poly16ToBytes r1) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 1024)) .full (poly16ToBytes r2) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 1536)) .full (poly16ToBytes r3) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full (List.replicate 512 0#8) ∗
     ptsTo (ab 0 + 12880#64) .full sBytes ∗
     ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost
        214 (kencB214Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i 0) regs := by
  -- Single j-step helper: b214 -> b215..b219 -> b220..b221 -> (b214 if j+1<4 else b222)
  have hStepJ : ∀ (j : Nat) (hj : j < 4) (aP rP uAcc : Poly16) (sCur : List (BitVec 8)) (Fj : SepProp),
      sCur.length = 512 →
      (∀ sNext : List (BitVec 8), sNext.length = 512 →
        (ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * j)) .full (poly16ToBytes aP) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 512 * j)) .full (poly16ToBytes rP) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full
           (poly16ToBytes (polyAdd16 uAcc (neonPolyNttMul16 aP rP))) ∗
         ptsTo (ab 0 + 12880#64) .full sNext ∗
         ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗ Fj) ⊢
          if j + 1 < 4 then
            arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost
              214 (kencB214Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i (j + 1)) regs
          else
            arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost
              222 (kencB222Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i) regs) →
      (ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * j)) .full (poly16ToBytes aP) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 512 * j)) .full (poly16ToBytes rP) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full (poly16ToBytes uAcc) ∗
       ptsTo (ab 0 + 12880#64) .full sCur ∗
       ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗ Fj) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost
          214 (kencB214Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i j) regs := by
    intro j hj aP rP uAcc sCur Fj hsCur hNextJ
    -- 1. Step b214 -> b215
    let bases14 : Nat → BitVec 64 := fun k => match k with | 0 => ab 0 + 12880#64 | _ => ab 0
    have hS14 := step214_eq
      (.val (.int .w64 (envCtx.symAddr 38 &&& 18446744073709547520#64)))
      (.val (.int .w64 20159#64))
      (.val (.int .w64 (envCtx.symAddr 39 &&& 18446744073709547520#64)))
      (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * j))))
      (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (28912 + 512 * i))))
      (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (26832 + 512 * i))))
      (.val (.int .w64 (ab 0 + 10800#64)))
      (.val (.int .w64 zetasPtr))
      (.val (.int .w64 (ab 0 + 28896#64)))
      (.val (.int .w64 1441#64))
      (.val (.int .w64 55457#64))
      (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 512 * i))))
      (.val (.int .w64 x29Val))
      (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i))))
      (.val (.v128 kencV11))
      (.val (.v128 kencV23))
      (.val (.int .w64 (BitVec.ofNat 64 (512 * i + 16))))
      (.val (.int .w64 (BitVec.ofNat 64 (i + 1))))
      (.val (.int .w64 3329#64))
      (.val (.int .w64 62209#64))
      (.val (.int .w64 (ab 0 + 12880#64)))
      (BitVec.ofNat 64 (512 * j)) (ab 0 + 24768#64) (zetasPtr + 134#64) (ab 0 + 12880#64)
    have hR14 : BufReaches (promoteFn mlkemV5KyberEnc_l1 kyberEncPlan) envCtx.symAddr ab cfg.tlsBase
        (fun out m' =>
          (∃ sMid, m' = [.init (ab 0 + 12880#64) .full sMid] ∧ sMid.length = 512) ∧
          out = .jump 215 (kencB215Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i j 0) regs)
        214 (kencB214Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i j) regs
        [.init (ab 0 + 12880#64) .full sCur] arm64BufRawSem := by
      apply bufReaches_keptAllocaPlan
      refine bufReaches_of_stepBlockBrR (bases := bases14) (rawIdx := 99)
        (fun k sb hk => by match k with | 0 => simp at hk; subst hk; rfl | _ + 1 => simp at hk)
        (fun _ _ h => by cases h) rfl
        (fun st ln bi hm => by simp at hm; rcases hm with ⟨rfl, rfl, rfl⟩; rfl)
        hS14
        (symBufsMatch_cons (by have h := SymBuf.Matches.init_scratch (base := ab 0 + 12880#64) (bs := sCur) (by omega); simpa only [hsCur] using h) symBufsMatch_nil)
        fun m1 hM1 => ?_
      rcases symBufsMatch_cons_elim hM1 with ⟨cS, mR, rfl, hMS, hMR⟩
      have hNil := symBufsMatch_nil_elim hMR; subst hNil
      rcases hMS with ⟨sMid, rfl, hLenMid, _, _, _, _, _⟩
      refine BufReaches.done _ _ _ _ ⟨⟨sMid, rfl, hLenMid⟩, ?_⟩
      have hJAdd : BitVec.ofNat 64 (512 * j) + 512#64 = BitVec.ofNat 64 (512 * (j + 1)) := by
        have hN : 512 * j + 512 = 512 * (j + 1) := by omega
        rw [← hN, BitVec.ofNat_add]
      have hRAdd : ab 0 + 24768#64 + BitVec.ofNat 64 (512 * j) = ab 0 + BitVec.ofNat 64 (24768 + 512 * j) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have hOrZ : (0#64 : BitVec 64) ||| (zetasPtr + 134#64) = zetasPtr + 134#64 := by bv_solve
      simp only [kencB215Args, List.map_cons, List.map_nil, SymVal.eval, bases14,
        hJAdd, hRAdd, hOrZ, Nat.mul_zero, Nat.add_zero]
    have hPre14 :
        (ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * j)) .full (poly16ToBytes aP) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 512 * j)) .full (poly16ToBytes rP) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full (poly16ToBytes uAcc) ∗
         ptsTo (ab 0 + 12880#64) .full sCur ∗
         ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗ Fj) ⊢
        (interpBufMem arm64V4Arch.logic [.init (ab 0 + 12880#64) .full sCur] ∗
          (ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * j)) .full (poly16ToBytes aP) ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 512 * j)) .full (poly16ToBytes rP) ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full (poly16ToBytes uAcc) ∗
           ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗ Fj)) := by
      simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; sep_perm
    refine Entails.trans hPre14 ?_
    refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_kyberEnc hR14 ?_
      (fun _ _ _ h => by rcases h with ⟨_, h⟩; cases h)
    intro nb nvs nrs m1 ⟨⟨sMid, hm1, hLenMid⟩, hOut14⟩
    subst hm1; injection hOut14 with hNb hNvs hNrs; subst hNb; subst hNvs; subst hNrs
    -- 2. Run b215..b219 loop
    have hPre15 :
        (interpBufMem arm64V4Arch.logic [.init (ab 0 + 12880#64) .full sMid] ∗
          (ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * j)) .full (poly16ToBytes aP) ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 512 * j)) .full (poly16ToBytes rP) ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full (poly16ToBytes uAcc) ∗
           ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗ Fj)) ⊢
        (ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * j)) .full (poly16ToBytes aP) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 512 * j)) .full (poly16ToBytes rP) ∗
         ptsTo (ab 0 + 12880#64) .full sMid ∗
         ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
         (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full (poly16ToBytes uAcc) ∗ Fj)) := by
      simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; sep_perm
    refine Entails.trans hPre15 ?_
    refine b215_b219_loop hi hj hAb hZva hLenMid ?_
    -- 3. Step b220..b221 -> (b214 | b222)
    let prodP := neonPolyNttMul16 aP rP
    let uFn : Nat → BitVec 128 := fun k => if hk : k < 32 then PolyVec128 uAcc ⟨k, hk⟩ else 0#128
    let sFn : Nat → BitVec 128 := fun k => if hk : k < 32 then PolyVec128 prodP ⟨k, hk⟩ else 0#128
    let bases20 : Nat → BitVec 64 := fun k =>
      match k with
      | 0 => ab 0 + BitVec.ofNat 64 (28896 + 512 * i)
      | 1 => ab 0 + 12880#64
      | _ => ab 0
    have hS20 := step220To221_eq
      (.val (.int .w64 (envCtx.symAddr 38 &&& 18446744073709547520#64)))
      (.val (.int .w64 20159#64))
      (.val (.int .w64 (envCtx.symAddr 39 &&& 18446744073709547520#64)))
      (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (28912 + 512 * i))))
      (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (26832 + 512 * i))))
      (.val (.int .w64 (ab 0 + 10800#64)))
      (.val (.int .w64 zetasPtr))
      (.val (.int .w64 (ab 0 + 28896#64)))
      (.val (.int .w64 1441#64))
      (.val (.int .w64 55457#64))
      (.val (.int .w64 x29Val))
      (.val (.v128 0#128))
      (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i))))
      (.val (.v128 kencV11))
      (.val (.v128 kencV23))
      (.val (.v128 (dup8x16 3329#16)))
      (.val (.v128 (dup8x16 62209#16)))
      (.val (.int .w64 (BitVec.ofNat 64 (512 * i + 16))))
      (.val (.int .w64 (BitVec.ofNat 64 (i + 1))))
      (.val (.int .w64 (ab 0 + 24768#64)))
      (.val (.int .w64 3329#64))
      (.val (.int .w64 62209#64))
      (.val (.int .w64 (ab 0 + 12880#64)))
      (.val (.int .w64 (zetasPtr + 134#64)))
      (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * j))
      (BitVec.ofNat 64 (512 * (j + 1))) (bases20 0) (bases20 1)
      (some (poly16ToBytes uAcc)) (some (poly16ToBytes prodP)) uFn sFn
    have hR20 : BufReaches (promoteFn mlkemV5KyberEnc_l1 kyberEncPlan) envCtx.symAddr ab cfg.tlsBase
        (fun out m' =>
          m' = [.init (bases20 0) .full (poly16ToBytes (polyAdd16 uAcc prodP)),
                .init (bases20 1) .full (poly16ToBytes prodP)] ∧
          out = if j + 1 < 4 then
                  .jump 214 (kencB214Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i (j + 1)) nrs
                else
                  .jump 222 (kencB222Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i) nrs)
        220 (kencB220Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i j) nrs
        [.init (bases20 0) .full (poly16ToBytes uAcc), .init (bases20 1) .full (poly16ToBytes prodP)]
        arm64BufRawSem := by
      apply bufReaches_keptAllocaPlan
      dsimp only [step220To221] at hS20
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hS20
      rcases hS20 with ⟨⟨nb20, a21, b21⟩, h20, ⟨⟨c21, tb21, ta21, eb21, ea21, bEnd⟩, h21, hEq21⟩⟩
      dsimp only at h20 h21 hEq21
      injection hEq21 with hc21 hR1; injection hR1 with hta21 hR2; injection hR2 with hea21 hbEnd
      have hNb20 : nb20 = 221 := by
        have hS := h20; unfold stepBlockBrR at hS
        have hB : mlkemV5KyberEnc_l1.blocks[220]? = some (getKencBlk 220) := rfl
        have hT : (getKencBlk 220).term = .br 221 [197, 196, 195, 154, 193, 192, 191, 190, 189, 188,
          187, 186, 185, 184, 183, 0, 182, 181, 105, 102, 148, 136, 180, 1, 179, 178, 162, 177, 176,
          175, 174, 173, 172, 171] := rfl
        simp only [hB, hT, Option.map_eq_some_iff] at hS
        rcases hS with ⟨⟨_, _⟩, _, hE⟩; injection hE with h1 _; exact h1.symm
      have hTb21 : tb21 = 214 ∧ eb21 = 222 := by
        have hS := h21; unfold stepBlockCondBrR at hS
        have hB : mlkemV5KyberEnc_l1.blocks[221]? = some (getKencBlk 221) := rfl
        have hT : (getKencBlk 221).term = .condBr 0
          214 [124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 108, 107,
               102, 97, 96, 95, 94, 93, 92, 91]
          222 [124, 123, 122, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 107, 102, 100,
               99, 97, 96, 95, 94, 93, 92, 91] := rfl
        simp only [hB, hT, Option.map_eq_some_iff] at hS
        rcases hS with ⟨⟨_, _⟩, _, hE⟩
        injection hE with _ h1; injection h1 with hTb h2; injection h2 with _ h3
        injection h3 with hEb _; exact ⟨hTb.symm, hEb.symm⟩
      subst hNb20; rcases hTb21 with ⟨rfl, rfl⟩
      have hBases20 : ∀ k sb, ([{ base := bases20 0, len := 512, constBytes := some (poly16ToBytes uAcc), chunk16 := some uFn },
          { base := bases20 1, len := 512, constBytes := some (poly16ToBytes prodP), chunk16 := some sFn }] : List SymBuf)[k]? = some sb → sb.base = bases20 k := by
        intro k sb hk
        match k with
        | 0 => simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk; rfl
        | 1 => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk; rfl
        | _ + 2 => simp at hk
      have hBases21 : ∀ k sb, b21[k]? = some sb → sb.base = bases20 k := by
        have hS := h20; unfold stepBlockBrR at hS
        cases hB : mlkemV5KyberEnc_l1.blocks[220]? with
        | none => simp [hB] at hS
        | some blk =>
            simp only [hB] at hS
            cases hT : blk.term with
            | br _ _ =>
                simp only [hT, Option.map_eq_some_iff] at hS
                rcases hS with ⟨⟨_, _⟩, hOps, hE⟩
                injection hE with _ h1; injection h1 with _ hSb; subst hSb
                exact stepOpsRFast_preserves_bases hOps hBases20
            | _ => simp [hT] at hS
      have hMatch20 : SymBufsMatch
          [{ base := bases20 0, len := 512, constBytes := some (poly16ToBytes uAcc), chunk16 := some uFn },
           { base := bases20 1, len := 512, constBytes := some (poly16ToBytes prodP), chunk16 := some sFn }]
          [.init (bases20 0) .full (poly16ToBytes uAcc), .init (bases20 1) .full (poly16ToBytes prodP)] := by
        refine symBufsMatch_cons ?_ (symBufsMatch_cons ?_ symBufsMatch_nil)
        · have hM := SymBuf.Matches.init_chunk16 (base := bases20 0) (dq := .full)
            (bs := poly16ToBytes uAcc) (f := uFn)
            (by rw [Encaps2Defs.poly16ToBytes_length]; omega)
            (fun k hk => by
              rw [Encaps2Defs.poly16ToBytes_length] at hk
              have hk' : k < 32 := by omega
              simp only [uFn, hk', dite_true]; exact poly16ToBytes_chunk16 uAcc k hk')
          simpa only [Encaps2Defs.poly16ToBytes_length] using hM
        · have hM := SymBuf.Matches.init_chunk16 (base := bases20 1) (dq := .full)
            (bs := poly16ToBytes prodP) (f := sFn)
            (by rw [Encaps2Defs.poly16ToBytes_length]; omega)
            (fun k hk => by
              rw [Encaps2Defs.poly16ToBytes_length] at hk
              have hk' : k < 32 := by omega
              simp only [sFn, hk', dite_true]; exact poly16ToBytes_chunk16 prodP k hk')
          simpa only [Encaps2Defs.poly16ToBytes_length] using hM
      refine bufReaches_of_stepBlockBrR (bases := bases20) (rawIdx := 99) hBases20
        (fun _ _ h => by cases h) rfl
        (fun st ln bi hm => by simp at hm; rcases hm with ⟨rfl, rfl, rfl⟩; rfl)
        h20 hMatch20 fun m21 hM21 => ?_
      have hCondJ : (!(BitVec.ofNat 64 (512 * (j + 1)) - 2048#64 == 0#64)) = decide (j + 1 < 4) := by
        match j with
        | 0 | 1 | 2 | 3 => decide
        | _ + 4 => omega
      refine bufReaches_of_stepBlockCondBrR (bases := bases20) (rawIdx := 99) (cond := decide (j + 1 < 4))
        hBases21 (fun _ _ h => by cases h) rfl
        (fun st ln bi hm => by simp at hm; rcases hm with ⟨rfl, rfl, rfl⟩; rfl)
        h21 (by rw [hc21]; dsimp only [SymVal.eval]; exact congrArg Val.bool hCondJ) hM21 fun mEnd hMEnd => ?_
      rw [hbEnd] at hMEnd
      rcases symBufsMatch_cons_elim hMEnd with ⟨cU, mR1, rfl, hMU, hMR1⟩
      rcases symBufsMatch_cons_elim hMR1 with ⟨cS, mR2, rfl, hMS, hMR2⟩
      have hNil := symBufsMatch_nil_elim hMR2; subst hNil
      rcases hMU with ⟨uEnd, rfl, hLenU, _, _, hC16U, _, _⟩
      rcases hMS with ⟨sEnd, rfl, _, _, hConstS, _, _, _⟩
      have hsEndEq : sEnd = poly16ToBytes prodP := hConstS _ rfl; subst sEnd
      have huEndEq : uEnd = poly16ToBytes (polyAdd16 uAcc prodP) := by
        apply bytes512_eq_poly16ToBytes_of_chunk16 hLenU
        intro k hk
        have hLk : lookupNat ((List.range 32).reverse.map fun k => (16 * k, simdAdd8h (sFn k) (uFn k))) (16 * k) =
            some (simdAdd8h (sFn k) (uFn k)) := by
          match k with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
          | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => rfl
          | _ + 32 => omega
        have hEqK := (hC16U (16 * k) _ hLk).2.2
        rw [hEqK]
        simp only [sFn, uFn, hk, dite_true, Decaps768CpaDecPure.simdAdd8h_comm_polyVec128]
      subst uEnd
      by_cases hlt : j + 1 < 4
      · simp only [hlt, decide_true, ite_true]
        refine BufReaches.done _ _ _ _ ⟨rfl, ?_⟩
        rw [hta21]
        have hAAdd : ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * j) + 512#64 =
            ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * (j + 1)) := by
          have hN : 2608 + 2048 * i + 512 * j + 512 = 2608 + 2048 * i + 512 * (j + 1) := by omega
          have h512 : (512#64 : BitVec 64) = BitVec.ofNat 64 512 := rfl
          rw [BitVec.add_assoc, h512, ← BitVec.ofNat_add, hN]
        simp only [kencB214Args, List.map_cons, List.map_nil, SymVal.eval, bases20, hAAdd]
      · simp only [hlt, decide_false, ite_false]
        refine BufReaches.done _ _ _ _ ⟨rfl, ?_⟩
        rw [hea21]
        simp only [kencB222Args, List.map_cons, List.map_nil, SymVal.eval, bases20]
    have hPre20 :
        (ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * j)) .full (poly16ToBytes aP) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 512 * j)) .full (poly16ToBytes rP) ∗
         ptsTo (ab 0 + 12880#64) .full (poly16ToBytes prodP) ∗
         ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full (poly16ToBytes uAcc) ∗ Fj) ⊢
        (interpBufMem arm64V4Arch.logic
          [.init (bases20 0) .full (poly16ToBytes uAcc), .init (bases20 1) .full (poly16ToBytes prodP)] ∗
         (ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * j)) .full (poly16ToBytes aP) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 512 * j)) .full (poly16ToBytes rP) ∗
          ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗ Fj)) := by
      simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp, bases20]; sep_perm
    refine Entails.trans hPre20 ?_
    refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_kyberEnc hR20 ?_
      (fun _ _ _ h => by rcases h with ⟨_, h⟩; split at h <;> cases h)
    intro nb2 nvs2 nrs2 mEnd ⟨hmEnd, hOut20⟩
    subst hmEnd
    have hPost20 :
        (interpBufMem arm64V4Arch.logic
          [.init (bases20 0) .full (poly16ToBytes (polyAdd16 uAcc prodP)),
           .init (bases20 1) .full (poly16ToBytes prodP)] ∗
         (ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * j)) .full (poly16ToBytes aP) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 512 * j)) .full (poly16ToBytes rP) ∗
          ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗ Fj)) ⊢
        (ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * j)) .full (poly16ToBytes aP) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 512 * j)) .full (poly16ToBytes rP) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full (poly16ToBytes (polyAdd16 uAcc prodP)) ∗
         ptsTo (ab 0 + 12880#64) .full (poly16ToBytes prodP) ∗
         ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗ Fj) := by
      simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp, bases20]; sep_perm
    refine Entails.trans hPost20 ?_
    by_cases hlt : j + 1 < 4
    · simp only [hlt, ite_true] at hOut20
      cases hOut20
      simpa only [hlt, ite_true] using hNextJ (poly16ToBytes prodP) (Encaps2Defs.poly16ToBytes_length _)
    · simp only [hlt, ite_false] at hOut20
      cases hOut20
      simpa only [hlt, ite_false] using hNextJ (poly16ToBytes prodP) (Encaps2Defs.poly16ToBytes_length _)
  -- Chain j = 0, 1, 2, 3!
  have hZ0 : poly16ToBytes (Array.replicate 256 0#16) = List.replicate 512 0#8 := poly16ToBytes_zero
  rw [← hZ0]
  -- j = 0
  refine Entails.trans (Q :=
    ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * 0)) .full (poly16ToBytes a0) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 512 * 0)) .full (poly16ToBytes r0) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full (poly16ToBytes (Array.replicate 256 0#16)) ∗
    ptsTo (ab 0 + 12880#64) .full sBytes ∗
    ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
    (ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512)) .full (poly16ToBytes a1) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 1024)) .full (poly16ToBytes a2) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 1536)) .full (poly16ToBytes a3) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 512)) .full (poly16ToBytes r1) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 1024)) .full (poly16ToBytes r2) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 1536)) .full (poly16ToBytes r3) ∗ F))
    (by simp only [Nat.mul_zero, Nat.add_zero]; sep_perm) ?_
  refine hStepJ 0 (by omega) a0 r0 (Array.replicate 256 0#16) sBytes _ hSLen fun s1 hs1 => ?_
  simp only [show 0 + 1 < 4 by omega, ite_true, polyAdd16_zero_left (neonPolyNttMul16_size a0 r0)]
  -- j = 1
  refine Entails.trans (Q :=
    ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * 1)) .full (poly16ToBytes a1) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 512 * 1)) .full (poly16ToBytes r1) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full (poly16ToBytes (neonPolyNttMul16 a0 r0)) ∗
    ptsTo (ab 0 + 12880#64) .full s1 ∗
    ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
    (ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i)) .full (poly16ToBytes a0) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 1024)) .full (poly16ToBytes a2) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 1536)) .full (poly16ToBytes a3) ∗
     ptsTo (ab 0 + 24768#64) .full (poly16ToBytes r0) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 1024)) .full (poly16ToBytes r2) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 1536)) .full (poly16ToBytes r3) ∗ F))
    (by simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one]; sep_perm) ?_
  refine hStepJ 1 (by omega) a1 r1 (neonPolyNttMul16 a0 r0) s1 _ hs1 fun s2 hs2 => ?_
  simp only [show 1 + 1 < 4 by omega, ite_true]
  -- j = 2
  refine Entails.trans (Q :=
    ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * 2)) .full (poly16ToBytes a2) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 512 * 2)) .full (poly16ToBytes r2) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full
      (poly16ToBytes (polyAdd16 (neonPolyNttMul16 a0 r0) (neonPolyNttMul16 a1 r1))) ∗
    ptsTo (ab 0 + 12880#64) .full s2 ∗
    ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
    (ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i)) .full (poly16ToBytes a0) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512)) .full (poly16ToBytes a1) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 1536)) .full (poly16ToBytes a3) ∗
     ptsTo (ab 0 + 24768#64) .full (poly16ToBytes r0) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 512)) .full (poly16ToBytes r1) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 1536)) .full (poly16ToBytes r3) ∗ F))
    (by simp only [Nat.mul_one]; sep_perm) ?_
  refine hStepJ 2 (by omega) a2 r2 (polyAdd16 (neonPolyNttMul16 a0 r0) (neonPolyNttMul16 a1 r1)) s2 _ hs2 fun s3 hs3 => ?_
  simp only [show 2 + 1 < 4 by omega, ite_true]
  -- j = 3
  refine Entails.trans (Q :=
    ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512 * 3)) .full (poly16ToBytes a3) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 512 * 3)) .full (poly16ToBytes r3) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full
      (poly16ToBytes (polyAdd16 (polyAdd16 (neonPolyNttMul16 a0 r0) (neonPolyNttMul16 a1 r1))
        (neonPolyNttMul16 a2 r2))) ∗
    ptsTo (ab 0 + 12880#64) .full s3 ∗
    ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
    (ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i)) .full (poly16ToBytes a0) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512)) .full (poly16ToBytes a1) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 1024)) .full (poly16ToBytes a2) ∗
     ptsTo (ab 0 + 24768#64) .full (poly16ToBytes r0) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 512)) .full (poly16ToBytes r1) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 1024)) .full (poly16ToBytes r2) ∗ F))
    (by sep_perm) ?_
  refine hStepJ 3 (by omega) a3 r3 _ s3 _ hs3 fun s4 hs4 => ?_
  simp only [show ¬ (3 + 1 < 4) by omega, ite_false]
  refine Entails.trans ?_ (hCont s4 hs4)
  dsimp only [kyberEncDot4Poly]
  sep_perm

/-! ## 6. Part A InvNTT Layers 2 & 4 (`b222..b225 → b226`) -/

private theorem cst16_2720_eq_3f0 :
    cst16_off2720Atom.bytes = libcrux_ml_kem_cst16_off3f0Atom.bytes := by decide +kernel

private theorem cst16_2730_eq_400 :
    cst16_off2730Atom.bytes = libcrux_ml_kem_cst16_off400Atom.bytes := by decide +kernel

private theorem readSlice_eq_drop_take (bs : List (BitVec 8)) (off len : Nat) :
    AtomSep.Pure.readSlice bs off len = (bs.drop off).take len := rfl

private theorem simdZip1_2d_ntt768_eq (a b : BitVec 128) :
    simdZip1_2d a b = Ntt768SimdBase.simdZip1_2d a b := by
  unfold simdZip1_2d Ntt768SimdBase.simdZip1_2d pack2x64 lane64
  bv_solve

private theorem simdZip2_2d_ntt768_eq (a b : BitVec 128) :
    simdZip2_2d a b = Ntt768SimdBase.simdZip2_2d a b := by
  unfold simdZip2_2d Ntt768SimdBase.simdZip2_2d pack2x64 lane64
  bv_solve

private theorem bvInsertBits_64_64_or_self_eq_zip1_2d (a b : BitVec 128) :
    bvInsertBits 64 64 (a ||| a) b = Ntt768SimdBase.simdZip1_2d a b := by
  unfold bvInsertBits Ntt768SimdBase.simdZip1_2d pack2x64 lane64
  bv_solve

private def kencB223Args (ab0 zetasPtr x29Val ro38 ro39 : BitVec 64) (i c : Nat) : List Val :=
  [ .int .w64 (ro38 &&& 18446744073709547520#64),
    .int .w64 20159#64,
    .int .w64 (ro39 &&& 18446744073709547520#64),
    .int .w64 (ab0 + BitVec.ofNat 64 (28912 + 512 * i + 32 * c)),
    .int .w64 (ab0 + BitVec.ofNat 64 (28912 + 512 * i)),
    .int .w64 (ab0 + BitVec.ofNat 64 (26832 + 512 * i)),
    .int .w64 (ab0 + 10800#64),
    .int .w64 zetasPtr,
    .int .w64 (ab0 + 28896#64),
    .int .w64 1441#64,
    .int .w64 55457#64,
    .int .w64 (ab0 + BitVec.ofNat 64 (28896 + 512 * i)),
    .int .w64 x29Val,
    .v128 0#128,
    .int .w64 (ab0 + BitVec.ofNat 64 (2608 + 2048 * i)),
    .v128 kencV11,
    .v128 kencV23,
    .v128 (dup8x16 3329#16),
    .v128 (dup8x16 62209#16),
    .int .w64 (BitVec.ofNat 64 (512 * i + 16)),
    .int .w64 (BitVec.ofNat 64 (i + 1)),
    .int .w64 (ab0 + 24768#64),
    .int .w64 (BitVec.ofNat 64 (248 - 8 * c)),
    .int .w64 3329#64,
    .int .w64 62209#64,
    .int .w64 (ab0 + 12880#64),
    .int .w64 (zetasPtr + 134#64) ]

private def kencB224Args (ab0 zetasPtr x29Val ro38 ro39 : BitVec 64) (i : Nat) : List Val :=
  [ .int .w64 (ro38 &&& 18446744073709547520#64),
    .int .w64 20159#64,
    .int .w64 (ro39 &&& 18446744073709547520#64),
    .int .w64 (ab0 + BitVec.ofNat 64 (28912 + 512 * i)),
    .int .w64 (ab0 + BitVec.ofNat 64 (26832 + 512 * i)),
    .int .w64 (ab0 + 10800#64),
    .int .w64 zetasPtr,
    .int .w64 (ab0 + 28896#64),
    .int .w64 1441#64,
    .int .w64 55457#64,
    .int .w64 (ab0 + BitVec.ofNat 64 (28896 + 512 * i)),
    .int .w64 x29Val,
    .v128 0#128,
    .int .w64 (ab0 + BitVec.ofNat 64 (2608 + 2048 * i)),
    .v128 (word128OfBytesLE cst16_off2720Atom.bytes 0),
    .v128 kencV11,
    .v128 (dup8x16 20159#16),
    .v128 (dup8x16 3329#16),
    .v128 (dup8x16 62209#16),
    .int .w64 (BitVec.ofNat 64 (512 * i + 16)),
    .int .w64 (BitVec.ofNat 64 (i + 1)),
    .int .w64 (ab0 + 24768#64),
    .int .w64 3329#64,
    .int .w64 62209#64,
    .int .w64 (ab0 + 12880#64),
    .int .w64 (zetasPtr + 134#64) ]

private def kencB225Args (ab0 zetasPtr x29Val ro38 ro39 : BitVec 64) (i c : Nat) : List Val :=
  [ .int .w64 (ro38 &&& 18446744073709547520#64),
    .int .w64 20159#64,
    .int .w64 (ro39 &&& 18446744073709547520#64),
    .int .w64 (ab0 + BitVec.ofNat 64 (28912 + 512 * i + 32 * c)),
    .int .w64 (ab0 + BitVec.ofNat 64 (28912 + 512 * i)),
    .int .w64 (ab0 + BitVec.ofNat 64 (26832 + 512 * i)),
    .int .w64 (ab0 + 10800#64),
    .int .w64 zetasPtr,
    .int .w64 (ab0 + 28896#64),
    .int .w64 1441#64,
    .int .w64 55457#64,
    .int .w64 (ab0 + BitVec.ofNat 64 (28896 + 512 * i)),
    .int .w64 x29Val,
    .v128 0#128,
    .int .w64 (ab0 + BitVec.ofNat 64 (2608 + 2048 * i)),
    .v128 kencV11,
    .v128 (dup8x16 20159#16),
    .v128 (dup8x16 3329#16),
    .v128 (dup8x16 62209#16),
    .int .w64 (BitVec.ofNat 64 (512 * i + 16)),
    .int .w64 (BitVec.ofNat 64 (i + 1)),
    .int .w64 (ab0 + 24768#64),
    .int .w64 (BitVec.ofNat 64 (124 - 4 * c)),
    .int .w64 3329#64,
    .int .w64 62209#64,
    .int .w64 (ab0 + 12880#64),
    .int .w64 (zetasPtr + 134#64) ]

private def kencB226Args (ab0 zetasPtr x29Val ro38 ro39 : BitVec 64) (i : Nat) : List Val :=
  [ .int .w64 (ro38 &&& 18446744073709547520#64),
    .int .w64 20159#64,
    .int .w64 (ro39 &&& 18446744073709547520#64),
    .int .w64 (ab0 + BitVec.ofNat 64 (28912 + 512 * i)),
    .int .w64 (ab0 + BitVec.ofNat 64 (26832 + 512 * i)),
    .int .w64 (ab0 + 10800#64),
    .int .w64 zetasPtr,
    .int .w64 (ab0 + 28896#64),
    .int .w64 1441#64,
    .int .w64 55457#64,
    .int .w64 (ab0 + BitVec.ofNat 64 (28896 + 512 * i)),
    .int .w64 x29Val,
    .v128 0#128,
    .int .w64 (ab0 + BitVec.ofNat 64 (2608 + 2048 * i)),
    .v128 (word128OfBytesLE cst16_off2730Atom.bytes 0),
    .v128 kencV11,
    .v128 (dup8x16 20159#16),
    .v128 (dup8x16 3329#16),
    .int .w64 (BitVec.ofNat 64 (512 * i + 16)),
    .int .w64 (BitVec.ofNat 64 (i + 1)),
    .int .w64 (ab0 + 24768#64),
    .int .w64 3329#64,
    .int .w64 62209#64,
    .int .w64 (ab0 + 12880#64),
    .int .w64 (zetasPtr + 134#64) ]

private def blk223 : V4Block := getKencBlk 223
private def blk225 : V4Block := getKencBlk 225

private def hwLayer2Pair223 (vLo vHi zTbl : BitVec 128) : BitVec 128 × BitVec 128 :=
  let a := simdTrn1_4s vLo vHi
  let b := simdTrn2_4s vLo vHi
  let d := simdSub8h b a
  let sum := simdAdd8h b a
  let a' := simdMla8h sum
    (simdSshr8h (simdAdd8h (simdSqdmulh8h sum (dup8x16 ((20159#64).truncate 16))) kencV11) 11)
    kencV23
  let b' := simdSub8h (simdSshr8h (simdSqdmulh8h d zTbl) 1)
    (simdSshr8h (simdSqdmulh8h (simdMul8h d (simdMul8h zTbl (dup8x16 62209#16))) (dup8x16 3329#16)) 1)
  (simdTrn1_4s a' b', simdTrn2_4s a' b')

private theorem hwLayer2Pair223_eq (vLo vHi zTbl : BitVec 128) :
    hwLayer2Pair223 vLo vHi zTbl = hwInvNttLayer2Pair vLo vHi zTbl := by
  unfold hwLayer2Pair223 hwInvNttLayer2Pair hwBarrett8h hwMontMulVec8h
  rw [kencV11_eq, kencV23_eq]
  rfl

private def hwLayer4Pair225 (vLo vHi zTbl : BitVec 128) : BitVec 128 × BitVec 128 :=
  let a := simdZip1_2d vLo vHi
  let b := simdZip2_2d vLo vHi
  let d := simdSub8h b a
  let sum := simdAdd8h b a
  let b' := simdSub8h (simdSshr8h (simdSqdmulh8h d zTbl) 1)
    (simdSshr8h (simdSqdmulh8h (simdMul8h d (simdMul8h zTbl (dup8x16 62209#16))) (dup8x16 3329#16)) 1)
  (bvInsertBits 64 64 (sum ||| sum) b', simdZip2_2d sum b')

private theorem hwLayer4Pair225_eq (vLo vHi zTbl : BitVec 128) :
    hwLayer4Pair225 vLo vHi zTbl = hwInvNttLayer4Pair vLo vHi zTbl := by
  unfold hwLayer4Pair225 hwInvNttLayer4Pair hwMontMulVec8h
  simp only [bvInsertBits_64_64_or_self_eq_zip1_2d, simdZip1_2d_ntt768_eq, simdZip2_2d_ntt768_eq]

private def step223Tail (sargs223 : List SymVal) (sbufs0 : List SymBuf) :
    Option (SymVal × List SymVal × List SymVal × List SymBuf) :=
  let symMap38 : SymId → Option SymVal := fun s => if s == 38 then some (.ptr 2 0) else none
  (stepOpsRFast symMap38 99 [] (blk223.ops.drop 1) (.ptr 1 0 :: sargs223.reverse) sbufs0).map
    fun (e, b) =>
      (symEnvGet e 0,
       [75, 74, 73, 1, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 32,
        52, 51, 50, 49].map (symEnvGet e),
       [75, 74, 73, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 41, 60, 40, 58, 57, 56, 55, 54,
        52, 51, 50, 49].map (symEnvGet e),
       b)

private theorem step223Tail_eq
    (p2 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p19 p20 p21 p23 p24 p25 p26 : SymVal)
    (zOff baseU baseZ base38 : BitVec 64) (dqZ : Dfrac)
    (cbU : Option (List (BitVec 8))) (v0 v1 cst38 : BitVec 128) (z8 : List (BitVec 8)) :
    let sbU : SymBuf := { base := baseU, len := 32, constBytes := cbU, chunk16 := some (fun k => if k == 0 then v0 else v1) }
    let sbZ : SymBuf := { base := baseZ, len := 8, dq := dqZ, constBytes := some z8 }
    let sb38 : SymBuf := { base := base38, len := 16, dq := .discarded, constBytes := some cst16_off2720Atom.bytes, chunk16 := some (fun _ => cst38) }
    let sargs223 : List SymVal :=
      [.ptrPage 2 0, .val (.int .w64 20159#64), p2, .ptr 0 16, p4, p5, p6, p7, p8, p9, p10, p11,
       p12, p13, p14, .val (.v128 kencV11), .val (.v128 kencV23), .val (.v128 (dup8x16 3329#16)),
       .val (.v128 (dup8x16 62209#16)), p19, p20, p21, .val (.int .w64 zOff), p23, p24, p25, p26]
    let zTbl := simdTbl16b ((word64OfBytesLE ((z8.drop 0).take 8) 0).zeroExtend 128) cst38
    let outP := hwLayer2Pair223 v0 v1 zTbl
    step223Tail sargs223 [sbU, sbZ, sb38] =
      some (
        .val (.bool !((zOff - 8#64 - 120#64) == 0#64)),
        [.ptrPage 2 0, .val (.int .w64 20159#64), p2, .ptr 0 48, p4, p5, p6, p7, p8, p9, p10, p11,
         p12, p13, p14, .val (.v128 kencV11), .val (.v128 kencV23), .val (.v128 (dup8x16 3329#16)),
         .val (.v128 (dup8x16 62209#16)), p19, p20, p21, .val (.int .w64 (zOff - 8#64)), p23, p24, p25, p26],
        [.ptrPage 2 0, .val (.int .w64 20159#64), p2, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14,
         .val (.v128 cst38), .val (.v128 kencV11), .val (.v128 (dup8x16 ((20159#64).truncate 16))),
         .val (.v128 (dup8x16 3329#16)), .val (.v128 (dup8x16 62209#16)),
         p19, p20, p21, p23, p24, p25, p26],
        [{ base := baseU, len := 32, constBytes := none,
           chunk16 := some (fun k => if k == 0 then v0 else v1),
           cache16 := [(16, outP.2), (0, outP.1)] }, sbZ, sb38]) := by
  rfl

private def step225Tail (sargs225 : List SymVal) (sbufs0 : List SymBuf) :
    Option (SymVal × List SymVal × List SymVal × List SymBuf) :=
  let symMap39 : SymId → Option SymVal := fun s => if s == 39 then some (.ptr 2 0) else none
  (stepOpsRFast symMap39 99 [] (blk225.ops.drop 1) (.ptr 1 0 :: sargs225.reverse) sbufs0).map
    fun (e, b) =>
      (symEnvGet e 0,
       [71, 70, 69, 1, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 35,
        48, 47, 46, 45].map (symEnvGet e),
       [71, 70, 69, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 37, 56, 55, 54, 52, 51, 50,
        48, 47, 46, 45].map (symEnvGet e),
       b)

private theorem step225Tail_eq
    (p0 p1 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p19 p20 p21 p23 p24 p25 p26 : SymVal)
    (zOff baseU baseZ base39 : BitVec 64) (dqZ : Dfrac)
    (cbU : Option (List (BitVec 8))) (v0 v1 cst39 : BitVec 128) (z4 : List (BitVec 8)) :
    let sbU : SymBuf := { base := baseU, len := 32, constBytes := cbU, chunk16 := some (fun k => if k == 0 then v0 else v1) }
    let sbZ : SymBuf := { base := baseZ, len := 4, dq := dqZ, constBytes := some z4 }
    let sb39 : SymBuf := { base := base39, len := 16, dq := .discarded, constBytes := some cst16_off2730Atom.bytes, chunk16 := some (fun _ => cst39) }
    let sargs225 : List SymVal :=
      [p0, p1, .ptrPage 2 0, .ptr 0 16, p4, p5, p6, p7, p8, p9, p10, p11,
       p12, p13, p14, p15, p16, .val (.v128 (dup8x16 3329#16)), .val (.v128 (dup8x16 62209#16)),
       p19, p20, p21, .val (.int .w64 zOff), p23, p24, p25, p26]
    let zTbl := simdTbl16b ((word32OfBytesLE ((z4.drop 0).take 4) 0).zeroExtend 128) cst39
    let outP := hwLayer4Pair225 v0 v1 zTbl
    step225Tail sargs225 [sbU, sbZ, sb39] =
      some (
        .val (.bool !((zOff - 4#64 - 60#64) == 0#64)),
        [p0, p1, .ptrPage 2 0, .ptr 0 48, p4, p5, p6, p7, p8, p9, p10, p11,
         p12, p13, p14, p15, p16, .val (.v128 (dup8x16 3329#16)), .val (.v128 (dup8x16 62209#16)),
         p19, p20, p21, .val (.int .w64 (zOff - 4#64)), p23, p24, p25, p26],
        [p0, p1, .ptrPage 2 0, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14,
         .val (.v128 cst39), p15, p16, .val (.v128 (dup8x16 3329#16)),
         p19, p20, p21, p23, p24, p25, p26],
        [{ base := baseU, len := 32, constBytes := none,
           chunk16 := some (fun k => if k == 0 then v0 else v1),
           cache16 := [(16, outP.2), (0, outP.1)] }, sbZ, sb39]) := by
  rfl

private theorem step222_eq
    (p0 p1 p2 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : SymVal)
    (uPtr16 : BitVec 64) :
    let sargs222 : List SymVal :=
      [p0, p1, p2, .val (.int .w64 uPtr16), p4, p5, p6, p7, p8, p9, p10, p11, p12, p13,
       p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24]
    stepBlockBrR mlkemV5KyberEnc_l1 (fun _ => none) 99 [] 222 sargs222 [] =
      some (223,
        [p0, p1, p2, .val (.int .w64 (0#64 ||| uPtr16)), .val (.int .w64 uPtr16),
         p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20,
         .val (.int .w64 248#64), p21, p22, p23, p24], []) := by
  rfl

private theorem step224_eq
    (p0 p1 p2 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : SymVal)
    (uPtr16 baseSp : BitVec 64) (cst38 : BitVec 128) :
    let sbSp : SymBuf := { base := baseSp, len := 16 }
    let sargs224 : List SymVal :=
      [p0, p1, p2, .val (.int .w64 uPtr16), p4, p5, p6, p7, p8, p9, p10, p11, p12, p13,
       .val (.v128 cst38), p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25]
    stepBlockBrR mlkemV5KyberEnc_l1 (fun _ => none) 99 [(2000, 16, 0)] 224 sargs224 [sbSp] =
      some (225,
        [p0, p1, p2, .val (.int .w64 (0#64 ||| uPtr16)), .val (.int .w64 uPtr16),
         p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p15, p16, p17, p18, p19, p20, p21,
         .val (.int .w64 124#64), p22, p23, p24, p25],
        [{ sbSp with cache16 := [(0, cst38)] }]) := by
  rfl

private abbrev enc128 (v : BitVec 128) : List (BitVec 8) := Val.encodeLE .w128 (.v128 v)

private theorem enc128_length (v : BitVec 128) : (enc128 v).length = 16 := by
  simp [enc128, encodeLE_w128_eq_leBytes128]

private def vec32ToBytes (v : Fin 32 → BitVec 128) : List (BitVec 8) :=
  (List.finRange 32).flatMap fun k => enc128 (v k)

private theorem vec32ToBytes_length (v : Fin 32 → BitVec 128) :
    (vec32ToBytes v).length = 512 := by
  unfold vec32ToBytes
  simp only [List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul,
    enc128_length, List.length_finRange]

private theorem vec32ToBytes_chunk16 (v : Fin 32 → BitVec 128) (k : Nat) (hk : k < 32) :
    ((vec32ToBytes v).drop (16 * k)).take 16 = enc128 (v ⟨k, hk⟩) := by
  have hAux : ∀ (l : List (Fin 32)) (j : Nat) (hj : j < l.length),
      (((l.flatMap fun x => enc128 (v x)).drop (16 * j)).take 16) = enc128 (v l[j]) := by
    intro l
    induction l with
    | nil => intro j hj; simp at hj
    | cons a t ih =>
        intro j hj
        cases j with
        | zero =>
            simp only [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
            rw [List.take_append_of_le_length (by rw [enc128_length]),
                List.take_of_length_le (by rw [enc128_length])]
        | succ j' =>
            simp only [List.flatMap_cons, List.getElem_cons_succ]
            have h16 : 16 * (j' + 1) = (enc128 (v a)).length + 16 * j' := by
              rw [enc128_length]; omega
            rw [h16, List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
                show (enc128 (v a)).length + 16 * j' - (enc128 (v a)).length = 16 * j' by omega]
            exact ih j' (by simpa using hj)
  have h := hAux (List.finRange 32) k (by simp [hk])
  unfold vec32ToBytes
  rw [List.getElem_finRange] at h
  exact h

private theorem vec32ToBytes_chunk32 (v : Fin 32 → BitVec 128) (c : Nat) (hc : c < 16) :
    ((vec32ToBytes v).drop (32 * c)).take 32 =
      enc128 (v ⟨2 * c, by omega⟩) ++ enc128 (v ⟨2 * c + 1, by omega⟩) := by
  apply list_eq_of_chunks16 (n := 2)
  · rw [List.length_take, List.length_drop, vec32ToBytes_length]; omega
  · rw [List.length_append, enc128_length, enc128_length]
  · intro j hj
    have hD : ((((vec32ToBytes v).drop (32 * c)).take 32).drop (16 * j)).take 16 =
        ((vec32ToBytes v).drop (16 * (2 * c + j))).take 16 := by
      rw [List.drop_take, List.take_take, List.drop_drop,
          show 32 * c + 16 * j = 16 * (2 * c + j) by omega,
          show min 16 (32 - 16 * j) = 16 by omega]
    rw [hD, vec32ToBytes_chunk16 v (2 * c + j) (by omega)]
    match j with
    | 0 =>
        simp only [Nat.mul_zero, Nat.add_zero, List.drop_zero]
        rw [List.take_append_of_le_length (by rw [enc128_length]),
            List.take_of_length_le (by rw [enc128_length])]
    | 1 =>
        simp only [Nat.mul_one]
        rw [List.drop_append, List.drop_of_length_le (by rw [enc128_length]), List.nil_append,
            enc128_length, Nat.sub_self, List.drop_zero,
            List.take_of_length_le (by rw [enc128_length])]
    | _ + 2 => omega

private theorem vec32ToBytes_polyVec128 (p : Poly16) :
    vec32ToBytes (PolyVec128 p) = poly16ToBytes p := by
  apply bytes512_eq_poly16ToBytes_of_chunk16 (vec32ToBytes_length _)
  intro k hk
  exact vec32ToBytes_chunk16 (PolyVec128 p) k hk

private theorem vec32ToBytes_eq_of_chunk16 (bs : List (BitVec 8)) (v : Fin 32 → BitVec 128)
    (hlen : bs.length = 512)
    (h : ∀ k (hk : k < 32), (bs.drop (16 * k)).take 16 = enc128 (v ⟨k, hk⟩)) :
    bs = vec32ToBytes v := by
  apply list_eq_of_chunks16 (n := 32) hlen (vec32ToBytes_length v)
  intro k hk
  rw [h k hk, vec32ToBytes_chunk16 v k hk]

private theorem vec32ToBytes_prefix_slice (vOut vIn : Fin 32 → BitVec 128) (c : Nat) (hc : c < 16) :
    let cur := (vec32ToBytes vOut).take (32 * c) ++ (vec32ToBytes vIn).drop (32 * c)
    (cur.drop (32 * c)).take 32 =
      enc128 (vIn ⟨2 * c, by omega⟩) ++ enc128 (vIn ⟨2 * c + 1, by omega⟩) := by
  intro cur
  have hPreLen : ((vec32ToBytes vOut).take (32 * c)).length = 32 * c := by
    rw [List.length_take, vec32ToBytes_length]; omega
  dsimp only [cur]
  rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
      hPreLen, Nat.sub_self, List.drop_zero, vec32ToBytes_chunk32 vIn c hc]

private theorem vec32ToBytes_prefix_step (vOut vIn : Fin 32 → BitVec 128) (c : Nat) (hc : c < 16) :
    let cur := (vec32ToBytes vOut).take (32 * c) ++ (vec32ToBytes vIn).drop (32 * c)
    cur.take (32 * c) ++
      (enc128 (vOut ⟨2 * c, by omega⟩) ++ enc128 (vOut ⟨2 * c + 1, by omega⟩)) ++
      cur.drop (32 * c + 32) =
      (vec32ToBytes vOut).take (32 * (c + 1)) ++ (vec32ToBytes vIn).drop (32 * (c + 1)) := by
  intro cur
  have hLenOut := vec32ToBytes_length vOut
  have hPreLen : ((vec32ToBytes vOut).take (32 * c)).length = 32 * c := by
    rw [List.length_take, hLenOut]; omega
  have hTk : cur.take (32 * c) = (vec32ToBytes vOut).take (32 * c) := by
    dsimp only [cur]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hDr : cur.drop (32 * c + 32) = (vec32ToBytes vIn).drop (32 * (c + 1)) := by
    dsimp only [cur]
    rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hPreLen,
        show 32 * c + 32 - 32 * c = 32 by omega, List.drop_drop,
        show 32 * c + 32 = 32 * (c + 1) by omega]
  rw [hTk, hDr, ← vec32ToBytes_chunk32 vOut c hc, ← List.take_add,
      show 32 * c + 32 = 32 * (c + 1) by omega]

private def kencStage1Vecs (v0 : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 := fun k =>
  let p := hwInvNttLayer2Pair (v0 ⟨2 * (k.val / 2), by omega⟩) (v0 ⟨2 * (k.val / 2) + 1, by omega⟩)
    (hwZetaTblLayer2 (k.val / 2))
  if k.val % 2 = 0 then p.1 else p.2

private def kencStage2Vecs (v1 : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 := fun k =>
  let p := hwInvNttLayer4Pair (v1 ⟨2 * (k.val / 2), by omega⟩) (v1 ⟨2 * (k.val / 2) + 1, by omega⟩)
    (hwZetaTblLayer4 (k.val / 2))
  if k.val % 2 = 0 then p.1 else p.2

private theorem kencStage1Vecs_pair (v0 : Fin 32 → BitVec 128) (c : Nat) (hc : c < 16) :
    (kencStage1Vecs v0 ⟨2 * c, by omega⟩, kencStage1Vecs v0 ⟨2 * c + 1, by omega⟩) =
      hwInvNttLayer2Pair (v0 ⟨2 * c, by omega⟩) (v0 ⟨2 * c + 1, by omega⟩) (hwZetaTblLayer2 c) := by
  simp only [kencStage1Vecs, show 2 * c / 2 = c by omega, show (2 * c + 1) / 2 = c by omega,
    show 2 * c % 2 = 0 by omega, show (2 * c + 1) % 2 = 1 by omega, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, Prod.mk.eta]

private theorem kencStage2Vecs_pair (v1 : Fin 32 → BitVec 128) (c : Nat) (hc : c < 16) :
    (kencStage2Vecs v1 ⟨2 * c, by omega⟩, kencStage2Vecs v1 ⟨2 * c + 1, by omega⟩) =
      hwInvNttLayer4Pair (v1 ⟨2 * c, by omega⟩) (v1 ⟨2 * c + 1, by omega⟩) (hwZetaTblLayer4 c) := by
  simp only [kencStage2Vecs, show 2 * c / 2 = c by omega, show (2 * c + 1) / 2 = c by omega,
    show 2 * c % 2 = 0 by omega, show (2 * c + 1) % 2 = 1 by omega, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, Prod.mk.eta]

private theorem b223_loop
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetasPtr x29Val : BitVec 64} {dqZ : Dfrac} {i : Nat}
    {v0 : Fin 32 → BitVec 128} {regs : RegEnv} {F : SepProp}
    (hi : i < 4)
    (hAb : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hZva : zetasPtr.toNat + 256 ≤ 2 ^ 64)
    (hZLen : lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.length = 256)
    (hNext :
      (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full (vec32ToBytes (kencStage1Vecs v0)) ∗
       ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
       ptsTo (envCtx.symAddr 38) .discarded cst16_off2720Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 224
        (kencB224Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i) regs) :
    (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full (vec32ToBytes v0) ∗
     ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
     ptsTo (envCtx.symAddr 38) .discarded cst16_off2720Atom.bytes ∗ F) ⊢
    arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 223
      (kencB223Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i 0) regs := by
  let v1 := kencStage1Vecs v0
  have hUva : (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)).toNat + 512 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : (28896 + 512 * i) % 2 ^ 64 = 28896 + 512 * i := Nat.mod_eq_of_lt (by omega)
    rw [h1, Nat.mod_eq_of_lt (by omega)]; omega
  have hLoop : ∀ (rem : Nat) (c : Nat), c + rem = 16 → rem > 0 →
      (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full
          ((vec32ToBytes v1).take (32 * c) ++ (vec32ToBytes v0).drop (32 * c)) ∗
       ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
       ptsTo (envCtx.symAddr 38) .discarded cst16_off2720Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 223
        (kencB223Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i c) regs := by
    intro rem
    induction rem with
    | zero => intro c _ h0; omega
    | succ rem' ih =>
        intro c hcr _
        have hc : c < 16 := by omega
        let cur := (vec32ToBytes v1).take (32 * c) ++ (vec32ToBytes v0).drop (32 * c)
        have hCurLen : cur.length = 512 := by
          dsimp only [cur]
          rw [List.length_append, List.length_take, List.length_drop, vec32ToBytes_length, vec32ToBytes_length]
          omega
        let baseU := ab 0 + BitVec.ofNat 64 (28896 + 512 * i) + BitVec.ofNat 64 (32 * c)
        let baseZ := zetasPtr + BitVec.ofNat 64 (248 - 8 * c)
        let z8 := (lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.drop (248 - 8 * c)).take 8
        let cst38 := word128OfBytesLE cst16_off2720Atom.bytes 0
        let vLo := v0 ⟨2 * c, by omega⟩
        let vHi := v0 ⟨2 * c + 1, by omega⟩
        let zTbl := simdTbl16b ((word64OfBytesLE ((z8.drop 0).take 8) 0).zeroExtend 128) cst38
        have hZTblEq : zTbl = hwZetaTblLayer2 c := by
          dsimp only [zTbl, z8, cst38, hwZetaTblLayer2]
          rw [List.drop_zero, List.take_of_length_le (by rw [List.length_take, List.length_drop, hZLen]; omega),
              readSlice_eq_drop_take, cst16_2720_eq_3f0]
        have hPairEq : hwLayer2Pair223 vLo vHi zTbl = (v1 ⟨2 * c, by omega⟩, v1 ⟨2 * c + 1, by omega⟩) := by
          rw [hwLayer2Pair223_eq, hZTblEq, ← kencStage1Vecs_pair v0 c hc]
        let uSlice := enc128 vLo ++ enc128 vHi
        have hSliceU : (cur.drop (32 * c)).take 32 = uSlice := vec32ToBytes_prefix_slice v1 v0 c hc
        let bases : Nat → BitVec 64 := fun k =>
          match k with | 0 => baseU | 1 => baseZ | 2 => envCtx.symAddr 38 | _ => ab 0
        have hU16 : ab 0 + BitVec.ofNat 64 (28912 + 512 * i + 32 * c) = baseU + 16#64 := by
          dsimp only [baseU]
          rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
              BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add,
              show 28912 + 512 * i + 32 * c = (28896 + 512 * i) + (32 * c + 16) by omega]
        have hU48 : baseU + 48#64 = ab 0 + BitVec.ofNat 64 (28912 + 512 * i + 32 * (c + 1)) := by
          dsimp only [baseU]
          rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl,
              BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add,
              show (28896 + 512 * i) + (32 * c + 48) = 28912 + 512 * i + 32 * (c + 1) by omega]
        have hZSub : BitVec.ofNat 64 (248 - 8 * c) - 8#64 = BitVec.ofNat 64 (248 - 8 * (c + 1)) := by
          have : 248 - 8 * c = 248 - 8 * (c + 1) + 8 := by omega
          rw [this, BitVec.ofNat_add, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]; bv_solve
        have hCond : (!((BitVec.ofNat 64 (248 - 8 * c) - 8#64 - 120#64) == 0#64)) = decide (c + 1 < 16) := by
          have hAll : ∀ k < 16, (!((BitVec.ofNat 64 (248 - 8 * k) - 8#64 - 120#64) == 0#64)) = decide (k + 1 < 16) := by
            decide
          exact hAll c hc
        have hStep : BufReaches (promoteFn mlkemV5KyberEnc_l1 kyberEncPlan) envCtx.symAddr ab cfg.tlsBase
            (fun out m' =>
              m' = [.init baseU .full (enc128 (v1 ⟨2 * c, by omega⟩) ++ enc128 (v1 ⟨2 * c + 1, by omega⟩)),
                    .init baseZ dqZ z8,
                    .init (envCtx.symAddr 38) .discarded cst16_off2720Atom.bytes] ∧
              out = if c + 1 < 16 then
                      .jump 223 (kencB223Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i (c + 1)) regs
                    else
                      .jump 224 (kencB224Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i) regs)
            223 (kencB223Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i c) regs
            [.init baseU .full uSlice, .init baseZ dqZ z8,
             .init (envCtx.symAddr 38) .discarded cst16_off2720Atom.bytes]
            arm64BufRawSem := by
          apply bufReaches_keptAllocaPlan
          have hBlk : mlkemV5KyberEnc_l1.blocks[223]? = some blk223 := rfl
          have hOps : blk223.ops = .pure (.bin .add .w64) [19, 4] :: blk223.ops.drop 1 := rfl
          have hTerm : blk223.term = .condBr 0
            223 [75, 74, 73, 1, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54,
                 32, 52, 51, 50, 49]
            224 [75, 74, 73, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 41, 60, 40, 58, 57, 56, 55, 54,
                 52, 51, 50, 49] := rfl
          refine bufReaches_step_blk hBlk ?_
          rw [hOps, List.map_cons]
          refine buf_step_pure_val (v := .int .w64 baseZ) rfl ?_
          have hT := step223Tail_eq
            (.val (.int .w64 (envCtx.symAddr 39 &&& 18446744073709547520#64)))
            (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (28912 + 512 * i))))
            (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (26832 + 512 * i))))
            (.val (.int .w64 (ab 0 + 10800#64)))
            (.val (.int .w64 zetasPtr))
            (.val (.int .w64 (ab 0 + 28896#64)))
            (.val (.int .w64 1441#64))
            (.val (.int .w64 55457#64))
            (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 512 * i))))
            (.val (.int .w64 x29Val))
            (.val (.v128 0#128))
            (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i))))
            (.val (.int .w64 (BitVec.ofNat 64 (512 * i + 16))))
            (.val (.int .w64 (BitVec.ofNat 64 (i + 1))))
            (.val (.int .w64 (ab 0 + 24768#64)))
            (.val (.int .w64 3329#64))
            (.val (.int .w64 62209#64))
            (.val (.int .w64 (ab 0 + 12880#64)))
            (.val (.int .w64 (zetasPtr + 134#64)))
            (BitVec.ofNat 64 (248 - 8 * c)) baseU baseZ (envCtx.symAddr 38) dqZ
            (some uSlice) vLo vHi cst38 z8
          dsimp only [step223Tail] at hT
          simp only [Option.map_eq_some_iff] at hT
          rcases hT with ⟨⟨eEnd, bEnd⟩, hOpsStep, hEq⟩
          dsimp only at hEq
          injection hEq with hcE hR1; injection hR1 with htaE hR2; injection hR2 with heaE hbEnd
          have hBases0 : ∀ k sb,
              ([{ base := baseU, len := 32, constBytes := some uSlice, chunk16 := some (fun k => if k == 0 then vLo else vHi) },
                { base := baseZ, len := 8, dq := dqZ, constBytes := some z8 },
                { base := envCtx.symAddr 38, len := 16, dq := .discarded, constBytes := some cst16_off2720Atom.bytes, chunk16 := some (fun _ => cst38) }] : List SymBuf)[k]? = some sb →
              sb.base = bases k := by
            intro k sb hk
            match k with
            | 0 => simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk; rfl
            | 1 => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk; rfl
            | 2 => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk; rfl
            | _ + 3 => simp at hk
          have hMatch0 : SymBufsMatch
              [{ base := baseU, len := 32, constBytes := some uSlice, chunk16 := some (fun k => if k == 0 then vLo else vHi) },
               { base := baseZ, len := 8, dq := dqZ, constBytes := some z8 },
               { base := envCtx.symAddr 38, len := 16, dq := .discarded, constBytes := some cst16_off2720Atom.bytes, chunk16 := some (fun _ => cst38) }]
              [.init baseU .full uSlice, .init baseZ dqZ z8,
               .init (envCtx.symAddr 38) .discarded cst16_off2720Atom.bytes] := by
            refine symBufsMatch_cons ?_ (symBufsMatch_cons ?_ (symBufsMatch_cons ?_ symBufsMatch_nil))
            · have hM := SymBuf.Matches.init_chunk16 (base := baseU) (dq := .full) (bs := uSlice)
                (f := fun k => if k == 0 then vLo else vHi)
                (by dsimp only [uSlice]; rw [List.length_append, enc128_length, enc128_length]; omega)
                (fun k hk => by
                  dsimp only [uSlice] at hk ⊢
                  rw [List.length_append, enc128_length, enc128_length] at hk
                  match k with
                  | 0 =>
                      simp only [Nat.mul_zero, List.drop_zero, beq_self_eq_true, ↓reduceIte]
                      rw [List.take_append_of_le_length (by rw [enc128_length]),
                          List.take_of_length_le (by rw [enc128_length])]
                  | 1 =>
                      simp only [Nat.mul_one, show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
                      rw [List.drop_append, List.drop_of_length_le (by rw [enc128_length]), List.nil_append,
                          enc128_length, Nat.sub_self, List.drop_zero,
                          List.take_of_length_le (by rw [enc128_length])]
                  | _ + 2 => omega)
              have hLenUS : uSlice.length = 32 := by
                dsimp only [uSlice]; rw [List.length_append, enc128_length, enc128_length]
              simpa only [hLenUS] using hM
            · have hLenZ : z8.length = 8 := by
                dsimp only [z8]; rw [List.length_take, List.length_drop, hZLen]; omega
              simpa only [hLenZ] using (SymBuf.Matches.init_constBytes (base := baseZ) (dq := dqZ) (bs := z8) (by omega))
            · have hLen38 : cst16_off2720Atom.bytes.length = 16 := by decide
              have hM := SymBuf.Matches.init_chunk16 (base := envCtx.symAddr 38) (dq := .discarded)
                (bs := cst16_off2720Atom.bytes) (f := fun _ => cst38)
                (by rw [hLen38]; omega)
                (fun k hk => by
                  rw [hLen38] at hk
                  have hk0 : k = 0 := by omega
                  subst hk0; simp only [Nat.mul_zero]
                  exact drop_take16_eq_encodeLE_word128 (bs := cst16_off2720Atom.bytes) (off := 0) (by omega))
              simpa only [hLen38] using hM
          have hEnv0 :
              (.ptr 1 0 ::
                ([.ptrPage 2 0, .val (.int .w64 20159#64),
                  .val (.int .w64 (envCtx.symAddr 39 &&& 18446744073709547520#64)),
                  .ptr 0 16,
                  .val (.int .w64 (ab 0 + BitVec.ofNat 64 (28912 + 512 * i))),
                  .val (.int .w64 (ab 0 + BitVec.ofNat 64 (26832 + 512 * i))),
                  .val (.int .w64 (ab 0 + 10800#64)),
                  .val (.int .w64 zetasPtr),
                  .val (.int .w64 (ab 0 + 28896#64)),
                  .val (.int .w64 1441#64),
                  .val (.int .w64 55457#64),
                  .val (.int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 512 * i))),
                  .val (.int .w64 x29Val),
                  .val (.v128 0#128),
                  .val (.int .w64 (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i))),
                  .val (.v128 kencV11),
                  .val (.v128 kencV23),
                  .val (.v128 (dup8x16 3329#16)),
                  .val (.v128 (dup8x16 62209#16)),
                  .val (.int .w64 (BitVec.ofNat 64 (512 * i + 16))),
                  .val (.int .w64 (BitVec.ofNat 64 (i + 1))),
                  .val (.int .w64 (ab 0 + 24768#64)),
                  .val (.int .w64 (BitVec.ofNat 64 (248 - 8 * c))),
                  .val (.int .w64 3329#64),
                  .val (.int .w64 62209#64),
                  .val (.int .w64 (ab 0 + 12880#64)),
                  .val (.int .w64 (zetasPtr + 134#64))] : List SymVal).reverse).map (SymVal.eval bases) =
              .int .w64 baseZ :: (kencB223Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i c).reverse := by
            simp only [kencB223Args, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
              List.map_cons, List.map_nil, SymVal.eval, bases, BitVec.add_zero, hU16]
          rw [← hEnv0]
          refine bufFuncMReaches_of_stepOpsRFast (bases := bases) (rawIdx := 99) hBases0
            (fun s sv hs => by
              split at hs
              · cases hs; simp only [SymVal.eval, bases]; congr 2; exact (beq_iff_eq.mp ‹_›).symm
              · cases hs)
            rfl (fun _ _ _ h => by cases h) hOpsStep hMatch0 fun mEnd hMEnd => ?_
          rw [hbEnd] at hMEnd
          rcases symBufsMatch_cons_elim hMEnd with ⟨cU, mR1, rfl, hMU, hMR1⟩
          rcases symBufsMatch_cons_elim hMR1 with ⟨cZ, mR2, rfl, hMZ, hMR2⟩
          rcases symBufsMatch_cons_elim hMR2 with ⟨c38, mR3, rfl, hM38, hMR3⟩
          have hNil := symBufsMatch_nil_elim hMR3; subst hNil
          rcases hMU with ⟨uEnd, rfl, hLenU, _, _, hC16U, _, _⟩
          rcases hMZ with ⟨zEnd, rfl, _, _, hConstZ, _, _, _⟩
          rcases hM38 with ⟨r38End, rfl, _, _, hConst38, _, _, _⟩
          have hzEndEq : zEnd = z8 := hConstZ _ rfl; subst zEnd
          have hr38EndEq : r38End = cst16_off2720Atom.bytes := hConst38 _ rfl; subst r38End
          have huEndEq : uEnd = enc128 (v1 ⟨2 * c, by omega⟩) ++ enc128 (v1 ⟨2 * c + 1, by omega⟩) := by
            apply list_eq_of_chunks16 (n := 2) hLenU (by rw [List.length_append, enc128_length, enc128_length])
            intro j hj
            match j with
            | 0 =>
                have h0 := (hC16U 0 _ rfl).2.2
                simp only [Nat.mul_zero]
                rw [h0]
                change enc128 (hwLayer2Pair223 vLo vHi zTbl).1 = _
                rw [hPairEq, List.drop_zero, List.take_append_of_le_length (by rw [enc128_length]),
                    List.take_of_length_le (by rw [enc128_length])]
            | 1 =>
                have h1 := (hC16U 16 _ rfl).2.2
                simp only [Nat.mul_one]
                rw [h1]
                change enc128 (hwLayer2Pair223 vLo vHi zTbl).2 = _
                rw [hPairEq, List.drop_append, List.drop_of_length_le (by rw [enc128_length]), List.nil_append,
                    enc128_length, Nat.sub_self, List.drop_zero,
                    List.take_of_length_le (by rw [enc128_length])]
            | _ + 2 => omega
          dsimp only; rw [huEndEq]
          rw [hTerm]
          refine bufFuncMReaches_condBr_sym (cond := decide (c + 1 < 16)) ?_ ?_
          · rw [hcE]; dsimp only [SymVal.eval]; exact congrArg Val.bool hCond
          · by_cases hlt : c + 1 < 16
            · simp only [hlt, decide_true, ↓reduceIte]
              refine BufReaches.done _ _ _ _ ⟨rfl, ?_⟩
              rw [htaE]
              simp only [kencB223Args, List.map_cons, List.map_nil, SymVal.eval, bases, BitVec.add_zero, hU48, hZSub]
            · simp only [hlt, decide_false, ↓reduceIte]
              refine BufReaches.done _ _ _ _ ⟨rfl, ?_⟩
              rw [heaE]
              simp only [kencB224Args, List.map_cons, List.map_nil, SymVal.eval, bases, BitVec.add_zero]
              rfl
        have hPre :
            (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full cur ∗
             ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
             ptsTo (envCtx.symAddr 38) .discarded cst16_off2720Atom.bytes ∗ F) ⊢
            (interpBufMem arm64V4Arch.logic
              [.init baseU .full uSlice, .init baseZ dqZ z8,
               .init (envCtx.symAddr 38) .discarded cst16_off2720Atom.bytes] ∗
             (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full (cur.take (32 * c)) ∗
              ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i) + BitVec.ofNat 64 (32 * c + 32)) .full (cur.drop (32 * c + 32)) ∗
              ptsTo zetasPtr dqZ (lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.take (248 - 8 * c)) ∗
              ptsTo (zetasPtr + BitVec.ofNat 64 (248 - 8 * c + 8)) dqZ
                (lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.drop (248 - 8 * c + 8)) ∗ F)) := by
          rw [ptsTo_focus_slice (bs := cur) (32 * c) 32 (by omega) (by omega) (by rw [hCurLen]; exact hUva),
              ptsTo_focus_slice (bs := lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes) (248 - 8 * c) 8 (by omega) (by omega) (by rw [hZLen]; exact hZva),
              hSliceU]
          simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp, baseU, baseZ, z8]
          sep_perm
        refine Entails.trans hPre ?_
        refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_kyberEnc hStep ?_
          (fun _ _ _ h => by rcases h with ⟨_, h⟩; split at h <;> cases h)
        intro nb nvs regs' mEnd ⟨hmEnd, hOut⟩
        subst hmEnd
        have hPost :
            (interpBufMem arm64V4Arch.logic
              [.init baseU .full (enc128 (v1 ⟨2 * c, by omega⟩) ++ enc128 (v1 ⟨2 * c + 1, by omega⟩)),
               .init baseZ dqZ z8,
               .init (envCtx.symAddr 38) .discarded cst16_off2720Atom.bytes] ∗
             (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full (cur.take (32 * c)) ∗
              ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i) + BitVec.ofNat 64 (32 * c + 32)) .full (cur.drop (32 * c + 32)) ∗
              ptsTo zetasPtr dqZ (lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.take (248 - 8 * c)) ∗
              ptsTo (zetasPtr + BitVec.ofNat 64 (248 - 8 * c + 8)) dqZ
                (lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.drop (248 - 8 * c + 8)) ∗ F)) ⊢
            (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full
                ((vec32ToBytes v1).take (32 * (c + 1)) ++ (vec32ToBytes v0).drop (32 * (c + 1))) ∗
             ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
             ptsTo (envCtx.symAddr 38) .discarded cst16_off2720Atom.bytes ∗ F) := by
          have hPreU : (cur.take (32 * c)).length = 32 * c := by rw [List.length_take, hCurLen]; omega
          have hMidU : (enc128 (v1 ⟨2 * c, by omega⟩) ++ enc128 (v1 ⟨2 * c + 1, by omega⟩)).length = 32 := by
            rw [List.length_append, enc128_length, enc128_length]
          have hSufU : (cur.drop (32 * c + 32)).length = 512 - (32 * c + 32) := by
            rw [List.length_drop, hCurLen]
          have hUU := ptsTo_unfocus_slice (base := ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) (dq := .full)
            (pre := cur.take (32 * c))
            (mid := enc128 (v1 ⟨2 * c, by omega⟩) ++ enc128 (v1 ⟨2 * c + 1, by omega⟩))
            (suf := cur.drop (32 * c + 32))
            (by rw [hPreU, hMidU, hSufU]; omega)
          rw [hPreU, hMidU, vec32ToBytes_prefix_step v1 v0 c hc] at hUU
          have hUZ := ptsTo_unfocus_slice (base := zetasPtr) (dq := dqZ)
            (pre := lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.take (248 - 8 * c))
            (mid := z8)
            (suf := lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.drop (248 - 8 * c + 8))
            (by dsimp only [z8]; rw [List.length_take, List.length_take, List.length_drop, List.length_drop, hZLen]
                have : min (248 - 8 * c) 256 + min 8 (256 - (248 - 8 * c)) + (256 - (248 - 8 * c + 8)) = 256 := by omega
                rw [this]; exact hZva)
          have hPreZ : (lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.take (248 - 8 * c)).length = 248 - 8 * c := by
            rw [List.length_take, hZLen]; omega
          have hMidZ : z8.length = 8 := by dsimp only [z8]; rw [List.length_take, List.length_drop, hZLen]; omega
          have hZJoin :
              lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.take (248 - 8 * c) ++ z8 ++
                lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.drop (248 - 8 * c + 8) =
              lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes := by
            dsimp only [z8]; rw [← List.take_add, List.take_append_drop]
          rw [hPreZ, hMidZ, hZJoin] at hUZ
          rw [← hUU, ← hUZ]
          simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp, baseU, baseZ]
          sep_perm
        refine Entails.trans hPost ?_
        by_cases hlt : c + 1 < 16
        · simp only [hlt, ↓reduceIte] at hOut
          cases hOut
          exact ih (c + 1) (by omega) (by omega)
        · simp only [hlt, ↓reduceIte] at hOut
          cases hOut
          have hc15 : c + 1 = 16 := by omega
          rw [hc15, show 32 * 16 = 512 by omega,
              List.take_of_length_le (by rw [vec32ToBytes_length]),
              List.drop_of_length_le (by rw [vec32ToBytes_length]), List.append_nil]
          exact hNext
  have hInit := hLoop 16 0 (by omega) (by omega)
  simpa only [Nat.mul_zero, List.take_zero, List.drop_zero, List.nil_append] using hInit

private theorem b225_loop
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetasPtr x29Val : BitVec 64} {dqZ : Dfrac} {i : Nat}
    {v1 : Fin 32 → BitVec 128} {regs : RegEnv} {F : SepProp}
    (hi : i < 4)
    (hAb : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hZva : zetasPtr.toNat + 256 ≤ 2 ^ 64)
    (hZLen : lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.length = 256)
    (hNext :
      (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full (vec32ToBytes (kencStage2Vecs v1)) ∗
       ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
       ptsTo (envCtx.symAddr 39) .discarded cst16_off2730Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 226
        (kencB226Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i) regs) :
    (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full (vec32ToBytes v1) ∗
     ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
     ptsTo (envCtx.symAddr 39) .discarded cst16_off2730Atom.bytes ∗ F) ⊢
    arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 225
      (kencB225Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i 0) regs := by
  let v2 := kencStage2Vecs v1
  have hUva : (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)).toNat + 512 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : (28896 + 512 * i) % 2 ^ 64 = 28896 + 512 * i := Nat.mod_eq_of_lt (by omega)
    rw [h1, Nat.mod_eq_of_lt (by omega)]; omega
  have hLoop : ∀ (rem : Nat) (c : Nat), c + rem = 16 → rem > 0 →
      (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full
          ((vec32ToBytes v2).take (32 * c) ++ (vec32ToBytes v1).drop (32 * c)) ∗
       ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
       ptsTo (envCtx.symAddr 39) .discarded cst16_off2730Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 225
        (kencB225Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i c) regs := by
    intro rem
    induction rem with
    | zero => intro c _ h0; omega
    | succ rem' ih =>
        intro c hcr _
        have hc : c < 16 := by omega
        let cur := (vec32ToBytes v2).take (32 * c) ++ (vec32ToBytes v1).drop (32 * c)
        have hCurLen : cur.length = 512 := by
          dsimp only [cur]
          rw [List.length_append, List.length_take, List.length_drop, vec32ToBytes_length, vec32ToBytes_length]
          omega
        let baseU := ab 0 + BitVec.ofNat 64 (28896 + 512 * i) + BitVec.ofNat 64 (32 * c)
        let baseZ := zetasPtr + BitVec.ofNat 64 (124 - 4 * c)
        let z4 := (lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.drop (124 - 4 * c)).take 4
        let cst39 := word128OfBytesLE cst16_off2730Atom.bytes 0
        let vLo := v1 ⟨2 * c, by omega⟩
        let vHi := v1 ⟨2 * c + 1, by omega⟩
        let zTbl := simdTbl16b ((word32OfBytesLE ((z4.drop 0).take 4) 0).zeroExtend 128) cst39
        have hZTblEq : zTbl = hwZetaTblLayer4 c := by
          dsimp only [zTbl, z4, cst39, hwZetaTblLayer4]
          rw [List.drop_zero, List.take_of_length_le (by rw [List.length_take, List.length_drop, hZLen]; omega),
              readSlice_eq_drop_take, cst16_2730_eq_400]
        have hPairEq : hwLayer4Pair225 vLo vHi zTbl = (v2 ⟨2 * c, by omega⟩, v2 ⟨2 * c + 1, by omega⟩) := by
          rw [hwLayer4Pair225_eq, hZTblEq, ← kencStage2Vecs_pair v1 c hc]
        let uSlice := enc128 vLo ++ enc128 vHi
        have hSliceU : (cur.drop (32 * c)).take 32 = uSlice := vec32ToBytes_prefix_slice v2 v1 c hc
        let bases : Nat → BitVec 64 := fun k =>
          match k with | 0 => baseU | 1 => baseZ | 2 => envCtx.symAddr 39 | _ => ab 0
        have hU16 : ab 0 + BitVec.ofNat 64 (28912 + 512 * i + 32 * c) = baseU + 16#64 := by
          dsimp only [baseU]
          rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
              BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add,
              show 28912 + 512 * i + 32 * c = (28896 + 512 * i) + (32 * c + 16) by omega]
        have hU48 : baseU + 48#64 = ab 0 + BitVec.ofNat 64 (28912 + 512 * i + 32 * (c + 1)) := by
          dsimp only [baseU]
          rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl,
              BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add,
              show (28896 + 512 * i) + (32 * c + 48) = 28912 + 512 * i + 32 * (c + 1) by omega]
        have hZSub : BitVec.ofNat 64 (124 - 4 * c) - 4#64 = BitVec.ofNat 64 (124 - 4 * (c + 1)) := by
          have : 124 - 4 * c = 124 - 4 * (c + 1) + 4 := by omega
          rw [this, BitVec.ofNat_add, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl]; bv_solve
        have hCond : (!((BitVec.ofNat 64 (124 - 4 * c) - 4#64 - 60#64) == 0#64)) = decide (c + 1 < 16) := by
          have hAll : ∀ k < 16, (!((BitVec.ofNat 64 (124 - 4 * k) - 4#64 - 60#64) == 0#64)) = decide (k + 1 < 16) := by
            decide
          exact hAll c hc
        have hStep : BufReaches (promoteFn mlkemV5KyberEnc_l1 kyberEncPlan) envCtx.symAddr ab cfg.tlsBase
            (fun out m' =>
              m' = [.init baseU .full (enc128 (v2 ⟨2 * c, by omega⟩) ++ enc128 (v2 ⟨2 * c + 1, by omega⟩)),
                    .init baseZ dqZ z4,
                    .init (envCtx.symAddr 39) .discarded cst16_off2730Atom.bytes] ∧
              out = if c + 1 < 16 then
                      .jump 225 (kencB225Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i (c + 1)) regs
                    else
                      .jump 226 (kencB226Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i) regs)
            225 (kencB225Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i c) regs
            [.init baseU .full uSlice, .init baseZ dqZ z4,
             .init (envCtx.symAddr 39) .discarded cst16_off2730Atom.bytes]
            arm64BufRawSem := by
          apply bufReaches_keptAllocaPlan
          have hBlk : mlkemV5KyberEnc_l1.blocks[225]? = some blk225 := rfl
          have hOps : blk225.ops = .pure (.bin .add .w64) [19, 4] :: blk225.ops.drop 1 := rfl
          have hTerm : blk225.term = .condBr 0
            225 [71, 70, 69, 1, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50,
                 35, 48, 47, 46, 45]
            226 [71, 70, 69, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 37, 56, 55, 54, 52, 51, 50,
                 48, 47, 46, 45] := rfl
          refine bufReaches_step_blk hBlk ?_
          rw [hOps, List.map_cons]
          refine buf_step_pure_val (v := .int .w64 baseZ) rfl ?_
          have hT := step225Tail_eq
            (.val (.int .w64 (envCtx.symAddr 38 &&& 18446744073709547520#64)))
            (.val (.int .w64 20159#64))
            (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (28912 + 512 * i))))
            (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (26832 + 512 * i))))
            (.val (.int .w64 (ab 0 + 10800#64)))
            (.val (.int .w64 zetasPtr))
            (.val (.int .w64 (ab 0 + 28896#64)))
            (.val (.int .w64 1441#64))
            (.val (.int .w64 55457#64))
            (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 512 * i))))
            (.val (.int .w64 x29Val))
            (.val (.v128 0#128))
            (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i))))
            (.val (.v128 kencV11))
            (.val (.v128 (dup8x16 20159#16)))
            (.val (.int .w64 (BitVec.ofNat 64 (512 * i + 16))))
            (.val (.int .w64 (BitVec.ofNat 64 (i + 1))))
            (.val (.int .w64 (ab 0 + 24768#64)))
            (.val (.int .w64 3329#64))
            (.val (.int .w64 62209#64))
            (.val (.int .w64 (ab 0 + 12880#64)))
            (.val (.int .w64 (zetasPtr + 134#64)))
            (BitVec.ofNat 64 (124 - 4 * c)) baseU baseZ (envCtx.symAddr 39) dqZ
            (some uSlice) vLo vHi cst39 z4
          dsimp only [step225Tail] at hT
          simp only [Option.map_eq_some_iff] at hT
          rcases hT with ⟨⟨eEnd, bEnd⟩, hOpsStep, hEq⟩
          dsimp only at hEq
          injection hEq with hcE hR1; injection hR1 with htaE hR2; injection hR2 with heaE hbEnd
          have hBases0 : ∀ k sb,
              ([{ base := baseU, len := 32, constBytes := some uSlice, chunk16 := some (fun k => if k == 0 then vLo else vHi) },
                { base := baseZ, len := 4, dq := dqZ, constBytes := some z4 },
                { base := envCtx.symAddr 39, len := 16, dq := .discarded, constBytes := some cst16_off2730Atom.bytes, chunk16 := some (fun _ => cst39) }] : List SymBuf)[k]? = some sb →
              sb.base = bases k := by
            intro k sb hk
            match k with
            | 0 => simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk; rfl
            | 1 => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk; rfl
            | 2 => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk; rfl
            | _ + 3 => simp at hk
          have hMatch0 : SymBufsMatch
              [{ base := baseU, len := 32, constBytes := some uSlice, chunk16 := some (fun k => if k == 0 then vLo else vHi) },
               { base := baseZ, len := 4, dq := dqZ, constBytes := some z4 },
               { base := envCtx.symAddr 39, len := 16, dq := .discarded, constBytes := some cst16_off2730Atom.bytes, chunk16 := some (fun _ => cst39) }]
              [.init baseU .full uSlice, .init baseZ dqZ z4,
               .init (envCtx.symAddr 39) .discarded cst16_off2730Atom.bytes] := by
            refine symBufsMatch_cons ?_ (symBufsMatch_cons ?_ (symBufsMatch_cons ?_ symBufsMatch_nil))
            · have hM := SymBuf.Matches.init_chunk16 (base := baseU) (dq := .full) (bs := uSlice)
                (f := fun k => if k == 0 then vLo else vHi)
                (by dsimp only [uSlice]; rw [List.length_append, enc128_length, enc128_length]; omega)
                (fun k hk => by
                  dsimp only [uSlice] at hk ⊢
                  rw [List.length_append, enc128_length, enc128_length] at hk
                  match k with
                  | 0 =>
                      simp only [Nat.mul_zero, List.drop_zero, beq_self_eq_true, ↓reduceIte]
                      rw [List.take_append_of_le_length (by rw [enc128_length]),
                          List.take_of_length_le (by rw [enc128_length])]
                  | 1 =>
                      simp only [Nat.mul_one, show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
                      rw [List.drop_append, List.drop_of_length_le (by rw [enc128_length]), List.nil_append,
                          enc128_length, Nat.sub_self, List.drop_zero,
                          List.take_of_length_le (by rw [enc128_length])]
                  | _ + 2 => omega)
              have hLenUS : uSlice.length = 32 := by
                dsimp only [uSlice]; rw [List.length_append, enc128_length, enc128_length]
              simpa only [hLenUS] using hM
            · have hLenZ : z4.length = 4 := by
                dsimp only [z4]; rw [List.length_take, List.length_drop, hZLen]; omega
              simpa only [hLenZ] using (SymBuf.Matches.init_constBytes (base := baseZ) (dq := dqZ) (bs := z4) (by omega))
            · have hLen39 : cst16_off2730Atom.bytes.length = 16 := by decide
              have hM := SymBuf.Matches.init_chunk16 (base := envCtx.symAddr 39) (dq := .discarded)
                (bs := cst16_off2730Atom.bytes) (f := fun _ => cst39)
                (by rw [hLen39]; omega)
                (fun k hk => by
                  rw [hLen39] at hk
                  have hk0 : k = 0 := by omega
                  subst hk0; simp only [Nat.mul_zero]
                  exact drop_take16_eq_encodeLE_word128 (bs := cst16_off2730Atom.bytes) (off := 0) (by omega))
              simpa only [hLen39] using hM
          have hEnv0 :
              (.ptr 1 0 ::
                ([.val (.int .w64 (envCtx.symAddr 38 &&& 18446744073709547520#64)),
                  .val (.int .w64 20159#64),
                  .ptrPage 2 0,
                  .ptr 0 16,
                  .val (.int .w64 (ab 0 + BitVec.ofNat 64 (28912 + 512 * i))),
                  .val (.int .w64 (ab 0 + BitVec.ofNat 64 (26832 + 512 * i))),
                  .val (.int .w64 (ab 0 + 10800#64)),
                  .val (.int .w64 zetasPtr),
                  .val (.int .w64 (ab 0 + 28896#64)),
                  .val (.int .w64 1441#64),
                  .val (.int .w64 55457#64),
                  .val (.int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 512 * i))),
                  .val (.int .w64 x29Val),
                  .val (.v128 0#128),
                  .val (.int .w64 (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i))),
                  .val (.v128 kencV11),
                  .val (.v128 (dup8x16 20159#16)),
                  .val (.v128 (dup8x16 3329#16)),
                  .val (.v128 (dup8x16 62209#16)),
                  .val (.int .w64 (BitVec.ofNat 64 (512 * i + 16))),
                  .val (.int .w64 (BitVec.ofNat 64 (i + 1))),
                  .val (.int .w64 (ab 0 + 24768#64)),
                  .val (.int .w64 (BitVec.ofNat 64 (124 - 4 * c))),
                  .val (.int .w64 3329#64),
                  .val (.int .w64 62209#64),
                  .val (.int .w64 (ab 0 + 12880#64)),
                  .val (.int .w64 (zetasPtr + 134#64))] : List SymVal).reverse).map (SymVal.eval bases) =
              .int .w64 baseZ :: (kencB225Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i c).reverse := by
            simp only [kencB225Args, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
              List.map_cons, List.map_nil, SymVal.eval, bases, BitVec.add_zero, hU16]
          rw [← hEnv0]
          refine bufFuncMReaches_of_stepOpsRFast (bases := bases) (rawIdx := 99) hBases0
            (fun s sv hs => by
              split at hs
              · cases hs; simp only [SymVal.eval, bases]; congr 2; exact (beq_iff_eq.mp ‹_›).symm
              · cases hs)
            rfl (fun _ _ _ h => by cases h) hOpsStep hMatch0 fun mEnd hMEnd => ?_
          rw [hbEnd] at hMEnd
          rcases symBufsMatch_cons_elim hMEnd with ⟨cU, mR1, rfl, hMU, hMR1⟩
          rcases symBufsMatch_cons_elim hMR1 with ⟨cZ, mR2, rfl, hMZ, hMR2⟩
          rcases symBufsMatch_cons_elim hMR2 with ⟨c39, mR3, rfl, hM39, hMR3⟩
          have hNil := symBufsMatch_nil_elim hMR3; subst hNil
          rcases hMU with ⟨uEnd, rfl, hLenU, _, _, hC16U, _, _⟩
          rcases hMZ with ⟨zEnd, rfl, _, _, hConstZ, _, _, _⟩
          rcases hM39 with ⟨r39End, rfl, _, _, hConst39, _, _, _⟩
          have hzEndEq : zEnd = z4 := hConstZ _ rfl; subst zEnd
          have hr39EndEq : r39End = cst16_off2730Atom.bytes := hConst39 _ rfl; subst r39End
          have huEndEq : uEnd = enc128 (v2 ⟨2 * c, by omega⟩) ++ enc128 (v2 ⟨2 * c + 1, by omega⟩) := by
            apply list_eq_of_chunks16 (n := 2) hLenU (by rw [List.length_append, enc128_length, enc128_length])
            intro j hj
            match j with
            | 0 =>
                have h0 := (hC16U 0 _ rfl).2.2
                simp only [Nat.mul_zero]
                rw [h0]
                change enc128 (hwLayer4Pair225 vLo vHi zTbl).1 = _
                rw [hPairEq, List.drop_zero, List.take_append_of_le_length (by rw [enc128_length]),
                    List.take_of_length_le (by rw [enc128_length])]
            | 1 =>
                have h1 := (hC16U 16 _ rfl).2.2
                simp only [Nat.mul_one]
                rw [h1]
                change enc128 (hwLayer4Pair225 vLo vHi zTbl).2 = _
                rw [hPairEq, List.drop_append, List.drop_of_length_le (by rw [enc128_length]), List.nil_append,
                    enc128_length, Nat.sub_self, List.drop_zero,
                    List.take_of_length_le (by rw [enc128_length])]
            | _ + 2 => omega
          dsimp only; rw [huEndEq]
          rw [hTerm]
          refine bufFuncMReaches_condBr_sym (cond := decide (c + 1 < 16)) ?_ ?_
          · rw [hcE]; dsimp only [SymVal.eval]; exact congrArg Val.bool hCond
          · by_cases hlt : c + 1 < 16
            · simp only [hlt, decide_true, ↓reduceIte]
              refine BufReaches.done _ _ _ _ ⟨rfl, ?_⟩
              rw [htaE]
              simp only [kencB225Args, List.map_cons, List.map_nil, SymVal.eval, bases, BitVec.add_zero, hU48, hZSub]
            · simp only [hlt, decide_false, ↓reduceIte]
              refine BufReaches.done _ _ _ _ ⟨rfl, ?_⟩
              rw [heaE]
              simp only [kencB226Args, List.map_cons, List.map_nil, SymVal.eval, bases, BitVec.add_zero]
              rfl
        have hPre :
            (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full cur ∗
             ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
             ptsTo (envCtx.symAddr 39) .discarded cst16_off2730Atom.bytes ∗ F) ⊢
            (interpBufMem arm64V4Arch.logic
              [.init baseU .full uSlice, .init baseZ dqZ z4,
               .init (envCtx.symAddr 39) .discarded cst16_off2730Atom.bytes] ∗
             (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full (cur.take (32 * c)) ∗
              ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i) + BitVec.ofNat 64 (32 * c + 32)) .full (cur.drop (32 * c + 32)) ∗
              ptsTo zetasPtr dqZ (lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.take (124 - 4 * c)) ∗
              ptsTo (zetasPtr + BitVec.ofNat 64 (124 - 4 * c + 4)) dqZ
                (lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.drop (124 - 4 * c + 4)) ∗ F)) := by
          rw [ptsTo_focus_slice (bs := cur) (32 * c) 32 (by omega) (by omega) (by rw [hCurLen]; exact hUva),
              ptsTo_focus_slice (bs := lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes) (124 - 4 * c) 4 (by omega) (by omega) (by rw [hZLen]; exact hZva),
              hSliceU]
          simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp, baseU, baseZ, z4]
          sep_perm
        refine Entails.trans hPre ?_
        refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_kyberEnc hStep ?_
          (fun _ _ _ h => by rcases h with ⟨_, h⟩; split at h <;> cases h)
        intro nb nvs regs' mEnd ⟨hmEnd, hOut⟩
        subst hmEnd
        have hPost :
            (interpBufMem arm64V4Arch.logic
              [.init baseU .full (enc128 (v2 ⟨2 * c, by omega⟩) ++ enc128 (v2 ⟨2 * c + 1, by omega⟩)),
               .init baseZ dqZ z4,
               .init (envCtx.symAddr 39) .discarded cst16_off2730Atom.bytes] ∗
             (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full (cur.take (32 * c)) ∗
              ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i) + BitVec.ofNat 64 (32 * c + 32)) .full (cur.drop (32 * c + 32)) ∗
              ptsTo zetasPtr dqZ (lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.take (124 - 4 * c)) ∗
              ptsTo (zetasPtr + BitVec.ofNat 64 (124 - 4 * c + 4)) dqZ
                (lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.drop (124 - 4 * c + 4)) ∗ F)) ⊢
            (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full
                ((vec32ToBytes v2).take (32 * (c + 1)) ++ (vec32ToBytes v1).drop (32 * (c + 1))) ∗
             ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
             ptsTo (envCtx.symAddr 39) .discarded cst16_off2730Atom.bytes ∗ F) := by
          have hPreU : (cur.take (32 * c)).length = 32 * c := by rw [List.length_take, hCurLen]; omega
          have hMidU : (enc128 (v2 ⟨2 * c, by omega⟩) ++ enc128 (v2 ⟨2 * c + 1, by omega⟩)).length = 32 := by
            rw [List.length_append, enc128_length, enc128_length]
          have hSufU : (cur.drop (32 * c + 32)).length = 512 - (32 * c + 32) := by
            rw [List.length_drop, hCurLen]
          have hUU := ptsTo_unfocus_slice (base := ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) (dq := .full)
            (pre := cur.take (32 * c))
            (mid := enc128 (v2 ⟨2 * c, by omega⟩) ++ enc128 (v2 ⟨2 * c + 1, by omega⟩))
            (suf := cur.drop (32 * c + 32))
            (by rw [hPreU, hMidU, hSufU]; omega)
          rw [hPreU, hMidU, vec32ToBytes_prefix_step v2 v1 c hc] at hUU
          have hUZ := ptsTo_unfocus_slice (base := zetasPtr) (dq := dqZ)
            (pre := lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.take (124 - 4 * c))
            (mid := z4)
            (suf := lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.drop (124 - 4 * c + 4))
            (by dsimp only [z4]; rw [List.length_take, List.length_take, List.length_drop, List.length_drop, hZLen]
                have : min (124 - 4 * c) 256 + min 4 (256 - (124 - 4 * c)) + (256 - (124 - 4 * c + 4)) = 256 := by omega
                rw [this]; exact hZva)
          have hPreZ : (lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.take (124 - 4 * c)).length = 124 - 4 * c := by
            rw [List.length_take, hZLen]; omega
          have hMidZ : z4.length = 4 := by dsimp only [z4]; rw [List.length_take, List.length_drop, hZLen]; omega
          have hZJoin :
              lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.take (124 - 4 * c) ++ z4 ++
                lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.drop (124 - 4 * c + 4) =
              lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes := by
            dsimp only [z4]; rw [← List.take_add, List.take_append_drop]
          rw [hPreZ, hMidZ, hZJoin] at hUZ
          rw [← hUU, ← hUZ]
          simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp, baseU, baseZ]
          sep_perm
        refine Entails.trans hPost ?_
        by_cases hlt : c + 1 < 16
        · simp only [hlt, ↓reduceIte] at hOut
          cases hOut
          exact ih (c + 1) (by omega) (by omega)
        · simp only [hlt, ↓reduceIte] at hOut
          cases hOut
          have hc15 : c + 1 = 16 := by omega
          rw [hc15, show 32 * 16 = 512 by omega,
              List.take_of_length_le (by rw [vec32ToBytes_length]),
              List.drop_of_length_le (by rw [vec32ToBytes_length]), List.append_nil]
          exact hNext
  have hInit := hLoop 16 0 (by omega) (by omega)
  simpa only [Nat.mul_zero, List.take_zero, List.drop_zero, List.nil_append] using hInit

private theorem b222_to_b226_step
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetasPtr x29Val : BitVec 64} {dqZ : Dfrac} {i : Nat}
    {v0 : Fin 32 → BitVec 128} {sp2000 : List (BitVec 8)}
    {regs : RegEnv} {F : SepProp}
    (hi : i < 4)
    (hAb : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hZva : zetasPtr.toNat + 256 ≤ 2 ^ 64)
    (hSp2000Len : sp2000.length = 16)
    (hZLen : lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.length = 256)
    (hNext :
      (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full
          (vec32ToBytes (kencStage2Vecs (kencStage1Vecs v0))) ∗
       ptsTo (ab 0 + 2000#64) .full (enc128 (word128OfBytesLE cst16_off2720Atom.bytes 0)) ∗
       ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
       ptsTo (envCtx.symAddr 38) .discarded cst16_off2720Atom.bytes ∗
       ptsTo (envCtx.symAddr 39) .discarded cst16_off2730Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 226
        (kencB226Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i) regs) :
    (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full (vec32ToBytes v0) ∗
     ptsTo (ab 0 + 2000#64) .full sp2000 ∗
     ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
     ptsTo (envCtx.symAddr 38) .discarded cst16_off2720Atom.bytes ∗
     ptsTo (envCtx.symAddr 39) .discarded cst16_off2730Atom.bytes ∗ F) ⊢
    arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 222
      (kencB222Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i) regs := by
  have hS222 := step222_eq
    (.val (.int .w64 (envCtx.symAddr 38 &&& 18446744073709547520#64)))
    (.val (.int .w64 20159#64))
    (.val (.int .w64 (envCtx.symAddr 39 &&& 18446744073709547520#64)))
    (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (26832 + 512 * i))))
    (.val (.int .w64 (ab 0 + 10800#64)))
    (.val (.int .w64 zetasPtr))
    (.val (.int .w64 (ab 0 + 28896#64)))
    (.val (.int .w64 1441#64))
    (.val (.int .w64 55457#64))
    (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 512 * i))))
    (.val (.int .w64 x29Val))
    (.val (.v128 0#128))
    (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i))))
    (.val (.v128 kencV11))
    (.val (.v128 kencV23))
    (.val (.v128 (dup8x16 3329#16)))
    (.val (.v128 (dup8x16 62209#16)))
    (.val (.int .w64 (BitVec.ofNat 64 (512 * i + 16))))
    (.val (.int .w64 (BitVec.ofNat 64 (i + 1))))
    (.val (.int .w64 (ab 0 + 24768#64)))
    (.val (.int .w64 3329#64))
    (.val (.int .w64 62209#64))
    (.val (.int .w64 (ab 0 + 12880#64)))
    (.val (.int .w64 (zetasPtr + 134#64)))
    (ab 0 + BitVec.ofNat 64 (28912 + 512 * i))
  have hR222 : BufReaches (promoteFn mlkemV5KyberEnc_l1 kyberEncPlan) envCtx.symAddr ab cfg.tlsBase
      (fun out m' =>
        m' = [] ∧
        out = .jump 223 (kencB223Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i 0) regs)
      222 (kencB222Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i) regs [] arm64BufRawSem := by
    apply bufReaches_keptAllocaPlan
    refine bufReaches_of_stepBlockBrR (bases := fun _ => ab 0) (rawIdx := 99)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl (fun _ _ _ h => by cases h)
      hS222 symBufsMatch_nil fun m1 hM1 => ?_
    have hNil := symBufsMatch_nil_elim hM1; subst hNil
    refine BufReaches.done _ _ _ _ ⟨rfl, ?_⟩
    simp only [kencB223Args, List.map_cons, List.map_nil, SymVal.eval, BitVec.zero_or, Nat.mul_zero,
      Nat.add_zero, Nat.sub_zero]
  have hPre222 :
      (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full (vec32ToBytes v0) ∗
       ptsTo (ab 0 + 2000#64) .full sp2000 ∗
       ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
       ptsTo (envCtx.symAddr 38) .discarded cst16_off2720Atom.bytes ∗
       ptsTo (envCtx.symAddr 39) .discarded cst16_off2730Atom.bytes ∗ F) ⊢
      (interpBufMem arm64V4Arch.logic [] ∗
       (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full (vec32ToBytes v0) ∗
        ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
        ptsTo (envCtx.symAddr 38) .discarded cst16_off2720Atom.bytes ∗
        (ptsTo (ab 0 + 2000#64) .full sp2000 ∗
         ptsTo (envCtx.symAddr 39) .discarded cst16_off2730Atom.bytes ∗ F))) := by
    simp only [interpBufMem_arm64_nil, emp_sepConj]; sep_perm
  refine Entails.trans hPre222 ?_
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_kyberEnc hR222 ?_
    (fun _ _ _ h => by rcases h with ⟨_, h⟩; cases h)
  intro nb nvs regs' m1 ⟨hm1, hOut⟩; subst hm1; cases hOut
  simp only [interpBufMem_arm64_nil, emp_sepConj]
  refine b223_loop hi hAb hZva hZLen ?_
  let cst38 := word128OfBytesLE cst16_off2720Atom.bytes 0
  have hS224 := step224_eq
    (.val (.int .w64 (envCtx.symAddr 38 &&& 18446744073709547520#64)))
    (.val (.int .w64 20159#64))
    (.val (.int .w64 (envCtx.symAddr 39 &&& 18446744073709547520#64)))
    (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (26832 + 512 * i))))
    (.val (.int .w64 (ab 0 + 10800#64)))
    (.val (.int .w64 zetasPtr))
    (.val (.int .w64 (ab 0 + 28896#64)))
    (.val (.int .w64 1441#64))
    (.val (.int .w64 55457#64))
    (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 512 * i))))
    (.val (.int .w64 x29Val))
    (.val (.v128 0#128))
    (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i))))
    (.val (.v128 kencV11))
    (.val (.v128 (dup8x16 20159#16)))
    (.val (.v128 (dup8x16 3329#16)))
    (.val (.v128 (dup8x16 62209#16)))
    (.val (.int .w64 (BitVec.ofNat 64 (512 * i + 16))))
    (.val (.int .w64 (BitVec.ofNat 64 (i + 1))))
    (.val (.int .w64 (ab 0 + 24768#64)))
    (.val (.int .w64 3329#64))
    (.val (.int .w64 62209#64))
    (.val (.int .w64 (ab 0 + 12880#64)))
    (.val (.int .w64 (zetasPtr + 134#64)))
    (ab 0 + BitVec.ofNat 64 (28912 + 512 * i)) (ab 0 + 2000#64) cst38
  have hR224 : BufReaches (promoteFn mlkemV5KyberEnc_l1 kyberEncPlan) envCtx.symAddr ab cfg.tlsBase
      (fun out m' =>
        m' = [.init (ab 0 + 2000#64) .full (enc128 cst38)] ∧
        out = .jump 225 (kencB225Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i 0) regs)
      224 (kencB224Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i) regs
      [.init (ab 0 + 2000#64) .full sp2000] arm64BufRawSem := by
    apply bufReaches_keptAllocaPlan
    let bases24 : Nat → BitVec 64 := fun k => match k with | 0 => ab 0 + 2000#64 | _ => ab 0
    refine bufReaches_of_stepBlockBrR (bases := bases24) (rawIdx := 99)
      (fun k sb hk => by
        match k with
        | 0 => simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk; rfl
        | _ + 1 => simp at hk)
      (fun _ _ h => by cases h) rfl
      (fun st ln bi hm => by simp at hm; rcases hm with ⟨rfl, rfl, rfl⟩; rfl)
      hS224
      (symBufsMatch_cons (by have h := SymBuf.Matches.init_scratch (base := ab 0 + 2000#64) (bs := sp2000) (by omega); simpa only [hSp2000Len] using h)
        symBufsMatch_nil)
      fun m2 hM2 => ?_
    rcases symBufsMatch_cons_elim hM2 with ⟨cSp, mR, rfl, hMSp, hMR⟩
    have hNil := symBufsMatch_nil_elim hMR; subst hNil
    rcases hMSp with ⟨spEnd, rfl, hLenSp, _, _, hC16Sp, _, _⟩
    have hSpEq : spEnd = enc128 cst38 := by
      have h0 := (hC16Sp 0 _ rfl).2.2
      rw [List.drop_zero, List.take_of_length_le (by rw [hLenSp])] at h0
      exact h0
    subst spEnd
    refine BufReaches.done _ _ _ _ ⟨rfl, ?_⟩
    simp only [kencB225Args, List.map_cons, List.map_nil, SymVal.eval, BitVec.zero_or, Nat.mul_zero,
      Nat.add_zero, Nat.sub_zero]
  have hPre224 :
      (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full (vec32ToBytes (kencStage1Vecs v0)) ∗
       ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
       ptsTo (envCtx.symAddr 38) .discarded cst16_off2720Atom.bytes ∗
       (ptsTo (ab 0 + 2000#64) .full sp2000 ∗
        ptsTo (envCtx.symAddr 39) .discarded cst16_off2730Atom.bytes ∗ F)) ⊢
      (interpBufMem arm64V4Arch.logic [.init (ab 0 + 2000#64) .full sp2000] ∗
       (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full (vec32ToBytes (kencStage1Vecs v0)) ∗
        ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
        ptsTo (envCtx.symAddr 39) .discarded cst16_off2730Atom.bytes ∗
        (ptsTo (envCtx.symAddr 38) .discarded cst16_off2720Atom.bytes ∗ F))) := by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; sep_perm
  refine Entails.trans hPre224 ?_
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_kyberEnc hR224 ?_
    (fun _ _ _ h => by rcases h with ⟨_, h⟩; cases h)
  intro nb2 nvs2 regs2 m2 ⟨hm2, hOut2⟩; subst hm2; cases hOut2
  have hPost224 :
      (interpBufMem arm64V4Arch.logic [.init (ab 0 + 2000#64) .full (enc128 cst38)] ∗
       (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full (vec32ToBytes (kencStage1Vecs v0)) ∗
        ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
        ptsTo (envCtx.symAddr 39) .discarded cst16_off2730Atom.bytes ∗
        (ptsTo (envCtx.symAddr 38) .discarded cst16_off2720Atom.bytes ∗ F))) ⊢
      (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full (vec32ToBytes (kencStage1Vecs v0)) ∗
       ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
       ptsTo (envCtx.symAddr 39) .discarded cst16_off2730Atom.bytes ∗
       (ptsTo (ab 0 + 2000#64) .full (enc128 cst38) ∗
        ptsTo (envCtx.symAddr 38) .discarded cst16_off2720Atom.bytes ∗ F)) := by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; sep_perm
  refine Entails.trans hPost224 ?_
  refine b225_loop hi hAb hZva hZLen ?_
  refine Entails.trans ?_ hNext
  sep_perm

/-! ## 7. Part A InvNTT Tail Stages 3..8 (`b226..b247 → b248`) -/

private inductive InvExpr where
  | var (stage idx : Nat)
  | dup16 (v : BitVec 16)
  | cst39
  | add (a b : InvExpr)
  | sub (a b : InvExpr)
  | mul (a b : InvExpr)
  | sqdmulh (a b : InvExpr)
  | mla (acc a b : InvExpr)
  | sshr1 (a : InvExpr)
  | sshr11 (a : InvExpr)
  deriving DecidableEq

private inductive InvVal where
  | tag (id : Nat)
  | c32 (v : BitVec 32)
  | c64 (v : BitVec 64)
  | ptrU (off : Nat)
  | ptrSp (off : Nat)
  | vec (e : InvExpr)
  deriving DecidableEq

private def invConst128To16? (v : BitVec 128) : Option (BitVec 16) :=
  if v == 1048859969757069804220670949892686026#128 then some 202#16
  else if v == 323002139300386343124531078118684750591#128 then some 62207#16
  else if v == 339223122199005581086834919937817182003#128 then some 65331#16
  else if v == 339399662985994394816258201186809020245#128 then some 65365#16
  else if v == 339612550405598552548798040340005060478#128 then some 65406#16
  else if v == 5316993114016037027336470557871834112#128 then some 1024#16
  else if v == 945012447998944081030505509309251766#128 then some 182#16
  else none

private theorem invConst128To16?_sound {v : BitVec 128} {x : BitVec 16}
    (h : invConst128To16? v = some x) : dup8x16 x = v := by
  unfold invConst128To16? at h
  split at h
  · rename_i h1; cases h; rw [beq_iff_eq.mp h1]; decide +kernel
  split at h
  · rename_i h1; cases h; rw [beq_iff_eq.mp h1]; decide +kernel
  split at h
  · rename_i h1; cases h; rw [beq_iff_eq.mp h1]; decide +kernel
  split at h
  · rename_i h1; cases h; rw [beq_iff_eq.mp h1]; decide +kernel
  split at h
  · rename_i h1; cases h; rw [beq_iff_eq.mp h1]; decide +kernel
  split at h
  · rename_i h1; cases h; rw [beq_iff_eq.mp h1]; decide +kernel
  split at h
  · rename_i h1; cases h; rw [beq_iff_eq.mp h1]; decide +kernel
  cases h

private def invStageVec (v2 : Fin 32 → BitVec 128) : Nat → Vec32
  | 2 => Vec32.ofFn v2
  | 3 => hwStage3 (Vec32.ofFn v2)
  | 4 => hwStage4 (hwStage3 (Vec32.ofFn v2))
  | 5 => hwStage5 (hwStage4 (hwStage3 (Vec32.ofFn v2)))
  | 6 => hwStage6 (hwStage5 (hwStage4 (hwStage3 (Vec32.ofFn v2))))
  | 7 => hwStage7 (hwStage6 (hwStage5 (hwStage4 (hwStage3 (Vec32.ofFn v2)))))
  | _ => hwStage8Barrett (hwStage7 (hwStage6 (hwStage5 (hwStage4 (hwStage3 (Vec32.ofFn v2))))))

private def InvExpr.eval (v2 : Fin 32 → BitVec 128) : InvExpr → BitVec 128
  | .var st idx => if h : idx < 32 then (invStageVec v2 st).get ⟨idx, h⟩ else 0#128
  | .dup16 x => dup8x16 x
  | .cst39 => word128OfBytesLE cst16_off2730Atom.bytes 0
  | .add a b => simdAdd8h (a.eval v2) (b.eval v2)
  | .sub a b => simdSub8h (a.eval v2) (b.eval v2)
  | .mul a b => simdMul8h (a.eval v2) (b.eval v2)
  | .sqdmulh a b => simdSqdmulh8h (a.eval v2) (b.eval v2)
  | .mla acc a b => simdMla8h (acc.eval v2) (a.eval v2) (b.eval v2)
  | .sshr1 a => simdSshr8h (a.eval v2) 1
  | .sshr11 a => simdSshr8h (a.eval v2) 11

private def normInvAdd (x y : InvExpr) : InvExpr :=
  match x, y with
  | .var 2 a, .var 2 b =>
      if a % 2 = 0 ∧ b = a + 1 ∧ a < 32 then .var 3 a else .add x y
  | _, _ => .add x y

private def matchMontLhs : InvExpr → Option (Nat × Nat × Nat × Nat × BitVec 16)
  | .sshr1 (.sqdmulh (.sub (.var st b) (.var st2 a)) (.dup16 z)) => some (st, st2, a, b, z)
  | _ => none

private def matchMontRhs : InvExpr → Option (Nat × Nat × Nat × Nat × BitVec 16)
  | .sshr1 (.sqdmulh (.mul (.sub (.var st b) (.var st2 a)) (.dup16 ztw)) (.dup16 w)) =>
      if w = 3329#16 then some (st, st2, a, b, ztw) else none
  | _ => none

private def normInvSub (x y : InvExpr) : InvExpr :=
  let dflt := InvExpr.sub x y
  match matchMontLhs x, matchMontRhs y with
  | some (st, st2, a, b, z), some (st3, st4, a', b', ztw) =>
      if st = st2 ∧ st = st3 ∧ st = st4 ∧ a = a' ∧ b = b' then
        match st with
        | 2 => if a % 2 = 0 ∧ b = a + 1 ∧ a < 32 ∧
                  z = hwMontZeta (31 - a / 2) ∧ ztw = hwMontZetaTw (31 - a / 2) then .var 3 (a + 1) else dflt
        | 3 => if a % 4 < 2 ∧ b = a + 2 ∧ a < 32 ∧
                  z = hwMontZeta (15 - a / 4) ∧ ztw = hwMontZetaTw (15 - a / 4) then .var 4 (a + 2) else dflt
        | 4 => if a % 8 < 4 ∧ b = a + 4 ∧ a < 32 ∧
                  z = hwMontZeta (7 - a / 8) ∧ ztw = hwMontZetaTw (7 - a / 8) then .var 5 (a + 4) else dflt
        | 5 => if a % 16 < 8 ∧ b = a + 8 ∧ a < 32 ∧
                  z = hwMontZeta (3 - a / 16) ∧ ztw = hwMontZetaTw (3 - a / 16) then .var 6 (a + 8) else dflt
        | 6 => if a < 16 ∧ b = a + 16 ∧
                  z = hwMontZeta 1 ∧ ztw = hwMontZetaTw 1 then .var 7 (a + 16) else dflt
        | _ => dflt
      else dflt
  | _, _ => dflt

private def matchBarrettMid : InvExpr → Option InvExpr
  | .sshr11 (.add (.sqdmulh e (.dup16 w1)) (.dup16 w2)) =>
      if w1 = 20159#16 ∧ w2 = 1024#16 then some e else none
  | _ => none

private def normInvMla (acc x y : InvExpr) : InvExpr :=
  let dflt := InvExpr.mla acc x y
  if y = .dup16 62207#16 then
    match matchBarrettMid x with
    | some e =>
        if acc = e then
          match acc with
          | .add (.var st b) (.var st2 a) =>
              if st = st2 then
                match st with
                | 3 => if a % 4 < 2 ∧ b = a + 2 ∧ a < 32 then .var 4 a else dflt
                | 4 => if a % 8 < 4 ∧ b = a + 4 ∧ a < 32 then .var 5 a else dflt
                | 5 => if a % 16 < 8 ∧ b = a + 8 ∧ a < 32 then .var 6 a else dflt
                | 6 => if a < 16 ∧ b = a + 16 then .var 7 a else dflt
                | _ => dflt
              else dflt
          | .var st a => if st = 7 ∧ a < 32 then .var 8 a else dflt
          | _ => dflt
        else dflt
    | none => dflt
  else dflt

private def normInv (e : InvExpr) : InvExpr :=
  match e with
  | .add x y => normInvAdd x y
  | .sub x y => normInvSub x y
  | .mla acc x y => normInvMla acc x y
  | _ => e

private theorem normInv_stage3_add (s : Vec32) (a : Nat) (h1 : a % 2 = 0) (h2 : a < 32) :
    (hwStage3 s).get ⟨a, h2⟩ = simdAdd8h (s.get ⟨a, h2⟩) (s.get ⟨a + 1, by omega⟩) := by
  match a with
  | 0 | 2 | 4 | 6 | 8 | 10 | 12 | 14 | 16 | 18 | 20 | 22 | 24 | 26 | 28 | 30 => rfl
  | 1 | 3 | 5 | 7 | 9 | 11 | 13 | 15 | 17 | 19 | 21 | 23 | 25 | 27 | 29 | 31 => omega
  | _ + 32 => omega

private theorem normInv_stage3_sub (s : Vec32) (a : Nat) (h1 : a % 2 = 0) (h2 : a < 32) :
    (hwStage3 s).get ⟨a + 1, by omega⟩ =
      hwMontMulTwisted8h (simdSub8h (s.get ⟨a + 1, by omega⟩) (s.get ⟨a, h2⟩)) (31 - a / 2) := by
  match a with
  | 0 | 2 | 4 | 6 | 8 | 10 | 12 | 14 | 16 | 18 | 20 | 22 | 24 | 26 | 28 | 30 => rfl
  | 1 | 3 | 5 | 7 | 9 | 11 | 13 | 15 | 17 | 19 | 21 | 23 | 25 | 27 | 29 | 31 => omega
  | _ + 32 => omega

private theorem normInv_stage4_add (s : Vec32) (a : Nat) (h1 : a % 4 < 2) (h2 : a < 32) :
    (hwStage4 s).get ⟨a, h2⟩ = hwBarrett8h (simdAdd8h (s.get ⟨a + 2, by omega⟩) (s.get ⟨a, h2⟩)) := by
  match a with
  | 0 | 1 | 4 | 5 | 8 | 9 | 12 | 13 | 16 | 17 | 20 | 21 | 24 | 25 | 28 | 29 => rfl
  | 2 | 3 | 6 | 7 | 10 | 11 | 14 | 15 | 18 | 19 | 22 | 23 | 26 | 27 | 30 | 31 => omega
  | _ + 32 => omega

private theorem normInv_stage4_sub (s : Vec32) (a : Nat) (h1 : a % 4 < 2) (h2 : a < 32) :
    (hwStage4 s).get ⟨a + 2, by omega⟩ =
      hwMontMulTwisted8h (simdSub8h (s.get ⟨a + 2, by omega⟩) (s.get ⟨a, h2⟩)) (15 - a / 4) := by
  match a with
  | 0 | 1 | 4 | 5 | 8 | 9 | 12 | 13 | 16 | 17 | 20 | 21 | 24 | 25 | 28 | 29 => rfl
  | 2 | 3 | 6 | 7 | 10 | 11 | 14 | 15 | 18 | 19 | 22 | 23 | 26 | 27 | 30 | 31 => omega
  | _ + 32 => omega

private theorem normInv_stage5_add (s : Vec32) (a : Nat) (h1 : a % 8 < 4) (h2 : a < 32) :
    (hwStage5 s).get ⟨a, h2⟩ = hwBarrett8h (simdAdd8h (s.get ⟨a + 4, by omega⟩) (s.get ⟨a, h2⟩)) := by
  match a with
  | 0 | 1 | 2 | 3 | 8 | 9 | 10 | 11 | 16 | 17 | 18 | 19 | 24 | 25 | 26 | 27 => rfl
  | 4 | 5 | 6 | 7 | 12 | 13 | 14 | 15 | 20 | 21 | 22 | 23 | 28 | 29 | 30 | 31 => omega
  | _ + 32 => omega

private theorem normInv_stage5_sub (s : Vec32) (a : Nat) (h1 : a % 8 < 4) (h2 : a < 32) :
    (hwStage5 s).get ⟨a + 4, by omega⟩ =
      hwMontMulTwisted8h (simdSub8h (s.get ⟨a + 4, by omega⟩) (s.get ⟨a, h2⟩)) (7 - a / 8) := by
  match a with
  | 0 | 1 | 2 | 3 | 8 | 9 | 10 | 11 | 16 | 17 | 18 | 19 | 24 | 25 | 26 | 27 => rfl
  | 4 | 5 | 6 | 7 | 12 | 13 | 14 | 15 | 20 | 21 | 22 | 23 | 28 | 29 | 30 | 31 => omega
  | _ + 32 => omega

private theorem normInv_stage6_add (s : Vec32) (a : Nat) (h1 : a % 16 < 8) (h2 : a < 32) :
    (hwStage6 s).get ⟨a, h2⟩ = hwBarrett8h (simdAdd8h (s.get ⟨a + 8, by omega⟩) (s.get ⟨a, h2⟩)) := by
  match a with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 => rfl
  | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => omega
  | _ + 32 => omega

private theorem normInv_stage6_sub (s : Vec32) (a : Nat) (h1 : a % 16 < 8) (h2 : a < 32) :
    (hwStage6 s).get ⟨a + 8, by omega⟩ =
      hwMontMulTwisted8h (simdSub8h (s.get ⟨a + 8, by omega⟩) (s.get ⟨a, h2⟩)) (3 - a / 16) := by
  match a with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 => rfl
  | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => omega
  | _ + 32 => omega

private theorem normInv_stage7_add (s : Vec32) (a : Nat) (h : a < 16) :
    (hwStage7 s).get ⟨a, by omega⟩ = hwBarrett8h (simdAdd8h (s.get ⟨a + 16, by omega⟩) (s.get ⟨a, by omega⟩)) := by
  match a with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | _ + 16 => omega

private theorem normInv_stage7_sub (s : Vec32) (a : Nat) (h : a < 16) :
    (hwStage7 s).get ⟨a + 16, by omega⟩ =
      hwMontMulTwisted8h (simdSub8h (s.get ⟨a + 16, by omega⟩) (s.get ⟨a, by omega⟩)) 1 := by
  match a with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | _ + 16 => omega

private theorem normInv_stage8 (s : Vec32) (a : Nat) (h : a < 32) :
    (hwStage8Barrett s).get ⟨a, h⟩ = hwBarrett8h (s.get ⟨a, h⟩) := by
  match a with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => rfl
  | _ + 32 => omega

private theorem normInvAdd_sound (v2 : Fin 32 → BitVec 128) (x y : InvExpr) :
    (normInvAdd x y).eval v2 = (InvExpr.add x y).eval v2 := by
  unfold normInvAdd
  split
  · rename_i a b
    split
    · rename_i h; rcases h with ⟨h1, rfl, h2⟩
      simp only [InvExpr.eval, invStageVec, h2, dite_true, show a + 1 < 32 by omega]
      exact normInv_stage3_add (Vec32.ofFn v2) a h1 h2
    · rfl
  · rfl

private theorem matchBarrettMid_sound {x e : InvExpr} (h : matchBarrettMid x = some e) :
    x = .sshr11 (.add (.sqdmulh e (.dup16 20159#16)) (.dup16 1024#16)) := by
  cases x <;> try cases h
  rename_i a; cases a <;> try cases h
  rename_i b c; cases b <;> try cases h
  rename_i d f; cases f <;> try cases h
  rename_i w1; cases c <;> try cases h
  rename_i w2
  dsimp only [matchBarrettMid] at h
  split at h
  · rename_i hw; rcases hw with ⟨rfl, rfl⟩; cases h; rfl
  · cases h

private theorem normInvMla_sound (v2 : Fin 32 → BitVec 128) (acc x y : InvExpr) :
    (normInvMla acc x y).eval v2 = (InvExpr.mla acc x y).eval v2 := by
  dsimp only [normInvMla]
  split
  · rename_i hy; subst hy
    cases hm : matchBarrettMid x with
    | none => rfl
    | some e =>
        have hxEq := matchBarrettMid_sound hm; subst hxEq
        dsimp only
        split
        · rename_i hae; subst hae
          cases acc with
          | add lhs rhs =>
              cases lhs with
              | var st b =>
                  cases rhs with
                  | var st2 a =>
                      dsimp only
                      split
                      · rename_i hst; subst hst
                        split
                        · split
                          · rename_i h; rcases h with ⟨h1, rfl, h2⟩
                            simp only [InvExpr.eval, invStageVec, h2, dite_true, show a + 2 < 32 by omega]
                            exact normInv_stage4_add (invStageVec v2 3) a h1 h2
                          · rfl
                        · split
                          · rename_i h; rcases h with ⟨h1, rfl, h2⟩
                            simp only [InvExpr.eval, invStageVec, h2, dite_true, show a + 4 < 32 by omega]
                            exact normInv_stage5_add (invStageVec v2 4) a h1 h2
                          · rfl
                        · split
                          · rename_i h; rcases h with ⟨h1, rfl, h2⟩
                            simp only [InvExpr.eval, invStageVec, h2, dite_true, show a + 8 < 32 by omega]
                            exact normInv_stage6_add (invStageVec v2 5) a h1 h2
                          · rfl
                        · split
                          · rename_i h; rcases h with ⟨h1, rfl⟩
                            simp only [InvExpr.eval, invStageVec, dite_true, show a < 32 by omega, show a + 16 < 32 by omega]
                            exact normInv_stage7_add (invStageVec v2 6) a h1
                          · rfl
                        · rfl
                      · rfl
                  | _ => rfl
              | _ => rfl
          | var st a =>
              dsimp only
              split
              · rename_i h; rcases h with ⟨rfl, h2⟩
                simp only [InvExpr.eval, invStageVec, h2, dite_true]
                exact normInv_stage8 (invStageVec v2 7) a h2
              · rfl
          | _ => rfl
        · rfl
  · rfl

private theorem matchMontLhs_sound {x : InvExpr} {st st2 a b : Nat} {z : BitVec 16}
    (h : matchMontLhs x = some (st, st2, a, b, z)) :
    x = .sshr1 (.sqdmulh (.sub (.var st b) (.var st2 a)) (.dup16 z)) := by
  cases x <;> try cases h
  rename_i u; cases u <;> try cases h
  rename_i u1 u2; cases u1 <;> try cases h
  rename_i v1 v2; cases v1 <;> try cases h
  cases v2 <;> try cases h
  cases u2 <;> simp [matchMontLhs] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl

private theorem matchMontRhs_sound {y : InvExpr} {st st2 a b : Nat} {ztw : BitVec 16}
    (h : matchMontRhs y = some (st, st2, a, b, ztw)) :
    y = .sshr1 (.sqdmulh (.mul (.sub (.var st b) (.var st2 a)) (.dup16 ztw)) (.dup16 3329#16)) := by
  cases y <;> try cases h
  rename_i u; cases u <;> try cases h
  rename_i u1 u2; cases u1 <;> try cases h
  rename_i m1 m2; cases m1 <;> try cases h
  rename_i v1 v2; cases v1 <;> try cases h
  cases v2 <;> try cases h
  cases m2 <;> try cases h
  cases u2 <;> try cases h
  dsimp only [matchMontRhs] at h
  split at h
  · rename_i hw; subst hw; cases h; rfl
  · cases h

private theorem normInvSub_sound (v2 : Fin 32 → BitVec 128) (x y : InvExpr) :
    (normInvSub x y).eval v2 = (InvExpr.sub x y).eval v2 := by
  dsimp only [normInvSub]
  cases hL : matchMontLhs x with
  | none => rfl
  | some pL =>
      rcases pL with ⟨st, st2, a, b, z⟩
      cases hR : matchMontRhs y with
      | none => rfl
      | some pR =>
          rcases pR with ⟨st3, st4, a', b', ztw⟩
          have hx := matchMontLhs_sound hL; subst hx
          have hy := matchMontRhs_sound hR; subst hy
          dsimp only
          split
          · rename_i hEq
            rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl⟩
            split
            · split
              · rename_i h; rcases h with ⟨h1, rfl, h2, rfl, rfl⟩
                simp only [InvExpr.eval, invStageVec, h2, dite_true, show a + 1 < 32 by omega]
                exact normInv_stage3_sub (Vec32.ofFn v2) a h1 h2
              · rfl
            · split
              · rename_i h; rcases h with ⟨h1, rfl, h2, rfl, rfl⟩
                simp only [InvExpr.eval, invStageVec, h2, dite_true, show a + 2 < 32 by omega]
                exact normInv_stage4_sub (invStageVec v2 3) a h1 h2
              · rfl
            · split
              · rename_i h; rcases h with ⟨h1, rfl, h2, rfl, rfl⟩
                simp only [InvExpr.eval, invStageVec, h2, dite_true, show a + 4 < 32 by omega]
                exact normInv_stage5_sub (invStageVec v2 4) a h1 h2
              · rfl
            · split
              · rename_i h; rcases h with ⟨h1, rfl, h2, rfl, rfl⟩
                simp only [InvExpr.eval, invStageVec, h2, dite_true, show a + 8 < 32 by omega]
                exact normInv_stage6_sub (invStageVec v2 5) a h1 h2
              · rfl
            · split
              · rename_i h; rcases h with ⟨h1, rfl, rfl, rfl⟩
                simp only [InvExpr.eval, invStageVec, dite_true, show a < 32 by omega, show a + 16 < 32 by omega]
                exact normInv_stage7_sub (invStageVec v2 6) a h1
              · rfl
            · rfl
          · rfl

private theorem normInv_sound (v2 : Fin 32 → BitVec 128) (e : InvExpr) :
    (normInv e).eval v2 = e.eval v2 := by
  cases e with
  | add x y => exact normInvAdd_sound v2 x y
  | sub x y => exact normInvSub_sound v2 x y
  | mla acc x y => exact normInvMla_sound v2 acc x y
  | _ => rfl

private structure InvMem where
  u : List InvExpr
  sp2032 : Option InvExpr
  sp2064 : List (Option InvExpr)
  deriving DecidableEq

private def invEnvGet (env : List InvVal) (v : VarId) : InvVal :=
  env.getD v (.c64 0#64)

private def stepInvPure (pop : CorePureOp) (argVars : List VarId) (env : List InvVal) : Option InvVal :=
  match pop, argVars with
  | .const .w32 v, [] => some (.c32 v)
  | .const .w64 v, [] => some (.c64 v)
  | .const128 v, [] => (invConst128To16? v).map fun x => .vec (.dup16 x)
  | .zext .w32 .w64, [a] =>
      match invEnvGet env a with
      | .c32 v => some (.c64 (v.zeroExtend 64))
      | _ => none
  | .allocaAddr 0 off, [] => if 0 ≤ off then some (.ptrSp off.toNat) else none
  | .bin .add .w64, [a, b] =>
      match invEnvGet env a, invEnvGet env b with
      | .ptrU o1, .c64 o2 =>
          let o' := (BitVec.ofNat 64 o1 + o2).toNat
          if o' < 512 then some (.ptrU o') else none
      | _, _ => none
  | .bin .or .w64, [a, b] =>
      match invEnvGet env a, invEnvGet env b with
      | .c64 x, .tag id => if x = 0#64 ∧ (id = 4 ∨ id = 18) then some (.tag id) else none
      | .c64 x, .ptrU o => if x = 0#64 then some (.ptrU o) else none
      | .c64 x, .c64 y => if x = 0#64 then some (.c64 y) else none
      | _, _ => none
  | _, _ => none

private def stepInvRaw (rid : RawId) (argVars : List VarId) (env : List InvVal) : Option InvVal :=
  match rid, argVars with
  | 0x0330, [a, b] =>
      match invEnvGet env a, invEnvGet env b with
      | .vec x, .vec y => some (.vec (normInv (.add x y)))
      | _, _ => none
  | 0x0332, [acc, a, b] =>
      match invEnvGet env acc, invEnvGet env a, invEnvGet env b with
      | .vec v0, .vec v1, .vec v2 => some (.vec (normInv (.mla v0 v1 v2)))
      | _, _, _ => none
  | 0x0333, [a, b] =>
      match invEnvGet env a, invEnvGet env b with
      | .vec x, .vec y => some (.vec (normInv (.mul x y)))
      | _, _ => none
  | 0x0336, [a, b] =>
      match invEnvGet env a, invEnvGet env b with
      | .vec x, .vec y => some (.vec (normInv (.sqdmulh x y)))
      | _, _ => none
  | 0x0343, [a, b] =>
      match invEnvGet env a, invEnvGet env b with
      | .vec x, .vec y => if x == y then some (.vec x) else none
      | _, _ => none
  | 0x03b0, [a, b] =>
      match invEnvGet env a, invEnvGet env b with
      | .vec x, .vec y => some (.vec (normInv (.sub x y)))
      | _, _ => none
  | 0x1421, [a] =>
      match invEnvGet env a with
      | .c64 x => some (.vec (.dup16 (x.truncate 16)))
      | _ => none
  | 0x62a0, [a] =>
      match invEnvGet env a with
      | .vec x => some (.vec (normInv (.sshr11 x)))
      | _ => none
  | 0x63e0, [a] =>
      match invEnvGet env a with
      | .vec x => some (.vec (normInv (.sshr1 x)))
      | _ => none
  | _, _ => none

private def stepInvOp (op : Op) (env : List InvVal) (im : InvMem) : Option (List InvVal × InvMem) :=
  match op with
  | .pure pop args => (stepInvPure pop args env).map fun v => (v :: env, im)
  | .isaRaw rid args => (stepInvRaw rid args env).map fun v => (v :: env, im)
  | .load .w128 av =>
      match invEnvGet env av with
      | .ptrU off =>
          if off % 16 == 0 && off / 16 < im.u.length then
            (im.u[off / 16]?).map fun e => (.vec e :: env, im)
          else none
      | .ptrSp off =>
          if off == 2032 then im.sp2032.map fun e => (.vec e :: env, im)
          else if 2064 ≤ off && (off - 2064) % 16 == 0 && (off - 2064) / 16 < im.sp2064.length then
            match im.sp2064[(off - 2064) / 16]? with
            | some (some e) => some (.vec e :: env, im)
            | _ => none
          else none
      | _ => none
  | .store .w128 av vv =>
      match invEnvGet env av, invEnvGet env vv with
      | .ptrU off, .vec e =>
          if off % 16 == 0 && off / 16 < im.u.length then
            some (env, { im with u := im.u.set (off / 16) e })
          else none
      | .ptrSp off, .vec e =>
          if off == 2032 then
            some (env, { im with sp2032 := some e })
          else if 2064 ≤ off && (off - 2064) % 16 == 0 && (off - 2064) / 16 < im.sp2064.length then
            some (env, { im with sp2064 := im.sp2064.set ((off - 2064) / 16) (some e) })
          else none
      | _, _ => none
  | _ => none

private def stepInvOps : List Op → List InvVal → InvMem → Option (List InvVal × InvMem)
  | [], env, im => some (env, im)
  | op :: rest, env, im =>
      match stepInvOp op env im with
      | none => none
      | some (env', im') => stepInvOps rest env' im'

private def runInvBlocks (fuel : Nat) (fn : V4Fn) (b : BlockId) (args : List InvVal) (im : InvMem) :
    Option (BlockId × List InvVal × List InvExpr × Option InvExpr) :=
  match fuel with
  | 0 => some (b, args, im.u, im.sp2032)
  | n + 1 =>
      match fn.blocks[b]? with
      | none => none
      | some blk =>
          match blk.term with
          | .br nb na =>
              match stepInvOps blk.ops args.reverse im with
              | none => none
              | some (env', im') => runInvBlocks n fn nb (na.map (invEnvGet env')) im'
          | _ => none

private def inv226InitArgs : List InvVal :=
  [.tag 0, .tag 1, .tag 2, .ptrU 16, .tag 4, .tag 5, .tag 6, .tag 7,
   .tag 8, .tag 9, .ptrU 0, .tag 11, .tag 12, .tag 13, .vec .cst39,
   .vec (.dup16 1024#16), .vec (.dup16 20159#16), .vec (.dup16 3329#16),
   .tag 18, .tag 19, .tag 20, .tag 21, .tag 22, .tag 23, .tag 24]

private def inv226InitMem : InvMem :=
  { u := (List.range 32).map (InvExpr.var 2),
    sp2032 := none,
    sp2064 := List.replicate 25 none }

private def inv248ExpectArgs : List InvVal :=
  [.tag 0, .tag 1, .tag 2, .tag 4, .ptrU 16, .tag 4, .tag 5, .tag 6, .tag 7,
   .tag 8, .tag 9, .tag 11, .tag 12, .tag 13,
   .vec (.dup16 1024#16), .vec (.dup16 20159#16), .vec (.dup16 62207#16), .vec (.dup16 3329#16),
   .tag 18, .tag 19, .tag 20, .tag 18, .tag 21, .tag 22, .tag 23, .c64 16#64, .tag 24]

private def inv248ExpectU : List InvExpr :=
  (List.range 32).map (InvExpr.var 8)

private theorem runInv226To247_ok :
    runInvBlocks 22 mlkemV5KyberEnc_l1 226 inv226InitArgs inv226InitMem =
      some (248, inv248ExpectArgs, inv248ExpectU, some .cst39) := by
  decide +kernel

private def InvVal.eval (baseU spBase : BitVec 64) (tags : Nat → Val) (v2 : Fin 32 → BitVec 128) :
    InvVal → Val
  | .tag id => tags id
  | .c32 x => .int .w32 x
  | .c64 x => .int .w64 x
  | .ptrU off => .int .w64 (baseU + BitVec.ofNat 64 off)
  | .ptrSp off => .int .w64 (spBase + BitVec.ofNat 64 off)
  | .vec e => .v128 (e.eval v2)

private def InvMem.Matches (baseU spBase : BitVec 64) (v2 : Fin 32 → BitVec 128)
    (im : InvMem) (m : BufMem) : Prop :=
  ∃ uBs sp0Bs sp1Bs,
    m = [.init baseU .full uBs, .init (spBase + 2032#64) .full sp0Bs,
         .init (spBase + 2064#64) .full sp1Bs] ∧
    im.u.length = 32 ∧ uBs.length = 512 ∧
    (∀ k < 32, (uBs.drop (16 * k)).take 16 = enc128 ((im.u.getD k (.dup16 0#16)).eval v2)) ∧
    sp0Bs.length = 16 ∧
    (∀ e, im.sp2032 = some e → sp0Bs = enc128 (e.eval v2)) ∧
    im.sp2064.length = 25 ∧ sp1Bs.length = 400 ∧
    (∀ k < 25, ∀ e, im.sp2064.getD k none = some e →
      (sp1Bs.drop (16 * k)).take 16 = enc128 (e.eval v2))

private theorem invEnvGet_eval (baseU spBase : BitVec 64) (tags : Nat → Val)
    (v2 : Fin 32 → BitVec 128) (env : List InvVal) (v : VarId) :
    envGet (env.map (InvVal.eval baseU spBase tags v2)) v =
      (invEnvGet env v).eval baseU spBase tags v2 := by
  simp only [envGet, invEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases env[v]? <;> rfl

private theorem invEnvGetList_eval (baseU spBase : BitVec 64) (tags : Nat → Val)
    (v2 : Fin 32 → BitVec 128) (env : List InvVal) (vs : List VarId) :
    envGetList (env.map (InvVal.eval baseU spBase tags v2)) vs =
      (vs.map (invEnvGet env)).map (InvVal.eval baseU spBase tags v2) := by
  induction vs with
  | nil => rfl
  | cons a t ih => simp only [envGetList, List.map_cons, ih, invEnvGet_eval]

private theorem bufCell_read_w128_chunk {base : BitVec 64} {bs : List (BitVec 8)}
    {off : Nat} {v : BitVec 128}
    (hLen : bs.length ≤ 2 ^ 64) (hBnd : off + 16 ≤ bs.length)
    (hSlice : (bs.drop off).take 16 = enc128 v) :
    (BufCell.init base .full bs).read (base + BitVec.ofNat 64 off) .w128 = some (.v128 v) := by
  rw [BufCell.read_init_at base .full bs off .w128 hLen hBnd]
  simp only [MemW.bytes, hSlice, enc128, Val.decodeLE_encodeLE .w128 (v := .v128 v) rfl]

private theorem bufCell_write_w128_chunk {base : BitVec 64} {bs : List (BitVec 8)}
    {off : Nat} {v : BitVec 128}
    (hLen : bs.length ≤ 2 ^ 64) (hBnd : off + 16 ≤ bs.length) :
    (BufCell.init base .full bs).write (base + BitVec.ofNat 64 off) .w128 (.v128 v) =
      some [.init base .full (bs.take off ++ enc128 v ++ bs.drop (off + 16))] := by
  rw [BufCell.write_init_at base bs off .w128 (.v128 v) hLen hBnd]
  simp only [updateBytes, enc128, enc128_length]

private theorem splice16_chunk {bs : List (BitVec 8)} {n k j : Nat} {v : BitVec 128}
    (hLen : bs.length = 16 * n) (hk : k < n) :
    (((bs.take (16 * k) ++ enc128 v ++ bs.drop (16 * k + 16)).drop (16 * j)).take 16) =
      if j = k then enc128 v else (bs.drop (16 * j)).take 16 := by
  have hPre : (bs.take (16 * k)).length = 16 * k := by rw [List.length_take, hLen]; omega
  have hMid : (enc128 v).length = 16 := enc128_length v
  rw [List.append_assoc]
  by_cases hlt : j < k
  · have hne : j ≠ k := by omega
    simp only [hne, ↓reduceIte]
    rw [List.drop_append, List.take_append_of_le_length (by rw [List.length_drop, hPre]; omega),
        List.drop_take, List.take_take, show min 16 (16 * k - 16 * j) = 16 by omega]
  · by_cases heq : j = k
    · subst heq
      simp only [↓reduceIte]
      rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hPre, Nat.sub_self,
          List.drop_zero, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    · simp only [heq, ↓reduceIte]
      rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hPre,
          List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hMid,
          List.drop_drop, show 16 * k + 16 + (16 * j - 16 * k - 16) = 16 * j by omega]

private theorem buf_step_mlKemRaw_direct
    {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rid : RawId} {argVars : List VarId} {rest : List PromotedOp}
    {env : List Val} {v : Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop} {m : BufMem}
    (hEval : evalMlKemRaw rid (envGetList env argVars) = some [v])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (v :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw rid argVars) :: rest) env regs k) Q arm64BufRawSem := by
  rcases evalMlKemRaw_sound rid (envGetList env argVars) [v] hEval with ⟨eff, timing, retTys, hTbl, hDet⟩
  exact BufFuncMReaches.isaRaw_det (outs := [v]) hTbl (fun outs' hRel => by
    dsimp only [arm64BufRawSem] at hRel
    rcases hRel with ⟨c, hc⟩
    exact hDet c outs' hc) hCont

private theorem bufFuncMReaches_of_stepInvOp
    {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {baseU : BitVec 64} {tags : Nat → Val} {v2 : Fin 32 → BitVec 128}
    {op : Op} {rest : List PromotedOp}
    {env env' : List InvVal} {im im' : InvMem}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop} {m : BufMem}
    (hOrTags : ∀ id, (id = 4 ∨ id = 18) → ∃ w, tags id = .int .w64 w)
    (hStep : stepInvOp op env im = some (env', im'))
    (hMatch : im.Matches baseU (ab 0) v2 m)
    (hCont : ∀ m', im'.Matches baseU (ab 0) v2 m' →
      BufFuncMReaches m'
        (evalPromotedOps symAddr ab tls rest (env'.map (InvVal.eval baseU (ab 0) tags v2)) regs k)
        Q arm64BufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (.orig op :: rest)
        (env.map (InvVal.eval baseU (ab 0) tags v2)) regs k)
      Q arm64BufRawSem := by
  cases op with
  | pure pop argVars =>
      simp only [stepInvOp, Option.map_eq_some_iff] at hStep
      rcases hStep with ⟨iv, hP, hEq⟩
      injection hEq with hE hM; subst hE; subst hM
      refine buf_step_pure_val (v := iv.eval baseU (ab 0) tags v2) ?_ (hCont m hMatch)
      rw [invEnvGetList_eval]
      unfold stepInvPure at hP
      split at hP
      · cases hP; rfl
      · cases hP; rfl
      · simp only [Option.map_eq_some_iff] at hP
        rcases hP with ⟨x, hx, rfl⟩
        simp only [evalCorePureOp, InvVal.eval, InvExpr.eval, invConst128To16?_sound hx]
      · rename_i a
        cases hG : invEnvGet env a <;> simp only [hG] at hP <;> cases hP
        simp only [List.map_cons, List.map_nil, hG, InvVal.eval, evalCorePureOp]; rfl
      · rename_i off
        split at hP
        · rename_i hge; cases hP
          have hOff : BitVec.ofInt 64 off = BitVec.ofNat 64 off.toNat := by
            conv_lhs => rw [← Int.toNat_of_nonneg hge]
            exact BitVec.ofInt_natCast 64 off.toNat
          simp only [evalCorePureOp, InvVal.eval, hOff]
        · cases hP
      · rename_i a b
        cases hA : invEnvGet env a <;> cases hB : invEnvGet env b <;> simp only [hA, hB] at hP <;> try cases hP
        rename_i o1 o2
        split at hP
        · cases hP
          have hAdd : baseU + BitVec.ofNat 64 o1 + o2 =
              baseU + BitVec.ofNat 64 (BitVec.ofNat 64 o1 + o2).toNat := by
            rw [BitVec.add_assoc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
          simp only [List.map_cons, List.map_nil, hA, hB, evalCorePureOp, evalBinOp, argAt, Val.asInt,
            List.getD_cons_zero, List.getD_cons_succ, InvVal.eval]
          exact congrArg (Val.int .w64) hAdd
        · cases hP
      · rename_i a b
        cases hA : invEnvGet env a <;> cases hB : invEnvGet env b <;> simp only [hA, hB] at hP <;> try cases hP
        · rename_i x id
          split at hP
          · rename_i hCond; rcases hCond with ⟨hx0, hId⟩; cases hP
            rcases hOrTags id hId with ⟨w, hw⟩
            simp only [List.map_cons, List.map_nil, hA, hB, hx0, InvVal.eval, hw, evalCorePureOp, evalBinOp,
              argAt, Val.asInt, List.getD_cons_zero, List.getD_cons_succ]
            exact congrArg (Val.int .w64) BitVec.zero_or
          · cases hP
        · rename_i x o
          split at hP
          · rename_i hx0; cases hP
            simp only [List.map_cons, List.map_nil, hA, hB, hx0, InvVal.eval, evalCorePureOp, evalBinOp,
              argAt, Val.asInt, List.getD_cons_zero, List.getD_cons_succ]
            exact congrArg (Val.int .w64) BitVec.zero_or
          · cases hP
        · rename_i x y
          split at hP
          · rename_i hx0; cases hP
            simp only [List.map_cons, List.map_nil, hA, hB, hx0, InvVal.eval, evalCorePureOp, evalBinOp,
              argAt, Val.asInt, List.getD_cons_zero, List.getD_cons_succ]
            exact congrArg (Val.int .w64) BitVec.zero_or
          · cases hP
      · cases hP
  | isaRaw rid argVars =>
      simp only [stepInvOp, Option.map_eq_some_iff] at hStep
      rcases hStep with ⟨iv, hR, hEq⟩
      injection hEq with hE hM; subst hE; subst hM
      refine buf_step_mlKemRaw_direct (v := iv.eval baseU (ab 0) tags v2) ?_ (hCont m hMatch)
      rw [invEnvGetList_eval]
      unfold stepInvRaw at hR
      split at hR
      · rename_i a b
        cases hA : invEnvGet env a <;> cases hB : invEnvGet env b <;> simp only [hA, hB] at hR <;> cases hR
        simp only [List.map_cons, List.map_nil, hA, hB, InvVal.eval, evalMlKemRaw, normInv_sound, InvExpr.eval]
      · rename_i acc a b
        cases h0 : invEnvGet env acc <;> cases h1 : invEnvGet env a <;> cases h2 : invEnvGet env b <;>
          simp only [h0, h1, h2] at hR <;> cases hR
        simp only [List.map_cons, List.map_nil, h0, h1, h2, InvVal.eval, evalMlKemRaw, normInv_sound, InvExpr.eval]
      · rename_i a b
        cases hA : invEnvGet env a <;> cases hB : invEnvGet env b <;> simp only [hA, hB] at hR <;> cases hR
        simp only [List.map_cons, List.map_nil, hA, hB, InvVal.eval, evalMlKemRaw, normInv_sound, InvExpr.eval]
      · rename_i a b
        cases hA : invEnvGet env a <;> cases hB : invEnvGet env b <;> simp only [hA, hB] at hR <;> cases hR
        simp only [List.map_cons, List.map_nil, hA, hB, InvVal.eval, evalMlKemRaw, normInv_sound, InvExpr.eval]
      · rename_i a b
        cases hA : invEnvGet env a <;> cases hB : invEnvGet env b <;> simp only [hA, hB] at hR <;> try cases hR
        split at hR
        · rename_i x y hxy; cases hR
          have hEqXY : x = y := beq_iff_eq.mp hxy
          simp only [List.map_cons, List.map_nil, hA, hB, hEqXY, InvVal.eval, evalMlKemRaw, BitVec.or_self]
        · cases hR
      · rename_i a b
        cases hA : invEnvGet env a <;> cases hB : invEnvGet env b <;> simp only [hA, hB] at hR <;> cases hR
        simp only [List.map_cons, List.map_nil, hA, hB, InvVal.eval, evalMlKemRaw, normInv_sound, InvExpr.eval]
      · rename_i a
        cases hA : invEnvGet env a <;> simp only [hA] at hR <;> cases hR
        simp only [List.map_cons, List.map_nil, hA, InvVal.eval, evalMlKemRaw, InvExpr.eval]
      · rename_i a
        cases hA : invEnvGet env a <;> simp only [hA] at hR <;> cases hR
        simp only [List.map_cons, List.map_nil, hA, InvVal.eval, evalMlKemRaw, normInv_sound, InvExpr.eval]
      · rename_i a
        cases hA : invEnvGet env a <;> simp only [hA] at hR <;> cases hR
        simp only [List.map_cons, List.map_nil, hA, InvVal.eval, evalMlKemRaw, normInv_sound, InvExpr.eval]
      · cases hR
  | load w av =>
      cases w <;> (simp [stepInvOp] at hStep)
      rcases hMatch with ⟨uBs, sp0Bs, sp1Bs, hmEq, hULen, hUBsLen, hUCh, hSp0Len, hSp0, hSp1Len, hSp1BsLen, hSp1Ch⟩
      cases hA : invEnvGet env av <;> simp only [hA] at hStep <;> try cases hStep
      · rename_i off
        split at hStep
        · rename_i hBnd
          simp only [Option.map_eq_some_iff] at hStep
          rcases hStep with ⟨e, hGetE, hEq⟩
          injection hEq with hE hM; subst hE; subst hM
          have hk : off / 16 < 32 := by omega
          have hOffEq : 16 * (off / 16) = off := by omega
          have hEeq : im.u.getD (off / 16) (.dup16 0#16) = e := by
            simp only [List.getD_eq_getElem?_getD, hGetE, Option.getD_some]
          subst e
          have hRead := bufCell_read_w128_chunk (base := baseU) (bs := uBs) (off := off)
            (v := (im.u.getD (off / 16) (.dup16 0#16)).eval v2) (by omega) (by omega)
            (by simpa only [hOffEq] using hUCh (off / 16) hk)
          refine buf_step_load_at 0 (addr := baseU + BitVec.ofNat 64 off)
            (v := .v128 ((im.u.getD (off / 16) (.dup16 0#16)).eval v2))
            (by rw [invEnvGet_eval, hA]; rfl) (by rw [hmEq]; rfl) hRead
            (hCont m ⟨uBs, sp0Bs, sp1Bs, hmEq, hULen, hUBsLen, hUCh, hSp0Len, hSp0, hSp1Len, hSp1BsLen, hSp1Ch⟩)
        · cases hStep
      · rename_i off
        split at hStep
        · rename_i h2032
          subst h2032
          simp only [Option.map_eq_some_iff] at hStep
          rcases hStep with ⟨e, hGetE, hEq⟩
          injection hEq with hE hM; subst hE; subst hM
          have hSpEq : sp0Bs = enc128 (e.eval v2) := hSp0 e hGetE
          have hRead := bufCell_read_w128_chunk (base := ab 0 + 2032#64) (bs := sp0Bs) (off := 0)
            (v := e.eval v2) (by omega) (by omega) (by rw [List.drop_zero, List.take_of_length_le (by omega), hSpEq])
          refine buf_step_load_at 1 (addr := ab 0 + 2032#64 + 0#64) (v := .v128 (e.eval v2))
            (by rw [invEnvGet_eval, hA]; simp [InvVal.eval, Val.as64]) (by rw [hmEq]; rfl) hRead
            (hCont m ⟨uBs, sp0Bs, sp1Bs, hmEq, hULen, hUBsLen, hUCh, hSp0Len, hSp0, hSp1Len, hSp1BsLen, hSp1Ch⟩)
        · split at hStep
          · rename_i hBnd
            rcases hBnd with ⟨⟨hGe, hMod⟩, hLt⟩
            cases hG : im.sp2064[(off - 2064) / 16]? with
            | none => simp only [hG] at hStep; cases hStep
            | some oe =>
                simp only [hG] at hStep
                cases oe with
                | none => cases hStep
                | some e =>
                    cases hStep
                    have hk : (off - 2064) / 16 < 25 := by omega
                    have hOffEq : 16 * ((off - 2064) / 16) = off - 2064 := by omega
                    have hGe2 : im.sp2064.getD ((off - 2064) / 16) none = some e := by
                      simp only [List.getD_eq_getElem?_getD, hG, Option.getD_some]
                    have hRead := bufCell_read_w128_chunk (base := ab 0 + 2064#64) (bs := sp1Bs)
                      (off := off - 2064) (v := e.eval v2) (by omega) (by omega)
                      (by rw [← hOffEq]; exact hSp1Ch ((off - 2064) / 16) hk e hGe2)
                    have hAddr : ab 0 + BitVec.ofNat 64 off = ab 0 + 2064#64 + BitVec.ofNat 64 (off - 2064) := by
                      rw [BitVec.add_assoc, show (2064#64 : BitVec 64) = BitVec.ofNat 64 2064 from rfl,
                          ← BitVec.ofNat_add, show 2064 + (off - 2064) = off by omega]
                    refine buf_step_load_at 2 (addr := ab 0 + 2064#64 + BitVec.ofNat 64 (off - 2064))
                      (v := .v128 (e.eval v2))
                      (by rw [invEnvGet_eval, hA]; simp [InvVal.eval, Val.as64, hAddr])
                      (by rw [hmEq]; rfl) hRead
                      (hCont m ⟨uBs, sp0Bs, sp1Bs, hmEq, hULen, hUBsLen, hUCh, hSp0Len, hSp0, hSp1Len, hSp1BsLen, hSp1Ch⟩)
          · cases hStep
  | store w av vv =>
      cases w <;> (simp [stepInvOp] at hStep)
      rcases hMatch with ⟨uBs, sp0Bs, sp1Bs, hmEq, hULen, hUBsLen, hUCh, hSp0Len, hSp0, hSp1Len, hSp1BsLen, hSp1Ch⟩
      cases hA : invEnvGet env av <;> cases hV : invEnvGet env vv <;> simp only [hA, hV] at hStep <;> try cases hStep
      · rename_i off e
        split at hStep
        · rename_i hBnd; cases hStep
          have hk : off / 16 < 32 := by omega
          have hOffEq : 16 * (off / 16) = off := by omega
          let uBs' := uBs.take off ++ enc128 (e.eval v2) ++ uBs.drop (off + 16)
          have hWr := bufCell_write_w128_chunk (base := baseU) (bs := uBs) (off := off)
            (v := e.eval v2) (by omega) (by omega)
          refine buf_step_store_at 0 (addr := baseU + BitVec.ofNat 64 off) (v := .v128 (e.eval v2))
            (by rw [invEnvGet_eval, hA]; rfl) (by rw [invEnvGet_eval, hV]; rfl)
            (by rw [hmEq]; rfl) hWr ?_
          apply hCont
          refine ⟨uBs', sp0Bs, sp1Bs, by rw [hmEq]; rfl, by simp [hULen], ?_, ?_, hSp0Len, hSp0, hSp1Len, hSp1BsLen, hSp1Ch⟩
          · dsimp only [uBs']; rw [List.length_append, List.length_append, List.length_take, List.length_drop, enc128_length, hUBsLen]; omega
          · intro j hj
            dsimp only [uBs']
            conv_lhs => rw [← hOffEq, splice16_chunk (n := 32) hUBsLen hk]
            by_cases hjk : j = off / 16
            · subst hjk
              simp only [↓reduceIte]
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]
              rfl
            · simp only [hjk, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjk)]
              simpa only [List.getD_eq_getElem?_getD] using hUCh j hj
        · cases hStep
      · rename_i off e
        split at hStep
        · rename_i h2032; cases hStep
          subst h2032
          have hWr := bufCell_write_w128_chunk (base := ab 0 + 2032#64) (bs := sp0Bs) (off := 0)
            (v := e.eval v2) (by omega) (by omega)
          have hSp' : sp0Bs.take 0 ++ enc128 (e.eval v2) ++ sp0Bs.drop 16 = enc128 (e.eval v2) := by
            rw [List.take_zero, List.nil_append, List.drop_of_length_le (by omega), List.append_nil]
          rw [hSp'] at hWr
          refine buf_step_store_at 1 (addr := ab 0 + 2032#64 + 0#64) (v := .v128 (e.eval v2))
            (by rw [invEnvGet_eval, hA]; simp [InvVal.eval, Val.as64]) (by rw [invEnvGet_eval, hV]; rfl)
            (by rw [hmEq]; rfl) hWr ?_
          apply hCont
          exact ⟨uBs, enc128 (e.eval v2), sp1Bs, by rw [hmEq]; rfl, hULen, hUBsLen, hUCh,
            enc128_length _, fun e' he' => by cases he'; rfl, hSp1Len, hSp1BsLen, hSp1Ch⟩
        · split at hStep
          · rename_i hBnd; cases hStep
            rcases hBnd with ⟨⟨hGe, hMod⟩, hLt⟩
            have hk : (off - 2064) / 16 < 25 := by omega
            have hOffEq : 16 * ((off - 2064) / 16) = off - 2064 := by omega
            let sp1Bs' := sp1Bs.take (off - 2064) ++ enc128 (e.eval v2) ++ sp1Bs.drop (off - 2064 + 16)
            have hWr := bufCell_write_w128_chunk (base := ab 0 + 2064#64) (bs := sp1Bs)
              (off := off - 2064) (v := e.eval v2) (by omega) (by omega)
            have hAddr : ab 0 + BitVec.ofNat 64 off = ab 0 + 2064#64 + BitVec.ofNat 64 (off - 2064) := by
              rw [BitVec.add_assoc, show (2064#64 : BitVec 64) = BitVec.ofNat 64 2064 from rfl,
                  ← BitVec.ofNat_add, show 2064 + (off - 2064) = off by omega]
            refine buf_step_store_at 2 (addr := ab 0 + 2064#64 + BitVec.ofNat 64 (off - 2064))
              (v := .v128 (e.eval v2))
              (by rw [invEnvGet_eval, hA]; simp [InvVal.eval, Val.as64, hAddr])
              (by rw [invEnvGet_eval, hV]; rfl) (by rw [hmEq]; rfl) hWr ?_
            apply hCont
            refine ⟨uBs, sp0Bs, sp1Bs', by rw [hmEq]; rfl, hULen, hUBsLen, hUCh, hSp0Len, hSp0, by simp [hSp1Len], ?_, ?_⟩
            · dsimp only [sp1Bs']; rw [List.length_append, List.length_append, List.length_take, List.length_drop, enc128_length, hSp1BsLen]; omega
            · intro j hj e' he'
              dsimp only [sp1Bs']
              conv_lhs => rw [← hOffEq, splice16_chunk (n := 25) hSp1BsLen hk]
              by_cases hjk : j = (off - 2064) / 16
              · subst hjk
                simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some,
                  Option.some.injEq] at he'
                subst he'; simp
              · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjk)] at he'
                simp only [hjk, ↓reduceIte]
                exact hSp1Ch j hj e' (by simpa only [List.getD_eq_getElem?_getD] using he')
          · cases hStep
  | _ => simp [stepInvOp] at hStep

private theorem bufFuncMReaches_of_stepInvOps
    {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {baseU : BitVec 64} {tags : Nat → Val} {v2 : Fin 32 → BitVec 128}
    {ops : List Op} {rest : List PromotedOp}
    {env env' : List InvVal} {im im' : InvMem}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop} {m : BufMem}
    (hOrTags : ∀ id, (id = 4 ∨ id = 18) → ∃ w, tags id = .int .w64 w)
    (hStep : stepInvOps ops env im = some (env', im'))
    (hMatch : im.Matches baseU (ab 0) v2 m)
    (hCont : ∀ m', im'.Matches baseU (ab 0) v2 m' →
      BufFuncMReaches m'
        (evalPromotedOps symAddr ab tls rest (env'.map (InvVal.eval baseU (ab 0) tags v2)) regs k)
        Q arm64BufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (ops.map .orig ++ rest)
        (env.map (InvVal.eval baseU (ab 0) tags v2)) regs k)
      Q arm64BufRawSem := by
  induction ops generalizing env im m with
  | nil => cases hStep; exact hCont m hMatch
  | cons op tl ih =>
      simp only [stepInvOps] at hStep
      cases hOp : stepInvOp op env im with
      | none => rw [hOp] at hStep; cases hStep
      | some p =>
          rw [hOp] at hStep; rcases p with ⟨env1, im1⟩
          simp only [List.map_cons, List.cons_append]
          exact bufFuncMReaches_of_stepInvOp hOrTags hOp hMatch fun m1 hM1 => ih hStep hM1

private theorem bufReaches_of_runInvBlocks
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {baseU : BitVec 64} {tags : Nat → Val} {v2 : Fin 32 → BitVec 128}
    {Stop : StepOutcome → BufMem → Prop} {fuel : Nat}
    {b bEnd : BlockId} {args argsEnd : List InvVal} {im : InvMem} {uEnd : List InvExpr}
    {sp2032End : Option InvExpr}
    {rs : RegEnv} {m : BufMem}
    (hOrTags : ∀ id, (id = 4 ∨ id = 18) → ∃ w, tags id = .int .w64 w)
    (hRun : runInvBlocks fuel fn b args im = some (bEnd, argsEnd, uEnd, sp2032End))
    (hMatch : im.Matches baseU (ab 0) v2 m)
    (hNext : ∀ (imEnd : InvMem) (mEnd : BufMem), imEnd.u = uEnd → imEnd.sp2032 = sp2032End →
      imEnd.Matches baseU (ab 0) v2 mEnd →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop bEnd
        (argsEnd.map (InvVal.eval baseU (ab 0) tags v2)) rs mEnd arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b
      (args.map (InvVal.eval baseU (ab 0) tags v2)) rs m arm64BufRawSem := by
  induction fuel generalizing b args im m with
  | zero =>
      simp only [runInvBlocks, Option.some.injEq] at hRun
      rcases hRun with ⟨rfl, rfl, rfl, rfl⟩
      exact hNext im m rfl rfl hMatch
  | succ n ih =>
      simp only [runInvBlocks] at hRun
      cases hBlk : fn.blocks[b]? with
      | none => simp only [hBlk] at hRun; cases hRun
      | some blk =>
          simp only [hBlk] at hRun
          cases hTerm : blk.term with
          | br nb na =>
              simp only [hTerm] at hRun
              cases hOps : stepInvOps blk.ops args.reverse im with
              | none => simp only [hOps] at hRun; cases hRun
              | some p =>
                  simp only [hOps] at hRun; rcases p with ⟨env', im'⟩
                  refine bufReaches_step_blk hBlk ?_
                  rw [← List.append_nil (blk.ops.map PromotedOp.orig), ← List.map_reverse]
                  refine bufFuncMReaches_of_stepInvOps hOrTags hOps hMatch fun m' hM' => ?_
                  simp only [evalPromotedOps, hTerm, evalPromotedTerm, invEnvGetList_eval]
                  exact BufFuncMReaches.ret (ih hRun hM')
          | _ => simp only [hTerm] at hRun; cases hRun

private def kencB248Args (ab0 zetasPtr x29Val ro38 ro39 : BitVec 64) (i c : Nat) : List Val :=
  [ .int .w64 (ro38 &&& 18446744073709547520#64),
    .int .w64 20159#64,
    .int .w64 (ro39 &&& 18446744073709547520#64),
    .int .w64 (ab0 + BitVec.ofNat 64 (26832 + 512 * i + 32 * c)),
    .int .w64 (ab0 + BitVec.ofNat 64 (28912 + 512 * i)),
    .int .w64 (ab0 + BitVec.ofNat 64 (26832 + 512 * i)),
    .int .w64 (ab0 + 10800#64),
    .int .w64 zetasPtr,
    .int .w64 (ab0 + 28896#64),
    .int .w64 1441#64,
    .int .w64 55457#64,
    .int .w64 x29Val,
    .v128 0#128,
    .int .w64 (ab0 + BitVec.ofNat 64 (2608 + 2048 * i)),
    .v128 kencV11,
    .v128 (dup8x16 20159#16),
    .v128 kencV23,
    .v128 (dup8x16 3329#16),
    .int .w64 (BitVec.ofNat 64 (512 * i + 16)),
    .int .w64 (BitVec.ofNat 64 (i + 1)),
    .int .w64 (ab0 + 24768#64),
    .int .w64 (BitVec.ofNat 64 (512 * i + 16 + 32 * c)),
    .int .w64 3329#64,
    .int .w64 62209#64,
    .int .w64 (ab0 + 12880#64),
    .int .w64 (BitVec.ofNat 64 (16 - c)),
    .int .w64 (zetasPtr + 134#64) ]

private theorem b226_to_b248_step
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetasPtr x29Val : BitVec 64} {i : Nat}
    {v2 : Fin 32 → BitVec 128} {sp2032 sp2064 : List (BitVec 8)}
    {regs : RegEnv} {F : SepProp}
    (hSp0Len : sp2032.length = 16)
    (hSp1Len : sp2064.length = 400)
    (hNext : ∀ sp0' sp1' : List (BitVec 8), sp0'.length = 16 → sp1'.length = 400 →
      sp0' = cst16_off2730Atom.bytes →
      (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full (vec32ToBytes (hwInvNttTailVecs v2)) ∗
       ptsTo (ab 0 + 2032#64) .full sp0' ∗
       ptsTo (ab 0 + 2064#64) .full sp1' ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 248
        (kencB248Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i 0) regs) :
    (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full (vec32ToBytes v2) ∗
     ptsTo (ab 0 + 2032#64) .full sp2032 ∗
     ptsTo (ab 0 + 2064#64) .full sp2064 ∗ F) ⊢
    arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 226
      (kencB226Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i) regs := by
  let baseU := ab 0 + BitVec.ofNat 64 (28896 + 512 * i)
  let tags : Nat → Val := fun id =>
    (kencB226Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i).getD id (.int .w64 0#64)
  have hOrTags : ∀ id, (id = 4 ∨ id = 18) → ∃ w, tags id = .int .w64 w := by
    intro id hid
    rcases hid with rfl | rfl
    · exact ⟨ab 0 + BitVec.ofNat 64 (26832 + 512 * i), rfl⟩
    · exact ⟨BitVec.ofNat 64 (512 * i + 16), rfl⟩
  have hU16 : baseU + 16#64 = ab 0 + BitVec.ofNat 64 (28912 + 512 * i) := by
    dsimp only [baseU]
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 28896 + 512 * i + 16 = 28912 + 512 * i by omega]
  have hInitArgs : inv226InitArgs.map (InvVal.eval baseU (ab 0) tags v2) =
      kencB226Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i := by
    simp only [inv226InitArgs, List.map_cons, List.map_nil, InvVal.eval, InvExpr.eval, tags,
      kencB226Args, List.getD_cons_zero, List.getD_cons_succ, hU16, BitVec.add_zero, kencV11_eq]
    rfl
  have hEndArgs : inv248ExpectArgs.map (InvVal.eval baseU (ab 0) tags v2) =
      kencB248Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i 0 := by
    simp only [inv248ExpectArgs, List.map_cons, List.map_nil, InvVal.eval, InvExpr.eval, tags,
      kencB226Args, kencB248Args, List.getD_cons_zero, List.getD_cons_succ, hU16,
      kencV11_eq, kencV23_eq, Nat.mul_zero, Nat.add_zero, Nat.sub_zero]
  have hInitMatch : inv226InitMem.Matches baseU (ab 0) v2
      [.init baseU .full (vec32ToBytes v2), .init (ab 0 + 2032#64) .full sp2032,
       .init (ab 0 + 2064#64) .full sp2064] := by
    refine ⟨vec32ToBytes v2, sp2032, sp2064, rfl, (by simp [inv226InitMem]), vec32ToBytes_length v2, ?_,
      hSp0Len, (fun _ h => by cases h), (by simp [inv226InitMem]), hSp1Len, fun k hk e he => by
        have hN : (List.replicate 25 (none : Option InvExpr))[k]? = some none := by
          rw [List.getElem?_replicate]; simp [hk]
        rw [inv226InitMem, List.getD_eq_getElem?_getD, hN] at he
        cases he⟩
    intro k hk
    have hGet : inv226InitMem.u.getD k (.dup16 0#16) = .var 2 k := by
      simp [inv226InitMem, List.getD_eq_getElem?_getD, hk]
    rw [hGet]
    simp only [InvExpr.eval, invStageVec, hk, dite_true, Vec32.get_ofFn]
    exact vec32ToBytes_chunk16 v2 k hk
  have hReach : BufReaches (promoteFn mlkemV5KyberEnc_l1 kyberEncPlan) envCtx.symAddr ab cfg.tlsBase
      (fun out m' =>
        (∃ sp0' sp1', m' = [.init baseU .full (vec32ToBytes (hwInvNttTailVecs v2)),
          .init (ab 0 + 2032#64) .full sp0', .init (ab 0 + 2064#64) .full sp1'] ∧
          sp0'.length = 16 ∧ sp1'.length = 400 ∧ sp0' = cst16_off2730Atom.bytes) ∧
        out = .jump 248 (kencB248Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i 0) regs)
      226 (kencB226Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i) regs
      [.init baseU .full (vec32ToBytes v2), .init (ab 0 + 2032#64) .full sp2032,
       .init (ab 0 + 2064#64) .full sp2064]
      arm64BufRawSem := by
    apply bufReaches_keptAllocaPlan
    rw [← hInitArgs]
    refine bufReaches_of_runInvBlocks hOrTags runInv226To247_ok hInitMatch ?_
    intro imEnd mEnd hUEnd hSp0End hMEnd
    rcases hMEnd with ⟨uBs, sp0', sp1', hmEq, _, hUBsLen, hUCh, hSp0', hSp0Val, _, hSp1', _⟩
    have hSp0Eq : sp0' = cst16_off2730Atom.bytes := by
      have hEnc : sp0' = enc128 (word128OfBytesLE cst16_off2730Atom.bytes 0) :=
        hSp0Val .cst39 hSp0End
      have hLen39 : cst16_off2730Atom.bytes.length = 16 := by decide
      have hRd := drop_take16_eq_encodeLE_word128 (bs := cst16_off2730Atom.bytes) (off := 0) (by omega)
      rw [List.drop_zero, ← hLen39, List.take_length] at hRd
      exact hEnc.trans hRd.symm
    have hUEq : uBs = vec32ToBytes (hwInvNttTailVecs v2) := by
      apply vec32ToBytes_eq_of_chunk16 uBs (hwInvNttTailVecs v2) hUBsLen
      intro k hk
      have hC := hUCh k hk
      have hK : imEnd.u.getD k (.dup16 0#16) = .var 8 k := by
        simp [hUEnd, inv248ExpectU, List.getD_eq_getElem?_getD, hk]
      rw [hK] at hC
      simpa only [InvExpr.eval, invStageVec, hk, dite_true, hwInvNttTailVecs] using hC
    subst uBs
    rw [hEndArgs]
    exact BufReaches.done _ _ _ _ ⟨⟨sp0', sp1', hmEq, hSp0', hSp1', hSp0Eq⟩, rfl⟩
  have hPre :
      (ptsTo baseU .full (vec32ToBytes v2) ∗
       ptsTo (ab 0 + 2032#64) .full sp2032 ∗
       ptsTo (ab 0 + 2064#64) .full sp2064 ∗ F) ⊢
      (interpBufMem arm64V4Arch.logic
        [.init baseU .full (vec32ToBytes v2), .init (ab 0 + 2032#64) .full sp2032,
         .init (ab 0 + 2064#64) .full sp2064] ∗ F) := by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; sep_perm
  refine Entails.trans hPre ?_
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_kyberEnc hReach ?_
    (fun _ _ _ h => by rcases h with ⟨_, h⟩; cases h)
  intro nb nvs regs' mEnd ⟨⟨sp0', sp1', hmEq, hSp0', hSp1', hSp0Eq⟩, hOut⟩
  subst hmEq; cases hOut
  have hPost :
      (interpBufMem arm64V4Arch.logic
        [.init baseU .full (vec32ToBytes (hwInvNttTailVecs v2)),
         .init (ab 0 + 2032#64) .full sp0', .init (ab 0 + 2064#64) .full sp1'] ∗ F) ⊢
      (ptsTo baseU .full (vec32ToBytes (hwInvNttTailVecs v2)) ∗
       ptsTo (ab 0 + 2032#64) .full sp0' ∗
       ptsTo (ab 0 + 2064#64) .full sp1' ∗ F) := by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; sep_perm
  exact Entails.trans hPost (hNext sp0' sp1' hSp0' hSp1' hSp0Eq)

/-! ## 8. Part A Completion (`b248_loop`, `b213`, `b249`, & 4-Row Outer Loop → `b250`) -/

private theorem neonInvNttMontgomery16_size {p : Poly16} (hp : p.size = 256) :
    (neonInvNttMontgomery16 p).size = 256 := by
  dsimp only [neonInvNttMontgomery16]
  rw [Array.size_map]
  exact Decaps768InvNttPure.neonInvNttStage16_size (len := 128) (barrettFirst := true)
    (Decaps768InvNttPure.neonInvNttStage16_size (len := 64) (barrettFirst := true)
      (Decaps768InvNttPure.neonInvNttStage16_size (len := 32) (barrettFirst := true)
        (Decaps768InvNttPure.neonInvNttStage16_size (len := 16) (barrettFirst := true)
          (Decaps768InvNttPure.neonInvNttStage16_size (len := 8) (barrettFirst := false)
            (Decaps768InvNttPure.neonInvNttStage16_size (len := 4) (barrettFirst := false)
              (Decaps768InvNttPure.neonInvNttStage16_size (len := 2) (barrettFirst := true)
                hp (by omega) (by decide))
              (by omega) (by decide))
            (by omega) (by decide))
          (by omega) (by decide))
        (by omega) (by decide))
      (by omega) (by decide))
    (by omega) (by decide)

private theorem kyberEncDot4Poly_size (a0 a1 a2 a3 r0 r1 r2 r3 : Poly16) :
    (kyberEncDot4Poly a0 a1 a2 a3 r0 r1 r2 r3).size = 256 := by
  simp only [kyberEncDot4Poly, polyAdd16, Array.size_ofFn]

private theorem kyberEncUPoly_size (a0 a1 a2 a3 r0 r1 r2 r3 e1 : Poly16) :
    (kyberEncUPoly a0 a1 a2 a3 r0 r1 r2 r3 e1).size = 256 := by
  simp only [kyberEncUPoly, polyAdd16, Array.size_map, Array.size_ofFn]

private def hwFromMontAddBarrett248 (v e : BitVec 128) : BitVec 128 :=
  hwBarrett8h (simdAdd8h e (Decaps768ReencVPure.hwMont1441_8h v))

private theorem hwFromMontAddBarrett248_polyVec128
    {dotP e1 : Poly16} (hdot : dotP.size = 256) (k : Fin 32) :
    hwFromMontAddBarrett248 (PolyVec128 (neonInvNttMontgomery16 dotP) k) (PolyVec128 e1 k) =
      PolyVec128 ((polyAdd16 (neonPolyInvNttFromMontInv16 dotP) e1).map neonBarrettReduce16) k := by
  have hExt : ∀ u v : BitVec 128, (∀ j : Fin 8, lane16 u j = lane16 v j) → u = v := fun u v h => by
    rw [← pack8x16_lane16 u, ← pack8x16_lane16 v]; congr 1; funext j; exact h j
  apply hExt; intro j
  have hInvSz : (neonInvNttMontgomery16 dotP).size = 256 := neonInvNttMontgomery16_size hdot
  have hIdx : 8 * k.val + j.val < 256 := by omega
  have hMont : lane16 (Decaps768ReencVPure.hwMont1441_8h (PolyVec128 (neonInvNttMontgomery16 dotP) k)) j =
      neonMontgomeryMul16 (lane16 (PolyVec128 (neonInvNttMontgomery16 dotP) k) j) 1441#16 := by
    unfold Decaps768ReencVPure.hwMont1441_8h neonMontgomeryMul16 neonMontgomeryReduce16
    simp only [lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h,
      lane16_dup8x16]
    have hm : lane16 (PolyVec128 (neonInvNttMontgomery16 dotP) k) j * 55457#16 =
        (lane16 (PolyVec128 (neonInvNttMontgomery16 dotP) k) j * 1441#16) * 62209#16 := by
      rw [BitVec.mul_assoc]; rfl
    rw [hm]
  unfold hwFromMontAddBarrett248
  rw [hwBarrett8h_eq, lane16_simdBarrett8h, lane16_simdAdd8h, hMont, BitVec.add_comm]
  simp only [lane16_polyVec128, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    polyAdd16, Array.getElem?_ofFn, hIdx, dite_true, neonPolyInvNttFromMontInv16,
    Option.map_some, Option.getD_some]
  rw [Array.getElem?_eq_getElem (by omega : 8 * k.val + j.val < (neonInvNttMontgomery16 dotP).size)]
  rfl

private def blk248 : V4Block := getKencBlk 248
private def blk213 : V4Block := getKencBlk 213
private def blk249 : V4Block := getKencBlk 249

private def kencB249Args (ab0 zetasPtr x29Val ro38 ro39 : BitVec 64) (i : Nat) : List Val :=
  [ .int .w64 (ro38 &&& 18446744073709547520#64),
    .int .w64 20159#64,
    .int .w64 (ro39 &&& 18446744073709547520#64),
    .int .w64 (ab0 + BitVec.ofNat 64 (28912 + 512 * i)),
    .int .w64 (ab0 + BitVec.ofNat 64 (26832 + 512 * i)),
    .int .w64 (ab0 + 10800#64),
    .int .w64 zetasPtr,
    .int .w64 (ab0 + 28896#64),
    .int .w64 1441#64,
    .int .w64 55457#64,
    .int .w64 x29Val,
    .v128 0#128,
    .int .w64 (ab0 + BitVec.ofNat 64 (2608 + 2048 * i)),
    .v128 kencV11,
    .v128 kencV23,
    .int .w64 (BitVec.ofNat 64 (512 * i + 16)),
    .int .w64 (BitVec.ofNat 64 (i + 1)),
    .int .w64 (ab0 + 24768#64),
    .int .w64 3329#64,
    .int .w64 62209#64,
    .int .w64 (ab0 + 12880#64),
    .int .w64 (zetasPtr + 134#64) ]

private def step248Tail (p0 p1 p2 p4 p5 p6 p7 p8 p11 p12 p13 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Val)
    (baseU baseE1 : BitVec 64) (dqE1 : Dfrac) (u0 u1 e0 e1 : BitVec 128) :
    Option (SymVal × List SymVal × List SymVal × List SymBuf) :=
  let senv0 : List SymVal :=
    [ .ptr 0 16,
      .val p26, .val p25, .val p24, .val p23, .val p22, .val p21, .val p20, .val p19, .val p18,
      .val (.v128 (dup8x16 3329#16)), .val (.v128 (dup8x16 0xf2ff#16)),
      .val (.v128 (dup8x16 20159#16)), .val (.v128 (dup8x16 1024#16)),
      .val p13, .val p12, .val p11,
      .val (.int .w64 55457#64), .val (.int .w64 1441#64),
      .val p8, .val p7, .val p6, .val p5, .val p4, .ptr 1 16, .val p2, .val p1, .val p0 ]
  let sbU : SymBuf :=
    { base := baseU, dq := .full, len := 32, constBytes := none,
      cache16 := [(0, u0), (16, u1)], cache8 := [], chunk16 := none }
  let sbE1 : SymBuf :=
    { base := baseE1, dq := dqE1, len := 32, constBytes := none,
      cache16 := [(0, e0), (16, e1)], cache8 := [], chunk16 := none }
  match stepOpsRFast (fun _ => none) 99 [] (blk248.ops.drop 1) senv0 [sbU, sbE1] with
  | some (senv', sbufs') =>
      match blk248.term with
      | .condBr cv _ tArgs _ fArgs =>
          some (symEnvGet senv' cv, tArgs.map (symEnvGet senv'), fArgs.map (symEnvGet senv'), sbufs')
      | _ => none
  | none => none

private theorem step248Tail_eq
    (p0 p1 p2 p4 p5 p6 p7 p8 p11 p12 p13 p18 p19 p20 p22 p23 p24 p26 : Val)
    (x15 rem : BitVec 64) (baseU baseE1 : BitVec 64) (dqE1 : Dfrac) (u0 u1 e0 e1 : BitVec 128) :
    step248Tail p0 p1 p2 p4 p5 p6 p7 p8 p11 p12 p13 p18 p19 p20 (.int .w64 x15) p22 p23 p24
      (.int .w64 rem) p26 baseU baseE1 dqE1 u0 u1 e0 e1 =
      some (
        .val (.bool (!((rem - 1#64) == 0#64))),
        [ .val p0, .val p1, .val p2, .ptr 1 48, .val p4, .val p5, .val p6, .val p7, .val p8,
          .val (.int .w64 1441#64), .val (.int .w64 55457#64), .val p11, .val p12, .val p13,
          .val (.v128 (dup8x16 1024#16)), .val (.v128 (dup8x16 20159#16)),
          .val (.v128 (dup8x16 0xf2ff#16)), .val (.v128 (dup8x16 3329#16)),
          .val p18, .val p19, .val p20, .val (.int .w64 (x15 + 32#64)),
          .val p22, .val p23, .val p24, .val (.int .w64 (rem - 1#64)), .val p26 ],
        [ .val p0, .val p1, .val p2, .val p4, .val p5, .val p6, .val p7, .val p8,
          .val (.int .w64 1441#64), .val (.int .w64 55457#64), .val p11, .val p12, .val p13,
          .val (.v128 (dup8x16 1024#16)), .val (.v128 (dup8x16 0xf2ff#16)),
          .val p18, .val p19, .val p20, .val p22, .val p23, .val p24, .val p26 ],
        [ { base := baseU, dq := .full, len := 32, constBytes := none,
            cache16 := [(16, hwFromMontAddBarrett248 u1 e1), (0, hwFromMontAddBarrett248 u0 e0)],
            cache8 := [], chunk16 := none },
          { base := baseE1, dq := dqE1, len := 32, constBytes := none,
            cache16 := [(0, e0), (16, e1)], cache8 := [], chunk16 := none } ]) := by
  rfl

private theorem b248_iter_step
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetasPtr x29Val : BitVec 64} {dqE1 : Dfrac} {i c : Nat} (hc : c < 16)
    {u0 u1 e0 e1 : BitVec 128} {regs : RegEnv} {F : SepProp}
    (hNext :
      (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i + 32 * c)) .full
        (enc128 (hwFromMontAddBarrett248 u0 e0) ++ enc128 (hwFromMontAddBarrett248 u1 e1)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (26816 + 512 * i + 32 * c)) dqE1
        (enc128 e0 ++ enc128 e1) ∗ F) ⊢
      (if c + 1 < 16 then
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 248
          (kencB248Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i (c + 1)) regs
       else
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 249
          (kencB249Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i) regs)) :
    (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i + 32 * c)) .full (enc128 u0 ++ enc128 u1) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (26816 + 512 * i + 32 * c)) dqE1 (enc128 e0 ++ enc128 e1) ∗ F) ⊢
    arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 248
      (kencB248Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i c) regs := by
  let baseU := ab 0 + BitVec.ofNat 64 (28896 + 512 * i + 32 * c)
  let baseE1 := ab 0 + BitVec.ofNat 64 (26816 + 512 * i + 32 * c)
  let uIn := enc128 u0 ++ enc128 u1
  let eIn := enc128 e0 ++ enc128 e1
  let uOut := enc128 (hwFromMontAddBarrett248 u0 e0) ++ enc128 (hwFromMontAddBarrett248 u1 e1)
  have hULen : uIn.length = 32 := by simp [uIn, enc128_length]
  have hELen : eIn.length = 32 := by simp [eIn, enc128_length]
  have hU16 : ab 0 + 28896#64 + BitVec.ofNat 64 (512 * i + 16 + 32 * c) = baseU + 16#64 := by
    dsimp only [baseU]
    rw [BitVec.add_assoc, BitVec.add_assoc,
        show (28896#64 : BitVec 64) = BitVec.ofNat 64 28896 from rfl,
        show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        show 28896 + (512 * i + 16 + 32 * c) = 28896 + 512 * i + 32 * c + 16 by omega]
  have hE16 : ab 0 + BitVec.ofNat 64 (26832 + 512 * i + 32 * c) = baseE1 + 16#64 := by
    dsimp only [baseE1]
    rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        ← BitVec.ofNat_add, show 26816 + 512 * i + 32 * c + 16 = 26832 + 512 * i + 32 * c by omega]
  have hE48 : baseE1 + 48#64 = ab 0 + BitVec.ofNat 64 (26832 + 512 * i + 32 * (c + 1)) := by
    dsimp only [baseE1]
    rw [BitVec.add_assoc, show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl,
        ← BitVec.ofNat_add, show 26816 + 512 * i + 32 * c + 48 = 26832 + 512 * i + 32 * (c + 1) by omega]
  have hX15 : BitVec.ofNat 64 (512 * i + 16 + 32 * c) + 32#64 =
      BitVec.ofNat 64 (512 * i + 16 + 32 * (c + 1)) := by
    rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add,
        show 512 * i + 16 + 32 * c + 32 = 512 * i + 16 + 32 * (c + 1) by omega]
  have hRem : BitVec.ofNat 64 (16 - c) - 1#64 = BitVec.ofNat 64 (16 - (c + 1)) := by
    have hEq : 16 - c = (16 - (c + 1)) + 1 := by omega
    rw [hEq, BitVec.ofNat_add, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl]
    bv_solve
  have hCond : (!((BitVec.ofNat 64 (16 - c) - 1#64) == 0#64)) = decide (c + 1 < 16) := by
    have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨
           c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hBlk : mlkemV5KyberEnc_l1.blocks[248]? = some blk248 := by decide
  let senv0 : List SymVal :=
    [ .ptr 0 16,
      .val (.int .w64 (zetasPtr + 134#64)), .val (.int .w64 (BitVec.ofNat 64 (16 - c))),
      .val (.int .w64 (ab 0 + 12880#64)), .val (.int .w64 62209#64), .val (.int .w64 3329#64),
      .val (.int .w64 (BitVec.ofNat 64 (512 * i + 16 + 32 * c))),
      .val (.int .w64 (ab 0 + 24768#64)), .val (.int .w64 (BitVec.ofNat 64 (i + 1))),
      .val (.int .w64 (BitVec.ofNat 64 (512 * i + 16))),
      .val (.v128 (dup8x16 3329#16)), .val (.v128 (dup8x16 0xf2ff#16)),
      .val (.v128 (dup8x16 20159#16)), .val (.v128 (dup8x16 1024#16)),
      .val (.int .w64 (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i))),
      .val (.v128 0#128), .val (.int .w64 x29Val),
      .val (.int .w64 55457#64), .val (.int .w64 1441#64),
      .val (.int .w64 (ab 0 + 28896#64)), .val (.int .w64 zetasPtr),
      .val (.int .w64 (ab 0 + 10800#64)),
      .val (.int .w64 (ab 0 + BitVec.ofNat 64 (26832 + 512 * i))),
      .val (.int .w64 (ab 0 + BitVec.ofNat 64 (28912 + 512 * i))),
      .ptr 1 16,
      .val (.int .w64 (envCtx.symAddr 39 &&& 18446744073709547520#64)),
      .val (.int .w64 20159#64),
      .val (.int .w64 (envCtx.symAddr 38 &&& 18446744073709547520#64)) ]
  let sbU0 : SymBuf :=
    { base := baseU, dq := .full, len := 32, constBytes := none,
      cache16 := [(0, u0), (16, u1)], cache8 := [], chunk16 := none }
  let sbE0 : SymBuf :=
    { base := baseE1, dq := dqE1, len := 32, constBytes := none,
      cache16 := [(0, e0), (16, e1)], cache8 := [], chunk16 := none }
  have hEq := step248Tail_eq
    (.int .w64 (envCtx.symAddr 38 &&& 18446744073709547520#64))
    (.int .w64 20159#64)
    (.int .w64 (envCtx.symAddr 39 &&& 18446744073709547520#64))
    (.int .w64 (ab 0 + BitVec.ofNat 64 (28912 + 512 * i)))
    (.int .w64 (ab 0 + BitVec.ofNat 64 (26832 + 512 * i)))
    (.int .w64 (ab 0 + 10800#64))
    (.int .w64 zetasPtr)
    (.int .w64 (ab 0 + 28896#64))
    (.int .w64 x29Val)
    (.v128 0#128)
    (.int .w64 (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i)))
    (.int .w64 (BitVec.ofNat 64 (512 * i + 16)))
    (.int .w64 (BitVec.ofNat 64 (i + 1)))
    (.int .w64 (ab 0 + 24768#64))
    (.int .w64 3329#64)
    (.int .w64 62209#64)
    (.int .w64 (ab 0 + 12880#64))
    (.int .w64 (zetasPtr + 134#64))
    (BitVec.ofNat 64 (512 * i + 16 + 32 * c))
    (BitVec.ofNat 64 (16 - c))
    baseU baseE1 dqE1 u0 u1 e0 e1
  unfold step248Tail at hEq
  cases hOps : stepOpsRFast (fun _ => none) 99 [] (blk248.ops.drop 1) senv0 [sbU0, sbE0] with
  | none =>
      change (match stepOpsRFast (fun _ => none) 99 [] (blk248.ops.drop 1) senv0 [sbU0, sbE0] with
        | some _ => _ | none => none) = _ at hEq
      rw [hOps] at hEq; cases hEq
  | some p =>
      rcases p with ⟨senv', sbufs'⟩
      have hTerm248 : blk248.term =
          .condBr 0 248 [79, 78, 77, 15, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 35, 57, 56, 55, 42, 53]
                    249 [79, 78, 77, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 63, 61, 60, 59, 57, 56, 55, 53] := by decide
      change (match stepOpsRFast (fun _ => none) 99 [] (blk248.ops.drop 1) senv0 [sbU0, sbE0] with
        | some (senv', sbufs') =>
            match blk248.term with
            | .condBr cv _ tArgs _ fArgs =>
                some (symEnvGet senv' cv, tArgs.map (symEnvGet senv'), fArgs.map (symEnvGet senv'), sbufs')
            | _ => none
        | none => none) = _ at hEq
      rw [hOps, hTerm248] at hEq
      dsimp only at hEq
      injection hEq with hTup
      injection hTup with hCv hRest1
      injection hRest1 with hTArgs hRest2
      injection hRest2 with hFArgs hBufs'
      let bases : Nat → BitVec 64 := fun k => match k with | 0 => baseU | 1 => baseE1 | _ => ab 0
      have hMatchU : sbU0.Matches (.init baseU .full uIn) := by
        refine ⟨uIn, rfl, hULen, (by dsimp only [sbU0]; omega),
          (fun _ h => by dsimp only [sbU0] at h; cases h), ?_,
          (fun _ _ h => by dsimp only [sbU0] at h; cases h),
          (fun _ _ h => by dsimp only [sbU0] at h; cases h)⟩
        intro off v hLk
        simp only [sbU0, lookupNat, Nat.beq_eq] at hLk
        split at hLk
        · rename_i h0; subst h0; cases hLk
          exact ⟨by omega, by dsimp only [sbU0]; omega, by simp [uIn, enc128_length]⟩
        · split at hLk
          · rename_i h16; subst h16; cases hLk
            refine ⟨by omega, by dsimp only [sbU0]; omega, ?_⟩
            simp [uIn, enc128_length]
          · cases hLk
      have hMatchE : sbE0.Matches (.init baseE1 dqE1 eIn) := by
        refine ⟨eIn, rfl, hELen, (by dsimp only [sbE0]; omega),
          (fun _ h => by dsimp only [sbE0] at h; cases h), ?_,
          (fun _ _ h => by dsimp only [sbE0] at h; cases h),
          (fun _ _ h => by dsimp only [sbE0] at h; cases h)⟩
        intro off v hLk
        simp only [sbE0, lookupNat, Nat.beq_eq] at hLk
        split at hLk
        · rename_i h0; subst h0; cases hLk
          exact ⟨by omega, by dsimp only [sbE0]; omega, by simp [eIn, enc128_length]⟩
        · split at hLk
          · rename_i h16; subst h16; cases hLk
            refine ⟨by omega, by dsimp only [sbE0]; omega, ?_⟩
            simp [eIn, enc128_length]
          · cases hLk
      have hReach : BufReaches (promoteFn mlkemV5KyberEnc_l1 kyberEncPlan) envCtx.symAddr ab cfg.tlsBase
          (fun out m' =>
            m' = [.init baseU .full uOut, .init baseE1 dqE1 eIn] ∧
            out = if c + 1 < 16 then
              .jump 248 (kencB248Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i (c + 1)) regs
            else
              .jump 249 (kencB249Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i) regs)
          248 (kencB248Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i c) regs
          [.init baseU .full uIn, .init baseE1 dqE1 eIn] arm64BufRawSem := by
        apply bufReaches_keptAllocaPlan
        refine bufReaches_step_blk hBlk ?_
        have hOpsSplit : blk248.ops.map PromotedOp.orig =
            PromotedOp.orig (Op.pure (.bin .add .w64) [18, 5]) :: ((blk248.ops.drop 1).map PromotedOp.orig ++ []) := by
          have hH : blk248.ops = Op.pure (.bin .add .w64) [18, 5] :: blk248.ops.drop 1 := by decide
          rw [hH]; simp
        rw [hOpsSplit]
        refine buf_step_pure_val (v := .int .w64 (baseU + 16#64)) ?_ ?_
        · simp only [kencB248Args, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.cons_append, envGetList, List.map_cons, List.map_nil, envGet,
            List.getD_cons_succ, List.getD_cons_zero, evalCorePureOp, evalBinOp, argAt, Val.asInt]
          exact congrArg (Val.int .w64) hU16
        have hEnv0 : Val.int .w64 (baseU + 16#64) ::
            (kencB248Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i c).reverse =
            senv0.map (SymVal.eval bases) := by
          simp only [senv0, kencB248Args, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.cons_append, List.map_cons, List.map_nil, SymVal.eval, bases,
            hE16, kencV11_eq, kencV23_eq]
        rw [hEnv0]
        refine bufFuncMReaches_of_stepOpsRFast (bases := bases)
          (fun idx sb hsb => by
            cases idx with
            | zero => simp at hsb; subst hsb; rfl
            | succ idx => cases idx with | zero => simp at hsb; subst hsb; rfl | succ _ => simp at hsb)
          (fun _ _ h => by cases h) rfl (fun _ _ _ h => by cases h)
          hOps (symBufsMatch_cons hMatchU (symBufsMatch_cons hMatchE symBufsMatch_nil)) ?_
        intro m' hM'
        rw [hBufs'] at hM'
        rcases symBufsMatch_cons_elim hM' with ⟨cU', rest1, rfl, hMU', hRest1⟩
        rcases symBufsMatch_cons_elim hRest1 with ⟨cE', rest2, rfl, hME', hRest2⟩
        have hR2 : rest2 = [] := symBufsMatch_nil_elim hRest2; subst hR2
        rcases hMU' with ⟨bsU', rfl, hLenU', _, _, hC16U', _, _⟩
        rcases hME' with ⟨bsE', rfl, hLenE', _, _, hC16E', _, _⟩
        have hUOutEq : bsU' = uOut := by
          have h0 := (hC16U' 0 (hwFromMontAddBarrett248 u0 e0) rfl).2.2
          have h16 := (hC16U' 16 (hwFromMontAddBarrett248 u1 e1) rfl).2.2
          have hDrop16 : (bsU'.drop 16).take 16 = bsU'.drop 16 :=
            List.take_of_length_le (by rw [List.length_drop, hLenU']; dsimp only; omega)
          have hSp : bsU' = bsU'.take 16 ++ (bsU'.drop 16).take 16 := by
            rw [hDrop16, List.take_append_drop]
          rw [hSp, show bsU'.take 16 = (bsU'.drop 0).take 16 from rfl, h0, h16]
        have hEOutEq : bsE' = eIn := by
          have h0 := (hC16E' 0 e0 rfl).2.2
          have h16 := (hC16E' 16 e1 rfl).2.2
          have hDrop16 : (bsE'.drop 16).take 16 = bsE'.drop 16 :=
            List.take_of_length_le (by rw [List.length_drop, hLenE']; dsimp only; omega)
          have hSp : bsE' = bsE'.take 16 ++ (bsE'.drop 16).take 16 := by
            rw [hDrop16, List.take_append_drop]
          rw [hSp, show bsE'.take 16 = (bsE'.drop 0).take 16 from rfl, h0, h16]
        subst bsU'; subst bsE'
        rw [hTerm248]
        refine bufFuncMReaches_condBr_sym (cond := decide (c + 1 < 16))
          (by rw [hCv]; simp only [SymVal.eval, hCond]) ?_
        by_cases hlt : c + 1 < 16
        · simp only [hlt, decide_true, ↓reduceIte]
          rw [hTArgs]
          simp only [List.map_cons, List.map_nil, SymVal.eval, bases, hE48, hX15, hRem]
          exact BufReaches.done _ _ _ _ ⟨rfl, rfl⟩
        · simp only [hlt, decide_false, ↓reduceIte]
          rw [hFArgs]
          simp only [List.map_cons, List.map_nil, SymVal.eval, bases]
          exact BufReaches.done _ _ _ _ ⟨rfl, rfl⟩
      have hPre :
          (ptsTo baseU .full uIn ∗ ptsTo baseE1 dqE1 eIn ∗ F) ⊢
          (interpBufMem arm64V4Arch.logic [.init baseU .full uIn, .init baseE1 dqE1 eIn] ∗ F) := by
        simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; sep_perm
      refine Entails.trans hPre ?_
      refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_kyberEnc hReach ?_
        (fun _ _ _ h => by rcases h with ⟨_, h⟩; split at h <;> cases h)
      intro nb nvs regs' mEnd ⟨hmEnd, hOut⟩
      subst hmEnd
      have hPost :
          (interpBufMem arm64V4Arch.logic [.init baseU .full uOut, .init baseE1 dqE1 eIn] ∗ F) ⊢
          (ptsTo baseU .full uOut ∗ ptsTo baseE1 dqE1 eIn ∗ F) := by
        simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; sep_perm
      refine Entails.trans hPost ?_
      by_cases hlt : c + 1 < 16
      · simp only [hlt, ↓reduceIte] at hOut hNext
        cases hOut; exact hNext
      · simp only [hlt, ↓reduceIte] at hOut hNext
        cases hOut; exact hNext

private theorem b248_loop
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetasPtr x29Val : BitVec 64} {dqE1 : Dfrac} {i : Nat} (hi : i < 4)
    {dotP e1 : Poly16} {regs : RegEnv} {F : SepProp}
    (hAb : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hdot : dotP.size = 256)
    (hNext :
      (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full
        (poly16ToBytes ((polyAdd16 (neonPolyInvNttFromMontInv16 dotP) e1).map neonBarrettReduce16)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (26816 + 512 * i)) dqE1 (poly16ToBytes e1) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 249
        (kencB249Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i) regs) :
    (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full
      (vec32ToBytes (PolyVec128 (neonInvNttMontgomery16 dotP))) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (26816 + 512 * i)) dqE1 (poly16ToBytes e1) ∗ F) ⊢
    arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 248
      (kencB248Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i 0) regs := by
  let vIn : Fin 32 → BitVec 128 := PolyVec128 (neonInvNttMontgomery16 dotP)
  let uPoly : Poly16 := (polyAdd16 (neonPolyInvNttFromMontInv16 dotP) e1).map neonBarrettReduce16
  let vOut : Fin 32 → BitVec 128 := PolyVec128 uPoly
  have hUSz : uPoly.size = 256 := by simp [uPoly, polyAdd16]
  have hVaU : (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)).toNat + 512 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 28896 + 512 * i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]; omega
  have hVaE1 : (ab 0 + BitVec.ofNat 64 (26816 + 512 * i)).toNat + 512 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 26816 + 512 * i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]; omega
  have hAux : ∀ rem : Nat, 0 < rem → rem ≤ 16 →
      let c := 16 - rem
      let cur := (vec32ToBytes vOut).take (32 * c) ++ (vec32ToBytes vIn).drop (32 * c)
      (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full cur ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (26816 + 512 * i)) dqE1 (poly16ToBytes e1) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 248
        (kencB248Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i c) regs := by
    intro rem hpos hrem
    induction rem with
    | zero => omega
    | succ r ih =>
        dsimp only
        let c := 16 - (r + 1)
        have hc : c < 16 := by omega
        let cur := (vec32ToBytes vOut).take (32 * c) ++ (vec32ToBytes vIn).drop (32 * c)
        have hCurLen : cur.length = 512 := by
          dsimp only [cur]
          rw [List.length_append, List.length_take, List.length_drop, vec32ToBytes_length, vec32ToBytes_length]
          omega
        have hE1Len : (poly16ToBytes e1).length = 512 := by
          rw [← vec32ToBytes_polyVec128 e1, vec32ToBytes_length]
        have hCurSlice : (cur.drop (32 * c)).take 32 =
            enc128 (vIn ⟨2 * c, by omega⟩) ++ enc128 (vIn ⟨2 * c + 1, by omega⟩) :=
          vec32ToBytes_prefix_slice vOut vIn c hc
        have hE1Slice : ((poly16ToBytes e1).drop (32 * c)).take 32 =
            enc128 (PolyVec128 e1 ⟨2 * c, by omega⟩) ++ enc128 (PolyVec128 e1 ⟨2 * c + 1, by omega⟩) := by
          rw [← vec32ToBytes_polyVec128 e1]
          exact vec32ToBytes_chunk32 (PolyVec128 e1) c hc
        have hAddrU : ab 0 + BitVec.ofNat 64 (28896 + 512 * i) + BitVec.ofNat 64 (32 * c) =
            ab 0 + BitVec.ofNat 64 (28896 + 512 * i + 32 * c) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have hAddrE1 : ab 0 + BitVec.ofNat 64 (26816 + 512 * i) + BitVec.ofNat 64 (32 * c) =
            ab 0 + BitVec.ofNat 64 (26816 + 512 * i + 32 * c) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have hStep1 :
            (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full cur ∗
             ptsTo (ab 0 + BitVec.ofNat 64 (26816 + 512 * i)) dqE1 (poly16ToBytes e1) ∗ F) ⊢
            (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i + 32 * c)) .full
              (enc128 (vIn ⟨2 * c, by omega⟩) ++ enc128 (vIn ⟨2 * c + 1, by omega⟩)) ∗
             ptsTo (ab 0 + BitVec.ofNat 64 (26816 + 512 * i + 32 * c)) dqE1
              (enc128 (PolyVec128 e1 ⟨2 * c, by omega⟩) ++ enc128 (PolyVec128 e1 ⟨2 * c + 1, by omega⟩)) ∗
             (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full (cur.take (32 * c)) ∗
              ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i) + BitVec.ofNat 64 (32 * c + 32)) .full (cur.drop (32 * c + 32)) ∗
              ptsTo (ab 0 + BitVec.ofNat 64 (26816 + 512 * i)) dqE1 ((poly16ToBytes e1).take (32 * c)) ∗
              ptsTo (ab 0 + BitVec.ofNat 64 (26816 + 512 * i) + BitVec.ofNat 64 (32 * c + 32)) dqE1 ((poly16ToBytes e1).drop (32 * c + 32)) ∗ F)) := by
          have hFU := ptsTo_focus_slice (base := ab 0 + BitVec.ofNat 64 (28896 + 512 * i))
            (dq := .full) (bs := cur) (32 * c) 32 (by omega) (by omega) (by omega)
          have hFE := ptsTo_focus_slice (base := ab 0 + BitVec.ofNat 64 (26816 + 512 * i))
            (dq := dqE1) (bs := poly16ToBytes e1) (32 * c) 32 (by omega) (by omega) (by omega)
          rw [hAddrU, hCurSlice] at hFU
          rw [hAddrE1, hE1Slice] at hFE
          rw [hFU, hFE]; sep_perm
        refine Entails.trans hStep1 ?_
        refine b248_iter_step hc ?_
        have hOut0 : hwFromMontAddBarrett248 (vIn ⟨2 * c, by omega⟩) (PolyVec128 e1 ⟨2 * c, by omega⟩) =
            vOut ⟨2 * c, by omega⟩ := hwFromMontAddBarrett248_polyVec128 hdot ⟨2 * c, by omega⟩
        have hOut1 : hwFromMontAddBarrett248 (vIn ⟨2 * c + 1, by omega⟩) (PolyVec128 e1 ⟨2 * c + 1, by omega⟩) =
            vOut ⟨2 * c + 1, by omega⟩ := hwFromMontAddBarrett248_polyVec128 hdot ⟨2 * c + 1, by omega⟩
        rw [hOut0, hOut1]
        have hPreULen : (cur.take (32 * c)).length = 32 * c := by rw [List.length_take, hCurLen]; omega
        have hMidULen : (enc128 (vOut ⟨2 * c, by omega⟩) ++ enc128 (vOut ⟨2 * c + 1, by omega⟩)).length = 32 := by
          simp [enc128_length]
        have hSufULen : (cur.drop (32 * c + 32)).length = 512 - (32 * c + 32) := by rw [List.length_drop, hCurLen]
        have hUnU := ptsTo_unfocus_slice (base := ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) (dq := .full)
          (pre := cur.take (32 * c))
          (mid := enc128 (vOut ⟨2 * c, by omega⟩) ++ enc128 (vOut ⟨2 * c + 1, by omega⟩))
          (suf := cur.drop (32 * c + 32)) (by omega)
        have hPreELen : ((poly16ToBytes e1).take (32 * c)).length = 32 * c := by rw [List.length_take, hE1Len]; omega
        have hMidELen : (enc128 (PolyVec128 e1 ⟨2 * c, by omega⟩) ++ enc128 (PolyVec128 e1 ⟨2 * c + 1, by omega⟩)).length = 32 := by
          simp [enc128_length]
        have hSufELen : ((poly16ToBytes e1).drop (32 * c + 32)).length = 512 - (32 * c + 32) := by
          rw [List.length_drop, hE1Len]
        have hUnE := ptsTo_unfocus_slice (base := ab 0 + BitVec.ofNat 64 (26816 + 512 * i)) (dq := dqE1)
          (pre := (poly16ToBytes e1).take (32 * c))
          (mid := enc128 (PolyVec128 e1 ⟨2 * c, by omega⟩) ++ enc128 (PolyVec128 e1 ⟨2 * c + 1, by omega⟩))
          (suf := (poly16ToBytes e1).drop (32 * c + 32)) (by omega)
        rw [hPreULen, hMidULen, hAddrU, vec32ToBytes_prefix_step vOut vIn c hc] at hUnU
        have hE1Rejoin :
            (poly16ToBytes e1).take (32 * c) ++
              (enc128 (PolyVec128 e1 ⟨2 * c, by omega⟩) ++ enc128 (PolyVec128 e1 ⟨2 * c + 1, by omega⟩)) ++
              (poly16ToBytes e1).drop (32 * c + 32) = poly16ToBytes e1 := by
          rw [← hE1Slice, List.append_assoc,
              show ((poly16ToBytes e1).drop (32 * c)).take 32 ++ (poly16ToBytes e1).drop (32 * c + 32) =
                (poly16ToBytes e1).drop (32 * c) by
                rw [← List.drop_drop, List.take_append_drop],
              List.take_append_drop]
        rw [hPreELen, hMidELen, hAddrE1, hE1Rejoin] at hUnE
        have hRejoin :
            (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i + 32 * c)) .full
              (enc128 (vOut ⟨2 * c, by omega⟩) ++ enc128 (vOut ⟨2 * c + 1, by omega⟩)) ∗
             ptsTo (ab 0 + BitVec.ofNat 64 (26816 + 512 * i + 32 * c)) dqE1
              (enc128 (PolyVec128 e1 ⟨2 * c, by omega⟩) ++ enc128 (PolyVec128 e1 ⟨2 * c + 1, by omega⟩)) ∗
             (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full (cur.take (32 * c)) ∗
              ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i) + BitVec.ofNat 64 (32 * c + 32)) .full (cur.drop (32 * c + 32)) ∗
              ptsTo (ab 0 + BitVec.ofNat 64 (26816 + 512 * i)) dqE1 ((poly16ToBytes e1).take (32 * c)) ∗
              ptsTo (ab 0 + BitVec.ofNat 64 (26816 + 512 * i) + BitVec.ofNat 64 (32 * c + 32)) dqE1 ((poly16ToBytes e1).drop (32 * c + 32)) ∗ F)) ⊢
            (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full
              ((vec32ToBytes vOut).take (32 * (c + 1)) ++ (vec32ToBytes vIn).drop (32 * (c + 1))) ∗
             ptsTo (ab 0 + BitVec.ofNat 64 (26816 + 512 * i)) dqE1 (poly16ToBytes e1) ∗ F) := by
          rw [← hUnU, ← hUnE]; sep_perm
        refine Entails.trans hRejoin ?_
        by_cases hlt : c + 1 < 16
        · simp only [hlt, ↓reduceIte]
          have hEqC : c + 1 = 16 - r := by omega
          rw [hEqC]
          exact ih (by omega) (by omega)
        · simp only [hlt, ↓reduceIte]
          have hC16 : 32 * (c + 1) = 512 := by omega
          rw [hC16, List.take_of_length_le (by rw [vec32ToBytes_length]),
              List.drop_of_length_le (by rw [vec32ToBytes_length]), List.append_nil,
              vec32ToBytes_polyVec128 uPoly]
          exact hNext
  simpa only [Nat.sub_self, Nat.mul_zero, List.take_zero, List.drop_zero, List.nil_append] using
    hAux 16 (by omega) (le_refl 16)

private def step213 (p0 p1 p2 p4 p5 p6 p7 p8 p9 p10 p11 p12 p14 p15 p16 p18 p19 p20 p21 p22 : Val)
    (x8 x26 x13 : BitVec 64) (ab0 : BitVec 64) :
    Option (BlockId × List SymVal × List SymBuf) :=
  let sargs0 : List SymVal :=
    [ .val p0, .val p1, .val p2, .val (.int .w64 x8), .val p4, .val p5, .val p6, .val p7,
      .val p8, .val p9, .val p10, .val p11, .val p12, .val (.int .w64 x26), .val p14, .val p15, .val p16,
      .val (.int .w64 x13), .val p18, .val p19, .val p20, .val p21, .val p22 ]
  let sbSlot : SymBuf :=
    { base := ab0 + 2464#64, dq := .full, len := 8, constBytes := none,
      cache16 := [], cache8 := [], chunk16 := none }
  stepBlockBrR mlkemV5KyberEnc_l1 (fun _ => none) 99 [(2464, 8, 0)] 213 sargs0 [sbSlot]

private theorem step213_eq
    (p0 p1 p2 p4 p5 p6 p7 p9 p10 p11 p12 p14 p15 p16 p18 p19 p20 p21 p22 : Val)
    (x8 x26 x13 x21 ab0 : BitVec 64) :
    step213 p0 p1 p2 p4 p5 p6 p7 (.int .w64 x21) p9 p10 p11 p12 p14 p15 p16 p18 p19 p20 p21 p22
      x8 x26 x13 ab0 =
      some (214,
        [ .val p0, .val p1, .val p2, .val (.int .w64 (0#64 ||| x26)), .val p4, .val p5, .val p6, .val p7,
          .val (.int .w64 x21), .val p9, .val p10, .val (.int .w64 (x21 + (x13 <<< 9#64))),
          .val p11, .val p12, .val (.int .w64 x26), .val (.int .w64 0#64), .val p14, .val p15, .val p16,
          .val (.int .w64 (x13 + 1#64)), .val p18, .val p19, .val p20, .val p21, .val p22 ],
        [ { base := ab0 + 2464#64, dq := .full, len := 8, constBytes := none,
            cache16 := [], cache8 := [(0, x8 + 2048#64)], chunk16 := none } ]) := by
  rfl

private def step249 (p0 p1 p2 p5 p6 p7 p8 p9 p10 p11 p13 p14 p16 p17 p18 p19 p20 p21 : Val)
    (x10 x11 x26 x12 slotVal ab0 : BitVec 64) :
    Option (SymVal × BlockId × List SymVal × BlockId × List SymVal × List SymBuf) :=
  let sargs0 : List SymVal :=
    [ .val p0, .val p1, .val p2, .val (.int .w64 x10), .val (.int .w64 x11),
      .val p5, .val p6, .val p7, .val p8, .val p9, .val p10, .val p11,
      .val (.int .w64 x26), .val p13, .val p14, .val (.int .w64 x12),
      .val p16, .val p17, .val p18, .val p19, .val p20, .val p21 ]
  let sbSlot : SymBuf :=
    { base := ab0 + 2464#64, dq := .full, len := 8, constBytes := none,
      cache16 := [], cache8 := [(0, slotVal)], chunk16 := none }
  stepBlockCondBrR mlkemV5KyberEnc_l1 (fun _ => none) 99 [(2464, 8, 0)] 249 sargs0 [sbSlot]

private theorem step249_eq
    (p0 p1 p2 p5 p6 p7 p8 p9 p10 p11 p13 p14 p16 p17 p18 p19 p20 p21 : Val)
    (x10 x11 x26 x12 slotVal ab0 : BitVec 64) :
    step249 p0 p1 p2 p5 p6 p7 p8 p9 p10 p11 p13 p14 p16 p17 p18 p19 p20 p21
      x10 x11 x26 x12 slotVal ab0 =
      some (.val (.bool (!((slotVal - 8192#64) == 0#64))),
        213,
        [ .val p0, .val p1, .val p2, .val (.int .w64 slotVal),
          .val (.int .w64 (x10 + 512#64)), .val (.int .w64 (x11 + 512#64)),
          .val p5, .val p6, .val p7, .val p8, .val p9, .val p10, .val p11,
          .val (.int .w64 (x26 + 2048#64)), .val p13, .val p14,
          .val (.int .w64 (x12 + 512#64)), .val p16, .val p17, .val p18, .val p19, .val p20, .val p21 ],
        250,
        [ .val p5, .val p10 ],
        [ { base := ab0 + 2464#64, dq := .full, len := 8, constBytes := none,
            cache16 := [], cache8 := [(0, slotVal)], chunk16 := none } ]) := by
  rfl

private theorem b213_step
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetasPtr x29Val : BitVec 64} {i : Nat} (hi : i < 4)
    {slotBs : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hSlotLen : slotBs.length = 8)
    (hNext :
      (ptsTo (ab 0 + 2464#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (2048 * (i + 1))))) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 214
        (kencB214Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i 0) regs) :
    (ptsTo (ab 0 + 2464#64) .full slotBs ∗ F) ⊢
    arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 213
      (kencB213Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i) regs := by
  have hShift : BitVec.ofNat 64 i <<< 9#64 = BitVec.ofNat 64 (512 * i) := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rfl
  have hBaseU : ab 0 + 28896#64 + (BitVec.ofNat 64 i <<< 9#64) =
      ab 0 + BitVec.ofNat 64 (28896 + 512 * i) := by
    rw [hShift, BitVec.add_assoc, show (28896#64 : BitVec 64) = BitVec.ofNat 64 28896 from rfl,
        ← BitVec.ofNat_add]
  have hI1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  have hNextOff : BitVec.ofNat 64 (2048 * i) + 2048#64 = BitVec.ofNat 64 (2048 * (i + 1)) := by
    rw [show (2048#64 : BitVec 64) = BitVec.ofNat 64 2048 from rfl, ← BitVec.ofNat_add,
        show 2048 * i + 2048 = 2048 * (i + 1) by omega]
  have hEq := step213_eq
    (.int .w64 (envCtx.symAddr 38 &&& 18446744073709547520#64))
    (.int .w64 20159#64)
    (.int .w64 (envCtx.symAddr 39 &&& 18446744073709547520#64))
    (.int .w64 (ab 0 + BitVec.ofNat 64 (28912 + 512 * i)))
    (.int .w64 (ab 0 + BitVec.ofNat 64 (26832 + 512 * i)))
    (.int .w64 (ab 0 + 10800#64))
    (.int .w64 zetasPtr)
    (.int .w64 1441#64) (.int .w64 55457#64)
    (.int .w64 x29Val) (.v128 0#128)
    (.v128 kencV11) (.v128 kencV23)
    (.int .w64 (BitVec.ofNat 64 (512 * i + 16)))
    (.int .w64 (ab 0 + 24768#64))
    (.int .w64 3329#64) (.int .w64 62209#64)
    (.int .w64 (ab 0 + 12880#64)) (.int .w64 (zetasPtr + 134#64))
    (BitVec.ofNat 64 (2048 * i)) (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i))
    (BitVec.ofNat 64 i) (ab 0 + 28896#64) (ab 0)
  unfold step213 at hEq
  let bases : Nat → BitVec 64 := fun k => match k with | 0 => ab 0 + 2464#64 | _ => ab 0
  have hReach : BufReaches (promoteFn mlkemV5KyberEnc_l1 kyberEncPlan) envCtx.symAddr ab cfg.tlsBase
      (fun out m' =>
        m' = [.init (ab 0 + 2464#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (2048 * (i + 1)))))] ∧
        out = .jump 214 (kencB214Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i 0) regs)
      213 (kencB213Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i) regs
      [.init (ab 0 + 2464#64) .full slotBs] arm64BufRawSem := by
    apply bufReaches_keptAllocaPlan
    have hArgsIn : kencB213Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i =
        List.map (SymVal.eval bases)
          [ .val (.int .w64 (envCtx.symAddr 38 &&& 18446744073709547520#64)),
            .val (.int .w64 20159#64),
            .val (.int .w64 (envCtx.symAddr 39 &&& 18446744073709547520#64)),
            .val (.int .w64 (BitVec.ofNat 64 (2048 * i))),
            .val (.int .w64 (ab 0 + BitVec.ofNat 64 (28912 + 512 * i))),
            .val (.int .w64 (ab 0 + BitVec.ofNat 64 (26832 + 512 * i))),
            .val (.int .w64 (ab 0 + 10800#64)),
            .val (.int .w64 zetasPtr),
            .val (.int .w64 (ab 0 + 28896#64)),
            .val (.int .w64 1441#64), .val (.int .w64 55457#64),
            .val (.int .w64 x29Val), .val (.v128 0#128),
            .val (.int .w64 (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i))),
            .val (.v128 kencV11), .val (.v128 kencV23),
            .val (.int .w64 (BitVec.ofNat 64 (512 * i + 16))),
            .val (.int .w64 (BitVec.ofNat 64 i)),
            .val (.int .w64 (ab 0 + 24768#64)),
            .val (.int .w64 3329#64), .val (.int .w64 62209#64),
            .val (.int .w64 (ab 0 + 12880#64)), .val (.int .w64 (zetasPtr + 134#64)) ] := by
      simp only [kencB213Args, List.map_cons, List.map_nil, SymVal.eval]
    rw [hArgsIn]
    refine bufReaches_of_stepBlockBrR (bases := bases)
      (fun idx sb hsb => by cases idx with | zero => simp at hsb; subst hsb; rfl | succ _ => simp at hsb)
      (fun _ _ h => by cases h) rfl
      (fun start len bufIdx hMem => by simp at hMem; rcases hMem with ⟨rfl, rfl, rfl⟩; rfl)
      hEq
      (symBufsMatch_cons (by
        have hM := SymBuf.Matches.init_scratch (base := ab 0 + 2464#64) (bs := slotBs) (by omega)
        rwa [hSlotLen] at hM) symBufsMatch_nil) ?_
    intro m' hM'
    rcases symBufsMatch_cons_elim hM' with ⟨c0', rest, rfl, hM0', hRest⟩
    have hR : rest = [] := symBufsMatch_nil_elim hRest; subst hR
    rcases hM0' with ⟨bs0', rfl, hLen0', _, _, _, hC8, _⟩
    dsimp only at hLen0'
    have hVal := (hC8 0 (BitVec.ofNat 64 (2048 * i) + 2048#64) rfl).2.2
    have hBsEq : bs0' = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (2048 * (i + 1)))) := by
      rw [← hNextOff, ← hVal, List.drop_zero, List.take_of_length_le (by omega)]
    subst bs0'
    simp only [List.map_cons, List.map_nil, SymVal.eval, hBaseU, hI1, BitVec.zero_or]
    exact BufReaches.done _ _ _ _ ⟨rfl, by simp only [kencB214Args, Nat.mul_zero, Nat.add_zero]⟩
  have hPre :
      (ptsTo (ab 0 + 2464#64) .full slotBs ∗ F) ⊢
      (interpBufMem arm64V4Arch.logic [.init (ab 0 + 2464#64) .full slotBs] ∗ F) := by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; sep_perm
  refine Entails.trans hPre ?_
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_kyberEnc hReach ?_
    (fun _ _ _ h => by rcases h with ⟨_, h⟩; cases h)
  intro nb nvs regs' mEnd ⟨hmEnd, hOut⟩
  subst hmEnd; cases hOut
  have hPost :
      (interpBufMem arm64V4Arch.logic
        [.init (ab 0 + 2464#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (2048 * (i + 1)))))] ∗ F) ⊢
      (ptsTo (ab 0 + 2464#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (2048 * (i + 1))))) ∗ F) := by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; sep_perm
  exact Entails.trans hPost hNext

private theorem b249_step
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetasPtr x29Val : BitVec 64} {i : Nat} (hi : i < 4)
    {regs : RegEnv} {F : SepProp}
    (hNext :
      (ptsTo (ab 0 + 2464#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (2048 * (i + 1))))) ∗ F) ⊢
      (if i + 1 < 4 then
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 213
          (kencB213Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) (i + 1)) regs
       else
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 250
          [.int .w64 (ab 0 + 10800#64), .int .w64 x29Val] regs)) :
    (ptsTo (ab 0 + 2464#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (2048 * (i + 1))))) ∗ F) ⊢
    arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 249
      (kencB249Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i) regs := by
  let slotVal := BitVec.ofNat 64 (2048 * (i + 1))
  let slotBs := Val.encodeLE .w64 (.int .w64 slotVal)
  have hSlotLen : slotBs.length = 8 := by simp [slotBs, encodeLE_w64_eq_leBytes64, leBytes64]
  have hCond : (!((slotVal - 8192#64) == 0#64)) = decide (i + 1 < 4) := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hX10 : ab 0 + BitVec.ofNat 64 (28912 + 512 * i) + 512#64 =
      ab 0 + BitVec.ofNat 64 (28912 + 512 * (i + 1)) := by
    rw [BitVec.add_assoc, show (512#64 : BitVec 64) = BitVec.ofNat 64 512 from rfl,
        ← BitVec.ofNat_add, show 28912 + 512 * i + 512 = 28912 + 512 * (i + 1) by omega]
  have hX11 : ab 0 + BitVec.ofNat 64 (26832 + 512 * i) + 512#64 =
      ab 0 + BitVec.ofNat 64 (26832 + 512 * (i + 1)) := by
    rw [BitVec.add_assoc, show (512#64 : BitVec 64) = BitVec.ofNat 64 512 from rfl,
        ← BitVec.ofNat_add, show 26832 + 512 * i + 512 = 26832 + 512 * (i + 1) by omega]
  have hX26 : ab 0 + BitVec.ofNat 64 (2608 + 2048 * i) + 2048#64 =
      ab 0 + BitVec.ofNat 64 (2608 + 2048 * (i + 1)) := by
    rw [BitVec.add_assoc, show (2048#64 : BitVec 64) = BitVec.ofNat 64 2048 from rfl,
        ← BitVec.ofNat_add, show 2608 + 2048 * i + 2048 = 2608 + 2048 * (i + 1) by omega]
  have hX12 : BitVec.ofNat 64 (512 * i + 16) + 512#64 =
      BitVec.ofNat 64 (512 * (i + 1) + 16) := by
    rw [show (512#64 : BitVec 64) = BitVec.ofNat 64 512 from rfl,
        ← BitVec.ofNat_add, show 512 * i + 16 + 512 = 512 * (i + 1) + 16 by omega]
  have hEq := step249_eq
    (.int .w64 (envCtx.symAddr 38 &&& 18446744073709547520#64))
    (.int .w64 20159#64)
    (.int .w64 (envCtx.symAddr 39 &&& 18446744073709547520#64))
    (.int .w64 (ab 0 + 10800#64))
    (.int .w64 zetasPtr)
    (.int .w64 (ab 0 + 28896#64))
    (.int .w64 1441#64) (.int .w64 55457#64)
    (.int .w64 x29Val) (.v128 0#128)
    (.v128 kencV11) (.v128 kencV23)
    (.int .w64 (BitVec.ofNat 64 (i + 1)))
    (.int .w64 (ab 0 + 24768#64))
    (.int .w64 3329#64) (.int .w64 62209#64)
    (.int .w64 (ab 0 + 12880#64)) (.int .w64 (zetasPtr + 134#64))
    (ab 0 + BitVec.ofNat 64 (28912 + 512 * i))
    (ab 0 + BitVec.ofNat 64 (26832 + 512 * i))
    (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i))
    (BitVec.ofNat 64 (512 * i + 16))
    slotVal (ab 0)
  unfold step249 at hEq
  let bases : Nat → BitVec 64 := fun k => match k with | 0 => ab 0 + 2464#64 | _ => ab 0
  let sbSlot0 : SymBuf :=
    { base := ab 0 + 2464#64, dq := .full, len := 8, constBytes := none,
      cache16 := [], cache8 := [(0, slotVal)], chunk16 := none }
  have hMatchSlot : sbSlot0.Matches (.init (ab 0 + 2464#64) .full slotBs) := by
    refine ⟨slotBs, rfl, hSlotLen, (by dsimp only [sbSlot0]; omega),
      (fun _ h => by dsimp only [sbSlot0] at h; cases h),
      (fun _ _ h => by dsimp only [sbSlot0] at h; cases h), ?_,
      (fun _ _ h => by dsimp only [sbSlot0] at h; cases h)⟩
    intro off v hLk
    simp only [sbSlot0, lookupNat, Nat.beq_eq] at hLk
    split at hLk
    · rename_i h0; subst h0; cases hLk
      exact ⟨by omega, by dsimp only [sbSlot0]; omega, by rw [List.drop_zero, List.take_of_length_le (by omega)]⟩
    · cases hLk
  have hReach : BufReaches (promoteFn mlkemV5KyberEnc_l1 kyberEncPlan) envCtx.symAddr ab cfg.tlsBase
      (fun out m' =>
        m' = [.init (ab 0 + 2464#64) .full slotBs] ∧
        out = if i + 1 < 4 then
          .jump 213 (kencB213Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) (i + 1)) regs
        else
          .jump 250 [.int .w64 (ab 0 + 10800#64), .int .w64 x29Val] regs)
      249 (kencB249Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i) regs
      [.init (ab 0 + 2464#64) .full slotBs] arm64BufRawSem := by
    apply bufReaches_keptAllocaPlan
    have hArgsIn : kencB249Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i =
        List.map (SymVal.eval bases)
          [ .val (.int .w64 (envCtx.symAddr 38 &&& 18446744073709547520#64)),
            .val (.int .w64 20159#64),
            .val (.int .w64 (envCtx.symAddr 39 &&& 18446744073709547520#64)),
            .val (.int .w64 (ab 0 + BitVec.ofNat 64 (28912 + 512 * i))),
            .val (.int .w64 (ab 0 + BitVec.ofNat 64 (26832 + 512 * i))),
            .val (.int .w64 (ab 0 + 10800#64)),
            .val (.int .w64 zetasPtr),
            .val (.int .w64 (ab 0 + 28896#64)),
            .val (.int .w64 1441#64), .val (.int .w64 55457#64),
            .val (.int .w64 x29Val), .val (.v128 0#128),
            .val (.int .w64 (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i))),
            .val (.v128 kencV11), .val (.v128 kencV23),
            .val (.int .w64 (BitVec.ofNat 64 (512 * i + 16))),
            .val (.int .w64 (BitVec.ofNat 64 (i + 1))),
            .val (.int .w64 (ab 0 + 24768#64)),
            .val (.int .w64 3329#64), .val (.int .w64 62209#64),
            .val (.int .w64 (ab 0 + 12880#64)), .val (.int .w64 (zetasPtr + 134#64)) ] := by
      simp only [kencB249Args, List.map_cons, List.map_nil, SymVal.eval]
    rw [hArgsIn]
    refine bufReaches_of_stepBlockCondBrR (bases := bases) (cond := decide (i + 1 < 4))
      (fun idx sb hsb => by cases idx with | zero => simp at hsb; subst hsb; rfl | succ _ => simp at hsb)
      (fun _ _ h => by cases h) rfl
      (fun start len bufIdx hMem => by simp at hMem; rcases hMem with ⟨rfl, rfl, rfl⟩; rfl)
      hEq
      (by simp only [SymVal.eval, hCond])
      (symBufsMatch_cons hMatchSlot symBufsMatch_nil) ?_
    intro m' hM'
    rcases symBufsMatch_cons_elim hM' with ⟨c0', rest, rfl, hM0', hRest⟩
    have hR : rest = [] := symBufsMatch_nil_elim hRest; subst hR
    rcases hM0' with ⟨bs0', rfl, hLen0', _, _, _, hC8, _⟩
    dsimp only at hLen0'
    have hVal := (hC8 0 slotVal rfl).2.2
    have hBsEq : bs0' = slotBs := by
      dsimp only [slotBs]
      rw [← hVal, List.drop_zero, List.take_of_length_le (by omega)]
    subst bs0'
    by_cases hlt : i + 1 < 4
    · simp only [hlt, decide_true, ↓reduceIte, List.map_cons, List.map_nil, SymVal.eval, hX10, hX11, hX26, hX12]
      exact BufReaches.done _ _ _ _ ⟨rfl, rfl⟩
    · simp only [hlt, decide_false, ↓reduceIte]
      exact BufReaches.done _ _ _ _ ⟨rfl, rfl⟩
  have hPre :
      (ptsTo (ab 0 + 2464#64) .full slotBs ∗ F) ⊢
      (interpBufMem arm64V4Arch.logic [.init (ab 0 + 2464#64) .full slotBs] ∗ F) := by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; sep_perm
  refine Entails.trans hPre ?_
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_kyberEnc hReach ?_
    (fun _ _ _ h => by rcases h with ⟨_, h⟩; split at h <;> cases h)
  intro nb nvs regs' mEnd ⟨hmEnd, hOut⟩
  subst hmEnd
  have hPost :
      (interpBufMem arm64V4Arch.logic [.init (ab 0 + 2464#64) .full slotBs] ∗ F) ⊢
      (ptsTo (ab 0 + 2464#64) .full slotBs ∗ F) := by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; sep_perm
  refine Entails.trans hPost ?_
  by_cases hlt : i + 1 < 4
  · simp only [hlt, ↓reduceIte] at hOut hNext; cases hOut; exact hNext
  · simp only [hlt, ↓reduceIte] at hOut hNext; cases hOut; exact hNext

private theorem b213_b249_row_step
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetasPtr x29Val : BitVec 64} {dqZ : Dfrac} {i : Nat} (hi : i < 4)
    {a0 a1 a2 a3 r0 r1 r2 r3 e1 : Poly16}
    {sBytes sp2000 sp2032 sp2064 slotBs : List (BitVec 8)}
    {regs : RegEnv} {F : SepProp}
    (hAb : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hZva : zetasPtr.toNat + 256 ≤ 2 ^ 64)
    (hZLen : lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.length = 256)
    (hSLen : sBytes.length = 512)
    (hSp2000Len : sp2000.length = 16)
    (hSp2032Len : sp2032.length = 16)
    (hSp2064Len : sp2064.length = 400)
    (hSlotLen : slotBs.length = 8)
    (hNext : ∀ sEnd sp2000' sp2032' sp2064' slotBs' : List (BitVec 8),
      sEnd.length = 512 → sp2000'.length = 16 → sp2032'.length = 16 →
      sp2064'.length = 400 → slotBs'.length = 8 →
      sp2000' = cst16_off2720Atom.bytes → sp2032' = cst16_off2730Atom.bytes →
      (ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i)) .full (poly16ToBytes a0) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512)) .full (poly16ToBytes a1) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 1024)) .full (poly16ToBytes a2) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 1536)) .full (poly16ToBytes a3) ∗
       ptsTo (ab 0 + 24768#64) .full (poly16ToBytes r0) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 512)) .full (poly16ToBytes r1) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 1024)) .full (poly16ToBytes r2) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 1536)) .full (poly16ToBytes r3) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (26816 + 512 * i)) .full (poly16ToBytes e1) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full
         (poly16ToBytes (kyberEncUPoly a0 a1 a2 a3 r0 r1 r2 r3 e1)) ∗
       ptsTo (ab 0 + 12880#64) .full sEnd ∗
       ptsTo (ab 0 + 2000#64) .full sp2000' ∗
       ptsTo (ab 0 + 2032#64) .full sp2032' ∗
       ptsTo (ab 0 + 2064#64) .full sp2064' ∗
       ptsTo (ab 0 + 2464#64) .full slotBs' ∗
       ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
       ptsTo (envCtx.symAddr 38) .discarded cst16_off2720Atom.bytes ∗
       ptsTo (envCtx.symAddr 39) .discarded cst16_off2730Atom.bytes ∗ F) ⊢
      (if i + 1 < 4 then
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 213
          (kencB213Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) (i + 1)) regs
       else
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 250
          [.int .w64 (ab 0 + 10800#64), .int .w64 x29Val] regs)) :
    (ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i)) .full (poly16ToBytes a0) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512)) .full (poly16ToBytes a1) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 1024)) .full (poly16ToBytes a2) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 1536)) .full (poly16ToBytes a3) ∗
     ptsTo (ab 0 + 24768#64) .full (poly16ToBytes r0) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 512)) .full (poly16ToBytes r1) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 1024)) .full (poly16ToBytes r2) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 1536)) .full (poly16ToBytes r3) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (26816 + 512 * i)) .full (poly16ToBytes e1) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full (List.replicate 512 0#8) ∗
     ptsTo (ab 0 + 12880#64) .full sBytes ∗
     ptsTo (ab 0 + 2000#64) .full sp2000 ∗
     ptsTo (ab 0 + 2032#64) .full sp2032 ∗
     ptsTo (ab 0 + 2064#64) .full sp2064 ∗
     ptsTo (ab 0 + 2464#64) .full slotBs ∗
     ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
     ptsTo (envCtx.symAddr 38) .discarded cst16_off2720Atom.bytes ∗
     ptsTo (envCtx.symAddr 39) .discarded cst16_off2730Atom.bytes ∗ F) ⊢
    arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 213
      (kencB213Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) i) regs := by
  let dotP := kyberEncDot4Poly a0 a1 a2 a3 r0 r1 r2 r3
  have hDotSz : dotP.size = 256 := kyberEncDot4Poly_size a0 a1 a2 a3 r0 r1 r2 r3
  let slot1 := Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (2048 * (i + 1))))
  have hSlot1Len : slot1.length = 8 := by simp [slot1, encodeLE_w64_eq_leBytes64, leBytes64]
  let AR :=
    ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i)) .full (poly16ToBytes a0) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 512)) .full (poly16ToBytes a1) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 1024)) .full (poly16ToBytes a2) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 2048 * i + 1536)) .full (poly16ToBytes a3) ∗
    ptsTo (ab 0 + 24768#64) .full (poly16ToBytes r0) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 512)) .full (poly16ToBytes r1) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 1024)) .full (poly16ToBytes r2) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 1536)) .full (poly16ToBytes r3)
  let Ro :=
    ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
    ptsTo (envCtx.symAddr 38) .discarded cst16_off2720Atom.bytes ∗
    ptsTo (envCtx.symAddr 39) .discarded cst16_off2730Atom.bytes
  refine Entails.trans ?_ (b213_step hi hSlotLen
    (F := AR ∗ ptsTo (ab 0 + BitVec.ofNat 64 (26816 + 512 * i)) .full (poly16ToBytes e1) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full (List.replicate 512 0#8) ∗
          ptsTo (ab 0 + 12880#64) .full sBytes ∗ ptsTo (ab 0 + 2000#64) .full sp2000 ∗
          ptsTo (ab 0 + 2032#64) .full sp2032 ∗ ptsTo (ab 0 + 2064#64) .full sp2064 ∗ Ro ∗ F) ?_)
  · dsimp only [AR, Ro]; sep_perm
  refine Entails.trans ?_ (b214_b221_loop (dqZ := dqZ) hi hAb hZva hSLen
    (a0 := a0) (a1 := a1) (a2 := a2) (a3 := a3) (r0 := r0) (r1 := r1) (r2 := r2) (r3 := r3)
    (F := ptsTo (ab 0 + BitVec.ofNat 64 (26816 + 512 * i)) .full (poly16ToBytes e1) ∗
          ptsTo (ab 0 + 2000#64) .full sp2000 ∗ ptsTo (ab 0 + 2032#64) .full sp2032 ∗
          ptsTo (ab 0 + 2064#64) .full sp2064 ∗ ptsTo (ab 0 + 2464#64) .full slot1 ∗
          ptsTo (envCtx.symAddr 38) .discarded cst16_off2720Atom.bytes ∗
          ptsTo (envCtx.symAddr 39) .discarded cst16_off2730Atom.bytes ∗ F) ?_)
  · dsimp only [AR, Ro, slot1]; sep_perm
  intro sEnd hSEndLen
  rw [← vec32ToBytes_polyVec128 dotP]
  refine Entails.trans ?_ (b222_to_b226_step (dqZ := dqZ) (v0 := PolyVec128 dotP) hi hAb hZva hSp2000Len hZLen
    (F := AR ∗ ptsTo (ab 0 + BitVec.ofNat 64 (26816 + 512 * i)) .full (poly16ToBytes e1) ∗
          ptsTo (ab 0 + 12880#64) .full sEnd ∗ ptsTo (ab 0 + 2032#64) .full sp2032 ∗
          ptsTo (ab 0 + 2064#64) .full sp2064 ∗ ptsTo (ab 0 + 2464#64) .full slot1 ∗ F) ?_)
  · dsimp only [AR]; sep_perm
  refine Entails.trans ?_ (b226_to_b248_step (v2 := kencStage2Vecs (kencStage1Vecs (PolyVec128 dotP)))
    hSp2032Len hSp2064Len
    (F := AR ∗ ptsTo (ab 0 + BitVec.ofNat 64 (26816 + 512 * i)) .full (poly16ToBytes e1) ∗
          ptsTo (ab 0 + 12880#64) .full sEnd ∗
          ptsTo (ab 0 + 2000#64) .full (enc128 (word128OfBytesLE cst16_off2720Atom.bytes 0)) ∗
          ptsTo (ab 0 + 2464#64) .full slot1 ∗ Ro ∗ F) ?_)
  · dsimp only [AR, Ro]; sep_perm
  intro sp2032' sp2064' hSp2032' hSp2064' hSp2032'Eq
  have hTailEq : hwInvNttTailVecs (kencStage2Vecs (kencStage1Vecs (PolyVec128 dotP))) =
      PolyVec128 (neonInvNttMontgomery16 dotP) :=
    hwInvNttFull_polyVec128 hDotSz
      (fun c hc => kencStage1Vecs_pair (PolyVec128 dotP) c hc)
      (fun c hc => kencStage2Vecs_pair (kencStage1Vecs (PolyVec128 dotP)) c hc)
  rw [hTailEq]
  refine Entails.trans ?_ (b248_loop (dqE1 := .full) (e1 := e1) hi hAb hDotSz
    (F := AR ∗ ptsTo (ab 0 + 12880#64) .full sEnd ∗
          ptsTo (ab 0 + 2000#64) .full (enc128 (word128OfBytesLE cst16_off2720Atom.bytes 0)) ∗
          ptsTo (ab 0 + 2032#64) .full sp2032' ∗ ptsTo (ab 0 + 2064#64) .full sp2064' ∗
          ptsTo (ab 0 + 2464#64) .full slot1 ∗ Ro ∗ F) ?_)
  · dsimp only [AR, Ro]; sep_perm
  refine Entails.trans ?_ (b249_step hi
    (F := AR ∗ ptsTo (ab 0 + BitVec.ofNat 64 (26816 + 512 * i)) .full (poly16ToBytes e1) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 512 * i)) .full
            (poly16ToBytes (kyberEncUPoly a0 a1 a2 a3 r0 r1 r2 r3 e1)) ∗
          ptsTo (ab 0 + 12880#64) .full sEnd ∗
          ptsTo (ab 0 + 2000#64) .full (enc128 (word128OfBytesLE cst16_off2720Atom.bytes 0)) ∗
          ptsTo (ab 0 + 2032#64) .full sp2032' ∗ ptsTo (ab 0 + 2064#64) .full sp2064' ∗ Ro ∗ F) ?_)
  · dsimp only [AR, Ro, slot1, kyberEncUPoly, dotP]; sep_perm
  have hSp2000'Eq : enc128 (word128OfBytesLE cst16_off2720Atom.bytes 0) = cst16_off2720Atom.bytes := by
    have hLen38 : cst16_off2720Atom.bytes.length = 16 := by decide
    have hRd := drop_take16_eq_encodeLE_word128 (bs := cst16_off2720Atom.bytes) (off := 0) (by omega)
    rw [List.drop_zero, ← hLen38, List.take_length] at hRd
    exact hRd.symm
  refine Entails.trans ?_ (hNext sEnd (enc128 (word128OfBytesLE cst16_off2720Atom.bytes 0))
    sp2032' sp2064' slot1 hSEndLen (enc128_length _) hSp2032' hSp2064' hSlot1Len hSp2000'Eq hSp2032'Eq)
  dsimp only [AR, Ro, slot1]; sep_perm

private theorem b213_b249_loop
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetasPtr x29Val : BitVec 64} {dqZ : Dfrac}
    {a : Fin 4 → Fin 4 → Poly16} {r e1 : Fin 4 → Poly16}
    {sBytes sp2000 sp2032 sp2064 slotBs : List (BitVec 8)}
    {regs : RegEnv} {F : SepProp}
    (hAb : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hZva : zetasPtr.toNat + 256 ≤ 2 ^ 64)
    (hZLen : lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.length = 256)
    (hSLen : sBytes.length = 512)
    (hSp2000Len : sp2000.length = 16)
    (hSp2032Len : sp2032.length = 16)
    (hSp2064Len : sp2064.length = 400)
    (hSlotLen : slotBs.length = 8)
    (hNext : ∀ sEnd sp2000' sp2032' sp2064' slotBs' : List (BitVec 8),
      sEnd.length = 512 → sp2000'.length = 16 → sp2032'.length = 16 →
      sp2064'.length = 400 → slotBs'.length = 8 →
      sp2000' = cst16_off2720Atom.bytes → sp2032' = cst16_off2730Atom.bytes →
      let u := fun i : Fin 4 => kyberEncUPoly (a i 0) (a i 1) (a i 2) (a i 3) (r 0) (r 1) (r 2) (r 3) (e1 i)
      (ptsTo (ab 0 + 2608#64) .full (poly16ToBytes (a 0 0)) ∗
       ptsTo (ab 0 + 3120#64) .full (poly16ToBytes (a 0 1)) ∗
       ptsTo (ab 0 + 3632#64) .full (poly16ToBytes (a 0 2)) ∗
       ptsTo (ab 0 + 4144#64) .full (poly16ToBytes (a 0 3)) ∗
       ptsTo (ab 0 + 4656#64) .full (poly16ToBytes (a 1 0)) ∗
       ptsTo (ab 0 + 5168#64) .full (poly16ToBytes (a 1 1)) ∗
       ptsTo (ab 0 + 5680#64) .full (poly16ToBytes (a 1 2)) ∗
       ptsTo (ab 0 + 6192#64) .full (poly16ToBytes (a 1 3)) ∗
       ptsTo (ab 0 + 6704#64) .full (poly16ToBytes (a 2 0)) ∗
       ptsTo (ab 0 + 7216#64) .full (poly16ToBytes (a 2 1)) ∗
       ptsTo (ab 0 + 7728#64) .full (poly16ToBytes (a 2 2)) ∗
       ptsTo (ab 0 + 8240#64) .full (poly16ToBytes (a 2 3)) ∗
       ptsTo (ab 0 + 8752#64) .full (poly16ToBytes (a 3 0)) ∗
       ptsTo (ab 0 + 9264#64) .full (poly16ToBytes (a 3 1)) ∗
       ptsTo (ab 0 + 9776#64) .full (poly16ToBytes (a 3 2)) ∗
       ptsTo (ab 0 + 10288#64) .full (poly16ToBytes (a 3 3)) ∗
       ptsTo (ab 0 + 24768#64) .full (poly16ToBytes (r 0)) ∗
       ptsTo (ab 0 + 25280#64) .full (poly16ToBytes (r 1)) ∗
       ptsTo (ab 0 + 25792#64) .full (poly16ToBytes (r 2)) ∗
       ptsTo (ab 0 + 26304#64) .full (poly16ToBytes (r 3)) ∗
       ptsTo (ab 0 + 26816#64) .full (poly16ToBytes (e1 0)) ∗
       ptsTo (ab 0 + 27328#64) .full (poly16ToBytes (e1 1)) ∗
       ptsTo (ab 0 + 27840#64) .full (poly16ToBytes (e1 2)) ∗
       ptsTo (ab 0 + 28352#64) .full (poly16ToBytes (e1 3)) ∗
       ptsTo (ab 0 + 28896#64) .full (poly16ToBytes (u 0)) ∗
       ptsTo (ab 0 + 29408#64) .full (poly16ToBytes (u 1)) ∗
       ptsTo (ab 0 + 29920#64) .full (poly16ToBytes (u 2)) ∗
       ptsTo (ab 0 + 30432#64) .full (poly16ToBytes (u 3)) ∗
       ptsTo (ab 0 + 12880#64) .full sEnd ∗
       ptsTo (ab 0 + 2000#64) .full sp2000' ∗
       ptsTo (ab 0 + 2032#64) .full sp2032' ∗
       ptsTo (ab 0 + 2064#64) .full sp2064' ∗
       ptsTo (ab 0 + 2464#64) .full slotBs' ∗
       ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
       ptsTo (envCtx.symAddr 38) .discarded cst16_off2720Atom.bytes ∗
       ptsTo (envCtx.symAddr 39) .discarded cst16_off2730Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 250
        [.int .w64 (ab 0 + 10800#64), .int .w64 x29Val] regs) :
    (ptsTo (ab 0 + 2608#64) .full (poly16ToBytes (a 0 0)) ∗
     ptsTo (ab 0 + 3120#64) .full (poly16ToBytes (a 0 1)) ∗
     ptsTo (ab 0 + 3632#64) .full (poly16ToBytes (a 0 2)) ∗
     ptsTo (ab 0 + 4144#64) .full (poly16ToBytes (a 0 3)) ∗
     ptsTo (ab 0 + 4656#64) .full (poly16ToBytes (a 1 0)) ∗
     ptsTo (ab 0 + 5168#64) .full (poly16ToBytes (a 1 1)) ∗
     ptsTo (ab 0 + 5680#64) .full (poly16ToBytes (a 1 2)) ∗
     ptsTo (ab 0 + 6192#64) .full (poly16ToBytes (a 1 3)) ∗
     ptsTo (ab 0 + 6704#64) .full (poly16ToBytes (a 2 0)) ∗
     ptsTo (ab 0 + 7216#64) .full (poly16ToBytes (a 2 1)) ∗
     ptsTo (ab 0 + 7728#64) .full (poly16ToBytes (a 2 2)) ∗
     ptsTo (ab 0 + 8240#64) .full (poly16ToBytes (a 2 3)) ∗
     ptsTo (ab 0 + 8752#64) .full (poly16ToBytes (a 3 0)) ∗
     ptsTo (ab 0 + 9264#64) .full (poly16ToBytes (a 3 1)) ∗
     ptsTo (ab 0 + 9776#64) .full (poly16ToBytes (a 3 2)) ∗
     ptsTo (ab 0 + 10288#64) .full (poly16ToBytes (a 3 3)) ∗
     ptsTo (ab 0 + 24768#64) .full (poly16ToBytes (r 0)) ∗
     ptsTo (ab 0 + 25280#64) .full (poly16ToBytes (r 1)) ∗
     ptsTo (ab 0 + 25792#64) .full (poly16ToBytes (r 2)) ∗
     ptsTo (ab 0 + 26304#64) .full (poly16ToBytes (r 3)) ∗
     ptsTo (ab 0 + 26816#64) .full (poly16ToBytes (e1 0)) ∗
     ptsTo (ab 0 + 27328#64) .full (poly16ToBytes (e1 1)) ∗
     ptsTo (ab 0 + 27840#64) .full (poly16ToBytes (e1 2)) ∗
     ptsTo (ab 0 + 28352#64) .full (poly16ToBytes (e1 3)) ∗
     ptsTo (ab 0 + 28896#64) .full (List.replicate 512 0#8) ∗
     ptsTo (ab 0 + 29408#64) .full (List.replicate 512 0#8) ∗
     ptsTo (ab 0 + 29920#64) .full (List.replicate 512 0#8) ∗
     ptsTo (ab 0 + 30432#64) .full (List.replicate 512 0#8) ∗
     ptsTo (ab 0 + 12880#64) .full sBytes ∗
     ptsTo (ab 0 + 2000#64) .full sp2000 ∗
     ptsTo (ab 0 + 2032#64) .full sp2032 ∗
     ptsTo (ab 0 + 2064#64) .full sp2064 ∗
     ptsTo (ab 0 + 2464#64) .full slotBs ∗
     ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
     ptsTo (envCtx.symAddr 38) .discarded cst16_off2720Atom.bytes ∗
     ptsTo (envCtx.symAddr 39) .discarded cst16_off2730Atom.bytes ∗ F) ⊢
    arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 213
      (kencB213Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) 0) regs := by
  let u := fun i : Fin 4 => kyberEncUPoly (a i 0) (a i 1) (a i 2) (a i 3) (r 0) (r 1) (r 2) (r 3) (e1 i)
  let A0 := ptsTo (ab 0 + 2608#64) .full (poly16ToBytes (a 0 0)) ∗
    ptsTo (ab 0 + 3120#64) .full (poly16ToBytes (a 0 1)) ∗
    ptsTo (ab 0 + 3632#64) .full (poly16ToBytes (a 0 2)) ∗
    ptsTo (ab 0 + 4144#64) .full (poly16ToBytes (a 0 3))
  let A1 := ptsTo (ab 0 + 4656#64) .full (poly16ToBytes (a 1 0)) ∗
    ptsTo (ab 0 + 5168#64) .full (poly16ToBytes (a 1 1)) ∗
    ptsTo (ab 0 + 5680#64) .full (poly16ToBytes (a 1 2)) ∗
    ptsTo (ab 0 + 6192#64) .full (poly16ToBytes (a 1 3))
  let A2 := ptsTo (ab 0 + 6704#64) .full (poly16ToBytes (a 2 0)) ∗
    ptsTo (ab 0 + 7216#64) .full (poly16ToBytes (a 2 1)) ∗
    ptsTo (ab 0 + 7728#64) .full (poly16ToBytes (a 2 2)) ∗
    ptsTo (ab 0 + 8240#64) .full (poly16ToBytes (a 2 3))
  let A3 := ptsTo (ab 0 + 8752#64) .full (poly16ToBytes (a 3 0)) ∗
    ptsTo (ab 0 + 9264#64) .full (poly16ToBytes (a 3 1)) ∗
    ptsTo (ab 0 + 9776#64) .full (poly16ToBytes (a 3 2)) ∗
    ptsTo (ab 0 + 10288#64) .full (poly16ToBytes (a 3 3))
  refine Entails.trans ?_ (b213_b249_row_step (dqZ := dqZ) (i := 0) (by omega)
    (a0 := a 0 0) (a1 := a 0 1) (a2 := a 0 2) (a3 := a 0 3)
    (r0 := r 0) (r1 := r 1) (r2 := r 2) (r3 := r 3) (e1 := e1 0)
    hAb hZva hZLen hSLen hSp2000Len hSp2032Len hSp2064Len hSlotLen
    (F := A1 ∗ A2 ∗ A3 ∗
          ptsTo (ab 0 + 27328#64) .full (poly16ToBytes (e1 1)) ∗
          ptsTo (ab 0 + 27840#64) .full (poly16ToBytes (e1 2)) ∗
          ptsTo (ab 0 + 28352#64) .full (poly16ToBytes (e1 3)) ∗
          ptsTo (ab 0 + 29408#64) .full (List.replicate 512 0#8) ∗
          ptsTo (ab 0 + 29920#64) .full (List.replicate 512 0#8) ∗
          ptsTo (ab 0 + 30432#64) .full (List.replicate 512 0#8) ∗ F) ?_)
  · dsimp only [A1, A2, A3]; simp only [Nat.reduceMul, Nat.reduceAdd]; sep_perm
  intro s1 p10 p11 p12 l1 hs1 hp10 hp11 hp12 hl1 _ _
  simp only [show 0 + 1 < 4 by omega, ↓reduceIte]
  refine Entails.trans ?_ (b213_b249_row_step (dqZ := dqZ) (i := 1) (by omega)
    (a0 := a 1 0) (a1 := a 1 1) (a2 := a 1 2) (a3 := a 1 3)
    (r0 := r 0) (r1 := r 1) (r2 := r 2) (r3 := r 3) (e1 := e1 1)
    hAb hZva hZLen hs1 hp10 hp11 hp12 hl1
    (F := A0 ∗ A2 ∗ A3 ∗
          ptsTo (ab 0 + 26816#64) .full (poly16ToBytes (e1 0)) ∗
          ptsTo (ab 0 + 27840#64) .full (poly16ToBytes (e1 2)) ∗
          ptsTo (ab 0 + 28352#64) .full (poly16ToBytes (e1 3)) ∗
          ptsTo (ab 0 + 28896#64) .full (poly16ToBytes (u 0)) ∗
          ptsTo (ab 0 + 29920#64) .full (List.replicate 512 0#8) ∗
          ptsTo (ab 0 + 30432#64) .full (List.replicate 512 0#8) ∗ F) ?_)
  · dsimp only [A0, A1, A2, A3, u]; simp only [Nat.reduceMul, Nat.reduceAdd]; sep_perm
  intro s2 p20 p21 p22 l2 hs2 hp20 hp21 hp22 hl2 _ _
  simp only [show 1 + 1 < 4 by omega, ↓reduceIte]
  refine Entails.trans ?_ (b213_b249_row_step (dqZ := dqZ) (i := 2) (by omega)
    (a0 := a 2 0) (a1 := a 2 1) (a2 := a 2 2) (a3 := a 2 3)
    (r0 := r 0) (r1 := r 1) (r2 := r 2) (r3 := r 3) (e1 := e1 2)
    hAb hZva hZLen hs2 hp20 hp21 hp22 hl2
    (F := A0 ∗ A1 ∗ A3 ∗
          ptsTo (ab 0 + 26816#64) .full (poly16ToBytes (e1 0)) ∗
          ptsTo (ab 0 + 27328#64) .full (poly16ToBytes (e1 1)) ∗
          ptsTo (ab 0 + 28352#64) .full (poly16ToBytes (e1 3)) ∗
          ptsTo (ab 0 + 28896#64) .full (poly16ToBytes (u 0)) ∗
          ptsTo (ab 0 + 29408#64) .full (poly16ToBytes (u 1)) ∗
          ptsTo (ab 0 + 30432#64) .full (List.replicate 512 0#8) ∗ F) ?_)
  · dsimp only [A0, A1, A2, A3, u]; simp only [Nat.reduceMul, Nat.reduceAdd]; sep_perm
  intro s3 p30 p31 p32 l3 hs3 hp30 hp31 hp32 hl3 _ _
  simp only [show 2 + 1 < 4 by omega, ↓reduceIte]
  refine Entails.trans ?_ (b213_b249_row_step (dqZ := dqZ) (i := 3) (by omega)
    (a0 := a 3 0) (a1 := a 3 1) (a2 := a 3 2) (a3 := a 3 3)
    (r0 := r 0) (r1 := r 1) (r2 := r 2) (r3 := r 3) (e1 := e1 3)
    hAb hZva hZLen hs3 hp30 hp31 hp32 hl3
    (F := A0 ∗ A1 ∗ A2 ∗
          ptsTo (ab 0 + 26816#64) .full (poly16ToBytes (e1 0)) ∗
          ptsTo (ab 0 + 27328#64) .full (poly16ToBytes (e1 1)) ∗
          ptsTo (ab 0 + 27840#64) .full (poly16ToBytes (e1 2)) ∗
          ptsTo (ab 0 + 28896#64) .full (poly16ToBytes (u 0)) ∗
          ptsTo (ab 0 + 29408#64) .full (poly16ToBytes (u 1)) ∗
          ptsTo (ab 0 + 29920#64) .full (poly16ToBytes (u 2)) ∗ F) ?_)
  · dsimp only [A0, A1, A2, A3, u]; simp only [Nat.reduceMul, Nat.reduceAdd]; sep_perm
  intro s4 p40 p41 p42 l4 hs4 hp40 hp41 hp42 hl4 hp40Eq hp41Eq
  simp only [show ¬(3 + 1 < 4) by omega, ↓reduceIte]
  refine Entails.trans ?_ (hNext s4 p40 p41 p42 l4 hs4 hp40 hp41 hp42 hl4 hp40Eq hp41Eq)
  dsimp only [A0, A1, A2, A3, u]; simp only [Nat.reduceMul, Nat.reduceAdd]; sep_perm

/-! ## 9. Part B Compress11 + Serialize11 (`b250..b255 → b256`) -/

private theorem bv_add_bound_of_ab {ab0 : BitVec 64} {off len : Nat}
    (hAb : ab0.toNat + 32992 ≤ 2 ^ 64) (hRange : off + len ≤ 32992) (hPos : 0 < len := by omega) :
    (ab0 + BitVec.ofNat 64 off).toNat + (BitVec.ofNat 64 len).toNat ≤ 2 ^ 64 := by
  have hOffLt : off < 2 ^ 64 := by omega
  have hLenLt : len < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hOffLt, Nat.mod_eq_of_lt hLenLt,
      Nat.mod_eq_of_lt (by omega)]
  omega

private theorem envGetList_map_symVal (bases : Nat → BitVec 64) (senv : List SymVal)
    (vs : List VarId) :
    envGetList (senv.map (SymVal.eval bases)) vs =
      (vs.map (symEnvGet senv)).map (SymVal.eval bases) := by
  induction vs with
  | nil => rfl
  | cons v tl ih =>
      simp only [envGetList, List.map_cons, ih]; congr 1
      simp only [envGet, symEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases senv[v]? <;> rfl

private theorem arm64WpFuncM_of_pureOps
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {bases : Nat → BitVec 64} {rawIdx : Nat}
    {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List SymVal} {P : SepProp} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    (hRaw : bases rawIdx = ab 0)
    (hStep : stepOpsRFast (fun _ => none) rawIdx [] ops senv [] = some (senv', []))
    (hCont : P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (senv'.map (SymVal.eval bases)) regs k)) :
    P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest)
        (senv.map (SymVal.eval bases)) regs k) := by
  refine Entails.trans (Q := interpBufMem arm64V4Arch.logic [] ∗ P)
    (by simp only [interpBufMem_arm64_nil, emp_sepConj]; exact Entails.refl _) ?_
  refine arm64WpFuncM_of_stepOpsRFast (bases := bases) (rawIdx := rawIdx) (regions := [])
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) hRaw (fun _ _ _ h => by cases h)
    hStep symBufsMatch_nil ?_
  intro m' hM'
  have hNil := symBufsMatch_nil_elim hM'; subst hNil
  simp only [interpBufMem_arm64_nil, emp_sepConj]
  exact hCont

private theorem arm64WpFuncM_step_pure_val
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {pop : CorePureOp} {argVars : List VarId} {rest : List PromotedOp}
    {env : List Val} {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {v : Val} {P : SepProp}
    (hEval : evalCorePureOp envCtx.symAddr ab cfg.tlsBase pop (envGetList env argVars) = v)
    (hCont : P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (v :: env) regs k)) :
    P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (.orig (.pure pop argVars) :: rest) env regs k) := by
  have hSplit :
      evalPromotedOps envCtx.symAddr ab cfg.tlsBase (.orig (.pure pop argVars) :: rest) env regs k =
      evalPromotedOps envCtx.symAddr ab cfg.tlsBase (([Op.pure pop argVars].map .orig) ++ rest) env regs k := rfl
  rw [hSplit, evalPromotedOps_append_bind]
  have hBind := wpFuncM_bind arm64V4Arch envCtx cfg (fun o _ => onExit o) Q Qtail
    (evalPromotedOps envCtx.symAddr ab cfg.tlsBase ([Op.pure pop argVars].map .orig) env regs (fun e r => .ret (e, r)))
    (fun p => evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest p.1 p.2 k)
  change P ⊢ wpFuncM arm64V4Arch envCtx cfg (fun o _ => onExit o) Q Qtail _
  rw [hBind]
  refine Entails.trans (Q := interpBufMem arm64V4Arch.logic [] ∗ P)
    (by simp only [interpBufMem_arm64_nil, emp_sepConj]; exact Entails.refl _) ?_
  refine wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o)
    (raw := arm64BufRawSem)
    (Q := fun p m' => p = (v :: env, regs) ∧ m' = []) ?_ ?_
  · refine buf_step_pure_val hEval ?_
    exact BufFuncMReaches.ret ⟨rfl, rfl⟩
  · intro p m' ⟨hp, hm'⟩
    subst hp; subst hm'
    simp only [interpBufMem_arm64_nil]
    change (emp ∗ P) ⊢ _
    rw [emp_sepConj]
    exact hCont

private theorem arm64WpFuncM_step_memcpy
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {argVars : List VarId} {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α}
    {dst src n : BitVec 64} {dstBs srcBs : List (BitVec 8)} {F : SepProp}
    (hCall : envCtx.calls 4 1 (memcpyFullV4Spec 1 .full dstBs srcBs))
    (hArgs : envGetList env argVars = [.int .w64 dst, .int .w64 src, .int .w64 n])
    (hDstLen : dstBs.length = n.toNat) (hSrcLen : srcBs.length = n.toNat)
    (hDstBnd : dst.toNat + n.toNat ≤ 2 ^ 64) (hSrcBnd : src.toNat + n.toNat ≤ 2 ^ 64)
    (hCont : (ptsTo dst .full srcBs ∗ ptsTo src .full srcBs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (.int .w64 dst :: env) regs k)) :
    (ptsTo dst .full dstBs ∗ ptsTo src .full srcBs ∗ F) ⊢
    arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (.orig (.call 4 1 argVars) :: rest) env regs k) := by
  dsimp only [evalPromotedOps]
  rw [hArgs]
  refine arm64WpFuncM_call (memcpyFullV4Spec 1 .full dstBs srcBs) (F := F) hCall ?_ ?_
  · simp only [memcpyFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.as64]
    refine Entails.trans (pure_sepConj_intro_left
      (φ := dstBs.length = n.toNat ∧ srcBs.length = n.toNat ∧
        dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64)
      ⟨hDstLen, hSrcLen, hDstBnd, hSrcBnd⟩ (Entails.refl _)) ?_
    sep_perm
  · intro rets
    simp only [memcpyFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.as64]
    refine Entails.trans (Q :=
      ⌜rets = [.int .w64 dst]⌝ ∗ (ptsTo dst .full srcBs ∗ ptsTo src .full srcBs ∗ F))
      (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hRets => ?_
    subst hRets
    exact hCont

private theorem arm64WpFuncM_step_preserveLow64
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {argVars : List VarId} {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α} {v : BitVec 128} {P : SepProp}
    (hIns : envGetList env argVars = [.v128 v])
    (hCont : ∀ v' : BitVec 128, v'.truncate 64 = v.truncate 64 →
      P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (.v128 v' :: env) regs k)) :
    P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (.orig (.isaRaw 0x118 argVars) :: rest) env regs k) := by
  have hSplit :
      evalPromotedOps envCtx.symAddr ab cfg.tlsBase (.orig (.isaRaw 0x118 argVars) :: rest) env regs k =
      evalPromotedOps envCtx.symAddr ab cfg.tlsBase (([Op.isaRaw 0x118 argVars].map .orig) ++ rest) env regs k := rfl
  rw [hSplit, evalPromotedOps_append_bind]
  have hBind := wpFuncM_bind arm64V4Arch envCtx cfg (fun o _ => onExit o) Q Qtail
    (evalPromotedOps envCtx.symAddr ab cfg.tlsBase ([Op.isaRaw 0x118 argVars].map .orig) env regs (fun e r => .ret (e, r)))
    (fun p => evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest p.1 p.2 k)
  change P ⊢ wpFuncM arm64V4Arch envCtx cfg (fun o _ => onExit o) Q Qtail _
  rw [hBind]
  refine Entails.trans (Q := interpBufMem arm64V4Arch.logic [] ∗ P)
    (by simp only [interpBufMem_arm64_nil, emp_sepConj]; exact Entails.refl _) ?_
  refine wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o)
    (raw := arm64BufRawSem)
    (Q := fun p m' => m' = [] ∧ ∃ v' : BitVec 128, v'.truncate 64 = v.truncate 64 ∧ p = (.v128 v' :: env, regs))
    ?_ ?_
  · refine buf_step_isaRaw_preserveLow64 hIns fun v' hv' => ?_
    exact BufFuncMReaches.ret ⟨rfl, v', hv', rfl⟩
  · intro p m' ⟨hm', v', hv', hp⟩
    subst hm'; subst hp
    simp only [interpBufMem_arm64_nil]
    change (emp ∗ P) ⊢ _
    rw [emp_sepConj]
    exact hCont v' hv'

private def KencSer11Consts (v8 v9 v11 v12 v10 : BitVec 128) : Prop :=
  v8.truncate 64 = 0xffff000000000000#64 ∧
  v9.truncate 64 = 0x0000ffff0000ffff#64 ∧
  v11.truncate 64 = 0xfffffffe00000000#64 ∧
  v12.truncate 64 = 0x0007040100060300#64 ∧
  v10.truncate 64 = 0xfffffff9fffffff6#64

private def kencSer11ConstStack : List (BitVec 8) :=
  enc128 (dup4x32 10321340#32) ++ enc128 (dup4x32 1664#32) ++
  enc128 (dup4x32 0x07fff800#32) ++ enc128 (dup8x16 3329#16)

private theorem kencSer11ConstStack_length : kencSer11ConstStack.length = 64 := by
  simp [kencSer11ConstStack, enc128_length]

private def kencB251Args (ab0 x29Val : BitVec 64) (i : Nat)
    (v8 v9 v11 v12 v10 : BitVec 128) : List Val :=
  [ .int .w64 (ab0 + 10800#64), .int .w64 (ab0 + 12896#64), .int .w64 (ab0 + 28896#64),
    .int .w64 (BitVec.ofNat 64 i), .int .w64 (ab0 + 31456#64), .int .w64 x29Val,
    .int .w64 (ab0 + 32336#64), .int .w64 352#64, .int .w64 (ab0 + 23152#64),
    .v128 v8, .v128 v9, .v128 v11, .v128 v12, .v128 v10 ]

private def kencB252Args (ab0 x29Val : BitVec 64) (i : Nat)
    (v8 v9 v11 v12 v10 : BitVec 128) : List Val :=
  [ .int .w64 (ab0 + 10800#64), .int .w64 (ab0 + 12896#64),
    .int .w64 (BitVec.ofNat 64 (352 * i)), .int .w64 (ab0 + 28896#64),
    .int .w64 (BitVec.ofNat 64 (i + 1)), .int .w64 (ab0 + 31456#64),
    .int .w64 x29Val, .int .w64 (ab0 + 32336#64), .int .w64 352#64,
    .int .w64 (ab0 + 23152#64),
    .v128 v8, .v128 v9, .v128 v11, .v128 v12, .v128 v10 ]

private def kencB253Args (ab0 x29Val : BitVec 64) (i c : Nat)
    (v8 v9 v11 v12 v10 : BitVec 128) : List Val :=
  [ .int .w64 (BitVec.ofNat 64 (22 * c)),
    .int .w64 (ab0 + BitVec.ofNat 64 (28912 + 32 * c)),
    .int .w64 (ab0 + 10800#64), .int .w64 (ab0 + 12896#64),
    .int .w64 (BitVec.ofNat 64 (352 * i)), .int .w64 (ab0 + 28896#64),
    .int .w64 (BitVec.ofNat 64 (i + 1)), .int .w64 (ab0 + 31456#64),
    .int .w64 x29Val, .int .w64 (ab0 + 32336#64), .int .w64 352#64,
    .int .w64 (ab0 + 23152#64),
    .v128 v8, .v128 v9, .v128 v11, .v128 v12,
    .v128 (dup8x16 3329#16), .v128 (dup4x32 0x07fff800#32),
    .v128 (dup4x32 1664#32), .v128 (dup4x32 10321340#32),
    .v128 v10 ]

private def blk250 : V4Block := getKencBlk 250
private def blk251 : V4Block := getKencBlk 251
private def blk252 : V4Block := getKencBlk 252
private def blk253 : V4Block := getKencBlk 253
private def blk254 : V4Block := getKencBlk 254
private def blk255 : V4Block := getKencBlk 255

private theorem cst8_off148_bytes_eq :
    cst8_off148Atom.bytes = Val.encodeLE .w64 (.int .w64 0x0007040100060300#64) := by decide

private theorem cst8_off140_bytes_eq :
    cst8_off140Atom.bytes = Val.encodeLE .w64 (.int .w64 0xfffffffe00000000#64) := by decide

private theorem cst8_off138_bytes_eq :
    cst8_off138Atom.bytes = Val.encodeLE .w64 (.int .w64 0xfffffff9fffffff6#64) := by decide

private def b250SymMap (s : SymId) : Option SymVal :=
  match s with
  | 40 => some (.ptr 3 0)
  | 41 => some (.ptr 4 0)
  | 42 => some (.ptr 5 0)
  | _ => none

private def b250Regions : List (Nat × Nat × Nat) :=
  [(2416, 64, 0), (12888, 8, 1), (14944, 8, 2)]

private def step250Pre (x29Val : Val) : Option (List SymVal) :=
  (stepOpsRFast (fun _ => none) 99 [] (blk250.ops.take 14) [SymVal.val x29Val, .ptr 99 10800] []).map Prod.fst

private def step250Post (x29Val : Val) (b2416 b12888 b14944 s40 s41 s42 : BitVec 64) :
    Option (List SymVal × List SymBuf) :=
  match step250Pre x29Val with
  | none => none
  | some ePre =>
      let senv16 := SymVal.ptr 99 12896 :: .ptr 99 12896 :: ePre
      let sbufs0 : List SymBuf :=
        [ { base := b2416, dq := .full, len := 64, constBytes := none, cache16 := [], cache8 := [], chunk16 := none },
          { base := b12888, dq := .full, len := 8, constBytes := none, cache16 := [], cache8 := [], chunk16 := none },
          { base := b14944, dq := .full, len := 8, constBytes := none, cache16 := [], cache8 := [], chunk16 := none },
          { base := s40, dq := .discarded, len := 8, constBytes := some cst8_off148Atom.bytes,
            cache16 := [], cache8 := [(0, 0x0007040100060300#64)], chunk16 := none },
          { base := s41, dq := .discarded, len := 8, constBytes := some cst8_off140Atom.bytes,
            cache16 := [], cache8 := [(0, 0xfffffffe00000000#64)], chunk16 := none },
          { base := s42, dq := .discarded, len := 8, constBytes := some cst8_off138Atom.bytes,
            cache16 := [], cache8 := [(0, 0xfffffff9fffffff6#64)], chunk16 := none } ]
      (stepOpsRFast b250SymMap 99 b250Regions (blk250.ops.drop 16) senv16 sbufs0).map fun (e', b') =>
        ([87, 75, 73, 41, 39, 86, 27, 29, 25, 65, 61, 12, 46, 1].map (symEnvGet e'), b')

private theorem step250Post_eq (x29Val : Val) (b2416 b12888 b14944 s40 s41 s42 : BitVec 64) :
    step250Post x29Val b2416 b12888 b14944 s40 s41 s42 =
      some (
        [ .ptr 99 10800, .ptr 99 12896, .ptr 99 28896, .val (.int .w64 0#64),
          .ptr 99 31456, .val x29Val, .ptr 99 32336, .val (.int .w64 352#64),
          .ptr 99 23152,
          .val (.v128 0xffff000000000000#128),
          .val (.v128 0x0000ffff0000ffff#128),
          .val (.v128 ((0xfffffffe00000000#64).zeroExtend 128)),
          .val (.v128 ((0x0007040100060300#64).zeroExtend 128)),
          .val (.v128 ((0xfffffff9fffffff6#64).zeroExtend 128)) ],
        [ { base := b2416, dq := .full, len := 64, constBytes := none,
            cache16 := [ (0, dup4x32 10321340#32), (16, dup4x32 1664#32),
                         (32, dup4x32 0x07fff800#32), (48, dup8x16 3329#16) ],
            cache8 := [], chunk16 := none },
          { base := b12888, dq := .full, len := 8, constBytes := none,
            cache16 := [], cache8 := [(0, 4#64)], chunk16 := none },
          { base := b14944, dq := .full, len := 8, constBytes := none,
            cache16 := [], cache8 := [(0, 0#64)], chunk16 := none },
          { base := s40, dq := .discarded, len := 8, constBytes := some cst8_off148Atom.bytes,
            cache16 := [], cache8 := [(0, 0x0007040100060300#64)], chunk16 := none },
          { base := s41, dq := .discarded, len := 8, constBytes := some cst8_off140Atom.bytes,
            cache16 := [], cache8 := [(0, 0xfffffffe00000000#64)], chunk16 := none },
          { base := s42, dq := .discarded, len := 8, constBytes := some cst8_off138Atom.bytes,
            cache16 := [], cache8 := [(0, 0xfffffff9fffffff6#64)], chunk16 := none } ]) := by
  rfl

private theorem b250_step
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {x29Val : BitVec 64} {uBytes dst12896 s2416 s12888 s14944 : List (BitVec 8)}
    {regs : RegEnv} {F : SepProp}
    (hMemcpy : envCtx.calls 4 1 (memcpyFullV4Spec 1 .full dst12896 uBytes))
    (hAb : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hULen : uBytes.length = 2048) (hDstLen : dst12896.length = 2048)
    (h2416Len : s2416.length = 64) (h12888Len : s12888.length = 8) (h14944Len : s14944.length = 8)
    (hNext : ∀ v8 v9 v11 v12 v10 : BitVec 128, KencSer11Consts v8 v9 v11 v12 v10 →
      ∀ s12888' s14944' : List (BitVec 8), s12888'.length = 8 → s14944'.length = 8 →
        (ptsTo (ab 0 + 12896#64) .full uBytes ∗
         ptsTo (ab 0 + 28896#64) .full uBytes ∗
         ptsTo (ab 0 + 2416#64) .full kencSer11ConstStack ∗
         ptsTo (ab 0 + 12888#64) .full s12888' ∗
         ptsTo (ab 0 + 14944#64) .full s14944' ∗
         ptsTo (envCtx.symAddr 40) .discarded cst8_off148Atom.bytes ∗
         ptsTo (envCtx.symAddr 41) .discarded cst8_off140Atom.bytes ∗
         ptsTo (envCtx.symAddr 42) .discarded cst8_off138Atom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 251
          (kencB251Args (ab 0) x29Val 0 v8 v9 v11 v12 v10) regs) :
    (ptsTo (ab 0 + 12896#64) .full dst12896 ∗
     ptsTo (ab 0 + 28896#64) .full uBytes ∗
     ptsTo (ab 0 + 2416#64) .full s2416 ∗
     ptsTo (ab 0 + 12888#64) .full s12888 ∗
     ptsTo (ab 0 + 14944#64) .full s14944 ∗
     ptsTo (envCtx.symAddr 40) .discarded cst8_off148Atom.bytes ∗
     ptsTo (envCtx.symAddr 41) .discarded cst8_off140Atom.bytes ∗
     ptsTo (envCtx.symAddr 42) .discarded cst8_off138Atom.bytes ∗ F) ⊢
    arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 250
      [.int .w64 (ab 0 + 10800#64), .int .w64 x29Val] regs := by
  refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_kyberEnc)
  have hBlk : mlkemV5KyberEnc_l1.blocks[250]? = some blk250 := rfl
  rw [evalPromotedBlockStep_of_eq mlkemV5KyberEnc_l1 kyberEncPlan _ _ _ 250 hBlk]
  have hOps250P : (promoteBlock kyberEncPlan 250 blk250).ops = blk250.ops.map .orig :=
    promoteBlock_keptAllocaPlan_ops 32992 250 blk250
  rw [hOps250P]
  have hOpsSplit : blk250.ops.map PromotedOp.orig =
      (blk250.ops.take 14).map PromotedOp.orig ++
        (PromotedOp.orig (.pure (.bin .or .w64) [0, 3]) ::
         PromotedOp.orig (.call 4 1 [0, 7, 11]) ::
         ((blk250.ops.drop 16).map PromotedOp.orig ++ [])) := by
    have h : blk250.ops = blk250.ops.take 14 ++
        (.pure (.bin .or .w64) [0, 3] :: .call 4 1 [0, 7, 11] :: blk250.ops.drop 16) := by decide
    conv_lhs => rw [h]
    simp [List.map_append]
  rw [hOpsSplit]
  let bases : Nat → BitVec 64 := fun k =>
    match k with
    | 0 => ab 0 + 2416#64 | 1 => ab 0 + 12888#64 | 2 => ab 0 + 14944#64
    | 3 => envCtx.symAddr 40 | 4 => envCtx.symAddr 41 | 5 => envCtx.symAddr 42
    | _ => ab 0
  have hPreEq := step250Post_eq (.int .w64 x29Val) (ab 0 + 2416#64) (ab 0 + 12888#64)
    (ab 0 + 14944#64) (envCtx.symAddr 40) (envCtx.symAddr 41) (envCtx.symAddr 42)
  unfold step250Post step250Pre at hPreEq
  have hSeg1 : ∃ ePre, stepOpsRFast (fun _ => none) 99 [] (blk250.ops.take 14)
      [SymVal.val (.int .w64 x29Val), .ptr 99 10800] [] = some (ePre, []) ∧
      [0, 3].map (symEnvGet ePre) = [.val (.int .w64 0#64), .ptr 99 12896] ∧
      [6, 10].map (symEnvGet ePre) = [.ptr 99 28896, .val (.int .w64 2048#64)] :=
    ⟨_, rfl, rfl, rfl⟩
  rcases hSeg1 with ⟨ePre, hOps1, hPre03, hPreArgs⟩
  have hEnvIn : ([Val.int .w64 (ab 0 + 10800#64), .int .w64 x29Val].reverse) =
      ([SymVal.val (.int .w64 x29Val), .ptr 99 10800]).map (SymVal.eval bases) := by
    simp [SymVal.eval, bases]
  rw [hEnvIn]
  refine arm64WpFuncM_of_pureOps (bases := bases) (rawIdx := 99) rfl hOps1 ?_
  refine arm64WpFuncM_step_pure_val (v := .int .w64 (ab 0 + 12896#64)) ?_ ?_
  · rw [envGetList_map_symVal, hPre03]
    simp only [List.map_cons, List.map_nil, SymVal.eval, bases, evalCorePureOp, evalBinOp,
      argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, dite_true, BitVec.zero_or]
  have hCallEnv : envGetList (.int .w64 (ab 0 + 12896#64) :: ePre.map (SymVal.eval bases)) [0, 7, 11] =
      [.int .w64 (ab 0 + 12896#64), .int .w64 (ab 0 + 28896#64), .int .w64 2048#64] := by
    have hEv := envGetList_map_symVal bases ePre [6, 10]
    rw [hPreArgs] at hEv
    simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD_cons_zero,
      List.getD_cons_succ] at hEv ⊢
    simp only [SymVal.eval, bases] at hEv
    have h1 : (List.map (SymVal.eval bases) ePre).getD 6 (.int .w64 0#64) = .int .w64 (ab 0 + 28896#64) :=
      congrArg (fun l => l.getD 0 (.int .w64 0#64)) hEv
    have h2 : (List.map (SymVal.eval bases) ePre).getD 10 (.int .w64 0#64) = .int .w64 2048#64 :=
      congrArg (fun l => l.getD 1 (.int .w64 0#64)) hEv
    rw [h1, h2]
  refine arm64WpFuncM_step_memcpy hMemcpy hCallEnv hDstLen hULen
    (bv_add_bound_of_ab hAb (off := 12896) (len := 2048) (by omega))
    (bv_add_bound_of_ab hAb (off := 28896) (len := 2048) (by omega)) ?_
  -- Now run blk250.ops.drop 16 (76 ops) with 6 SymBufs!
  let senv16 := SymVal.ptr 99 12896 :: .ptr 99 12896 :: ePre
  let sbufs0 : List SymBuf :=
    [ { base := ab 0 + 2416#64, dq := .full, len := 64, constBytes := none, cache16 := [], cache8 := [], chunk16 := none },
      { base := ab 0 + 12888#64, dq := .full, len := 8, constBytes := none, cache16 := [], cache8 := [], chunk16 := none },
      { base := ab 0 + 14944#64, dq := .full, len := 8, constBytes := none, cache16 := [], cache8 := [], chunk16 := none },
      { base := envCtx.symAddr 40, dq := .discarded, len := 8, constBytes := some cst8_off148Atom.bytes,
        cache16 := [], cache8 := [(0, 0x0007040100060300#64)], chunk16 := none },
      { base := envCtx.symAddr 41, dq := .discarded, len := 8, constBytes := some cst8_off140Atom.bytes,
        cache16 := [], cache8 := [(0, 0xfffffffe00000000#64)], chunk16 := none },
      { base := envCtx.symAddr 42, dq := .discarded, len := 8, constBytes := some cst8_off138Atom.bytes,
        cache16 := [], cache8 := [(0, 0xfffffff9fffffff6#64)], chunk16 := none } ]
  have hOps2Map :
      (stepOpsRFast b250SymMap 99 b250Regions (blk250.ops.drop 16) senv16 sbufs0).map
        (fun (e', b') => ([87, 75, 73, 41, 39, 86, 27, 29, 25, 65, 61, 12, 46, 1].map (symEnvGet e'), b')) =
      some (
        [ .ptr 99 10800, .ptr 99 12896, .ptr 99 28896, .val (.int .w64 0#64),
          .ptr 99 31456, .val (.int .w64 x29Val), .ptr 99 32336, .val (.int .w64 352#64),
          .ptr 99 23152,
          .val (.v128 0xffff000000000000#128),
          .val (.v128 0x0000ffff0000ffff#128),
          .val (.v128 ((0xfffffffe00000000#64).zeroExtend 128)),
          .val (.v128 ((0x0007040100060300#64).zeroExtend 128)),
          .val (.v128 ((0xfffffff9fffffff6#64).zeroExtend 128)) ],
        [ { base := ab 0 + 2416#64, dq := .full, len := 64, constBytes := none,
            cache16 := [ (0, dup4x32 10321340#32), (16, dup4x32 1664#32),
                         (32, dup4x32 0x07fff800#32), (48, dup8x16 3329#16) ],
            cache8 := [], chunk16 := none },
          { base := ab 0 + 12888#64, dq := .full, len := 8, constBytes := none,
            cache16 := [], cache8 := [(0, 4#64)], chunk16 := none },
          { base := ab 0 + 14944#64, dq := .full, len := 8, constBytes := none,
            cache16 := [], cache8 := [(0, 0#64)], chunk16 := none },
          { base := envCtx.symAddr 40, dq := .discarded, len := 8, constBytes := some cst8_off148Atom.bytes,
            cache16 := [], cache8 := [(0, 0x0007040100060300#64)], chunk16 := none },
          { base := envCtx.symAddr 41, dq := .discarded, len := 8, constBytes := some cst8_off140Atom.bytes,
            cache16 := [], cache8 := [(0, 0xfffffffe00000000#64)], chunk16 := none },
          { base := envCtx.symAddr 42, dq := .discarded, len := 8, constBytes := some cst8_off138Atom.bytes,
            cache16 := [], cache8 := [(0, 0xfffffff9fffffff6#64)], chunk16 := none } ]) := by
    simpa only [hOps1, Option.map_some, senv16, sbufs0] using hPreEq
  rcases Option.map_eq_some_iff.mp hOps2Map with ⟨⟨ePost, bPost⟩, hOps2, hProj⟩
  injection hProj with hArgsPost hBufsPost
  subst hBufsPost
  have hEnv16Eq :
      (Val.int .w64 (ab 0 + 12896#64) :: Val.int .w64 (ab 0 + 12896#64) :: ePre.map (SymVal.eval bases)) =
      senv16.map (SymVal.eval bases) := by
    simp [senv16, SymVal.eval, bases]
  rw [hEnv16Eq]
  have hPreBuf :
      (ptsTo (ab 0 + 12896#64) .full uBytes ∗ ptsTo (ab 0 + 28896#64) .full uBytes ∗
       ptsTo (ab 0 + 2416#64) .full s2416 ∗ ptsTo (ab 0 + 12888#64) .full s12888 ∗
       ptsTo (ab 0 + 14944#64) .full s14944 ∗
       ptsTo (envCtx.symAddr 40) .discarded cst8_off148Atom.bytes ∗
       ptsTo (envCtx.symAddr 41) .discarded cst8_off140Atom.bytes ∗
       ptsTo (envCtx.symAddr 42) .discarded cst8_off138Atom.bytes ∗ F) ⊢
      (interpBufMem arm64V4Arch.logic
        [ .init (ab 0 + 2416#64) .full s2416,
          .init (ab 0 + 12888#64) .full s12888,
          .init (ab 0 + 14944#64) .full s14944,
          .init (envCtx.symAddr 40) .discarded cst8_off148Atom.bytes,
          .init (envCtx.symAddr 41) .discarded cst8_off140Atom.bytes,
          .init (envCtx.symAddr 42) .discarded cst8_off138Atom.bytes ] ∗
       (ptsTo (ab 0 + 12896#64) .full uBytes ∗ ptsTo (ab 0 + 28896#64) .full uBytes ∗ F)) := by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; sep_perm
  refine Entails.trans hPreBuf ?_
  have hMatchRo : ∀ (addr : BitVec 64) (bs : List (BitVec 8)) (w : BitVec 64),
      bs = Val.encodeLE .w64 (.int .w64 w) →
      ({ base := addr, dq := .discarded, len := 8, constBytes := some bs,
         cache16 := [], cache8 := [(0, w)], chunk16 := none } : SymBuf).Matches
        (.init addr .discarded bs) := by
    intro addr bs w hEq
    have hL : bs.length = 8 := by rw [hEq, encodeLE_w64_eq_leBytes64]; simp [leBytes64]
    refine ⟨bs, rfl, hL, (by dsimp only; omega),
      (fun _ h => by cases h; rfl), (fun _ _ h => by cases h), ?_, (fun _ _ h => by cases h)⟩
    intro off v hLk
    simp only [lookupNat, Nat.beq_eq] at hLk
    split at hLk
    · rename_i h0; subst h0; cases hLk
      exact ⟨by omega, (by dsimp only; omega), by rw [List.drop_zero, List.take_of_length_le (by omega), hEq]⟩
    · cases hLk
  have hMatchEmpty : ∀ (addr : BitVec 64) (len : Nat) (bs : List (BitVec 8)),
      bs.length = len → len ≤ 2 ^ 64 →
      ({ base := addr, dq := .full, len := len, constBytes := none,
         cache16 := [], cache8 := [], chunk16 := none } : SymBuf).Matches (.init addr .full bs) := by
    intro addr len bs hL hB
    exact ⟨bs, rfl, hL, hB, (fun _ h => by cases h), (fun _ _ h => by cases h),
      (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  have hM0 : SymBufsMatch sbufs0
      [ .init (ab 0 + 2416#64) .full s2416,
        .init (ab 0 + 12888#64) .full s12888,
        .init (ab 0 + 14944#64) .full s14944,
        .init (envCtx.symAddr 40) .discarded cst8_off148Atom.bytes,
        .init (envCtx.symAddr 41) .discarded cst8_off140Atom.bytes,
        .init (envCtx.symAddr 42) .discarded cst8_off138Atom.bytes ] :=
    symBufsMatch_cons (hMatchEmpty _ 64 s2416 h2416Len (by decide))
      (symBufsMatch_cons (hMatchEmpty _ 8 s12888 h12888Len (by decide))
        (symBufsMatch_cons (hMatchEmpty _ 8 s14944 h14944Len (by decide))
          (symBufsMatch_cons (hMatchRo _ _ _ cst8_off148_bytes_eq)
            (symBufsMatch_cons (hMatchRo _ _ _ cst8_off140_bytes_eq)
              (symBufsMatch_cons (hMatchRo _ _ _ cst8_off138_bytes_eq) symBufsMatch_nil)))))
  refine arm64WpFuncM_of_stepOpsRFast (bases := bases) (rawIdx := 99) (regions := b250Regions)
    (fun idx sb hsb => by
      match idx with
      | 0 | 1 | 2 | 3 | 4 | 5 => simp [sbufs0] at hsb; subst hsb; rfl
      | _ + 6 => simp [sbufs0] at hsb)
    (fun s sv h => by
      unfold b250SymMap at h
      split at h <;> cases h <;> simp [SymVal.eval, bases])
    rfl
    (fun start len bufIdx hMem => by
      simp only [b250Regions, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rfl)
    hOps2 hM0 ?_
  intro mEnd hMEnd
  rcases symBufsMatch_cons_elim hMEnd with ⟨c0, r1, rfl, hM2416, hR1⟩
  rcases symBufsMatch_cons_elim hR1 with ⟨c1, r2, rfl, hM12888, hR2⟩
  rcases symBufsMatch_cons_elim hR2 with ⟨c2, r3, rfl, hM14944, hR3⟩
  rcases symBufsMatch_cons_elim hR3 with ⟨c3, r4, rfl, hM40, hR4⟩
  rcases symBufsMatch_cons_elim hR4 with ⟨c4, r5, rfl, hM41, hR5⟩
  rcases symBufsMatch_cons_elim hR5 with ⟨c5, r6, rfl, hM42, hR6⟩
  have hNil := symBufsMatch_nil_elim hR6; subst hNil
  rcases hM2416 with ⟨bs2416, rfl, hLen2416, _, _, hC16, _, _⟩
  rcases hM12888 with ⟨bs12888, rfl, hLen12888, _, _, _, _, _⟩
  rcases hM14944 with ⟨bs14944, rfl, hLen14944, _, _, _, _, _⟩
  rcases hM40 with ⟨bs40, rfl, _, _, hCb40, _, _, _⟩
  rcases hM41 with ⟨bs41, rfl, _, _, hCb41, _, _, _⟩
  rcases hM42 with ⟨bs42, rfl, _, _, hCb42, _, _, _⟩
  have h40 := hCb40 _ rfl; subst bs40
  have h41 := hCb41 _ rfl; subst bs41
  have h42 := hCb42 _ rfl; subst bs42
  have hBs2416 : bs2416 = kencSer11ConstStack := by
    apply list_eq_of_chunks16 (n := 4) (by simpa using hLen2416) kencSer11ConstStack_length
    intro k hk
    match k with
    | 0 =>
        have h := (hC16 0 (dup4x32 10321340#32) rfl).2.2
        rw [show 16 * 0 = 0 from rfl, h]; decide
    | 1 =>
        have h := (hC16 16 (dup4x32 1664#32) rfl).2.2
        rw [show 16 * 1 = 16 from rfl, h]; decide
    | 2 =>
        have h := (hC16 32 (dup4x32 0x07fff800#32) rfl).2.2
        rw [show 16 * 2 = 32 from rfl, h]; decide
    | 3 =>
        have h := (hC16 48 (dup8x16 3329#16) rfl).2.2
        rw [show 16 * 3 = 48 from rfl, h]; decide
    | _ + 4 => omega
  subst bs2416
  have hTerm250 : blk250.term =
      .br 251 [87, 75, 73, 41, 39, 86, 27, 29, 25, 65, 61, 12, 46, 1] := by decide
  simp only [evalPromotedOps, hTerm250, evalPromotedTerm]
  rw [envGetList_map_symVal, hArgsPost]
  simp only [List.map_cons, List.map_nil, SymVal.eval, bases]
  have hConsts : KencSer11Consts
      0xffff000000000000#128 0x0000ffff0000ffff#128
      ((0xfffffffe00000000#64).zeroExtend 128)
      ((0x0007040100060300#64).zeroExtend 128)
      ((0xfffffff9fffffff6#64).zeroExtend 128) := by
    refine ⟨by decide, by decide, by decide, by decide, by decide⟩
  refine Entails.trans ?_
    (hNext _ _ _ _ _ hConsts bs12888 bs14944 (by simpa using hLen12888) (by simpa using hLen14944))
  simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]
  sep_perm

private theorem b251_step
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {x29Val : BitVec 64} {i : Nat} (hi : i < 4)
    {v8 v9 v11 v12 v10 : BitVec 128} (hConsts : KencSer11Consts v8 v9 v11 v12 v10)
    {uI s28896 s31456 : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hCalls : KyberEncReencUCallsOk envCtx)
    (hAb : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hULen : uI.length = 512) (hS28Len : s28896.length = 520) (hS31Len : s31456.length = 520)
    (hNext : ∀ v8' v9' v11' v12' v10' : BitVec 128, KencSer11Consts v8' v9' v11' v12' v10' →
      ∀ s29408' s31456' : List (BitVec 8), s29408'.length = 8 → s31456'.length = 520 →
        (ptsTo (ab 0 + BitVec.ofNat 64 (12896 + 512 * i)) .full uI ∗
         ptsTo (ab 0 + 28896#64) .full uI ∗
         ptsTo (ab 0 + 29408#64) .full s29408' ∗
         ptsTo (ab 0 + 31456#64) .full s31456' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 252
          (kencB252Args (ab 0) x29Val i v8' v9' v11' v12' v10') regs) :
    (ptsTo (ab 0 + BitVec.ofNat 64 (12896 + 512 * i)) .full uI ∗
     ptsTo (ab 0 + 28896#64) .full s28896 ∗
     ptsTo (ab 0 + 31456#64) .full s31456 ∗ F) ⊢
    arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 251
      (kencB251Args (ab 0) x29Val i v8 v9 v11 v12 v10) regs := by
  refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_kyberEnc)
  have hBlk : mlkemV5KyberEnc_l1.blocks[251]? = some blk251 := rfl
  rw [evalPromotedBlockStep_of_eq mlkemV5KyberEnc_l1 kyberEncPlan _ _ _ 251 hBlk]
  have hOps251P : (promoteBlock kyberEncPlan 251 blk251).ops = blk251.ops.map .orig :=
    promoteBlock_keptAllocaPlan_ops 32992 251 blk251
  rw [hOps251P]
  have hOpsSplit : blk251.ops.map PromotedOp.orig =
      (blk251.ops.take 11).map PromotedOp.orig ++
        (PromotedOp.orig (.call 4 1 [6, 8, 4]) ::
         PromotedOp.orig (.isaRaw 0x118 [16]) ::
         PromotedOp.orig (.isaRaw 0x118 [16]) ::
         PromotedOp.orig (.isaRaw 0x118 [14]) ::
         PromotedOp.orig (.isaRaw 0x118 [17]) ::
         PromotedOp.orig (.isaRaw 0x118 [17]) ::
         ((blk251.ops.drop 17).take 8).map PromotedOp.orig ++
          (PromotedOp.orig (.call 4 1 [2, 0, 4]) ::
           PromotedOp.orig (.isaRaw 0x118 [13]) ::
           PromotedOp.orig (.isaRaw 0x118 [13]) ::
           PromotedOp.orig (.isaRaw 0x118 [13]) ::
           PromotedOp.orig (.isaRaw 0x118 [13]) ::
           PromotedOp.orig (.isaRaw 0x118 [13]) ::
           ((blk251.ops.drop 31).take 7).map PromotedOp.orig ++
            (PromotedOp.orig (.call 4 1 [0, 4, 2]) ::
             PromotedOp.orig (.isaRaw 0x118 [12]) ::
             PromotedOp.orig (.isaRaw 0x118 [12]) ::
             PromotedOp.orig (.isaRaw 0x118 [12]) ::
             PromotedOp.orig (.isaRaw 0x118 [12]) ::
             PromotedOp.orig (.isaRaw 0x118 [12]) ::
             ((blk251.ops.drop 44).map PromotedOp.orig ++ [])))) := by
    have h : blk251.ops = blk251.ops.take 11 ++
        (.call 4 1 [6, 8, 4] ::
         .isaRaw 0x118 [16] :: .isaRaw 0x118 [16] :: .isaRaw 0x118 [14] ::
         .isaRaw 0x118 [17] :: .isaRaw 0x118 [17] ::
         ((blk251.ops.drop 17).take 8 ++
          (.call 4 1 [2, 0, 4] ::
           .isaRaw 0x118 [13] :: .isaRaw 0x118 [13] :: .isaRaw 0x118 [13] ::
           .isaRaw 0x118 [13] :: .isaRaw 0x118 [13] ::
           ((blk251.ops.drop 31).take 7 ++
            (.call 4 1 [0, 4, 2] ::
             .isaRaw 0x118 [12] :: .isaRaw 0x118 [12] :: .isaRaw 0x118 [12] ::
             .isaRaw 0x118 [12] :: .isaRaw 0x118 [12] ::
             blk251.ops.drop 44))))) := by decide
    conv_lhs => rw [h]
    simp [List.map_append]
  rw [hOpsSplit]
  let bases : Nat → BitVec 64 := fun _ => ab 0
  have hShl : BitVec.ofNat 64 i <<< 9#64 = BitVec.ofNat 64 (512 * i) := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hSrcI : ab 0 + 12896#64 + (BitVec.ofNat 64 i <<< 9#64) =
      ab 0 + BitVec.ofNat 64 (12896 + 512 * i) := by
    rw [hShl, BitVec.add_assoc, show (12896#64 : BitVec 64) = BitVec.ofNat 64 12896 from rfl,
        ← BitVec.ofNat_add]
  have hMul352 : 0#64 + (0#64 ||| BitVec.ofNat 64 i) * 352#64 = BitVec.ofNat 64 (352 * i) := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hAdd1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hCondFalse : (((0#64 ||| BitVec.ofNat 64 i) - 4#64) == 0#64) = false := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  -- Segment 1: ops 0..10
  let senv0 : List SymVal :=
    [ .val (.v128 v10), .val (.v128 v12), .val (.v128 v11), .val (.v128 v9), .val (.v128 v8),
      .val (.int .w64 (ab 0 + 23152#64)), .val (.int .w64 352#64), .val (.int .w64 (ab 0 + 32336#64)),
      .val (.int .w64 x29Val), .val (.int .w64 (ab 0 + 31456#64)),
      .val (.int .w64 (BitVec.ofNat 64 i)), .val (.int .w64 (ab 0 + 28896#64)),
      .val (.int .w64 (ab 0 + 12896#64)), .val (.int .w64 (ab 0 + 10800#64)) ]
  have hEnv0 : (kencB251Args (ab 0) x29Val i v8 v9 v11 v12 v10).reverse = senv0.map (SymVal.eval bases) := by
    simp [kencB251Args, senv0, SymVal.eval]
  rw [hEnv0]
  have hSeg1 : ∃ e1, stepOpsRFast (fun _ => none) 99 [] (blk251.ops.take 11) senv0 [] = some (e1, []) ∧
      [6, 8, 4].map (symEnvGet e1) =
        [ .val (.int .w64 (ab 0 + 28896#64 + 8#64)),
          .val (.int .w64 (ab 0 + 12896#64 + (BitVec.ofNat 64 i <<< 9#64))),
          .val (.int .w64 512#64) ] ∧
      e1 = [ .val (.int .w64 (BitVec.ofNat 64 i + 1#64)), .val (.int .w64 1#64),
             .val (.int .w64 (0#64 ||| BitVec.ofNat 64 i)), .val (.int .w64 0#64),
             .val (.int .w64 512#64), .val (.int .w32 512#32),
             .val (.int .w64 (ab 0 + 28896#64 + 8#64)), .val (.int .w64 8#64),
             .val (.int .w64 (ab 0 + 12896#64 + (BitVec.ofNat 64 i <<< 9#64))),
             .val (.int .w64 (BitVec.ofNat 64 i <<< 9#64)), .val (.int .w64 9#64) ] ++ senv0 :=
    ⟨_, rfl, rfl, rfl⟩
  rcases hSeg1 with ⟨e1, hOps1, hCall1Args, rfl⟩
  refine arm64WpFuncM_of_pureOps (bases := bases) (rawIdx := 99) rfl hOps1 ?_
  -- Split s28896 (520B) = hdr8 (8B) ++ body512 (512B) at 28896 and 28904
  have h28904 : ab 0 + 28896#64 + 8#64 = ab 0 + 28904#64 := by
    rw [BitVec.add_assoc]; congr 1
  have hSp28 : ptsTo (ab 0 + 28896#64) .full s28896 ⊢
      (ptsTo (ab 0 + 28896#64) .full (s28896.take 8) ∗
       ptsTo (ab 0 + 28904#64) .full (s28896.drop 8)) := by
    have hEq := ptsTo_append (addr := ab 0 + 28896#64) (dq := .full)
      (bs1 := s28896.take 8) (bs2 := s28896.drop 8) (by rw [List.length_take, List.length_drop]; omega)
    rw [List.take_append_drop, List.length_take, Nat.min_eq_left (by omega),
        show (BitVec.ofNat 64 8) = 8#64 from rfl, h28904] at hEq
    rw [hEq]; exact Entails.refl _
  refine Entails.trans (Q :=
    ptsTo (ab 0 + 28904#64) .full (s28896.drop 8) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (12896 + 512 * i)) .full uI ∗
    (ptsTo (ab 0 + 28896#64) .full (s28896.take 8) ∗ ptsTo (ab 0 + 31456#64) .full s31456 ∗ F))
    (by
      refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono hSp28 (Entails.refl _))) ?_
      sep_perm) ?_
  refine arm64WpFuncM_step_memcpy (hCalls.memcpy_ok (s28896.drop 8) uI)
    (by rw [envGetList_map_symVal, hCall1Args]; simp only [List.map_cons, List.map_nil, SymVal.eval, h28904, hSrcI])
    (by rw [List.length_drop, hS28Len]; decide) (by rw [hULen]; decide)
    (bv_add_bound_of_ab hAb (off := 28904) (len := 512) (by omega))
    (bv_add_bound_of_ab hAb (off := 12896 + 512 * i) (len := 512) (by omega)) ?_
  -- 5x preserveLow64 after memcpy 1
  refine arm64WpFuncM_step_preserveLow64 (v := v8) (by simp [senv0, SymVal.eval, envGetList, envGet]) fun v8a hv8a => ?_
  refine arm64WpFuncM_step_preserveLow64 (v := v9) (by simp [senv0, SymVal.eval, envGetList, envGet]) fun v9a hv9a => ?_
  refine arm64WpFuncM_step_preserveLow64 (v := v10) (by simp [senv0, SymVal.eval, envGetList, envGet]) fun v10a hv10a => ?_
  refine arm64WpFuncM_step_preserveLow64 (v := v11) (by simp [senv0, SymVal.eval, envGetList, envGet]) fun v11a hv11a => ?_
  refine arm64WpFuncM_step_preserveLow64 (v := v12) (by simp [senv0, SymVal.eval, envGetList, envGet]) fun v12a hv12a => ?_
  -- Segment 2: ops 17..24
  let senv17 : List SymVal :=
    [ .val (.v128 v12a), .val (.v128 v11a), .val (.v128 v10a), .val (.v128 v9a), .val (.v128 v8a),
      .val (.int .w64 (ab 0 + 28904#64)),
      .val (.int .w64 (BitVec.ofNat 64 i + 1#64)), .val (.int .w64 1#64),
      .val (.int .w64 (0#64 ||| BitVec.ofNat 64 i)), .val (.int .w64 0#64),
      .val (.int .w64 512#64), .val (.int .w32 512#32),
      .val (.int .w64 (ab 0 + 28896#64 + 8#64)), .val (.int .w64 8#64),
      .val (.int .w64 (ab 0 + 12896#64 + (BitVec.ofNat 64 i <<< 9#64))),
      .val (.int .w64 (BitVec.ofNat 64 i <<< 9#64)), .val (.int .w64 9#64) ] ++ senv0
  have hEnv17 :
      (.v128 v12a :: .v128 v11a :: .v128 v10a :: .v128 v9a :: .v128 v8a ::
       .int .w64 (ab 0 + 28904#64) ::
       ((([ .val (.int .w64 (BitVec.ofNat 64 i + 1#64)), .val (.int .w64 1#64),
           .val (.int .w64 (0#64 ||| BitVec.ofNat 64 i)), .val (.int .w64 0#64),
           .val (.int .w64 512#64), .val (.int .w32 512#32),
           .val (.int .w64 (ab 0 + 28896#64 + 8#64)), .val (.int .w64 8#64),
           .val (.int .w64 (ab 0 + 12896#64 + (BitVec.ofNat 64 i <<< 9#64))),
           .val (.int .w64 (BitVec.ofNat 64 i <<< 9#64)), .val (.int .w64 9#64) ] : List SymVal) ++ senv0).map (SymVal.eval bases))) =
      senv17.map (SymVal.eval bases) := by
    simp [senv17, SymVal.eval]
  rw [hEnv17]
  have hSeg2 : ∃ e2, stepOpsRFast (fun _ => none) 99 [] ((blk251.ops.drop 17).take 8) senv17 [] = some (e2, []) ∧
      [2, 0, 4].map (symEnvGet e2) =
        [ .ptr 99 31456, .ptr 99 28896, .val (.int .w64 520#64) ] ∧
      e2 = [ .ptr 99 28896, .val (.int .w64 224#64), .ptr 99 31456, .val (.int .w64 2784#64),
             .val (.int .w64 520#64), .val (.int .w32 520#32), .ptr 99 28672, .ptr 99 28672 ] ++ senv17 :=
    ⟨_, rfl, rfl, rfl⟩
  rcases hSeg2 with ⟨e2, hOps2, hCall2Args, rfl⟩
  refine arm64WpFuncM_of_pureOps (bases := bases) (rawIdx := 99) rfl hOps2 ?_
  -- Rejoin 28896 (8B) + 28904 (512B) into 520B (s28896.take 8 ++ uI) for memcpy 2
  let buf520 := s28896.take 8 ++ uI
  have hBuf520Len : buf520.length = 520 := by simp [buf520, hULen, Nat.min_eq_left (by omega : 8 ≤ s28896.length)]
  have hJoin28 : (ptsTo (ab 0 + 28896#64) .full (s28896.take 8) ∗ ptsTo (ab 0 + 28904#64) .full uI) ⊢
      ptsTo (ab 0 + 28896#64) .full buf520 := by
    have hEq := ptsTo_append (addr := ab 0 + 28896#64) (dq := .full)
      (bs1 := s28896.take 8) (bs2 := uI) (by rw [List.length_take]; omega)
    rw [List.length_take, Nat.min_eq_left (by omega), show (BitVec.ofNat 64 8) = 8#64 from rfl, h28904] at hEq
    rw [show buf520 = s28896.take 8 ++ uI from rfl, hEq]; exact Entails.refl _
  refine Entails.trans (Q :=
    ptsTo (ab 0 + 31456#64) .full s31456 ∗ ptsTo (ab 0 + 28896#64) .full buf520 ∗
    (ptsTo (ab 0 + BitVec.ofNat 64 (12896 + 512 * i)) .full uI ∗ F))
    (by
      refine Entails.trans (Q :=
        ptsTo (ab 0 + 31456#64) .full s31456 ∗
        (ptsTo (ab 0 + 28896#64) .full (s28896.take 8) ∗ ptsTo (ab 0 + 28904#64) .full uI) ∗
        (ptsTo (ab 0 + BitVec.ofNat 64 (12896 + 512 * i)) .full uI ∗ F)) (by sep_perm) ?_
      exact sepConj_mono (Entails.refl _) (sepConj_mono hJoin28 (Entails.refl _))) ?_
  refine arm64WpFuncM_step_memcpy (hCalls.memcpy_ok s31456 buf520)
    (by rw [envGetList_map_symVal, hCall2Args]; simp [SymVal.eval, bases])
    (by rw [hS31Len]; decide) (by rw [hBuf520Len]; decide)
    (bv_add_bound_of_ab hAb (off := 31456) (len := 520) (by omega))
    (bv_add_bound_of_ab hAb (off := 28896) (len := 520) (by omega)) ?_
  -- 5x preserveLow64 after memcpy 2
  refine arm64WpFuncM_step_preserveLow64 (v := v8a) (by simp [senv17, SymVal.eval, envGetList, envGet]) fun v8b hv8b => ?_
  refine arm64WpFuncM_step_preserveLow64 (v := v9a) (by simp [senv17, SymVal.eval, envGetList, envGet]) fun v9b hv9b => ?_
  refine arm64WpFuncM_step_preserveLow64 (v := v10a) (by simp [senv17, SymVal.eval, envGetList, envGet]) fun v10b hv10b => ?_
  refine arm64WpFuncM_step_preserveLow64 (v := v11a) (by simp [senv17, SymVal.eval, envGetList, envGet]) fun v11b hv11b => ?_
  refine arm64WpFuncM_step_preserveLow64 (v := v12a) (by simp [senv17, SymVal.eval, envGetList, envGet]) fun v12b hv12b => ?_
  -- Segment 3: ops 31..37
  let senv31 : List SymVal :=
    [ .val (.v128 v12b), .val (.v128 v11b), .val (.v128 v10b), .val (.v128 v9b), .val (.v128 v8b),
      .val (.int .w64 (ab 0 + 31456#64)),
      .ptr 99 28896, .val (.int .w64 224#64), .ptr 99 31456, .val (.int .w64 2784#64),
      .val (.int .w64 520#64), .val (.int .w32 520#32), .ptr 99 28672, .ptr 99 28672 ] ++ senv17
  have hEnv31 :
      (.v128 v12b :: .v128 v11b :: .v128 v10b :: .v128 v9b :: .v128 v8b ::
       .int .w64 (ab 0 + 31456#64) ::
       ((([ .ptr 99 28896, .val (.int .w64 224#64), .ptr 99 31456, .val (.int .w64 2784#64),
           .val (.int .w64 520#64), .val (.int .w32 520#32), .ptr 99 28672, .ptr 99 28672 ] : List SymVal) ++ senv17).map (SymVal.eval bases))) =
      senv31.map (SymVal.eval bases) := by
    simp [senv31, SymVal.eval]
  rw [hEnv31]
  have hSeg3 : ∃ e3, stepOpsRFast (fun _ => none) 99 [] ((blk251.ops.drop 31).take 7) senv31 [] = some (e3, []) ∧
      [0, 4, 2].map (symEnvGet e3) =
        [ .ptr 99 28896, .val (.int .w64 (ab 0 + 31456#64 + 8#64)), .val (.int .w64 512#64) ] ∧
      e3 = [ .ptr 99 28896, .val (.int .w64 224#64), .val (.int .w64 512#64), .val (.int .w32 512#32),
             .val (.int .w64 (ab 0 + 31456#64 + 8#64)), .val (.int .w64 8#64), .ptr 99 28672 ] ++ senv31 :=
    ⟨_, rfl, rfl, rfl⟩
  rcases hSeg3 with ⟨e3, hOps3, hCall3Args, rfl⟩
  refine arm64WpFuncM_of_pureOps (bases := bases) (rawIdx := 99) rfl hOps3 ?_
  -- Split 31456 (520B = hdr8 ++ uI) into [31456..31464) (8B) + [31464..31976) (512B = uI)
  -- and 28896 (520B) into [28896..29408) (512B) + [29408..29416) (8B)!
  have h31464 : ab 0 + 31456#64 + 8#64 = ab 0 + 31464#64 := by rw [BitVec.add_assoc]; congr 1
  have h29408 : ab 0 + 28896#64 + 512#64 = ab 0 + 29408#64 := by rw [BitVec.add_assoc]; congr 1
  have hSp31 : ptsTo (ab 0 + 31456#64) .full buf520 ⊢
      (ptsTo (ab 0 + 31456#64) .full (s28896.take 8) ∗ ptsTo (ab 0 + 31464#64) .full uI) := by
    have hEq := ptsTo_append (addr := ab 0 + 31456#64) (dq := .full)
      (bs1 := s28896.take 8) (bs2 := uI) (by rw [List.length_take]; omega)
    rw [List.length_take, Nat.min_eq_left (by omega), show (BitVec.ofNat 64 8) = 8#64 from rfl, h31464] at hEq
    rw [show buf520 = s28896.take 8 ++ uI from rfl, hEq]; exact Entails.refl _
  have hSp28b : ptsTo (ab 0 + 28896#64) .full buf520 ⊢
      (ptsTo (ab 0 + 28896#64) .full (buf520.take 512) ∗ ptsTo (ab 0 + 29408#64) .full (buf520.drop 512)) := by
    have hEq := ptsTo_append (addr := ab 0 + 28896#64) (dq := .full)
      (bs1 := buf520.take 512) (bs2 := buf520.drop 512) (by rw [List.length_take, List.length_drop]; omega)
    rw [List.take_append_drop, List.length_take, Nat.min_eq_left (by omega),
        show (BitVec.ofNat 64 512) = 512#64 from rfl, h29408] at hEq
    rw [hEq]; exact Entails.refl _
  refine Entails.trans (Q :=
    ptsTo (ab 0 + 28896#64) .full (buf520.take 512) ∗ ptsTo (ab 0 + 31464#64) .full uI ∗
    (ptsTo (ab 0 + 31456#64) .full (s28896.take 8) ∗
     ptsTo (ab 0 + 29408#64) .full (buf520.drop 512) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (12896 + 512 * i)) .full uI ∗ F))
    (by
      refine Entails.trans (sepConj_mono hSp31 (sepConj_mono hSp28b (Entails.refl _))) ?_
      sep_perm) ?_
  refine arm64WpFuncM_step_memcpy (hCalls.memcpy_ok (buf520.take 512) uI)
    (by rw [envGetList_map_symVal, hCall3Args]; simp [SymVal.eval, bases, h31464])
    (by rw [List.length_take, hBuf520Len]; decide) (by rw [hULen]; decide)
    (bv_add_bound_of_ab hAb (off := 28896) (len := 512) (by omega))
    (bv_add_bound_of_ab hAb (off := 31464) (len := 512) (by omega)) ?_
  -- 5x preserveLow64 after memcpy 3
  refine arm64WpFuncM_step_preserveLow64 (v := v8b) (by simp [senv31, SymVal.eval, envGetList, envGet]) fun v8c hv8c => ?_
  refine arm64WpFuncM_step_preserveLow64 (v := v9b) (by simp [senv31, SymVal.eval, envGetList, envGet]) fun v9c hv9c => ?_
  refine arm64WpFuncM_step_preserveLow64 (v := v10b) (by simp [senv31, SymVal.eval, envGetList, envGet]) fun v10c hv10c => ?_
  refine arm64WpFuncM_step_preserveLow64 (v := v11b) (by simp [senv31, SymVal.eval, envGetList, envGet]) fun v11c hv11c => ?_
  refine arm64WpFuncM_step_preserveLow64 (v := v12b) (by simp [senv31, SymVal.eval, envGetList, envGet]) fun v12c hv12c => ?_
  -- Segment 4: ops 44..53 (pure!)
  let senv44 : List SymVal :=
    [ .val (.v128 v12c), .val (.v128 v11c), .val (.v128 v10c), .val (.v128 v9c), .val (.v128 v8c),
      .val (.int .w64 (ab 0 + 28896#64)),
      .ptr 99 28896, .val (.int .w64 224#64), .val (.int .w64 512#64), .val (.int .w32 512#32),
      .val (.int .w64 (ab 0 + 31456#64 + 8#64)), .val (.int .w64 8#64), .ptr 99 28672 ] ++ senv31
  have hEnv44 :
      (.v128 v12c :: .v128 v11c :: .v128 v10c :: .v128 v9c :: .v128 v8c ::
       .int .w64 (ab 0 + 28896#64) ::
       ((([ .ptr 99 28896, .val (.int .w64 224#64), .val (.int .w64 512#64), .val (.int .w32 512#32),
           .val (.int .w64 (ab 0 + 31456#64 + 8#64)), .val (.int .w64 8#64), .ptr 99 28672 ] : List SymVal) ++ senv31).map (SymVal.eval bases))) =
      senv44.map (SymVal.eval bases) := by
    simp [senv44, SymVal.eval]
  rw [hEnv44]
  have hSeg4 : ∃ e4, stepOpsRFast (fun _ => none) 99 [] (blk251.ops.drop 44) senv44 [] = some (e4, []) ∧
      symEnvGet e4 2 = .val (.bool (((0#64 ||| BitVec.ofNat 64 i) - 4#64) == 0#64)) ∧
      [67, 66, 7, 65, 43, 63, 62, 61, 60, 59, 14, 13, 11, 10, 12].map (symEnvGet e4) =
        [ .val (.int .w64 (ab 0 + 10800#64)), .val (.int .w64 (ab 0 + 12896#64)),
          .val (.int .w64 (0#64 + (0#64 ||| BitVec.ofNat 64 i) * 352#64)),
          .val (.int .w64 (ab 0 + 28896#64)), .val (.int .w64 (BitVec.ofNat 64 i + 1#64)),
          .val (.int .w64 (ab 0 + 31456#64)), .val (.int .w64 x29Val),
          .val (.int .w64 (ab 0 + 32336#64)), .val (.int .w64 352#64),
          .val (.int .w64 (ab 0 + 23152#64)),
          .val (.v128 v8c), .val (.v128 v9c), .val (.v128 v11c),
          .val (.v128 v12c), .val (.v128 v10c) ] :=
    ⟨_, rfl, rfl, rfl⟩
  rcases hSeg4 with ⟨e4, hOps4, hCv4, hArgs4⟩
  refine arm64WpFuncM_of_pureOps (bases := bases) (rawIdx := 99) rfl hOps4 ?_
  have hTerm251 : blk251.term =
      .condBr 2 309 [] 252 [67, 66, 7, 65, 43, 63, 62, 61, 60, 59, 14, 13, 11, 10, 12] := by decide
  simp only [evalPromotedOps, hTerm251, evalPromotedTerm]
  have hCondEv : envGet (e4.map (SymVal.eval bases)) 2 = .bool false := by
    have h := envGetList_map_symVal bases e4 [2]
    simp only [List.map_cons, List.map_nil] at h
    rw [hCv4] at h
    have h0 := congrArg (fun l => l.getD 0 (.bool false)) h
    simp only [List.getD_cons_zero, SymVal.eval, hCondFalse] at h0
    exact h0
  rw [hCondEv]
  simp only [Val.asBool, Bool.false_eq_true, ↓reduceIte]
  rw [envGetList_map_symVal, hArgs4]
  simp only [List.map_cons, List.map_nil, SymVal.eval, hMul352, hAdd1]
  -- Rejoin 31456 (8B) + 31464 (512B) into buf520!
  have hJoin31 : (ptsTo (ab 0 + 31456#64) .full (s28896.take 8) ∗ ptsTo (ab 0 + 31464#64) .full uI) ⊢
      ptsTo (ab 0 + 31456#64) .full buf520 := by
    have hEq := ptsTo_append (addr := ab 0 + 31456#64) (dq := .full)
      (bs1 := s28896.take 8) (bs2 := uI) (by rw [List.length_take]; omega)
    rw [List.length_take, Nat.min_eq_left (by omega), show (BitVec.ofNat 64 8) = 8#64 from rfl, h31464] at hEq
    rw [show buf520 = s28896.take 8 ++ uI from rfl, hEq]; exact Entails.refl _
  have hConsts' : KencSer11Consts v8c v9c v11c v12c v10c := by
    rcases hConsts with ⟨h8, h9, h11, h12, h10⟩
    exact ⟨by rw [hv8c, hv8b, hv8a, h8], by rw [hv9c, hv9b, hv9a, h9],
           by rw [hv11c, hv11b, hv11a, h11], by rw [hv12c, hv12b, hv12a, h12],
           by rw [hv10c, hv10b, hv10a, h10]⟩
  refine Entails.trans ?_
    (hNext v8c v9c v11c v12c v10c hConsts' (buf520.drop 512) buf520
      (by rw [List.length_drop, hBuf520Len]) hBuf520Len)
  refine Entails.trans (Q :=
    ptsTo (ab 0 + BitVec.ofNat 64 (12896 + 512 * i)) .full uI ∗
    ptsTo (ab 0 + 28896#64) .full uI ∗
    ptsTo (ab 0 + 29408#64) .full (buf520.drop 512) ∗
    (ptsTo (ab 0 + 31456#64) .full (s28896.take 8) ∗ ptsTo (ab 0 + 31464#64) .full uI) ∗ F)
    (by sep_perm) ?_
  exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _) (sepConj_mono hJoin31 (Entails.refl _))))

private def step252 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Val)
    (b2416 b32336 : BitVec 64) : Option (BlockId × List SymVal × List SymBuf) :=
  let sargs : List SymVal :=
    [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14].map SymVal.val
  let sbConst : SymBuf :=
    { base := b2416, dq := .full, len := 64, constBytes := some kencSer11ConstStack,
      cache16 := [ (0, dup4x32 10321340#32), (16, dup4x32 1664#32),
                   (32, dup4x32 0x07fff800#32), (48, dup8x16 3329#16) ],
      cache8 := [], chunk16 := none }
  let sbOut : SymBuf :=
    { base := b32336, dq := .full, len := 352, constBytes := none,
      cache16 := [], cache8 := [], chunk16 := none }
  stepBlockBrR mlkemV5KyberEnc_l1 (fun _ => none) 99 [(2416, 64, 0), (32336, 352, 1)] 252
    sargs [sbConst, sbOut]

private theorem step252_eq (p0 p1 p2 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Val)
    (ab28896 b2416 b32336 : BitVec 64) :
    step252 p0 p1 p2 (.int .w64 ab28896) p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 b2416 b32336 =
      some (253,
        [ .val (.int .w64 0#64), .val (.int .w64 (ab28896 + 16#64)),
          .val p0, .val p1, .val p2, .val (.int .w64 ab28896),
          .val p4, .val p5, .val p6, .val p7, .val p8, .val p9,
          .val p10, .val p11, .val p12, .val p13,
          .val (.v128 (dup8x16 3329#16)), .val (.v128 (dup4x32 0x07fff800#32)),
          .val (.v128 (dup4x32 1664#32)), .val (.v128 (dup4x32 10321340#32)),
          .val p14 ],
        [ { base := b2416, dq := .full, len := 64, constBytes := some kencSer11ConstStack,
            cache16 := [ (0, dup4x32 10321340#32), (16, dup4x32 1664#32),
                         (32, dup4x32 0x07fff800#32), (48, dup8x16 3329#16) ],
            cache8 := [], chunk16 := none },
          { base := b32336, dq := .full, len := 352, constBytes := none,
            cache16 := (List.range 22).map (fun k => (16 * k, 0#128)),
            cache8 := [], chunk16 := none } ]) := by
  rfl

private theorem b252_step
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {x29Val : BitVec 64} {i : Nat} {v8 v9 v11 v12 v10 : BitVec 128}
    {s32336 : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hS32Len : s32336.length = 352)
    (hNext :
      (ptsTo (ab 0 + 2416#64) .full kencSer11ConstStack ∗
       ptsTo (ab 0 + 32336#64) .full (List.replicate 352 0#8) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 253
        (kencB253Args (ab 0) x29Val i 0 v8 v9 v11 v12 v10) regs) :
    (ptsTo (ab 0 + 2416#64) .full kencSer11ConstStack ∗
     ptsTo (ab 0 + 32336#64) .full s32336 ∗ F) ⊢
    arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 252
      (kencB252Args (ab 0) x29Val i v8 v9 v11 v12 v10) regs := by
  have hEq := step252_eq
    (.int .w64 (ab 0 + 10800#64)) (.int .w64 (ab 0 + 12896#64))
    (.int .w64 (BitVec.ofNat 64 (352 * i)))
    (.int .w64 (BitVec.ofNat 64 (i + 1))) (.int .w64 (ab 0 + 31456#64))
    (.int .w64 x29Val) (.int .w64 (ab 0 + 32336#64)) (.int .w64 352#64)
    (.int .w64 (ab 0 + 23152#64))
    (.v128 v8) (.v128 v9) (.v128 v11) (.v128 v12) (.v128 v10)
    (ab 0 + 28896#64) (ab 0 + 2416#64) (ab 0 + 32336#64)
  unfold step252 at hEq
  let bases : Nat → BitVec 64 := fun k => match k with | 0 => ab 0 + 2416#64 | 1 => ab 0 + 32336#64 | _ => ab 0
  let sbConst : SymBuf :=
    { base := ab 0 + 2416#64, dq := .full, len := 64, constBytes := some kencSer11ConstStack,
      cache16 := [ (0, dup4x32 10321340#32), (16, dup4x32 1664#32),
                   (32, dup4x32 0x07fff800#32), (48, dup8x16 3329#16) ],
      cache8 := [], chunk16 := none }
  let sbOut : SymBuf :=
    { base := ab 0 + 32336#64, dq := .full, len := 352, constBytes := none,
      cache16 := [], cache8 := [], chunk16 := none }
  have hMConst : sbConst.Matches (.init (ab 0 + 2416#64) .full kencSer11ConstStack) := by
    refine ⟨kencSer11ConstStack, rfl, kencSer11ConstStack_length, (by dsimp only [sbConst]; omega),
      (fun _ h => by cases h; rfl), ?_, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
    intro off v hLk
    simp only [sbConst, lookupNat, Nat.beq_eq] at hLk
    split at hLk
    · rename_i h0; subst h0; cases hLk
      exact ⟨by omega, (by dsimp only [sbConst]; omega), by decide⟩
    · split at hLk
      · rename_i h16; subst h16; cases hLk
        exact ⟨by omega, (by dsimp only [sbConst]; omega), by decide⟩
      · split at hLk
        · rename_i h32; subst h32; cases hLk
          exact ⟨by omega, (by dsimp only [sbConst]; omega), by decide⟩
        · split at hLk
          · rename_i h48; subst h48; cases hLk
            exact ⟨by omega, (by dsimp only [sbConst]; omega), by decide⟩
          · cases hLk
  have hMOut : sbOut.Matches (.init (ab 0 + 32336#64) .full s32336) :=
    ⟨s32336, rfl, hS32Len, (by dsimp only [sbOut]; omega), (fun _ h => by cases h),
      (fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  have h28912 : ab 0 + 28896#64 + 16#64 = ab 0 + 28912#64 := by rw [BitVec.add_assoc]; congr 1
  have hReach : BufReaches (promoteFn mlkemV5KyberEnc_l1 kyberEncPlan) envCtx.symAddr ab cfg.tlsBase
      (fun out m' =>
        m' = [.init (ab 0 + 2416#64) .full kencSer11ConstStack,
              .init (ab 0 + 32336#64) .full (List.replicate 352 0#8)] ∧
        out = .jump 253 (kencB253Args (ab 0) x29Val i 0 v8 v9 v11 v12 v10) regs)
      252 (kencB252Args (ab 0) x29Val i v8 v9 v11 v12 v10) regs
      [.init (ab 0 + 2416#64) .full kencSer11ConstStack, .init (ab 0 + 32336#64) .full s32336]
      arm64BufRawSem := by
    apply bufReaches_keptAllocaPlan
    have hIn : kencB252Args (ab 0) x29Val i v8 v9 v11 v12 v10 =
        ((kencB252Args (ab 0) x29Val i v8 v9 v11 v12 v10).map SymVal.val).map (SymVal.eval bases) := by
      simp [kencB252Args, SymVal.eval]
    rw [hIn]
    refine bufReaches_of_stepBlockBrR (bases := bases)
      (fun idx sb hsb => by
        cases idx with
        | zero => simp at hsb; subst hsb; rfl
        | succ idx => cases idx with | zero => simp at hsb; subst hsb; rfl | succ _ => simp at hsb)
      (fun _ _ h => by cases h) rfl
      (fun start len bufIdx hMem => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rfl)
      hEq (symBufsMatch_cons hMConst (symBufsMatch_cons hMOut symBufsMatch_nil)) ?_
    intro m' hM'
    rcases symBufsMatch_cons_elim hM' with ⟨c0, r1, rfl, hM0, hR1⟩
    rcases symBufsMatch_cons_elim hR1 with ⟨c1, r2, rfl, hM1, hR2⟩
    have hNil := symBufsMatch_nil_elim hR2; subst hNil
    rcases hM0 with ⟨bs0, rfl, _, _, hCb0, _, _, _⟩
    have h0 := hCb0 _ rfl; subst bs0
    rcases hM1 with ⟨bs1, rfl, hLen1, _, _, hC16, _, _⟩
    have hBs1 : bs1 = List.replicate 352 0#8 := by
      apply list_eq_of_chunks16 (n := 22) (by simpa using hLen1) (by simp)
      intro k hk
      have hLk : lookupNat ((List.range 22).map (fun k => (16 * k, 0#128))) (16 * k) = some 0#128 := by
        match k with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10
        | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 => rfl
        | _ + 22 => omega
      have hRes := (hC16 (16 * k) 0#128 hLk).2.2
      have hZ : Val.encodeLE .w128 (.v128 0#128) = List.replicate 16 0#8 := by decide
      rw [hRes, hZ, List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega)]
    subst bs1
    simp only [List.map_cons, List.map_nil, SymVal.eval, h28912]
    exact BufReaches.done _ _ _ _ ⟨rfl, by simp [kencB253Args]⟩
  have hPre :
      (ptsTo (ab 0 + 2416#64) .full kencSer11ConstStack ∗ ptsTo (ab 0 + 32336#64) .full s32336 ∗ F) ⊢
      (interpBufMem arm64V4Arch.logic
        [.init (ab 0 + 2416#64) .full kencSer11ConstStack, .init (ab 0 + 32336#64) .full s32336] ∗ F) := by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; sep_perm
  refine Entails.trans hPre ?_
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_kyberEnc hReach ?_
    (fun _ _ _ h => by cases h.2)
  intro nb nvs regs' mEnd ⟨hmEnd, hOut⟩
  subst hmEnd; cases hOut
  have hPost :
      (interpBufMem arm64V4Arch.logic
        [.init (ab 0 + 2416#64) .full kencSer11ConstStack,
         .init (ab 0 + 32336#64) .full (List.replicate 352 0#8)] ∗ F) ⊢
      (ptsTo (ab 0 + 2416#64) .full kencSer11ConstStack ∗
       ptsTo (ab 0 + 32336#64) .full (List.replicate 352 0#8) ∗ F) := by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; sep_perm
  exact Entails.trans hPost hNext

private theorem b255_step
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {x29Val : BitVec 64} {i : Nat} (hi : i < 4)
    {v8 v9 v11 v12 v10 : BitVec 128} (hConsts : KencSer11Consts v8 v9 v11 v12 v10)
    {ctI s31984 ctDst : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hCalls : KyberEncReencUCallsOk envCtx)
    (hAb : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hCtLen : ctI.length = 352) (hS31Len : s31984.length = 352) (hDstLen : ctDst.length = 352)
    (hNext : ∀ v8' v9' v11' v12' v10' : BitVec 128, KencSer11Consts v8' v9' v11' v12' v10' →
      (ptsTo (ab 0 + 32336#64) .full ctI ∗
       ptsTo (ab 0 + 31984#64) .full ctI ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (23152 + 352 * i)) .full ctI ∗ F) ⊢
      (if i + 1 < 4 then
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 251
          (kencB251Args (ab 0) x29Val (i + 1) v8' v9' v11' v12' v10') regs
       else
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 256
          [.int .w64 (ab 0 + 10800#64), .int .w64 x29Val] regs)) :
    (ptsTo (ab 0 + 32336#64) .full ctI ∗
     ptsTo (ab 0 + 31984#64) .full s31984 ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (23152 + 352 * i)) .full ctDst ∗ F) ⊢
    arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 255
      (kencB252Args (ab 0) x29Val i v8 v9 v11 v12 v10) regs := by
  refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_kyberEnc)
  have hBlk : mlkemV5KyberEnc_l1.blocks[255]? = some blk255 := rfl
  rw [evalPromotedBlockStep_of_eq mlkemV5KyberEnc_l1 kyberEncPlan _ _ _ 255 hBlk]
  have hOps255P : (promoteBlock kyberEncPlan 255 blk255).ops = blk255.ops.map .orig :=
    promoteBlock_keptAllocaPlan_ops 32992 255 blk255
  rw [hOps255P]
  have hOpsSplit : blk255.ops.map PromotedOp.orig =
      (blk255.ops.take 8).map PromotedOp.orig ++
        (PromotedOp.orig (.call 4 1 [2, 0, 4]) ::
         PromotedOp.orig (.isaRaw 0x118 [13]) ::
         PromotedOp.orig (.isaRaw 0x118 [13]) ::
         PromotedOp.orig (.isaRaw 0x118 [11]) ::
         PromotedOp.orig (.isaRaw 0x118 [14]) ::
         PromotedOp.orig (.isaRaw 0x118 [14]) ::
         ((blk255.ops.drop 14).take 6).map PromotedOp.orig ++
          (PromotedOp.orig (.call 4 1 [4, 0, 2]) ::
           PromotedOp.orig (.isaRaw 0x118 [11]) ::
           PromotedOp.orig (.isaRaw 0x118 [11]) ::
           PromotedOp.orig (.isaRaw 0x118 [11]) ::
           PromotedOp.orig (.isaRaw 0x118 [11]) ::
           PromotedOp.orig (.isaRaw 0x118 [11]) ::
           ((blk255.ops.drop 26).map PromotedOp.orig ++ []))) := by
    have h : blk255.ops = blk255.ops.take 8 ++
        (.call 4 1 [2, 0, 4] ::
         .isaRaw 0x118 [13] :: .isaRaw 0x118 [13] :: .isaRaw 0x118 [11] ::
         .isaRaw 0x118 [14] :: .isaRaw 0x118 [14] ::
         ((blk255.ops.drop 14).take 6 ++
          (.call 4 1 [4, 0, 2] ::
           .isaRaw 0x118 [11] :: .isaRaw 0x118 [11] :: .isaRaw 0x118 [11] ::
           .isaRaw 0x118 [11] :: .isaRaw 0x118 [11] ::
           blk255.ops.drop 26))) := by decide
    conv_lhs => rw [h]
    simp [List.map_append]
  rw [hOpsSplit]
  let bases : Nat → BitVec 64 := fun _ => ab 0
  have hDstI : ab 0 + 23152#64 + BitVec.ofNat 64 (352 * i) = ab 0 + BitVec.ofNat 64 (23152 + 352 * i) := by
    rw [BitVec.add_assoc, show (23152#64 : BitVec 64) = BitVec.ofNat 64 23152 from rfl, ← BitVec.ofNat_add]
  have hCond : (!((BitVec.ofNat 64 (i + 1) - 4#64) == 0#64)) = decide (i + 1 < 4) := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  let senv0 : List SymVal := (kencB252Args (ab 0) x29Val i v8 v9 v11 v12 v10).reverse.map SymVal.val
  have hEnv0 : (kencB252Args (ab 0) x29Val i v8 v9 v11 v12 v10).reverse = senv0.map (SymVal.eval bases) := by
    simp [kencB252Args, senv0, SymVal.eval]
  rw [hEnv0]
  -- Segment 1: ops 0..7
  have hSeg1 : ∃ e1, stepOpsRFast (fun _ => none) 99 [] (blk255.ops.take 8) senv0 [] = some (e1, []) ∧
      [2, 0, 4].map (symEnvGet e1) =
        [ .ptr 99 31984, .ptr 99 32336, .val (.int .w64 352#64) ] ∧
      e1 = [ .ptr 99 32336, .val (.int .w64 3664#64), .ptr 99 31984, .val (.int .w64 3312#64),
             .val (.int .w64 352#64), .val (.int .w32 352#32), .ptr 99 28672, .ptr 99 28672 ] ++ senv0 :=
    ⟨_, rfl, rfl, rfl⟩
  rcases hSeg1 with ⟨e1, hOps1, hCall1Args, rfl⟩
  refine arm64WpFuncM_of_pureOps (bases := bases) (rawIdx := 99) rfl hOps1 ?_
  refine Entails.trans (Q :=
    ptsTo (ab 0 + 31984#64) .full s31984 ∗ ptsTo (ab 0 + 32336#64) .full ctI ∗
    (ptsTo (ab 0 + BitVec.ofNat 64 (23152 + 352 * i)) .full ctDst ∗ F)) (by sep_perm) ?_
  refine arm64WpFuncM_step_memcpy (hCalls.memcpy_ok s31984 ctI)
    (by rw [envGetList_map_symVal, hCall1Args]; simp [SymVal.eval, bases])
    (by rw [hS31Len]; decide) (by rw [hCtLen]; decide)
    (bv_add_bound_of_ab hAb (off := 31984) (len := 352) (by omega))
    (bv_add_bound_of_ab hAb (off := 32336) (len := 352) (by omega)) ?_
  -- 5x preserveLow64 after memcpy 1
  refine arm64WpFuncM_step_preserveLow64 (v := v8) (by simp [senv0, kencB252Args, SymVal.eval, envGetList, envGet]) fun v8a hv8a => ?_
  refine arm64WpFuncM_step_preserveLow64 (v := v9) (by simp [senv0, kencB252Args, SymVal.eval, envGetList, envGet]) fun v9a hv9a => ?_
  refine arm64WpFuncM_step_preserveLow64 (v := v10) (by simp [senv0, kencB252Args, SymVal.eval, envGetList, envGet]) fun v10a hv10a => ?_
  refine arm64WpFuncM_step_preserveLow64 (v := v11) (by simp [senv0, kencB252Args, SymVal.eval, envGetList, envGet]) fun v11a hv11a => ?_
  refine arm64WpFuncM_step_preserveLow64 (v := v12) (by simp [senv0, kencB252Args, SymVal.eval, envGetList, envGet]) fun v12a hv12a => ?_
  -- Segment 2: ops 14..19
  let senv14 : List SymVal :=
    [ .val (.v128 v12a), .val (.v128 v11a), .val (.v128 v10a), .val (.v128 v9a), .val (.v128 v8a),
      .val (.int .w64 (ab 0 + 31984#64)),
      .ptr 99 32336, .val (.int .w64 3664#64), .ptr 99 31984, .val (.int .w64 3312#64),
      .val (.int .w64 352#64), .val (.int .w32 352#32), .ptr 99 28672, .ptr 99 28672 ] ++ senv0
  have hEnv14 :
      (.v128 v12a :: .v128 v11a :: .v128 v10a :: .v128 v9a :: .v128 v8a ::
       .int .w64 (ab 0 + 31984#64) ::
       ((([ .ptr 99 32336, .val (.int .w64 3664#64), .ptr 99 31984, .val (.int .w64 3312#64),
           .val (.int .w64 352#64), .val (.int .w32 352#32), .ptr 99 28672, .ptr 99 28672 ] : List SymVal) ++ senv0).map (SymVal.eval bases))) =
      senv14.map (SymVal.eval bases) := by
    simp [senv14, SymVal.eval]
  rw [hEnv14]
  have hSeg2 : ∃ e2, stepOpsRFast (fun _ => none) 99 [] ((blk255.ops.drop 14).take 6) senv14 [] = some (e2, []) ∧
      [4, 0, 2].map (symEnvGet e2) =
        [ .val (.int .w64 (ab 0 + 23152#64 + BitVec.ofNat 64 (352 * i))),
          .ptr 99 31984, .val (.int .w64 352#64) ] ∧
      e2 = [ .ptr 99 31984, .val (.int .w64 3312#64), .val (.int .w64 352#64), .val (.int .w32 352#32),
             .val (.int .w64 (ab 0 + 23152#64 + BitVec.ofNat 64 (352 * i))), .ptr 99 28672 ] ++ senv14 :=
    ⟨_, rfl, rfl, rfl⟩
  rcases hSeg2 with ⟨e2, hOps2, hCall2Args, rfl⟩
  refine arm64WpFuncM_of_pureOps (bases := bases) (rawIdx := 99) rfl hOps2 ?_
  refine Entails.trans (Q :=
    ptsTo (ab 0 + BitVec.ofNat 64 (23152 + 352 * i)) .full ctDst ∗
    ptsTo (ab 0 + 31984#64) .full ctI ∗
    (ptsTo (ab 0 + 32336#64) .full ctI ∗ F)) (by sep_perm) ?_
  refine arm64WpFuncM_step_memcpy (hCalls.memcpy_ok ctDst ctI)
    (by rw [envGetList_map_symVal, hCall2Args]; simp [SymVal.eval, bases, hDstI])
    (by rw [hDstLen]; decide) (by rw [hCtLen]; decide)
    (bv_add_bound_of_ab hAb (off := 23152 + 352 * i) (len := 352) (by omega))
    (bv_add_bound_of_ab hAb (off := 31984) (len := 352) (by omega)) ?_
  -- 5x preserveLow64 after memcpy 2
  refine arm64WpFuncM_step_preserveLow64 (v := v8a) (by simp [senv14, SymVal.eval, envGetList, envGet]) fun v8b hv8b => ?_
  refine arm64WpFuncM_step_preserveLow64 (v := v9a) (by simp [senv14, SymVal.eval, envGetList, envGet]) fun v9b hv9b => ?_
  refine arm64WpFuncM_step_preserveLow64 (v := v10a) (by simp [senv14, SymVal.eval, envGetList, envGet]) fun v10b hv10b => ?_
  refine arm64WpFuncM_step_preserveLow64 (v := v11a) (by simp [senv14, SymVal.eval, envGetList, envGet]) fun v11b hv11b => ?_
  refine arm64WpFuncM_step_preserveLow64 (v := v12a) (by simp [senv14, SymVal.eval, envGetList, envGet]) fun v12b hv12b => ?_
  -- Segment 3: ops 26..33 (pure!)
  let senv26 : List SymVal :=
    [ .val (.v128 v12b), .val (.v128 v11b), .val (.v128 v10b), .val (.v128 v9b), .val (.v128 v8b),
      .val (.int .w64 (ab 0 + BitVec.ofNat 64 (23152 + 352 * i))),
      .ptr 99 31984, .val (.int .w64 3312#64), .val (.int .w64 352#64), .val (.int .w32 352#32),
      .val (.int .w64 (ab 0 + 23152#64 + BitVec.ofNat 64 (352 * i))), .ptr 99 28672 ] ++ senv14
  have hEnv26 :
      (.v128 v12b :: .v128 v11b :: .v128 v10b :: .v128 v9b :: .v128 v8b ::
       .int .w64 (ab 0 + BitVec.ofNat 64 (23152 + 352 * i)) ::
       ((([ .ptr 99 31984, .val (.int .w64 3312#64), .val (.int .w64 352#64), .val (.int .w32 352#32),
           .val (.int .w64 (ab 0 + 23152#64 + BitVec.ofNat 64 (352 * i))), .ptr 99 28672 ] : List SymVal) ++ senv14).map (SymVal.eval bases))) =
      senv26.map (SymVal.eval bases) := by
    simp [senv26, SymVal.eval]
  rw [hEnv26]
  have hSeg3 : ∃ e3, stepOpsRFast (fun _ => none) 99 [] (blk255.ops.drop 26) senv26 [] = some (e3, []) ∧
      symEnvGet e3 0 = .val (.bool (!((BitVec.ofNat 64 (i + 1) - 4#64) == 0#64))) ∧
      [48, 47, 45, 44, 43, 42, 41, 40, 39, 12, 11, 9, 8, 10].map (symEnvGet e3) =
        (kencB251Args (ab 0) x29Val (i + 1) v8b v9b v11b v12b v10b).map SymVal.val ∧
      [48, 42].map (symEnvGet e3) =
        [ .val (.int .w64 (ab 0 + 10800#64)), .val (.int .w64 x29Val) ] :=
    ⟨_, rfl, rfl, rfl, rfl⟩
  rcases hSeg3 with ⟨e3, hOps3, hCv3, hTArgs3, hFArgs3⟩
  refine arm64WpFuncM_of_pureOps (bases := bases) (rawIdx := 99) rfl hOps3 ?_
  have hTerm255 : blk255.term =
      .condBr 0 251 [48, 47, 45, 44, 43, 42, 41, 40, 39, 12, 11, 9, 8, 10] 256 [48, 42] := by decide
  simp only [evalPromotedOps, hTerm255, evalPromotedTerm]
  have hCondEv : envGet (e3.map (SymVal.eval bases)) 0 = .bool (decide (i + 1 < 4)) := by
    have h := envGetList_map_symVal bases e3 [0]
    simp only [List.map_cons, List.map_nil] at h
    rw [hCv3] at h
    have h0 := congrArg (fun l => l.getD 0 (.bool false)) h
    simpa [envGetList, SymVal.eval, hCond] using h0
  rw [hCondEv]
  have hConsts' : KencSer11Consts v8b v9b v11b v12b v10b := by
    rcases hConsts with ⟨h8, h9, h11, h12, h10⟩
    exact ⟨by rw [hv8b, hv8a, h8], by rw [hv9b, hv9a, h9],
           by rw [hv11b, hv11a, h11], by rw [hv12b, hv12a, h12],
           by rw [hv10b, hv10a, h10]⟩
  refine Entails.trans (Q :=
    ptsTo (ab 0 + 32336#64) .full ctI ∗
    ptsTo (ab 0 + 31984#64) .full ctI ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (23152 + 352 * i)) .full ctI ∗ F) (by sep_perm) ?_
  have hN := hNext v8b v9b v11b v12b v10b hConsts'
  by_cases hlt : i + 1 < 4
  · simp only [hlt, decide_true, Val.asBool, ↓reduceIte] at hN ⊢
    rw [envGetList_map_symVal, hTArgs3]
    simpa [kencB251Args, SymVal.eval] using hN
  · simp only [hlt, decide_false, Val.asBool, Bool.false_eq_true, ↓reduceIte] at hN ⊢
    rw [envGetList_map_symVal, hFArgs3]
    simpa [SymVal.eval] using hN

/-! ### 9B. Inner Compress11 + Serialize11 Loop (`b253..b254 → b255`) -/

private theorem and8b_eq_of_trunc64 {vn vm : BitVec 128} {c : BitVec 64}
    (h : vm.truncate 64 = c) :
    ((vn &&& vm).truncate 64).zeroExtend 128 =
      ((vn &&& c.zeroExtend 128).truncate 64).zeroExtend 128 := by
  subst h; bv_solve

private theorem simdUshl4h_eq_of_trunc64 {vn vm : BitVec 128} {c : BitVec 64}
    (h : vm.truncate 64 = c) :
    Ntt768SimdBase.simdUshl4h vn vm = Ntt768SimdBase.simdUshl4h vn (c.zeroExtend 128) := by
  have hl : ∀ i : Fin 8, i.val < 4 → lane16 vm i = lane16 (c.zeroExtend 128) i := by
    intro ⟨k, hk⟩ hi; subst h; simp only at hi
    match k with
    | 0 | 1 | 2 | 3 => unfold lane16; bv_solve
    | _ + 4 => omega
  unfold Ntt768SimdBase.simdUshl4h
  congr 1; funext i
  split
  · rename_i hi; rw [hl i hi]
  · rfl

private theorem simdUshl2s_eq_of_trunc64 {vn vm : BitVec 128} {c : BitVec 64}
    (h : vm.truncate 64 = c) :
    MlKemV5SimdBridgesWave4.simdUshl2s vn vm =
      MlKemV5SimdBridgesWave4.simdUshl2s vn (c.zeroExtend 128) := by
  have hl : ∀ i : Fin 4, i.val < 2 → lane32 vm i = lane32 (c.zeroExtend 128) i := by
    intro ⟨k, hk⟩ hi; subst h; simp only at hi
    match k with
    | 0 | 1 => unfold lane32; bv_solve
    | _ + 2 => omega
  unfold MlKemV5SimdBridgesWave4.simdUshl2s
  congr 1; funext i
  split
  · rename_i hi; rw [hl i hi]
  · rfl

private theorem simdUshl8b_eq_of_trunc64 {vn vm : BitVec 128} {c : BitVec 64}
    (h : vm.truncate 64 = c) :
    MlKemV5SimdBridgesWave4.simdUshl8b vn vm =
      MlKemV5SimdBridgesWave4.simdUshl8b vn (c.zeroExtend 128) := by
  have hl : ∀ i : Fin 16, i.val < 8 → lane8 vm i = lane8 (c.zeroExtend 128) i := by
    intro ⟨k, hk⟩ hi; subst h; simp only at hi
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => unfold lane8; bv_solve
    | _ + 8 => omega
  unfold MlKemV5SimdBridgesWave4.simdUshl8b
  congr 1; funext i
  split
  · rename_i hi; rw [hl i hi]
  · rfl

private def ser11ShiftV8 (vn : BitVec 128) : BitVec 128 :=
  (vn &&& 0x0000ffffffffffff#128) ||| (((vn >>> 49) &&& 0x7fff#128) <<< 48)

private def ser11ShiftV11 (vn : BitVec 128) : BitVec 128 :=
  (vn &&& 0x00000000ffffffff#128) ||| (((vn >>> 34) &&& 0x3fffffff#128) <<< 32)

private def ser11ShiftV10 (vn : BitVec 128) : BitVec 128 :=
  ((vn >>> 10) &&& 0x003fffff#128) ||| (((vn >>> 39) &&& 0x01ffffff#128) <<< 32)

private def ser11ShiftV12 (vn : BitVec 128) : BitVec 128 :=
  (vn &&& 0xff000000ff0000ff#128) |||
  ((vn <<< 3) &&& 0x000000000000f800#128) |||
  ((vn <<< 6) &&& 0x0000000000c00000#128) |||
  ((vn <<< 1) &&& 0x000000fe00000000#128) |||
  ((vn <<< 4) &&& 0x0000f00000000000#128) |||
  ((vn <<< 7) &&& 0x0080000000000000#128)

private theorem simdUshl4h_v8 (vn : BitVec 128) :
    Ntt768SimdBase.simdUshl4h vn ((0xffff000000000000#64).zeroExtend 128) = ser11ShiftV8 vn := by
  unfold Ntt768SimdBase.simdUshl4h pack8x16 ser11ShiftV8
  dsimp only [lane16, simdUshlElem16]
  bv_solve

private theorem simdUshl2s_v11 (vn : BitVec 128) :
    MlKemV5SimdBridgesWave4.simdUshl2s vn ((0xfffffffe00000000#64).zeroExtend 128) = ser11ShiftV11 vn := by
  unfold MlKemV5SimdBridgesWave4.simdUshl2s pack4x32 ser11ShiftV11
  dsimp only [lane32, MlKemV5SimdBridgesWave4.simdUshlElem32]
  bv_solve

private theorem simdUshl2s_v10 (vn : BitVec 128) :
    MlKemV5SimdBridgesWave4.simdUshl2s vn ((0xfffffff9fffffff6#64).zeroExtend 128) = ser11ShiftV10 vn := by
  unfold MlKemV5SimdBridgesWave4.simdUshl2s pack4x32 ser11ShiftV10
  dsimp only [lane32, MlKemV5SimdBridgesWave4.simdUshlElem32]
  bv_solve

private theorem simdUshl8b_v12 (vn : BitVec 128) :
    MlKemV5SimdBridgesWave4.simdUshl8b vn ((0x0007040100060300#64).zeroExtend 128) = ser11ShiftV12 vn := by
  unfold MlKemV5SimdBridgesWave4.simdUshl8b pack16x8 ser11ShiftV12
  dsimp only [lane8, MlKemV5SimdBridgesWave4.simdUshlElem8]
  bv_solve

private inductive PackVal where
  | val (v : Val)
  | ptr (off : Nat)
  | low64 (c : BitVec 64) (orig : BitVec 128)

private def PackVal.eval (dstBase : BitVec 64) : PackVal → Val
  | .val v => v
  | .ptr off => .int .w64 (dstBase + BitVec.ofNat 64 off)
  | .low64 _ orig => .v128 orig

private def PackVal.Wf : PackVal → Prop
  | .low64 c orig => orig.truncate 64 = c
  | _ => True

private def PackEnvWf (env : List PackVal) : Prop :=
  ∀ p ∈ env, p.Wf

private def packEnvGet (env : List PackVal) (v : VarId) : PackVal :=
  env.getD v (.val (.int .w64 0#64))

private theorem packEnvGet_wf {env : List PackVal} (hWf : PackEnvWf env) (v : VarId) :
    (packEnvGet env v).Wf := by
  unfold packEnvGet
  rw [List.getD_eq_getElem?_getD]
  cases h : env[v]? with
  | none => trivial
  | some p => exact hWf p (List.mem_of_getElem? h)

private def packAsVal? : PackVal → Option Val
  | .val v => some v
  | .ptr _ => none
  | .low64 _ _ => none

private def isCtxFreePureOp : CorePureOp → Bool
  | .allocaAddr _ _ | .symAddr _ _ | .tlsBase => false
  | _ => true

private theorem evalCorePureOp_ctxFree {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {pop : CorePureOp} {vs : List Val} (h : isCtxFreePureOp pop = true) :
    evalCorePureOp symAddr ab tls pop vs = evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 pop vs := by
  cases pop <;> simp [isCtxFreePureOp, evalCorePureOp] at h ⊢

private def stepPackOp (op : Op) (env : List PackVal) (out : List (BitVec 8)) :
    Option (List PackVal × List (BitVec 8)) :=
  match op with
  | .pure pop args =>
      match pop, args with
      | .bin .add .w64, [a, b] =>
          match packEnvGet env a, packEnvGet env b with
          | .ptr off, .val (.int .w64 c) =>
              if off + c.toNat < 22 then some (.ptr (off + c.toNat) :: env, out) else none
          | .val v1, .val v2 =>
              some (.val (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.bin .add .w64) [v1, v2]) :: env, out)
          | _, _ => none
      | _, _ =>
          if isCtxFreePureOp pop then
            match args.mapM (fun a => packAsVal? (packEnvGet env a)) with
            | some vs =>
                some (.val (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 pop vs) :: env, out)
            | none => none
          else none
  | .isaRaw id args =>
      match id, args with
      | 0x0203, [a, b] =>
          match packEnvGet env a, packEnvGet env b with
          | .val (.v128 vn), .low64 c _ =>
              some (.val (.v128 (((vn &&& c.zeroExtend 128).truncate 64).zeroExtend 128)) :: env, out)
          | .val (.v128 vn), .val (.v128 vm) =>
              some (.val (.v128 (((vn &&& vm).truncate 64).zeroExtend 128)) :: env, out)
          | _, _ => none
      | 0x02a8, [a, b] =>
          match packEnvGet env a, packEnvGet env b with
          | .val (.v128 vn), .low64 c _ =>
              if c == 0xffff000000000000#64 then
                some (.val (.v128 (ser11ShiftV8 vn)) :: env, out)
              else none
          | _, _ => none
      | 0x02c8, [a, b] =>
          match packEnvGet env a, packEnvGet env b with
          | .val (.v128 vn), .low64 c _ =>
              if c == 0xfffffffe00000000#64 then
                some (.val (.v128 (ser11ShiftV11 vn)) :: env, out)
              else if c == 0xfffffff9fffffff6#64 then
                some (.val (.v128 (ser11ShiftV10 vn)) :: env, out)
              else none
          | _, _ => none
      | 0x0288, [a, b] =>
          match packEnvGet env a, packEnvGet env b with
          | .val (.v128 vn), .low64 c _ =>
              if c == 0x0007040100060300#64 then
                some (.val (.v128 (ser11ShiftV12 vn)) :: env, out)
              else none
          | _, _ => none
      | _, _ =>
          match args.mapM (fun a => packAsVal? (packEnvGet env a)) with
          | some vs =>
              match evalMlKemRaw id vs with
              | some [outV] => some (.val outV :: env, out)
              | _ => none
          | none => none
  | .store w av vv =>
      match packEnvGet env av, packEnvGet env vv with
      | .ptr off, .val v =>
          if off + w.bytes ≤ 22 then
            some (env, updateBytes out off (Val.encodeLE w v))
          else none
      | _, _ => none
  | _ => none

private def stepPackOps : List Op → List PackVal → List (BitVec 8) → Option (List PackVal × List (BitVec 8))
  | [], env, out => some (env, out)
  | op :: rest, env, out =>
      match stepPackOp op env out with
      | none => none
      | some (env', out') => stepPackOps rest env' out'

private theorem envGet_map_packVal (dstBase : BitVec 64) (env : List PackVal) (v : VarId) :
    envGet (env.map (PackVal.eval dstBase)) v = (packEnvGet env v).eval dstBase := by
  simp only [envGet, packEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases env[v]? <;> rfl

private theorem envGetList_of_packMapM {dstBase : BitVec 64} {env : List PackVal}
    {args : List VarId} {vs : List Val}
    (h : args.mapM (fun a => packAsVal? (packEnvGet env a)) = some vs) :
    envGetList (env.map (PackVal.eval dstBase)) args = vs := by
  induction args generalizing vs with
  | nil =>
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
      subst h; rfl
  | cons a tl ih =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      rcases h with ⟨v, hv, rest, hrest, hEq⟩
      injection hEq with hEq; subst hEq
      have hV : (packEnvGet env a).eval dstBase = v := by
        cases hp : packEnvGet env a <;> rw [hp] at hv <;> simp [packAsVal?] at hv
        subst hv; rfl
      simp only [envGetList, List.map_cons, envGet_map_packVal, hV]
      exact congrArg (v :: ·) (ih hrest)

private theorem packEnvWf_cons_val {env : List PackVal} (h : PackEnvWf env) (v : Val) :
    PackEnvWf (.val v :: env) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp'
  · trivial
  · exact h p hp'

private theorem packEnvWf_cons_ptr {env : List PackVal} (h : PackEnvWf env) (off : Nat) :
    PackEnvWf (.ptr off :: env) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp'
  · trivial
  · exact h p hp'

private theorem bufFuncMReaches_of_stepPackOp
    {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {dstBase : BitVec 64} {op : Op} {rest : List PromotedOp}
    {env env' : List PackVal} {out out' : List (BitVec 8)}
    {mPre : BufMem} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    {Q : α → BufMem → Prop}
    (hWf : PackEnvWf env) (hOutLen : out.length = 22)
    (hStep : stepPackOp op env out = some (env', out'))
    (hCont : PackEnvWf env' → out'.length = 22 →
      BufFuncMReaches (mPre ++ [.init dstBase .full out'])
        (evalPromotedOps symAddr ab tls rest (env'.map (PackVal.eval dstBase)) regs k)
        Q arm64BufRawSem) :
    BufFuncMReaches (mPre ++ [.init dstBase .full out])
      (evalPromotedOps symAddr ab tls (.orig op :: rest) (env.map (PackVal.eval dstBase)) regs k)
      Q arm64BufRawSem := by
  have hPureGen : ∀ pop args,
      (if isCtxFreePureOp pop then
        match args.mapM (fun a => packAsVal? (packEnvGet env a)) with
        | some vs =>
            some (.val (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 pop vs) :: env, out)
        | none => none
      else none) = some (env', out') →
      BufFuncMReaches (mPre ++ [.init dstBase .full out])
        (evalPromotedOps symAddr ab tls (.orig (.pure pop args) :: rest) (env.map (PackVal.eval dstBase)) regs k)
        Q arm64BufRawSem := by
    intro pop args hG
    split at hG
    · rename_i hCf
      cases hM : args.mapM (fun a => packAsVal? (packEnvGet env a)) with
      | none => simp only [hM] at hG; cases hG
      | some vs =>
          simp only [hM] at hG; cases hG
          refine buf_step_pure_val
            (v := evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 pop vs) ?_ ?_
          · rw [envGetList_of_packMapM hM, evalCorePureOp_ctxFree hCf]
          · exact hCont (packEnvWf_cons_val hWf _) hOutLen
    · cases hG
  have hRawGen : ∀ id args,
      (match args.mapM (fun a => packAsVal? (packEnvGet env a)) with
       | some vs =>
           match evalMlKemRaw id vs with
           | some [outV] => some (.val outV :: env, out)
           | _ => none
       | none => none) = some (env', out') →
      BufFuncMReaches (mPre ++ [.init dstBase .full out])
        (evalPromotedOps symAddr ab tls (.orig (.isaRaw id args) :: rest) (env.map (PackVal.eval dstBase)) regs k)
        Q arm64BufRawSem := by
    intro id args hG
    cases hM : args.mapM (fun a => packAsVal? (packEnvGet env a)) with
    | none => simp only [hM] at hG; cases hG
    | some vs =>
        simp only [hM] at hG
        cases hRaw : evalMlKemRaw id vs with
        | none => simp only [hRaw] at hG; cases hG
        | some outs =>
            simp only [hRaw] at hG
            cases outs with
            | nil => cases hG
            | cons outV restOut =>
                cases restOut with
                | nil =>
                    cases hG
                    exact buf_step_mlKemRaw_direct
                      (by rw [envGetList_of_packMapM hM]; exact hRaw)
                      (hCont (packEnvWf_cons_val hWf _) hOutLen)
                | cons _ _ => cases hG
  cases op with
  | pure pop args =>
      dsimp only [stepPackOp] at hStep
      split at hStep
      · rename_i a b
        cases hA : packEnvGet env a <;> cases hB : packEnvGet env b <;>
          simp only [hA, hB] at hStep
        · rename_i v1 v2
          cases hStep
          refine buf_step_pure_val
            (v := evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.bin .add .w64) [v1, v2]) ?_ ?_
          · simp only [envGetList, List.map_cons, List.map_nil, envGet_map_packVal,
              hA, hB, PackVal.eval, evalCorePureOp]
          · exact hCont (packEnvWf_cons_val hWf _) hOutLen
        · cases hStep
        · cases hStep
        · rename_i off v2
          cases v2 with
          | int w c =>
              cases w with
              | w64 =>
                  dsimp only at hStep
                  split at hStep
                  · cases hStep
                    refine buf_step_pure_val
                      (v := .int .w64 (dstBase + BitVec.ofNat 64 (off + c.toNat))) ?_ ?_
                    · simp only [envGetList, List.map_cons, List.map_nil, envGet_map_packVal,
                        hA, hB, PackVal.eval, evalCorePureOp, evalBinOp, argAt,
                        List.getD_cons_zero, List.getD_cons_succ, Val.asInt, dite_true]
                      congr 1
                      rw [BitVec.add_assoc]
                      congr 1
                      rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
                    · exact hCont (packEnvWf_cons_ptr hWf _) hOutLen
                  · cases hStep
              | w8 | w16 | w32 => cases hStep
          | v128 _ | bool _ => cases hStep
        · cases hStep
        · cases hStep
        · cases hStep
        · cases hStep
        · cases hStep
      · exact hPureGen pop args hStep
  | isaRaw id args =>
      dsimp only [stepPackOp] at hStep
      split at hStep
      · -- 0x0203
        rename_i a b
        cases hA : packEnvGet env a <;> cases hB : packEnvGet env b <;> simp only [hA, hB] at hStep
        · rename_i v1 v2
          cases v1 with
          | v128 vn =>
              cases v2 with
              | v128 vm =>
                  cases hStep
                  exact buf_step_mlKemRaw_direct
                    (by
                      simp only [envGetList, List.map_cons, List.map_nil, envGet_map_packVal, hA, hB, PackVal.eval]
                      rfl)
                    (hCont (packEnvWf_cons_val hWf _) hOutLen)
              | _ => cases hStep
          | _ => cases hStep
        · cases hStep
        · rename_i v1 c orig
          cases v1 with
          | v128 vn =>
              cases hStep
              have hTr : orig.truncate 64 = c := by
                have := packEnvGet_wf hWf b; rw [hB] at this; exact this
              exact buf_step_mlKemRaw_direct
                (by
                  simp only [envGetList, List.map_cons, List.map_nil, envGet_map_packVal, hA, hB, PackVal.eval]
                  rw [← and8b_eq_of_trunc64 (vn := vn) hTr]
                  rfl)
                (hCont (packEnvWf_cons_val hWf _) hOutLen)
          | _ => cases hStep
        · cases hStep
        · cases hStep
        · cases hStep
        · cases hStep
        · cases hStep
        · cases hStep
      · -- 0x02a8
        rename_i a b
        cases hA : packEnvGet env a <;> cases hB : packEnvGet env b <;> simp only [hA, hB] at hStep
        · cases hStep
        · cases hStep
        · rename_i v1 c orig
          cases v1 with
          | v128 vn =>
              dsimp only at hStep
              split at hStep
              · rename_i hC
                cases hStep
                have hCeq : c = 0xffff000000000000#64 := eq_of_beq hC
                subst hCeq
                have hTr : orig.truncate 64 = 0xffff000000000000#64 := by
                  have := packEnvGet_wf hWf b; rw [hB] at this; exact this
                exact buf_step_mlKemRaw_direct
                  (by
                    simp only [envGetList, List.map_cons, List.map_nil, envGet_map_packVal, hA, hB, PackVal.eval]
                    rw [← simdUshl4h_v8 vn, ← simdUshl4h_eq_of_trunc64 (vn := vn) hTr]
                    rfl)
                  (hCont (packEnvWf_cons_val hWf _) hOutLen)
              · cases hStep
          | _ => cases hStep
        · cases hStep
        · cases hStep
        · cases hStep
        · cases hStep
        · cases hStep
        · cases hStep
      · -- 0x02c8
        rename_i a b
        cases hA : packEnvGet env a <;> cases hB : packEnvGet env b <;> simp only [hA, hB] at hStep
        · cases hStep
        · cases hStep
        · rename_i v1 c orig
          cases v1 with
          | v128 vn =>
              dsimp only at hStep
              split at hStep
              · rename_i hC
                cases hStep
                have hCeq : c = 0xfffffffe00000000#64 := eq_of_beq hC
                subst hCeq
                have hTr : orig.truncate 64 = 0xfffffffe00000000#64 := by
                  have := packEnvGet_wf hWf b; rw [hB] at this; exact this
                exact buf_step_mlKemRaw_direct
                  (by
                    simp only [envGetList, List.map_cons, List.map_nil, envGet_map_packVal, hA, hB, PackVal.eval]
                    rw [← simdUshl2s_v11 vn, ← simdUshl2s_eq_of_trunc64 (vn := vn) hTr]
                    rfl)
                  (hCont (packEnvWf_cons_val hWf _) hOutLen)
              · split at hStep
                · rename_i hC
                  cases hStep
                  have hCeq : c = 0xfffffff9fffffff6#64 := eq_of_beq hC
                  subst hCeq
                  have hTr : orig.truncate 64 = 0xfffffff9fffffff6#64 := by
                    have := packEnvGet_wf hWf b; rw [hB] at this; exact this
                  exact buf_step_mlKemRaw_direct
                    (by
                      simp only [envGetList, List.map_cons, List.map_nil, envGet_map_packVal, hA, hB, PackVal.eval]
                      rw [← simdUshl2s_v10 vn, ← simdUshl2s_eq_of_trunc64 (vn := vn) hTr]
                      rfl)
                    (hCont (packEnvWf_cons_val hWf _) hOutLen)
                · cases hStep
          | _ => cases hStep
        · cases hStep
        · cases hStep
        · cases hStep
        · cases hStep
        · cases hStep
        · cases hStep
      · -- 0x0288
        rename_i a b
        cases hA : packEnvGet env a <;> cases hB : packEnvGet env b <;> simp only [hA, hB] at hStep
        · cases hStep
        · cases hStep
        · rename_i v1 c orig
          cases v1 with
          | v128 vn =>
              dsimp only at hStep
              split at hStep
              · rename_i hC
                cases hStep
                have hCeq : c = 0x0007040100060300#64 := eq_of_beq hC
                subst hCeq
                have hTr : orig.truncate 64 = 0x0007040100060300#64 := by
                  have := packEnvGet_wf hWf b; rw [hB] at this; exact this
                exact buf_step_mlKemRaw_direct
                  (by
                    simp only [envGetList, List.map_cons, List.map_nil, envGet_map_packVal, hA, hB, PackVal.eval]
                    rw [← simdUshl8b_v12 vn, ← simdUshl8b_eq_of_trunc64 (vn := vn) hTr]
                    rfl)
                  (hCont (packEnvWf_cons_val hWf _) hOutLen)
              · cases hStep
          | _ => cases hStep
        · cases hStep
        · cases hStep
        · cases hStep
        · cases hStep
        · cases hStep
        · cases hStep
      · exact hRawGen id args hStep
  | store w av vv =>
      dsimp only [stepPackOp] at hStep
      cases hA : packEnvGet env av with
      | val _ | low64 _ _ => simp only [hA] at hStep; cases hStep
      | ptr off =>
          simp only [hA] at hStep
          cases hV : packEnvGet env vv with
          | ptr _ | low64 _ _ => simp only [hV] at hStep; cases hStep
          | val v =>
              simp only [hV] at hStep
              split at hStep
              · rename_i hRng
                cases hStep
                have hWrite : (BufCell.init dstBase .full out).write (dstBase + BitVec.ofNat 64 off) w v =
                    some [.init dstBase .full (updateBytes out off (Val.encodeLE w v))] :=
                  BufCell.write_init_at dstBase out off w v (by omega) (by omega)
                have hAt : (mPre ++ [.init dstBase .full out])[mPre.length]? =
                    some (.init dstBase .full out) := by
                  simp
                have hRep : BufMem.replaceAt (mPre ++ [.init dstBase .full out]) mPre.length
                    [.init dstBase .full (updateBytes out off (Val.encodeLE w v))] =
                    mPre ++ [.init dstBase .full (updateBytes out off (Val.encodeLE w v))] := by
                  simp [BufMem.replaceAt]
                refine buf_step_store_at_eq mPre.length
                  (by simp only [envGet_map_packVal, hA, PackVal.eval, Val.as64])
                  (by simp only [envGet_map_packVal, hV, PackVal.eval])
                  hAt hWrite hRep ?_
                exact hCont hWf (by
                  simp only [updateBytes, List.length_append, List.length_take, List.length_drop,
                    Val.encodeLE_length]
                  omega)
              · cases hStep
  | _ => cases hStep

private theorem bufFuncMReaches_of_stepPackOps
    {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {dstBase : BitVec 64} {ops : List Op} {rest : List PromotedOp}
    {env env' : List PackVal} {out out' : List (BitVec 8)}
    {mPre : BufMem} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    {Q : α → BufMem → Prop}
    (hWf : PackEnvWf env) (hOutLen : out.length = 22)
    (hStep : stepPackOps ops env out = some (env', out'))
    (hCont : PackEnvWf env' → out'.length = 22 →
      BufFuncMReaches (mPre ++ [.init dstBase .full out'])
        (evalPromotedOps symAddr ab tls rest (env'.map (PackVal.eval dstBase)) regs k)
        Q arm64BufRawSem) :
    BufFuncMReaches (mPre ++ [.init dstBase .full out])
      (evalPromotedOps symAddr ab tls (ops.map .orig ++ rest) (env.map (PackVal.eval dstBase)) regs k)
      Q arm64BufRawSem := by
  induction ops generalizing env out with
  | nil =>
      simp only [stepPackOps, Option.some.injEq, Prod.mk.injEq] at hStep
      rcases hStep with ⟨rfl, rfl⟩
      exact hCont hWf hOutLen
  | cons op tl ih =>
      simp only [stepPackOps] at hStep
      cases hOp : stepPackOp op env out with
      | none => rw [hOp] at hStep; cases hStep
      | some p =>
          rcases p with ⟨env1, out1⟩
          rw [hOp] at hStep
          exact bufFuncMReaches_of_stepPackOp hWf hOutLen hOp fun hWf1 hLen1 => ih hWf1 hLen1 hStep

private def mkPackEnv50 (c0 c1 v8 v9 v11 v12 v10 : BitVec 128)
    (x8' x9' p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Val) (flagZ : Bool)
    (d : Nat → Val) : List PackVal :=
  [ .val (.v128 c1), .val (.v128 c0),
    .val (d 2), .val (d 3), .val (d 4), .val (d 5), .val (d 6), .val (d 7),
    .val (d 8), .val (d 9), .val (d 10), .val (d 11), .val (d 12), .val (d 13),
    .val (d 14), .val (d 15), .val (d 16), .val (d 17), .val (d 18), .val (d 19),
    .val (d 20), .val (d 21), .val (d 22), .val (d 23), .val (d 24), .val (d 25),
    .val (d 26), .val (d 27), .val (d 28), .val (d 29),
    .val x9', .val (d 31), .val (d 32), .val (d 33), .val (.bool flagZ),
    .val (d 35), .val (d 36), .val (d 37), .val (d 38), .val x8',
    .val (d 40), .ptr 0, .val (.v128 0#128), .val (.v128 0#128),
    .val (d 44), .val (d 45), .val (d 46), .val (d 47), .val (d 48), .val (d 49),
    .low64 0xfffffff9fffffff6#64 v10,
    .val (.v128 (dup4x32 10321340#32)), .val (.v128 (dup4x32 1664#32)),
    .val (.v128 (dup4x32 0x07fff800#32)), .val (.v128 (dup8x16 3329#16)),
    .low64 0x0007040100060300#64 v12,
    .low64 0xfffffffe00000000#64 v11,
    .low64 0x0000ffff0000ffff#64 v9,
    .low64 0xffff000000000000#64 v8,
    .val p11, .val p10, .val p9, .val p8, .val p7, .val p6, .val p5, .val p4, .val p3, .val p2,
    .val (d 69), .val (d 70) ]

private def b253Term254Vars : List VarId :=
  [11, 7, 78, 69, 27, 23, 107, 106, 105, 104, 103, 102, 101, 39, 100, 40, 4, 24, 99, 98, 1, 6,
   97, 96, 95, 94, 0, 93, 92, 91, 90, 2, 89, 81, 5, 73, 3, 36, 32, 31, 19, 29, 30, 80, 15]

private def b254TrueVars : List VarId :=
  [153, 152, 149, 148, 147, 146, 145, 144, 143, 141, 137, 136, 133, 132, 131, 130, 128, 127, 126, 125, 123]

private def b254FalseVars : List VarId :=
  [149, 148, 147, 146, 145, 144, 143, 141, 137, 136, 133, 132, 131, 130, 123]

private def hwSer11Uzp1_8b (vn vm : BitVec 128) : BitVec 128 :=
  pack16x8 fun i =>
    if h : i.val < 4 then lane8 vn ⟨2 * i.val, by omega⟩
    else if h2 : i.val < 8 then lane8 vm ⟨2 * (i.val - 4), by omega⟩
    else 0#8

private theorem lane32_hwSer11Uzp1_8b_0 (vn vm : BitVec 128) :
    lane32 (hwSer11Uzp1_8b vn vm) 0 = lane32 (hwSer11Uzp1_8b vn 0#128) 0 := by
  unfold hwSer11Uzp1_8b lane32 pack16x8 lane8
  bv_solve

private def hwSer11Half (c : BitVec 128) : List (BitVec 8) :=
  let c1l : BitVec 64 := (lane16 c 1).zeroExtend 64
  let c2l : BitVec 64 := (lane16 c 2).zeroExtend 64
  let c4l : BitVec 64 := (lane16 c 4).zeroExtend 64
  let c5l : BitVec 64 := (lane16 c 5).zeroExtend 64
  let c6l : BitVec 64 := (lane16 c 6).zeroExtend 64
  let c7l : BitVec 64 := (lane16 c 7).zeroExtend 64
  let v9c : BitVec 128 := (0x0000ffff0000ffff#64).zeroExtend 128
  let a10 : BitVec 128 := pack4x32 fun i => if i.val < 2 then c2l.truncate 32 else 0#32
  let a1  : BitVec 128 := simdExt16b c c 8
  let a12 : BitVec 128 := ((simdZip1_8h a1 a1).truncate 64).zeroExtend 128
  let a32 : BitVec 128 := ((a10 &&& v9c).truncate 64).zeroExtend 128
  let a37 : BitVec 128 := Ntt768SimdBase.simdIns8 0#128 1 (c1l.truncate 8)
  let a38 : BitVec 128 := Ntt768SimdBase.simdIns16 a12 0 (lane16 c 3)
  let b2  : BitVec 128 := Ntt768SimdBase.simdIns16 a10 2 (lane16 c 3)
  let b3  : BitVec 128 := ser11ShiftV11 a32
  let b9x : BitVec 64  := ((c1l.truncate 32 >>> 5) &&& 63#32).zeroExtend 64
  let b12 : BitVec 128 := bvInsertBits 0 16 0#128 c
  let b26 : BitVec 128 := Ntt768SimdBase.simdIns8 b3 1 (lane8 b3 4)
  let b27 : BitVec 128 := ser11ShiftV8 a38
  let b29 : BitVec 128 := ((b2 &&& v9c).truncate 64).zeroExtend 128
  let b39 : BitVec 128 := Ntt768SimdBase.simdIns8 b12 2 (b9x.truncate 8)
  let b40 : BitVec 128 := hwSer11Uzp1_8b b27 0#128
  let b43 : BitVec 128 := ((simdZip1_8h a37 b26).truncate 64).zeroExtend 128
  let b44 : BitVec 128 := ser11ShiftV10 b29
  let b57 : BitVec 128 := Ntt768SimdBase.simdIns8 b44 1 (lane8 b44 4)
  let b66 : BitVec 128 := pack4x32 fun i => if i.val = 0 then lane32 b43 0 else if i.val = 1 then lane32 b40 0 else 0#32
  let b82 : BitVec 64  := (c4l.truncate 32 >>> 4).zeroExtend 64
  let b83 : BitVec 128 := bvInsertBits 32 16 b39 b57
  let b92 : BitVec 128 := ser11ShiftV12 b66
  let b99 : BitVec 128 := Ntt768SimdBase.simdIns8 b83 6 (b82.truncate 8)
  let w0  : BitVec 64  := (((b92 ||| b99).truncate 64).zeroExtend 128).truncate 64
  let b8  : BitVec 8   := ((bvInsertBits 0 2 (((c6l.truncate 32 <<< 2).zeroExtend 64).truncate 32) (c5l.truncate 32 >>> 9)).zeroExtend 64).truncate 8
  let b9  : BitVec 8   := ((((c7l.truncate 32 <<< 5).zeroExtend 64).truncate 32 ||| (c6l.truncate 32 >>> 6)).zeroExtend 64).truncate 8
  let b10 : BitVec 8   := ((c7l.truncate 32 >>> 3).zeroExtend 64).truncate 8
  Val.encodeLE .w64 (.int .w64 w0) ++ [b8, b9, b10]

private theorem fin16_cases {P : Fin 16 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7)
    (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11)
    (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15) (k : Fin 16) : P k := by
  rcases k with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n, hk⟩
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · omega

private theorem bv_getLsbD_of_ge {w : Nat} (x : BitVec w) {i : Nat} (hi : w ≤ i) :
    x.getLsbD i = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hi))

private theorem ite_of_true {α : Sort _} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]

private theorem ite_of_false {α : Sort _} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := by simp [h]

private theorem getLsbD_pack16x8 (f : Fin 16 → BitVec 8) (i : Nat) (hi : i < 128) :
    (pack16x8 f).getLsbD i = (f ⟨i / 8, by omega⟩).getLsbD (i % 8) := by
  have hAll : ∀ k : Nat, (hk : k < 16) → ∀ j, j / 8 = k → j < 128 →
      (pack16x8 f).getLsbD j = (f ⟨k, hk⟩).getLsbD (j % 8) := by
    intro k hk j hq hj
    have hK : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
        k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
    rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      unfold pack16x8
      simp only [BitVec.getLsbD_append]
      repeat first | (rw [ite_of_true (by omega)]) | (rw [ite_of_false (by omega)])
      apply congrArg (BitVec.getLsbD _); omega)
  exact hAll (i / 8) (by omega) i rfl hi

private theorem getLsbD_pack8x16 (f : Fin 8 → BitVec 16) (i : Nat) (hi : i < 128) :
    (pack8x16 f).getLsbD i = (f ⟨i / 16, by omega⟩).getLsbD (i % 16) := by
  have hAll : ∀ k : Nat, (hk : k < 8) → ∀ j, j / 16 = k → j < 128 →
      (pack8x16 f).getLsbD j = (f ⟨k, hk⟩).getLsbD (j % 16) := by
    intro k hk j hq hj
    have hK : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      unfold pack8x16
      simp only [BitVec.getLsbD_append]
      repeat first | (rw [ite_of_true (by omega)]) | (rw [ite_of_false (by omega)])
      apply congrArg (BitVec.getLsbD _); omega)
  exact hAll (i / 16) (by omega) i rfl hi

private theorem lane8_or (a b : BitVec 128) (k : Fin 16) :
    lane8 (a ||| b) k = lane8 a k ||| lane8 b k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lane8, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, hi, decide_true, Bool.true_and]

private theorem lane8_pack16x8 (f : Fin 16 → BitVec 8) (k : Fin 16) :
    lane8 (pack16x8 f) k = f k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lane8, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    getLsbD_pack16x8 f (8 * k.val + i) (by omega)]
  have hq : (8 * k.val + i) / 8 = k.val := by omega
  have hr : (8 * k.val + i) % 8 = i := by omega
  rw [show (⟨(8 * k.val + i) / 8, by omega⟩ : Fin 16) = k from Fin.ext hq, hr]

private theorem lane16_pack8x16 (f : Fin 8 → BitVec 16) (k : Fin 8) :
    lane16 (pack8x16 f) k = f k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lane16, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    getLsbD_pack8x16 f (16 * k.val + i) (by omega)]
  have hq : (16 * k.val + i) / 16 = k.val := by omega
  have hr : (16 * k.val + i) % 16 = i := by omega
  rw [show (⟨(16 * k.val + i) / 16, by omega⟩ : Fin 8) = k from Fin.ext hq, hr]

private theorem lane8_simdIns8 (x : BitVec 128) (idx : Nat) (v : BitVec 8) (k : Fin 16) :
    lane8 (Ntt768SimdBase.simdIns8 x idx v) k = if k.val = idx then v else lane8 x k :=
  lane8_pack16x8 _ k

private theorem lane16_simdIns16 (x : BitVec 128) (idx : Nat) (v : BitVec 16) (k : Fin 8) :
    lane16 (Ntt768SimdBase.simdIns16 x idx v) k = if k.val = idx then v else lane16 x k :=
  lane16_pack8x16 _ k

private theorem lane8_hwSer11Uzp1_8b_lt4 (x y : BitVec 128) (k : Fin 16) (hk : k.val < 4) :
    lane8 (hwSer11Uzp1_8b x y) k = lane8 x ⟨2 * k.val, by omega⟩ := by
  unfold hwSer11Uzp1_8b
  rw [lane8_pack16x8]
  simp only [hk, ↓reduceDIte]

private theorem lane8_lane16_lo (x : BitVec 128) (k : Fin 8) :
    lane8 x ⟨2 * k.val, by omega⟩ = (lane16 x k).truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lane8, lane16, BitVec.truncate, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, show i < 16 by omega]
  apply congrArg (BitVec.getLsbD x); omega

private theorem lane8_lane16_hi (x : BitVec 128) (k : Fin 8) :
    lane8 x ⟨2 * k.val + 1, by omega⟩ = (lane16 x k >>> 8).truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lane8, lane16, BitVec.truncate, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    show 8 + i < 16 by omega]
  apply congrArg (BitVec.getLsbD x); omega

private theorem lane8_zero (k : Fin 16) : lane8 0#128 k = 0#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lane8, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_zero]

private theorem lane16_trunc64_zext128 (x : BitVec 128) (k : Fin 8) (hk : k.val < 4) :
    lane16 ((x.truncate 64).zeroExtend 128) k = lane16 x k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lane16, BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    show 16 * k.val + i < 64 by omega, show 16 * k.val + i < 128 by omega]

private theorem lane16_simdZip1_8h_0 (x y : BitVec 128) :
    lane16 (simdZip1_8h x y) 0 = lane16 x 0 := lane16_pack8x16 _ 0

private theorem lane16_simdZip1_8h_1 (x y : BitVec 128) :
    lane16 (simdZip1_8h x y) 1 = lane16 y 0 := lane16_pack8x16 _ 1

private theorem lane16_simdZip1_8h_2 (x y : BitVec 128) :
    lane16 (simdZip1_8h x y) 2 = lane16 x 1 := lane16_pack8x16 _ 2

private theorem lane16_simdZip1_8h_3 (x y : BitVec 128) :
    lane16 (simdZip1_8h x y) 3 = lane16 y 1 := lane16_pack8x16 _ 3

private theorem leBytes64_truncate64_eq_lane8 (w : BitVec 128) :
    leBytes64 (((w.truncate 64).zeroExtend 128).truncate 64) =
      [lane8 w 0, lane8 w 1, lane8 w 2, lane8 w 3,
       lane8 w 4, lane8 w 5, lane8 w 6, lane8 w 7] := by
  have hElem : ∀ k : Fin 8,
      ((((w.truncate 64).zeroExtend 128).truncate 64).extractLsb' (8 * k.val) 8) =
        lane8 w ⟨k.val, by omega⟩ := by
    intro k
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lane8, BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      show 8 * k.val + i < 64 by omega, show 8 * k.val + i < 128 by omega]
  unfold leBytes64
  simp only [List.cons.injEq, and_true]
  exact ⟨hElem 0, hElem 1, hElem 2, hElem 3, hElem 4, hElem 5, hElem 6, hElem 7⟩

private theorem lane8_pack4x32_lane32_01 (a b : BitVec 128) (k : Fin 16) (hk : k.val < 8) :
    lane8 (pack4x32 fun i => if i.val = 0 then lane32 a 0 else if i.val = 1 then lane32 b 0 else 0#32)
      k =
    if k.val < 4 then lane8 a k else lane8 b ⟨k.val - 4, by omega⟩ := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lane8, pack4x32, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    BitVec.getLsbD_append]
  by_cases h4 : k.val < 4
  · repeat rw [ite_of_true (by omega)]
    simp only [Fin.val_zero, lane32, BitVec.getLsbD_extractLsb', hi,
      show 8 * k.val + i < 32 by omega, decide_true, Bool.true_and, Nat.mul_zero, Nat.zero_add]
  · repeat first | (rw [ite_of_true (by omega)]) | (rw [ite_of_false (by omega)])
    simp only [lane32, BitVec.getLsbD_extractLsb', hi,
      show 8 * k.val + i - 32 < 32 by omega, decide_true, Bool.true_and,
      Fin.val_zero, Nat.mul_zero, Nat.zero_add]
    apply congrArg (BitVec.getLsbD b); omega

private theorem lane16_pack4x32_dup2 (x : BitVec 16) :
    lane16 (pack4x32 fun i => if i.val < 2 then (x.zeroExtend 64).truncate 32 else 0#32) 0 = x ∧
    lane16 (pack4x32 fun i => if i.val < 2 then (x.zeroExtend 64).truncate 32 else 0#32) 2 = x := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lane16, pack4x32, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      Fin.val_zero, Nat.mul_zero, Nat.zero_add, BitVec.getLsbD_append]
    repeat rw [ite_of_true (by omega)]
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      show i < 32 by omega, show i < 64 by omega, decide_true, Bool.true_and]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lane16, pack4x32, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      Fin.val_two, BitVec.getLsbD_append]
    repeat first | (rw [ite_of_true (by omega)]) | (rw [ite_of_false (by omega)])
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      show 16 * 2 + i - 32 = i by omega, show i < 32 by omega, show i < 64 by omega,
      decide_true, Bool.true_and]

private theorem lane8_ser11ShiftV12 (x : BitVec 128) :
    lane8 (ser11ShiftV12 x) 0 = lane8 x 0 ∧
    lane8 (ser11ShiftV12 x) 1 = lane8 x 1 <<< 3 ∧
    lane8 (ser11ShiftV12 x) 2 = lane8 x 2 <<< 6 ∧
    lane8 (ser11ShiftV12 x) 3 = lane8 x 3 ∧
    lane8 (ser11ShiftV12 x) 4 = lane8 x 4 <<< 1 ∧
    lane8 (ser11ShiftV12 x) 5 = lane8 x 5 <<< 4 ∧
    lane8 (ser11ShiftV12 x) 6 = lane8 x 6 <<< 7 ∧
    lane8 (ser11ShiftV12 x) 7 = lane8 x 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [ser11ShiftV12, lane8])

private theorem lane8_ser11ShiftV8 (x : BitVec 128) :
    lane8 (ser11ShiftV8 x) 0 = lane8 x 0 ∧
    lane8 (ser11ShiftV8 x) 2 = lane8 x 2 ∧
    lane8 (ser11ShiftV8 x) 4 = lane8 x 4 ∧
    lane8 (ser11ShiftV8 x) 6 = (lane16 x 3 >>> 1).truncate 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [ser11ShiftV8, lane8, lane16, BitVec.truncate])

private theorem lane8_ser11ShiftV11_mask (b : BitVec 128) :
    let m := ((b &&& (0x0000ffff0000ffff#64).zeroExtend 128).truncate 64).zeroExtend 128
    lane8 (ser11ShiftV11 m) 0 = (lane16 b 0).truncate 8 ∧
    lane8 (ser11ShiftV11 m) 4 = (lane16 b 2 >>> 2).truncate 8 := by
  dsimp only []
  constructor <;> (
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [ser11ShiftV11, lane8, lane16, BitVec.truncate, BitVec.zeroExtend])

private theorem lane8_ser11ShiftV10_mask (b : BitVec 128) :
    let m := ((b &&& (0x0000ffff0000ffff#64).zeroExtend 128).truncate 64).zeroExtend 128
    lane8 (ser11ShiftV10 m) 0 = (lane16 b 0 >>> 10).truncate 8 ∧
    lane8 (ser11ShiftV10 m) 4 = (lane16 b 2 >>> 7).truncate 8 := by
  dsimp only []
  constructor <;> (
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [ser11ShiftV10, lane8, lane16, BitVec.truncate, BitVec.zeroExtend])

private theorem lane8_bvInsertBits_0_16 (c : BitVec 128) :
    lane8 (bvInsertBits 0 16 0#128 c) 0 = (lane16 c 0).truncate 8 ∧
    lane8 (bvInsertBits 0 16 0#128 c) 1 = (lane16 c 0 >>> 8).truncate 8 ∧
    lane8 (bvInsertBits 0 16 0#128 c) 3 = 0#8 ∧
    lane8 (bvInsertBits 0 16 0#128 c) 7 = 0#8 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lane8, lane16, BitVec.truncate, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
      hi, decide_true, Bool.true_and, Fin.val_zero, Nat.mul_zero, Nat.zero_add,
      bvInsertBits_getLsbD 0 16 0#128 c (show i < 128 by omega),
      Nat.zero_le, show i < 16 by omega, and_self, ↓reduceIte, Nat.sub_zero]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lane8, lane16, BitVec.truncate, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and, Fin.val_one, Fin.val_zero,
      Nat.mul_one, Nat.mul_zero, Nat.zero_add,
      bvInsertBits_getLsbD 0 16 0#128 c (show 8 + i < 128 by omega),
      Nat.zero_le, show 8 + i < 16 by omega, and_self, ↓reduceIte, Nat.sub_zero]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lane8, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero, hi, decide_true, Bool.true_and,
      show (3 : Fin 16).val = 3 from rfl,
      bvInsertBits_getLsbD 0 16 0#128 c (show 8 * 3 + i < 128 by omega),
      ite_of_false (show ¬ (0 ≤ 8 * 3 + i ∧ 8 * 3 + i < 0 + 16) by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lane8, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero, hi, decide_true, Bool.true_and,
      show (7 : Fin 16).val = 7 from rfl,
      bvInsertBits_getLsbD 0 16 0#128 c (show 8 * 7 + i < 128 by omega),
      ite_of_false (show ¬ (0 ≤ 8 * 7 + i ∧ 8 * 7 + i < 0 + 16) by omega)]

private theorem lane8_bvInsertBits_32_16 (a b : BitVec 128) :
    lane8 (bvInsertBits 32 16 a b) 0 = lane8 a 0 ∧
    lane8 (bvInsertBits 32 16 a b) 1 = lane8 a 1 ∧
    lane8 (bvInsertBits 32 16 a b) 2 = lane8 a 2 ∧
    lane8 (bvInsertBits 32 16 a b) 3 = lane8 a 3 ∧
    lane8 (bvInsertBits 32 16 a b) 4 = lane8 b 0 ∧
    lane8 (bvInsertBits 32 16 a b) 5 = lane8 b 1 ∧
    lane8 (bvInsertBits 32 16 a b) 7 = lane8 a 7 := by
  have hOut : ∀ k : Fin 16, (k.val < 4 ∨ 6 ≤ k.val) → lane8 (bvInsertBits 32 16 a b) k = lane8 a k := by
    intro k hk
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lane8, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      bvInsertBits_getLsbD 32 16 a b (show 8 * k.val + i < 128 by omega),
      ite_of_false (show ¬ (32 ≤ 8 * k.val + i ∧ 8 * k.val + i < 32 + 16) by omega)]
  have hIn : ∀ k : Fin 16, (hk : 4 ≤ k.val ∧ k.val < 6) →
      lane8 (bvInsertBits 32 16 a b) k = lane8 b ⟨k.val - 4, by omega⟩ := by
    intro k hk
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lane8, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      bvInsertBits_getLsbD 32 16 a b (show 8 * k.val + i < 128 by omega),
      ite_of_true (show 32 ≤ 8 * k.val + i ∧ 8 * k.val + i < 32 + 16 by omega)]
    apply congrArg (BitVec.getLsbD b); omega
  exact ⟨hOut 0 (by decide), hOut 1 (by decide), hOut 2 (by decide), hOut 3 (by decide),
    hIn 4 (by decide), hIn 5 (by decide), hOut 7 (by decide)⟩

private theorem ser11_ext16b_8_lane16_0 (x : BitVec 128) :
    lane16 (simdExt16b x x 8) 0 = lane16 x 4 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [lane16, simdExt16b, lane8, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    Fin.val_zero, Nat.mul_zero, Nat.zero_add, getLsbD_pack16x8 _ i (by omega : i < 128)]
  have h16 : i / 8 + 8 < 16 := by omega
  have hMod : i % 8 < 8 := Nat.mod_lt i (by omega)
  simp only [h16, ↓reduceDIte, BitVec.getLsbD_extractLsb', hMod, decide_true, Bool.true_and]
  congr 1; omega

private theorem ser11_ext16b_8_lane16_1 (x : BitVec 128) :
    lane16 (simdExt16b x x 8) 1 = lane16 x 5 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [lane16, simdExt16b, lane8, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    Fin.val_one, Nat.mul_one, getLsbD_pack16x8 _ (16 + i) (by omega : 16 + i < 128)]
  have h16 : (16 + i) / 8 + 8 < 16 := by omega
  have hMod : (16 + i) % 8 < 8 := Nat.mod_lt _ (by omega)
  simp only [h16, ↓reduceDIte, BitVec.getLsbD_extractLsb', hMod, decide_true, Bool.true_and]
  congr 1; omega

private theorem hwSer11Half_eq (c : BitVec 128) :
    hwSer11Half (c &&& dup8x16 0x07ff#16) = neonSerialize11Half c := by
  let cm := c &&& dup8x16 0x07ff#16
  have hl : ∀ j : Fin 8, lane16 cm j = lane16 c j &&& 0x07ff#16 := fun j => by
    simp only [cm, lane16_and, lane16_dup8x16]
  unfold hwSer11Half neonSerialize11Half
  dsimp only []
  rw [encodeLE_w64_eq_leBytes64, leBytes64_truncate64_eq_lane8]
  simp only [List.cons_append, List.nil_append, lane8_or]
  have hS12 := lane8_ser11ShiftV12
  have hS8 := lane8_ser11ShiftV8
  have hS11 := lane8_ser11ShiftV11_mask
  have hS10 := lane8_ser11ShiftV10_mask
  have hIns0 := lane8_bvInsertBits_0_16 cm
  have hIns32 := lane8_bvInsertBits_32_16
  have hDup2 := lane16_pack4x32_dup2 (lane16 cm 2)
  have hZ0 := lane16_simdZip1_8h_0; have hZ1 := lane16_simdZip1_8h_1
  have hZ2 := lane16_simdZip1_8h_2; have hZ3 := lane16_simdZip1_8h_3
  have hExt0 := ser11_ext16b_8_lane16_0 cm; have hExt1 := ser11_ext16b_8_lane16_1 cm
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(hS12 _).1, lane8_pack4x32_lane32_01 _ _ 0 (by decide), lane8_simdIns8, (hIns32 _ _).1, lane8_simdIns8, hIns0.1]
    simp only [Fin.val_zero, show (0 : Nat) < 4 by omega, ↓reduceIte,
      show ¬ ((0 : Nat) = 6) by omega, show ¬ ((0 : Nat) = 2) by omega]
    rw [show (0 : Fin 16) = ⟨2 * (0 : Fin 8).val, by omega⟩ from rfl, lane8_lane16_lo,
      lane16_trunc64_zext128 _ 0 (by omega), hZ0, ← lane8_lane16_lo, lane8_simdIns8]
    simp only [Fin.val_zero, Nat.mul_zero, show ¬ ((0 : Nat) = 1) by omega, ↓reduceIte, lane8_zero, BitVec.zero_or, hl 0]
  · rw [(hS12 _).2.1, lane8_pack4x32_lane32_01 _ _ 1 (by decide), lane8_simdIns8, (hIns32 _ _).2.1, lane8_simdIns8, hIns0.2.1]
    simp only [Fin.val_one, show (1 : Nat) < 4 by omega, ↓reduceIte,
      show ¬ ((1 : Nat) = 6) by omega, show ¬ ((1 : Nat) = 2) by omega]
    rw [show (1 : Fin 16) = ⟨2 * (0 : Fin 8).val + 1, by omega⟩ from rfl, lane8_lane16_hi,
      lane16_trunc64_zext128 _ 0 (by omega), hZ0, ← lane8_lane16_hi, lane8_simdIns8]
    simp only [Fin.val_zero, Nat.mul_zero, Nat.zero_add, ↓reduceIte, hl 0]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [BitVec.truncate, BitVec.zeroExtend]
  · rw [(hS12 _).2.2.1, lane8_pack4x32_lane32_01 _ _ 2 (by decide), lane8_simdIns8, (hIns32 _ _).2.2.1, lane8_simdIns8]
    simp only [Fin.val_two, show (2 : Nat) < 4 by omega, ↓reduceIte, show ¬ ((2 : Nat) = 6) by omega]
    rw [show (2 : Fin 16) = ⟨2 * (1 : Fin 8).val, by omega⟩ from rfl, lane8_lane16_lo,
      lane16_trunc64_zext128 _ 1 (by omega), hZ1, ← lane8_lane16_lo, lane8_simdIns8]
    simp only [Fin.val_zero, Nat.mul_zero, show ¬ ((0 : Nat) = 1) by omega, ↓reduceIte]
    rw [show (⟨0, by omega⟩ : Fin 16) = 0 from rfl, (hS11 _).1, hDup2.1, hl 1, hl 2]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [BitVec.truncate, BitVec.zeroExtend]
  · rw [(hS12 _).2.2.2.1, lane8_pack4x32_lane32_01 _ _ 3 (by decide), lane8_simdIns8, (hIns32 _ _).2.2.2.1, lane8_simdIns8, hIns0.2.2.1]
    simp only [show (3 : Fin 16).val = 3 from rfl, show (3 : Nat) < 4 by omega, ↓reduceIte,
      show ¬ ((3 : Nat) = 6) by omega, show ¬ ((3 : Nat) = 2) by omega]
    rw [show (3 : Fin 16) = ⟨2 * (1 : Fin 8).val + 1, by omega⟩ from rfl, lane8_lane16_hi,
      lane16_trunc64_zext128 _ 1 (by omega), hZ1, ← lane8_lane16_hi, lane8_simdIns8]
    simp only [Fin.val_zero, Nat.mul_zero, Nat.zero_add, ↓reduceIte]
    rw [(hS11 _).2, hDup2.2, BitVec.or_zero, hl 2]
  · rw [(hS12 _).2.2.2.2.1, lane8_pack4x32_lane32_01 _ _ 4 (by decide), lane8_simdIns8, (hIns32 _ _).2.2.2.2.1, lane8_simdIns8]
    simp only [show (4 : Fin 16).val = 4 from rfl, show ¬ ((4 : Nat) < 4) by omega, ↓reduceIte,
      show ¬ ((4 : Nat) = 6) by omega]
    rw [show (⟨4 - 4, by omega⟩ : Fin 16) = 0 from rfl,
      lane8_hwSer11Uzp1_8b_lt4 _ _ 0 (by omega),
      show (⟨2 * (0 : Fin 16).val, by omega⟩ : Fin 16) = 0 from rfl, (hS8 _).1,
      show (0 : Fin 16) = ⟨2 * (0 : Fin 8).val, by omega⟩ from rfl, lane8_lane16_lo, lane16_simdIns16]
    simp only [Fin.val_zero, show ¬ ((0 : Nat) = 1) by omega, ↓reduceIte]
    rw [show (⟨2 * 0, by omega⟩ : Fin 16) = 0 from rfl, (hS10 _).1, lane16_simdIns16]
    simp only [Fin.val_zero, show ¬ ((0 : Nat) = 2) by omega, ↓reduceIte]
    rw [hDup2.1, hl 2, hl 3]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [BitVec.truncate]
  · rw [(hS12 _).2.2.2.2.2.1, lane8_pack4x32_lane32_01 _ _ 5 (by decide), lane8_simdIns8, (hIns32 _ _).2.2.2.2.2.1, lane8_simdIns8]
    simp only [show (5 : Fin 16).val = 5 from rfl, show ¬ ((5 : Nat) < 4) by omega, ↓reduceIte,
      show ¬ ((5 : Nat) = 6) by omega]
    rw [show (⟨5 - 4, by omega⟩ : Fin 16) = 1 from rfl,
      lane8_hwSer11Uzp1_8b_lt4 _ _ 1 (by omega),
      show (⟨2 * (1 : Fin 16).val, by omega⟩ : Fin 16) = 2 from rfl, (hS8 _).2.1,
      show (2 : Fin 16) = ⟨2 * (1 : Fin 8).val, by omega⟩ from rfl, lane8_lane16_lo, lane16_simdIns16]
    simp only [Fin.val_one, ↓reduceIte]
    rw [(hS10 _).2, lane16_simdIns16]
    simp only [Fin.val_two, show ¬ ((1 : Nat) = 0) by omega, ↓reduceIte]
    rw [lane16_trunc64_zext128 _ 1 (by omega), hZ1, hExt0, hl 3, hl 4]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [BitVec.truncate]
  · rw [(hS12 _).2.2.2.2.2.2.1, lane8_pack4x32_lane32_01 _ _ 6 (by decide), lane8_simdIns8]
    simp only [show (6 : Fin 16).val = 6 from rfl, show ¬ ((6 : Nat) < 4) by omega, ↓reduceIte]
    rw [show (⟨6 - 4, by omega⟩ : Fin 16) = 2 from rfl,
      lane8_hwSer11Uzp1_8b_lt4 _ _ 2 (by omega),
      show (⟨2 * (2 : Fin 16).val, by omega⟩ : Fin 16) = 4 from rfl, (hS8 _).2.2.1,
      show (4 : Fin 16) = ⟨2 * (2 : Fin 8).val, by omega⟩ from rfl, lane8_lane16_lo, lane16_simdIns16]
    simp only [Fin.val_two, show ¬ ((2 : Nat) = 0) by omega, ↓reduceIte]
    rw [lane16_trunc64_zext128 _ 2 (by omega), hZ2, hExt1, hl 4, hl 5]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [BitVec.truncate, BitVec.zeroExtend]
  · rw [(hS12 _).2.2.2.2.2.2.2, lane8_pack4x32_lane32_01 _ _ 7 (by decide), lane8_simdIns8, (hIns32 _ _).2.2.2.2.2.2, lane8_simdIns8, hIns0.2.2.2]
    simp only [show (7 : Fin 16).val = 7 from rfl, show ¬ ((7 : Nat) < 4) by omega, ↓reduceIte,
      show ¬ ((7 : Nat) = 6) by omega, show ¬ ((7 : Nat) = 2) by omega]
    rw [show (⟨7 - 4, by omega⟩ : Fin 16) = 3 from rfl,
      lane8_hwSer11Uzp1_8b_lt4 _ _ 3 (by omega),
      show (⟨2 * (3 : Fin 16).val, by omega⟩ : Fin 16) = 6 from rfl, (hS8 _).2.2.2, lane16_simdIns16]
    simp only [show (3 : Fin 8).val = 3 from rfl, show ¬ ((3 : Nat) = 0) by omega, ↓reduceIte]
    rw [lane16_trunc64_zext128 _ 3 (by omega), hZ3, hExt1, BitVec.or_zero, hl 5]
  · rw [hl 5, hl 6]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi,
      show i < 64 by omega, show i < 32 by omega, decide_true, Bool.true_and,
      bvInsertBits_getLsbD 0 2 _ _ (show i < 32 by omega)]
    have hI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rw [hl 6, hl 7]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [BitVec.truncate, BitVec.zeroExtend]
  · rw [hl 7]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [BitVec.truncate, BitVec.zeroExtend]

private def hwSer11Pack2Mid
    (b50 b49 b44 b43 b41 b40 b39 b37 : BitVec 128) (b42 b19 a2 a7 a8 a19 a23 : BitVec 64)
    (c0 : BitVec 128) (b8 b19byte : BitVec 8) : List (BitVec 8) :=
  let b55 : BitVec 128 := Ntt768SimdBase.simdIns8 b37 2 (b19.truncate 8)
  let b56 : BitVec 64  := (lane16 c0 4).zeroExtend 64
  let b57 : BitVec 128 := Ntt768SimdBase.simdIns8 b44 1 (lane8 b44 4)
  let b61 : BitVec 64  := (b42.truncate 32 <<< 5).zeroExtend 64
  let b65 : BitVec 64  := (b42.truncate 32 >>> 3).zeroExtend 64
  let b66 : BitVec 128 := pack4x32 fun i => if i.val = 0 then lane32 b43 0 else if i.val = 1 then lane32 b40 0 else 0#32
  let b67 : BitVec 128 := pack4x32 fun i => if i.val = 0 then lane32 b50 0 else if i.val = 1 then lane32 b41 0 else 0#32
  let b77 : BitVec 64  := (a23.truncate 32 ||| (a7.truncate 32 >>> 6)).zeroExtend 64
  let b78 : BitVec 128 := bvInsertBits 32 16 b55 b49
  let b82 : BitVec 64  := (b56.truncate 32 >>> 4).zeroExtend 64
  let b83 : BitVec 128 := bvInsertBits 32 16 b39 b57
  let b91 : BitVec 64  := (a8.truncate 32 >>> 3).zeroExtend 64
  let b92 : BitVec 128 := ser11ShiftV12 b66
  let b93 : BitVec 128 := ser11ShiftV12 b67
  let b98 : BitVec 128 := Ntt768SimdBase.simdIns8 b78 6 (a19.truncate 8)
  let b99 : BitVec 128 := Ntt768SimdBase.simdIns8 b83 6 (b82.truncate 8)
  let b105 : BitVec 64 := (b61.truncate 32 ||| (a2.truncate 32 >>> 6)).zeroExtend 64
  let w11 : BitVec 64  := (((b93 ||| b98).truncate 64).zeroExtend 128).truncate 64
  let w0  : BitVec 64  := (((b92 ||| b99).truncate 64).zeroExtend 128).truncate 64
  Val.encodeLE .w64 (.int .w64 w0) ++ [b8, b105.truncate 8, b65.truncate 8] ++
  Val.encodeLE .w64 (.int .w64 w11) ++ [b19byte, b77.truncate 8, b91.truncate 8]

private def hwSer11Pack2 (c0 c1 : BitVec 128) : List (BitVec 8) :=
  let v9c : BitVec 128 := (0x0000ffff0000ffff#64).zeroExtend 128
  let a0 : BitVec 64 := (lane16 c0 2).zeroExtend 64
  let a1 : BitVec 128 := simdExt16b c0 c0 8
  let a2 : BitVec 64 := (lane16 c0 6).zeroExtend 64
  let a3 : BitVec 64 := (lane16 c1 2).zeroExtend 64
  let a4 : BitVec 128 := simdExt16b c1 c1 8
  let a5 : BitVec 64 := (lane16 c1 4).zeroExtend 64
  let a6 : BitVec 64 := (lane16 c0 5).zeroExtend 64
  let a7 : BitVec 64 := (lane16 c1 6).zeroExtend 64
  let a8 : BitVec 64 := (lane16 c1 7).zeroExtend 64
  let a9 : BitVec 64 := (lane16 c1 5).zeroExtend 64
  let a10 : BitVec 128 := pack4x32 fun i => if i.val < 2 then a0.truncate 32 else 0#32
  let a11 : BitVec 64 := (lane16 c0 1).zeroExtend 64
  let a12 : BitVec 128 := ((simdZip1_8h a1 a1).truncate 64).zeroExtend 128
  let a13 : BitVec 128 := pack4x32 fun i => if i.val < 2 then a3.truncate 32 else 0#32
  let a14 : BitVec 128 := ((simdZip1_8h a4 a4).truncate 64).zeroExtend 128
  let a15 : BitVec 64 := (lane16 c1 1).zeroExtend 64
  let a19 : BitVec 64 := (a5.truncate 32 >>> 4).zeroExtend 64
  let a23 : BitVec 64 := (a8.truncate 32 <<< 5).zeroExtend 64
  let a27 : BitVec 64 := (a2.truncate 32 <<< 2).zeroExtend 64
  let a31 : BitVec 64 := (a7.truncate 32 <<< 2).zeroExtend 64
  let a32 : BitVec 128 := ((a10 &&& v9c).truncate 64).zeroExtend 128
  let a33 : BitVec 128 := a10 ||| a10
  let a35 : BitVec 128 := ((a13 &&& v9c).truncate 64).zeroExtend 128
  let a36 : BitVec 128 := Ntt768SimdBase.simdIns16 a13 2 (lane16 c1 3)
  let a37 : BitVec 128 := Ntt768SimdBase.simdIns8 0#128 1 (a11.truncate 8)
  let a38 : BitVec 128 := Ntt768SimdBase.simdIns16 a12 0 (lane16 c0 3)
  let b0  : BitVec 128 := Ntt768SimdBase.simdIns16 a14 0 (lane16 c1 3)
  let b1  : BitVec 128 := Ntt768SimdBase.simdIns8 0#128 1 (a15.truncate 8)
  let b2  : BitVec 128 := Ntt768SimdBase.simdIns16 a33 2 (lane16 c0 3)
  let b3  : BitVec 128 := ser11ShiftV11 a32
  let b9  : BitVec 64  := ((a11.truncate 32 >>> 5) &&& 63#32).zeroExtend 64
  let b10 : BitVec 128 := ser11ShiftV11 a35
  let b12 : BitVec 128 := bvInsertBits 0 16 0#128 c0
  let b13 : BitVec 128 := ((a36 &&& v9c).truncate 64).zeroExtend 128
  let b19 : BitVec 64  := ((a15.truncate 32 >>> 5) &&& 63#32).zeroExtend 64
  let b25 : BitVec 64  := (bvInsertBits 0 2 (a27.truncate 32) (a6.truncate 32 >>> 9)).zeroExtend 64
  let b26 : BitVec 128 := Ntt768SimdBase.simdIns8 b3 1 (lane8 b3 4)
  let b27 : BitVec 128 := ser11ShiftV8 a38
  let b28 : BitVec 128 := ser11ShiftV8 b0
  let b29 : BitVec 128 := ((b2 &&& v9c).truncate 64).zeroExtend 128
  let b30 : BitVec 128 := Ntt768SimdBase.simdIns8 b10 1 (lane8 b10 4)
  let b36 : BitVec 64  := (bvInsertBits 0 2 (a31.truncate 32) (a9.truncate 32 >>> 9)).zeroExtend 64
  let b37 : BitVec 128 := bvInsertBits 0 16 0#128 c1
  let b38 : BitVec 128 := ser11ShiftV10 b13
  let b39 : BitVec 128 := Ntt768SimdBase.simdIns8 b12 2 (b9.truncate 8)
  let b40 : BitVec 128 := hwSer11Uzp1_8b b27 c1
  let b41 : BitVec 128 := hwSer11Uzp1_8b b28 c1
  let b42 : BitVec 64  := (lane16 c0 7).zeroExtend 64
  let b43 : BitVec 128 := ((simdZip1_8h a37 b26).truncate 64).zeroExtend 128
  let b44 : BitVec 128 := ser11ShiftV10 b29
  let b49 : BitVec 128 := Ntt768SimdBase.simdIns8 b38 1 (lane8 b38 4)
  let b50 : BitVec 128 := ((simdZip1_8h b1 b30).truncate 64).zeroExtend 128
  hwSer11Pack2Mid b50 b49 b44 b43 b41 b40 b39 b37 b42 b19 a2 a7 a8 a19 a23 c0 (b25.truncate 8) (b36.truncate 8)

private theorem hwSer11Pack2_eq_halves (c0 c1 : BitVec 128) :
    hwSer11Pack2 c0 c1 = hwSer11Half c0 ++ hwSer11Half c1 := by
  unfold hwSer11Pack2 hwSer11Pack2Mid hwSer11Half
  simp only [BitVec.or_self, lane32_hwSer11Uzp1_8b_0, List.append_assoc]

private theorem hwSer11Pack2_eq_neonSerialize11Bytes (c0 c1 : BitVec 128)
    (hc0 : c0 &&& dup8x16 0x07ff#16 = c0) (hc1 : c1 &&& dup8x16 0x07ff#16 = c1) :
    hwSer11Pack2 c0 c1 = neonSerialize11Bytes c0 c1 := by
  conv_lhs => rw [← hc0, ← hc1]
  rw [hwSer11Pack2_eq_halves, hwSer11Half_eq, hwSer11Half_eq]
  rfl

private def b253PreLiveVars : List VarId :=
  [0, 1, 30, 34, 39, 41, 42, 43, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68]

private def mkPackEnv6 (u0 u1 v8 v9 v11 v12 v10 : BitVec 128)
    (x8 x9 x26 : BitVec 64) (p2 p3 p4 p5 p6 p7 p8 p10 p11 d0 d1 d3 d4 : Val) : List PackVal :=
  [ .val (.v128 u1), .val d4, .val d3, .val (.v128 u0), .val d1, .val d0,
    .val (.v128 v10),
    .val (.v128 (dup4x32 10321340#32)), .val (.v128 (dup4x32 1664#32)),
    .val (.v128 (dup4x32 0x07fff800#32)), .val (.v128 (dup8x16 3329#16)),
    .val (.v128 v12), .val (.v128 v11), .val (.v128 v9), .val (.v128 v8),
    .val p11, .val p10, .val (.int .w64 x26), .val p8, .val p7, .val p6, .val p5, .val p4, .val p3, .val p2,
    .val (.int .w64 x9), .val (.int .w64 x8) ]

private def hwCompress11 (vn : BitVec 128) : BitVec 128 :=
  simdTrn1_8h
    (simdUshr4s
      (simdSqdmulh4s
        (((simdShl4s (simdAdd8h (simdCmltZero8h vn &&& dup8x16 3329#16) vn) 11) &&&
            dup4x32 0x07ffffff#32) ||| dup4x32 1664#32)
        (dup4x32 10321340#32))
      4)
    (simdUshr4s
      (simdSqdmulh4s
        (((simdUshr4s (simdAdd8h (simdCmltZero8h vn &&& dup8x16 3329#16) vn) 5) &&&
            dup4x32 0x07fff800#32) ||| dup4x32 1664#32)
        (dup4x32 10321340#32))
      4) &&&
  dup8x16 0x07ff#16

private theorem hwCompress11_eq (vn : BitVec 128) :
    hwCompress11 vn = neonCompress8h 11 vn :=
  Ntt1024Ser11Aux.ser11_compress_eq vn

private theorem stepPack253Pre_eq (u0 u1 v8 v9 v11 v12 v10 : BitVec 128)
    (x8 x9 x26 : BitVec 64) (p2 p3 p4 p5 p6 p7 p8 p10 p11 d0 d1 d3 d4 : Val)
    (out0 : List (BitVec 8)) :
    (stepPackOps ((blk253.ops.drop 6).take 44)
        (mkPackEnv6 u0 u1 v8 v9 v11 v12 v10 x8 x9 x26 p2 p3 p4 p5 p6 p7 p8 p10 p11 d0 d1 d3 d4) out0).map
      (fun (e, o) => (e.length, b253PreLiveVars.map (packEnvGet e), o)) =
    some (71,
      [ .val (.v128 (hwCompress11 u1)),
        .val (.v128 (hwCompress11 u0)),
        .val (.int .w64 (x9 + 32#64)),
        .val (.bool ((x8 + 22#64) - 352#64 == 0#64)),
        .val (.int .w64 (x8 + 22#64)),
        .val (.int .w64 (x26 + x8)),
        .val (.v128 0#128),
        .val (.v128 0#128),
        .val (.v128 v10),
        .val (.v128 (dup4x32 10321340#32)),
        .val (.v128 (dup4x32 1664#32)),
        .val (.v128 (dup4x32 0x07fff800#32)),
        .val (.v128 (dup8x16 3329#16)),
        .val (.v128 v12), .val (.v128 v11), .val (.v128 v9), .val (.v128 v8),
        .val p11, .val p10, .val (.int .w64 x26), .val p8, .val p7, .val p6,
        .val p5, .val p4, .val p3, .val p2 ],
      out0) := rfl

private theorem mkPackEnv50_eq_ofFn (c0 c1 v8 v9 v11 v12 v10 : BitVec 128)
    (x8' x9' p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Val) (flagZ : Bool) (d : Nat → Val) :
    mkPackEnv50 c0 c1 v8 v9 v11 v12 v10 x8' x9' p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 flagZ d =
    List.ofFn (n := 71) fun i =>
      match i.val with
      | 0 => .val (.v128 c1)
      | 1 => .val (.v128 c0)
      | 30 => .val x9'
      | 34 => .val (.bool flagZ)
      | 39 => .val x8'
      | 41 => .ptr 0
      | 42 => .val (.v128 0#128)
      | 43 => .val (.v128 0#128)
      | 50 => .low64 0xfffffff9fffffff6#64 v10
      | 51 => .val (.v128 (dup4x32 10321340#32))
      | 52 => .val (.v128 (dup4x32 1664#32))
      | 53 => .val (.v128 (dup4x32 0x07fff800#32))
      | 54 => .val (.v128 (dup8x16 3329#16))
      | 55 => .low64 0x0007040100060300#64 v12
      | 56 => .low64 0xfffffffe00000000#64 v11
      | 57 => .low64 0x0000ffff0000ffff#64 v9
      | 58 => .low64 0xffff000000000000#64 v8
      | 59 => .val p11
      | 60 => .val p10
      | 61 => .val p9
      | 62 => .val p8
      | 63 => .val p7
      | 64 => .val p6
      | 65 => .val p5
      | 66 => .val p4
      | 67 => .val p3
      | 68 => .val p2
      | k => .val (d k) := rfl

private theorem mkPackEnv50_eval_eq {e : List Val} {dstC : BitVec 64}
    {c0 c1 v8 v9 v11 v12 v10 : BitVec 128}
    {x8' x9' p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Val} {flagZ : Bool}
    (hLen : e.length = 71)
    (hLive : b253PreLiveVars.map (envGet e) =
      [ .v128 c1, .v128 c0, x9', .bool flagZ, x8', .int .w64 dstC, .v128 0#128, .v128 0#128,
        .v128 v10, .v128 (dup4x32 10321340#32), .v128 (dup4x32 1664#32),
        .v128 (dup4x32 0x07fff800#32), .v128 (dup8x16 3329#16),
        .v128 v12, .v128 v11, .v128 v9, .v128 v8,
        p11, p10, p9, p8, p7, p6, p5, p4, p3, p2 ]) :
    (mkPackEnv50 c0 c1 v8 v9 v11 v12 v10 x8' x9' p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 flagZ
      (envGet e)).map (PackVal.eval dstC) = e := by
  have hAt : ∀ idx v, (envGet e idx = v) → (hi : idx < e.length) → v = e[idx] := by
    intro idx v hv hi
    rw [← hv]
    simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  simp only [b253PreLiveVars, List.map_cons, List.map_nil, List.cons.injEq] at hLive
  rcases hLive with ⟨h0, h1, h30, h34, h39, h41, h42, h43, h50, h51, h52, h53, h54,
    h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68⟩
  rw [mkPackEnv50_eq_ofFn]
  apply List.ext_getElem
  · simp [hLen]
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_ofFn]
    split
    · exact hAt 0 _ h0 hi2
    · exact hAt 1 _ h1 hi2
    · exact hAt 30 _ h30 hi2
    · exact hAt 34 _ h34 hi2
    · exact hAt 39 _ h39 hi2
    · change Val.int .w64 (dstC + BitVec.ofNat 64 0) = e[41]
      rw [show dstC + BitVec.ofNat 64 0 = dstC from BitVec.add_zero dstC]
      exact hAt 41 _ h41 hi2
    · exact hAt 42 _ h42 hi2
    · exact hAt 43 _ h43 hi2
    · exact hAt 50 _ h50 hi2
    · exact hAt 51 _ h51 hi2
    · exact hAt 52 _ h52 hi2
    · exact hAt 53 _ h53 hi2
    · exact hAt 54 _ h54 hi2
    · exact hAt 55 _ h55 hi2
    · exact hAt 56 _ h56 hi2
    · exact hAt 57 _ h57 hi2
    · exact hAt 58 _ h58 hi2
    · exact hAt 59 _ h59 hi2
    · exact hAt 60 _ h60 hi2
    · exact hAt 61 _ h61 hi2
    · exact hAt 62 _ h62 hi2
    · exact hAt 63 _ h63 hi2
    · exact hAt 64 _ h64 hi2
    · exact hAt 65 _ h65 hi2
    · exact hAt 66 _ h66 hi2
    · exact hAt 67 _ h67 hi2
    · exact hAt 68 _ h68.1 hi2
    · exact hAt _ _ rfl hi2

private def mkPackArgs254
    (a27 a31 a11 a15 a2 a6 a7 a19 a9 a8 a23 : BitVec 64)
    (c1 c0 a14 a37 a32 a38 a36 a33 a35 v8 v9 v11 v12 v10 : BitVec 128)
    (x8' x9' p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Val) (flagZ : Bool) : List PackVal :=
  [ .val (.int .w64 a27), .val (.int .w64 a31),
    .val x8', .val x9',
    .val (.int .w64 a11), .val (.int .w64 a15),
    .val p2, .val p3, .val p4, .val p5, .val p6, .val p7, .val p8,
    .val (.v128 c1), .val p9, .val (.v128 c0),
    .val (.v128 0#128), .val (.v128 a14),
    .val p10, .val p11,
    .val (.v128 a37), .val (.v128 a32),
    .low64 0xffff000000000000#64 v8,
    .low64 0x0000ffff0000ffff#64 v9,
    .low64 0xfffffffe00000000#64 v11,
    .low64 0x0007040100060300#64 v12,
    .val (.v128 a38),
    .val (.v128 (dup8x16 3329#16)), .val (.v128 (dup4x32 0x07fff800#32)),
    .val (.v128 (dup4x32 1664#32)), .val (.v128 (dup4x32 10321340#32)),
    .val (.v128 a36),
    .low64 0xfffffff9fffffff6#64 v10,
    .val (.v128 0#128),
    .val (.v128 a33),
    .val (.bool flagZ),
    .val (.v128 a35),
    .val (.int .w64 a2), .val (.int .w64 a6), .val (.int .w64 a7),
    .val (.int .w64 a19), .val (.int .w64 a9), .val (.int .w64 a8),
    .ptr 0,
    .val (.int .w64 a23) ]

private theorem stepPack253_eq (c0 c1 v8 v9 v11 v12 v10 : BitVec 128)
    (x8' x9' p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Val) (flagZ : Bool)
    (d : Nat → Val) (out0 : List (BitVec 8)) :
    (stepPackOps (blk253.ops.drop 50)
        (mkPackEnv50 c0 c1 v8 v9 v11 v12 v10 x8' x9' p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 flagZ d) out0).map
      (fun (e, o) => (b253Term254Vars.map (packEnvGet e), o)) =
    let v9c : BitVec 128 := (0x0000ffff0000ffff#64).zeroExtend 128
    let a0 : BitVec 64 := (lane16 c0 2).zeroExtend 64
    let a1 : BitVec 128 := simdExt16b c0 c0 8
    let a2 : BitVec 64 := (lane16 c0 6).zeroExtend 64
    let a3 : BitVec 64 := (lane16 c1 2).zeroExtend 64
    let a4 : BitVec 128 := simdExt16b c1 c1 8
    let a5 : BitVec 64 := (lane16 c1 4).zeroExtend 64
    let a6 : BitVec 64 := (lane16 c0 5).zeroExtend 64
    let a7 : BitVec 64 := (lane16 c1 6).zeroExtend 64
    let a8 : BitVec 64 := (lane16 c1 7).zeroExtend 64
    let a9 : BitVec 64 := (lane16 c1 5).zeroExtend 64
    let a10 : BitVec 128 := pack4x32 fun i => if i.val < 2 then a0.truncate 32 else 0#32
    let a11 : BitVec 64 := (lane16 c0 1).zeroExtend 64
    let a12 : BitVec 128 := ((simdZip1_8h a1 a1).truncate 64).zeroExtend 128
    let a13 : BitVec 128 := pack4x32 fun i => if i.val < 2 then a3.truncate 32 else 0#32
    let a14 : BitVec 128 := ((simdZip1_8h a4 a4).truncate 64).zeroExtend 128
    let a15 : BitVec 64 := (lane16 c1 1).zeroExtend 64
    let a19 : BitVec 64 := (a5.truncate 32 >>> 4).zeroExtend 64
    let a23 : BitVec 64 := (a8.truncate 32 <<< 5).zeroExtend 64
    let a27 : BitVec 64 := (a2.truncate 32 <<< 2).zeroExtend 64
    let a31 : BitVec 64 := (a7.truncate 32 <<< 2).zeroExtend 64
    let a32 : BitVec 128 := ((a10 &&& v9c).truncate 64).zeroExtend 128
    let a33 : BitVec 128 := a10 ||| a10
    let a35 : BitVec 128 := ((a13 &&& v9c).truncate 64).zeroExtend 128
    let a36 : BitVec 128 := Ntt768SimdBase.simdIns16 a13 2 (lane16 c1 3)
    let a37 : BitVec 128 := Ntt768SimdBase.simdIns8 0#128 1 (a11.truncate 8)
    let a38 : BitVec 128 := Ntt768SimdBase.simdIns16 a12 0 (lane16 c0 3)
    some (mkPackArgs254 a27 a31 a11 a15 a2 a6 a7 a19 a9 a8 a23
      c1 c0 a14 a37 a32 a38 a36 a33 a35 v8 v9 v11 v12 v10
      x8' x9' p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 flagZ, out0) := rfl

private def b254MidLiveVars : List VarId := [3, 4, 8, 9, 10, 11, 12, 13, 15, 33]

private def mkPackPrefix53 (b50 b49 b44 b43 b41 b40 b39 b37 : BitVec 128) (b42 b19 : BitVec 64)
    (d : Nat → Val) : List PackVal :=
  List.ofFn (n := 53) fun i =>
    match i.val with
    | 3 => .val (.v128 b50)
    | 4 => .val (.v128 b49)
    | 8 => .val (.v128 b44)
    | 9 => .val (.v128 b43)
    | 10 => .val (.int .w64 b42)
    | 11 => .val (.v128 b41)
    | 12 => .val (.v128 b40)
    | 13 => .val (.v128 b39)
    | 15 => .val (.v128 b37)
    | 33 => .val (.int .w64 b19)
    | k => .val (d k)

private theorem mkPackPrefix53_eval_eq {e : List Val} {dstC : BitVec 64}
    {b50 b49 b44 b43 b41 b40 b39 b37 : BitVec 128} {b42 b19 : BitVec 64}
    (hLen : e.length = 53)
    (hLive : b254MidLiveVars.map (envGet e) =
      [.v128 b50, .v128 b49, .v128 b44, .v128 b43, .int .w64 b42,
       .v128 b41, .v128 b40, .v128 b39, .v128 b37, .int .w64 b19]) :
    (mkPackPrefix53 b50 b49 b44 b43 b41 b40 b39 b37 b42 b19 (envGet e)).map (PackVal.eval dstC) = e := by
  have hAt : ∀ idx v, (envGet e idx = v) → (hi : idx < e.length) → v = e[idx] := by
    intro idx v hv hi
    rw [← hv]
    simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  simp only [b254MidLiveVars, List.map_cons, List.map_nil, List.cons.injEq] at hLive
  rcases hLive with ⟨h3, h4, h8, h9, h10, h11, h12, h13, h15, h33⟩
  unfold mkPackPrefix53
  apply List.ext_getElem
  · simp [hLen]
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_ofFn]
    split
    · exact hAt 3 _ h3 hi2
    · exact hAt 4 _ h4 hi2
    · exact hAt 8 _ h8 hi2
    · exact hAt 9 _ h9 hi2
    · exact hAt 10 _ h10 hi2
    · exact hAt 11 _ h11 hi2
    · exact hAt 12 _ h12 hi2
    · exact hAt 13 _ h13 hi2
    · exact hAt 15 _ h15 hi2
    · exact hAt 33 _ h33.1 hi2
    · exact hAt _ _ rfl hi2

private theorem stepPack254a_eq
    (a27 a31 a11 a15 a2 a6 a7 a19 a9 a8 a23 : BitVec 64)
    (c1 c0 a14 a37 a32 a38 a36 a33 a35 v8 v9 v11 v12 v10 : BitVec 128)
    (x8' x9' p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Val) (flagZ : Bool)
    (o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 : BitVec 8) :
    let args254 := mkPackArgs254 a27 a31 a11 a15 a2 a6 a7 a19 a9 a8 a23
      c1 c0 a14 a37 a32 a38 a36 a33 a35 v8 v9 v11 v12 v10
      x8' x9' p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 flagZ
    (stepPackOps (blk254.ops.take 55) args254.reverse
        [o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21]).map
      (fun (e, o) => ((e.take 53).length, e.drop 53, b254MidLiveVars.map (packEnvGet e), o)) =
    let v9c : BitVec 128 := (0x0000ffff0000ffff#64).zeroExtend 128
    let b0  : BitVec 128 := Ntt768SimdBase.simdIns16 a14 0 (lane16 c1 3)
    let b1  : BitVec 128 := Ntt768SimdBase.simdIns8 0#128 1 (a15.truncate 8)
    let b2  : BitVec 128 := Ntt768SimdBase.simdIns16 a33 2 (lane16 c0 3)
    let b3  : BitVec 128 := ser11ShiftV11 a32
    let b9  : BitVec 64  := ((a11.truncate 32 >>> 5) &&& 63#32).zeroExtend 64
    let b10 : BitVec 128 := ser11ShiftV11 a35
    let b12 : BitVec 128 := bvInsertBits 0 16 0#128 c0
    let b13 : BitVec 128 := ((a36 &&& v9c).truncate 64).zeroExtend 128
    let b19 : BitVec 64  := ((a15.truncate 32 >>> 5) &&& 63#32).zeroExtend 64
    let b25 : BitVec 64  := (bvInsertBits 0 2 (a27.truncate 32) (a6.truncate 32 >>> 9)).zeroExtend 64
    let b26 : BitVec 128 := Ntt768SimdBase.simdIns8 b3 1 (lane8 b3 4)
    let b27 : BitVec 128 := ser11ShiftV8 a38
    let b28 : BitVec 128 := ser11ShiftV8 b0
    let b29 : BitVec 128 := ((b2 &&& v9c).truncate 64).zeroExtend 128
    let b30 : BitVec 128 := Ntt768SimdBase.simdIns8 b10 1 (lane8 b10 4)
    let b36 : BitVec 64  := (bvInsertBits 0 2 (a31.truncate 32) (a9.truncate 32 >>> 9)).zeroExtend 64
    let b37 : BitVec 128 := bvInsertBits 0 16 0#128 c1
    let b38 : BitVec 128 := ser11ShiftV10 b13
    let b39 : BitVec 128 := Ntt768SimdBase.simdIns8 b12 2 (b9.truncate 8)
    let b40 : BitVec 128 := hwSer11Uzp1_8b b27 c1
    let b41 : BitVec 128 := hwSer11Uzp1_8b b28 c1
    let b42 : BitVec 64  := (lane16 c0 7).zeroExtend 64
    let b43 : BitVec 128 := ((simdZip1_8h a37 b26).truncate 64).zeroExtend 128
    let b44 : BitVec 128 := ser11ShiftV10 b29
    let b49 : BitVec 128 := Ntt768SimdBase.simdIns8 b38 1 (lane8 b38 4)
    let b50 : BitVec 128 := ((simdZip1_8h b1 b30).truncate 64).zeroExtend 128
    some (53, args254.reverse,
      [.val (.v128 b50), .val (.v128 b49), .val (.v128 b44), .val (.v128 b43), .val (.int .w64 b42),
       .val (.v128 b41), .val (.v128 b40), .val (.v128 b39), .val (.v128 b37), .val (.int .w64 b19)],
      [o0, o1, o2, o3, o4, o5, o6, o7, b25.truncate 8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, b36.truncate 8, o20, o21]) := rfl

private theorem stepPack254b_eq
    (b50 b49 b44 b43 b41 b40 b39 b37 : BitVec 128) (b42 b19 : BitVec 64)
    (a27 a31 a11 a15 a2 a6 a7 a19 a9 a8 a23 : BitVec 64)
    (c1 c0 a14 a37 a32 a38 a36 a33 a35 v8 v9 v11 v12 v10 : BitVec 128)
    (x8' x9' p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Val) (flagZ : Bool)
    (d : Nat → Val)
    (o0 o1 o2 o3 o4 o5 o6 o7 b8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 b19byte o20 o21 : BitVec 8) :
    let args254 := mkPackArgs254 a27 a31 a11 a15 a2 a6 a7 a19 a9 a8 a23
      c1 c0 a14 a37 a32 a38 a36 a33 a35 v8 v9 v11 v12 v10
      x8' x9' p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 flagZ
    (stepPackOps (blk254.ops.drop 55)
        (mkPackPrefix53 b50 b49 b44 b43 b41 b40 b39 b37 b42 b19 d ++ args254.reverse)
        [o0, o1, o2, o3, o4, o5, o6, o7, b8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, b19byte, o20, o21]).map
      (fun (e, o) => (packEnvGet e 0, b254TrueVars.map (packEnvGet e), b254FalseVars.map (packEnvGet e), o)) =
    some (.val (.bool (!flagZ)),
      [ .val x8', .val x9',
        .val p2, .val p3, .val p4, .val p5, .val p6, .val p7, .val p8, .val p9, .val p10, .val p11,
        .low64 0xffff000000000000#64 v8, .low64 0x0000ffff0000ffff#64 v9,
        .low64 0xfffffffe00000000#64 v11, .low64 0x0007040100060300#64 v12,
        .val (.v128 (dup8x16 3329#16)), .val (.v128 (dup4x32 0x07fff800#32)),
        .val (.v128 (dup4x32 1664#32)), .val (.v128 (dup4x32 10321340#32)),
        .low64 0xfffffff9fffffff6#64 v10 ],
      [ .val p2, .val p3, .val p4, .val p5, .val p6, .val p7, .val p8, .val p9, .val p10, .val p11,
        .low64 0xffff000000000000#64 v8, .low64 0x0000ffff0000ffff#64 v9,
        .low64 0xfffffffe00000000#64 v11, .low64 0x0007040100060300#64 v12,
        .low64 0xfffffff9fffffff6#64 v10 ],
      hwSer11Pack2Mid b50 b49 b44 b43 b41 b40 b39 b37 b42 b19 a2 a7 a8 a19 a23 c0 b8 b19byte) := rfl

private theorem list_eq_22 (l : List (BitVec 8)) (hl : l.length = 22) :
    ∃ o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21,
      l = [o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21] := by
  refine ⟨l.getD 0 0#8, l.getD 1 0#8, l.getD 2 0#8, l.getD 3 0#8, l.getD 4 0#8, l.getD 5 0#8,
    l.getD 6 0#8, l.getD 7 0#8, l.getD 8 0#8, l.getD 9 0#8, l.getD 10 0#8, l.getD 11 0#8,
    l.getD 12 0#8, l.getD 13 0#8, l.getD 14 0#8, l.getD 15 0#8, l.getD 16 0#8, l.getD 17 0#8,
    l.getD 18 0#8, l.getD 19 0#8, l.getD 20 0#8, l.getD 21 0#8, ?_⟩
  apply List.ext_getElem
  · simp [hl]
  · intro i hi _
    have hI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
        i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
        i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 := by omega
    rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show _ < l.length by omega)]

private theorem packEnvWf_append {e1 e2 : List PackVal}
    (h1 : PackEnvWf e1) (h2 : PackEnvWf e2) : PackEnvWf (e1 ++ e2) := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact h1 p h
  · exact h2 p h

private theorem b253_b254_iter_step
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {x29Val : BitVec 64} {i c : Nat} (hc : c < 16)
    {v8 v9 v11 v12 v10 : BitVec 128} (hConsts : KencSer11Consts v8 v9 v11 v12 v10)
    {u0 u1 : BitVec 128} {out0 : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hOutLen : out0.length = 22)
    (hNext :
      (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 32 * c)) .full (enc128 u0 ++ enc128 u1) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (32336 + 22 * c)) .full
         (neonSerialize11Bytes (neonCompress8h 11 u0) (neonCompress8h 11 u1)) ∗ F) ⊢
      (if c + 1 < 16 then
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 253
          (kencB253Args (ab 0) x29Val i (c + 1) v8 v9 v11 v12 v10) regs
       else
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 255
          (kencB252Args (ab 0) x29Val i v8 v9 v11 v12 v10) regs)) :
    (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 32 * c)) .full (enc128 u0 ++ enc128 u1) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (32336 + 22 * c)) .full out0 ∗ F) ⊢
    arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 253
      (kencB253Args (ab 0) x29Val i c v8 v9 v11 v12 v10) regs := by
  rcases list_eq_22 out0 hOutLen with
    ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, rfl⟩
  let baseU : BitVec 64 := ab 0 + BitVec.ofNat 64 (28896 + 32 * c)
  let dstC  : BitVec 64 := ab 0 + BitVec.ofNat 64 (32336 + 22 * c)
  let outInit : List (BitVec 8) :=
    [o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21]
  let c0 : BitVec 128 := neonCompress8h 11 u0
  let c1 : BitVec 128 := neonCompress8h 11 u1
  let outRes : List (BitVec 8) := neonSerialize11Bytes c0 c1
  let Stop : StepOutcome → BufMem → Prop := fun out mEnd =>
    mEnd = [.init baseU .full (enc128 u0 ++ enc128 u1), .init dstC .full outRes] ∧
    out = if c + 1 < 16 then
      .jump 253 (kencB253Args (ab 0) x29Val i (c + 1) v8 v9 v11 v12 v10) regs
    else
      .jump 255 (kencB252Args (ab 0) x29Val i v8 v9 v11 v12 v10) regs
  have hSub16 : (ab 0 + BitVec.ofNat 64 (28912 + 32 * c)) + 18446744073709551600#64 = baseU := by
    show (ab 0 + BitVec.ofNat 64 (28912 + 32 * c)) + 18446744073709551600#64 =
      ab 0 + BitVec.ofNat 64 (28896 + 32 * c)
    rw [BitVec.add_assoc]
    apply congrArg (ab 0 + ·)
    rw [show 28912 + 32 * c = (28896 + 32 * c) + 16 by omega, BitVec.ofNat_add]
    generalize BitVec.ofNat 64 (28896 + 32 * c) = x
    bv_solve
  have hAdd32 : (ab 0 + BitVec.ofNat 64 (28912 + 32 * c)) + 32#64 =
      ab 0 + BitVec.ofNat 64 (28912 + 32 * (c + 1)) := by
    rw [BitVec.add_assoc]
    apply congrArg (ab 0 + ·)
    rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add]
    apply congrArg (BitVec.ofNat 64); omega
  have hAdd22 : BitVec.ofNat 64 (22 * c) + 22#64 = BitVec.ofNat 64 (22 * (c + 1)) := by
    rw [show (22#64 : BitVec 64) = BitVec.ofNat 64 22 from rfl, ← BitVec.ofNat_add]
    apply congrArg (BitVec.ofNat 64); omega
  have hDstAdd : (ab 0 + 32336#64) + BitVec.ofNat 64 (22 * c) = dstC := by
    show (ab 0 + 32336#64) + BitVec.ofNat 64 (22 * c) = ab 0 + BitVec.ofNat 64 (32336 + 22 * c)
    rw [BitVec.add_assoc]
    apply congrArg (ab 0 + ·)
    rw [show (32336#64 : BitVec 64) = BitVec.ofNat 64 32336 from rfl, ← BitVec.ofNat_add]
  have hFlagZ : (BitVec.ofNat 64 (22 * (c + 1)) - 352#64 == 0#64) = decide (c + 1 = 16) := by
    rcases Nat.lt_or_eq_of_le (show c + 1 ≤ 16 by omega) with hLt | hEq
    · have hNe : BitVec.ofNat 64 (22 * (c + 1)) - 352#64 ≠ 0#64 := by
        intro h0
        have := congrArg BitVec.toNat h0
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
        omega
      simp [hNe, show c + 1 ≠ 16 by omega]
    · simp [hEq]
  have hRead0 : (BufCell.init baseU .full (enc128 u0 ++ enc128 u1)).read baseU .w128 = some (.v128 u0) := by
    have hR := BufCell.read_init_zero baseU .full (enc128 u0 ++ enc128 u1) .w128
      (by simp [enc128_length]) (by simp [enc128_length, MemW.bytes])
    rw [hR]; congr 1
    have hTk : (enc128 u0 ++ enc128 u1).take 16 = enc128 u0 := by
      simpa only [enc128_length] using List.take_left' (l₁ := enc128 u0) (l₂ := enc128 u1) rfl
    rw [show MemW.w128.bytes = 16 from rfl, hTk]
    exact Val.decodeLE_encodeLE .w128 (v := .v128 u0) rfl
  have hRead1 : (BufCell.init baseU .full (enc128 u0 ++ enc128 u1)).read (baseU + 16#64) .w128 = some (.v128 u1) := by
    have hR := BufCell.read_init_at baseU .full (enc128 u0 ++ enc128 u1) 16 .w128
      (by simp [enc128_length]) (by simp [enc128_length, MemW.bytes])
    rw [show BitVec.ofNat 64 16 = 16#64 from rfl] at hR
    rw [hR]; congr 1
    have hDr : ((enc128 u0 ++ enc128 u1).drop 16).take 16 = enc128 u1 := by
      have hD : (enc128 u0 ++ enc128 u1).drop 16 = enc128 u1 := by
        simpa only [enc128_length] using List.drop_left' (l₁ := enc128 u0) (l₂ := enc128 u1) rfl
      rw [hD, List.take_of_length_le (by simp [enc128_length])]
    rw [show MemW.w128.bytes = 16 from rfl, hDr]
    exact Val.decodeLE_encodeLE .w128 (v := .v128 u1) rfl
  have hReach : BufReachesAux arm64BufRawSem (promoteFn mlkemV5KyberEnc_l1 kyberEncPlan)
      envCtx.symAddr ab cfg.tlsBase Stop 253
      (kencB253Args (ab 0) x29Val i c v8 v9 v11 v12 v10) regs
      [.init baseU .full (enc128 u0 ++ enc128 u1), .init dstC .full outInit] := by
    let p2 : Val := .int .w64 (ab 0 + 10800#64)
    let p3 : Val := .int .w64 (ab 0 + 12896#64)
    let p4 : Val := .int .w64 (BitVec.ofNat 64 (352 * i))
    let p5 : Val := .int .w64 (ab 0 + 28896#64)
    let p6 : Val := .int .w64 (BitVec.ofNat 64 (i + 1))
    let p7 : Val := .int .w64 (ab 0 + 31456#64)
    let p8 : Val := .int .w64 x29Val
    let p9 : Val := .int .w64 (ab 0 + 32336#64)
    let p10 : Val := .int .w64 352#64
    let p11 : Val := .int .w64 (ab 0 + 23152#64)
    let x8' : Val := .int .w64 (BitVec.ofNat 64 (22 * (c + 1)))
    let x9' : Val := .int .w64 (ab 0 + BitVec.ofNat 64 (28912 + 32 * (c + 1)))
    let flagZ : Bool := decide (c + 1 = 16)
    let v9c : BitVec 128 := (0x0000ffff0000ffff#64).zeroExtend 128
    let a0 : BitVec 64 := (lane16 c0 2).zeroExtend 64
    let a1 : BitVec 128 := simdExt16b c0 c0 8
    let a2 : BitVec 64 := (lane16 c0 6).zeroExtend 64
    let a3 : BitVec 64 := (lane16 c1 2).zeroExtend 64
    let a4 : BitVec 128 := simdExt16b c1 c1 8
    let a5 : BitVec 64 := (lane16 c1 4).zeroExtend 64
    let a6 : BitVec 64 := (lane16 c0 5).zeroExtend 64
    let a7 : BitVec 64 := (lane16 c1 6).zeroExtend 64
    let a8 : BitVec 64 := (lane16 c1 7).zeroExtend 64
    let a9 : BitVec 64 := (lane16 c1 5).zeroExtend 64
    let a10 : BitVec 128 := pack4x32 fun i => if i.val < 2 then a0.truncate 32 else 0#32
    let a11 : BitVec 64 := (lane16 c0 1).zeroExtend 64
    let a12 : BitVec 128 := ((simdZip1_8h a1 a1).truncate 64).zeroExtend 128
    let a13 : BitVec 128 := pack4x32 fun i => if i.val < 2 then a3.truncate 32 else 0#32
    let a14 : BitVec 128 := ((simdZip1_8h a4 a4).truncate 64).zeroExtend 128
    let a15 : BitVec 64 := (lane16 c1 1).zeroExtend 64
    let a19 : BitVec 64 := (a5.truncate 32 >>> 4).zeroExtend 64
    let a23 : BitVec 64 := (a8.truncate 32 <<< 5).zeroExtend 64
    let a27 : BitVec 64 := (a2.truncate 32 <<< 2).zeroExtend 64
    let a31 : BitVec 64 := (a7.truncate 32 <<< 2).zeroExtend 64
    let a32 : BitVec 128 := ((a10 &&& v9c).truncate 64).zeroExtend 128
    let a33 : BitVec 128 := a10 ||| a10
    let a35 : BitVec 128 := ((a13 &&& v9c).truncate 64).zeroExtend 128
    let a36 : BitVec 128 := Ntt768SimdBase.simdIns16 a13 2 (lane16 c1 3)
    let a37 : BitVec 128 := Ntt768SimdBase.simdIns8 0#128 1 (a11.truncate 8)
    let a38 : BitVec 128 := Ntt768SimdBase.simdIns16 a12 0 (lane16 c0 3)
    let args254 := mkPackArgs254 a27 a31 a11 a15 a2 a6 a7 a19 a9 a8 a23
      c1 c0 a14 a37 a32 a38 a36 a33 a35 v8 v9 v11 v12 v10
      x8' x9' p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 flagZ
    let Mid253 : StepOutcome → BufMem → Prop := fun out m1 =>
      m1 = [.init baseU .full (enc128 u0 ++ enc128 u1), .init dstC .full outInit] ∧
      out = .jump 254 (args254.map (PackVal.eval dstC)) regs ∧
      PackEnvWf args254.reverse
    refine BufReachesAux.stepMid 253 (kencB253Args (ab 0) x29Val i c v8 v9 v11 v12 v10) regs
      [.init baseU .full (enc128 u0 ++ enc128 u1), .init dstC .full outInit] Mid253 ?_
      (fun _ _ _ h => by cases h.2.1) ?_
    · have hBlk253 : mlkemV5KyberEnc_l1.blocks[253]? = some blk253 := rfl
      rw [evalPromotedBlockStep_of_eq mlkemV5KyberEnc_l1 kyberEncPlan _ _ _ 253 hBlk253]
      have hOps253P : (promoteBlock kyberEncPlan 253 blk253).ops = blk253.ops.map .orig :=
        promoteBlock_keptAllocaPlan_ops 32992 253 blk253
      rw [hOps253P]
      have hSplit253 : blk253.ops =
          [.pure (.const .w64 18446744073709551600#64) [],
           .pure (.bin .add .w64) [20, 0],
           .load .w128 0,
           .pure (.const .w64 16#64) [],
           .pure (.bin .add .w64) [2, 0],
           .load .w128 0] ++ ((blk253.ops.drop 6).take 44 ++ blk253.ops.drop 50) := by decide
      rw [hSplit253, List.map_append, List.map_append]
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      refine buf_step_pure_val (v := .int .w64 18446744073709551600#64) rfl ?_
      refine buf_step_pure_val (v := .int .w64 baseU) (by
        simp only [kencB253Args, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, envGetList, envGet, List.map_cons, List.map_nil, List.getD_cons_zero,
          List.getD_cons_succ, evalCorePureOp, evalBinOp, argAt, Val.asInt, dite_true]
        apply congrArg (Val.int .w64); exact hSub16) ?_
      refine buf_step_load_at 0 (by rfl) (by rfl) hRead0 ?_
      refine buf_step_pure_val (v := .int .w64 16#64) rfl ?_
      refine buf_step_pure_val (v := .int .w64 (baseU + 16#64)) (by
        simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD_cons_zero,
          List.getD_cons_succ, evalCorePureOp, evalBinOp, argAt, Val.asInt, dite_true]) ?_
      refine buf_step_load_at 0 (by rfl) (by rfl) hRead1 ?_
      let env6 := mkPackEnv6 u0 u1 v8 v9 v11 v12 v10
        (BitVec.ofNat 64 (22 * c)) (ab 0 + BitVec.ofNat 64 (28912 + 32 * c)) (ab 0 + 32336#64)
        p2 p3 p4 p5 p6 p7 p8 p10 p11
        (.int .w64 18446744073709551600#64) (.int .w64 baseU) (.int .w64 16#64) (.int .w64 (baseU + 16#64))
      have hWf6 : PackEnvWf env6 := by
        intro p hp
        simp only [env6, mkPackEnv6, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl <;> trivial
      have hPreR := Option.map_eq_some_iff.mp (stepPack253Pre_eq u0 u1 v8 v9 v11 v12 v10
        (BitVec.ofNat 64 (22 * c)) (ab 0 + BitVec.ofNat 64 (28912 + 32 * c)) (ab 0 + 32336#64)
        p2 p3 p4 p5 p6 p7 p8 p10 p11
        (.int .w64 18446744073709551600#64) (.int .w64 baseU) (.int .w64 16#64) (.int .w64 (baseU + 16#64))
        outInit)
      rcases hPreR with ⟨⟨e50, out50⟩, hStepPre, hPreInfo⟩
      simp only [Prod.mk.injEq] at hPreInfo
      rcases hPreInfo with ⟨hLen50, hLive50, rfl⟩
      change BufFuncMReaches ([.init baseU .full (enc128 u0 ++ enc128 u1)] ++ [.init dstC .full outInit])
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase
          (((blk253.ops.drop 6).take 44).map .orig ++ (blk253.ops.drop 50).map .orig)
          (env6.map (PackVal.eval dstC)) regs _) _ arm64BufRawSem
      refine bufFuncMReaches_of_stepPackOps hWf6 rfl hStepPre fun _ _ => ?_
      have hLive50Ev : b253PreLiveVars.map (envGet (e50.map (PackVal.eval dstC))) =
          [ .v128 c1, .v128 c0, x9', .bool flagZ, x8', .int .w64 dstC, .v128 0#128, .v128 0#128,
            .v128 v10, .v128 (dup4x32 10321340#32), .v128 (dup4x32 1664#32),
            .v128 (dup4x32 0x07fff800#32), .v128 (dup8x16 3329#16),
            .v128 v12, .v128 v11, .v128 v9, .v128 v8,
            p11, p10, p9, p8, p7, p6, p5, p4, p3, p2 ] := by
        have hMapEq : b253PreLiveVars.map (envGet (e50.map (PackVal.eval dstC))) =
            (b253PreLiveVars.map (packEnvGet e50)).map (PackVal.eval dstC) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro v _; exact envGet_map_packVal dstC e50 v
        rw [hMapEq, hLive50]
        simp only [List.map_cons, List.map_nil, PackVal.eval, hwCompress11_eq, hAdd32, hAdd22,
          hFlagZ, hDstAdd, c0, c1, x8', x9', flagZ, p9]
      let d50 : Nat → Val := envGet (e50.map (PackVal.eval dstC))
      let env50 := mkPackEnv50 c0 c1 v8 v9 v11 v12 v10 x8' x9' p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 flagZ d50
      have hEnv50Eq : env50.map (PackVal.eval dstC) = e50.map (PackVal.eval dstC) :=
        mkPackEnv50_eval_eq (by simpa using hLen50) hLive50Ev
      rw [← hEnv50Eq]
      have hWf50 : PackEnvWf env50 := by
        simp only [PackEnvWf, env50, mkPackEnv50, List.forall_mem_cons,
          PackVal.Wf, true_and, hConsts.1, hConsts.2.1, hConsts.2.2.1,
          hConsts.2.2.2.1, hConsts.2.2.2.2]
        exact fun _ h => by cases h
      have h253R := Option.map_eq_some_iff.mp (stepPack253_eq c0 c1 v8 v9 v11 v12 v10
        x8' x9' p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 flagZ d50 outInit)
      rcases h253R with ⟨⟨e253, out253⟩, hStep253, h253Info⟩
      simp only [Prod.mk.injEq] at h253Info
      rcases h253Info with ⟨hArgs254, rfl⟩
      rw [show (blk253.ops.drop 50).map PromotedOp.orig =
        (blk253.ops.drop 50).map PromotedOp.orig ++ [] from (List.append_nil _).symm]
      refine bufFuncMReaches_of_stepPackOps hWf50 rfl hStep253 fun hWf253 _ => ?_
      have hTerm253 : blk253.term = .br 254 b253Term254Vars := by decide
      simp only [evalPromotedOps, hTerm253, evalPromotedTerm]
      refine BufFuncMReaches.ret ⟨rfl, ?_, ?_⟩
      · congr 1
        have hM : envGetList (e253.map (PackVal.eval dstC)) b253Term254Vars =
            (b253Term254Vars.map (packEnvGet e253)).map (PackVal.eval dstC) := by
          simp only [envGetList, List.map_map]
          apply List.map_congr_left
          intro v _; exact envGet_map_packVal dstC e253 v
        rw [hM, hArgs254]
      · intro p hp
        rw [List.mem_reverse] at hp
        have hMem : p ∈ b253Term254Vars.map (packEnvGet e253) := by rw [hArgs254]; exact hp
        rcases List.mem_map.mp hMem with ⟨v, _, rfl⟩
        exact packEnvGet_wf hWf253 v
    · intro nb nvs nrs m1 ⟨hm1, hJmp, hWfArgs⟩
      subst hm1; cases hJmp
      refine BufReachesAux.stepMid 254 (args254.map (PackVal.eval dstC)) regs
        [.init baseU .full (enc128 u0 ++ enc128 u1), .init dstC .full outInit] Stop ?_
        (fun _ _ _ h => h) (fun nb2 nvs2 nrs2 m2 h => BufReachesAux.done nb2 nvs2 nrs2 m2 h)
      have hBlk254 : mlkemV5KyberEnc_l1.blocks[254]? = some blk254 := rfl
      rw [evalPromotedBlockStep_of_eq mlkemV5KyberEnc_l1 kyberEncPlan _ _ _ 254 hBlk254]
      have hOps254P : (promoteBlock kyberEncPlan 254 blk254).ops = blk254.ops.map .orig :=
        promoteBlock_keptAllocaPlan_ops 32992 254 blk254
      rw [hOps254P]
      rw [← List.take_append_drop 55 blk254.ops, List.map_append]
      rw [← List.map_reverse]
      -- Chunk B: `blk254.ops.take 55` via `stepPack254a_eq`!
      have h254aR := Option.map_eq_some_iff.mp (stepPack254a_eq
        a27 a31 a11 a15 a2 a6 a7 a19 a9 a8 a23
        c1 c0 a14 a37 a32 a38 a36 a33 a35 v8 v9 v11 v12 v10
        x8' x9' p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 flagZ
        o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21)
      rcases h254aR with ⟨⟨e254a, outA⟩, hStep254a, h254aInfo⟩
      simp only [Prod.mk.injEq] at h254aInfo
      rcases h254aInfo with ⟨hLen53, hDrop53, hLive53, rfl⟩
      change BufFuncMReaches ([.init baseU .full (enc128 u0 ++ enc128 u1)] ++ [.init dstC .full outInit]) _ _ arm64BufRawSem
      refine bufFuncMReaches_of_stepPackOps hWfArgs rfl hStep254a fun _ _ => ?_
      -- Switch `e254a.map (PackVal.eval dstC)` to `(mkPackPrefix53 ... ++ args254.reverse).map (PackVal.eval dstC)`!
      let b0  : BitVec 128 := Ntt768SimdBase.simdIns16 a14 0 (lane16 c1 3)
      let b1  : BitVec 128 := Ntt768SimdBase.simdIns8 0#128 1 (a15.truncate 8)
      let b2  : BitVec 128 := Ntt768SimdBase.simdIns16 a33 2 (lane16 c0 3)
      let b3  : BitVec 128 := ser11ShiftV11 a32
      let b9  : BitVec 64  := ((a11.truncate 32 >>> 5) &&& 63#32).zeroExtend 64
      let b10 : BitVec 128 := ser11ShiftV11 a35
      let b12 : BitVec 128 := bvInsertBits 0 16 0#128 c0
      let b13 : BitVec 128 := ((a36 &&& v9c).truncate 64).zeroExtend 128
      let b19 : BitVec 64  := ((a15.truncate 32 >>> 5) &&& 63#32).zeroExtend 64
      let b25 : BitVec 64  := (bvInsertBits 0 2 (a27.truncate 32) (a6.truncate 32 >>> 9)).zeroExtend 64
      let b26 : BitVec 128 := Ntt768SimdBase.simdIns8 b3 1 (lane8 b3 4)
      let b27 : BitVec 128 := ser11ShiftV8 a38
      let b28 : BitVec 128 := ser11ShiftV8 b0
      let b29 : BitVec 128 := ((b2 &&& v9c).truncate 64).zeroExtend 128
      let b30 : BitVec 128 := Ntt768SimdBase.simdIns8 b10 1 (lane8 b10 4)
      let b36 : BitVec 64  := (bvInsertBits 0 2 (a31.truncate 32) (a9.truncate 32 >>> 9)).zeroExtend 64
      let b37 : BitVec 128 := bvInsertBits 0 16 0#128 c1
      let b38 : BitVec 128 := ser11ShiftV10 b13
      let b39 : BitVec 128 := Ntt768SimdBase.simdIns8 b12 2 (b9.truncate 8)
      let b40 : BitVec 128 := hwSer11Uzp1_8b b27 c1
      let b41 : BitVec 128 := hwSer11Uzp1_8b b28 c1
      let b42 : BitVec 64  := (lane16 c0 7).zeroExtend 64
      let b43 : BitVec 128 := ((simdZip1_8h a37 b26).truncate 64).zeroExtend 128
      let b44 : BitVec 128 := ser11ShiftV10 b29
      let b49 : BitVec 128 := Ntt768SimdBase.simdIns8 b38 1 (lane8 b38 4)
      let b50 : BitVec 128 := ((simdZip1_8h b1 b30).truncate 64).zeroExtend 128
      let pre53Val : List Val := (e254a.take 53).map (PackVal.eval dstC)
      have hPre53Live : b254MidLiveVars.map (envGet pre53Val) =
          [.v128 b50, .v128 b49, .v128 b44, .v128 b43, .int .w64 b42,
           .v128 b41, .v128 b40, .v128 b39, .v128 b37, .int .w64 b19] := by
        have hTakeGet : ∀ v, v < 53 → envGet pre53Val v = (packEnvGet e254a v).eval dstC := by
          intro v hv
          simp only [pre53Val, envGet, packEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_take_of_lt hv]
          cases e254a[v]? <;> rfl
        have hM : b254MidLiveVars.map (envGet pre53Val) =
            (b254MidLiveVars.map (packEnvGet e254a)).map (PackVal.eval dstC) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro v hv
          have hv53 : v < 53 := by
            simp only [b254MidLiveVars, List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          exact hTakeGet v hv53
        rw [hM, hLive53]
        rfl
      let pre53 := mkPackPrefix53 b50 b49 b44 b43 b41 b40 b39 b37 b42 b19 (envGet pre53Val)
      have hMidEq : (pre53 ++ args254.reverse).map (PackVal.eval dstC) = e254a.map (PackVal.eval dstC) := by
        rw [List.map_append,
          mkPackPrefix53_eval_eq (by dsimp only [pre53Val]; rw [List.length_map]; exact hLen53) hPre53Live,
          ← hDrop53, ← List.map_append, List.take_append_drop]
      rw [← hMidEq]
      have hWfPre53 : PackEnvWf pre53 := by
        intro p hp
        simp only [pre53, mkPackPrefix53, List.mem_ofFn] at hp
        rcases hp with ⟨idx, rfl⟩
        split <;> trivial
      -- Chunk C: `blk254.ops.drop 55` via `stepPack254b_eq`!
      have h254bR := Option.map_eq_some_iff.mp (stepPack254b_eq
        b50 b49 b44 b43 b41 b40 b39 b37 b42 b19
        a27 a31 a11 a15 a2 a6 a7 a19 a9 a8 a23
        c1 c0 a14 a37 a32 a38 a36 a33 a35 v8 v9 v11 v12 v10
        x8' x9' p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 flagZ
        (envGet pre53Val)
        o0 o1 o2 o3 o4 o5 o6 o7 (b25.truncate 8) o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 (b36.truncate 8) o20 o21)
      rcases h254bR with ⟨⟨e254b, outB⟩, hStep254b, h254bInfo⟩
      simp only [Prod.mk.injEq] at h254bInfo
      rcases h254bInfo with ⟨hCond254, hTrue254, hFalse254, rfl⟩
      rw [show (blk254.ops.drop 55).map PromotedOp.orig =
        (blk254.ops.drop 55).map PromotedOp.orig ++ [] from (List.append_nil _).symm]
      refine bufFuncMReaches_of_stepPackOps (packEnvWf_append hWfPre53 hWfArgs) rfl hStep254b fun _ _ => ?_
      have hTerm254 : blk254.term = .condBr 0 253 b254TrueVars 255 b254FalseVars := by decide
      simp only [evalPromotedOps, hTerm254, evalPromotedTerm]
      have hOutEq :
          hwSer11Pack2Mid b50 b49 b44 b43 b41 b40 b39 b37 b42 b19 a2 a7 a8 a19 a23 c0
            (b25.truncate 8) (b36.truncate 8) = outRes := by
        exact hwSer11Pack2_eq_neonSerialize11Bytes c0 c1
          (Ntt1024Ser11Aux.neonCompress8h_11_mask u0) (Ntt1024Ser11Aux.neonCompress8h_11_mask u1)
      rw [hOutEq]
      have hCondEval : envGet (e254b.map (PackVal.eval dstC)) 0 = .bool (!flagZ) := by
        rw [envGet_map_packVal, hCond254]; rfl
      rw [hCondEval]
      have hFlagIff : (!flagZ) = decide (c + 1 < 16) := by
        simp only [flagZ]; cases h : decide (c + 1 = 16) <;> simp_all; omega
      by_cases hLt : c + 1 < 16
      · have hT : (!flagZ) = true := by rw [hFlagIff]; simp [hLt]
        simp only [Val.asBool, hT, ↓reduceIte]
        refine BufFuncMReaches.ret ?_
        dsimp only [Stop]
        refine ⟨rfl, ?_⟩
        simp only [hLt, ↓reduceIte]
        congr 1
        have hM : envGetList (e254b.map (PackVal.eval dstC)) b254TrueVars =
            (b254TrueVars.map (packEnvGet e254b)).map (PackVal.eval dstC) := by
          simp only [envGetList, List.map_map]
          apply List.map_congr_left
          intro v _; exact envGet_map_packVal dstC e254b v
        rw [hM, hTrue254]
        rfl
      · have hF : (!flagZ) = false := by rw [hFlagIff]; simp [hLt]
        simp only [Val.asBool, hF, Bool.false_eq_true, ↓reduceIte]
        refine BufFuncMReaches.ret ?_
        dsimp only [Stop]
        refine ⟨rfl, ?_⟩
        simp only [hLt, ↓reduceIte]
        congr 1
        have hM : envGetList (e254b.map (PackVal.eval dstC)) b254FalseVars =
            (b254FalseVars.map (packEnvGet e254b)).map (PackVal.eval dstC) := by
          simp only [envGetList, List.map_map]
          apply List.map_congr_left
          intro v _; exact envGet_map_packVal dstC e254b v
        rw [hM, hFalse254]
        rfl
  have hPre :
      (ptsTo baseU .full (enc128 u0 ++ enc128 u1) ∗ ptsTo dstC .full outInit ∗ F) ⊢
      (interpBufMem arm64V4Arch.logic
        [.init baseU .full (enc128 u0 ++ enc128 u1), .init dstC .full outInit] ∗ F) := by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; sep_perm
  refine Entails.trans hPre ?_
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_kyberEnc hReach ?_
    (fun _ _ _ h => by rcases h with ⟨_, h2⟩; split at h2 <;> cases h2)
  intro nb nvs regs' mEnd ⟨hmEnd, hOut⟩
  subst hmEnd
  have hPost :
      (interpBufMem arm64V4Arch.logic
        [.init baseU .full (enc128 u0 ++ enc128 u1), .init dstC .full outRes] ∗ F) ⊢
      (ptsTo baseU .full (enc128 u0 ++ enc128 u1) ∗ ptsTo dstC .full outRes ∗ F) := by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; sep_perm
  by_cases hLt : c + 1 < 16
  · simp only [hLt, ↓reduceIte] at hOut ⊢
    cases hOut
    exact Entails.trans hPost (by simpa only [hLt, ↓reduceIte] using hNext)
  · simp only [hLt, ↓reduceIte] at hOut ⊢
    cases hOut
    exact Entails.trans hPost (by simpa only [hLt, ↓reduceIte] using hNext)

private theorem bv_add_nat_bound_of_ab {ab0 : BitVec 64} {off len : Nat}
    (hAb : ab0.toNat + 32992 ≤ 2 ^ 64) (hRange : off + len ≤ 32992) :
    (ab0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  by_cases hZero : len = 0
  · subst hZero
    have := (ab0 + BitVec.ofNat 64 off).isLt
    omega
  · have hOffLt : off < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOffLt, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem b253_b254_loop
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {x29Val : BitVec 64} {i : Nat}
    {v8 v9 v11 v12 v10 : BitVec 128} (hConsts : KencSer11Consts v8 v9 v11 v12 v10)
    {uPoly : Poly16} {out0 : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hAb : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hOutLen : out0.length = 352)
    (hNext :
      (ptsTo (ab 0 + 28896#64) .full (poly16ToBytes uPoly) ∗
       ptsTo (ab 0 + 32336#64) .full (ser11PolyBytes uPoly) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 255
        (kencB252Args (ab 0) x29Val i v8 v9 v11 v12 v10) regs) :
    (ptsTo (ab 0 + 28896#64) .full (poly16ToBytes uPoly) ∗
     ptsTo (ab 0 + 32336#64) .full out0 ∗ F) ⊢
    arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 253
      (kencB253Args (ab 0) x29Val i 0 v8 v9 v11 v12 v10) regs := by
  let chunkFn : Nat → List (BitVec 8) := fun c =>
    byteEncodeChunkVec 11
      (neonCompress8h 11 (PolyVec128 uPoly ⟨2 * (c % 16), by omega⟩))
      (neonCompress8h 11 (PolyVec128 uPoly ⟨2 * (c % 16) + 1, by omega⟩))
  have hChunkLen : ∀ c, (chunkFn c).length = 22 := by
    intro c
    dsimp only [chunkFn]
    rw [← neonSerialize11Bytes_eq]
    simp [neonSerialize11Bytes, neonSerialize11Half]
  have hVaU : (ab 0 + 28896#64).toNat + (poly16ToBytes uPoly).length ≤ 2 ^ 64 := by
    rw [Encaps2Defs.poly16ToBytes_length, show (28896#64 : BitVec 64) = BitVec.ofNat 64 28896 from rfl]
    exact bv_add_nat_bound_of_ab hAb (by omega)
  have hAux : ∀ rem c (outCur : List (BitVec 8)),
      c < 16 → c + rem = 16 → outCur.length = 352 →
      outCur.take (22 * c) = chunkPrefixBytes chunkFn c →
      (ptsTo (ab 0 + 28896#64) .full (poly16ToBytes uPoly) ∗
       ptsTo (ab 0 + 32336#64) .full outCur ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 253
        (kencB253Args (ab 0) x29Val i c v8 v9 v11 v12 v10) regs := by
    intro rem
    induction rem with
    | zero => intro c _ hc hSum; omega
    | succ rem ih =>
        intro c outCur hc hSum hLenCur hPrefCur
        have hVaOut : (ab 0 + 32336#64).toNat + outCur.length ≤ 2 ^ 64 := by
          rw [hLenCur, show (32336#64 : BitVec 64) = BitVec.ofNat 64 32336 from rfl]
          exact bv_add_nat_bound_of_ab hAb (by omega)
        let u0 : BitVec 128 := PolyVec128 uPoly ⟨2 * c, by omega⟩
        let u1 : BitVec 128 := PolyVec128 uPoly ⟨2 * c + 1, by omega⟩
        have hUSlice : ((poly16ToBytes uPoly).drop (32 * c)).take 32 = enc128 u0 ++ enc128 u1 :=
          poly16ToBytes_drop_take32 uPoly hc
        have hUAddr : (ab 0 + 28896#64) + BitVec.ofNat 64 (32 * c) =
            ab 0 + BitVec.ofNat 64 (28896 + 32 * c) := by
          rw [BitVec.add_assoc]; apply congrArg (ab 0 + ·)
          rw [show (28896#64 : BitVec 64) = BitVec.ofNat 64 28896 from rfl, ← BitVec.ofNat_add]
        have hOAddr : (ab 0 + 32336#64) + BitVec.ofNat 64 (22 * c) =
            ab 0 + BitVec.ofNat 64 (32336 + 22 * c) := by
          rw [BitVec.add_assoc]; apply congrArg (ab 0 + ·)
          rw [show (32336#64 : BitVec 64) = BitVec.ofNat 64 32336 from rfl, ← BitVec.ofNat_add]
        have hFocusU := ptsTo_focus_slice (base := ab 0 + 28896#64) (dq := .full)
          (bs := poly16ToBytes uPoly) (32 * c) 32 (by omega)
          (by rw [Encaps2Defs.poly16ToBytes_length]; omega) hVaU
        rw [hUAddr, hUSlice] at hFocusU
        have hFocusO := ptsTo_focus_slice (base := ab 0 + 32336#64) (dq := .full)
          (bs := outCur) (22 * c) 22 (by omega) (by omega) hVaOut
        rw [hOAddr] at hFocusO
        let F_inner : SepProp :=
          ptsTo (ab 0 + 28896#64) .full ((poly16ToBytes uPoly).take (32 * c)) ∗
          ptsTo ((ab 0 + 28896#64) + BitVec.ofNat 64 (32 * c + 32)) .full
            ((poly16ToBytes uPoly).drop (32 * c + 32)) ∗
          ptsTo (ab 0 + 32336#64) .full (outCur.take (22 * c)) ∗
          ptsTo ((ab 0 + 32336#64) + BitVec.ofNat 64 (22 * c + 22)) .full
            (outCur.drop (22 * c + 22)) ∗ F
        have hSplitPre :
            (ptsTo (ab 0 + 28896#64) .full (poly16ToBytes uPoly) ∗
             ptsTo (ab 0 + 32336#64) .full outCur ∗ F) ⊢
            (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 32 * c)) .full (enc128 u0 ++ enc128 u1) ∗
             ptsTo (ab 0 + BitVec.ofNat 64 (32336 + 22 * c)) .full ((outCur.drop (22 * c)).take 22) ∗
             F_inner) := by
          rw [hFocusU, hFocusO]; dsimp only [F_inner]; sep_perm
        refine Entails.trans hSplitPre ?_
        refine b253_b254_iter_step hc hConsts
          (by rw [List.length_take, List.length_drop, hLenCur]; omega) ?_
        have hOutChunk : neonSerialize11Bytes (neonCompress8h 11 u0) (neonCompress8h 11 u1) = chunkFn c := by
          rw [neonSerialize11Bytes_eq]
          simp only [chunkFn, Nat.mod_eq_of_lt hc, u0, u1]
        rw [hOutChunk]
        let outNext := outCur.take (22 * c) ++ chunkFn c ++ outCur.drop (22 * c + 22)
        have hLenNext : outNext.length = 352 := by
          simp only [outNext, List.length_append, List.length_take, List.length_drop, hChunkLen, hLenCur]
          omega
        have hUnfocusO :
            (ptsTo (ab 0 + 32336#64) .full (outCur.take (22 * c)) ∗
             ptsTo (ab 0 + BitVec.ofNat 64 (32336 + 22 * c)) .full (chunkFn c) ∗
             ptsTo ((ab 0 + 32336#64) + BitVec.ofNat 64 (22 * c + 22)) .full
               (outCur.drop (22 * c + 22))) =
            ptsTo (ab 0 + 32336#64) .full outNext := by
          have hL1 : (outCur.take (22 * c)).length = 22 * c := by rw [List.length_take, hLenCur]; omega
          have hL2 : (chunkFn c).length = 22 := hChunkLen c
          have hL3 : (outCur.drop (22 * c + 22)).length = 352 - (22 * c + 22) := by
            rw [List.length_drop, hLenCur]
          have hUnf := ptsTo_unfocus_slice (base := ab 0 + 32336#64) (dq := .full)
            (pre := outCur.take (22 * c)) (mid := chunkFn c) (suf := outCur.drop (22 * c + 22))
            (by rw [hL1, hL2, hL3, show (32336#64 : BitVec 64) = BitVec.ofNat 64 32336 from rfl]
                exact bv_add_nat_bound_of_ab hAb (by omega))
          rw [hL1, hL2, hOAddr] at hUnf
          exact hUnf
        have hRejoin :
            (ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 32 * c)) .full (enc128 u0 ++ enc128 u1) ∗
             ptsTo (ab 0 + BitVec.ofNat 64 (32336 + 22 * c)) .full (chunkFn c) ∗ F_inner) ⊢
            (ptsTo (ab 0 + 28896#64) .full (poly16ToBytes uPoly) ∗
             ptsTo (ab 0 + 32336#64) .full outNext ∗ F) := by
          rw [hFocusU, ← hUnfocusO]; dsimp only [F_inner]; sep_perm
        refine Entails.trans hRejoin ?_
        have hPrefNext : outNext.take (22 * (c + 1)) = chunkPrefixBytes chunkFn (c + 1) := by
          have hL1 : (outCur.take (22 * c) ++ chunkFn c).length = 22 * (c + 1) := by
            rw [List.length_append, List.length_take, hLenCur, hChunkLen]; omega
          have hTk : outNext.take (22 * (c + 1)) = outCur.take (22 * c) ++ chunkFn c := by
            dsimp only [outNext]
            simpa only [hL1] using List.take_left' (l₁ := outCur.take (22 * c) ++ chunkFn c)
              (l₂ := outCur.drop (22 * c + 22)) rfl
          rw [hTk, hPrefCur, chunkPrefixBytes_succ]
        cases rem with
        | zero =>
            have hC15 : c = 15 := by omega
            have hNotLt : ¬ (c + 1 < 16) := by omega
            simp only [hNotLt, ↓reduceIte]
            have hOutFinal : outNext = ser11PolyBytes uPoly := by
              have hEq := hPrefNext
              rw [show 22 * (c + 1) = 352 by omega, show c + 1 = 16 by omega] at hEq
              rw [List.take_of_length_le (by omega)] at hEq
              exact hEq
            rw [hOutFinal]
            exact hNext
        | succ rem' =>
            have hLt : c + 1 < 16 := by omega
            simp only [hLt, ↓reduceIte]
            exact ih (c + 1) outNext hLt (by omega) hLenNext hPrefNext
  exact hAux 16 0 out0 (by omega) rfl hOutLen rfl

private theorem b251_b255_iter
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {x29Val : BitVec 64} {i : Nat} (hi : i < 4)
    {v8 v9 v11 v12 v10 : BitVec 128} (hConsts : KencSer11Consts v8 v9 v11 v12 v10)
    {uPoly : Poly16} {s28896 s31456 s31984 s32336 ctDst : List (BitVec 8)}
    {regs : RegEnv} {F : SepProp}
    (hCalls : KyberEncReencUCallsOk envCtx)
    (hAb : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hS28Len : s28896.length = 520) (hS31Len : s31456.length = 520)
    (hS319Len : s31984.length = 352) (hS323Len : s32336.length = 352) (hCtLen : ctDst.length = 352)
    (hNext : ∀ v8' v9' v11' v12' v10' : BitVec 128, KencSer11Consts v8' v9' v11' v12' v10' →
      ∀ s28896' s31456' s31984' s32336' : List (BitVec 8),
        s28896'.length = 520 → s31456'.length = 520 →
        s31984'.length = 352 → s32336'.length = 352 →
        (ptsTo (ab 0 + BitVec.ofNat 64 (12896 + 512 * i)) .full (poly16ToBytes uPoly) ∗
         ptsTo (ab 0 + 2416#64) .full kencSer11ConstStack ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (23152 + 352 * i)) .full (ser11PolyBytes uPoly) ∗
         ptsTo (ab 0 + 28896#64) .full s28896' ∗
         ptsTo (ab 0 + 31456#64) .full s31456' ∗
         ptsTo (ab 0 + 31984#64) .full s31984' ∗
         ptsTo (ab 0 + 32336#64) .full s32336' ∗ F) ⊢
        (if i + 1 < 4 then
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 251
            (kencB251Args (ab 0) x29Val (i + 1) v8' v9' v11' v12' v10') regs
         else
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 256
            [.int .w64 (ab 0 + 10800#64), .int .w64 x29Val] regs)) :
    (ptsTo (ab 0 + BitVec.ofNat 64 (12896 + 512 * i)) .full (poly16ToBytes uPoly) ∗
     ptsTo (ab 0 + 2416#64) .full kencSer11ConstStack ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (23152 + 352 * i)) .full ctDst ∗
     ptsTo (ab 0 + 28896#64) .full s28896 ∗
     ptsTo (ab 0 + 31456#64) .full s31456 ∗
     ptsTo (ab 0 + 31984#64) .full s31984 ∗
     ptsTo (ab 0 + 32336#64) .full s32336 ∗ F) ⊢
    arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 251
      (kencB251Args (ab 0) x29Val i v8 v9 v11 v12 v10) regs := by
  have hSerLen : (ser11PolyBytes uPoly).length = 352 := by
    have hL : ∀ n, (chunkPrefixBytes (fun c =>
        byteEncodeChunkVec 11
          (neonCompress8h 11 (PolyVec128 uPoly ⟨2 * (c % 16), by omega⟩))
          (neonCompress8h 11 (PolyVec128 uPoly ⟨2 * (c % 16) + 1, by omega⟩))) n).length = 22 * n := by
      intro n
      induction n with
      | zero => rfl
      | succ k ih =>
          rw [chunkPrefixBytes_succ, List.length_append, ih, ← neonSerialize11Bytes_eq]
          simp [neonSerialize11Bytes, neonSerialize11Half]; omega
    exact hL 16
  refine Entails.trans (by sep_perm)
    (b251_step hi hConsts hCalls hAb (Encaps2Defs.poly16ToBytes_length uPoly) hS28Len hS31Len
      fun v8a v9a v11a v12a v10a hConstsA s29408' s31456' h294Len h314Len => ?_)
  refine Entails.trans (by sep_perm) (b252_step (s32336 := s32336) hS323Len ?_)
  refine Entails.trans (by sep_perm)
    (b253_b254_loop (uPoly := uPoly) (out0 := List.replicate 352 0#8) hConstsA hAb List.length_replicate ?_)
  refine Entails.trans (by sep_perm)
    (b255_step hi hConstsA hCalls hAb hSerLen hS319Len hCtLen
      fun v8' v9' v11' v12' v10' hConsts' => ?_)
  -- Rejoin `[28896..29408)` (512 B) + `[29408..29416)` (8 B) back into 520 B at `28896`!
  have h29408 : (ab 0 + 28896#64) + BitVec.ofNat 64 (poly16ToBytes uPoly).length = ab 0 + 29408#64 := by
    rw [Encaps2Defs.poly16ToBytes_length, BitVec.add_assoc]; apply congrArg (ab 0 + ·)
    rw [show (28896#64 : BitVec 64) = BitVec.ofNat 64 28896 from rfl, ← BitVec.ofNat_add]
  have hJoin28 : (ptsTo (ab 0 + 28896#64) .full (poly16ToBytes uPoly) ∗
      ptsTo (ab 0 + 29408#64) .full s29408') =
      ptsTo (ab 0 + 28896#64) .full (poly16ToBytes uPoly ++ s29408') := by
    rw [← h29408]
    exact (ptsTo_append (by rw [Encaps2Defs.poly16ToBytes_length, h294Len]; omega)).symm
  have hLen28' : (poly16ToBytes uPoly ++ s29408').length = 520 := by
    rw [List.length_append, Encaps2Defs.poly16ToBytes_length, h294Len]
  refine Entails.trans ?_
    (hNext v8' v9' v11' v12' v10' hConsts' (poly16ToBytes uPoly ++ s29408') s31456'
      (ser11PolyBytes uPoly) (ser11PolyBytes uPoly) hLen28' h314Len hSerLen hSerLen)
  rw [← hJoin28]; sep_perm

private theorem b251_b255_loop
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {x29Val : BitVec 64}
    {v8 v9 v11 v12 v10 : BitVec 128} (hConsts : KencSer11Consts v8 v9 v11 v12 v10)
    {u : Fin 4 → Poly16} {ct1In s28896 s31456 s31984 s32336 : List (BitVec 8)}
    {regs : RegEnv} {F : SepProp}
    (hCalls : KyberEncReencUCallsOk envCtx)
    (hAb : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hCtLen : ct1In.length = 1408)
    (hS28Len : s28896.length = 520) (hS31Len : s31456.length = 520)
    (hS319Len : s31984.length = 352) (hS323Len : s32336.length = 352)
    (hNext : ∀ s28896' s31456' s31984' s32336' : List (BitVec 8),
      s28896'.length = 520 → s31456'.length = 520 →
      s31984'.length = 352 → s32336'.length = 352 →
      (ptsTo (ab 0 + 12896#64) .full
         (poly16ToBytes (u 0) ++ poly16ToBytes (u 1) ++ poly16ToBytes (u 2) ++ poly16ToBytes (u 3)) ∗
       ptsTo (ab 0 + 2416#64) .full kencSer11ConstStack ∗
       ptsTo (ab 0 + 23152#64) .full
         (ser11PolyBytes (u 0) ++ ser11PolyBytes (u 1) ++ ser11PolyBytes (u 2) ++ ser11PolyBytes (u 3)) ∗
       ptsTo (ab 0 + 28896#64) .full s28896' ∗
       ptsTo (ab 0 + 31456#64) .full s31456' ∗
       ptsTo (ab 0 + 31984#64) .full s31984' ∗
       ptsTo (ab 0 + 32336#64) .full s32336' ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 256
        [.int .w64 (ab 0 + 10800#64), .int .w64 x29Val] regs) :
    (ptsTo (ab 0 + 12896#64) .full
       (poly16ToBytes (u 0) ++ poly16ToBytes (u 1) ++ poly16ToBytes (u 2) ++ poly16ToBytes (u 3)) ∗
     ptsTo (ab 0 + 2416#64) .full kencSer11ConstStack ∗
     ptsTo (ab 0 + 23152#64) .full ct1In ∗
     ptsTo (ab 0 + 28896#64) .full s28896 ∗
     ptsTo (ab 0 + 31456#64) .full s31456 ∗
     ptsTo (ab 0 + 31984#64) .full s31984 ∗
     ptsTo (ab 0 + 32336#64) .full s32336 ∗ F) ⊢
    arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 251
      (kencB251Args (ab 0) x29Val 0 v8 v9 v11 v12 v10) regs := by
  have hSerLen : ∀ k : Fin 4, (ser11PolyBytes (u k)).length = 352 := by
    intro k
    have hL : ∀ n, (chunkPrefixBytes (fun c =>
        byteEncodeChunkVec 11
          (neonCompress8h 11 (PolyVec128 (u k) ⟨2 * (c % 16), by omega⟩))
          (neonCompress8h 11 (PolyVec128 (u k) ⟨2 * (c % 16) + 1, by omega⟩))) n).length = 22 * n := by
      intro n
      induction n with
      | zero => rfl
      | succ m ih =>
          rw [chunkPrefixBytes_succ, List.length_append, ih, ← neonSerialize11Bytes_eq]
          simp [neonSerialize11Bytes, neonSerialize11Half]; omega
    exact hL 16
  have hSplit4 : ∀ (baseOff w : Nat) (b0 b1 b2 b3 : List (BitVec 8)),
      b0.length = w → b1.length = w → b2.length = w → b3.length = w →
      baseOff + 4 * w ≤ 32992 →
      ptsTo (ab 0 + BitVec.ofNat 64 baseOff) .full (b0 ++ b1 ++ b2 ++ b3) =
      (ptsTo (ab 0 + BitVec.ofNat 64 (baseOff + w * 0)) .full b0 ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (baseOff + w * 1)) .full b1 ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (baseOff + w * 2)) .full b2 ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (baseOff + w * 3)) .full b3) := by
    intro baseOff w b0 b1 b2 b3 h0 h1 h2 h3 hBnd
    have hAddr : ∀ k,
        (ab 0 + BitVec.ofNat 64 baseOff) + BitVec.ofNat 64 (k * w) =
        ab 0 + BitVec.ofNat 64 (baseOff + w * k) := by
      intro k
      rw [BitVec.add_assoc]; apply congrArg (ab 0 + ·)
      rw [← BitVec.ofNat_add]; apply congrArg (BitVec.ofNat 64); rw [Nat.mul_comm]
    have hLen3 : (b0 ++ b1 ++ b2).length = 3 * w := by simp only [List.length_append, h0, h1, h2]; omega
    have hLen2 : (b0 ++ b1).length = 2 * w := by simp only [List.length_append, h0, h1]; omega
    have hLen1 : b0.length = 1 * w := by omega
    have hS1 := ptsTo_append (addr := ab 0 + BitVec.ofNat 64 baseOff) (dq := .full)
      (bs1 := b0 ++ b1 ++ b2) (bs2 := b3) (by rw [hLen3, h3]; omega)
    have hS2 := ptsTo_append (addr := ab 0 + BitVec.ofNat 64 baseOff) (dq := .full)
      (bs1 := b0 ++ b1) (bs2 := b2) (by rw [hLen2, h2]; omega)
    have hS3 := ptsTo_append (addr := ab 0 + BitVec.ofNat 64 baseOff) (dq := .full)
      (bs1 := b0) (bs2 := b1) (by rw [h0, h1]; omega)
    rw [hS1, hS2, hS3, hLen3, hLen2, hLen1, hAddr 3, hAddr 2, hAddr 1,
      show baseOff + w * 0 = baseOff by omega, sepConj_assoc, sepConj_assoc]
  have hU4 := hSplit4 12896 512
    (poly16ToBytes (u 0)) (poly16ToBytes (u 1)) (poly16ToBytes (u 2)) (poly16ToBytes (u 3))
    (Encaps2Defs.poly16ToBytes_length _) (Encaps2Defs.poly16ToBytes_length _)
    (Encaps2Defs.poly16ToBytes_length _) (Encaps2Defs.poly16ToBytes_length _) (by omega)
  let c0In := ct1In.take 352
  let c1In := (ct1In.drop 352).take 352
  let c2In := (ct1In.drop 704).take 352
  let c3In := ct1In.drop 1056
  have hCtSplitEq : ct1In = c0In ++ c1In ++ c2In ++ c3In := by
    dsimp only [c0In, c1In, c2In, c3In]
    have h1 : ct1In.take 352 ++ (ct1In.drop 352).take 352 = ct1In.take 704 := by
      simpa only [show (704 : Nat) = 352 + 352 from rfl] using (List.take_add (l := ct1In) (i := 352) (j := 352)).symm
    have h2 : ct1In.take 704 ++ (ct1In.drop 704).take 352 = ct1In.take 1056 := by
      simpa only [show (1056 : Nat) = 704 + 352 from rfl] using (List.take_add (l := ct1In) (i := 704) (j := 352)).symm
    rw [h1, h2, List.take_append_drop]
  have hCIn4 := hSplit4 23152 352 c0In c1In c2In c3In
    (by simp [c0In, hCtLen]) (by simp [c1In, hCtLen])
    (by simp [c2In, hCtLen]) (by simp [c3In, hCtLen]) (by omega)
  have hCOut4 := hSplit4 23152 352
    (ser11PolyBytes (u 0)) (ser11PolyBytes (u 1)) (ser11PolyBytes (u 2)) (ser11PolyBytes (u 3))
    (hSerLen 0) (hSerLen 1) (hSerLen 2) (hSerLen 3) (by omega)
  rw [show (12896#64 : BitVec 64) = BitVec.ofNat 64 12896 from rfl,
      show (23152#64 : BitVec 64) = BitVec.ofNat 64 23152 from rfl]
  rw [hU4, hCtSplitEq, hCIn4]
  -- Iteration i = 0
  refine Entails.trans (by sep_perm)
    (b251_b255_iter (i := 0) (by omega) hConsts (uPoly := u 0) (ctDst := c0In) hCalls hAb hS28Len hS31Len hS319Len hS323Len
      (by simp [c0In, hCtLen]) fun v8_1 v9_1 v11_1 v12_1 v10_1 hC1 s28_1 s31_1 s319_1 s323_1 h28_1 h31_1 h319_1 h323_1 => ?_)
  simp only [show (0 + 1 < 4) by omega, ↓reduceIte]
  -- Iteration i = 1
  refine Entails.trans (by sep_perm)
    (b251_b255_iter (i := 1) (by omega) hC1 (uPoly := u 1) (ctDst := c1In) hCalls hAb h28_1 h31_1 h319_1 h323_1
      (by simp [c1In, hCtLen]) fun v8_2 v9_2 v11_2 v12_2 v10_2 hC2 s28_2 s31_2 s319_2 s323_2 h28_2 h31_2 h319_2 h323_2 => ?_)
  simp only [show (1 + 1 < 4) by omega, ↓reduceIte]
  -- Iteration i = 2
  refine Entails.trans (by sep_perm)
    (b251_b255_iter (i := 2) (by omega) hC2 (uPoly := u 2) (ctDst := c2In) hCalls hAb h28_2 h31_2 h319_2 h323_2
      (by simp [c2In, hCtLen]) fun v8_3 v9_3 v11_3 v12_3 v10_3 hC3 s28_3 s31_3 s319_3 s323_3 h28_3 h31_3 h319_3 h323_3 => ?_)
  simp only [show (2 + 1 < 4) by omega, ↓reduceIte]
  -- Iteration i = 3
  refine Entails.trans (by sep_perm)
    (b251_b255_iter (i := 3) (by omega) hC3 (uPoly := u 3) (ctDst := c3In) hCalls hAb h28_3 h31_3 h319_3 h323_3
      (by simp [c3In, hCtLen]) fun _ _ _ _ _ _ s28_4 s31_4 s319_4 s323_4 h28_4 h31_4 h319_4 h323_4 => ?_)
  simp only [show ¬ (3 + 1 < 4) by omega, ↓reduceIte]
  refine Entails.trans ?_ (hNext s28_4 s31_4 s319_4 s323_4 h28_4 h31_4 h319_4 h323_4)
  rw [show (12896#64 : BitVec 64) = BitVec.ofNat 64 12896 from rfl,
      show (23152#64 : BitVec 64) = BitVec.ofNat 64 23152 from rfl, hU4, hCOut4]
  sep_perm

/-! ## 11. Segment-Framing Helpers & Public Phase 5 Theorem (`b211..b255 → b256`) -/

private def ptsToSegs (ab0 : BitVec 64) : Nat → List (Nat × List (BitVec 8)) → SepProp
  | _, [] => emp
  | off, [(_, bs)] => ptsTo (ab0 + BitVec.ofNat 64 off) .full bs
  | off, (w, bs) :: rest => ptsTo (ab0 + BitVec.ofNat 64 off) .full bs ∗ ptsToSegs ab0 (off + w) rest

private def segsBytes : List (Nat × List (BitVec 8)) → List (BitVec 8)
  | [] => []
  | [(_, bs)] => bs
  | (_, bs) :: rest => bs ++ segsBytes rest

private def segsWidthsOk : List (Nat × List (BitVec 8)) → Prop
  | [] => True
  | (w, bs) :: rest => bs.length = w ∧ segsWidthsOk rest

private def segsSum : List (Nat × List (BitVec 8)) → Nat
  | [] => 0
  | (w, _) :: rest => w + segsSum rest

private theorem segsBytes_length {segs : List (Nat × List (BitVec 8))}
    (hW : segsWidthsOk segs) : (segsBytes segs).length = segsSum segs := by
  induction segs with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨w, bs⟩
      cases tl with
      | nil => simp only [segsBytes, segsSum, segsWidthsOk] at hW ⊢; omega
      | cons hd2 tl2 =>
          simp only [segsWidthsOk] at hW
          simp only [segsBytes, segsSum, List.length_append, hW.1, ih hW.2]

private theorem ptsTo_eq_ptsToSegs {ab0 : BitVec 64} {off : Nat}
    {segs : List (Nat × List (BitVec 8))}
    (hNe : segs ≠ []) (hW : segsWidthsOk segs)
    (hRange : off + segsSum segs ≤ 32992) :
    ptsTo (ab0 + BitVec.ofNat 64 off) .full (segsBytes segs) = ptsToSegs ab0 off segs := by
  induction segs generalizing off with
  | nil => exact absurd rfl hNe
  | cons hd tl ih =>
      rcases hd with ⟨w, bs⟩
      cases tl with
      | nil => rfl
      | cons hd2 tl2 =>
          simp only [segsWidthsOk] at hW
          have hSumEq : segsSum ((w, bs) :: hd2 :: tl2) = w + segsSum (hd2 :: tl2) := rfl
          rw [hSumEq] at hRange
          have hRestLen : (segsBytes (hd2 :: tl2)).length = segsSum (hd2 :: tl2) :=
            segsBytes_length hW.2
          have hApp := ptsTo_append (addr := ab0 + BitVec.ofNat 64 off) (dq := .full)
            (bs1 := bs) (bs2 := segsBytes (hd2 :: tl2)) (by rw [hW.1, hRestLen]; omega)
          have hAddr : (ab0 + BitVec.ofNat 64 off) + BitVec.ofNat 64 w = ab0 + BitVec.ofNat 64 (off + w) := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          simp only [segsBytes, ptsToSegs]
          rw [hApp, hW.1, hAddr, ih (by simp) hW.2 (by omega)]

private def sliceSegs (s : List (BitVec 8)) : Nat → List Nat → List (Nat × List (BitVec 8))
  | _, [] => []
  | off, w :: ws => (w, (s.drop off).take w) :: sliceSegs s (off + w) ws

private theorem segsWidthsOk_sliceSegs (s : List (BitVec 8)) (off : Nat) (ws : List Nat)
    (hBnd : off + ws.sum ≤ s.length) : segsWidthsOk (sliceSegs s off ws) := by
  induction ws generalizing off with
  | nil => trivial
  | cons w ws ih =>
      simp only [List.sum_cons] at hBnd
      refine ⟨?_, ih (off + w) (by omega)⟩
      simp only [List.length_take, List.length_drop]; omega

private theorem segsSum_sliceSegs (s : List (BitVec 8)) (off : Nat) (ws : List Nat) :
    segsSum (sliceSegs s off ws) = ws.sum := by
  induction ws generalizing off with
  | nil => rfl
  | cons w ws ih => simp only [sliceSegs, segsSum, List.sum_cons, ih]

private theorem segsBytes_sliceSegs (s : List (BitVec 8)) (off : Nat) (ws : List Nat) :
    segsBytes (sliceSegs s off ws) = (s.drop off).take ws.sum := by
  induction ws generalizing off with
  | nil => simp [sliceSegs, segsBytes]
  | cons w ws ih =>
      cases ws with
      | nil => simp [sliceSegs, segsBytes]
      | cons w2 ws2 =>
          simp only [sliceSegs, segsBytes, List.sum_cons] at ih ⊢
          rw [ih (off + w), ← List.drop_drop, ← List.take_add]

private theorem list_getElem?_append_congr {a a' b b' : List (BitVec 8)} {idx : Nat}
    (hLen : a.length = a'.length)
    (hL : idx < a.length → a[idx]? = a'[idx]?)
    (hR : a.length ≤ idx → b[idx - a.length]? = b'[idx - a.length]?) :
    (a ++ b)[idx]? = (a' ++ b')[idx]? := by
  by_cases h : idx < a.length
  · rw [List.getElem?_append_left h, List.getElem?_append_left (by omega), hL h]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), ← hLen]
    exact hR (by omega)

private theorem list_drop_take_mid {pre mid suf : List (BitVec 8)} {off len : Nat}
    (hPre : pre.length = off) (hMid : mid.length = len) :
    ((pre ++ mid ++ suf).drop off).take len = mid := by
  rw [List.append_assoc, List.drop_append_of_le_length (by omega),
    List.drop_eq_nil_of_le (by omega), List.nil_append,
    List.take_append_of_le_length (by omega), ← hMid, List.take_length]

private theorem ser11PolyBytes_length (p : Poly16) : (ser11PolyBytes p).length = 352 := by
  have hL : ∀ n, (chunkPrefixBytes (fun c =>
      byteEncodeChunkVec 11
        (neonCompress8h 11 (PolyVec128 p ⟨2 * (c % 16), by omega⟩))
        (neonCompress8h 11 (PolyVec128 p ⟨2 * (c % 16) + 1, by omega⟩))) n).length = 22 * n := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
        rw [chunkPrefixBytes_succ, List.length_append, ih, ← neonSerialize11Bytes_eq]
        simp [neonSerialize11Bytes, neonSerialize11Half]; omega
  exact hL 16

private theorem kyberEncB213Args_eq_kencB213Args_zero
    (ab0 zetasPtr x29Val ro38 ro39 : BitVec 64) :
    kyberEncB213Args ab0 zetasPtr x29Val ro38 ro39 =
      kencB213Args ab0 zetasPtr x29Val ro38 ro39 0 := by
  simp only [kyberEncB213Args, kencB213Args, kencV11_eq, kencV23_eq]
  rfl

private def kencSegA (ab0 : BitVec 64) (a : Fin 4 → Fin 4 → Poly16) : SepProp :=
  ptsTo (ab0 + 2608#64) .full (poly16ToBytes (a 0 0)) ∗
  ptsTo (ab0 + 3120#64) .full (poly16ToBytes (a 0 1)) ∗
  ptsTo (ab0 + 3632#64) .full (poly16ToBytes (a 0 2)) ∗
  ptsTo (ab0 + 4144#64) .full (poly16ToBytes (a 0 3)) ∗
  ptsTo (ab0 + 4656#64) .full (poly16ToBytes (a 1 0)) ∗
  ptsTo (ab0 + 5168#64) .full (poly16ToBytes (a 1 1)) ∗
  ptsTo (ab0 + 5680#64) .full (poly16ToBytes (a 1 2)) ∗
  ptsTo (ab0 + 6192#64) .full (poly16ToBytes (a 1 3)) ∗
  ptsTo (ab0 + 6704#64) .full (poly16ToBytes (a 2 0)) ∗
  ptsTo (ab0 + 7216#64) .full (poly16ToBytes (a 2 1)) ∗
  ptsTo (ab0 + 7728#64) .full (poly16ToBytes (a 2 2)) ∗
  ptsTo (ab0 + 8240#64) .full (poly16ToBytes (a 2 3)) ∗
  ptsTo (ab0 + 8752#64) .full (poly16ToBytes (a 3 0)) ∗
  ptsTo (ab0 + 9264#64) .full (poly16ToBytes (a 3 1)) ∗
  ptsTo (ab0 + 9776#64) .full (poly16ToBytes (a 3 2)) ∗
  ptsTo (ab0 + 10288#64) .full (poly16ToBytes (a 3 3))

private def kencSegRE (ab0 : BitVec 64) (r e1 : Fin 4 → Poly16) : SepProp :=
  ptsTo (ab0 + 24768#64) .full (poly16ToBytes (r 0)) ∗
  ptsTo (ab0 + 25280#64) .full (poly16ToBytes (r 1)) ∗
  ptsTo (ab0 + 25792#64) .full (poly16ToBytes (r 2)) ∗
  ptsTo (ab0 + 26304#64) .full (poly16ToBytes (r 3)) ∗
  ptsTo (ab0 + 26816#64) .full (poly16ToBytes (e1 0)) ∗
  ptsTo (ab0 + 27328#64) .full (poly16ToBytes (e1 1)) ∗
  ptsTo (ab0 + 27840#64) .full (poly16ToBytes (e1 2)) ∗
  ptsTo (ab0 + 28352#64) .full (poly16ToBytes (e1 3))

private def kencSegUZero (ab0 : BitVec 64) : SepProp :=
  ptsTo (ab0 + 28896#64) .full (List.replicate 512 0#8) ∗
  ptsTo (ab0 + 29408#64) .full (List.replicate 512 0#8) ∗
  ptsTo (ab0 + 29920#64) .full (List.replicate 512 0#8) ∗
  ptsTo (ab0 + 30432#64) .full (List.replicate 512 0#8)

private def kencSegU (ab0 : BitVec 64) (u : Fin 4 → Poly16) : SepProp :=
  ptsTo (ab0 + 28896#64) .full (poly16ToBytes (u 0)) ∗
  ptsTo (ab0 + 29408#64) .full (poly16ToBytes (u 1)) ∗
  ptsTo (ab0 + 29920#64) .full (poly16ToBytes (u 2)) ∗
  ptsTo (ab0 + 30432#64) .full (poly16ToBytes (u 3))

private def kencRo213 (envCtx : Arm64EnvCtx) (zetasPtr : BitVec 64) (dqZ : Dfrac) : SepProp :=
  ptsTo zetasPtr dqZ lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
  ptsTo (envCtx.symAddr 38) .discarded cst16_off2720Atom.bytes ∗
  ptsTo (envCtx.symAddr 39) .discarded cst16_off2730Atom.bytes

private theorem b213_b249_loop_grouped
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetasPtr x29Val : BitVec 64} {dqZ : Dfrac}
    {a : Fin 4 → Fin 4 → Poly16} {r e1 : Fin 4 → Poly16}
    {sBytes sp2000 sp2032 sp2064 slotBs : List (BitVec 8)}
    {regs : RegEnv} {F : SepProp}
    (hAb : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hZva : zetasPtr.toNat + 256 ≤ 2 ^ 64)
    (hSLen : sBytes.length = 512)
    (hSp2000Len : sp2000.length = 16)
    (hSp2032Len : sp2032.length = 16)
    (hSp2064Len : sp2064.length = 400)
    (hSlotLen : slotBs.length = 8)
    (hNext : ∀ sEnd sp2000' sp2032' sp2064' slotBs' : List (BitVec 8),
      sEnd.length = 512 → sp2000'.length = 16 → sp2032'.length = 16 →
      sp2064'.length = 400 → slotBs'.length = 8 →
      sp2000' = cst16_off2720Atom.bytes → sp2032' = cst16_off2730Atom.bytes →
      let u := fun i : Fin 4 => kyberEncUPoly (a i 0) (a i 1) (a i 2) (a i 3) (r 0) (r 1) (r 2) (r 3) (e1 i)
      (kencSegA (ab 0) a ∗ kencSegRE (ab 0) r e1 ∗ kencSegU (ab 0) u ∗
       ptsTo (ab 0 + 12880#64) .full sEnd ∗
       ptsTo (ab 0 + 2000#64) .full sp2000' ∗
       ptsTo (ab 0 + 2032#64) .full sp2032' ∗
       ptsTo (ab 0 + 2064#64) .full sp2064' ∗
       ptsTo (ab 0 + 2464#64) .full slotBs' ∗
       kencRo213 envCtx zetasPtr dqZ ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 250
        [.int .w64 (ab 0 + 10800#64), .int .w64 x29Val] regs) :
    (kencSegA (ab 0) a ∗ kencSegRE (ab 0) r e1 ∗ kencSegUZero (ab 0) ∗
     ptsTo (ab 0 + 12880#64) .full sBytes ∗
     ptsTo (ab 0 + 2000#64) .full sp2000 ∗
     ptsTo (ab 0 + 2032#64) .full sp2032 ∗
     ptsTo (ab 0 + 2064#64) .full sp2064 ∗
     ptsTo (ab 0 + 2464#64) .full slotBs ∗
     kencRo213 envCtx zetasPtr dqZ ∗ F) ⊢
    arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 213
      (kencB213Args (ab 0) zetasPtr x29Val (envCtx.symAddr 38) (envCtx.symAddr 39) 0) regs := by
  simp only [kencSegA, kencSegRE, kencSegUZero, kencRo213, sepConj_assoc]
  refine b213_b249_loop hAb hZva zetaAtom_bytes_len hSLen hSp2000Len hSp2032Len hSp2064Len hSlotLen ?_
  intro sEnd sp2000' sp2032' sp2064' slotBs' hS h20 h23 h26 hSl h20Eq h23Eq
  have hCont := hNext sEnd sp2000' sp2032' sp2064' slotBs' hS h20 h23 h26 hSl h20Eq h23Eq
  simpa only [kencSegA, kencSegRE, kencSegU, kencRo213, sepConj_assoc] using hCont

private def kencRo250 (envCtx : Arm64EnvCtx) : SepProp :=
  ptsTo (envCtx.symAddr 40) .discarded cst8_off148Atom.bytes ∗
  ptsTo (envCtx.symAddr 41) .discarded cst8_off140Atom.bytes ∗
  ptsTo (envCtx.symAddr 42) .discarded cst8_off138Atom.bytes

private theorem list_getElem?_append_congr_n {a a' b b' : List (BitVec 8)} {idx n : Nat}
    (ha : a.length = n) (ha' : a'.length = n)
    (hL : idx < n → a[idx]? = a'[idx]?)
    (hR : n ≤ idx → b[idx - n]? = b'[idx - n]?) :
    (a ++ b)[idx]? = (a' ++ b')[idx]? := by
  by_cases h : idx < n
  · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega), hL h]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), ha, ha']
    exact hR (by omega)

private def kencWsTop : List Nat :=
  [1488, 992, 10400, 2072, 8200, 1408, 4336, 2048, 512, 520, 8, 704, 304]

private def kencSegsOut (stack w1 w2 w3 w4 w5 w6 : List (BitVec 8)) : List (Nat × List (BitVec 8)) :=
  [ (1488, (stack.drop 0).take 1488), (992, w1),
    (10400, (stack.drop 2480).take 10400), (2072, w2),
    (8200, (stack.drop 14952).take 8200), (1408, w3),
    (4336, (stack.drop 24560).take 4336), (2048, w4),
    (512, (stack.drop 30944).take 512), (520, w5),
    (8, (stack.drop 31976).take 8), (704, w6),
    (304, (stack.drop 32688).take 304) ]

private def kencStackOut (stack w1 w2 w3 w4 w5 w6 : List (BitVec 8)) : List (BitVec 8) :=
  segsBytes (kencSegsOut stack w1 w2 w3 w4 w5 w6)

private theorem kencSegsOut_widthsOk {stack w1 w2 w3 w4 w5 w6 : List (BitVec 8)}
    (hS : stack.length = 32992)
    (hw1 : w1.length = 992) (hw2 : w2.length = 2072) (hw3 : w3.length = 1408)
    (hw4 : w4.length = 2048) (hw5 : w5.length = 520) (hw6 : w6.length = 704) :
    segsWidthsOk (kencSegsOut stack w1 w2 w3 w4 w5 w6) := by
  have hSl : ∀ lo w, lo + w ≤ 32992 → ((stack.drop lo).take w).length = w := fun lo w hb => by
    simp only [List.length_take, List.length_drop, hS]; omega
  exact ⟨hSl 0 1488 (by omega), hw1, hSl 2480 10400 (by omega), hw2,
    hSl 14952 8200 (by omega), hw3, hSl 24560 4336 (by omega), hw4,
    hSl 30944 512 (by omega), hw5, hSl 31976 8 (by omega), hw6,
    hSl 32688 304 (by omega), trivial⟩

private theorem kencStackOut_length {stack w1 w2 w3 w4 w5 w6 : List (BitVec 8)}
    (hS : stack.length = 32992)
    (hw1 : w1.length = 992) (hw2 : w2.length = 2072) (hw3 : w3.length = 1408)
    (hw4 : w4.length = 2048) (hw5 : w5.length = 520) (hw6 : w6.length = 704) :
    (kencStackOut stack w1 w2 w3 w4 w5 w6).length = 32992 :=
  segsBytes_length (kencSegsOut_widthsOk hS hw1 hw2 hw3 hw4 hw5 hw6)

private theorem kencStackOut_ptsTo {ab0 : BitVec 64} {stack w1 w2 w3 w4 w5 w6 : List (BitVec 8)}
    (hS : stack.length = 32992)
    (hw1 : w1.length = 992) (hw2 : w2.length = 2072) (hw3 : w3.length = 1408)
    (hw4 : w4.length = 2048) (hw5 : w5.length = 520) (hw6 : w6.length = 704) :
    ptsToSegs ab0 0 (kencSegsOut stack w1 w2 w3 w4 w5 w6) =
      ptsTo ab0 .full (kencStackOut stack w1 w2 w3 w4 w5 w6) := by
  have h0 := ptsTo_eq_ptsToSegs (ab0 := ab0) (off := 0) (segs := kencSegsOut stack w1 w2 w3 w4 w5 w6)
    (by simp [kencSegsOut]) (kencSegsOut_widthsOk hS hw1 hw2 hw3 hw4 hw5 hw6)
    (by dsimp only [kencSegsOut, segsSum]; omega)
  rw [BitVec.add_zero] at h0
  exact h0.symm

private theorem kencStackOut_slices {stack w1 w2 w3 w4 w5 w6 : List (BitVec 8)}
    (hS : stack.length = 32992)
    (hw1 : w1.length = 992) (hw2 : w2.length = 2072) (hw3 : w3.length = 1408) :
    ((kencStackOut stack w1 w2 w3 w4 w5 w6).drop 1488).take 992 = w1 ∧
    ((kencStackOut stack w1 w2 w3 w4 w5 w6).drop 12880).take 2072 = w2 ∧
    ((kencStackOut stack w1 w2 w3 w4 w5 w6).drop 23152).take 1408 = w3 := by
  have hSl : ∀ lo w, lo + w ≤ 32992 → ((stack.drop lo).take w).length = w := fun lo w hb => by
    simp only [List.length_take, List.length_drop, hS]; omega
  refine ⟨?_, ?_, ?_⟩
  · have hEq : kencStackOut stack w1 w2 w3 w4 w5 w6 =
        ((stack.drop 0).take 1488) ++ w1 ++
        ((stack.drop 2480).take 10400 ++ w2 ++ (stack.drop 14952).take 8200 ++ w3 ++
         (stack.drop 24560).take 4336 ++ w4 ++ (stack.drop 30944).take 512 ++ w5 ++
         (stack.drop 31976).take 8 ++ w6 ++ (stack.drop 32688).take 304) := by
      simp only [kencStackOut, kencSegsOut, segsBytes, List.append_assoc]
    rw [hEq]; exact list_drop_take_mid (hSl 0 1488 (by omega)) hw1
  · have hEq : kencStackOut stack w1 w2 w3 w4 w5 w6 =
        ((stack.drop 0).take 1488 ++ w1 ++ (stack.drop 2480).take 10400) ++ w2 ++
        ((stack.drop 14952).take 8200 ++ w3 ++ (stack.drop 24560).take 4336 ++ w4 ++
         (stack.drop 30944).take 512 ++ w5 ++ (stack.drop 31976).take 8 ++ w6 ++
         (stack.drop 32688).take 304) := by
      simp only [kencStackOut, kencSegsOut, segsBytes, List.append_assoc]
    rw [hEq]
    exact list_drop_take_mid
      (by simp only [List.length_append, hSl 0 1488 (by omega), hw1, hSl 2480 10400 (by omega)]) hw2
  · have hEq : kencStackOut stack w1 w2 w3 w4 w5 w6 =
        ((stack.drop 0).take 1488 ++ w1 ++ (stack.drop 2480).take 10400 ++ w2 ++
          (stack.drop 14952).take 8200) ++ w3 ++
        ((stack.drop 24560).take 4336 ++ w4 ++ (stack.drop 30944).take 512 ++ w5 ++
         (stack.drop 31976).take 8 ++ w6 ++ (stack.drop 32688).take 304) := by
      simp only [kencStackOut, kencSegsOut, segsBytes, List.append_assoc]
    rw [hEq]
    exact list_drop_take_mid
      (by simp only [List.length_append, hSl 0 1488 (by omega), hw1, hSl 2480 10400 (by omega),
            hw2, hSl 14952 8200 (by omega)]) hw3

private theorem kencStackOut_pres {stack w1 w2 w3 w4 w5 w6 : List (BitVec 8)}
    (hS : stack.length = 32992)
    (hw1 : w1.length = 992) (hw2 : w2.length = 2072) (hw3 : w3.length = 1408)
    (hw4 : w4.length = 2048) (hw5 : w5.length = 520) (hw6 : w6.length = 704) :
    ∀ idx < 32992, ¬ kyberEncReencUWritten idx →
      (kencStackOut stack w1 w2 w3 w4 w5 w6)[idx]? = stack[idx]? := by
  have hSl : ∀ lo w, lo + w ≤ 32992 → ((stack.drop lo).take w).length = w := fun lo w hb => by
    simp only [List.length_take, List.length_drop, hS]; omega
  have hTopBytes : segsBytes (sliceSegs stack 0 kencWsTop) = stack := by
    have hSum : kencWsTop.sum = 32992 := by decide
    rw [segsBytes_sliceSegs, hSum, List.drop_zero, ← hS, List.take_length]
  intro idx hIdx hNotW
  conv_rhs => rw [← hTopBytes]
  dsimp only [kencStackOut, kencSegsOut, kencWsTop, sliceSegs, segsBytes]
  simp only [Nat.reduceAdd]
  refine list_getElem?_append_congr_n (hSl 0 1488 (by omega)) (hSl 0 1488 (by omega)) (fun _ => rfl) (fun h0 => ?_)
  refine list_getElem?_append_congr_n hw1 (hSl 1488 992 (by omega))
    (fun h1 => absurd (Or.inl ⟨by omega, by omega⟩) hNotW) (fun h1 => ?_)
  refine list_getElem?_append_congr_n (hSl 2480 10400 (by omega)) (hSl 2480 10400 (by omega)) (fun _ => rfl) (fun h2 => ?_)
  refine list_getElem?_append_congr_n hw2 (hSl 12880 2072 (by omega))
    (fun h3 => absurd (Or.inr (Or.inl ⟨by omega, by omega⟩)) hNotW) (fun h3 => ?_)
  refine list_getElem?_append_congr_n (hSl 14952 8200 (by omega)) (hSl 14952 8200 (by omega)) (fun _ => rfl) (fun h4 => ?_)
  refine list_getElem?_append_congr_n hw3 (hSl 23152 1408 (by omega))
    (fun h5 => absurd (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))) hNotW) (fun h5 => ?_)
  refine list_getElem?_append_congr_n (hSl 24560 4336 (by omega)) (hSl 24560 4336 (by omega)) (fun _ => rfl) (fun h6 => ?_)
  refine list_getElem?_append_congr_n hw4 (hSl 28896 2048 (by omega))
    (fun h7 => absurd (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))) hNotW) (fun h7 => ?_)
  refine list_getElem?_append_congr_n (hSl 30944 512 (by omega)) (hSl 30944 512 (by omega)) (fun _ => rfl) (fun h8 => ?_)
  refine list_getElem?_append_congr_n hw5 (hSl 31456 520 (by omega))
    (fun h9 => absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))) hNotW) (fun h9 => ?_)
  refine list_getElem?_append_congr_n (hSl 31976 8 (by omega)) (hSl 31976 8 (by omega)) (fun _ => rfl) (fun h10 => ?_)
  refine list_getElem?_append_congr_n hw6 (hSl 31984 704 (by omega))
    (fun h11 => absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))) hNotW)
    (fun _ => rfl)

private theorem kencPoly4_slice {p : Fin 4 → List (BitVec 8)} {w : Nat}
    (hLen : ∀ i, (p i).length = w) :
    ∀ i : Fin 4, ((p 0 ++ p 1 ++ p 2 ++ p 3).drop (w * i.val)).take w = p i := by
  intro i
  fin_cases i
  · have hEq : p 0 ++ p 1 ++ p 2 ++ p 3 = [] ++ p 0 ++ (p 1 ++ p 2 ++ p 3) := by
      simp only [List.nil_append, List.append_assoc]
    rw [hEq]; exact list_drop_take_mid (by simp) (hLen 0)
  · have hEq : p 0 ++ p 1 ++ p 2 ++ p 3 = p 0 ++ p 1 ++ (p 2 ++ p 3) := by
      simp only [List.append_assoc]
    rw [hEq]; exact list_drop_take_mid (by simp [hLen 0]) (hLen 1)
  · have hEq : p 0 ++ p 1 ++ p 2 ++ p 3 = (p 0 ++ p 1) ++ p 2 ++ p 3 := by
      simp only [List.append_assoc]
    rw [hEq]; exact list_drop_take_mid (by simp [List.length_append, hLen 0, hLen 1]; omega) (hLen 2)
  · have hEq : p 0 ++ p 1 ++ p 2 ++ p 3 = (p 0 ++ p 1 ++ p 2) ++ p 3 ++ [] := by
      simp only [List.append_nil, List.append_assoc]
    rw [hEq]; exact list_drop_take_mid (by simp [List.length_append, hLen 0, hLen 1, hLen 2]; omega) (hLen 3)

private theorem kencSplit2480 {ab0 : BitVec 64} {stack : List (BitVec 8)}
    {a : Fin 4 → Fin 4 → Poly16}
    (hS : stack.length = 32992)
    (hA : ∀ i j : Fin 4,
      (stack.drop (2608 + 2048 * i.val + 512 * j.val)).take 512 = poly16ToBytes (a i j)) :
    ptsTo (ab0 + 2480#64) .full ((stack.drop 2480).take 10400) =
      (ptsTo (ab0 + 2480#64) .full ((stack.drop 2480).take 128) ∗
       kencSegA ab0 a ∗
       ptsTo (ab0 + 10800#64) .full ((stack.drop 10800).take 2080)) := by
  let wsU2 : List Nat :=
    [128, 512, 512, 512, 512, 512, 512, 512, 512, 512, 512, 512, 512, 512, 512, 512, 512, 2080]
  have hA00 : (stack.drop 2608).take 512 = poly16ToBytes (a 0 0) := hA 0 0
  have hA01 : (stack.drop 3120).take 512 = poly16ToBytes (a 0 1) := hA 0 1
  have hA02 : (stack.drop 3632).take 512 = poly16ToBytes (a 0 2) := hA 0 2
  have hA03 : (stack.drop 4144).take 512 = poly16ToBytes (a 0 3) := hA 0 3
  have hA10 : (stack.drop 4656).take 512 = poly16ToBytes (a 1 0) := hA 1 0
  have hA11 : (stack.drop 5168).take 512 = poly16ToBytes (a 1 1) := hA 1 1
  have hA12 : (stack.drop 5680).take 512 = poly16ToBytes (a 1 2) := hA 1 2
  have hA13 : (stack.drop 6192).take 512 = poly16ToBytes (a 1 3) := hA 1 3
  have hA20 : (stack.drop 6704).take 512 = poly16ToBytes (a 2 0) := hA 2 0
  have hA21 : (stack.drop 7216).take 512 = poly16ToBytes (a 2 1) := hA 2 1
  have hA22 : (stack.drop 7728).take 512 = poly16ToBytes (a 2 2) := hA 2 2
  have hA23 : (stack.drop 8240).take 512 = poly16ToBytes (a 2 3) := hA 2 3
  have hA30 : (stack.drop 8752).take 512 = poly16ToBytes (a 3 0) := hA 3 0
  have hA31 : (stack.drop 9264).take 512 = poly16ToBytes (a 3 1) := hA 3 1
  have hA32 : (stack.drop 9776).take 512 = poly16ToBytes (a 3 2) := hA 3 2
  have hA33 : (stack.drop 10288).take 512 = poly16ToBytes (a 3 3) := hA 3 3
  have h0 := ptsTo_eq_ptsToSegs (ab0 := ab0) (off := 2480) (segs := sliceSegs stack 2480 wsU2)
    (by simp [wsU2, sliceSegs])
    (segsWidthsOk_sliceSegs stack 2480 wsU2 (by rw [hS]; decide))
    (by rw [segsSum_sliceSegs]; decide)
  rw [segsBytes_sliceSegs] at h0
  have hSum : wsU2.sum = 10400 := by decide
  rw [hSum] at h0
  simp only [wsU2, sliceSegs, ptsToSegs, Nat.reduceAdd,
    hA00, hA01, hA02, hA03, hA10, hA11, hA12, hA13,
    hA20, hA21, hA22, hA23, hA30, hA31, hA32, hA33] at h0
  simpa only [kencSegA, sepConj_assoc] using h0

private theorem kencSplit24560 {ab0 : BitVec 64} {stack : List (BitVec 8)}
    {r e1 : Fin 4 → Poly16}
    (hS : stack.length = 32992)
    (hR : ∀ i : Fin 4, (stack.drop (24768 + 512 * i.val)).take 512 = poly16ToBytes (r i))
    (hE1 : ∀ i : Fin 4, (stack.drop (26816 + 512 * i.val)).take 512 = poly16ToBytes (e1 i)) :
    ptsTo (ab0 + 24560#64) .full ((stack.drop 24560).take 4336) =
      (ptsTo (ab0 + 24560#64) .full ((stack.drop 24560).take 208) ∗
       kencSegRE ab0 r e1 ∗
       ptsTo (ab0 + 28864#64) .full ((stack.drop 28864).take 32)) := by
  let wsU6 : List Nat := [208, 512, 512, 512, 512, 512, 512, 512, 512, 32]
  have hR0 : (stack.drop 24768).take 512 = poly16ToBytes (r 0) := hR 0
  have hR1 : (stack.drop 25280).take 512 = poly16ToBytes (r 1) := hR 1
  have hR2 : (stack.drop 25792).take 512 = poly16ToBytes (r 2) := hR 2
  have hR3 : (stack.drop 26304).take 512 = poly16ToBytes (r 3) := hR 3
  have hE10 : (stack.drop 26816).take 512 = poly16ToBytes (e1 0) := hE1 0
  have hE11 : (stack.drop 27328).take 512 = poly16ToBytes (e1 1) := hE1 1
  have hE12 : (stack.drop 27840).take 512 = poly16ToBytes (e1 2) := hE1 2
  have hE13 : (stack.drop 28352).take 512 = poly16ToBytes (e1 3) := hE1 3
  have h0 := ptsTo_eq_ptsToSegs (ab0 := ab0) (off := 24560) (segs := sliceSegs stack 24560 wsU6)
    (by simp [wsU6, sliceSegs])
    (segsWidthsOk_sliceSegs stack 24560 wsU6 (by rw [hS]; decide))
    (by rw [segsSum_sliceSegs]; decide)
  rw [segsBytes_sliceSegs] at h0
  have hSum : wsU6.sum = 4336 := by decide
  rw [hSum] at h0
  simp only [wsU6, sliceSegs, ptsToSegs, Nat.reduceAdd,
    hR0, hR1, hR2, hR3, hE10, hE11, hE12, hE13] at h0
  simpa only [kencSegRE, sepConj_assoc] using h0

private theorem kencReencU_partA
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetasPtr x29Val : BitVec 64} {dqZ : Dfrac} {regs : RegEnv} {F : SepProp}
    {s1488 s2480 s12880 s24560 s28896 e2Bytes : List (BitVec 8)}
    {s2480Lo s10800 s24560Lo s28864 : List (BitVec 8)}
    {a : Fin 4 → Fin 4 → Poly16} {r e1 : Fin 4 → Poly16}
    (hCalls : KyberEncReencUCallsOk envCtx)
    (hSym37 : envCtx.symAddr 37 = zetasPtr + 134#64)
    (hAb : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hZva : zetasPtr.toNat + 256 ≤ 2 ^ 64)
    (h1488Len : s1488.length = 992)
    (h12880Len : s12880.length = 2072)
    (h28896Len : s28896.length = 2048)
    (hE2Len : e2Bytes.length = 512)
    (hE2Take : s12880.take 512 = e2Bytes)
    (h2480Split : ptsTo (ab 0 + 2480#64) .full s2480 =
      (ptsTo (ab 0 + 2480#64) .full s2480Lo ∗ kencSegA (ab 0) a ∗ ptsTo (ab 0 + 10800#64) .full s10800))
    (h24560Split : ptsTo (ab 0 + 24560#64) .full s24560 =
      (ptsTo (ab 0 + 24560#64) .full s24560Lo ∗ kencSegRE (ab 0) r e1 ∗ ptsTo (ab 0 + 28864#64) .full s28864))
    (hNext : ∀ (b2000Lo b2000Hi b12880 b12888 b12896 s14944 : List (BitVec 8)),
      b2000Lo.length = 416 → b2000Hi.length = 64 →
      b12880.length = 8 → b12888.length = 8 → b12896.length = 2048 → s14944.length = 8 →
      b2000Lo.take 16 = cst16_off2720Atom.bytes →
      (b2000Lo.drop 32).take 16 = cst16_off2730Atom.bytes →
      let u := fun i : Fin 4 =>
        kyberEncUPoly (a i 0) (a i 1) (a i 2) (a i 3) (r 0) (r 1) (r 2) (r 3) (e1 i)
      let uBytes :=
        poly16ToBytes (u 0) ++ poly16ToBytes (u 1) ++ poly16ToBytes (u 2) ++ poly16ToBytes (u 3)
      (ptsTo (ab 0 + 1488#64) .full e2Bytes ∗
       ptsTo (ab 0 + 2000#64) .full b2000Lo ∗
       ptsTo (ab 0 + 2416#64) .full b2000Hi ∗
       ptsTo (ab 0 + 12880#64) .full b12880 ∗
       ptsTo (ab 0 + 12888#64) .full b12888 ∗
       ptsTo (ab 0 + 12896#64) .full b12896 ∗
       ptsTo (ab 0 + 14944#64) .full s14944 ∗
       ptsTo (ab 0 + 28896#64) .full uBytes ∗
       ptsTo (ab 0 + 2480#64) .full s2480 ∗
       ptsTo (ab 0 + 24560#64) .full s24560 ∗
       kencRo213 envCtx zetasPtr dqZ ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 250
        [.int .w64 (ab 0 + 10800#64), .int .w64 x29Val] regs) :
    (ptsTo (ab 0 + 1488#64) .full s1488 ∗
     ptsTo (ab 0 + 2480#64) .full s2480 ∗
     ptsTo (ab 0 + 12880#64) .full s12880 ∗
     ptsTo (ab 0 + 24560#64) .full s24560 ∗
     ptsTo (ab 0 + 28896#64) .full s28896 ∗
     kencRo213 envCtx zetasPtr dqZ ∗ F) ⊢
    arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 211
      [.int .w64 zetasPtr, .int .w64 x29Val] regs := by
  have hSl1 : ∀ lo w, lo + w ≤ 992 → ((s1488.drop lo).take w).length = w := fun lo w hb => by
    simp only [List.length_take, List.length_drop, h1488Len]; omega
  have hSl2 : ∀ lo w, lo + w ≤ 2072 → ((s12880.drop lo).take w).length = w := fun lo w hb => by
    simp only [List.length_take, List.length_drop, h12880Len]; omega
  -- Split `s1488` (992 B) and `s12880` (2072 B).
  have hW1Split : ptsTo (ab 0 + 1488#64) .full s1488 =
      (ptsTo (ab 0 + 1488#64) .full ((s1488.drop 0).take 512) ∗
       ptsTo (ab 0 + 2000#64) .full ((s1488.drop 512).take 16) ∗
       ptsTo (ab 0 + 2016#64) .full ((s1488.drop 528).take 16) ∗
       ptsTo (ab 0 + 2032#64) .full ((s1488.drop 544).take 16) ∗
       ptsTo (ab 0 + 2048#64) .full ((s1488.drop 560).take 16) ∗
       ptsTo (ab 0 + 2064#64) .full ((s1488.drop 576).take 400) ∗
       ptsTo (ab 0 + 2464#64) .full ((s1488.drop 976).take 8) ∗
       ptsTo (ab 0 + 2472#64) .full ((s1488.drop 984).take 8)) := by
    have h0 := ptsTo_eq_ptsToSegs (ab0 := ab 0) (off := 1488) (segs := sliceSegs s1488 0 [512, 16, 16, 16, 16, 400, 8, 8])
      (by simp [sliceSegs])
      (segsWidthsOk_sliceSegs s1488 0 [512, 16, 16, 16, 16, 400, 8, 8] (by rw [h1488Len]; decide))
      (by rw [segsSum_sliceSegs]; decide)
    rw [segsBytes_sliceSegs] at h0
    have hSum : ([512, 16, 16, 16, 16, 400, 8, 8] : List Nat).sum = 992 := by decide
    rw [hSum, List.drop_zero, ← h1488Len, List.take_length] at h0
    simpa only [sliceSegs, ptsToSegs, Nat.reduceAdd] using h0
  have hW2Split : ptsTo (ab 0 + 12880#64) .full s12880 =
      (ptsTo (ab 0 + 12880#64) .full e2Bytes ∗
       ptsTo (ab 0 + 13392#64) .full ((s12880.drop 512).take 1552) ∗
       ptsTo (ab 0 + 14944#64) .full ((s12880.drop 2064).take 8)) := by
    have h0 := ptsTo_eq_ptsToSegs (ab0 := ab 0) (off := 12880) (segs := sliceSegs s12880 0 [512, 1552, 8])
      (by simp [sliceSegs])
      (segsWidthsOk_sliceSegs s12880 0 [512, 1552, 8] (by rw [h12880Len]; decide))
      (by rw [segsSum_sliceSegs]; decide)
    rw [segsBytes_sliceSegs] at h0
    have hSum : ([512, 1552, 8] : List Nat).sum = 2072 := by decide
    rw [hSum, List.drop_zero, ← h12880Len, List.take_length] at h0
    simpa only [sliceSegs, ptsToSegs, Nat.reduceAdd, List.drop_zero, hE2Take] using h0
  rw [hW1Split, hW2Split]
  let segGaps : SepProp :=
    ptsTo (ab 0 + 2016#64) .full ((s1488.drop 528).take 16) ∗
    ptsTo (ab 0 + 2048#64) .full ((s1488.drop 560).take 16) ∗
    ptsTo (ab 0 + 2472#64) .full ((s1488.drop 984).take 8)
  have hPack1 :
      ((ptsTo (ab 0 + 1488#64) .full ((s1488.drop 0).take 512) ∗
        ptsTo (ab 0 + 2000#64) .full ((s1488.drop 512).take 16) ∗
        ptsTo (ab 0 + 2016#64) .full ((s1488.drop 528).take 16) ∗
        ptsTo (ab 0 + 2032#64) .full ((s1488.drop 544).take 16) ∗
        ptsTo (ab 0 + 2048#64) .full ((s1488.drop 560).take 16) ∗
        ptsTo (ab 0 + 2064#64) .full ((s1488.drop 576).take 400) ∗
        ptsTo (ab 0 + 2464#64) .full ((s1488.drop 976).take 8) ∗
        ptsTo (ab 0 + 2472#64) .full ((s1488.drop 984).take 8)) ∗
       ptsTo (ab 0 + 2480#64) .full s2480 ∗
       (ptsTo (ab 0 + 12880#64) .full e2Bytes ∗
        ptsTo (ab 0 + 13392#64) .full ((s12880.drop 512).take 1552) ∗
        ptsTo (ab 0 + 14944#64) .full ((s12880.drop 2064).take 8)) ∗
       ptsTo (ab 0 + 24560#64) .full s24560 ∗
       ptsTo (ab 0 + 28896#64) .full s28896 ∗
       kencRo213 envCtx zetasPtr dqZ ∗ F) ⊢
      (ptsTo (ab 0 + 1488#64) .full ((s1488.drop 0).take 512) ∗
       ptsTo (ab 0 + 12880#64) .full e2Bytes ∗
       ptsTo (ab 0 + 28896#64) .full s28896 ∗
       (ptsTo (ab 0 + 2000#64) .full ((s1488.drop 512).take 16) ∗
        ptsTo (ab 0 + 2032#64) .full ((s1488.drop 544).take 16) ∗
        ptsTo (ab 0 + 2064#64) .full ((s1488.drop 576).take 400) ∗
        ptsTo (ab 0 + 2464#64) .full ((s1488.drop 976).take 8) ∗
        ptsTo (ab 0 + 2480#64) .full s2480 ∗
        ptsTo (ab 0 + 24560#64) .full s24560 ∗
        kencRo213 envCtx zetasPtr dqZ ∗
        (segGaps ∗
         ptsTo (ab 0 + 13392#64) .full ((s12880.drop 512).take 1552) ∗
         ptsTo (ab 0 + 14944#64) .full ((s12880.drop 2064).take 8) ∗ F))) := by
    dsimp only [segGaps]; sep_perm
  refine Entails.trans hPack1
    (b211_b212_step hCalls.memset_ok hSym37 hAb (hSl1 0 512 (by omega)) hE2Len h28896Len ?_)
  rw [kyberEncB213Args_eq_kencB213Args_zero]
  have hZeroSplit4 :
      ptsTo (ab 0 + 28896#64) .full (List.replicate 2048 0#8) = kencSegUZero (ab 0) := by
    have hRep : List.replicate 2048 (0#8) =
        segsBytes [(512, List.replicate 512 0#8), (512, List.replicate 512 0#8),
                   (512, List.replicate 512 0#8), (512, List.replicate 512 0#8)] := by
      simp only [segsBytes, ← List.replicate_add]
    rw [hRep]
    simpa only [ptsToSegs, kencSegUZero, Nat.reduceAdd] using ptsTo_eq_ptsToSegs (ab0 := ab 0) (off := 28896)
      (segs := [(512, List.replicate 512 0#8), (512, List.replicate 512 0#8),
                (512, List.replicate 512 0#8), (512, List.replicate 512 0#8)])
      (by simp) (by simp [segsWidthsOk]) (by dsimp only [segsSum]; omega)
  rw [hZeroSplit4, h2480Split, h24560Split]
  have hPack2 :
      (ptsTo (ab 0 + 1488#64) .full e2Bytes ∗
       ptsTo (ab 0 + 12880#64) .full e2Bytes ∗
       kencSegUZero (ab 0) ∗
       (ptsTo (ab 0 + 2000#64) .full ((s1488.drop 512).take 16) ∗
        ptsTo (ab 0 + 2032#64) .full ((s1488.drop 544).take 16) ∗
        ptsTo (ab 0 + 2064#64) .full ((s1488.drop 576).take 400) ∗
        ptsTo (ab 0 + 2464#64) .full ((s1488.drop 976).take 8) ∗
        (ptsTo (ab 0 + 2480#64) .full s2480Lo ∗ kencSegA (ab 0) a ∗ ptsTo (ab 0 + 10800#64) .full s10800) ∗
        (ptsTo (ab 0 + 24560#64) .full s24560Lo ∗ kencSegRE (ab 0) r e1 ∗ ptsTo (ab 0 + 28864#64) .full s28864) ∗
        kencRo213 envCtx zetasPtr dqZ ∗
        (segGaps ∗
         ptsTo (ab 0 + 13392#64) .full ((s12880.drop 512).take 1552) ∗
         ptsTo (ab 0 + 14944#64) .full ((s12880.drop 2064).take 8) ∗ F))) ⊢
      (kencSegA (ab 0) a ∗ kencSegRE (ab 0) r e1 ∗ kencSegUZero (ab 0) ∗
       ptsTo (ab 0 + 12880#64) .full e2Bytes ∗
       ptsTo (ab 0 + 2000#64) .full ((s1488.drop 512).take 16) ∗
       ptsTo (ab 0 + 2032#64) .full ((s1488.drop 544).take 16) ∗
       ptsTo (ab 0 + 2064#64) .full ((s1488.drop 576).take 400) ∗
       ptsTo (ab 0 + 2464#64) .full ((s1488.drop 976).take 8) ∗
       kencRo213 envCtx zetasPtr dqZ ∗
       (ptsTo (ab 0 + 1488#64) .full e2Bytes ∗
        (ptsTo (ab 0 + 2480#64) .full s2480Lo ∗ ptsTo (ab 0 + 10800#64) .full s10800) ∗
        (ptsTo (ab 0 + 24560#64) .full s24560Lo ∗ ptsTo (ab 0 + 28864#64) .full s28864) ∗
        (segGaps ∗
         ptsTo (ab 0 + 13392#64) .full ((s12880.drop 512).take 1552) ∗
         ptsTo (ab 0 + 14944#64) .full ((s12880.drop 2064).take 8) ∗ F))) := by
    sep_perm
  refine Entails.trans hPack2
    (b213_b249_loop_grouped (dqZ := dqZ) (a := a) (r := r) (e1 := e1) (sBytes := e2Bytes)
      (sp2000 := (s1488.drop 512).take 16) (sp2032 := (s1488.drop 544).take 16)
      (sp2064 := (s1488.drop 576).take 400) (slotBs := (s1488.drop 976).take 8)
      hAb hZva hE2Len
      (hSl1 512 16 (by omega)) (hSl1 544 16 (by omega))
      (hSl1 576 400 (by omega)) (hSl1 976 8 (by omega)) ?_)
  intro sEnd sp2000' sp2032' sp2064' slotBs' hSEndLen hSp2000' hSp2032' hSp2064' hSlot' hSp2000'Eq hSp2032'Eq
  dsimp only []
  let u : Fin 4 → Poly16 := fun i =>
    kyberEncUPoly (a i 0) (a i 1) (a i 2) (a i 3) (r 0) (r 1) (r 2) (r 3) (e1 i)
  let uBytes : List (BitVec 8) :=
    poly16ToBytes (u 0) ++ poly16ToBytes (u 1) ++ poly16ToBytes (u 2) ++ poly16ToBytes (u 3)
  have hUJoin : kencSegU (ab 0) u = ptsTo (ab 0 + 28896#64) .full uBytes := by
    have hEq := ptsTo_eq_ptsToSegs (ab0 := ab 0) (off := 28896)
      (segs := [(512, poly16ToBytes (u 0)), (512, poly16ToBytes (u 1)),
                (512, poly16ToBytes (u 2)), (512, poly16ToBytes (u 3))])
      (by simp) (by simp [segsWidthsOk, Encaps2Defs.poly16ToBytes_length]) (by dsimp only [segsSum]; omega)
    simp only [segsBytes, ptsToSegs, Nat.reduceAdd] at hEq
    simpa only [kencSegU, uBytes, List.append_assoc] using hEq.symm
  let buf2000 : List (BitVec 8) :=
    sp2000' ++ (s1488.drop 528).take 16 ++ sp2032' ++ (s1488.drop 560).take 16 ++
      sp2064' ++ slotBs' ++ (s1488.drop 984).take 8
  have hBuf2000Len : buf2000.length = 480 := by
    simp only [buf2000, List.length_append, hSp2000', hSp2032', hSp2064', hSlot',
      hSl1 528 16 (by omega), hSl1 560 16 (by omega), hSl1 984 8 (by omega)]
  have hBuf2000Reslice :
      (ptsTo (ab 0 + 2000#64) .full sp2000' ∗
       ptsTo (ab 0 + 2032#64) .full sp2032' ∗
       ptsTo (ab 0 + 2064#64) .full sp2064' ∗
       ptsTo (ab 0 + 2464#64) .full slotBs' ∗ segGaps) ⊢
      (ptsTo (ab 0 + 2000#64) .full (buf2000.take 416) ∗
       ptsTo (ab 0 + 2416#64) .full (buf2000.drop 416)) := by
    have hJoin := ptsTo_eq_ptsToSegs (ab0 := ab 0) (off := 2000)
      (segs := [(16, sp2000'), (16, (s1488.drop 528).take 16), (16, sp2032'),
                (16, (s1488.drop 560).take 16), (400, sp2064'), (8, slotBs'),
                (8, (s1488.drop 984).take 8)])
      (by simp) (by simp [segsWidthsOk, hSp2000', hSp2032', hSp2064', hSlot',
        hSl1 528 16 (by omega), hSl1 560 16 (by omega), hSl1 984 8 (by omega)])
      (by dsimp only [segsSum]; omega)
    simp only [segsBytes, ptsToSegs, Nat.reduceAdd] at hJoin
    have hSp := ptsTo_split_prefix (base := ab 0 + 2000#64) (dq := .full) (bs := buf2000)
      416 (by omega) (bv_add_nat_bound_of_ab hAb (by omega))
    rw [BitVec.add_assoc, show (2000#64 : BitVec 64) + BitVec.ofNat 64 416 = 2416#64 from rfl] at hSp
    rw [← hSp]
    dsimp only [buf2000]; simp only [List.append_assoc]
    rw [hJoin]; dsimp only [segGaps]; sep_perm
  let buf12880 : List (BitVec 8) := sEnd ++ (s12880.drop 512).take 1552
  have hBuf12880Len : buf12880.length = 2064 := by
    simp only [buf12880, List.length_append, hSEndLen, hSl2 512 1552 (by omega)]
  have hBuf12880Reslice :
      (ptsTo (ab 0 + 12880#64) .full sEnd ∗
       ptsTo (ab 0 + 13392#64) .full ((s12880.drop 512).take 1552)) =
      (ptsTo (ab 0 + 12880#64) .full (buf12880.take 8) ∗
       ptsTo (ab 0 + 12888#64) .full ((buf12880.drop 8).take 8) ∗
       ptsTo (ab 0 + 12896#64) .full (buf12880.drop 16)) := by
    have hJoin := ptsTo_eq_ptsToSegs (ab0 := ab 0) (off := 12880)
      (segs := [(512, sEnd), (1552, (s12880.drop 512).take 1552)])
      (by simp) (by simp [segsWidthsOk, hSEndLen, hSl2 512 1552 (by omega)])
      (by dsimp only [segsSum]; omega)
    simp only [segsBytes, ptsToSegs, Nat.reduceAdd] at hJoin
    have hFoc := ptsTo_focus_slice (base := ab 0 + 12880#64) (dq := .full) (bs := buf12880)
      8 8 (by omega) (by omega) (bv_add_nat_bound_of_ab hAb (by omega))
    rw [BitVec.add_assoc, BitVec.add_assoc,
      show (12880#64 : BitVec 64) + BitVec.ofNat 64 8 = 12888#64 from rfl,
      show (12880#64 : BitVec 64) + BitVec.ofNat 64 (8 + 8) = 12896#64 from rfl] at hFoc
    rw [← hFoc]; exact hJoin.symm
  have hB2000Lo2720 : (buf2000.take 416).take 16 = cst16_off2720Atom.bytes := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
    have hEq : buf2000 = sp2000' ++
        ((s1488.drop 528).take 16 ++ sp2032' ++ (s1488.drop 560).take 16 ++
          sp2064' ++ slotBs' ++ (s1488.drop 984).take 8) := by
      simp only [buf2000, List.append_assoc]
    rw [hEq, List.take_append_of_le_length (by omega), ← hSp2000', List.take_length, hSp2000'Eq]
  have hB2000Lo2730 : ((buf2000.take 416).drop 32).take 16 = cst16_off2730Atom.bytes := by
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    have hEq : buf2000 = (sp2000' ++ (s1488.drop 528).take 16) ++ sp2032' ++
        ((s1488.drop 560).take 16 ++ sp2064' ++ slotBs' ++ (s1488.drop 984).take 8) := by
      simp only [buf2000, List.append_assoc]
    rw [hEq, list_drop_take_mid
      (by simp only [List.length_append, hSp2000', hSl1 528 16 (by omega)]) hSp2032', hSp2032'Eq]
  rw [hUJoin]
  refine Entails.trans ?_ (hNext (buf2000.take 416) (buf2000.drop 416)
    (buf12880.take 8) ((buf12880.drop 8).take 8) (buf12880.drop 16) ((s12880.drop 2064).take 8)
    (by simp [List.length_take, hBuf2000Len]) (by simp [List.length_drop, hBuf2000Len])
    (by simp [List.length_take, hBuf12880Len]) (by simp [List.length_take, List.length_drop, hBuf12880Len])
    (by simp [List.length_drop, hBuf12880Len]) (hSl2 2064 8 (by omega))
    hB2000Lo2720 hB2000Lo2730)
  have hReord :
      (kencSegA (ab 0) a ∗ kencSegRE (ab 0) r e1 ∗
       ptsTo (ab 0 + 28896#64) .full uBytes ∗
       ptsTo (ab 0 + 12880#64) .full sEnd ∗
       ptsTo (ab 0 + 2000#64) .full sp2000' ∗
       ptsTo (ab 0 + 2032#64) .full sp2032' ∗
       ptsTo (ab 0 + 2064#64) .full sp2064' ∗
       ptsTo (ab 0 + 2464#64) .full slotBs' ∗
       kencRo213 envCtx zetasPtr dqZ ∗
       (ptsTo (ab 0 + 1488#64) .full e2Bytes ∗
        (ptsTo (ab 0 + 2480#64) .full s2480Lo ∗ ptsTo (ab 0 + 10800#64) .full s10800) ∗
        (ptsTo (ab 0 + 24560#64) .full s24560Lo ∗ ptsTo (ab 0 + 28864#64) .full s28864) ∗
        (segGaps ∗
         ptsTo (ab 0 + 13392#64) .full ((s12880.drop 512).take 1552) ∗
         ptsTo (ab 0 + 14944#64) .full ((s12880.drop 2064).take 8) ∗ F))) ⊢
      ((ptsTo (ab 0 + 2000#64) .full sp2000' ∗
        ptsTo (ab 0 + 2032#64) .full sp2032' ∗
        ptsTo (ab 0 + 2064#64) .full sp2064' ∗
        ptsTo (ab 0 + 2464#64) .full slotBs' ∗ segGaps) ∗
       (ptsTo (ab 0 + 12880#64) .full sEnd ∗
        ptsTo (ab 0 + 13392#64) .full ((s12880.drop 512).take 1552)) ∗
       (ptsTo (ab 0 + 2480#64) .full s2480Lo ∗ kencSegA (ab 0) a ∗ ptsTo (ab 0 + 10800#64) .full s10800) ∗
       (ptsTo (ab 0 + 24560#64) .full s24560Lo ∗ kencSegRE (ab 0) r e1 ∗ ptsTo (ab 0 + 28864#64) .full s28864) ∗
       ptsTo (ab 0 + 1488#64) .full e2Bytes ∗
       ptsTo (ab 0 + 14944#64) .full ((s12880.drop 2064).take 8) ∗
       ptsTo (ab 0 + 28896#64) .full uBytes ∗
       kencRo213 envCtx zetasPtr dqZ ∗ F) := by
    sep_perm
  refine Entails.trans hReord ?_
  rw [hBuf12880Reslice, ← h2480Split, ← h24560Split]
  refine Entails.trans (sepConj_mono hBuf2000Reslice (Entails.refl _)) ?_
  sep_perm

private theorem kencReencU_partB
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {x29Val : BitVec 64} {regs : RegEnv} {F : SepProp}
    {u : Fin 4 → Poly16}
    {e2Bytes b2000Lo b2000Hi b12880 b12888 b12896 s14944 : List (BitVec 8)}
    {s23152 s31456 s31984 : List (BitVec 8)}
    (hCalls : KyberEncReencUCallsOk envCtx)
    (hAb : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hE2Len : e2Bytes.length = 512)
    (hB2000Lo : b2000Lo.length = 416) (hB2000Hi : b2000Hi.length = 64)
    (hB12880 : b12880.length = 8) (hB12888 : b12888.length = 8)
    (hB12896 : b12896.length = 2048) (h14944 : s14944.length = 8)
    (h23152 : s23152.length = 1408) (h31456 : s31456.length = 520) (h31984 : s31984.length = 704)
    (hNext : ∀ (w1 w2 w4 w5 w6 : List (BitVec 8)),
      w1.length = 992 → w2.length = 2072 → w4.length = 2048 → w5.length = 520 → w6.length = 704 →
      w1.take 512 = e2Bytes →
      (w1.drop 512).take 416 = b2000Lo →
      (w2.drop 16).take 2048 =
        poly16ToBytes (u 0) ++ poly16ToBytes (u 1) ++ poly16ToBytes (u 2) ++ poly16ToBytes (u 3) →
      let w3 :=
        ser11PolyBytes (u 0) ++ ser11PolyBytes (u 1) ++ ser11PolyBytes (u 2) ++ ser11PolyBytes (u 3)
      (ptsTo (ab 0 + 1488#64) .full w1 ∗
       ptsTo (ab 0 + 12880#64) .full w2 ∗
       ptsTo (ab 0 + 23152#64) .full w3 ∗
       ptsTo (ab 0 + 28896#64) .full w4 ∗
       ptsTo (ab 0 + 31456#64) .full w5 ∗
       ptsTo (ab 0 + 31984#64) .full w6 ∗
       kencRo250 envCtx ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 256
        [.int .w64 (ab 0 + 10800#64), .int .w64 x29Val] regs) :
    let uBytes :=
      poly16ToBytes (u 0) ++ poly16ToBytes (u 1) ++ poly16ToBytes (u 2) ++ poly16ToBytes (u 3)
    (ptsTo (ab 0 + 1488#64) .full e2Bytes ∗
     ptsTo (ab 0 + 2000#64) .full b2000Lo ∗
     ptsTo (ab 0 + 2416#64) .full b2000Hi ∗
     ptsTo (ab 0 + 12880#64) .full b12880 ∗
     ptsTo (ab 0 + 12888#64) .full b12888 ∗
     ptsTo (ab 0 + 12896#64) .full b12896 ∗
     ptsTo (ab 0 + 14944#64) .full s14944 ∗
     ptsTo (ab 0 + 28896#64) .full uBytes ∗
     ptsTo (ab 0 + 23152#64) .full s23152 ∗
     ptsTo (ab 0 + 31456#64) .full s31456 ∗
     ptsTo (ab 0 + 31984#64) .full s31984 ∗
     kencRo250 envCtx ∗ F) ⊢
    arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan post tailPost 250
      [.int .w64 (ab 0 + 10800#64), .int .w64 x29Val] regs := by
  intro uBytes
  have hUBytesLen : uBytes.length = 2048 := by
    simp only [uBytes, List.length_append, Encaps2Defs.poly16ToBytes_length]
  let fKeep250 : SepProp :=
    ptsTo (ab 0 + 1488#64) .full e2Bytes ∗
    ptsTo (ab 0 + 2000#64) .full b2000Lo ∗
    ptsTo (ab 0 + 12880#64) .full b12880 ∗
    ptsTo (ab 0 + 23152#64) .full s23152 ∗
    ptsTo (ab 0 + 31456#64) .full s31456 ∗
    ptsTo (ab 0 + 31984#64) .full s31984 ∗ F
  have hPack250 :
      (ptsTo (ab 0 + 1488#64) .full e2Bytes ∗
       ptsTo (ab 0 + 2000#64) .full b2000Lo ∗
       ptsTo (ab 0 + 2416#64) .full b2000Hi ∗
       ptsTo (ab 0 + 12880#64) .full b12880 ∗
       ptsTo (ab 0 + 12888#64) .full b12888 ∗
       ptsTo (ab 0 + 12896#64) .full b12896 ∗
       ptsTo (ab 0 + 14944#64) .full s14944 ∗
       ptsTo (ab 0 + 28896#64) .full uBytes ∗
       ptsTo (ab 0 + 23152#64) .full s23152 ∗
       ptsTo (ab 0 + 31456#64) .full s31456 ∗
       ptsTo (ab 0 + 31984#64) .full s31984 ∗
       kencRo250 envCtx ∗ F) ⊢
      (ptsTo (ab 0 + 12896#64) .full b12896 ∗
       ptsTo (ab 0 + 28896#64) .full uBytes ∗
       ptsTo (ab 0 + 2416#64) .full b2000Hi ∗
       ptsTo (ab 0 + 12888#64) .full b12888 ∗
       ptsTo (ab 0 + 14944#64) .full s14944 ∗
       ptsTo (envCtx.symAddr 40) .discarded cst8_off148Atom.bytes ∗
       ptsTo (envCtx.symAddr 41) .discarded cst8_off140Atom.bytes ∗
       ptsTo (envCtx.symAddr 42) .discarded cst8_off138Atom.bytes ∗
       fKeep250) := by
    dsimp only [kencRo250, fKeep250]; sep_perm
  refine Entails.trans hPack250
    (b250_step (uBytes := uBytes) (dst12896 := b12896) (s2416 := b2000Hi)
      (s12888 := b12888) (s14944 := s14944)
      (hCalls.memcpy_ok _ _) hAb hUBytesLen hB12896 hB2000Hi hB12888 h14944 ?_)
  intro v8 v9 v11 v12 v10 hConsts s12888' s14944' h12888' h14944'
  have hUSplit520 :
      ptsTo (ab 0 + 28896#64) .full uBytes =
      (ptsTo (ab 0 + 28896#64) .full (uBytes.take 520) ∗
       ptsTo (ab 0 + 29416#64) .full (uBytes.drop 520)) := by
    have hSp := ptsTo_split_prefix (base := ab 0 + 28896#64) (dq := .full) (bs := uBytes)
      520 (by omega) (bv_add_nat_bound_of_ab hAb (by omega))
    rw [BitVec.add_assoc, show (28896#64 : BitVec 64) + BitVec.ofNat 64 520 = 29416#64 from rfl] at hSp
    exact hSp
  have hW6Split :
      ptsTo (ab 0 + 31984#64) .full s31984 =
      (ptsTo (ab 0 + 31984#64) .full (s31984.take 352) ∗
       ptsTo (ab 0 + 32336#64) .full (s31984.drop 352)) := by
    have hSp := ptsTo_split_prefix (base := ab 0 + 31984#64) (dq := .full) (bs := s31984)
      352 (by omega) (bv_add_nat_bound_of_ab hAb (by omega))
    rw [BitVec.add_assoc, show (31984#64 : BitVec 64) + BitVec.ofNat 64 352 = 32336#64 from rfl] at hSp
    exact hSp
  let fKeep251 : SepProp :=
    ptsTo (ab 0 + 1488#64) .full e2Bytes ∗
    ptsTo (ab 0 + 2000#64) .full b2000Lo ∗
    ptsTo (ab 0 + 12880#64) .full b12880 ∗
    ptsTo (ab 0 + 12888#64) .full s12888' ∗
    ptsTo (ab 0 + 14944#64) .full s14944' ∗
    ptsTo (ab 0 + 29416#64) .full (uBytes.drop 520) ∗
    kencRo250 envCtx ∗ F
  have hPack251 :
      (ptsTo (ab 0 + 12896#64) .full uBytes ∗
       ptsTo (ab 0 + 28896#64) .full uBytes ∗
       ptsTo (ab 0 + 2416#64) .full kencSer11ConstStack ∗
       ptsTo (ab 0 + 12888#64) .full s12888' ∗
       ptsTo (ab 0 + 14944#64) .full s14944' ∗
       ptsTo (envCtx.symAddr 40) .discarded cst8_off148Atom.bytes ∗
       ptsTo (envCtx.symAddr 41) .discarded cst8_off140Atom.bytes ∗
       ptsTo (envCtx.symAddr 42) .discarded cst8_off138Atom.bytes ∗
       fKeep250) ⊢
      (ptsTo (ab 0 + 12896#64) .full
         (poly16ToBytes (u 0) ++ poly16ToBytes (u 1) ++ poly16ToBytes (u 2) ++ poly16ToBytes (u 3)) ∗
       ptsTo (ab 0 + 2416#64) .full kencSer11ConstStack ∗
       ptsTo (ab 0 + 23152#64) .full s23152 ∗
       ptsTo (ab 0 + 28896#64) .full (uBytes.take 520) ∗
       ptsTo (ab 0 + 31456#64) .full s31456 ∗
       ptsTo (ab 0 + 31984#64) .full (s31984.take 352) ∗
       ptsTo (ab 0 + 32336#64) .full (s31984.drop 352) ∗
       fKeep251) := by
    dsimp only [fKeep250, fKeep251, kencRo250]
    rw [hUSplit520, hW6Split]
    rw [show ptsTo (ab 0 + 12896#64) .full uBytes =
        ptsTo (ab 0 + 12896#64) .full
          (poly16ToBytes (u 0) ++ poly16ToBytes (u 1) ++ poly16ToBytes (u 2) ++ poly16ToBytes (u 3)) from rfl]
    sep_perm
  refine Entails.trans hPack251
    (b251_b255_loop hConsts (u := u) (ct1In := s23152)
      (s28896 := uBytes.take 520) (s31456 := s31456)
      (s31984 := s31984.take 352) (s32336 := s31984.drop 352)
      hCalls hAb h23152
      (by simp [List.length_take, hUBytesLen])
      h31456 (by simp [List.length_take, h31984]) (by simp [List.length_drop, h31984]) ?_)
  intro s28896' s31456' s31984' s32336' h28896' h31456' h31984' h32336'
  let w1 := e2Bytes ++ b2000Lo ++ kencSer11ConstStack
  let w2 := b12880 ++ s12888' ++ uBytes ++ s14944'
  let w4 := s28896' ++ uBytes.drop 520
  let w6 := s31984' ++ s32336'
  have hw1 : w1.length = 992 := by
    simp only [w1, List.length_append, hE2Len, hB2000Lo, kencSer11ConstStack_length]
  have hw2 : w2.length = 2072 := by
    simp only [w2, List.length_append, hB12880, h12888', hUBytesLen, h14944']
  have hw4 : w4.length = 2048 := by
    simp only [w4, List.length_append, h28896', List.length_drop, hUBytesLen]
  have hw6 : w6.length = 704 := by
    simp only [w6, List.length_append, h31984', h32336']
  have hW1Take : w1.take 512 = e2Bytes := by
    rw [show w1 = e2Bytes ++ (b2000Lo ++ kencSer11ConstStack) by simp only [w1, List.append_assoc],
      List.take_append_of_le_length (by omega), ← hE2Len, List.take_length]
  have hW1Mid : (w1.drop 512).take 416 = b2000Lo :=
    list_drop_take_mid (pre := e2Bytes) (mid := b2000Lo) (suf := kencSer11ConstStack) hE2Len hB2000Lo
  have hW2Mid : (w2.drop 16).take 2048 = uBytes := by
    have hPre : (b12880 ++ s12888').length = 16 := by simp only [List.length_append, hB12880, h12888']
    exact list_drop_take_mid (pre := b12880 ++ s12888') (mid := uBytes) (suf := s14944') hPre hUBytesLen
  have hW1Join :
      (ptsTo (ab 0 + 1488#64) .full e2Bytes ∗
       ptsTo (ab 0 + 2000#64) .full b2000Lo ∗
       ptsTo (ab 0 + 2416#64) .full kencSer11ConstStack) =
      ptsTo (ab 0 + 1488#64) .full w1 := by
    have h0 := ptsTo_eq_ptsToSegs (ab0 := ab 0) (off := 1488)
      (segs := [(512, e2Bytes), (416, b2000Lo), (64, kencSer11ConstStack)])
      (by simp) (by simp [segsWidthsOk, hE2Len, hB2000Lo, kencSer11ConstStack_length])
      (by dsimp only [segsSum]; omega)
    simp only [segsBytes, ptsToSegs, Nat.reduceAdd] at h0
    simpa only [w1, List.append_assoc] using h0.symm
  have hW2Join :
      (ptsTo (ab 0 + 12880#64) .full b12880 ∗
       ptsTo (ab 0 + 12888#64) .full s12888' ∗
       ptsTo (ab 0 + 12896#64) .full uBytes ∗
       ptsTo (ab 0 + 14944#64) .full s14944') =
      ptsTo (ab 0 + 12880#64) .full w2 := by
    have h0 := ptsTo_eq_ptsToSegs (ab0 := ab 0) (off := 12880)
      (segs := [(8, b12880), (8, s12888'), (2048, uBytes), (8, s14944')])
      (by simp) (by simp [segsWidthsOk, hB12880, h12888', hUBytesLen, h14944'])
      (by dsimp only [segsSum]; omega)
    simp only [segsBytes, ptsToSegs, Nat.reduceAdd] at h0
    simpa only [w2, List.append_assoc] using h0.symm
  have hW4Join :
      (ptsTo (ab 0 + 28896#64) .full s28896' ∗
       ptsTo (ab 0 + 29416#64) .full (uBytes.drop 520)) =
      ptsTo (ab 0 + 28896#64) .full w4 := by
    have h0 := ptsTo_eq_ptsToSegs (ab0 := ab 0) (off := 28896)
      (segs := [(520, s28896'), (1528, uBytes.drop 520)])
      (by simp) (by simp [segsWidthsOk, h28896', List.length_drop, hUBytesLen])
      (by dsimp only [segsSum]; omega)
    simp only [segsBytes, ptsToSegs, Nat.reduceAdd] at h0
    exact h0.symm
  have hW6Join :
      (ptsTo (ab 0 + 31984#64) .full s31984' ∗
       ptsTo (ab 0 + 32336#64) .full s32336') =
      ptsTo (ab 0 + 31984#64) .full w6 := by
    have h0 := ptsTo_eq_ptsToSegs (ab0 := ab 0) (off := 31984)
      (segs := [(352, s31984'), (352, s32336')])
      (by simp) (by simp [segsWidthsOk, h31984', h32336']) (by dsimp only [segsSum]; omega)
    simp only [segsBytes, ptsToSegs, Nat.reduceAdd] at h0
    exact h0.symm
  refine Entails.trans ?_ (hNext w1 w2 w4 s31456' w6 hw1 hw2 hw4 h31456' hw6 hW1Take hW1Mid hW2Mid)
  rw [← hW1Join, ← hW2Join, ← hW4Join, ← hW6Join]
  dsimp only [fKeep251]
  rw [show ptsTo (ab 0 + 12896#64) .full uBytes =
      ptsTo (ab 0 + 12896#64) .full
        (poly16ToBytes (u 0) ++ poly16ToBytes (u 1) ++ poly16ToBytes (u 2) ++ poly16ToBytes (u 3)) from rfl]
  sep_perm

public section

/-- Pure 352-byte Compress11 + Serialize11 encoding of a `Poly16` polynomial, matching
    `b251..b255` of `kyber_encapsulate`. -/
def kyberEncSer11PolyBytes (p : Poly16) : List (BitVec 8) :=
  ser11PolyBytes p

theorem kyberEncSer11PolyBytes_length (p : Poly16) :
    (kyberEncSer11PolyBytes p).length = 352 :=
  ser11PolyBytes_length p

theorem kyberEncSer11PolyBytes_eq_compressAndEncode {B : Int} {p : Poly16} {f : Poly}
    (hf : f.size = 256) (hB : B < 3329) (hbnd : PolyBounded16 B p) (hrep : PolyRepresents p f) :
    kyberEncSer11PolyBytes p = compressAndEncode 11 f :=
  ser11PolyBytes_eq_compressAndEncode hf hB hbnd hrep

theorem kyberEncCt1_eq_compressAndEncode
    {a0 a1 a2 a3 r0 r1 r2 r3 e1 : Poly16}
    {fa0 fa1 fa2 fa3 fr0 fr1 fr2 fr3 fe1 : Poly}
    (ha0_b : PolyBounded16 4095 a0) (ha1_b : PolyBounded16 4095 a1)
    (ha2_b : PolyBounded16 4095 a2) (ha3_b : PolyBounded16 4095 a3)
    (hr0_b : PolyBounded16 4095 r0) (hr1_b : PolyBounded16 4095 r1)
    (hr2_b : PolyBounded16 4095 r2) (hr3_b : PolyBounded16 4095 r3)
    (ha0_r : PolyRepresents a0 fa0) (ha1_r : PolyRepresents a1 fa1)
    (ha2_r : PolyRepresents a2 fa2) (ha3_r : PolyRepresents a3 fa3)
    (hr0_r : PolyRepresents r0 fr0) (hr1_r : PolyRepresents r1 fr1)
    (hr2_r : PolyRepresents r2 fr2) (hr3_r : PolyRepresents r3 fr3)
    (he1_b : PolyBounded16 2 e1) (he1_r : PolyRepresents e1 fe1) :
    let fu := polyAdd (polyInvNtt (vecDotNtt 4 #[fa0, fa1, fa2, fa3] #[fr0, fr1, fr2, fr3])) fe1
    kyberEncSer11PolyBytes (kyberEncUPoly a0 a1 a2 a3 r0 r1 r2 r3 e1) = compressAndEncode 11 fu := by
  intro fu
  have hU := kyberEncUPoly_spec ha0_b ha1_b ha2_b ha3_b hr0_b hr1_b hr2_b hr3_b
    ha0_r ha1_r ha2_r ha3_r hr0_r hr1_r hr2_r hr3_r he1_b he1_r
  have hSize : fu.size = 256 := by
    simp only [fu, polyAdd, Array.size_ofFn]
  exact ser11PolyBytes_eq_compressAndEncode hSize (by omega) hU.1 hU.2

/-- Complete ProofLib V5 correctness and memory-safety theorem for Phase 5 (`b211..b255 → b256`)
    of `mlkemV5KyberEnc_l1` under `kyberEncPlan` (`keptAllocaPlan 32992`):
    - Copies `e2` (`512` B) from `[12880..13392)` to `[1488..2000)`.
    - Computes `u[i] = kyberEncUPoly (a i 0) (a i 1) (a i 2) (a i 3) (r 0) (r 1) (r 2) (r 3) (e1 i)`
      for `i : Fin 4` and stores `u[0..3]` (`2048` B) at `[12896..14944)`.
    - Compresses (11-bit) and serializes `u[0..3]` into `ct1` (`1408` B) at `[23152..24560)`.
    - Preserves every byte of `alloca 0` outside `kyberEncReencUWritten` byte-for-byte
      (including `sretPtr`, `mWords`, `m`, `H(pk)`, `K_bar`, `coins`, `A^T`, `t_hat[0..3]`,
      `tailZero32`, `ct2` at `[24560..24720)`, `r_hat[0..3]`, and `e1[0..3]`).
    - Aligns directly with `KyberEncV5Noise.kyberEncV5_noise_ok` at `b211`
      (`zetasPtr = envCtx.symAddr 36`, `x29Val = ab 0 + 33056#64`, `regs = initRegs kyberEncPlan`)
      and exits to `b256` with `[.int .w64 (ab 0 + 10800#64), .int .w64 x29Val]`. -/
theorem kyberEncV5_reencU_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetasPtr x29Val : BitVec 64} {dqZ : Dfrac} {regs : RegEnv} {F : SepProp}
    {stack e2Bytes : List (BitVec 8)}
    {a : Fin 4 → Fin 4 → Poly16} {r e1 : Fin 4 → Poly16}
    (hCalls : KyberEncReencUCallsOk envCtx)
    (hSym37 : envCtx.symAddr 37 = zetasPtr + 134#64)
    (hAb : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hZva : zetasPtr.toNat + 256 ≤ 2 ^ 64)
    (hStackLen : stack.length = 32992)
    (hE2Len : e2Bytes.length = 512)
    (hA : ∀ i j : Fin 4,
      (stack.drop (2608 + 2048 * i.val + 512 * j.val)).take 512 = poly16ToBytes (a i j))
    (hR : ∀ i : Fin 4,
      (stack.drop (24768 + 512 * i.val)).take 512 = poly16ToBytes (r i))
    (hE1 : ∀ i : Fin 4,
      (stack.drop (26816 + 512 * i.val)).take 512 = poly16ToBytes (e1 i))
    (hE2 : (stack.drop 12880).take 512 = e2Bytes)
    (hCont : ∀ stack' : List (BitVec 8),
      let u := fun i : Fin 4 =>
        kyberEncUPoly (a i 0) (a i 1) (a i 2) (a i 3) (r 0) (r 1) (r 2) (r 3) (e1 i)
      stack'.length = 32992 →
      (stack'.drop 1488).take 512 = e2Bytes →
      (stack'.drop 2000).take 16 = cst16_off2720Atom.bytes →
      (stack'.drop 2032).take 16 = cst16_off2730Atom.bytes →
      (∀ i : Fin 4, (stack'.drop (12896 + 512 * i.val)).take 512 = poly16ToBytes (u i)) →
      (∀ i : Fin 4, (stack'.drop (23152 + 352 * i.val)).take 352 = kyberEncSer11PolyBytes (u i)) →
      (stack'.drop 23152).take 1408 =
        kyberEncSer11PolyBytes (u 0) ++ kyberEncSer11PolyBytes (u 1) ++
        kyberEncSer11PolyBytes (u 2) ++ kyberEncSer11PolyBytes (u 3) →
      (∀ idx < 32992, ¬ kyberEncReencUWritten idx → stack'[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack' ∗ kyberEncReencURoSep envCtx zetasPtr dqZ ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan
          post tailPost 256
          [.int .w64 (ab 0 + 10800#64), .int .w64 x29Val] regs) :
    (ptsTo (ab 0) .full stack ∗ kyberEncReencURoSep envCtx zetasPtr dqZ ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 kyberEncPlan
        post tailPost 211
        [.int .w64 zetasPtr, .int .w64 x29Val] regs := by
  have hSl : ∀ lo w, lo + w ≤ 32992 → ((stack.drop lo).take w).length = w := fun lo w hb => by
    simp only [List.length_take, List.length_drop, hStackLen]; omega
  have hTopSum : kencWsTop.sum = 32992 := by decide
  have hTopBytes : segsBytes (sliceSegs stack 0 kencWsTop) = stack := by
    rw [segsBytes_sliceSegs, hTopSum, List.drop_zero, ← hStackLen, List.take_length]
  have hTopSplit : ptsTo (ab 0) .full stack = ptsToSegs (ab 0) 0 (sliceSegs stack 0 kencWsTop) := by
    have h0 := ptsTo_eq_ptsToSegs (ab0 := ab 0) (off := 0) (segs := sliceSegs stack 0 kencWsTop)
      (by simp [kencWsTop, sliceSegs])
      (segsWidthsOk_sliceSegs stack 0 kencWsTop (by rw [hTopSum, hStackLen]))
      (by rw [segsSum_sliceSegs, hTopSum])
    rw [BitVec.add_zero, hTopBytes] at h0
    exact h0
  have hRoSplit : kyberEncReencURoSep envCtx zetasPtr dqZ =
      (kencRo213 envCtx zetasPtr dqZ ∗ kencRo250 envCtx) := by
    simp only [kyberEncReencURoSep, kencRo213, kencRo250, Ntt1024Rodata.zetaAtom, sepConj_assoc]
  let segUntouched : SepProp :=
    ptsTo (ab 0 + 0#64) .full ((stack.drop 0).take 1488) ∗
    ptsTo (ab 0 + 14952#64) .full ((stack.drop 14952).take 8200) ∗
    ptsTo (ab 0 + 30944#64) .full ((stack.drop 30944).take 512) ∗
    ptsTo (ab 0 + 31976#64) .full ((stack.drop 31976).take 8) ∗
    ptsTo (ab 0 + 32688#64) .full ((stack.drop 32688).take 304) ∗ F
  let segLater : SepProp :=
    ptsTo (ab 0 + 23152#64) .full ((stack.drop 23152).take 1408) ∗
    ptsTo (ab 0 + 31456#64) .full ((stack.drop 31456).take 520) ∗
    ptsTo (ab 0 + 31984#64) .full ((stack.drop 31984).take 704)
  have hInitPack :
      (ptsTo (ab 0) .full stack ∗ kyberEncReencURoSep envCtx zetasPtr dqZ ∗ F) ⊢
      (ptsTo (ab 0 + 1488#64) .full ((stack.drop 1488).take 992) ∗
       ptsTo (ab 0 + 2480#64) .full ((stack.drop 2480).take 10400) ∗
       ptsTo (ab 0 + 12880#64) .full ((stack.drop 12880).take 2072) ∗
       ptsTo (ab 0 + 24560#64) .full ((stack.drop 24560).take 4336) ∗
       ptsTo (ab 0 + 28896#64) .full ((stack.drop 28896).take 2048) ∗
       kencRo213 envCtx zetasPtr dqZ ∗ (kencRo250 envCtx ∗ segLater ∗ segUntouched)) := by
    rw [hTopSplit, hRoSplit]
    simp only [kencWsTop, sliceSegs, ptsToSegs, Nat.reduceAdd]
    dsimp only [segUntouched, segLater]
    sep_perm
  have hE2Take : ((stack.drop 12880).take 2072).take 512 = e2Bytes := by
    rw [List.take_take, Nat.min_eq_left (by omega), hE2]
  refine Entails.trans hInitPack
    (kencReencU_partA hCalls hSym37 hAb hZva
      (hSl 1488 992 (by omega)) (hSl 12880 2072 (by omega)) (hSl 28896 2048 (by omega))
      hE2Len hE2Take (kencSplit2480 hStackLen hA) (kencSplit24560 hStackLen hR hE1) ?_)
  intro b2000Lo b2000Hi b12880 b12888 b12896 s14944
    hB2000Lo hB2000Hi hB12880 hB12888 hB12896 h14944 hOff2720Lo hOff2730Lo
  dsimp only []
  let u : Fin 4 → Poly16 := fun i =>
    kyberEncUPoly (a i 0) (a i 1) (a i 2) (a i 3) (r 0) (r 1) (r 2) (r 3) (e1 i)
  have hMidPack :
      (ptsTo (ab 0 + 1488#64) .full e2Bytes ∗
       ptsTo (ab 0 + 2000#64) .full b2000Lo ∗
       ptsTo (ab 0 + 2416#64) .full b2000Hi ∗
       ptsTo (ab 0 + 12880#64) .full b12880 ∗
       ptsTo (ab 0 + 12888#64) .full b12888 ∗
       ptsTo (ab 0 + 12896#64) .full b12896 ∗
       ptsTo (ab 0 + 14944#64) .full s14944 ∗
       ptsTo (ab 0 + 28896#64) .full
         (poly16ToBytes (u 0) ++ poly16ToBytes (u 1) ++ poly16ToBytes (u 2) ++ poly16ToBytes (u 3)) ∗
       ptsTo (ab 0 + 2480#64) .full ((stack.drop 2480).take 10400) ∗
       ptsTo (ab 0 + 24560#64) .full ((stack.drop 24560).take 4336) ∗
       kencRo213 envCtx zetasPtr dqZ ∗ (kencRo250 envCtx ∗ segLater ∗ segUntouched)) ⊢
      (ptsTo (ab 0 + 1488#64) .full e2Bytes ∗
       ptsTo (ab 0 + 2000#64) .full b2000Lo ∗
       ptsTo (ab 0 + 2416#64) .full b2000Hi ∗
       ptsTo (ab 0 + 12880#64) .full b12880 ∗
       ptsTo (ab 0 + 12888#64) .full b12888 ∗
       ptsTo (ab 0 + 12896#64) .full b12896 ∗
       ptsTo (ab 0 + 14944#64) .full s14944 ∗
       ptsTo (ab 0 + 28896#64) .full
         (poly16ToBytes (u 0) ++ poly16ToBytes (u 1) ++ poly16ToBytes (u 2) ++ poly16ToBytes (u 3)) ∗
       ptsTo (ab 0 + 23152#64) .full ((stack.drop 23152).take 1408) ∗
       ptsTo (ab 0 + 31456#64) .full ((stack.drop 31456).take 520) ∗
       ptsTo (ab 0 + 31984#64) .full ((stack.drop 31984).take 704) ∗
       kencRo250 envCtx ∗
       (ptsTo (ab 0 + 2480#64) .full ((stack.drop 2480).take 10400) ∗
        ptsTo (ab 0 + 24560#64) .full ((stack.drop 24560).take 4336) ∗
        kencRo213 envCtx zetasPtr dqZ ∗ segUntouched)) := by
    dsimp only [segLater]; sep_perm
  refine Entails.trans hMidPack
    (kencReencU_partB (u := u) hCalls hAb hE2Len
      hB2000Lo hB2000Hi hB12880 hB12888 hB12896 h14944
      (hSl 23152 1408 (by omega)) (hSl 31456 520 (by omega)) (hSl 31984 704 (by omega)) ?_)
  intro w1 w2 w4 w5 w6 hw1 hw2 hw4 hw5 hw6 hW1Take hW1Mid hW2Mid
  dsimp only []
  let w3 : List (BitVec 8) :=
    ser11PolyBytes (u 0) ++ ser11PolyBytes (u 1) ++ ser11PolyBytes (u 2) ++ ser11PolyBytes (u 3)
  have hw3 : w3.length = 1408 := by
    simp only [w3, List.length_append, ser11PolyBytes_length]
  let stack' : List (BitVec 8) := kencStackOut stack w1 w2 w3 w4 w5 w6
  have hSlices := kencStackOut_slices (w4 := w4) (w5 := w5) (w6 := w6) hStackLen hw1 hw2 hw3
  have hOutE2 : (stack'.drop 1488).take 512 = e2Bytes := by
    rw [show (stack'.drop 1488).take 512 = ((stack'.drop 1488).take 992).take 512 by
      rw [List.take_take, Nat.min_eq_left (by omega)], hSlices.1, hW1Take]
  have hOut2000 : (stack'.drop 2000).take 416 = b2000Lo := by
    have hSub : (stack'.drop 2000).take 416 = (((stack'.drop 1488).take 992).drop 512).take 416 := by
      rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]
    rw [hSub, hSlices.1, hW1Mid]
  have hOutOff2720 : (stack'.drop 2000).take 16 = cst16_off2720Atom.bytes := by
    rw [show (stack'.drop 2000).take 16 = ((stack'.drop 2000).take 416).take 16 by
      rw [List.take_take, Nat.min_eq_left (by omega)], hOut2000, hOff2720Lo]
  have hOutOff2730 : (stack'.drop 2032).take 16 = cst16_off2730Atom.bytes := by
    have hSub : (stack'.drop 2032).take 16 = (((stack'.drop 2000).take 416).drop 32).take 16 := by
      rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]
    rw [hSub, hOut2000, hOff2730Lo]
  have hOutUAll : (stack'.drop 12896).take 2048 =
      poly16ToBytes (u 0) ++ poly16ToBytes (u 1) ++ poly16ToBytes (u 2) ++ poly16ToBytes (u 3) := by
    have hSub : (stack'.drop 12896).take 2048 = (((stack'.drop 12880).take 2072).drop 16).take 2048 := by
      rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]
    rw [hSub, hSlices.2.1, hW2Mid]
  have hOutU : ∀ i : Fin 4, (stack'.drop (12896 + 512 * i.val)).take 512 = poly16ToBytes (u i) := by
    intro i
    have hSub : (stack'.drop (12896 + 512 * i.val)).take 512 =
        (((stack'.drop 12896).take 2048).drop (512 * i.val)).take 512 := by
      rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]
    rw [hSub, hOutUAll]
    exact kencPoly4_slice (p := fun j => poly16ToBytes (u j))
      (fun j => Encaps2Defs.poly16ToBytes_length (u j)) i
  have hOutCt1All : (stack'.drop 23152).take 1408 = w3 := hSlices.2.2
  have hOutCt1 : ∀ i : Fin 4, (stack'.drop (23152 + 352 * i.val)).take 352 = kyberEncSer11PolyBytes (u i) := by
    intro i
    have hSub : (stack'.drop (23152 + 352 * i.val)).take 352 =
        (((stack'.drop 23152).take 1408).drop (352 * i.val)).take 352 := by
      rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]
    rw [hSub, hOutCt1All]
    exact kencPoly4_slice (p := fun j => ser11PolyBytes (u j))
      (fun j => ser11PolyBytes_length (u j)) i
  refine Entails.trans ?_
    (hCont stack' (kencStackOut_length hStackLen hw1 hw2 hw3 hw4 hw5 hw6)
      hOutE2 hOutOff2720 hOutOff2730 hOutU hOutCt1 hOutCt1All
      (kencStackOut_pres hStackLen hw1 hw2 hw3 hw4 hw5 hw6))
  rw [← kencStackOut_ptsTo hStackLen hw1 hw2 hw3 hw4 hw5 hw6, hRoSplit]
  dsimp only [kencSegsOut, ptsToSegs, segUntouched]
  simp only [Nat.reduceAdd]
  sep_perm

end

end LibsignalBinary.Proofs.Crypto.MlKem.KyberEncV5ReencU
