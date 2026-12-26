/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Pqxdh.Security.AbstractInSec
-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.ISA
-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.InterpreterBulk
-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Syntax
-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.WireCodecRT
-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Compile
-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Driver2
-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto
-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg

import Computational.Proofs.WordRAMVM.FunVM.WireCodec
import Computational.Proofs.WordRAMVM.FunVM.CompileOps
import Computational.Proofs.WordRAMVM.FunVM.CompileBytes
import Computational.Proofs.WordRAMVM.FunVM.DriverBase
import Computational.Proofs.WordRAMVM.FunVM.Lib.Avl
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval

/-!
# FunVM PQXDH `KemShCr` Witness Program (`ShcrWitnessProg`)

Defines the `n`-parameterized byte/oracle caps, the pure `guardResp` response-length clamp
(`≤ 40,000` bits), the 7-function `shcrWrapFns` wrapper (`guardRespFn` + `wInitFn..wFinishFn`)
appended to `shcrFProg`, `eval_guardRespFn`, and the structural/code-size theorems for
`shcrWitnessProg` (including the parametric `totalInstrs (drv2Prog ...) ≤ 68000` bound).
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitnessProg

open _root_.SignalPqxdh (Setup QueryBudget KeyIndQuery KeyIndResponse keyIndSpec
  PreKeyBundleInput HandshakeHdr DRKey Bytes)
open _root_.SignalPqxdh.Security.Abstract (ramWireMin)
open _root_.MainSecurity (BitCodec ShortAnsAt Fits wordsFor)
open Computational.Proofs.WordRAMVM.ISA (VMProg VMFunc)
open Computational.Proofs.WordRAMVM.InterpreterBulk (totalInstrs)
open Computational.Proofs.WordRAMVM.Stmt (stmtCodeLen compileFunc)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FVal FBinOp FStmt FFunc FProg FCost FEnv
  WireSchema mkCalleeEnv evalFStmt evalPureAtom OracleHandler)
open Computational.Proofs.WordRAMVM.FunVM.WireCodec (bitCodec_encode_bytes_length
  encode_nat_length_le bitCodec_encode_uint32_eq)
open Computational.Proofs.WordRAMVM.FunVM.WireCodecRT (WireRTIds compileEncSchema
  compileEncBranches compileDecSchema compileDecBranches)
open Computational.Proofs.WordRAMVM.FunVM.Compile (progMaxLocals progMaxOwnRegs progStepMult
  oracleSteps oracleHeap compileFFunc compileFStmt compileFFuncBody compileFProg
  wireRTIdsAt wireRTFuncs totalInstrs_wireRTFuncs_le)
open Computational.Proofs.WordRAMVM.FunVM.CompileOps (stmtCodeLen_compileIfTrue
  stmtCodeLen_compileWhileTrue)
open Computational.Proofs.WordRAMVM.FunVM.CompileBytes (compilePureAtom stmtCodeLen_compilePureAtom)
open Computational.Proofs.WordRAMVM.FunVM.DriverBase (totalInstrs_append totalInstrs_singleton
  compileFunc_size)
open Computational.Proofs.WordRAMVM.FunVM.Driver2 (drv2Prog drv2Stage1Stmt drv2Stage2Stmt
  drv2Stage1Stmt_codeLen_le drv2Stage2Stmt_codeLen_le)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (seqList optToFVal drKeyToFVal
  primQuerySchema primRespSchema)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (keyIndQuerySchema
  keyIndRespSchema shcrIn1Schema shcrChSchema shcrIn2Schema shcrOutSchema preKeyBundleToFVal
  handshakeHdrToFVal keyIndRespToFVal idShcrInit idShcrHandle1 idShcrOnHalt1 idShcrResume
  idShcrHandle2 idShcrFinish shcrFProgCount effHasTb effTbVal effSIdx shcrFProg
  shcrFProg_array_size shcrFProg_wf shcrTailFns handleGenSPKFn handleInitiateFn extractCollidingFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (evalPureBlock
  evalFStmt_of_evalPureBlock)

public section

/-! ## 1. Constants & Pure Response-Length Guard -/

@[expose] def shcrMaxB (n : Nat) : Nat := max 16384 (n / 9)
@[expose] def shcrQMax (n : Nat) : Nat := 45 * (shcrMaxB n + 1) + 320
@[expose] def shcrAMax (n : Nat) : Nat := shcrQMax n + 2 ^ 17
@[expose] def shcrRespByteCap : Nat := 4096
@[expose] def shcrRespMaxBits : Nat := 40000
@[expose] def shcrChMaxBits (n : Nat) : Nat := 9 * shcrMaxB n + 1
@[expose] def shcrOutMaxBits (n : Nat) : Nat := 9 * shcrMaxB n + 1

@[expose] def shcrStepPerQ (n : Nat) : Nat :=
  (oracleSteps 64 primQuerySchema primRespSchema (shcrQMax n) (shcrAMax n) + 31) / 32
@[expose] def shcrBulkPerQ (n : Nat) : Nat := wordsFor 64 (shcrQMax n)
@[expose] def shcrHeapPerQ (n : Nat) : Nat :=
  oracleHeap 64 primRespSchema (shcrQMax n) (shcrAMax n)
@[expose] def shcrMaxAnsWords (n : Nat) : Nat := wordsFor 64 (shcrAMax n)

@[expose] def bundleByteSum (b : PreKeyBundleInput) : Nat :=
  b.ikB.length + b.spkB.length + b.spkSig.length +
    (match b.opkB? with | none => 0 | some p => p.2.length) + b.pqspkB.length + b.pqspkSig.length

@[expose] def hdrByteSum (h : HandshakeHdr) : Nat :=
  h.ikAPk.length + h.ekAPk.length + h.kemCt.length

@[expose] def drKeyByteSum (k : DRKey) : Nat :=
  k.rootKey.length + k.chainKey.length + k.pqrKey.length

@[expose] def respFitsGuard : KeyIndResponse → Bool
  | .noneResp | .acceptFreshResp => true
  | .initPrinResp a b | .corrResp a b => decide (a.length + b.length ≤ shcrRespByteCap)
  | .pkResp pk | .spkSkResp pk => decide (pk.length ≤ shcrRespByteCap)
  | .bundleResp b => decide (bundleByteSum b ≤ shcrRespByteCap)
  | .hdrResp h => decide (hdrByteSum h ≤ shcrRespByteCap)
  | .initUnfreshResp k h => decide (drKeyByteSum k + hdrByteSum h ≤ shcrRespByteCap)
  | .drKeyResp k => decide (drKeyByteSum k ≤ shcrRespByteCap)
  | .dhSecretsResp _ _ _ _ => false

@[expose] def guardResp (r : KeyIndResponse) : KeyIndResponse :=
  if respFitsGuard r then r else .noneResp

private theorem mul9_plus {a b c d : Nat} : (9 * a + c) + (9 * b + d) = 9 * (a + b) + (c + d) := by
  rw [Nat.mul_add, Nat.add_assoc, Nat.add_left_comm c (9 * b), ← Nat.add_assoc]

private theorem mul9_add_c {a c k : Nat} : (9 * a + c) + k = 9 * a + (c + k) :=
  Nat.add_assoc (9 * a) c k

private theorem le_40000_of_mul9 {x S C : Nat} (hx : x ≤ 9 * S + C) (hS : S ≤ shcrRespByteCap)
    (hC : Nat.ble (9 * shcrRespByteCap + C) 40000 = true) : x ≤ 40000 :=
  Nat.le_trans hx (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 9 hS) C)
    (Nat.le_of_ble_eq_true hC))

private theorem encode_drKey_len (k : DRKey) : (BitCodec.encode k).length = 9 * drKeyByteSum k + 3 := by
  change (BitCodec.encode k.rootKey ++ BitCodec.encode k.chainKey ++ BitCodec.encode k.pqrKey).length = _
  simp only [List.length_append, bitCodec_encode_bytes_length, drKeyByteSum]
  rw [mul9_plus, mul9_plus]

private theorem encode_hdr_len (h : HandshakeHdr) : (BitCodec.encode h).length ≤ 9 * hdrByteSum h + 100 := by
  change (BitCodec.encode h.ikAPk ++ BitCodec.encode h.ekAPk ++ BitCodec.encode h.spkId ++
    BitCodec.encode h.opkId? ++ BitCodec.encode h.pqspkId ++ BitCodec.encode h.kemCt).length ≤ _
  have hu32 : ∀ u : UInt32, (BitCodec.encode u).length = 32 := fun u => by simp [bitCodec_encode_uint32_eq]
  simp only [List.length_append, bitCodec_encode_bytes_length, hu32, hdrByteSum]
  cases h.opkId? with
  | none =>
      have h0 : (BitCodec.encode (none : Option UInt32)).length = 1 := rfl
      rw [h0, mul9_plus, mul9_add_c, mul9_add_c, mul9_add_c, mul9_plus]
      exact Nat.add_le_add_left (Nat.le_of_ble_eq_true (rfl)) _
  | some u =>
      have hu : (BitCodec.encode (some u)).length = 33 := by change (true :: BitCodec.encode u).length = 33; simp [hu32]
      rw [hu, mul9_plus, mul9_add_c, mul9_add_c, mul9_add_c, mul9_plus]

private theorem encode_bundle_len (b : PreKeyBundleInput) :
    (BitCodec.encode b).length ≤ 9 * bundleByteSum b + 105 := by
  rcases b with ⟨ikB, spkId, spkB, spkSig, opkB?, pqspkId, pqspkB, pqspkSig⟩
  change (BitCodec.encode ikB ++ BitCodec.encode spkId ++ BitCodec.encode spkB ++
    BitCodec.encode spkSig ++ BitCodec.encode opkB? ++ BitCodec.encode pqspkId ++
    BitCodec.encode pqspkB ++ BitCodec.encode pqspkSig).length ≤ _
  have hu32 : ∀ u : UInt32, (BitCodec.encode u).length = 32 := fun u => by simp [bitCodec_encode_uint32_eq]
  cases opkB? with
  | none =>
      have h0 : (BitCodec.encode (none : Option (UInt32 × Bytes))).length = 1 := rfl
      simp only [List.length_append, bitCodec_encode_bytes_length, hu32, bundleByteSum, h0, Nat.add_zero]
      rw [mul9_add_c, mul9_plus, mul9_plus, mul9_add_c, mul9_add_c, mul9_plus, mul9_plus]
      exact Nat.add_le_add_left (Nat.le_of_ble_eq_true (rfl)) _
  | some p =>
      have hp : (BitCodec.encode (some p)).length = 9 * p.2.length + 34 := by
        change (true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)).length = _
        simp only [List.length_cons, List.length_append, hu32, bitCodec_encode_bytes_length]
        rw [Nat.add_comm 32, Nat.add_assoc, Nat.add_assoc]
      simp only [List.length_append, bitCodec_encode_bytes_length, hu32, bundleByteSum, hp]
      rw [mul9_add_c, mul9_plus, mul9_plus, mul9_plus, mul9_add_c, mul9_plus, mul9_plus]
      exact Nat.add_le_add_left (Nat.le_of_ble_eq_true (rfl)) _

theorem bitCodec_encode_guardResp_le (r : KeyIndResponse) :
    (BitCodec.encode (guardResp r)).length ≤ shcrRespMaxBits := by
  have hTag : ∀ k, k ≤ 10 → (BitCodec.encode k).length ≤ 10 := fun _ hk =>
    Nat.le_trans (encode_nat_length_le (k := 4) (Nat.lt_of_le_of_lt hk (by decide))) (by decide)
  have hNone : (BitCodec.encode KeyIndResponse.noneResp).length ≤ shcrRespMaxBits :=
    Nat.le_trans (hTag 0 (by decide)) (by decide)
  unfold guardResp
  cases r with
  | noneResp | dhSecretsResp _ _ _ _ => exact hNone
  | acceptFreshResp => exact Nat.le_trans (hTag 7 (by decide)) (by decide)
  | initPrinResp a b | corrResp a b =>
      simp only [respFitsGuard, decide_eq_true_eq]; split_ifs with h
      · first
          | (change (BitCodec.encode (1 : Nat) ++ BitCodec.encode a ++ BitCodec.encode b).length ≤ 40000; have ht := hTag 1 (by decide))
          | (change (BitCodec.encode (3 : Nat) ++ BitCodec.encode a ++ BitCodec.encode b).length ≤ 40000; have ht := hTag 3 (by decide))
        simp only [List.length_append, bitCodec_encode_bytes_length]
        refine le_40000_of_mul9 (S := a.length + b.length) (C := 12) ?_ h (rfl)
        rw [Nat.add_assoc, mul9_plus]
        exact Nat.le_trans (Nat.add_le_add_right ht _) (by rw [Nat.add_left_comm 10])
      · exact hNone
  | pkResp pk | spkSkResp pk =>
      simp only [respFitsGuard, decide_eq_true_eq]; split_ifs with h
      · first
          | (change (BitCodec.encode (2 : Nat) ++ BitCodec.encode pk).length ≤ 40000; have ht := hTag 2 (by decide))
          | (change (BitCodec.encode (10 : Nat) ++ BitCodec.encode pk).length ≤ 40000; have ht := hTag 10 (by decide))
        simp only [List.length_append, bitCodec_encode_bytes_length]
        exact le_40000_of_mul9 (C := 11)
          (Nat.le_trans (Nat.add_le_add_right ht _) (by rw [Nat.add_left_comm 10])) h (rfl)
      · exact hNone
  | bundleResp b =>
      simp only [respFitsGuard, decide_eq_true_eq]; split_ifs with h
      · change (BitCodec.encode (4 : Nat) ++ BitCodec.encode b).length ≤ 40000
        simp only [List.length_append]
        exact le_40000_of_mul9 (C := 115)
          (Nat.le_trans (Nat.add_le_add (hTag 4 (by decide)) (encode_bundle_len b))
            (by rw [Nat.add_left_comm 10])) h (rfl)
      · exact hNone
  | hdrResp hdr =>
      simp only [respFitsGuard, decide_eq_true_eq]; split_ifs with h
      · change (BitCodec.encode (5 : Nat) ++ BitCodec.encode hdr).length ≤ 40000
        simp only [List.length_append]
        exact le_40000_of_mul9 (C := 110)
          (Nat.le_trans (Nat.add_le_add (hTag 5 (by decide)) (encode_hdr_len hdr))
            (by rw [Nat.add_left_comm 10])) h (rfl)
      · exact hNone
  | initUnfreshResp k hdr =>
      simp only [respFitsGuard, decide_eq_true_eq]; split_ifs with h
      · change (BitCodec.encode (6 : Nat) ++ BitCodec.encode k ++ BitCodec.encode hdr).length ≤ 40000
        simp only [List.length_append]
        refine le_40000_of_mul9 (S := drKeyByteSum k + hdrByteSum hdr) (C := 113) ?_ h (rfl)
        rw [Nat.add_assoc]
        have hp := Nat.add_le_add (Nat.le_of_eq (encode_drKey_len k)) (encode_hdr_len hdr)
        rw [mul9_plus] at hp
        exact Nat.le_trans (Nat.add_le_add (hTag 6 (by decide)) hp)
          (by rw [Nat.add_left_comm 10])
      · exact hNone
  | drKeyResp k =>
      simp only [respFitsGuard, decide_eq_true_eq]; split_ifs with h
      · change (BitCodec.encode (8 : Nat) ++ BitCodec.encode k).length ≤ 40000
        simp only [List.length_append]
        exact le_40000_of_mul9 (C := 13)
          (Nat.le_trans (Nat.add_le_add (hTag 8 (by decide)) (Nat.le_of_eq (encode_drKey_len k)))
            (by rw [Nat.add_left_comm 10])) h (rfl)
      · exact hNone

theorem guardResp_shortAnsAt {S : Setup} {n : Nat} (hn : ramWireMin ≤ n)
    (q : KeyIndQuery S) (r : KeyIndResponse) :
    ShortAnsAt (keyIndSpec S) (fun _ => n) q (guardResp r) := by
  show (BitCodec.encode (⟨q, guardResp r⟩ : Σ q' : (keyIndSpec S).Domain, (keyIndSpec S).Range q')).length ≤
    (BitCodec.encode q).length + n
  change (BitCodec.encode q ++ BitCodec.encode (guardResp r)).length ≤ _
  have hL := bitCodec_encode_guardResp_le r
  simp only [List.length_append]
  exact Nat.add_le_add_left (Nat.le_trans hL (Nat.le_trans (Nat.le_of_ble_eq_true (rfl)) hn)) _

/-! ## 2. Wrapper Functions & `shcrWitnessProg` -/

@[expose] def sumBundleStmt (src dst tmp1 tmp2 tmp3 : Nat) : FStmt :=
  seqList [
    .getField tmp1 src 0, .bytesLen dst tmp1,
    .getField tmp2 src 1, .getField tmp2 tmp2 1,
    .getField tmp1 tmp2 0, .bytesLen tmp1 tmp1, .natOp dst .add dst tmp1,
    .getField tmp2 tmp2 1,
    .getField tmp1 tmp2 0, .bytesLen tmp1 tmp1, .natOp dst .add dst tmp1,
    .getField tmp2 tmp2 1,
    .getField tmp1 tmp2 0, .getTag tmp3 tmp1, .constNat tmp1 0, .natOp tmp3 .eq tmp3 tmp1,
    .ifTrue tmp3 .skip (seqList [
      .getField tmp1 tmp2 0, .getPay tmp1 tmp1, .getField tmp1 tmp1 1,
      .bytesLen tmp1 tmp1, .natOp dst .add dst tmp1]),
    .getField tmp2 tmp2 1, .getField tmp2 tmp2 1,
    .getField tmp1 tmp2 0, .bytesLen tmp1 tmp1, .natOp dst .add dst tmp1,
    .getField tmp1 tmp2 1, .bytesLen tmp1 tmp1, .natOp dst .add dst tmp1]

@[expose] def sumHdrStmt (src dst tmp1 tmp2 : Nat) : FStmt :=
  seqList [
    .getField tmp1 src 0, .bytesLen dst tmp1,
    .getField tmp2 src 1,
    .getField tmp1 tmp2 0, .bytesLen tmp1 tmp1, .natOp dst .add dst tmp1,
    .getField tmp2 tmp2 1, .getField tmp2 tmp2 1, .getField tmp2 tmp2 1,
    .getField tmp1 tmp2 1, .bytesLen tmp1 tmp1, .natOp dst .add dst tmp1]

@[expose] def sumDrKeyStmt (src dst tmp1 tmp2 : Nat) : FStmt :=
  seqList [
    .getField tmp1 src 0, .bytesLen dst tmp1,
    .getField tmp2 src 1,
    .getField tmp1 tmp2 0, .bytesLen tmp1 tmp1, .natOp dst .add dst tmp1,
    .getField tmp1 tmp2 1, .bytesLen tmp1 tmp1, .natOp dst .add dst tmp1]

@[expose] def guardMkNoneStmt : FStmt := seqList [.constUnit 2, .mkTag 0 0 2]
@[expose] def guardCheckSumStmt : FStmt :=
  seqList [.constNat 3 shcrRespByteCap, .natOp 4 .le 2 3, .ifTrue 4 .skip guardMkNoneStmt]
@[expose] def guardBranch (t : Nat) (body rest : FStmt) : FStmt :=
  seqList [.constNat 3 t, .natOp 4 .eq 1 3, .ifTrue 4 body rest]
@[expose] def guardDispatch : List (Nat × FStmt) → FStmt
  | [] => guardMkNoneStmt
  | (t, body) :: rest => guardBranch t body (guardDispatch rest)
@[expose] def sumPairStmt : FStmt :=
  seqList [.getField 6 5 0, .bytesLen 2 6, .getField 6 5 1, .bytesLen 6 6, .natOp 2 .add 2 6]
@[expose] def sumBytesStmt : FStmt := .bytesLen 2 5
@[expose] def sumUnfreshStmt : FStmt :=
  seqList [.getField 6 5 0, sumDrKeyStmt 6 2 7 8, .getField 6 5 1, sumHdrStmt 6 9 7 8, .natOp 2 .add 2 9]
@[expose] def guardWrap (s : FStmt) : FStmt := seqList [.getPay 5 0, s, guardCheckSumStmt]

@[expose] def guardBranches : List (Nat × FStmt) :=
  [(0, .skip), (7, .skip), (1, guardWrap sumPairStmt), (3, guardWrap sumPairStmt),
   (2, guardWrap sumBytesStmt), (10, guardWrap sumBytesStmt),
   (4, guardWrap (sumBundleStmt 5 2 6 7 8)), (5, guardWrap (sumHdrStmt 5 2 6 7)),
   (6, guardWrap sumUnfreshStmt), (8, guardWrap (sumDrKeyStmt 5 2 6 7))]

@[expose] def guardRespFn : FFunc :=
  { arity := 1, nLocals := 10, body := FStmt.seq (.getTag 1 0) (guardDispatch guardBranches) }

@[expose] def idGuardResp : Nat := 73
@[expose] def idWInit : Nat := 74
@[expose] def idWHandle1 : Nat := 75
@[expose] def idWOnHalt1 : Nat := 76
@[expose] def idWResume : Nat := 77
@[expose] def idWHandle2 : Nat := 78
@[expose] def idWFinish : Nat := 79

@[expose] def wInitFn : FFunc :=
  { arity := 1, nLocals := 5
    body := seqList [.call 1 idShcrInit [0], .constNat 2 0, .constNat 3 0,
      .mkTuple 4 [2, 3], .mkTuple 0 [1, 4]] }

@[expose] def wHandle1Fn (mOnCap mOffCap : Nat) : FFunc :=
  let mkShort : FStmt := seqList [.constUnit 8, .mkTag 8 0 8, .mkTuple 9 [0, 8], .mkTag 0 0 9]
  { arity := 2, nLocals := 12
    body := seqList [.getField 2 0 0, .getField 3 0 1, .getField 4 3 0, .getField 5 3 1,
      .getTag 6 1, .constNat 7 9, .natOp 8 .eq 6 7,
      .ifTrue 8
        (seqList [.constNat 7 mOffCap, .natOp 8 .lt 5 7,
          .ifTrue 8 (seqList [.call 9 idShcrHandle1 [2, 1], .getPay 9 9,
            .getField 2 9 0, .getField 10 9 1, .call 10 idGuardResp [10],
            .constNat 7 1, .natOp 5 .add 5 7, .mkTuple 3 [4, 5], .mkTuple 2 [2, 3],
            .mkTuple 9 [2, 10], .mkTag 0 0 9]) mkShort])
        (seqList [.constNat 7 mOnCap, .natOp 8 .lt 4 7,
          .ifTrue 8 (seqList [.call 9 idShcrHandle1 [2, 1],
            .getTag 6 9, .constNat 7 0, .natOp 8 .eq 6 7,
            .ifTrue 8
              (seqList [.getPay 9 9, .getField 2 9 0, .getField 10 9 1, .call 10 idGuardResp [10],
                .constNat 7 1, .natOp 4 .add 4 7, .mkTuple 3 [4, 5], .mkTuple 2 [2, 3],
                .mkTuple 9 [2, 10], .mkTag 0 0 9])
              (seqList [.getPay 9 9, .getField 2 9 0, .getField 10 9 1,
                .mkTuple 2 [2, 3], .mkTuple 9 [2, 10], .mkTag 0 1 9])]) mkShort])] }

@[expose] def wOnHalt1Fn : FFunc :=
  { arity := 1, nLocals := 6
    body := seqList [.getField 1 0 0, .getField 2 0 1, .call 3 idShcrOnHalt1 [1],
      .getField 4 3 0, .getField 5 3 1, .mkTuple 4 [4, 2], .mkTuple 0 [4, 5]] }

@[expose] def wResumeFn : FFunc :=
  { arity := 2, nLocals := 12
    body := seqList [.getField 2 0 0, .getField 3 0 1, .getField 4 3 0, .getField 5 3 1,
      .call 6 idShcrResume [2, 1], .getTag 7 6, .constNat 8 0, .natOp 9 .eq 7 8,
      .ifTrue 9 (seqList [.getPay 6 6, .getField 2 6 0, .getField 10 6 1,
        .call 10 idGuardResp [10], .constNat 8 1, .natOp 4 .add 4 8,
        .mkTuple 3 [4, 5], .mkTuple 2 [2, 3], .mkTuple 6 [2, 10], .mkTag 0 0 6]) (.mov 0 6)] }

@[expose] def wHandle2Fn (mOnCap mOffCap : Nat) : FFunc :=
  let mkShort : FStmt := seqList [.constUnit 8, .mkTag 8 0 8, .mkTuple 0 [0, 8]]
  { arity := 2, nLocals := 12
    body := seqList [.getField 2 0 0, .getField 3 0 1, .getField 4 3 0, .getField 5 3 1,
      .getTag 6 1, .constNat 7 9, .natOp 8 .eq 6 7,
      .ifTrue 8
        (seqList [.constNat 7 mOffCap, .natOp 8 .lt 5 7,
          .ifTrue 8 (seqList [.call 9 idShcrHandle2 [2, 1], .getField 2 9 0, .getField 10 9 1,
            .call 10 idGuardResp [10], .constNat 7 1, .natOp 5 .add 5 7,
            .mkTuple 3 [4, 5], .mkTuple 2 [2, 3], .mkTuple 0 [2, 10]]) mkShort])
        (seqList [.constNat 7 mOnCap, .natOp 8 .lt 4 7,
          .ifTrue 8 (seqList [.call 9 idShcrHandle2 [2, 1], .getField 2 9 0, .getField 10 9 1,
            .call 10 idGuardResp [10], .constNat 7 1, .natOp 4 .add 4 7,
            .mkTuple 3 [4, 5], .mkTuple 2 [2, 3], .mkTuple 0 [2, 10]]) mkShort])] }

@[expose] def wFinishFn : FFunc :=
  { arity := 2, nLocals := 5, body := seqList [.getField 2 0 0, .call 0 idShcrFinish [2, 1]] }

@[expose] def shcrWrapFns (b : QueryBudget) : Array FFunc :=
  #[guardRespFn, wInitFn, wHandle1Fn (min b.q_on b.q_total) (min b.q_ro b.q_total), wOnHalt1Fn,
    wResumeFn, wHandle2Fn (min b.q_on b.q_total) (min b.q_ro b.q_total), wFinishFn]

@[expose] def shcrWitnessProg (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    FProg :=
  shcrFProg tb? sIdx S b ++ shcrWrapFns b

/-! ## 3. Evaluation of `guardRespFn` -/

private def PureOk (s : FStmt) (env : FEnv) (steps heap : Nat) (P : FEnv → Prop) : Prop :=
  ∃ env' c, evalPureBlock s env = some (env', c) ∧ P env' ∧
    c.steps ≤ steps ∧ c.bulk = 0 ∧ c.q = 0 ∧ c.heap ≤ heap

private theorem PureOk.seq {s1 s2 : FStmt} {env : FEnv} {st1 hp1 st2 hp2 : Nat} {P Q : FEnv → Prop}
    (h1 : PureOk s1 env st1 hp1 P) (h2 : ∀ e1, P e1 → PureOk s2 e1 st2 hp2 Q) :
    PureOk (s1.seq s2) env (st1 + st2) (hp1 + hp2) Q := by
  rcases h1 with ⟨e1, c1, hEv1, hP, hs1, hb1, hq1, hh1⟩
  rcases h2 e1 hP with ⟨e2, c2, hEv2, hQ, hs2, hb2, hq2, hh2⟩
  exact ⟨e2, c1 + c2, by simp [evalPureBlock, hEv1, hEv2], hQ,
    Nat.add_le_add hs1 hs2, by change c1.bulk + c2.bulk = 0; rw [hb1, hb2],
    by change c1.q + c2.q = 0; rw [hq1, hq2], Nat.add_le_add hh1 hh2⟩

private theorem PureOk.mono {s : FStmt} {env : FEnv} {st1 st2 hp1 hp2 : Nat} {P Q : FEnv → Prop}
    (h : PureOk s env st1 hp1 P) (hs : st1 ≤ st2) (hh : hp1 ≤ hp2) (hP : ∀ e, P e → Q e) :
    PureOk s env st2 hp2 Q := by
  rcases h with ⟨e', c, hEv, hp, hcs, hcb, hcq, hch⟩
  exact ⟨e', c, hEv, hP e' hp, Nat.le_trans hcs hs, hcb, hcq, Nat.le_trans hch hh⟩

private theorem evalPureBlock_sumDrKey (k : DRKey) (env : FEnv) {src dst t1 t2 : Nat}
    (hSrc : env src = drKeyToFVal k) (hsd : src ≠ dst) (hs1 : src ≠ t1) (_hs2 : src ≠ t2)
    (hd1 : dst ≠ t1) (hd2 : dst ≠ t2) (h12 : t1 ≠ t2) :
    PureOk (sumDrKeyStmt src dst t1 t2) env 20 16
      (fun e => e dst = .nat (drKeyByteSum k) ∧ ∀ v, v ≠ dst → v ≠ t1 → v ≠ t2 → e v = env v) := by
  rcases k with ⟨rk, ck, pk⟩
  refine ⟨?e, ?c, ?hev, ⟨?hd, ?hp⟩, ?hs, ?hb, ?hq, ?hh⟩
  case hev =>
    simp [sumDrKeyStmt, seqList, evalPureBlock, evalPureAtom, drKeyToFVal, hSrc,
      FBinOp.eval, MainSecurity.RAMBinOp.eval, Function.update,
      hsd, hs1, hd1, hd2, hd2.symm, h12.symm]
    constructor <;> rfl
  case hd => simp [Function.update, drKeyByteSum]
  case hp => intro v hvd hv1 hv2; simp [Function.update, hvd, hv1, hv2]
  all_goals decide

private theorem evalPureBlock_sumHdr (h : HandshakeHdr) (env : FEnv) {src dst t1 t2 : Nat}
    (hSrc : env src = handshakeHdrToFVal h) (hsd : src ≠ dst) (hs1 : src ≠ t1) (_hs2 : src ≠ t2)
    (hd1 : dst ≠ t1) (hd2 : dst ≠ t2) (h12 : t1 ≠ t2) :
    PureOk (sumHdrStmt src dst t1 t2) env 25 16
      (fun e => e dst = .nat (hdrByteSum h) ∧ ∀ v, v ≠ dst → v ≠ t1 → v ≠ t2 → e v = env v) := by
  rcases h with ⟨ikA, ekA, spkId, opkId?, pqspkId, kemCt⟩
  refine ⟨?e, ?c, ?hev, ⟨?hd, ?hp⟩, ?hs, ?hb, ?hq, ?hh⟩
  case hev =>
    simp [sumHdrStmt, seqList, evalPureBlock, evalPureAtom, handshakeHdrToFVal, hSrc,
      FBinOp.eval, MainSecurity.RAMBinOp.eval, Function.update,
      hsd, hs1, hd1, hd2, hd2.symm, h12.symm]
    constructor <;> rfl
  case hd => simp [Function.update, hdrByteSum]
  case hp => intro v hvd hv1 hv2; simp [Function.update, hvd, hv1, hv2]
  all_goals decide

private theorem evalPureBlock_sumBundle (b : PreKeyBundleInput) (env : FEnv) {src dst t1 t2 t3 : Nat}
    (hSrc : env src = preKeyBundleToFVal b) (hsd : src ≠ dst) (hs1 : src ≠ t1) (_hs2 : src ≠ t2) (_hs3 : src ≠ t3)
    (hd1 : dst ≠ t1) (hd2 : dst ≠ t2) (hd3 : dst ≠ t3)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3) :
    PureOk (sumBundleStmt src dst t1 t2 t3) env 55 40
      (fun e => e dst = .nat (bundleByteSum b) ∧
        ∀ v, v ≠ dst → v ≠ t1 → v ≠ t2 → v ≠ t3 → e v = env v) := by
  rcases b with ⟨ikB, spkId, spkB, spkSig, opkB?, pqspkId, pqspkB, pqspkSig⟩
  cases opkB? with
  | none =>
      refine ⟨?e, ?c, ?hev, ⟨?hd, ?hp⟩, ?hs, ?hb, ?hq, ?hh⟩
      case hev => simp [sumBundleStmt, seqList, evalPureBlock, evalPureAtom, preKeyBundleToFVal, optToFVal, hSrc, FBinOp.eval, MainSecurity.RAMBinOp.eval, Function.update, hsd, hs1, hd1, hd2, hd3, h23, hd2.symm, h12.symm, h13.symm]; constructor <;> rfl
      case hd => simp [Function.update, bundleByteSum]
      case hp => intro v hvd hv1 hv2 hv3; simp [Function.update, hvd, hv1, hv2, hv3]
      all_goals decide
  | some op =>
      rcases op with ⟨opkId, opkPk⟩
      refine ⟨?e2, ?c2, ?hev2, ⟨?hd2, ?hp2⟩, ?hs2, ?hb2, ?hq2, ?hh2⟩
      case hev2 => simp [sumBundleStmt, seqList, evalPureBlock, evalPureAtom, preKeyBundleToFVal, optToFVal, hSrc, FBinOp.eval, MainSecurity.RAMBinOp.eval, Function.update, hsd, hs1, hd1, hd2, hd3, h23, hd2.symm, h12.symm, h13.symm]; constructor <;> rfl
      case hd2 => simp [Function.update, bundleByteSum]
      case hp2 => intro v hvd hv1 hv2 hv3; simp [Function.update, hvd, hv1, hv2, hv3]
      all_goals decide

private theorem evalPureBlock_guardMkNone (env : FEnv) :
    PureOk guardMkNoneStmt env 5 5 (fun e => e 0 = keyIndRespToFVal .noneResp) := by
  refine ⟨?e, ?c, ?hev, ?h0, ?hs, ?hb, ?hq, ?hh⟩
  case hev => simp [guardMkNoneStmt, seqList, evalPureBlock, evalPureAtom]; constructor <;> rfl
  case h0 => simp [Function.update, keyIndRespToFVal]
  all_goals decide

private theorem evalPureBlock_guardCheckSum (env : FEnv) {n : Nat} {r : KeyIndResponse}
    (h0 : env 0 = keyIndRespToFVal r) (h2 : env 2 = .nat n) :
    PureOk guardCheckSumStmt env 15 10
      (fun e => e 0 = if n ≤ shcrRespByteCap then keyIndRespToFVal r
                      else keyIndRespToFVal .noneResp) := by
  by_cases h : n ≤ shcrRespByteCap
  · refine ⟨?e1, ?c1, ?hev1, ?h01, ?hs1, ?hb1, ?hq1, ?hh1⟩
    case hev1 => simp [guardCheckSumStmt, guardMkNoneStmt, seqList, evalPureBlock, evalPureAtom, h2, FBinOp.eval, Function.update, h]; constructor <;> rfl
    case h01 => simp [Function.update, h0, h]
    all_goals decide
  · refine ⟨?e2, ?c2, ?hev2, ?h02, ?hs2, ?hb2, ?hq2, ?hh2⟩
    case hev2 => simp [guardCheckSumStmt, guardMkNoneStmt, seqList, evalPureBlock, evalPureAtom, h2, FBinOp.eval, Function.update, h]; constructor <;> rfl
    case h02 => simp [Function.update, keyIndRespToFVal, h]
    all_goals decide

private theorem sub_le_of_mul_succ {c n a K : Nat} (h : c * (n + 1) + a ≤ K) :
    c * n + a ≤ K - c :=
  Nat.le_sub_of_add_le (by rw [Nat.mul_succ, Nat.add_right_comm] at h; exact h)

private theorem sub_mul_succ_le {c n K : Nat} : K - c * (n + 1) ≤ K - c - c * n := by
  rw [Nat.sub_sub, Nat.mul_succ, Nat.add_comm]

private theorem one_add_sub3 {x K : Nat} (hx : x ≤ K - 3) (h3 : 3 ≤ K) : 1 + x ≤ K - 2 := by
  rw [Nat.add_comm]
  exact Nat.le_sub_of_add_le (by rw [Nat.add_assoc]; exact Nat.add_le_of_le_sub h3 hx)

private theorem evalPureBlock_guardDispatch :
    ∀ (bs : List (Nat × FStmt)) (t K H : Nat) (env : FEnv) (target : FVal),
      env 1 = .nat t → 3 * bs.length + 5 ≤ K → 4 * bs.length + 5 ≤ H →
      (∀ b, (t, b) ∈ bs → ∀ e, e 0 = env 0 →
        PureOk b e (K - 3 * bs.length) (H - 4 * bs.length) (fun e' => e' 0 = target)) →
      ((∀ b, (t, b) ∉ bs) → target = keyIndRespToFVal .noneResp) →
      PureOk (guardDispatch bs) env K H (fun e' => e' 0 = target)
  | [], _, K, H, env, target, _, hK, hH, _, hDef => by
      simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at hK hH
      exact (evalPureBlock_guardMkNone env).mono hK hH (fun _ h => by rw [h, hDef (by simp)])
  | (t0, body) :: rest, t, K, H, env, target, h1, hK, hH, hHit, hDef => by
      let env1 := Function.update (Function.update env 3 (.nat t0)) 4 (.bool (decide (t = t0)))
      have hSub : PureOk (if t = t0 then body else guardDispatch rest) env1 (K - 3) (H - 4)
          (fun e' => e' 0 = target) := by
        by_cases ht : t = t0
        · simp only [ht, ↓reduceIte]; subst ht
          exact (hHit body (by simp) env1 (by simp [env1])).mono
            (Nat.sub_le_sub_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _)
            (Nat.sub_le_sub_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _) fun _ h => h
        · simp only [ht, ↓reduceIte]
          exact evalPureBlock_guardDispatch rest t (K - 3) (H - 4) env1 target (by simp [env1, h1])
            (sub_le_of_mul_succ hK) (sub_le_of_mul_succ hH)
            (fun b hb e he => (hHit b (by simp [hb]) e (by simpa [env1] using he)).mono
              sub_mul_succ_le sub_mul_succ_le fun _ h => h)
            (fun hNone => hDef fun b hb => (List.mem_cons.mp hb).elim
              (fun hEq => ht (Prod.mk.inj hEq).1) (hNone b))
      rcases hSub with ⟨e', c, hEv, h0, hs, hb, hq, hh⟩
      have h1s : PureOk (.constNat 3 t0) env 1 2 (fun e => e = Function.update env 3 (.nat t0)) :=
        ⟨_, { steps := 1, heap := 2 }, by simp [evalPureBlock, evalPureAtom], rfl, by decide, rfl, rfl, by decide⟩
      have h2s : PureOk (.natOp 4 .eq 1 3) (Function.update env 3 (.nat t0)) 1 2 (fun e => e = env1) :=
        ⟨_, { steps := 1, heap := 2 }, by simp [evalPureBlock, evalPureAtom, h1, FBinOp.eval, env1], rfl, by decide, rfl, rfl, by decide⟩
      have h5K : 5 ≤ K := Nat.le_trans (Nat.le_add_left 5 _) hK
      have h5H : 5 ≤ H := Nat.le_trans (Nat.le_add_left 5 _) hH
      have hIte : PureOk (.ifTrue 4 body (guardDispatch rest)) env1 (K - 2) (H - 4) (fun e => e 0 = target) := by
        refine ⟨e', { steps := 1 } + c, ?_, h0,
          by change 1 + c.steps ≤ K - 2; exact one_add_sub3 hs (Nat.le_trans (by decide : 3 ≤ 5) h5K),
          by change 0 + c.bulk = 0; rw [Nat.zero_add, hb],
          by change 0 + c.q = 0; rw [Nat.zero_add, hq],
          by change 0 + c.heap ≤ H - 4; rw [Nat.zero_add]; exact hh⟩
        by_cases ht : t = t0 <;> simp [evalPureBlock, env1, ht] at hEv ⊢ <;> rw [hEv]
      exact (PureOk.seq h1s fun _ ha => by subst ha; exact PureOk.seq h2s fun _ hb => by subst hb; exact hIte).mono
        (by rw [← Nat.add_assoc, Nat.add_comm 2, Nat.sub_add_cancel (Nat.le_trans (by decide : 2 ≤ 5) h5K)])
        (by rw [← Nat.add_assoc, Nat.add_comm 4, Nat.sub_add_cancel (Nat.le_trans (by decide : 4 ≤ 5) h5H)])
        fun _ h => h

theorem eval_guardRespFn {ι : Type} {W : OracleSpec ι}
    (oracleSem : OracleHandler W) (p : FProg) (fuel : Nat) (r : KeyIndResponse) :
    ∃ env' c, env' 0 = keyIndRespToFVal (guardResp r) ∧
      c.steps ≤ 140 ∧ c.bulk = 0 ∧ c.q = 0 ∧ c.heap ≤ 100 ∧
      evalFStmt oracleSem p fuel guardRespFn.body (mkCalleeEnv [keyIndRespToFVal r]) =
        pure (some (env', c)) := by
  suffices h : PureOk guardRespFn.body (mkCalleeEnv [keyIndRespToFVal r]) 140 100
      (fun e => e 0 = keyIndRespToFVal (guardResp r)) by
    rcases h with ⟨env', c, hEv, h0, hs, hb, hq, hh⟩
    exact ⟨env', c, h0, hs, hb, hq, hh, evalFStmt_of_evalPureBlock fuel hEv⟩
  have hStep : ∀ (t : Nat) (pay : FVal), keyIndRespToFVal r = .tagged t pay →
      (∀ b, (t, b) ∈ guardBranches → ∀ e, e 0 = keyIndRespToFVal r →
        PureOk b e 105 56 (fun e' => e' 0 = keyIndRespToFVal (guardResp r))) →
      ((∀ b, (t, b) ∉ guardBranches) →
        keyIndRespToFVal (guardResp r) = keyIndRespToFVal .noneResp) →
      PureOk guardRespFn.body (mkCalleeEnv [keyIndRespToFVal r]) 140 100
        (fun e => e 0 = keyIndRespToFVal (guardResp r)) := by
    intro t pay hShape hHit hDef
    have hTag : PureOk (.getTag 1 0) (mkCalleeEnv [keyIndRespToFVal r]) 1 2
        (fun e => e 0 = keyIndRespToFVal r ∧ e 1 = .nat t) :=
      ⟨Function.update (mkCalleeEnv [keyIndRespToFVal r]) 1 (.nat t), { steps := 1, heap := 2 },
        by simp [evalPureBlock, evalPureAtom, mkCalleeEnv, hShape],
        ⟨by simp [mkCalleeEnv], by simp⟩, by decide, rfl, rfl, by decide⟩
    dsimp only [guardRespFn]
    exact PureOk.mono (PureOk.seq hTag fun e0 ⟨he0, he1⟩ =>
      evalPureBlock_guardDispatch guardBranches t 135 96 e0 (keyIndRespToFVal (guardResp r))
        he1 (by decide) (by decide) (fun b hb e he => hHit b hb e (he.trans he0)) hDef)
      (by decide) (by decide) fun _ h => h
  have hPay : ∀ (sSum : FStmt) (t n : Nat) (pay : FVal) (e : FEnv),
      e 0 = keyIndRespToFVal r → keyIndRespToFVal r = .tagged t pay →
      PureOk sSum (Function.update e 5 pay) 70 40
        (fun e1 => e1 2 = .nat n ∧ e1 0 = keyIndRespToFVal r) →
      (if n ≤ shcrRespByteCap then keyIndRespToFVal r else keyIndRespToFVal .noneResp) =
        keyIndRespToFVal (guardResp r) →
      PureOk (guardWrap sSum) e 105 56 (fun e' => e' 0 = keyIndRespToFVal (guardResp r)) := by
    intro sSum t n pay e he hSh hSum hEq
    dsimp only [guardWrap, seqList]
    have hP : PureOk (.getPay 5 0) e 1 0 (fun e1 => e1 = Function.update e 5 pay) :=
      ⟨Function.update e 5 pay, { steps := 1 }, by simp [evalPureBlock, evalPureAtom, he, hSh],
        rfl, by decide, rfl, rfl, by decide⟩
    exact PureOk.mono (PureOk.seq hP fun _ h => by
      subst h; exact PureOk.seq hSum fun e1 ⟨h12, h10⟩ => evalPureBlock_guardCheckSum e1 h10 h12)
      (by decide) (by decide) (fun _ h => by rw [h, hEq])
  cases r with
  | noneResp | acceptFreshResp =>
      first | refine hStep 0 .unit rfl (fun b hb e he => ?_) (by simp [guardBranches])
            | refine hStep 7 .unit rfl (fun b hb e he => ?_) (by simp [guardBranches])
      simp [guardBranches] at hb; subst hb
      exact ⟨e, {}, rfl, by simpa [guardResp, respFitsGuard] using he, by decide, rfl, rfl, by decide⟩
  | initPrinResp a b | corrResp a b =>
      first | refine hStep 1 _ rfl (fun st hb e he => ?_) (by simp [guardBranches])
            | refine hStep 3 _ rfl (fun st hb e he => ?_) (by simp [guardBranches])
      simp [guardBranches] at hb; subst hb
      refine hPay _ _ (a.length + b.length) _ e he rfl
        ⟨Function.update (Function.update (Function.update (Function.update
          (Function.update e 5 (.tuple [.bytes a, .bytes b])) 6 (.bytes a)) 2 (.nat a.length))
          6 (.nat b.length)) 2 (.nat (a.length + b.length)),
          { steps := 1 } + ({ steps := 1, heap := 2 } + ({ steps := 1 } + ({ steps := 1, heap := 2 } +
            { steps := 1, heap := 2 }))),
          by simp [sumPairStmt, seqList, evalPureBlock, evalPureAtom, FBinOp.eval,
            MainSecurity.RAMBinOp.eval, Function.update],
          ⟨by simp [Function.update], by simp [Function.update, he]⟩,
          by decide, rfl, rfl, by decide⟩
        (by simp [guardResp, respFitsGuard]; split_ifs <;> rfl)
  | pkResp pk | spkSkResp pk =>
      first | refine hStep 2 _ rfl (fun st hb e he => ?_) (by simp [guardBranches])
            | refine hStep 10 _ rfl (fun st hb e he => ?_) (by simp [guardBranches])
      simp [guardBranches] at hb; subst hb
      refine hPay _ _ pk.length _ e he rfl
        ⟨Function.update (Function.update e 5 (.bytes pk)) 2 (.nat pk.length), { steps := 1, heap := 2 },
          by simp [sumBytesStmt, evalPureBlock, evalPureAtom], ⟨by simp, by simp [he]⟩,
          by decide, rfl, rfl, by decide⟩ (by simp [guardResp, respFitsGuard]; split_ifs <;> rfl)
  | bundleResp bd =>
      refine hStep 4 _ rfl (fun st hb e he => ?_) (by simp [guardBranches])
      simp [guardBranches] at hb; subst hb
      exact hPay _ 4 (bundleByteSum bd) _ e he rfl
        ((evalPureBlock_sumBundle bd _ (by simp) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mono (by decide) (by decide)
          fun e1 ⟨h2, hP⟩ =>
          ⟨h2, by rw [hP 0 (by decide) (by decide) (by decide) (by decide)]; simp [he]⟩)
        (by simp [guardResp, respFitsGuard]; split_ifs <;> rfl)
  | hdrResp hdr =>
      refine hStep 5 _ rfl (fun st hb e he => ?_) (by simp [guardBranches])
      simp [guardBranches] at hb; subst hb
      exact hPay _ 5 (hdrByteSum hdr) _ e he rfl
        ((evalPureBlock_sumHdr hdr _ (by simp) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)).mono
          (by decide) (by decide) fun e1 ⟨h2, hP⟩ =>
          ⟨h2, by rw [hP 0 (by decide) (by decide) (by decide)]; simp [he]⟩)
        (by simp [guardResp, respFitsGuard]; split_ifs <;> rfl)
  | drKeyResp k =>
      refine hStep 8 _ rfl (fun st hb e he => ?_) (by simp [guardBranches])
      simp [guardBranches] at hb; subst hb
      exact hPay _ 8 (drKeyByteSum k) _ e he rfl
        ((evalPureBlock_sumDrKey k _ (by simp) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)).mono
          (by decide) (by decide) fun e1 ⟨h2, hP⟩ =>
          ⟨h2, by rw [hP 0 (by decide) (by decide) (by decide)]; simp [he]⟩)
        (by simp [guardResp, respFitsGuard]; split_ifs <;> rfl)
  | initUnfreshResp k hdr =>
      refine hStep 6 _ rfl (fun st hb e he => ?_) (by simp [guardBranches])
      simp [guardBranches] at hb; subst hb
      refine hPay _ 6 (drKeyByteSum k + hdrByteSum hdr) _ e he rfl ?_
        (by simp [guardResp, respFitsGuard]; split_ifs <;> rfl)
      dsimp only [sumUnfreshStmt, seqList]
      let e1 := Function.update e 5 (.tuple [drKeyToFVal k, handshakeHdrToFVal hdr])
      exact PureOk.mono (PureOk.seq (⟨Function.update e1 6 (drKeyToFVal k), { steps := 1 },
        by simp [e1, evalPureBlock, evalPureAtom], ⟨by simp [e1, he], by simp [e1], by simp⟩,
        by decide, rfl, rfl, by decide⟩ : PureOk (.getField 6 5 0) e1 1 0
          (fun e2 => e2 0 = keyIndRespToFVal (.initUnfreshResp k hdr) ∧
            e2 5 = .tuple [drKeyToFVal k, handshakeHdrToFVal hdr] ∧ e2 6 = drKeyToFVal k))
        fun e2 ⟨h20, h25, h26⟩ =>
        PureOk.seq (evalPureBlock_sumDrKey k e2 h26 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)) fun e3 ⟨h32, hP3⟩ =>
        PureOk.seq (⟨Function.update e3 6 (handshakeHdrToFVal hdr), { steps := 1 },
          by simp [evalPureBlock, evalPureAtom, hP3 5 (by decide) (by decide) (by decide), h25],
          ⟨by simp [hP3 0 (by decide) (by decide) (by decide), h20], by simp [h32], by simp⟩,
          by decide, rfl, rfl, by decide⟩ : PureOk (.getField 6 5 1) e3 1 0
            (fun e4 => e4 0 = keyIndRespToFVal (.initUnfreshResp k hdr) ∧
              e4 2 = .nat (drKeyByteSum k) ∧ e4 6 = handshakeHdrToFVal hdr))
        fun e4 ⟨h40, h42, h46⟩ =>
        PureOk.seq (evalPureBlock_sumHdr hdr e4 h46 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)) fun e5 ⟨h59, hP5⟩ =>
        (⟨Function.update e5 2 (.nat (drKeyByteSum k + hdrByteSum hdr)), { steps := 1, heap := 2 },
          by simp [evalPureBlock, evalPureAtom, hP5 2 (by decide) (by decide) (by decide), h42, h59,
            FBinOp.eval, MainSecurity.RAMBinOp.eval],
          ⟨by simp, by simp [hP5 0 (by decide) (by decide) (by decide), h40]⟩,
          by decide, rfl, rfl, by decide⟩ : PureOk (.natOp 2 .add 2 9) e5 1 2
            (fun e6 => e6 2 = .nat (drKeyByteSum k + hdrByteSum hdr) ∧
              e6 0 = keyIndRespToFVal (.initUnfreshResp k hdr))))
        (by decide) (by decide) fun _ h => h
  | dhSecretsResp _ _ _ _ => exact hStep 9 _ rfl (fun _ hb => by simp [guardBranches] at hb) (fun _ => rfl)

/-! ## 4. Structural & Tight Code-Size Properties of `shcrWitnessProg` -/

theorem shcrWitnessProg_size (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    Array.size (shcrWitnessProg tb? sIdx S b) = 80 := by
  simp [shcrWitnessProg, shcrFProg_array_size, shcrFProgCount, shcrWrapFns]

theorem shcrWitnessProg_get_lt (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget)
    {i : Nat} (hi : i < 73) :
    (shcrWitnessProg tb? sIdx S b)[i]? = (shcrFProg tb? sIdx S b)[i]? := by
  have hlt : i < Array.size (shcrFProg tb? sIdx S b) := by
    rw [shcrFProg_array_size]; exact hi
  exact Array.getElem?_append_left hlt

theorem shcrWitnessProg_get_73 (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrWitnessProg tb? sIdx S b)[idGuardResp]? = some guardRespFn := by
  simp [shcrWitnessProg, idGuardResp, shcrFProg_array_size, shcrFProgCount, shcrWrapFns]
theorem shcrWitnessProg_get_74 (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrWitnessProg tb? sIdx S b)[idWInit]? = some wInitFn := by
  simp [shcrWitnessProg, idWInit, shcrFProg_array_size, shcrFProgCount, shcrWrapFns]
theorem shcrWitnessProg_get_75 (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrWitnessProg tb? sIdx S b)[idWHandle1]? = some (wHandle1Fn (min b.q_on b.q_total) (min b.q_ro b.q_total)) := by
  simp [shcrWitnessProg, idWHandle1, shcrFProg_array_size, shcrFProgCount, shcrWrapFns]
theorem shcrWitnessProg_get_76 (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrWitnessProg tb? sIdx S b)[idWOnHalt1]? = some wOnHalt1Fn := by
  simp [shcrWitnessProg, idWOnHalt1, shcrFProg_array_size, shcrFProgCount, shcrWrapFns]
theorem shcrWitnessProg_get_77 (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrWitnessProg tb? sIdx S b)[idWResume]? = some wResumeFn := by
  simp [shcrWitnessProg, idWResume, shcrFProg_array_size, shcrFProgCount, shcrWrapFns]
theorem shcrWitnessProg_get_78 (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrWitnessProg tb? sIdx S b)[idWHandle2]? = some (wHandle2Fn (min b.q_on b.q_total) (min b.q_ro b.q_total)) := by
  simp [shcrWitnessProg, idWHandle2, shcrFProg_array_size, shcrFProgCount, shcrWrapFns]
theorem shcrWitnessProg_get_79 (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrWitnessProg tb? sIdx S b)[idWFinish]? = some wFinishFn := by
  simp [shcrWitnessProg, idWFinish, shcrFProg_array_size, shcrFProgCount, shcrWrapFns]

private def eraseNatStmt : FStmt → FStmt
  | .constNat d _ => .constNat d 0
  | .seq s1 s2 => .seq (eraseNatStmt s1) (eraseNatStmt s2)
  | .ifTrue c sT sE => .ifTrue c (eraseNatStmt sT) (eraseNatStmt sE)
  | .whileTrue c b => .whileTrue c (eraseNatStmt b)
  | s => s
private def eraseNatFn (f : FFunc) : FFunc := { f with body := eraseNatStmt f.body }

private def shcrWitnessList (hasTb : Bool) : List FFunc :=
  (Computational.Proofs.WordRAMVM.FunVM.Lib.Avl.avlFns ShcrProg.avlBaseId).toList ++
  (Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto.cryptoFns ShcrProg.cryptoBaseId).toList ++
  [ ShcrProg.revListFn, ShcrProg.sidEqFn, ShcrProg.findPrinByIdFn, ShcrProg.findSpkByKeyFn,
    ShcrProg.findOpkByKeyFn, ShcrProg.hasTripleFn, ShcrProg.hasSeenKyberFn, ShcrProg.hasBytesFn,
    ShcrProg.findHonestPrinFn, ShcrProg.isGameSpkFn, ShcrProg.isGameOpkFn, ShcrProg.isAdvRegFn,
    ShcrProg.koskBundleOkFn, ShcrProg.sessionPartnerFn, ShcrProg.findPartnerFn, ShcrProg.findSessBySidFn,
    ShcrProg.mapCorruptPrinFn, ShcrProg.mapConsumeOpkFn, ShcrProg.mapMarkSessFn, ShcrProg.evalRoFn,
    extractCollidingFn 0, ShcrProg.finishInitiateFn, ShcrProg.handleInitPrinFn, ShcrProg.handleCorruptIKFn,
    handleGenSPKFn hasTb 0, ShcrProg.handleGenOPKFn, handleInitiateFn 0, ShcrProg.acceptFinishFn,
    ShcrProg.handleAcceptFn, ShcrProg.handleTestSessFn, ShcrProg.handleRevealSessFn,
    ShcrProg.handleRegisterKeyFn, ShcrProg.handleRevealSpkSkFn, ShcrProg.dispatchFn,
    ShcrProg.initFn, ShcrProg.handle1Fn, ShcrProg.onHalt1Fn, ShcrProg.resumeFn,
    ShcrProg.handle2Fn, ShcrProg.finishFn ] ++
  [ guardRespFn, wInitFn, wHandle1Fn 0 0, wOnHalt1Fn, wResumeFn, wHandle2Fn 0 0, wFinishFn ]

private theorem shcrWitnessProg_toList_erase (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrWitnessProg tb? sIdx S b).toList.map eraseNatFn =
      (shcrWitnessList (effHasTb tb? b)).map eraseNatFn := by
  have hH : ∀ (ht : Bool) (v : Nat), eraseNatFn (handleGenSPKFn ht v) = eraseNatFn (handleGenSPKFn ht 0) := by
    intro ht v; cases ht <;> rfl
  have hI : ∀ v : Nat, eraseNatFn (handleInitiateFn v) = eraseNatFn (handleInitiateFn 0) := fun _ => rfl
  have hE : ∀ v : Nat, eraseNatFn (extractCollidingFn v) = eraseNatFn (extractCollidingFn 0) := fun _ => rfl
  have hW1 : ∀ a c : Nat, eraseNatFn (wHandle1Fn a c) = eraseNatFn (wHandle1Fn 0 0) := fun _ _ => rfl
  have hW2 : ∀ a c : Nat, eraseNatFn (wHandle2Fn a c) = eraseNatFn (wHandle2Fn 0 0) := fun _ _ => rfl
  simp only [shcrWitnessProg, shcrFProg, shcrTailFns, shcrWrapFns, shcrWitnessList,
    Array.toList_append, List.map_append, List.map_cons, List.map_nil]
  rw [hE _, hH _ _, hI _, hW1 _ _, hW2 _ _]

private theorem stmtOracleRegs_erase (s : FStmt) :
    Computational.Proofs.WordRAMVM.FunVM.Compile.stmtOracleRegs (eraseNatStmt s) =
      Computational.Proofs.WordRAMVM.FunVM.Compile.stmtOracleRegs s := by
  induction s <;> simp_all [eraseNatStmt, Computational.Proofs.WordRAMVM.FunVM.Compile.stmtOracleRegs]

private theorem fstmtSize_erase (s : FStmt) : (eraseNatStmt s).size = s.size := by
  induction s <;> simp_all [eraseNatStmt, Computational.Proofs.WordRAMVM.FunVM.Syntax.FStmt.size]

section Structural
set_option maxRecDepth 16384

theorem shcrWitnessProg_progMaxLocals (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    progMaxLocals (shcrWitnessProg tb? sIdx S b) = 29 := by
  have hL : (shcrWitnessProg tb? sIdx S b).toList.map FFunc.nLocals =
      (shcrWitnessList (effHasTb tb? b)).map FFunc.nLocals := by
    have h1 := congrArg (List.map FFunc.nLocals) (shcrWitnessProg_toList_erase tb? sIdx S b)
    simpa [List.map_map, Function.comp_def, eraseNatFn] using h1
  have hEq : progMaxLocals (shcrWitnessProg tb? sIdx S b) =
      ((shcrWitnessProg tb? sIdx S b).toList.map FFunc.nLocals).foldl max 0 := by
    simp only [progMaxLocals, ← Array.foldl_toList, List.foldl_map]
  rw [hEq, hL]
  cases effHasTb tb? b <;> decide

theorem shcrWitnessProg_progStepMult (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    progStepMult (shcrWitnessProg tb? sIdx S b) = 32 := by
  simp [progStepMult, shcrWitnessProg_progMaxLocals]

theorem shcrWitnessProg_progMaxOwnRegs (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    progMaxOwnRegs (shcrWitnessProg tb? sIdx S b) = 53 := by
  have hEq : progMaxOwnRegs (shcrWitnessProg tb? sIdx S b) =
      ((shcrWitnessProg tb? sIdx S b).toList.map eraseNatFn).foldl
        (fun acc f => max acc (Computational.Proofs.WordRAMVM.FunVM.Compile.funcOwnRegs f)) 0 := by
    simp only [progMaxOwnRegs, ← Array.foldl_toList, List.foldl_map,
      Computational.Proofs.WordRAMVM.FunVM.Compile.funcOwnRegs, eraseNatFn, stmtOracleRegs_erase]
  rw [hEq, shcrWitnessProg_toList_erase]
  cases effHasTb tb? b <;> decide

theorem shcrWitnessProg_codeFit {w : Nat} (hw : 64 ≤ w)
    (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    ∀ i (hi : i < Array.size (shcrWitnessProg tb? sIdx S b)),
      Fits w ((shcrWitnessProg tb? sIdx S b)[i].nLocals +
        50 * (shcrWitnessProg tb? sIdx S b)[i].body.size + 1) := by
  have hAll : ∀ (ht : Bool),
      ((shcrWitnessList ht).map eraseNatFn).all
        (fun f => decide (f.nLocals + 50 * f.body.size + 1 < 2 ^ 20)) = true := by
    intro ht; cases ht <;> decide
  intro i hi
  have hMem : eraseNatFn (shcrWitnessProg tb? sIdx S b)[i] ∈
      (shcrWitnessList (effHasTb tb? b)).map eraseNatFn := by
    rw [← shcrWitnessProg_toList_erase]
    exact List.mem_map_of_mem (Array.getElem_mem_toList hi)
  have hlt : (eraseNatFn (shcrWitnessProg tb? sIdx S b)[i]).nLocals +
      50 * (eraseNatFn (shcrWitnessProg tb? sIdx S b)[i]).body.size + 1 < 2 ^ 20 := by
    simpa [List.all_eq_true] using (List.all_eq_true.mp (hAll (effHasTb tb? b)) _ hMem)
  simp only [eraseNatFn, fstmtSize_erase] at hlt
  exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (Nat.le_trans (by decide : 20 ≤ 64) hw))

private theorem fstmt_wf_mono_arities {a1 a2 : Array Nat} {w nL : Nat}
    (hExt : ∀ i (_hi : i < a1.size), i < a2.size ∧ a2[i]? = a1[i]?) :
    ∀ {s : FStmt}, s.wf a1 w nL → s.wf a2 w nL := by
  intro s; induction s with
  | seq s1 s2 ih1 ih2 =>
      intro h; rw [Computational.Proofs.WordRAMVM.FunVM.Syntax.FStmt.wf_seq] at h ⊢
      exact ⟨ih1 h.1, ih2 h.2⟩
  | ifTrue c sT sE ihT ihE =>
      intro h; rw [Computational.Proofs.WordRAMVM.FunVM.Syntax.FStmt.wf_ifTrue] at h ⊢
      exact ⟨h.1, ihT h.2.1, ihE h.2.2⟩
  | whileTrue c body ih =>
      intro h; rw [Computational.Proofs.WordRAMVM.FunVM.Syntax.FStmt.wf_whileTrue] at h ⊢
      exact ⟨h.1, ih h.2⟩
  | call dst fnId args =>
      intro h; simp only [Computational.Proofs.WordRAMVM.FunVM.Syntax.FStmt.wf,
        Computational.Proofs.WordRAMVM.FunVM.Syntax.FStmt.wfMeta] at h ⊢
      rcases h.2 with ⟨ar, hAr, hLen⟩
      have hlt : fnId < a1.size := by
        by_contra hc; exact Option.some_ne_none _ (hAr.symm.trans (Array.getElem?_eq_none (Nat.le_of_not_lt hc)))
      rcases hExt fnId hlt with ⟨_, hEq⟩
      exact ⟨h.1, ar, hEq.trans hAr, hLen⟩
  | _ => intro h; exact h

private def shcrWitnessArities : Array Nat :=
  ((shcrWitnessList false).map FFunc.arity).toArray

private theorem fprog_wf_append {w : Nat} {p1 p2 : FProg}
    (hSize : Fits w (Array.size p1 + Array.size p2))
    (h1 : FProg.wf w p1)
    (h2 : ∀ j (hj : j < Array.size p2),
      (p2[j]'hj).wf ((p1 ++ p2).map FFunc.arity) w) :
    FProg.wf w (p1 ++ p2) := by
  refine ⟨by rw [Array.size_append]; exact hSize, fun i hi => ?_⟩
  by_cases hlt : i < Array.size p1
  · rw [Array.getElem_append_left hlt]
    have hf := h1.2 i hlt
    refine ⟨hf.1, hf.2.1, hf.2.2.1, fstmt_wf_mono_arities (fun j hj => ?_) hf.2.2.2⟩
    refine ⟨by rw [Array.map_append, Array.size_append]; exact Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_⟩
    rw [Array.map_append, Array.getElem?_append_left hj]
  · have hge : Array.size p1 ≤ i := Nat.le_of_not_lt hlt
    have hj : i - Array.size p1 < Array.size p2 :=
      Nat.sub_lt_left_of_lt_add hge (by rw [Array.size_append] at hi; exact hi)
    rw [Array.getElem_append_right hge]
    exact h2 (i - Array.size p1) hj

private def guardWfOk : FStmt → Bool
  | .seq s1 s2 => guardWfOk s1 && guardWfOk s2
  | .ifTrue _ sT sE => guardWfOk sT && guardWfOk sE
  | .whileTrue _ b => guardWfOk b
  | .constNat _ k | .getField _ _ k | .setField _ _ k _ | .mkTag _ k _ => decide (k ≤ 4096)
  | .mkTuple _ args => decide (args.length ≤ 4096)
  | .call _ _ _ | .oracle _ _ _ _ _ _ | .randBytes _ _ | .constBytesLit _ _ => false
  | _ => true

private theorem guardWfOk_sound {arities : Array Nat} {w nL : Nat}
    (hW0 : ∀ k, k ≤ 4096 → Fits w k) {s : FStmt}
    (hok : guardWfOk s = true) (hmv : s.maxVar ≤ nL) : s.wf arities w nL := by
  refine ⟨hmv, ?_⟩
  clear hmv
  induction s with
  | seq s1 s2 ih1 ih2 =>
      simp only [guardWfOk, Bool.and_eq_true] at hok
      exact ⟨ih1 hok.1, ih2 hok.2⟩
  | ifTrue _ sT sE ih1 ih2 =>
      simp only [guardWfOk, Bool.and_eq_true] at hok
      exact ⟨ih1 hok.1, ih2 hok.2⟩
  | whileTrue _ body ih => exact ih hok
  | constNat _ k | getField _ _ k | setField _ _ k _ | mkTag _ k _ =>
      exact hW0 k (of_decide_eq_true hok)
  | mkTuple _ args => exact hW0 args.length (of_decide_eq_true hok)
  | call _ _ _ | oracle _ _ _ _ _ _ | randBytes _ _ | constBytesLit _ _ => cases hok
  | _ => trivial

theorem shcrWitnessProg_wf {w : Nat} (hw : 64 ≤ w)
    (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) (hQ : Fits w (b.q_total + 1)) :
    FProg.wf w (shcrWitnessProg tb? sIdx S b) := by
  have hArEq : (shcrWitnessProg tb? sIdx S b).map FFunc.arity = shcrWitnessArities := by
    apply Array.ext'
    have h1 := congrArg (List.map FFunc.arity) (shcrWitnessProg_toList_erase tb? sIdx S b)
    have h2 : ∀ l : List FFunc, (l.map eraseNatFn).map FFunc.arity = l.map FFunc.arity := by
      intro l; simp [List.map_map, Function.comp_def, eraseNatFn]
    rw [h2, h2] at h1
    simp only [Array.toList_map, shcrWitnessArities]
    rw [h1]
    cases effHasTb tb? b
    · rfl
    · decide
  have hW : ∀ (mOn mOff : Nat), Fits w mOn → Fits w mOff →
      ∀ j (hj : j < 7),
        (#[guardRespFn, wInitFn, wHandle1Fn mOn mOff, wOnHalt1Fn,
           wResumeFn, wHandle2Fn mOn mOff, wFinishFn])[j]'(by simp; exact hj)
          |>.wf shcrWitnessArities w := by
    intro mOn mOff hOn hOff j hj
    have hW0 : ∀ k : Nat, k ≤ 4096 → Fits w k := fun k hk =>
      Nat.lt_of_le_of_lt hk (Nat.lt_of_lt_of_le (by decide : 4096 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw))
    have h67 : shcrWitnessArities[67]? = some 1 := by decide
    have h68 : shcrWitnessArities[68]? = some 2 := by decide
    have h69 : shcrWitnessArities[69]? = some 1 := by decide
    have h70 : shcrWitnessArities[70]? = some 2 := by decide
    have h71 : shcrWitnessArities[71]? = some 2 := by decide
    have h72 : shcrWitnessArities[72]? = some 2 := by decide
    have h73 : shcrWitnessArities[73]? = some 1 := by decide
    match j, hj with
    | 0, _ =>
        change guardRespFn.wf shcrWitnessArities w
        refine ⟨by decide, by decide, hW0 _ (by decide),
          guardWfOk_sound hW0 (by decide) (by decide)⟩
    | 1, _ => simp [wInitFn, FFunc.wf, Computational.Proofs.WordRAMVM.FunVM.Syntax.FStmt.wf,
        Computational.Proofs.WordRAMVM.FunVM.Syntax.FStmt.maxVar,
        Computational.Proofs.WordRAMVM.FunVM.Syntax.FStmt.wfMeta,
        Computational.Proofs.WordRAMVM.FunVM.Syntax.listVarBound,
        seqList, idShcrInit, h67, hW0 0 (by decide), hW0 2 (by decide), hW0 5 (by decide)]
    | 2, _ => simp [wHandle1Fn, FFunc.wf, Computational.Proofs.WordRAMVM.FunVM.Syntax.FStmt.wf,
        Computational.Proofs.WordRAMVM.FunVM.Syntax.FStmt.maxVar,
        Computational.Proofs.WordRAMVM.FunVM.Syntax.FStmt.wfMeta,
        Computational.Proofs.WordRAMVM.FunVM.Syntax.listVarBound,
        seqList, idShcrHandle1, idGuardResp, h68, h73, hOn, hOff,
        hW0 0 (by decide), hW0 1 (by decide), hW0 2 (by decide), hW0 9 (by decide), hW0 12 (by decide)]
    | 3, _ => simp [wOnHalt1Fn, FFunc.wf, Computational.Proofs.WordRAMVM.FunVM.Syntax.FStmt.wf,
        Computational.Proofs.WordRAMVM.FunVM.Syntax.FStmt.maxVar,
        Computational.Proofs.WordRAMVM.FunVM.Syntax.FStmt.wfMeta,
        Computational.Proofs.WordRAMVM.FunVM.Syntax.listVarBound,
        seqList, idShcrOnHalt1, h69, hW0 0 (by decide), hW0 1 (by decide), hW0 2 (by decide), hW0 6 (by decide)]
    | 4, _ => simp [wResumeFn, FFunc.wf, Computational.Proofs.WordRAMVM.FunVM.Syntax.FStmt.wf,
        Computational.Proofs.WordRAMVM.FunVM.Syntax.FStmt.maxVar,
        Computational.Proofs.WordRAMVM.FunVM.Syntax.FStmt.wfMeta,
        Computational.Proofs.WordRAMVM.FunVM.Syntax.listVarBound,
        seqList, idShcrResume, idGuardResp, h70, h73,
        hW0 0 (by decide), hW0 1 (by decide), hW0 2 (by decide), hW0 12 (by decide)]
    | 5, _ => simp [wHandle2Fn, FFunc.wf, Computational.Proofs.WordRAMVM.FunVM.Syntax.FStmt.wf,
        Computational.Proofs.WordRAMVM.FunVM.Syntax.FStmt.maxVar,
        Computational.Proofs.WordRAMVM.FunVM.Syntax.FStmt.wfMeta,
        Computational.Proofs.WordRAMVM.FunVM.Syntax.listVarBound,
        seqList, idShcrHandle2, idGuardResp, h71, h73, hOn, hOff,
        hW0 0 (by decide), hW0 1 (by decide), hW0 2 (by decide), hW0 9 (by decide), hW0 12 (by decide)]
    | 6, _ => simp [wFinishFn, FFunc.wf, Computational.Proofs.WordRAMVM.FunVM.Syntax.FStmt.wf,
        Computational.Proofs.WordRAMVM.FunVM.Syntax.FStmt.maxVar,
        Computational.Proofs.WordRAMVM.FunVM.Syntax.FStmt.wfMeta,
        Computational.Proofs.WordRAMVM.FunVM.Syntax.listVarBound,
        seqList, idShcrFinish, h72, hW0 0 (by decide), hW0 5 (by decide)]
  have hSz : Fits w (Array.size (shcrFProg tb? sIdx S b) + Array.size (shcrWrapFns b)) := by
    rw [shcrFProg_array_size, shcrFProgCount]
    have h7 : Array.size (shcrWrapFns b) = 7 := rfl
    rw [h7]
    exact Nat.lt_of_lt_of_le (by decide : 73 + 7 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw)
  refine fprog_wf_append hSz (shcrFProg_wf hw tb? sIdx S b hQ) (fun j hj => ?_)
  change FFunc.wf ((shcrWitnessProg tb? sIdx S b).map FFunc.arity) w ((shcrWrapFns b)[j]'hj)
  rw [hArEq]
  have hOnFit : Fits w (min b.q_on b.q_total) :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_succ _)) hQ
  have hOffFit : Fits w (min b.q_ro b.q_total) :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_succ _)) hQ
  exact hW (min b.q_on b.q_total) (min b.q_ro b.q_total) hOnFit hOffFit j hj

mutual
private def encSchemaLen : WireSchema → Nat
  | .unit => 0
  | .bool | .nat | .fin _ => 7
  | .uint8 | .uint32 => 9
  | .bytes => 6
  | .fixedBytes _ => 17
  | .opt s => 16 + encSchemaLen s
  | .sum a b => 12 + encSchemaLen a + encSchemaLen b
  | .pair a b => 2 + encSchemaLen a + encSchemaLen b
  | .list s => 20 + encSchemaLen s
  | .natTagged bs => 8 + encSchemaLenList bs
private def encSchemaLenList : List WireSchema → Nat
  | [] => 0
  | s :: ss => 3 + encSchemaLen s + encSchemaLenList ss
end

mutual
private def decSchemaLen : WireSchema → Nat
  | .unit => 5
  | .bool | .nat => 15
  | .fin _ => 19
  | .uint8 | .uint32 => 18
  | .bytes => 10
  | .fixedBytes _ => 35
  | .opt s => 32 + decSchemaLen s
  | .sum a b => 22 + decSchemaLen a + decSchemaLen b
  | .pair a b => 14 + decSchemaLen a + decSchemaLen b
  | .list s => 45 + decSchemaLen s
  | .natTagged bs => 25 + decSchemaLenList bs
private def decSchemaLenList : List WireSchema → Nat
  | [] => 0
  | s :: ss => 3 + decSchemaLen s + decSchemaLenList ss
end

private def fstmtLen : FStmt → Nat
  | .skip => 0
  | .seq s1 s2 => fstmtLen s1 + fstmtLen s2
  | .ifTrue _ sT sE => fstmtLen sT + fstmtLen sE + 4
  | .whileTrue _ body => fstmtLen body + 6
  | .call _ _ args => args.length + 2
  | .randBytes _ _ => 30
  | .oracle _ qS aS _ _ _ => 17 + encSchemaLen qS + decSchemaLen aS
  | .mkTuple _ args => 10 + 2 * args.length
  | .constBytesLit _ bs => 10 + 3 * bs.length
  | .mov _ _ | .getPay _ _ | .mkNil _ | .head _ _ | .tail _ _ => 1
  | .getField _ _ _ => 3
  | .constUnit _ => 5
  | .constBool _ _ | .constNat _ _ | .getTag _ _ | .mkCons _ _ _ => 7
  | .mkTag _ _ _ => 8
  | .natOp _ _ _ _ | .boolNot _ _ | .isNil _ _ => 12
  | _ => 24

private theorem fstmtLen_erase (s : FStmt) : fstmtLen (eraseNatStmt s) = fstmtLen s := by
  induction s <;> simp_all [eraseNatStmt, fstmtLen]

private theorem le_zero_add {x A : Nat} (h : x ≤ A) : x ≤ 0 + A := by
  simpa only [Nat.zero_add] using h

private theorem cl_k_l {k x c X : Nat} (hx : x ≤ c + X) : k + x ≤ (k + c) + X := by
  rw [Nat.add_assoc]; exact Nat.add_le_add_left hx k

private theorem cl_le_k_l {k c1 x c2 X : Nat} (hk : k ≤ c1) (hx : x ≤ c2 + X) :
    k + x ≤ (c1 + c2) + X :=
  Nat.le_trans (Nat.add_le_add_right hk x) (cl_k_l hx)

private theorem cl_k_r {k x c X : Nat} (hx : x ≤ c + X) : x + k ≤ (c + k) + X := by
  rw [Nat.add_right_comm]; exact Nat.add_le_add_right hx k

private theorem cl_finish {x c c' X : Nat} (hx : x ≤ c + X) (h : Nat.ble c c' = true) :
    x ≤ c' + X :=
  Nat.le_trans hx (Nat.add_le_add_right (Nat.le_of_ble_eq_true h) X)

private theorem cl_pair {x y c1 c2 A B : Nat} (hx : x ≤ c1 + A) (hy : y ≤ c2 + B) :
    x + y ≤ (c1 + c2) + (A + B) := by
  have h := Nat.add_le_add hx hy
  have hEq : (c1 + A) + (c2 + B) = (c1 + c2) + (A + B) := by
    simp only [Nat.add_assoc]; rw [Nat.add_left_comm A c2 B]
  exact hEq ▸ h

private theorem cl_pair_sw {x y c1 c2 A B : Nat} (hx : x ≤ c1 + B) (hy : y ≤ c2 + A) :
    x + y ≤ (c1 + c2) + (A + B) := by
  rw [Nat.add_comm x y, Nat.add_comm c1 c2]; exact cl_pair hy hx

private theorem cl_pair_finish {x c c' A B : Nat} (hx : x ≤ c + (A + B))
    (h : Nat.ble c c' = true) : x ≤ c' + A + B := by
  rw [Nat.add_assoc]
  exact Nat.le_trans hx (Nat.add_le_add_right (Nat.le_of_ble_eq_true h) (A + B))

mutual
private theorem stmtCodeLen_compileEncSchema_le (rt : WireRTIds) :
    ∀ (s : WireSchema) (v b p sc : Nat),
      stmtCodeLen (compileEncSchema rt s v b p sc) ≤ encSchemaLen s
  | .unit, _, _, _, _ | .bool, _, _, _, _ | .nat, _, _, _, _ | .fin _, _, _, _, _
  | .uint8, _, _, _, _ | .uint32, _, _, _, _ | .bytes, _, _, _, _ | .fixedBytes _, _, _, _, _ => by
      simp [compileEncSchema, stmtCodeLen, encSchemaLen,
        Computational.Proofs.WordRAMVM.FunVM.WireCodecRT.call3Ret1,
        Computational.Proofs.WordRAMVM.FunVM.WireCodecRT.call4Ret1]
  | .opt inner, _, b, p, sc => by
      simp only [compileEncSchema, stmtCodeLen, encSchemaLen,
        Computational.Proofs.WordRAMVM.FunVM.WireCodecRT.call3Ret1]
      have h := stmtCodeLen_compileEncSchema_le rt inner (sc + 1) b p (sc + 2)
      exact cl_finish (cl_k_l (cl_k_l (cl_k_r (cl_k_r (cl_k_l (cl_k_l (le_zero_add h))))))) (rfl)
  | .list inner, _, b, p, sc => by
      simp only [compileEncSchema, stmtCodeLen, encSchemaLen,
        Computational.Proofs.WordRAMVM.FunVM.WireCodecRT.call3Ret1]
      have h := stmtCodeLen_compileEncSchema_le rt inner (sc + 2) b p (sc + 3)
      exact cl_finish (cl_k_l (cl_k_l (cl_k_r (cl_k_r (cl_k_l (cl_k_l (cl_k_l (cl_k_r (le_zero_add h))))))))) (rfl)
  | .sum a bS, _, b, p, sc => by
      simp only [compileEncSchema, stmtCodeLen, encSchemaLen,
        Computational.Proofs.WordRAMVM.FunVM.WireCodecRT.call3Ret1]
      have h1 := stmtCodeLen_compileEncSchema_le rt a (sc + 1) b p (sc + 3)
      have h2 := stmtCodeLen_compileEncSchema_le rt bS (sc + 1) b p (sc + 3)
      exact cl_pair_finish (cl_k_l (cl_k_l (cl_k_l (cl_k_l (cl_k_r (cl_pair_sw (le_zero_add h2) (le_zero_add h1))))))) (rfl)
  | .pair a bS, _, b, p, sc => by
      simp only [compileEncSchema, stmtCodeLen, encSchemaLen]
      have h1 := stmtCodeLen_compileEncSchema_le rt a sc b p (sc + 1)
      have h2 := stmtCodeLen_compileEncSchema_le rt bS sc b p (sc + 1)
      exact cl_pair_finish (cl_k_l (cl_pair (le_zero_add h1) (cl_k_l (le_zero_add h2)))) (rfl)
  | .natTagged bs, _, b, p, sc => by
      simp only [compileEncSchema, stmtCodeLen, encSchemaLen,
        Computational.Proofs.WordRAMVM.FunVM.WireCodecRT.call3Ret1]
      have h := stmtCodeLen_compileEncBranches_le rt bs 0 sc (sc + 1) b p (sc + 2)
      exact cl_finish (cl_k_l (cl_k_l (cl_k_l (le_zero_add h)))) (rfl)

private theorem stmtCodeLen_compileEncBranches_le (rt : WireRTIds) :
    ∀ (l : List WireSchema) (idx t pa bu po sc : Nat),
      stmtCodeLen (compileEncBranches rt l idx t pa bu po sc) ≤ encSchemaLenList l
  | [], _, _, _, _, _, _ => by simp [compileEncBranches, stmtCodeLen, encSchemaLenList]
  | x :: xs, idx, t, pa, bu, po, sc => by
      simp only [compileEncBranches, stmtCodeLen, encSchemaLenList]
      have h1 := stmtCodeLen_compileEncSchema_le rt x pa bu po (sc + 1)
      have h2 := stmtCodeLen_compileEncBranches_le rt xs (idx + 1) t pa bu po sc
      exact cl_pair_finish (cl_k_l (cl_k_r (cl_pair_sw (le_zero_add h2) (le_zero_add h1)))) (rfl)
end

mutual
private theorem stmtCodeLen_compileDecSchema_le (rt : WireRTIds) :
    ∀ (s : WireSchema) (b p e ok d sc : Nat),
      stmtCodeLen (compileDecSchema rt s b p e ok d sc) ≤ decSchemaLen s
  | .unit, _, _, _, _, _, _ | .bool, _, _, _, _, _, _ | .nat, _, _, _, _, _, _ | .fin _, _, _, _, _, _, _
  | .uint8, _, _, _, _, _, _ | .uint32, _, _, _, _, _, _ | .bytes, _, _, _, _, _, _ | .fixedBytes _, _, _, _, _, _, _ => by
      simp [compileDecSchema, stmtCodeLen, decSchemaLen,
        Computational.Proofs.WordRAMVM.FunVM.WireCodecRT.call3Ret3,
        Computational.Proofs.WordRAMVM.FunVM.WireCodecRT.call4Ret3,
        Computational.Proofs.WordRAMVM.FunVM.WireCodecRT.alloc1Stmt,
        Computational.Proofs.WordRAMVM.FunVM.WireCodecRT.alloc2Stmt]
  | .opt inner, b, p, e, ok, _, sc => by
      simp only [compileDecSchema, stmtCodeLen, decSchemaLen,
        Computational.Proofs.WordRAMVM.FunVM.WireCodecRT.call3Ret3,
        Computational.Proofs.WordRAMVM.FunVM.WireCodecRT.alloc1Stmt,
        Computational.Proofs.WordRAMVM.FunVM.WireCodecRT.alloc3Stmt]
      have h := stmtCodeLen_compileDecSchema_le rt inner b p e ok (sc + 1) (sc + 2)
      exact cl_finish (cl_k_l (cl_k_l (cl_k_r (cl_k_l (cl_k_l (cl_k_r (cl_k_r (cl_k_r (le_zero_add h))))))))) (rfl)
  | .list inner, b, p, e, ok, _, sc => by
      simp only [compileDecSchema, stmtCodeLen, decSchemaLen,
        Computational.Proofs.WordRAMVM.FunVM.WireCodecRT.call3Ret3,
        Computational.Proofs.WordRAMVM.FunVM.WireCodecRT.alloc3Stmt]
      have h := stmtCodeLen_compileDecSchema_le rt inner b p e ok (sc + 3) (sc + 4)
      exact cl_finish (cl_k_l (cl_k_l (cl_k_l (cl_k_l (cl_k_r (cl_k_r
        (cl_k_l (cl_k_r (cl_k_l (cl_k_l (cl_k_r (cl_k_r (cl_k_r (le_zero_add h)))))))))))))) (rfl)
  | .sum a bS, b, p, e, ok, _, sc => by
      simp only [compileDecSchema, stmtCodeLen, decSchemaLen,
        Computational.Proofs.WordRAMVM.FunVM.WireCodecRT.call3Ret3,
        Computational.Proofs.WordRAMVM.FunVM.WireCodecRT.alloc3Stmt]
      have h1 := stmtCodeLen_compileDecSchema_le rt a b p e ok (sc + 1) (sc + 2)
      have h2 := stmtCodeLen_compileDecSchema_le rt bS b p e ok (sc + 1) (sc + 2)
      exact cl_pair_finish (cl_k_l (cl_k_l (cl_k_r (cl_k_l (cl_k_l
        (cl_k_r (cl_k_r (cl_pair_sw (le_zero_add h2) (le_zero_add h1))))))))) (rfl)
  | .pair a bS, b, p, e, ok, _, sc => by
      simp only [compileDecSchema, stmtCodeLen, decSchemaLen,
        Computational.Proofs.WordRAMVM.FunVM.WireCodecRT.alloc4Stmt]
      have h1 := stmtCodeLen_compileDecSchema_le rt a b p e ok sc (sc + 2)
      have h2 := stmtCodeLen_compileDecSchema_le rt bS b p e ok (sc + 1) (sc + 2)
      exact cl_pair_finish (cl_pair (le_zero_add h1) (cl_k_l (cl_k_r (cl_k_l (cl_k_r (le_zero_add h2)))))) (rfl)
  | .natTagged bs, b, p, e, ok, _, sc => by
      simp only [compileDecSchema, stmtCodeLen, decSchemaLen,
        Computational.Proofs.WordRAMVM.FunVM.WireCodecRT.call3Ret3,
        Computational.Proofs.WordRAMVM.FunVM.WireCodecRT.alloc3Stmt]
      have h : stmtCodeLen (compileDecBranches rt bs 0 sc b p e ok (sc + 1) (sc + 2)) ≤ 1 + decSchemaLenList bs :=
        Nat.add_comm _ 1 ▸ stmtCodeLen_compileDecBranches_le rt bs 0 sc b p e ok (sc + 1) (sc + 2)
      exact cl_finish (cl_k_l (cl_k_l (cl_k_r (cl_k_l (cl_k_r h))))) (rfl)

private theorem stmtCodeLen_compileDecBranches_le (rt : WireRTIds) :
    ∀ (l : List WireSchema) (idx t bu po en ok pa sc : Nat),
      stmtCodeLen (compileDecBranches rt l idx t bu po en ok pa sc) ≤ decSchemaLenList l + 1
  | [], _, _, _, _, _, _, _, _ => by simp [compileDecBranches, stmtCodeLen, decSchemaLenList]
  | x :: xs, idx, t, bu, po, en, ok, pa, sc => by
      simp only [compileDecBranches, stmtCodeLen, decSchemaLenList]
      have h1 := stmtCodeLen_compileDecSchema_le rt x bu po en ok pa (sc + 1)
      have h2 : stmtCodeLen (compileDecBranches rt xs (idx + 1) t bu po en ok pa sc) ≤ 1 + decSchemaLenList xs :=
        Nat.add_comm _ 1 ▸ stmtCodeLen_compileDecBranches_le rt xs (idx + 1) t bu po en ok pa sc
      have hSum := cl_k_l (k := 1) (cl_k_r (k := 2) (cl_pair_sw h2 (le_zero_add h1)))
      rw [Nat.add_assoc 3, Nat.add_right_comm 3 _ 1]
      exact hSum
end

private theorem stmtCodeLen_straight_le (l : List Computational.Proofs.WordRAMVM.ISA.VMInstr) :
    stmtCodeLen (Computational.Proofs.WordRAMVM.FunVM.CompileOps.straightStmt l) ≤ l.length := by
  have hSeq : ∀ ss : List Computational.Proofs.WordRAMVM.Stmt.Stmt,
      stmtCodeLen (Computational.Proofs.WordRAMVM.FunVM.CompileOps.seqList ss) ≤
        (ss.map stmtCodeLen).sum := by
    intro ss; induction ss with
    | nil => simp [Computational.Proofs.WordRAMVM.FunVM.CompileOps.seqList, stmtCodeLen]
    | cons x xs ih =>
        cases xs with
        | nil => simp [Computational.Proofs.WordRAMVM.FunVM.CompileOps.seqList, stmtCodeLen]
        | cons y ys =>
            simp only [Computational.Proofs.WordRAMVM.FunVM.CompileOps.seqList, stmtCodeLen,
              List.map_cons, List.sum_cons] at ih ⊢
            exact Nat.add_le_add_left ih _
  have hOne : ∀ i : Computational.Proofs.WordRAMVM.ISA.VMInstr,
      stmtCodeLen (Computational.Proofs.WordRAMVM.FunVM.CompileOps.instrToStmt i) ≤ 1 := by
    intro i; cases i <;> simp [Computational.Proofs.WordRAMVM.FunVM.CompileOps.instrToStmt, stmtCodeLen]
  have hMap : ∀ xs : List Computational.Proofs.WordRAMVM.ISA.VMInstr,
      ((xs.map Computational.Proofs.WordRAMVM.FunVM.CompileOps.instrToStmt).map stmtCodeLen).sum ≤
        xs.length := by
    intro xs; induction xs with
    | nil => exact le_rfl
    | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [Nat.add_comm xs.length 1]
        exact Nat.add_le_add (hOne x) ih
  exact Nat.le_trans (hSeq _) (hMap l)

private theorem stmtCodeLen_compileFStmt_le_tight (rt : WireRTIds) (w nL : Nat) (s : FStmt) :
    stmtCodeLen (compileFStmt rt w nL s) ≤ fstmtLen s := by
  induction s with
  | skip => simp [compileFStmt, stmtCodeLen, fstmtLen]
  | seq s1 s2 ih1 ih2 => simp only [compileFStmt, stmtCodeLen, fstmtLen]; exact Nat.add_le_add ih1 ih2
  | ifTrue c sT sE ihT ihE =>
      simp only [compileFStmt, stmtCodeLen_compileIfTrue, fstmtLen]
      exact Nat.add_le_add_right (Nat.add_comm (fstmtLen sE) (fstmtLen sT) ▸ Nat.add_le_add ihE ihT) 4
  | whileTrue c body ih =>
      simp only [compileFStmt, stmtCodeLen_compileWhileTrue, fstmtLen]
      exact Nat.add_le_add_right ih _
  | call dst fnId args =>
      simp only [compileFStmt, Computational.Proofs.WordRAMVM.FunVM.Compile.compileCall,
        stmtCodeLen, fstmtLen]
      have hS := stmtCodeLen_straight_le (Computational.Proofs.WordRAMVM.FunVM.Compile.compileCallArgs (nL + 8) 0 args)
      have hL : ∀ off i (xs : List Nat),
          (Computational.Proofs.WordRAMVM.FunVM.Compile.compileCallArgs off i xs).length = xs.length := by
        intro off i xs; induction xs generalizing i with
        | nil => rfl
        | cons _ _ ih => simp [Computational.Proofs.WordRAMVM.FunVM.Compile.compileCallArgs, ih]
      rw [hL] at hS
      exact Nat.add_le_add_right hS 2
  | randBytes _ nBytes =>
      simp only [compileFStmt, Computational.Proofs.WordRAMVM.FunVM.CompileBytes.compileRandBytes,
        stmtCodeLen, fstmtLen]
      have hS1 := stmtCodeLen_straight_le
        ([.const nL nBytes] ++
          Computational.Proofs.WordRAMVM.FunVM.CompileOps.emitAllocHdrCode nL 3 nL (nL + 1) ++
          [.const (nL + 2) 0, .const (nL + 3) 1, .const (nL + 4) 255, .mov (nL + 5) (nL + 1)])
      have hS2 := stmtCodeLen_straight_le
        [.store (nL + 5) 2 (nL + 6),
          .bin .add (nL + 2) (nL + 2) (nL + 3),
          .bin .add (nL + 5) (nL + 5) (nL + 3)]
      have hAllocLen : (Computational.Proofs.WordRAMVM.FunVM.CompileOps.emitAllocHdrCode nL 3 nL (nL + 1)).length = 6 := rfl
      simp only [List.length_cons, List.length_append, List.length_nil, hAllocLen] at hS1 hS2
      exact Nat.le_trans
        (Nat.add_le_add hS1 (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hS2 1) 3) 1))
        (Nat.le_of_ble_eq_true (rfl))
  | oracle dst qS aS qV qCV aCV =>
      simp only [compileFStmt, Computational.Proofs.WordRAMVM.FunVM.Compile.compileOracle,
        stmtCodeLen, fstmtLen]
      have h1 := stmtCodeLen_compileEncSchema_le rt qS qV (nL + 0) (nL + 1) (nL + 8)
      have h2 := stmtCodeLen_compileDecSchema_le rt aS (nL + 3) (nL + 1) (nL + 2) (nL + 4) dst (nL + 8)
      have hS1 := stmtCodeLen_straight_le
        [.load (nL + 5) qCV 1, .const (nL + 6) (w - 1), .bin .add (nL + 5) (nL + 5) (nL + 6),
          .const (nL + 6) w, .bin .div (nL + 2) (nL + 5) (nL + 6), .mov (nL + 8) (nL + 2)]
      have hS2 := stmtCodeLen_straight_le [.mov (nL + 0) (nL + 8), .const (nL + 1) 0]
      have hS3 := stmtCodeLen_straight_le
        [.load (nL + 5) aCV 1, .const (nL + 6) (w - 1), .bin .add (nL + 5) (nL + 5) (nL + 6),
          .const (nL + 6) w, .bin .div (nL + 5) (nL + 5) (nL + 6), .alloc (nL + 3) (nL + 5)]
      simp only [List.length_cons, List.length_nil] at hS1 hS2 hS3
      exact cl_pair_finish (cl_le_k_l hS1 (cl_k_l (cl_le_k_l hS2
        (cl_pair (le_zero_add h1) (cl_le_k_l hS3 (cl_k_l (cl_k_l (le_zero_add h2)))))))) (rfl)
  | mov _ _ | getPay _ _ | mkNil _ | head _ _ | tail _ _ | getField _ _ _
  | constUnit _ | constBool _ _ | constNat _ _ | getTag _ _ | mkCons _ _ _ | mkTag _ _ _ =>
      simp [compileFStmt, Computational.Proofs.WordRAMVM.FunVM.CompileBytes.compilePureAtom,
        Computational.Proofs.WordRAMVM.FunVM.CompileOps.compileCoreScalarOp,
        Computational.Proofs.WordRAMVM.FunVM.CompileOps.emitBox2Code,
        Computational.Proofs.WordRAMVM.FunVM.CompileOps.emitBox3Code,
        Computational.Proofs.WordRAMVM.FunVM.CompileOps.straightStmt,
        Computational.Proofs.WordRAMVM.FunVM.CompileOps.seqList,
        Computational.Proofs.WordRAMVM.FunVM.CompileOps.instrToStmt, stmtCodeLen, fstmtLen]
  | natOp _ _ _ _ | boolNot _ _ | isNil _ _ =>
      simp only [compileFStmt, Computational.Proofs.WordRAMVM.FunVM.CompileBytes.compilePureAtom, fstmtLen]
      exact Computational.Proofs.WordRAMVM.FunVM.CompileOps.stmtCodeLen_compileCoreScalarOp nL _
  | _ => exact stmtCodeLen_compilePureAtom nL _

private theorem compileFFunc_size_le_tight (rt : WireRTIds) (w lo : Nat) (f : FFunc) :
    (compileFFunc rt w lo f).size ≤ f.nLocals + fstmtLen f.body + 1 := by
  simp only [compileFFunc, compileFunc_size, compileFFuncBody, stmtCodeLen,
    Computational.Proofs.WordRAMVM.FunVM.Compile.initUnitLocals]
  have hS := stmtCodeLen_straight_le
    ((List.range (f.nLocals - f.arity)).map fun j =>
      Computational.Proofs.WordRAMVM.ISA.VMInstr.const (f.arity + j) lo)
  simp only [List.length_map, List.length_range] at hS
  have hB := stmtCodeLen_compileFStmt_le_tight rt w f.nLocals f.body
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.le_trans hS (Nat.sub_le _ _)) hB) 1

theorem drv2Prog_shcrWitness_totalInstrs_le (w lo : Nat) (tb? : Option Nat) (sIdx : Nat)
    (S : Setup) (b : QueryBudget) (advAMaxBits chMaxBits outMaxBits : Nat) :
    totalInstrs (drv2Prog w lo (shcrWitnessProg tb? sIdx S b)
      shcrIn1Schema shcrChSchema shcrIn2Schema shcrOutSchema (keyIndQuerySchema S) keyIndRespSchema
      advAMaxBits chMaxBits outMaxBits
      idWInit idWHandle1 idWOnHalt1 idWResume idWHandle2 idWFinish) ≤ 98000 := by
  simp only [drv2Prog, compileFProg, totalInstrs_append]
  have hPair : ∀ (s1 s2 : Computational.Proofs.WordRAMVM.Stmt.Stmt),
      totalInstrs #[compileFunc s1, compileFunc s2] = stmtCodeLen s1 + stmtCodeLen s2 + 2 := by
    intro s1 s2
    simp only [totalInstrs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      compileFunc_size, Nat.add_zero]
    rw [Nat.add_assoc (stmtCodeLen s1), Nat.add_left_comm 1 (stmtCodeLen s2), ← Nat.add_assoc]
  rw [hPair]
  have hListLe : ∀ (l : List FFunc),
      (l.map fun f => (compileFFunc (wireRTIdsAt (Array.size (shcrWitnessProg tb? sIdx S b))) w lo f).size).sum ≤
      (l.map fun f => f.nLocals + fstmtLen f.body + 1).sum := by
    intro l; induction l with
    | nil => exact le_rfl
    | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (compileFFunc_size_le_tight _ _ _ x) ih
  have hBody : totalInstrs ((shcrWitnessProg tb? sIdx S b).map
      (compileFFunc (wireRTIdsAt (Array.size (shcrWitnessProg tb? sIdx S b))) w lo)) ≤ 62000 := by
    have h1 : totalInstrs ((shcrWitnessProg tb? sIdx S b).map
        (compileFFunc (wireRTIdsAt (Array.size (shcrWitnessProg tb? sIdx S b))) w lo)) ≤
        (((shcrWitnessProg tb? sIdx S b).toList.map eraseNatFn).map
          fun f => f.nLocals + fstmtLen f.body + 1).sum := by
      simp only [totalInstrs, Array.toList_map, List.map_map, Function.comp_def, eraseNatFn, fstmtLen_erase]
      exact hListLe _
    refine Nat.le_trans h1 ?_
    rw [shcrWitnessProg_toList_erase]
    cases effHasTb tb? b <;> decide
  have hRT := totalInstrs_wireRTFuncs_le w
  have hS1 := drv2Stage1Stmt_codeLen_le (wireRTIdsAt (Array.size (shcrWitnessProg tb? sIdx S b))) w
    shcrIn1Schema (keyIndQuerySchema S) keyIndRespSchema shcrChSchema
    advAMaxBits chMaxBits idWInit idWHandle1 idWOnHalt1
  have hS2 := drv2Stage2Stmt_codeLen_le (wireRTIdsAt (Array.size (shcrWitnessProg tb? sIdx S b))) w
    shcrIn2Schema (keyIndQuerySchema S) keyIndRespSchema shcrOutSchema
    advAMaxBits outMaxBits idWResume idWHandle2 idWFinish
  have hSzQ : (keyIndQuerySchema S).size ≤ 150 := by
    let S0 : Setup :=
      { N_id := 1, N_recv := 1, N_opk := 1, N_no_opk := 1, N_send_opk := 1, N_send_no_opk := 1 }
    have hEqQ : (keyIndQuerySchema S).size = (keyIndQuerySchema S0).size := by
      simp [keyIndQuerySchema, Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg.keyIndQueryBranches,
        Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg.sessionIdSchema,
        Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg.sessionIdBranches, WireSchema.size,
        WireSchema.sizeList]
    rw [hEqQ]; decide
  have hSzA : keyIndRespSchema.size ≤ 95 := by decide
  have hSzI1 : shcrIn1Schema.size = 3 := by decide
  have hSzCh : shcrChSchema.size = 1 := by decide
  have hSzI2 : shcrIn2Schema.size = 3 := by decide
  have hSzO : shcrOutSchema.size = 1 := by decide
  rw [hSzI1, hSzCh] at hS1
  rw [hSzI2, hSzO] at hS2
  have hS1' := Nat.le_trans hS1
    (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left 75 hSzQ) _)
      (Nat.mul_le_mul_left 25 hSzA)) _)
  have hS2' := Nat.le_trans hS2
    (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left 100 hSzQ) _)
      (Nat.mul_le_mul_left 50 hSzA)) _)
  exact Nat.le_trans
    (Nat.add_le_add (Nat.add_le_add hBody hRT) (Nat.add_le_add_right (Nat.add_le_add hS1' hS2') 2))
    (Nat.le_of_ble_eq_true (rfl))

end Structural

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitnessProg
