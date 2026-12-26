/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Pqxdh.Security.AbstractInSec
-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Driver1
-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg
-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase
-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitnessProg

import VCVio.OracleComp.SimSemantics.SimulateQ
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAMVM.FunVM.WireCodec
import Computational.Proofs.WordRAMVM.FunVM.WireCodecRT
import Computational.Proofs.WordRAMVM.FunVM.CompileOps
import Computational.Proofs.WordRAMVM.FunVM.DriverBase
import Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto

/-!
# Shared PQXDH FunVM Budget Domination, Query Tightening, Codec, & Guard Infrastructure

Reusable, zero-`omega` / zero-`linarith` / zero-`ring`, `con-ron`-safe witness-layer
infrastructure shared across 1-stage (`SigWitness`, `GdhWitness`, `Auth`/`Hndl`) and 2-stage
(`ShcrWitness`) PQXDH `FunVM` reductions.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.BudgetDom

open OracleComp OracleSpec
open _root_.SignalPqxdh (Bytes Setup QueryBudget PrimQuery primSpec Primitives DRKey PreKeyBundleInput HandshakeHdr SessionId KeyIndQuery KeyIndResponse keyIndSpec KeyIndAdversary BoundedAdv isGameQuery isKeyIndRoQuery isKeyIndOnlineQuery CryptoWellFormedPrimitivesδ xeddsaVerifyRef kyberPkLen sampleBytes32 sampleDRKey96 authMaxWireLen sigAndDdhSpec isPrimQuery isSigChalQuery isDdhChalQuery)
open _root_.SignalPqxdh.Security (stepCostBudgetRAM stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 ramWireMin pqxdhTimeH pqxdhDescH pqxdhAddrBudget)
open _root_.MainSecurity (BitCodec LawfulBitCodec Fits ShortAnsAt specAnsAt restrictAnsAt eqOnAnsAt supportAnsAt wordsFor RAMWordWindow RAMWidthOK GameAdvRAMWithin GameAdvRAMWithinAt TargetRAMWithin ramRunHaltsAt ramQueryPreOK ramStepWithin decodeOrDefault ramLinkFactor ramComposeD linkOverhead ramTime ramTimeK ramTime0 ramQueryIOK RAMProgram RAMCfg RAMStep RAMMacros ramStep ramRunWithin ramLoad ramRunPhase evalOracleRAM unpackWords routeUnifAssoc)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bool lawfulBitCodec_nat lawfulBitCodec_uint8 lawfulBitCodec_fin lawfulBitCodec_list lawfulBitCodec_option lawfulBitCodec_prod)
open Computational.Proofs.WordRAM.DslBitCodecProofs (lawfulBitCodec_uint32)
open Computational.Proofs.WordRAMVM.InterpreterBulk (totalInstrs)
open Computational.Proofs.WordRAMVM.Stdlib.Transducer (CoupledOnAns QueryCostWithin)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FVal FCost FProg FFunc)
open Computational.Proofs.WordRAMVM.FunVM.WireCodec (bitCodec_encode_bytes_length)
open Computational.Proofs.WordRAMVM.FunVM.WireCodecRT (decStepBase decStepPerBit encStepBase encStepPerBit decHeapBase decHeapPerBit decHeapBound)
open Computational.Proofs.WordRAMVM.FunVM.CompileOps (costLe)
open Computational.Proofs.WordRAMVM.FunVM.CoreLink (bootLen dispatchOverhead)
open Computational.Proofs.WordRAMVM.FunVM.DriverBase (mkFunVMLayout drvLoopIterBaseHeap drvLoopIterBaseBulk drvLoopIterBaseSteps drvDecodeSteps drvEncodeAnsSteps)
open Computational.Proofs.WordRAMVM.FunVM.Driver1 (FunDriver1Spec)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (optToFVal bytesPairToFVal drKeyToFVal primQuerySchema primRespSchema drKeySchema)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (preKeyBundleInputSchema handshakeHdrSchema sessionIdSchema sessionIdBranches keyIndQuerySchema keyIndQueryBranches keyIndRespSchema keyIndRespBranches keyIndQueryToFVal preKeyBundleToFVal handshakeHdrToFVal sessionIdToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (bundleBytesLe hdrBytesLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitnessProg (shcrRespByteCap shcrRespMaxBits bundleByteSum hdrByteSum drKeyByteSum respFitsGuard guardResp)

public section

/-! ## Section 0: Compact Zero-`omega` `Nat` Helpers -/

private theorem small_le_of_pow32 {k B : Nat} (hk : k ≤ 32) (hB : 2 ^ 32 ≤ B) : k ≤ B :=
  Nat.le_trans hk (Nat.le_trans (Nat.pow_le_pow_right (Nat.succ_pos 1) (Nat.le_of_sub_eq_zero rfl : 5 ≤ 32)) hB)
private theorem lt_pow32_le {x n B : Nat} (hx : x < n) (hn : n ≤ 2 ^ 32) (hB : 2 ^ 32 ≤ B) : x ≤ B :=
  Nat.le_trans (Nat.le_of_lt hx) (Nat.le_trans hn hB)
private theorem le_div9_of_mul9_succ_le {a n : Nat} (h : 9 * a + 1 ≤ n) : a ≤ n / 9 :=
  (Nat.le_div_iff_mul_le (Nat.zero_lt_succ 8)).2 (by rw [Nat.mul_comm]; exact Nat.le_trans (Nat.le_succ (9 * a)) h)
private theorem le_div9_right {a b n : Nat} (h : a + (9 * b + 1) ≤ n) : b ≤ n / 9 :=
  le_div9_of_mul9_succ_le (Nat.le_trans (Nat.le_add_left _ _) h)
private theorem le_div9_left {a b n : Nat} (h : (9 * a + 1) + b ≤ n) : a ≤ n / 9 :=
  le_div9_of_mul9_succ_le (Nat.le_trans (Nat.le_add_right _ _) h)
private theorem add2_regroup (x1 y1 x2 y2 : Nat) : (x1 + y1) + (x2 + y2) = (x1 + x2) + (y1 + y2) := by
  rw [Nat.add_assoc x1 y1, Nat.add_left_comm y1 x2, ← Nat.add_assoc x1 x2]
private theorem add4_regroup (a1 b1 c1 d1 a2 b2 c2 d2 : Nat) :
    (a1 + b1 + c1 + d1) + (a2 + b2 + c2 + d2) = (a1 + a2) + (b1 + b2) + (c1 + c2) + (d1 + d2) := by
  rw [add2_regroup (a1 + b1 + c1) d1, add2_regroup (a1 + b1) c1, add2_regroup a1 b1]
private theorem quad_le_sq_succ {a b d A m : Nat} (ha : a ≤ A) (hb : b ≤ 2 * A) (hd : d ≤ A) :
    a * (m * m) + b * m + d ≤ A * (m + 1) ^ 2 := by
  have hSq : (m + 1) ^ 2 = m * m + 2 * m + 1 := by
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.two_mul, ← Nat.add_assoc, ← Nat.add_assoc]
  rw [hSq, Nat.mul_add, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc A 2 m, Nat.mul_comm A 2]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_right _ hb)) hd
private theorem nat_sub_one_add_eq {a b : Nat} (h : 0 < a) : a - 1 + b = a + b - 1 := by
  cases a with | zero => exact absurd h (Nat.lt_irrefl 0) | succ _ => rw [Nat.succ_sub_one, Nat.succ_add, Nat.succ_sub_one]
private theorem nat_add_sub_one_eq {a b : Nat} (h : 0 < b) : a + (b - 1) = a + b - 1 := by
  cases b with | zero => exact absurd h (Nat.lt_irrefl 0) | succ _ => rw [Nat.succ_sub_one, Nat.add_succ, Nat.succ_sub_one]
private theorem nat_min_sub_one (a b : Nat) : min (a - 1) (b - 1) = min a b - 1 := by
  by_cases h : a ≤ b
  · rw [Nat.min_eq_left h, Nat.min_eq_left (Nat.sub_le_sub_right h 1)]
  · have h' := Nat.le_of_not_le h; rw [Nat.min_eq_right h', Nat.min_eq_right (Nat.sub_le_sub_right h' 1)]
private theorem nat_min_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < min a b := by
  by_cases h : a ≤ b
  · rw [Nat.min_eq_left h]; exact ha
  · rw [Nat.min_eq_right (Nat.le_of_not_le h)]; exact hb
private theorem nat_le_sub_of_add_le_and_le {a b c d : Nat} (h1 : a + b ≤ c) (h2 : d ≤ b) : a ≤ c - d :=
  Nat.le_sub_of_add_le (Nat.le_trans (Nat.add_le_add_left h2 a) h1)
private theorem nat_sub_one_mul_add {a b : Nat} (h : 0 < a) : (a - 1) * b + b = a * b := by
  cases a with | zero => exact absurd h (Nat.lt_irrefl 0) | succ _ => rw [Nat.succ_sub_one, Nat.succ_mul]

/-! ## Section 1: `LawfulBitCodec` & Byte-Bound Lemmas -/

private theorem dec_bind_lawful {α β : Type} [BitCodec α] (hL : LawfulBitCodec α)
    (a : α) (r : List Bool) (k : α × List Bool → Option β) :
    Option.bind (BitCodec.decode (BitCodec.encode a ++ r)) k = k (a, r) := by rw [hL a r]; rfl
private theorem native_dec_bind {α β : Type} [BitCodec α] (hL : LawfulBitCodec α)
    (a : α) (r : List Bool) (k : α × List Bool → Option β) :
    (SignalPqxdh.NativeCodecs.dec α (BitCodec.encode a ++ r) >>= k) = k (a, r) := dec_bind_lawful hL a r k

theorem lawfulBitCodec_bytes : LawfulBitCodec Bytes := lawfulBitCodec_list lawfulBitCodec_uint8
theorem lawfulBitCodec_bytesPair : LawfulBitCodec (Bytes × Bytes) := lawfulBitCodec_prod lawfulBitCodec_bytes lawfulBitCodec_bytes

theorem lawfulBitCodec_sessionId (S : Setup) : LawfulBitCodec (SessionId S) := by
  intro sid rest; have hId := lawfulBitCodec_fin S.N_id; have hR := lawfulBitCodec_fin S.N_recv; have hN := lawfulBitCodec_nat
  cases sid with
  | sendOPK u i =>
      change Option.bind (BitCodec.decode (α := Nat) (((BitCodec.encode (0 : Nat) ++ BitCodec.encode u) ++ BitCodec.encode i) ++ rest)) _ = _
      simp only [List.append_assoc]; exact (dec_bind_lawful hN 0 _ _).trans <| (dec_bind_lawful hId u _ _).trans (dec_bind_lawful (lawfulBitCodec_fin S.N_send_opk) i rest _)
  | sendNoOPK u i =>
      change Option.bind (BitCodec.decode (α := Nat) (((BitCodec.encode (1 : Nat) ++ BitCodec.encode u) ++ BitCodec.encode i) ++ rest)) _ = _
      simp only [List.append_assoc]; exact (dec_bind_lawful hN 1 _ _).trans <| (dec_bind_lawful hId u _ _).trans (dec_bind_lawful (lawfulBitCodec_fin S.N_send_no_opk) i rest _)
  | recvOPK k j o =>
      change Option.bind (BitCodec.decode (α := Nat) ((((BitCodec.encode (2 : Nat) ++ BitCodec.encode k) ++ BitCodec.encode j) ++ BitCodec.encode o) ++ rest)) _ = _
      simp only [List.append_assoc]; exact (dec_bind_lawful hN 2 _ _).trans <| (dec_bind_lawful hId k _ _).trans <| (dec_bind_lawful hR j _ _).trans (dec_bind_lawful (lawfulBitCodec_fin S.N_opk) o rest _)
  | recvNoOPK k j l =>
      change Option.bind (BitCodec.decode (α := Nat) ((((BitCodec.encode (3 : Nat) ++ BitCodec.encode k) ++ BitCodec.encode j) ++ BitCodec.encode l) ++ rest)) _ = _
      simp only [List.append_assoc]; exact (dec_bind_lawful hN 3 _ _).trans <| (dec_bind_lawful hId k _ _).trans <| (dec_bind_lawful hR j _ _).trans (dec_bind_lawful (lawfulBitCodec_fin S.N_no_opk) l rest _)

theorem lawfulBitCodec_bundle : LawfulBitCodec PreKeyBundleInput := by
  intro ⟨ikB, spkId, spkB, spkSig, opkB?, pqspkId, pqspkB, pqspkSig⟩ rest
  have hB := lawfulBitCodec_bytes; have hU := lawfulBitCodec_uint32; have hO := lawfulBitCodec_option (lawfulBitCodec_prod hU hB)
  change Option.bind (BitCodec.decode (α := Bytes) (BitCodec.encode ikB ++ BitCodec.encode spkId ++ BitCodec.encode spkB ++
    BitCodec.encode spkSig ++ BitCodec.encode opkB? ++ BitCodec.encode pqspkId ++ BitCodec.encode pqspkB ++ BitCodec.encode pqspkSig ++ rest)) _ = _
  simp only [List.append_assoc]
  exact (dec_bind_lawful hB ikB _ _).trans <| (native_dec_bind hU spkId _ _).trans <| (native_dec_bind hB spkB _ _).trans <|
    (native_dec_bind hB spkSig _ _).trans <| (native_dec_bind hO opkB? _ _).trans <| (native_dec_bind hU pqspkId _ _).trans <|
    (native_dec_bind hB pqspkB _ _).trans (native_dec_bind hB pqspkSig rest _)

theorem lawfulBitCodec_hdr : LawfulBitCodec HandshakeHdr := by
  intro ⟨ikAPk, ekAPk, spkId, opkId?, pqspkId, kemCt⟩ rest
  have hB := lawfulBitCodec_bytes; have hU := lawfulBitCodec_uint32; have hO := lawfulBitCodec_option hU
  change Option.bind (BitCodec.decode (α := Bytes) (BitCodec.encode ikAPk ++ BitCodec.encode ekAPk ++ BitCodec.encode spkId ++
    BitCodec.encode opkId? ++ BitCodec.encode pqspkId ++ BitCodec.encode kemCt ++ rest)) _ = _
  simp only [List.append_assoc]
  exact (dec_bind_lawful hB ikAPk _ _).trans <| (native_dec_bind hB ekAPk _ _).trans <| (native_dec_bind hU spkId _ _).trans <|
    (native_dec_bind hO opkId? _ _).trans <| (native_dec_bind hU pqspkId _ _).trans (native_dec_bind hB kemCt rest _)

theorem lawfulBitCodec_keyIndQuery (S : Setup) : LawfulBitCodec (KeyIndQuery S) := by
  intro q rest
  have hId := lawfulBitCodec_fin S.N_id; have hR := lawfulBitCodec_fin S.N_recv; have hOpk := lawfulBitCodec_fin S.N_opk
  have hNo := lawfulBitCodec_fin S.N_no_opk; have hSO := lawfulBitCodec_fin S.N_send_opk; have hSN := lawfulBitCodec_fin S.N_send_no_opk
  have hSid := lawfulBitCodec_sessionId S; have hBun := lawfulBitCodec_bundle; have hHdr := lawfulBitCodec_hdr
  have hB := lawfulBitCodec_bytes; have hN := lawfulBitCodec_nat
  cases q with
  | initPrin u => change Option.bind (BitCodec.decode (α := Nat) ((BitCodec.encode (0 : Nat) ++ BitCodec.encode u) ++ rest)) _ = _; simp only [List.append_assoc]; exact (dec_bind_lawful hN 0 _ _).trans (dec_bind_lawful hId u rest _)
  | corruptIK u => change Option.bind (BitCodec.decode (α := Nat) ((BitCodec.encode (1 : Nat) ++ BitCodec.encode u) ++ rest)) _ = _; simp only [List.append_assoc]; exact (dec_bind_lawful hN 1 _ _).trans (dec_bind_lawful hId u rest _)
  | genSPK u j => change Option.bind (BitCodec.decode (α := Nat) (((BitCodec.encode (2 : Nat) ++ BitCodec.encode u) ++ BitCodec.encode j) ++ rest)) _ = _; simp only [List.append_assoc]; exact (dec_bind_lawful hN 2 _ _).trans <| (dec_bind_lawful hId u _ _).trans (dec_bind_lawful hR j rest _)
  | genOPK u j o => change Option.bind (BitCodec.decode (α := Nat) ((((BitCodec.encode (3 : Nat) ++ BitCodec.encode u) ++ BitCodec.encode j) ++ BitCodec.encode o) ++ rest)) _ = _; simp only [List.append_assoc]; exact (dec_bind_lawful hN 3 _ _).trans <| (dec_bind_lawful hId u _ _).trans <| (dec_bind_lawful hR j _ _).trans (dec_bind_lawful hOpk o rest _)
  | initiateOPK u i b => change Option.bind (BitCodec.decode (α := Nat) ((((BitCodec.encode (4 : Nat) ++ BitCodec.encode u) ++ BitCodec.encode i) ++ BitCodec.encode b) ++ rest)) _ = _; simp only [List.append_assoc]; exact (dec_bind_lawful hN 4 _ _).trans <| (dec_bind_lawful hId u _ _).trans <| (dec_bind_lawful hSO i _ _).trans (dec_bind_lawful hBun b rest _)
  | initiateNoOPK u i b => change Option.bind (BitCodec.decode (α := Nat) ((((BitCodec.encode (5 : Nat) ++ BitCodec.encode u) ++ BitCodec.encode i) ++ BitCodec.encode b) ++ rest)) _ = _; simp only [List.append_assoc]; exact (dec_bind_lawful hN 5 _ _).trans <| (dec_bind_lawful hId u _ _).trans <| (dec_bind_lawful hSN i _ _).trans (dec_bind_lawful hBun b rest _)
  | acceptOPK k j o h => change Option.bind (BitCodec.decode (α := Nat) (((((BitCodec.encode (6 : Nat) ++ BitCodec.encode k) ++ BitCodec.encode j) ++ BitCodec.encode o) ++ BitCodec.encode h) ++ rest)) _ = _; simp only [List.append_assoc]; exact (dec_bind_lawful hN 6 _ _).trans <| (dec_bind_lawful hId k _ _).trans <| (dec_bind_lawful hR j _ _).trans <| (dec_bind_lawful hOpk o _ _).trans (dec_bind_lawful hHdr h rest _)
  | acceptNoOPK k j l h => change Option.bind (BitCodec.decode (α := Nat) (((((BitCodec.encode (7 : Nat) ++ BitCodec.encode k) ++ BitCodec.encode j) ++ BitCodec.encode l) ++ BitCodec.encode h) ++ rest)) _ = _; simp only [List.append_assoc]; exact (dec_bind_lawful hN 7 _ _).trans <| (dec_bind_lawful hId k _ _).trans <| (dec_bind_lawful hR j _ _).trans <| (dec_bind_lawful hNo l _ _).trans (dec_bind_lawful hHdr h rest _)
  | testSession sid => change Option.bind (BitCodec.decode (α := Nat) ((BitCodec.encode (8 : Nat) ++ BitCodec.encode sid) ++ rest)) _ = _; simp only [List.append_assoc]; exact (dec_bind_lawful hN 8 _ _).trans (dec_bind_lawful hSid sid rest _)
  | roQuery s => change Option.bind (BitCodec.decode (α := Nat) ((BitCodec.encode (9 : Nat) ++ BitCodec.encode s) ++ rest)) _ = _; simp only [List.append_assoc]; exact (dec_bind_lawful hN 9 _ _).trans (dec_bind_lawful hB s rest _)
  | revealDhSecrets => change Option.bind (BitCodec.decode (α := Nat) (BitCodec.encode (10 : Nat) ++ rest)) _ = _; exact dec_bind_lawful hN 10 rest _
  | revealSessionKey sid => change Option.bind (BitCodec.decode (α := Nat) ((BitCodec.encode (11 : Nat) ++ BitCodec.encode sid) ++ rest)) _ = _; simp only [List.append_assoc]; exact (dec_bind_lawful hN 11 _ _).trans (dec_bind_lawful hSid sid rest _)
  | registerKey sk => change Option.bind (BitCodec.decode (α := Nat) ((BitCodec.encode (12 : Nat) ++ BitCodec.encode sk) ++ rest)) _ = _; simp only [List.append_assoc]; exact (dec_bind_lawful hN 12 _ _).trans (dec_bind_lawful hB sk rest _)
  | revealSpkSk u j => change Option.bind (BitCodec.decode (α := Nat) (((BitCodec.encode (13 : Nat) ++ BitCodec.encode u) ++ BitCodec.encode j) ++ rest)) _ = _; simp only [List.append_assoc]; exact (dec_bind_lawful hN 13 _ _).trans <| (dec_bind_lawful hId u _ _).trans (dec_bind_lawful hR j rest _)

theorem bytes_len_div9_of_encode_le {bs : Bytes} {n : Nat} (h : (BitCodec.encode bs).length ≤ n) :
    bs.length ≤ n / 9 := by rw [bitCodec_encode_bytes_length] at h; exact le_div9_of_mul9_succ_le h
theorem bytesPair_div9_of_encode_le {p : Bytes × Bytes} {n : Nat} (h : (BitCodec.encode p).length ≤ n) :
    p.1.length ≤ n / 9 ∧ p.2.length ≤ n / 9 := by
  change (BitCodec.encode p.1 ++ BitCodec.encode p.2).length ≤ n at h
  rw [List.length_append, bitCodec_encode_bytes_length, bitCodec_encode_bytes_length] at h
  exact ⟨le_div9_left h, le_div9_right h⟩

theorem bundle_div9_of_encode_le {b : PreKeyBundleInput} {n : Nat} (h : (BitCodec.encode b).length ≤ n) :
    bundleBytesLe (n / 9) b := by
  rcases b with ⟨ikB, spkId, spkB, spkSig, opkB?, pqspkId, pqspkB, pqspkSig⟩
  have h' : (BitCodec.encode ikB ++ BitCodec.encode spkId ++ BitCodec.encode spkB ++ BitCodec.encode spkSig ++
    BitCodec.encode opkB? ++ BitCodec.encode pqspkId ++ BitCodec.encode pqspkB ++ BitCodec.encode pqspkSig).length ≤ n := h
  simp only [List.length_append, bitCodec_encode_bytes_length] at h'
  have h7 := Nat.le_trans (Nat.le_add_right _ _) h'; have h6 := Nat.le_trans (Nat.le_add_right _ _) h7
  have h5 := Nat.le_trans (Nat.le_add_right _ _) h6; have h4 := Nat.le_trans (Nat.le_add_right _ _) h5
  have h3 := Nat.le_trans (Nat.le_add_right _ _) h4; have h1 := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) h3)
  refine ⟨le_div9_of_mul9_succ_le h1, le_div9_right h3, le_div9_right h4, ?_, le_div9_right h7, le_div9_right h'⟩
  cases opkB? with
  | none => intro _ hEq; cases hEq
  | some p =>
      intro _ hEq; cases hEq; have hOpt : (true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)).length ≤ n := Nat.le_trans (Nat.le_add_left _ _) h5
      rw [List.length_cons, List.length_append, bitCodec_encode_bytes_length] at hOpt
      exact le_div9_of_mul9_succ_le (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_succ _) hOpt))

theorem hdr_div9_of_encode_le {hdr : HandshakeHdr} {n : Nat} (h : (BitCodec.encode hdr).length ≤ n) :
    hdrBytesLe (n / 9) hdr := by
  rcases hdr with ⟨ikAPk, ekAPk, spkId, opkId?, pqspkId, kemCt⟩
  have h' : (BitCodec.encode ikAPk ++ BitCodec.encode ekAPk ++ BitCodec.encode spkId ++
    BitCodec.encode opkId? ++ BitCodec.encode pqspkId ++ BitCodec.encode kemCt).length ≤ n := h
  simp only [List.length_append, bitCodec_encode_bytes_length] at h'
  have h2 := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) h')))
  exact ⟨le_div9_left h2, le_div9_right h2, le_div9_right h'⟩

theorem bundleBytesLe_mono {M₁ M₂ : Nat} (hM : M₁ ≤ M₂) {b : PreKeyBundleInput} (hb : bundleBytesLe M₁ b) : bundleBytesLe M₂ b :=
  ⟨Nat.le_trans hb.1 hM, Nat.le_trans hb.2.1 hM, Nat.le_trans hb.2.2.1 hM,
   fun p hp => Nat.le_trans (hb.2.2.2.1 p hp) hM, Nat.le_trans hb.2.2.2.2.1 hM, Nat.le_trans hb.2.2.2.2.2 hM⟩
theorem hdrBytesLe_mono {M₁ M₂ : Nat} (hM : M₁ ≤ M₂) {hdr : HandshakeHdr} (hh : hdrBytesLe M₁ hdr) : hdrBytesLe M₂ hdr :=
  ⟨Nat.le_trans hh.1 hM, Nat.le_trans hh.2.1 hM, Nat.le_trans hh.2.2 hM⟩
theorem keyIndQuery_tag9_bytes {S : Setup} (gq : KeyIndQuery S) (p : FVal) (h : keyIndQueryToFVal gq = .tagged 9 p) :
    ∃ bs, p = .bytes bs := by
  cases gq with | roQuery bs => exact ⟨bs, (FVal.tagged.inj h).2.symm⟩ | _ => exact absurd (FVal.tagged.inj h).1 (by decide)

/-- Structural closure axioms satisfied by any `FValSmall B M` predicate (independent of `StaticSafety`). -/
structure FValSmallLike (B M : Nat) (P : FVal → Prop) : Prop where
  unit : P .unit
  bool : ∀ b, P (.bool b)
  nat : ∀ k, k ≤ B → P (.nat k)
  bytes : ∀ bs, bs.length ≤ M → P (.bytes bs)
  tagged : ∀ t v, t ≤ B → P v → P (.tagged t v)
  tuple : ∀ vs, (∀ v ∈ vs, P v) → P (.tuple vs)
  list : ∀ xs, (∀ x ∈ xs, P x) → P (.list xs)

private theorem fvalSmallLike_pair {B M : Nat} {P : FVal → Prop} (hP : FValSmallLike B M P) {a b : FVal} (ha : P a) (hb : P b) :
    P (.tuple [a, b]) := hP.tuple [a, b] fun _ hv => by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ha
  · rcases List.mem_cons.mp hv with rfl | hv
    · exact hb
    · cases hv
private theorem encode_len_right {a b : List Bool} {n : Nat} (h : (a ++ b).length ≤ n) : b.length ≤ n := by
  rw [List.length_append] at h; exact Nat.le_trans (Nat.le_add_left _ _) h

theorem fvalSmall_bytes_of_encode {B M n : Nat} {P : FVal → Prop} (hP : FValSmallLike B M P)
    {bs : Bytes} (hM : n / 9 ≤ M) (h : (BitCodec.encode bs).length ≤ n) : P (.bytes bs) :=
  hP.bytes bs (Nat.le_trans (bytes_len_div9_of_encode_le h) hM)
theorem fvalSmall_bytesPair_of_encode {B M n : Nat} {P : FVal → Prop} (hP : FValSmallLike B M P)
    {p : Bytes × Bytes} (hM : n / 9 ≤ M) (h : (BitCodec.encode p).length ≤ n) : P (bytesPairToFVal p) :=
  let ⟨h1, h2⟩ := bytesPair_div9_of_encode_le h
  fvalSmallLike_pair hP (hP.bytes p.1 (Nat.le_trans h1 hM)) (hP.bytes p.2 (Nat.le_trans h2 hM))
theorem fvalSmall_bundle {B M : Nat} {P : FVal → Prop} (hP : FValSmallLike B M P)
    (hB : 2 ^ 32 ≤ B) {b : PreKeyBundleInput} (hb : bundleBytesLe M b) : P (preKeyBundleToFVal b) := by
  have hu : ∀ x : UInt32, P (.nat x.toNat) := fun x => hP.nat x.toNat (Nat.le_trans (Nat.le_of_lt x.toFin.isLt) hB)
  have hOpt : P (optToFVal (fun p => .tuple [.nat p.1.toNat, .bytes p.2]) b.opkB?) := by
    cases hO : b.opkB? with
    | none => exact hP.tagged 0 .unit (Nat.zero_le B) hP.unit
    | some p => exact hP.tagged 1 _ (small_le_of_pow32 (Nat.le_of_sub_eq_zero rfl) hB) (fvalSmallLike_pair hP (hu p.1) (hP.bytes p.2 (hb.2.2.2.1 p hO)))
  exact fvalSmallLike_pair hP (hP.bytes b.ikB hb.1) <| fvalSmallLike_pair hP (hu b.spkId) <| fvalSmallLike_pair hP (hP.bytes b.spkB hb.2.1) <|
    fvalSmallLike_pair hP (hP.bytes b.spkSig hb.2.2.1) <| fvalSmallLike_pair hP hOpt <| fvalSmallLike_pair hP (hu b.pqspkId) <|
    fvalSmallLike_pair hP (hP.bytes b.pqspkB hb.2.2.2.2.1) (hP.bytes b.pqspkSig hb.2.2.2.2.2)
theorem fvalSmall_hdr {B M : Nat} {P : FVal → Prop} (hP : FValSmallLike B M P)
    (hB : 2 ^ 32 ≤ B) {hdr : HandshakeHdr} (hh : hdrBytesLe M hdr) : P (handshakeHdrToFVal hdr) := by
  have hu : ∀ x : UInt32, P (.nat x.toNat) := fun x => hP.nat x.toNat (Nat.le_trans (Nat.le_of_lt x.toFin.isLt) hB)
  have hOpt : P (optToFVal (fun u => .nat u.toNat) hdr.opkId?) := by
    cases hdr.opkId? with | none => exact hP.tagged 0 .unit (Nat.zero_le B) hP.unit | some u => exact hP.tagged 1 (.nat u.toNat) (small_le_of_pow32 (Nat.le_of_sub_eq_zero rfl) hB) (hu u)
  exact fvalSmallLike_pair hP (hP.bytes hdr.ikAPk hh.1) <| fvalSmallLike_pair hP (hP.bytes hdr.ekAPk hh.2.1) <|
    fvalSmallLike_pair hP (hu hdr.spkId) <| fvalSmallLike_pair hP hOpt <| fvalSmallLike_pair hP (hu hdr.pqspkId) (hP.bytes hdr.kemCt hh.2.2)
theorem fvalSmall_sessionId {S : Setup} {B M : Nat} {P : FVal → Prop} (hP : FValSmallLike B M P)
    (hS : SetupFits32 S) (hB : 2 ^ 32 ≤ B) (sid : SessionId S) : P (sessionIdToFVal sid) := by
  cases sid with
  | sendOPK u i => exact hP.tagged 0 _ (Nat.zero_le B) (fvalSmallLike_pair hP (hP.nat u.val (lt_pow32_le u.isLt hS.1 hB)) (hP.nat i.val (lt_pow32_le i.isLt hS.2.2.2.2.1 hB)))
  | sendNoOPK u i => exact hP.tagged 1 _ (small_le_of_pow32 (Nat.le_of_sub_eq_zero rfl) hB) (fvalSmallLike_pair hP (hP.nat u.val (lt_pow32_le u.isLt hS.1 hB)) (hP.nat i.val (lt_pow32_le i.isLt hS.2.2.2.2.2 hB)))
  | recvOPK k j o => exact hP.tagged 2 _ (small_le_of_pow32 (Nat.le_of_sub_eq_zero rfl) hB) (fvalSmallLike_pair hP (hP.nat k.val (lt_pow32_le k.isLt hS.1 hB)) (fvalSmallLike_pair hP (hP.nat j.val (lt_pow32_le j.isLt hS.2.1 hB)) (hP.nat o.val (lt_pow32_le o.isLt hS.2.2.1 hB))))
  | recvNoOPK k j l => exact hP.tagged 3 _ (small_le_of_pow32 (Nat.le_of_sub_eq_zero rfl) hB) (fvalSmallLike_pair hP (hP.nat k.val (lt_pow32_le k.isLt hS.1 hB)) (fvalSmallLike_pair hP (hP.nat j.val (lt_pow32_le j.isLt hS.2.1 hB)) (hP.nat l.val (lt_pow32_le l.isLt hS.2.2.2.1 hB))))
theorem fvalSmall_drKey {B M : Nat} {P : FVal → Prop} (hP : FValSmallLike B M P) {dk : DRKey}
    (h1 : dk.rootKey.length ≤ M) (h2 : dk.chainKey.length ≤ M) (h3 : dk.pqrKey.length ≤ M) : P (drKeyToFVal dk) :=
  fvalSmallLike_pair hP (hP.bytes dk.rootKey h1) (fvalSmallLike_pair hP (hP.bytes dk.chainKey h2) (hP.bytes dk.pqrKey h3))

theorem fvalSmall_keyIndQuery_of_encode {S : Setup} {B M n : Nat} {P : FVal → Prop}
    (hP : FValSmallLike B M P) (hS : SetupFits32 S) (hB : 2 ^ 32 ≤ B) (hM : n / 9 ≤ M)
    {gq : KeyIndQuery S} (hEnc : (BitCodec.encode gq).length ≤ n) : P (keyIndQueryToFVal gq) := by
  have ht : ∀ t ≤ 32, t ≤ B := fun _ hk => small_le_of_pow32 hk hB
  cases gq with
  | initPrin u => exact hP.tagged 0 _ (Nat.zero_le B) (hP.nat u.val (lt_pow32_le u.isLt hS.1 hB))
  | corruptIK u => exact hP.tagged 1 _ (ht 1 (Nat.le_of_sub_eq_zero rfl)) (hP.nat u.val (lt_pow32_le u.isLt hS.1 hB))
  | genSPK u j => exact hP.tagged 2 _ (ht 2 (Nat.le_of_sub_eq_zero rfl)) (fvalSmallLike_pair hP (hP.nat u.val (lt_pow32_le u.isLt hS.1 hB)) (hP.nat j.val (lt_pow32_le j.isLt hS.2.1 hB)))
  | genOPK u j o => exact hP.tagged 3 _ (ht 3 (Nat.le_of_sub_eq_zero rfl)) (fvalSmallLike_pair hP (hP.nat u.val (lt_pow32_le u.isLt hS.1 hB)) (fvalSmallLike_pair hP (hP.nat j.val (lt_pow32_le j.isLt hS.2.1 hB)) (hP.nat o.val (lt_pow32_le o.isLt hS.2.2.1 hB))))
  | initiateOPK u i b => exact hP.tagged 4 _ (ht 4 (Nat.le_of_sub_eq_zero rfl)) (fvalSmallLike_pair hP (hP.nat u.val (lt_pow32_le u.isLt hS.1 hB)) (fvalSmallLike_pair hP (hP.nat i.val (lt_pow32_le i.isLt hS.2.2.2.2.1 hB)) (fvalSmall_bundle hP hB (bundleBytesLe_mono hM (bundle_div9_of_encode_le (encode_len_right hEnc))))))
  | initiateNoOPK u i b => exact hP.tagged 5 _ (ht 5 (Nat.le_of_sub_eq_zero rfl)) (fvalSmallLike_pair hP (hP.nat u.val (lt_pow32_le u.isLt hS.1 hB)) (fvalSmallLike_pair hP (hP.nat i.val (lt_pow32_le i.isLt hS.2.2.2.2.2 hB)) (fvalSmall_bundle hP hB (bundleBytesLe_mono hM (bundle_div9_of_encode_le (encode_len_right hEnc))))))
  | acceptOPK k j o hdr => exact hP.tagged 6 _ (ht 6 (Nat.le_of_sub_eq_zero rfl)) (fvalSmallLike_pair hP (hP.nat k.val (lt_pow32_le k.isLt hS.1 hB)) (fvalSmallLike_pair hP (hP.nat j.val (lt_pow32_le j.isLt hS.2.1 hB)) (fvalSmallLike_pair hP (hP.nat o.val (lt_pow32_le o.isLt hS.2.2.1 hB)) (fvalSmall_hdr hP hB (hdrBytesLe_mono hM (hdr_div9_of_encode_le (encode_len_right hEnc)))))))
  | acceptNoOPK k j l hdr => exact hP.tagged 7 _ (ht 7 (Nat.le_of_sub_eq_zero rfl)) (fvalSmallLike_pair hP (hP.nat k.val (lt_pow32_le k.isLt hS.1 hB)) (fvalSmallLike_pair hP (hP.nat j.val (lt_pow32_le j.isLt hS.2.1 hB)) (fvalSmallLike_pair hP (hP.nat l.val (lt_pow32_le l.isLt hS.2.2.2.1 hB)) (fvalSmall_hdr hP hB (hdrBytesLe_mono hM (hdr_div9_of_encode_le (encode_len_right hEnc)))))))
  | testSession sid => exact hP.tagged 8 _ (ht 8 (Nat.le_of_sub_eq_zero rfl)) (fvalSmall_sessionId hP hS hB sid)
  | roQuery s => exact hP.tagged 9 _ (ht 9 (Nat.le_of_sub_eq_zero rfl)) (fvalSmall_bytes_of_encode hP hM (encode_len_right hEnc))
  | revealDhSecrets => exact hP.tagged 10 .unit (ht 10 (Nat.le_of_sub_eq_zero rfl)) hP.unit
  | revealSessionKey sid => exact hP.tagged 11 _ (ht 11 (Nat.le_of_sub_eq_zero rfl)) (fvalSmall_sessionId hP hS hB sid)
  | registerKey sk => exact hP.tagged 12 _ (ht 12 (Nat.le_of_sub_eq_zero rfl)) (fvalSmall_bytes_of_encode hP hM (encode_len_right hEnc))
  | revealSpkSk u j => exact hP.tagged 13 _ (ht 13 (Nat.le_of_sub_eq_zero rfl)) (fvalSmallLike_pair hP (hP.nat u.val (lt_pow32_le u.isLt hS.1 hB)) (hP.nat j.val (lt_pow32_le j.isLt hS.2.1 hB)))

/-! ## Section 2: `con-ron`-Safe `Q4`/`Q8` Polynomial Arithmetic & Budget Domination -/

/-- 4-term quadratic/log polynomial `a·m² + b·m + d + e·S` (opaque to downstream `whnfCore`). -/
def Q4 (m S a b d e : Nat) : Nat := a * (m * m) + b * m + d + e * S
/-- 8-term bivariate polynomial `Q4(aI,bI,dI,eI)·nIO + Q4(aC,bC,dC,eC)` (opaque to downstream `whnfCore`). -/
def Q8 (m S nIO aI bI dI eI aC bC dC eC : Nat) : Nat := Q4 m S aI bI dI eI * nIO + Q4 m S aC bC dC eC

theorem Q4_eq (m S a b d e : Nat) : Q4 m S a b d e = a * (m * m) + b * m + d + e * S := by unfold Q4; rfl
theorem Q8_eq (m S nIO aI bI dI eI aC bC dC eC : Nat) :
    Q8 m S nIO aI bI dI eI aC bC dC eC = Q4 m S aI bI dI eI * nIO + Q4 m S aC bC dC eC := by unfold Q8; rfl
theorem q4_add {m S x y a1 b1 d1 e1 a2 b2 d2 e2 : Nat}
    (hx : x ≤ Q4 m S a1 b1 d1 e1) (hy : y ≤ Q4 m S a2 b2 d2 e2) :
    x + y ≤ Q4 m S (a1 + a2) (b1 + b2) (d1 + d2) (e1 + e2) := by
  unfold Q4 at hx hy ⊢; refine Nat.le_trans (Nat.add_le_add hx hy) ?_; rw [add4_regroup, Nat.add_mul, Nat.add_mul, Nat.add_mul]
theorem q4_scale {m S x k a b d e : Nat} (hx : x ≤ Q4 m S a b d e) : k * x ≤ Q4 m S (k * a) (k * b) (k * d) (k * e) := by
  unfold Q4 at hx ⊢; refine Nat.le_trans (Nat.mul_le_mul_left k hx) ?_
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc k a, ← Nat.mul_assoc k b, ← Nat.mul_assoc k e]
theorem q4_mono {m S x a1 b1 d1 e1 a2 b2 d2 e2 : Nat} (hx : x ≤ Q4 m S a1 b1 d1 e1)
    (ha : a1 ≤ a2) (hb : b1 ≤ b2) (hd : d1 ≤ d2) (he : e1 ≤ e2) : x ≤ Q4 m S a2 b2 d2 e2 := by
  unfold Q4 at hx ⊢
  exact Nat.le_trans hx (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_right _ hb)) hd) (Nat.mul_le_mul_right _ he))
theorem q4_of_const {m S x d : Nat} (hx : x ≤ d) : x ≤ Q4 m S 0 0 d 0 := by unfold Q4; simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero]; exact hx
theorem q4_of_m {m S x b : Nat} (hx : x ≤ b * m) : x ≤ Q4 m S 0 b 0 0 := by unfold Q4; simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero]; exact hx
theorem q4_of_m2 {m S x a : Nat} (hx : x ≤ a * (m * m)) : x ≤ Q4 m S a 0 0 0 := by unfold Q4; simp only [Nat.zero_mul, Nat.add_zero]; exact hx
theorem q4_of_S {m S x e : Nat} (hx : x ≤ e * S) : x ≤ Q4 m S 0 0 0 e := by unfold Q4; simp only [Nat.zero_mul, Nat.zero_add]; exact hx
theorem q4_le_lin {m S a b d e A E target : Nat} (ha : a ≤ A) (hb : b ≤ 2 * A) (hd : d ≤ A) (he : e ≤ E)
    (hT : A * (m + 1) ^ 2 + E * S ≤ target) : Q4 m S a b d e ≤ target :=
  Nat.le_trans (Nat.add_le_add (quad_le_sq_succ ha hb hd) (Nat.mul_le_mul_right S he)) hT
theorem q4_mul_nIO_add1 {m S nIO a b d e : Nat} : (nIO + 1) * Q4 m S a b d e ≤ Q8 m S nIO a b d e a b d e := by
  unfold Q8; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm nIO]

theorem q8_add {m S nIO x y aI1 bI1 dI1 eI1 aC1 bC1 dC1 eC1 aI2 bI2 dI2 eI2 aC2 bC2 dC2 eC2 : Nat}
    (hx : x ≤ Q8 m S nIO aI1 bI1 dI1 eI1 aC1 bC1 dC1 eC1) (hy : y ≤ Q8 m S nIO aI2 bI2 dI2 eI2 aC2 bC2 dC2 eC2) :
    x + y ≤ Q8 m S nIO (aI1 + aI2) (bI1 + bI2) (dI1 + dI2) (eI1 + eI2) (aC1 + aC2) (bC1 + bC2) (dC1 + dC2) (eC1 + eC2) := by
  unfold Q8 at hx hy ⊢; refine Nat.le_trans (Nat.add_le_add hx hy) ?_; rw [add2_regroup, ← Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right nIO (q4_add (Nat.le_refl _) (Nat.le_refl _))) (q4_add (Nat.le_refl _) (Nat.le_refl _))
theorem q8_scale {m S nIO x k aI bI dI eI aC bC dC eC : Nat} (hx : x ≤ Q8 m S nIO aI bI dI eI aC bC dC eC) :
    k * x ≤ Q8 m S nIO (k * aI) (k * bI) (k * dI) (k * eI) (k * aC) (k * bC) (k * dC) (k * eC) := by
  unfold Q8 at hx ⊢; refine Nat.le_trans (Nat.mul_le_mul_left k hx) ?_; rw [Nat.mul_add, ← Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_right nIO (q4_scale (Nat.le_refl _))) (q4_scale (Nat.le_refl _))
theorem q8_mono {m S nIO x aI1 bI1 dI1 eI1 aC1 bC1 dC1 eC1 aI2 bI2 dI2 eI2 aC2 bC2 dC2 eC2 : Nat}
    (hx : x ≤ Q8 m S nIO aI1 bI1 dI1 eI1 aC1 bC1 dC1 eC1)
    (haI : aI1 ≤ aI2) (hbI : bI1 ≤ bI2) (hdI : dI1 ≤ dI2) (heI : eI1 ≤ eI2)
    (haC : aC1 ≤ aC2) (hbC : bC1 ≤ bC2) (hdC : dC1 ≤ dC2) (heC : eC1 ≤ eC2) :
    x ≤ Q8 m S nIO aI2 bI2 dI2 eI2 aC2 bC2 dC2 eC2 := by
  unfold Q8 at hx ⊢
  exact Nat.le_trans hx (Nat.add_le_add (Nat.mul_le_mul_right nIO (q4_mono (Nat.le_refl _) haI hbI hdI heI))
    (q4_mono (Nat.le_refl _) haC hbC hdC heC))
theorem q8_of_c {m S nIO x aC bC dC eC : Nat} (hx : x ≤ Q4 m S aC bC dC eC) :
    x ≤ Q8 m S nIO 0 0 0 0 aC bC dC eC := by unfold Q8 Q4; simp only [Nat.zero_mul, Nat.zero_add]; exact hx
theorem q8_of_nIO {m S nIO x aI bI dI eI : Nat} (hx : x ≤ Q4 m S aI bI dI eI * nIO) :
    x ≤ Q8 m S nIO aI bI dI eI 0 0 0 0 := by unfold Q8 Q4; simp only [Nat.zero_mul, Nat.add_zero]; exact hx
theorem q8_of_const {m S nIO x d : Nat} (hx : x ≤ d) : x ≤ Q8 m S nIO 0 0 0 0 0 0 d 0 := q8_of_c (q4_of_const hx)
theorem q8_of_m {m S nIO x b : Nat} (hx : x ≤ b * m) : x ≤ Q8 m S nIO 0 0 0 0 0 b 0 0 := q8_of_c (q4_of_m hx)
theorem q8_of_m2 {m S nIO x a : Nat} (hx : x ≤ a * (m * m)) : x ≤ Q8 m S nIO 0 0 0 0 a 0 0 0 := q8_of_c (q4_of_m2 hx)
theorem q8_of_S {m S nIO x e : Nat} (hx : x ≤ e * S) : x ≤ Q8 m S nIO 0 0 0 0 0 0 0 e := q8_of_c (q4_of_S hx)
theorem q8_of_const_nIO {m S nIO x d : Nat} (hx : x ≤ d * nIO) : x ≤ Q8 m S nIO 0 0 d 0 0 0 0 0 :=
  q8_of_nIO (by unfold Q4; simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero]; exact hx)
theorem q8_of_m_nIO {m S nIO x b : Nat} (hx : x ≤ b * m * nIO) : x ≤ Q8 m S nIO 0 b 0 0 0 0 0 0 :=
  q8_of_nIO (by unfold Q4; simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero]; exact hx)
theorem q8_of_m2_nIO {m S nIO x a : Nat} (hx : x ≤ a * (m * m) * nIO) : x ≤ Q8 m S nIO a 0 0 0 0 0 0 0 :=
  q8_of_nIO (by unfold Q4; simp only [Nat.zero_mul, Nat.add_zero]; exact hx)
theorem q8_of_S_nIO {m S nIO x e : Nat} (hx : x ≤ e * S * nIO) : x ≤ Q8 m S nIO 0 0 0 e 0 0 0 0 :=
  q8_of_nIO (by unfold Q4; simp only [Nat.zero_mul, Nat.zero_add]; exact hx)
theorem lin_mul_lin_q8 {m S nIO a b c d : Nat} :
    (a * m + b) * (c * nIO + d) ≤ Q8 m S nIO 0 (a * c) (b * c) 0 0 (a * d) (b * d) 0 := by
  unfold Q8 Q4; simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, ← Nat.mul_assoc, ← Nat.mul_assoc,
    Nat.mul_right_comm a m c, Nat.mul_right_comm a m d]
theorem q8_mul_m {m S nIO x bI dI bC dC : Nat} (hx : x ≤ Q8 m S nIO 0 bI dI 0 0 bC dC 0) :
    m * x ≤ Q8 m S nIO bI dI 0 0 bC dC 0 0 := by
  unfold Q8 Q4 at hx ⊢; simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero] at hx ⊢
  refine Nat.le_trans (Nat.mul_le_mul_left m hx) ?_
  rw [Nat.mul_add, ← Nat.mul_assoc m _ nIO, Nat.mul_add, Nat.mul_add,
    ← Nat.mul_assoc m bI m, Nat.mul_comm m bI, Nat.mul_assoc bI m m, Nat.mul_comm m dI,
    ← Nat.mul_assoc m bC m, Nat.mul_comm m bC, Nat.mul_assoc bC m m, Nat.mul_comm m dC]
theorem q8_const_nIO_elim {m S nIO x dI dC : Nat} (hx : x ≤ Q8 m S nIO 0 0 dI 0 0 0 dC 0) : x ≤ dI * nIO + dC := by
  unfold Q8 Q4 at hx; simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero] at hx; exact hx

/-- 1-stage `Q8` domination into `4 * (2 ^ 16 * c) + c * nIO` (matches `pqxdhTimeH`). -/
theorem q8_le_c_budget1 {m S nIO c aI bI dI eI aC bC dC eC : Nat}
    (hC : 489000 * (m + 1) ^ 2 + 8192 * S ≤ c)
    (haI : aI ≤ 489000) (hbI : bI ≤ 978000) (hdI : dI ≤ 489000) (heI : eI ≤ 8192)
    (haC : aC ≤ 128188416000) (hbC : bC ≤ 256376832000) (hdC : dC ≤ 128188416000) (heC : eC ≤ 2147483648) :
    Q8 m S nIO aI bI dI eI aC bC dC eC ≤ 4 * (2 ^ 16 * c) + c * nIO := by
  have hBig : 128188416000 * (m + 1) ^ 2 + 2147483648 * S ≤ 4 * (2 ^ 16 * c) := by
    have h := Nat.mul_le_mul_left (4 * 2 ^ 16) hC; rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_assoc 4 (2 ^ 16) c] at h; exact h
  rw [Nat.add_comm (4 * (2 ^ 16 * c))]
  exact Nat.add_le_add (Nat.mul_le_mul_right nIO (q4_le_lin haI hbI hdI heI hC)) (q4_le_lin haC hbC hdC heC hBig)

/-- 2-stage `Q8` domination into `8 * (2 ^ 16 * c) + 2 * c * nIO` (matches `2 * pqxdhTimeH`). -/
theorem q8_le_c_budget {m S nIO c aI bI dI eI aC bC dC eC : Nat}
    (hC : 489000 * (m + 1) ^ 2 + 8192 * S ≤ c)
    (haI : aI ≤ 978000) (hbI : bI ≤ 1956000) (hdI : dI ≤ 978000) (heI : eI ≤ 16384)
    (haC : aC ≤ 256376832000) (hbC : bC ≤ 512753664000) (hdC : dC ≤ 256376832000) (heC : eC ≤ 4294967296) :
    Q8 m S nIO aI bI dI eI aC bC dC eC ≤ 8 * (2 ^ 16 * c) + 2 * c * nIO := by
  have h2c : 978000 * (m + 1) ^ 2 + 16384 * S ≤ 2 * c := by
    have h := Nat.mul_le_mul_left 2 hC; rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc] at h; exact h
  have hBig : 256376832000 * (m + 1) ^ 2 + 4294967296 * S ≤ 8 * (2 ^ 16 * c) := by
    have h := Nat.mul_le_mul_left (8 * 2 ^ 16) hC; rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_assoc 8 (2 ^ 16) c] at h; exact h
  rw [Nat.add_comm (8 * (2 ^ 16 * c))]
  exact Nat.add_le_add (Nat.mul_le_mul_right nIO (q4_le_lin haI hbI hdI heI h2c)) (q4_le_lin haC hbC hdC heC hBig)

attribute [local irreducible] Q4 Q8

theorem q4_norm {m S x a b d e a' b' d' e' : Nat} (hx : x ≤ Q4 m S a b d e)
    (h1 : a = a' := by rfl) (h2 : b = b' := by rfl) (h3 : d = d' := by rfl) (h4 : e = e' := by rfl) :
    x ≤ Q4 m S a' b' d' e' := h1 ▸ h2 ▸ h3 ▸ h4 ▸ hx
theorem q8_norm {m S nIO x aI bI dI eI aC bC dC eC aI' bI' dI' eI' aC' bC' dC' eC' : Nat}
    (hx : x ≤ Q8 m S nIO aI bI dI eI aC bC dC eC)
    (h1 : aI = aI' := by rfl) (h2 : bI = bI' := by rfl) (h3 : dI = dI' := by rfl) (h4 : eI = eI' := by rfl)
    (h5 : aC = aC' := by rfl) (h6 : bC = bC' := by rfl) (h7 : dC = dC' := by rfl) (h8 : eC = eC' := by rfl) :
    x ≤ Q8 m S nIO aI' bI' dI' eI' aC' bC' dC' eC' := h1 ▸ h2 ▸ h3 ▸ h4 ▸ h5 ▸ h6 ▸ h7 ▸ h8 ▸ hx
theorem maxAnsWords_mul_q4_q8 {m S nIO maxAnsW qB a b d e : Nat}
    (hW : maxAnsW ≤ nIO + 1) (hQ : qB ≤ Q4 m S a b d e) : maxAnsW * qB ≤ Q8 m S nIO a b d e a b d e :=
  Nat.le_trans (Nat.mul_le_mul hW hQ) q4_mul_nIO_add1

/-- Zero-`omega` lower bound on `min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b q_off)`. -/
theorem stepCostBudget_split_ge (S : Setup) (b : QueryBudget) (q_off : Nat) :
    let M_on := min b.q_on b.q_total; let M_off := min q_off b.q_total
    let L := Nat.log 2 (M_off + 2 * M_on + 1) + 5
    489000 * (M_on + 1) ^ 2 + 8192 * (M_off + M_on) * L ≤ min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b q_off) := by
  dsimp only; let M_on := min b.q_on b.q_total; let M_off := min q_off b.q_total; let L := Nat.log 2 (M_off + 2 * M_on + 1) + 5
  have hWire : (authMaxWireLen : Nat) = 8192 := rfl; have hLeadConst : 2 ^ 16 + 64 * (8192 - 32) = 587776 := rfl
  have hOnLe : M_on ≤ b.q_total := Nat.min_le_right _ _; have hOffLe : M_off ≤ b.q_total := Nat.min_le_right _ _
  refine Nat.le_min.2 ⟨?_, ?_⟩
  · unfold stepCostBudgetRAM; dsimp only; rw [hWire, hLeadConst]
    have hArgLe : M_off + 2 * M_on + 1 ≤ 3 * b.q_total + 1 := by
      have h1 : M_off + 2 * M_on ≤ b.q_total + 2 * b.q_total := Nat.add_le_add hOffLe (Nat.mul_le_mul_left 2 hOnLe)
      rw [show b.q_total + 2 * b.q_total = 3 * b.q_total by rw [show (3 : Nat) = 1 + 2 from rfl, Nat.add_mul, Nat.one_mul]] at h1
      exact Nat.add_le_add_right h1 1
    have hLBound : L ≤ 6 * (b.q_total + 1) := by
      have h1 : L ≤ 3 * b.q_total + 6 := Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.le_of_lt (Nat.log_lt_self 2 (Nat.succ_ne_zero _))) hArgLe) 5) (by rw [Nat.add_assoc])
      rw [Nat.mul_add, Nat.mul_one]; exact Nat.le_trans h1 (Nat.add_le_add_right (Nat.mul_le_mul_right b.q_total (Nat.le_of_sub_eq_zero rfl : 3 ≤ 6)) 6)
    have hSumBound : M_off + M_on ≤ 2 * (b.q_total + 1) :=
      Nat.le_trans (by rw [Nat.two_mul]; exact Nat.add_le_add hOffLe hOnLe) (Nat.mul_le_mul_left 2 (Nat.le_succ _))
    have hProd : (M_off + M_on) * L ≤ 12 * (b.q_total + 1) ^ 2 := by
      refine Nat.le_trans (Nat.mul_le_mul hSumBound hLBound) ?_
      rw [Nat.pow_two, Nat.mul_assoc 2, Nat.mul_left_comm (b.q_total + 1) 6, ← Nat.mul_assoc 2 6, ← Nat.mul_assoc 12]
    have h8192 : 8192 * (M_off + M_on) * L ≤ 98304 * (b.q_total + 1) ^ 2 := by
      rw [Nat.mul_assoc 8192]; refine Nat.le_trans (Nat.mul_le_mul_left 8192 hProd) ?_; rw [← Nat.mul_assoc]
    have hSum : 489000 * (M_on + 1) ^ 2 + 8192 * (M_off + M_on) * L ≤ 587776 * (b.q_total + 1) * (b.q_total + 1) := by
      refine Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left 489000 (Nat.pow_le_pow_left (Nat.add_le_add_right hOnLe 1) 2)) h8192) ?_
      rw [← Nat.add_mul, Nat.pow_two, Nat.mul_assoc 587776]; exact Nat.mul_le_mul_right _ (Nat.le_of_sub_eq_zero rfl : 489000 + 98304 ≤ 587776)
    exact Nat.le_trans hSum (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
  · unfold stepCostBudgetSplitRAM; dsimp only; rw [hWire, hLeadConst]
    have hLead : 489000 * (M_on + 1) ^ 2 ≤ 587776 * (M_on + 1) * (M_on + 1) := by
      rw [Nat.pow_two, Nat.mul_assoc 587776]; exact Nat.mul_le_mul_right _ (Nat.le_of_sub_eq_zero rfl : 489000 ≤ 587776)
    have hT4 : 8192 * (M_off + M_on) * L = 2 ^ 13 * (M_off + M_on) * ((Nat.log 2 (M_off + 2 * M_on + 1) + 1) + 4) := by dsimp only [L]; rw [Nat.add_assoc]; rfl
    exact Nat.le_trans (Nat.add_le_add (Nat.le_trans hLead (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) (Nat.le_of_eq hT4))
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

theorem stepCostBudget_split_ge_sumL (S : Setup) (b : QueryBudget) (q_off : Nat) :
    let M_on := min b.q_on b.q_total; let M_off := min q_off b.q_total
    let L := Nat.log 2 (M_off + 2 * M_on + 1) + 5
    489000 * (M_on + 1) ^ 2 + 8192 * ((M_off + M_on) * L) ≤ min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b q_off) := by
  dsimp only; have h := stepCostBudget_split_ge S b q_off; dsimp only at h; rw [Nat.mul_assoc 8192] at h; exact h

theorem pqxdhTimeH_mono_q_off (S : Setup) (b : QueryBudget) {q1 q2 : Nat} (hq : q1 ≤ q2) (T_A nIO : Nat) :
    pqxdhTimeH S b q1 T_A nIO ≤ pqxdhTimeH S b q2 T_A nIO := by
  have hSplit : stepCostBudgetSplitRAM S b q1 ≤ stepCostBudgetSplitRAM S b q2 := by
    unfold stepCostBudgetSplitRAM; dsimp only
    have hOff : min q1 b.q_total ≤ min q2 b.q_total := Nat.le_min.2 ⟨Nat.le_trans (Nat.min_le_left _ _) hq, Nat.min_le_right _ _⟩
    have hLog := Nat.log_mono_right (b := 2) (Nat.add_le_add_right (Nat.add_le_add_right hOff (2 * min b.q_on b.q_total)) 1)
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_left hOff _) 1))) _)
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right hOff _)) (Nat.add_le_add_right (Nat.add_le_add_right hLog 1) 4)))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hOff))) _) _
  have hc := Nat.le_min.2 ⟨Nat.min_le_left (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b q1), Nat.le_trans (Nat.min_le_right _ _) hSplit⟩
  unfold pqxdhTimeH ramTime; dsimp only
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 4
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left ramTimeK hc) _) _)) T_A) _) (Nat.mul_le_mul_right (nIO + 64) hc)

theorem pqxdhTimeH_le_pqxdhAddrBudget (S : Setup) (b : QueryBudget) (T_A nIO : Nat) :
    pqxdhTimeH S b b.q_ro T_A nIO ≤ pqxdhAddrBudget S b T_A nIO := pqxdhTimeH_mono_q_off S b (Nat.le_add_right _ _) T_A nIO

theorem pqxdhTimeH_ge_at (S : Setup) (b : QueryBudget) (q_off T_A nIO : Nat) :
    let c := min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b q_off)
    T_A + 4 * (2 ^ 16 * c) + c * nIO ≤ pqxdhTimeH S b q_off T_A nIO := by
  dsimp only; unfold pqxdhTimeH ramTime ramTimeK ramQueryIOK ramTime0 linkOverhead
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_left _ (Nat.le_add_right nIO 64))
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) T_A) (Nat.le_add_right _ _)

theorem pqxdhTimeH_ge (S : Setup) (b : QueryBudget) (T_A nIO : Nat) :
    let c := min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b b.q_ro)
    T_A + 4 * (2 ^ 16 * c) + c * nIO ≤ pqxdhTimeH S b b.q_ro T_A nIO := pqxdhTimeH_ge_at S b b.q_ro T_A nIO

theorem two_pqxdhTimeH_ge (S : Setup) (b : QueryBudget) (T_A nIO : Nat) :
    let c := min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b b.q_ro)
    2 * T_A + (8 * (2 ^ 16 * c) + 2 * c * nIO) ≤ 2 * pqxdhTimeH S b b.q_ro T_A nIO := by
  dsimp only; have h1 := pqxdhTimeH_ge S b T_A nIO; dsimp only at h1; rw [Nat.add_assoc T_A] at h1
  have h2 := Nat.mul_le_mul_left 2 h1; rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc 2 4, ← Nat.mul_assoc 2 _ nIO] at h2; exact h2

theorem pqxdhAddrBudget_lt_pow_w_sub_6 {S : Setup} {b : QueryBudget} {w T_A nIO : Nat}
    (hWin : RAMWordWindow w) (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO) :
    16 * pqxdhAddrBudget S b T_A nIO + nIO + 1 < 2 ^ (w - 6) := by
  have hLt : (16 * pqxdhAddrBudget S b T_A nIO + nIO + 1) * (w + 1) < 2 ^ w :=
    Nat.lt_of_lt_of_le (Nat.lt_pow_succ_log_self (Nat.lt_succ_self 1) _) (Nat.pow_le_pow_right (Nat.succ_pos 1) hOK)
  have hPow : 2 ^ w = 2 ^ (w - 6) * 2 ^ 6 := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_trans (Nat.le_of_sub_eq_zero rfl : 6 ≤ 64) hWin.1)]
  exact Nat.lt_of_mul_lt_mul_right (hPow ▸ Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_succ_of_le hWin.1)) hLt)

theorem dispatchOverhead_le_650 {w D_A : Nat} (hWin : RAMWordWindow w) (hFit : Fits w D_A) : dispatchOverhead D_A ≤ 650 := by
  unfold dispatchOverhead
  have hLog : Nat.log 2 (D_A + 1) ≤ w := Nat.le_trans (Nat.log_mono_right hFit) (Nat.le_of_eq (Nat.log_pow (Nat.lt_succ_self 1) w))
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (Nat.add_le_add_right (Nat.le_trans hLog hWin.2) 2)) 48) (Nat.le_of_sub_eq_zero rfl)

theorem wordsFor_le_div64_succ {w k : Nat} (hw : 64 ≤ w) : wordsFor w k ≤ k / 64 + 1 := by
  unfold wordsFor; have hwPos : 0 < w := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 63) hw
  have hw0 : w ≠ 0 := Nat.ne_of_gt hwPos; simp only [hw0, ↓reduceIte]
  exact Nat.le_trans (Nat.le_trans (Nat.div_le_div_right (Nat.sub_le (k + w) 1)) (Nat.le_of_eq (Nat.add_div_right k hwPos)))
    (Nat.add_le_add_right (Nat.div_le_div_left hw (Nat.zero_lt_succ 63)) 1)

theorem wordsFor_ramWireMin_le {w : Nat} (hw : 64 ≤ w) : wordsFor w ramWireMin ≤ 1025 := wordsFor_le_div64_succ hw

theorem div64_add1_le_of_pow18 {nIO : Nat} (hn : 2 ^ 18 ≤ nIO) : nIO / 64 + 1 ≤ nIO := by
  have h1 : 1 ≤ nIO / 64 := (Nat.le_div_iff_mul_le (Nat.zero_lt_succ 63)).2 (Nat.le_trans (Nat.le_of_sub_eq_zero rfl : 1 * 64 ≤ 2 ^ 18) hn)
  exact Nat.le_trans (by rw [Nat.two_mul]; exact Nat.add_le_add_left h1 _)
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_sub_eq_zero rfl : 2 ≤ 64)) (Nat.mul_div_le nIO 64))

theorem pow_sub_four_mul {w : Nat} (hw : 64 ≤ w) : 2 ^ (w - 4) * 16 = 2 ^ w := by
  rw [show 2 ^ (w - 4) * 16 = 2 ^ (w - 4) * 2 ^ 4 from rfl, ← Nat.pow_add, Nat.sub_add_cancel (Nat.le_trans (Nat.le_of_sub_eq_zero rfl : 4 ≤ 64) hw)]

theorem pow_sub_six_mul {w : Nat} (hw : 64 ≤ w) : 2 ^ (w - 6) * 4 = 2 ^ (w - 4) := by
  rw [show 2 ^ (w - 6) * 4 = 2 ^ (w - 6) * 2 ^ 2 from rfl, ← Nat.pow_add]; congr 1
  have h6 : 6 ≤ w := Nat.le_trans (Nat.le_of_sub_eq_zero rfl : 6 ≤ 64) hw
  exact Nat.add_right_cancel (m := 4) (by rw [Nat.add_assoc, show (2 : Nat) + 4 = 6 from rfl, Nat.sub_add_cancel h6, Nat.sub_add_cancel (Nat.le_trans (Nat.le_of_sub_eq_zero rfl : 4 ≤ 6) h6)])

theorem fits_and_wordsFor_of_le_nIO {S : Setup} {b : QueryBudget} {w T_A nIO k : Nat}
    (hWin : RAMWordWindow w) (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO) (hk : k ≤ nIO) :
    Fits w (k + (w - 1)) ∧ wordsFor w k + 1 ≤ 2 ^ (w - 4) := by
  have hSub6 := pqxdhAddrBudget_lt_pow_w_sub_6 hWin hOK
  have hKlt : k + 1 < 2 ^ (w - 6) := Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hk (Nat.le_add_left _ _)) 1) hSub6
  have hWle : w - 1 < 2 ^ (w - 6) := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le w 1) hWin.2)
    (Nat.lt_of_lt_of_le (Nat.le_of_sub_eq_zero rfl : 192 + 1 ≤ 2 ^ 58) (Nat.pow_le_pow_right (Nat.succ_pos 1) (Nat.sub_le_sub_right hWin.1 6)))
  have hSub4 : 2 ^ (w - 6) + 2 ^ (w - 6) ≤ 2 ^ (w - 4) := by
    rw [← Nat.mul_two, ← pow_sub_six_mul hWin.1]; exact Nat.mul_le_mul_left _ (Nat.le_of_sub_eq_zero rfl : 2 ≤ 4)
  refine ⟨?_, ?_⟩
  · show k + (w - 1) < 2 ^ w
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add (Nat.lt_of_le_of_lt (Nat.le_succ k) hKlt) hWle)
      (Nat.le_trans hSub4 (by rw [← pow_sub_four_mul hWin.1]; exact Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ 15)))
  · exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (wordsFor_le_div64_succ hWin.1) (Nat.add_le_add_right (Nat.div_le_self k 64) 1)) 1)
      (Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt hKlt) 1)
        (Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_of_lt (Nat.pow_pos (Nat.succ_pos 1))) _) hSub4))

theorem log2_le_L (M_off M_on : Nat) : Nat.log2 (M_off + M_on + 2) ≤ Nat.log 2 (M_off + 2 * M_on + 1) + 5 := by
  rw [Nat.log2_eq_log_two]
  have hLe : M_off + M_on + 2 ≤ 2 * (M_off + 2 * M_on + 1) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.two_mul M_off, Nat.mul_one]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.le_add_right _ _) (by rw [← Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ 3))) 2
  exact Nat.le_trans (Nat.le_trans (Nat.log_mono_right hLe) (by rw [Nat.mul_comm, Nat.log_mul_base (Nat.lt_succ_self 1) (Nat.succ_ne_zero _)]))
    (Nat.add_le_add_left (Nat.le_of_sub_eq_zero rfl : 1 ≤ 5) _)

theorem L_le_sumL_add_5 (M_off M_on : Nat) :
    let L := Nat.log 2 (M_off + 2 * M_on + 1) + 5; L ≤ (M_off + M_on) * L + 5 := by
  dsimp only
  by_cases h0 : M_off + M_on = 0
  · rw [Nat.eq_zero_of_add_eq_zero_right h0, Nat.eq_zero_of_add_eq_zero_left h0]
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.log_one_right]; exact Nat.le_refl 5
  · exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h0)) (Nat.le_add_right _ 5)

theorem five_mul_qEff_le_sumL (q_tot M_off M_on : Nat) :
    let L := Nat.log 2 (M_off + 2 * M_on + 1) + 5; 5 * min q_tot (M_off + M_on) ≤ (M_off + M_on) * L := by
  dsimp only; exact Nat.le_trans (Nat.mul_le_mul_left 5 (Nat.min_le_right _ _))
    (by rw [Nat.mul_comm 5]; exact Nat.mul_le_mul_left (M_off + M_on) (Nat.le_add_left 5 _))

theorem qEff_le_sumL (q_tot M_off M_on : Nat) :
    let L := Nat.log 2 (M_off + 2 * M_on + 1) + 5; min q_tot (M_off + M_on) ≤ (M_off + M_on) * L :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ 4)) (five_mul_qEff_le_sumL q_tot M_off M_on)

theorem dispatchOverhead_mul_qEff_q8 {w D_A M_on SumL nIO Q_eff : Nat}
    (hWin : RAMWordWindow w) (hFit : Fits w D_A) (hQ : Q_eff ≤ SumL) :
    dispatchOverhead D_A * (Q_eff + 1) ≤ Q8 M_on SumL nIO 0 0 0 0 0 0 650 650 :=
  Nat.le_trans (Nat.le_trans (Nat.mul_le_mul (dispatchOverhead_le_650 hWin hFit) (Nat.add_le_add_right hQ 1)) (by rw [Nat.mul_add, Nat.mul_one]))
    (q8_norm (q8_add (q8_of_S (Nat.le_refl (650 * SumL))) (q8_of_const (Nat.le_refl 650))))

theorem prim_codec_bounds :
    encStepBase primQuerySchema ≤ 200 ∧ encStepPerBit primQuerySchema = 16 ∧
    decStepBase primRespSchema ≤ 600 ∧ decStepPerBit primRespSchema = 14 ∧
    decHeapBase primRespSchema ≤ 50 ∧ decHeapPerBit primRespSchema = 1 :=
  ⟨Nat.le_of_sub_eq_zero rfl, rfl, Nat.le_of_sub_eq_zero rfl, rfl, Nat.le_of_sub_eq_zero rfl, rfl⟩

theorem keyInd_codec_bounds (S : Setup) :
    decStepBase (keyIndQuerySchema S) ≤ 2500 ∧ decStepPerBit (keyIndQuerySchema S) = 14 ∧
    decHeapBase (keyIndQuerySchema S) ≤ 100 ∧ decHeapPerBit (keyIndQuerySchema S) = 1 ∧
    encStepBase (keyIndQuerySchema S) ≤ 2500 ∧ encStepPerBit (keyIndQuerySchema S) = 16 ∧
    encStepBase keyIndRespSchema ≤ 2500 ∧ encStepPerBit keyIndRespSchema = 45 := by
  have h1 : decStepBase preKeyBundleInputSchema = 1670 := rfl; have h2 : decStepPerBit preKeyBundleInputSchema = 14 := rfl; have h3 : decHeapBase preKeyBundleInputSchema = 54 := rfl
  have h4 : decHeapPerBit preKeyBundleInputSchema = 1 := rfl; have h5 : encStepBase preKeyBundleInputSchema = 1640 := rfl; have h6 : encStepPerBit preKeyBundleInputSchema = 16 := rfl
  have h7 : decStepBase handshakeHdrSchema = 1484 := rfl; have h8 : decStepPerBit handshakeHdrSchema = 14 := rfl; have h9 : decHeapBase handshakeHdrSchema = 36 := rfl
  have h10 : decHeapPerBit handshakeHdrSchema = 1 := rfl; have h11 : encStepBase handshakeHdrSchema = 1580 := rfl; have h12 : encStepPerBit handshakeHdrSchema = 16 := rfl
  have h13 : decStepBase (sessionIdSchema S) = 192 := by simp only [sessionIdSchema, sessionIdBranches, decStepBase, WireCodecRT.decStepBaseBranches, List.length_cons, List.length_nil]; rfl
  have h14 : decStepPerBit (sessionIdSchema S) = 14 := by simp only [sessionIdSchema, sessionIdBranches, decStepPerBit, WireCodecRT.decStepPerBitBranches]; rfl
  have h15 : decHeapBase (sessionIdSchema S) = 17 := by simp only [sessionIdSchema, sessionIdBranches, decHeapBase, WireCodecRT.decHeapBaseBranches]; rfl
  have h16 : decHeapPerBit (sessionIdSchema S) = 0 := by simp only [sessionIdSchema, sessionIdBranches, decHeapPerBit, WireCodecRT.decHeapPerBitBranches]; rfl
  have h17 : encStepBase (sessionIdSchema S) = 76 := by simp only [sessionIdSchema, sessionIdBranches, encStepBase, WireCodecRT.encStepBaseBranches, List.length_cons, List.length_nil]; rfl
  have h18 : encStepPerBit (sessionIdSchema S) = 11 := by simp only [sessionIdSchema, sessionIdBranches, encStepPerBit, WireCodecRT.encStepPerBitBranches]; rfl
  have h19 : encStepBase drKeySchema = 58 := rfl; have h20 : encStepPerBit drKeySchema = 16 := rfl
  exact ⟨by simp only [keyIndQuerySchema, keyIndQueryBranches, decStepBase, WireCodecRT.decStepBaseBranches, h1, h7, h13, List.length_cons, List.length_nil]; exact Nat.le_of_sub_eq_zero rfl,
    by simp only [keyIndQuerySchema, keyIndQueryBranches, decStepPerBit, WireCodecRT.decStepPerBitBranches, h2, h8, h14]; rfl,
    by simp only [keyIndQuerySchema, keyIndQueryBranches, decHeapBase, WireCodecRT.decHeapBaseBranches, h3, h9, h15]; exact Nat.le_of_sub_eq_zero rfl,
    by simp only [keyIndQuerySchema, keyIndQueryBranches, decHeapPerBit, WireCodecRT.decHeapPerBitBranches, h4, h10, h16]; rfl,
    by simp only [keyIndQuerySchema, keyIndQueryBranches, encStepBase, WireCodecRT.encStepBaseBranches, h5, h11, h17, List.length_cons, List.length_nil]; exact Nat.le_of_sub_eq_zero rfl,
    by simp only [keyIndQuerySchema, keyIndQueryBranches, encStepPerBit, WireCodecRT.encStepPerBitBranches, h6, h12, h18]; rfl,
    by simp only [keyIndRespSchema, keyIndRespBranches, encStepBase, WireCodecRT.encStepBaseBranches, h5, h11, h19, List.length_cons, List.length_nil]; exact Nat.le_of_sub_eq_zero rfl,
    by simp only [keyIndRespSchema, keyIndRespBranches, encStepPerBit, WireCodecRT.encStepPerBitBranches, h6, h12, h20]; rfl⟩
theorem bytes_io_codec_bounds :
    decStepBase .bytes ≤ 100 ∧ decStepPerBit .bytes = 14 ∧ decHeapBase .bytes ≤ 10 ∧ decHeapPerBit .bytes = 1 ∧
    encStepBase .bytes ≤ 100 ∧ encStepPerBit .bytes = 16 ∧ decStepBase (.pair .bytes .bytes) ≤ 200 ∧
    decStepPerBit (.pair .bytes .bytes) = 14 ∧ decHeapBase (.pair .bytes .bytes) ≤ 20 ∧ decHeapPerBit (.pair .bytes .bytes) = 1 ∧
    encStepBase (.pair .bytes .bytes) ≤ 200 ∧ encStepPerBit (.pair .bytes .bytes) = 16 ∧
    decStepBase .bool ≤ 40 ∧ decStepPerBit .bool = 0 ∧ decHeapBase .bool ≤ 10 ∧ decHeapPerBit .bool = 0 :=
  ⟨Nat.le_of_sub_eq_zero rfl, rfl, Nat.le_of_sub_eq_zero rfl, rfl, Nat.le_of_sub_eq_zero rfl, rfl, Nat.le_of_sub_eq_zero rfl, rfl,
   Nat.le_of_sub_eq_zero rfl, rfl, Nat.le_of_sub_eq_zero rfl, rfl, Nat.le_of_sub_eq_zero rfl, rfl, Nat.le_of_sub_eq_zero rfl, rfl⟩

theorem drvLoopIterBaseHeap_keyInd_le {w n : Nat} (S : Setup) (hw : 64 ≤ w) :
    drvLoopIterBaseHeap w n (n + shcrRespMaxBits) (keyIndQuerySchema S) ≤ 2 * (n + 2 ^ 18) := by
  let nIO := n + 2 ^ 18; have hNLe : n ≤ nIO := Nat.le_add_right _ _
  have hNA : n + shcrRespMaxBits ≤ nIO := Nat.add_le_add_left (Nat.le_of_sub_eq_zero rfl : shcrRespMaxBits ≤ 2 ^ 18) n
  have hWN := Nat.le_trans (wordsFor_le_div64_succ hw) (Nat.add_le_add_right (Nat.div_le_div_right hNLe) 1)
  have hWAdvA := Nat.le_trans (wordsFor_le_div64_succ hw) (Nat.add_le_add_right (Nat.div_le_div_right hNA) 1)
  have hGC := keyInd_codec_bounds S; unfold drvLoopIterBaseHeap decHeapBound; rw [hGC.2.2.2.1, Nat.one_mul]
  have hW2 : wordsFor w n + wordsFor w (n + shcrRespMaxBits) + 100 ≤ nIO := by
    have h1 : wordsFor w n + wordsFor w (n + shcrRespMaxBits) ≤ 2 * (nIO / 64) + 2 := Nat.le_trans (Nat.add_le_add hWN hWAdvA) (by rw [add2_regroup, ← Nat.two_mul])
    refine Nat.le_trans (Nat.add_le_add_right h1 100) ?_; rw [Nat.add_assoc]
    have hC102 : 102 ≤ 62 * (nIO / 64) := Nat.le_trans (Nat.le_of_sub_eq_zero rfl : 102 ≤ 62 * (2 ^ 18 / 64)) (Nat.mul_le_mul_left 62 (Nat.div_le_div_right (Nat.le_add_left (2 ^ 18) n)))
    refine Nat.le_trans (Nat.add_le_add_left hC102 _) ?_; rw [← Nat.add_mul]; exact Nat.mul_div_le nIO 64
  rw [← Nat.add_assoc (wordsFor w n), Nat.add_right_comm (wordsFor w n + _) n, Nat.add_right_comm (wordsFor w n) _ (wordsFor w (n + shcrRespMaxBits)), Nat.two_mul]
  exact Nat.add_le_add (Nat.le_trans (Nat.add_le_add_left hGC.2.2.1 _) hW2) hNLe
theorem drvLoopIterBaseBulk_keyInd_le {w n : Nat} (hw : 64 ≤ w) :
    drvLoopIterBaseBulk w n (n + shcrRespMaxBits) ≤ 2 * (n + 2 ^ 18) := by
  let nIO := n + 2 ^ 18; have hDiv1 := div64_add1_le_of_pow18 (Nat.le_add_left (2 ^ 18) n)
  have hW : ∀ k, k ≤ nIO → wordsFor w k ≤ nIO := fun k hk => Nat.le_trans (Nat.le_trans (wordsFor_le_div64_succ hw) (Nat.add_le_add_right (Nat.div_le_div_right hk) 1)) hDiv1
  unfold drvLoopIterBaseBulk; rw [Nat.two_mul]
  exact Nat.add_le_add (hW n (Nat.le_add_right _ _)) (hW _ (Nat.add_le_add_left (Nat.le_of_sub_eq_zero rfl : shcrRespMaxBits ≤ 2 ^ 18) n))
theorem drvLoopIterBaseSteps_keyInd_le {w n : Nat} (S : Setup) {p : FProg} {handleId hLoc : Nat}
    (hw : 64 ≤ w) (hLocEq : (p[handleId]?.map FFunc.nLocals).getD 0 ≤ hLoc) :
    drvLoopIterBaseSteps w n (n + shcrRespMaxBits) p handleId (keyIndQuerySchema S) keyIndRespSchema ≤ 80 * (n + 2 ^ 18) + (7600 + hLoc) := by
  let nIO := n + 2 ^ 18; have hNLe : n ≤ nIO := Nat.le_add_right _ _
  have hNA : n + shcrRespMaxBits ≤ nIO := Nat.add_le_add_left (Nat.le_of_sub_eq_zero rfl : shcrRespMaxBits ≤ 2 ^ 18) n
  have hWAdvA : wordsFor w (n + shcrRespMaxBits) ≤ nIO := Nat.le_trans (Nat.le_trans (wordsFor_le_div64_succ hw) (Nat.add_le_add_right (Nat.div_le_div_right hNA) 1)) (div64_add1_le_of_pow18 (Nat.le_add_left _ _))
  have hGC := keyInd_codec_bounds S; unfold drvLoopIterBaseSteps drvDecodeSteps drvEncodeAnsSteps
  rw [hGC.2.1, hGC.2.2.2.2.2.1, hGC.2.2.2.2.2.2.2]
  have h1 : 1 + decStepBase (keyIndQuerySchema S) + 14 * n ≤ 14 * nIO + 2501 := by rw [Nat.add_comm _ (14 * n)]; exact Nat.add_le_add (Nat.mul_le_mul_left 14 hNLe) (Nat.add_le_add_left hGC.1 1)
  have h3 : 5 * wordsFor w (n + shcrRespMaxBits) + 12 + encStepBase (keyIndQuerySchema S) + 16 * n + encStepBase keyIndRespSchema + 45 * (n + shcrRespMaxBits) ≤ 66 * nIO + 5012 := by
    refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hWAdvA) 12) hGC.2.2.2.2.1) (Nat.mul_le_mul_left 16 hNLe)) hGC.2.2.2.2.2.2.1) (Nat.mul_le_mul_left 45 hNA)) ?_
    rw [Nat.add_assoc (5 * nIO) 12 2500, Nat.add_right_comm (5 * nIO) (12 + 2500) (16 * nIO), Nat.add_assoc (5 * nIO + 16 * nIO) (12 + 2500) 2500, Nat.add_right_comm (5 * nIO + 16 * nIO) _ (45 * nIO), ← Nat.add_mul 5 16 nIO, ← Nat.add_mul (5 + 16) 45 nIO]
  have hRHS : 32 + (14 * nIO + 2501) + hLoc + (66 * nIO + 5012) = 80 * nIO + (7545 + hLoc) := by
    rw [Nat.add_comm 32 (14 * nIO + 2501), Nat.add_assoc (14 * nIO) 2501 32, Nat.add_assoc (14 * nIO) (2501 + 32) hLoc, add2_regroup (14 * nIO) (2501 + 32 + hLoc) (66 * nIO) 5012, ← Nat.add_mul 14 66 nIO, Nat.add_right_comm (2501 + 32) hLoc 5012]
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left h1 32) hLocEq) h3) (Nat.le_trans (Nat.le_of_eq hRHS) (Nat.add_le_add_left (Nat.add_le_add_right (Nat.le_of_sub_eq_zero rfl : 7545 ≤ 7600) _) _))

section Driver1Dom
variable {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW} {In Out St : Type}
  [BitCodec In] [BitCodec Out] [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]

/-- Bounds `D.layout.frameBase` in `Q8` from `D.prog.size`, `totalInstrs D.prog`, and `D.callDepth`. -/
theorem driver1_frameBase_q8 {w n_adv n_in Q_A stepB bulkB qB heapB : Nat} {ansBG : G.Domain → Nat} {ansBW : W.Domain → Nat}
    {init : In → OracleComp (unifSpec + W) St} {handle : St → (q : G.Domain) → OracleComp (unifSpec + W) (G.Range q × St)}
    {finish : St → Bool → OracleComp (unifSpec + W) Out} (D : FunDriver1Spec G W w n_adv n_in Q_A stepB bulkB qB heapB ansBG ansBW init handle finish)
    {M_on SumL nIO sizeCap instrCap cdA cdB cdD cdE : Nat} (hSize : D.prog.size ≤ sizeCap) (hInstrs : totalInstrs D.prog ≤ instrCap) (hCD : D.callDepth ≤ Q4 M_on SumL cdA cdB cdD cdE) :
    D.layout.frameBase ≤ Q8 M_on SumL nIO 0 0 0 0 (3 * cdA) (3 * cdB) (22 + sizeCap + 4 * instrCap + 3 * cdD) (3 * cdE) := by
  change 16 + 0 + D.prog.size + 4 * totalInstrs D.prog + 3 * (D.callDepth + 2) ≤ _
  generalize D.prog.size = ps at hSize ⊢; generalize totalInstrs D.prog = ti at hInstrs ⊢; generalize D.callDepth = cd at hCD ⊢
  rw [Nat.add_zero, Nat.mul_add 3 cd 2]
  have hBase : 16 + ps + 4 * ti + 6 ≤ 22 + sizeCap + 4 * instrCap := by
    rw [Nat.add_assoc 16 ps (4 * ti), Nat.add_right_comm 16 (ps + 4 * ti) 6, show 16 + 6 = 22 from rfl, Nat.add_assoc 22 sizeCap (4 * instrCap)]
    exact Nat.add_le_add_left (Nat.add_le_add hSize (Nat.mul_le_mul_left 4 hInstrs)) 22
  rw [show 16 + ps + 4 * ti + (3 * cd + 3 * 2) = (16 + ps + 4 * ti + 6) + 3 * cd by rw [Nat.add_comm (3 * cd) (3 * 2), ← Nat.add_assoc]]
  exact q8_norm (q8_add (q8_of_const hBase) (q8_of_c (q4_scale hCD))) (h5 := by rw [Nat.zero_add]) (h6 := by rw [Nat.zero_add]) (h7 := rfl) (h8 := by rw [Nat.zero_add])

/-- Generic 1-stage `Driver1` domination helper closing `hBootLenB`, `hFitAddr`, `hTime`, and `hD` in one lemma. -/
theorem driver1_time_and_addr_ok {S : Setup} {b : QueryBudget} {w n_adv n_in T_A D_A nIO Q_eff stepB bulkB qB heapB : Nat}
    {ansBG : G.Domain → Nat} {ansBW : W.Domain → Nat}
    {init : In → OracleComp (unifSpec + W) St} {handle : St → (q : G.Domain) → OracleComp (unifSpec + W) (G.Range q × St)}
    {finish : St → Bool → OracleComp (unifSpec + W) Out} (dOut : Out)
    (D : FunDriver1Spec G W w n_adv n_in Q_eff stepB bulkB qB heapB ansBG ansBW init handle finish)
    (hWin : RAMWordWindow w) (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO)
    {bootCap wMinCap sizeCap instrCap outEncCap sfAI sfBI sfDI sfEI sfAC sfBC sfDC sfEC bbAI bbBI bbDI bbEI bbAC bbBC bbDC bbEC aqAI aqBI aqDI aqEI aqAC aqBC aqDC aqEC dqAI dqBI dqDI dqEI dqAC dqBC dqDC dqEC maAI maBI maDI maEI maAC maBC maDC maEC : Nat}
    (hBoot : bootLen D.prog ≤ bootCap) (hBootLt : bootCap < 2 ^ 32) (hWMin : wordsFor w n_in ≤ wMinCap)
    (hSize : D.prog.size ≤ sizeCap) (hInstrs : totalInstrs D.prog ≤ instrCap) (hOutEnc : (BitCodec.encode dOut).length ≤ outEncCap)
    (hDescCap : 1312 * instrCap + 1000 * sizeCap + 2 ^ 20 + outEncCap ≤ 2 ^ 27)
    (hSF : D.stepFuel ≤ Q8 (min b.q_on b.q_total) ((min b.q_ro b.q_total + min b.q_on b.q_total) * (Nat.log 2 (min b.q_ro b.q_total + 2 * min b.q_on b.q_total + 1) + 5)) nIO sfAI sfBI sfDI sfEI sfAC sfBC sfDC sfEC)
    (hBB : D.bulkBound ≤ Q8 (min b.q_on b.q_total) ((min b.q_ro b.q_total + min b.q_on b.q_total) * (Nat.log 2 (min b.q_ro b.q_total + 2 * min b.q_on b.q_total + 1) + 5)) nIO bbAI bbBI bbDI bbEI bbAC bbBC bbDC bbEC)
    (hAnsQ : D.maxAnsWords * D.qB ≤ Q8 (min b.q_on b.q_total) ((min b.q_ro b.q_total + min b.q_on b.q_total) * (Nat.log 2 (min b.q_ro b.q_total + 2 * min b.q_on b.q_total + 1) + 5)) nIO aqAI aqBI aqDI aqEI aqAC aqBC aqDC aqEC)
    (hDispQ : dispatchOverhead D_A * (Q_eff + 1) ≤ Q8 (min b.q_on b.q_total) ((min b.q_ro b.q_total + min b.q_on b.q_total) * (Nat.log 2 (min b.q_ro b.q_total + 2 * min b.q_on b.q_total + 1) + 5)) nIO dqAI dqBI dqDI dqEI dqAC dqBC dqDC dqEC)
    (hAddr : D.layout.frameBase + D.maxAddr ≤ Q8 (min b.q_on b.q_total) ((min b.q_ro b.q_total + min b.q_on b.q_total) * (Nat.log 2 (min b.q_ro b.q_total + 2 * min b.q_on b.q_total + 1) + 5)) nIO maAI maBI maDI maEI maAC maBC maDC maEC)
    (hT_aI : 161 * sfAI + 16 * bbAI + aqAI + dqAI ≤ 489000) (hT_bI : 161 * sfBI + 16 * bbBI + aqBI + dqBI ≤ 978000)
    (hT_dI : 161 * sfDI + 16 * bbDI + aqDI + dqDI ≤ 489000) (hT_eI : 161 * sfEI + 16 * bbEI + aqEI + dqEI ≤ 8192)
    (hT_aC : 161 * sfAC + 16 * bbAC + aqAC + dqAC ≤ 128188416000) (hT_bC : 161 * sfBC + 16 * bbBC + aqBC + dqBC ≤ 256376832000)
    (hT_dC : bootCap + (12 * wMinCap + 39) + (161 * sfDC + 16 * bbDC + aqDC + dqDC) ≤ 128188416000) (hT_eC : 161 * sfEC + 16 * bbEC + aqEC + dqEC ≤ 2147483648)
    (hM_aI : maAI ≤ 978000) (hM_bI : maBI ≤ 1956000) (hM_dI : maDI ≤ 978000) (hM_eI : maEI ≤ 16384)
    (hM_aC : maAC ≤ 256376832000) (hM_bC : maBC ≤ 512753664000) (hM_dC : maDC ≤ 256376832000) (hM_eC : maEC ≤ 4294967296) :
    bootLen D.prog < 2 ^ 32 ∧ Fits w (2 ^ (w - 4) + D.layout.frameBase + D.maxAddr) ∧
    bootLen D.prog + (12 * wordsFor w n_in + 39) + T_A + D.budgetB + dispatchOverhead D_A * (Q_eff + 1) ≤ pqxdhTimeH S b b.q_ro T_A nIO ∧
    ramLinkFactor * D_A + 1312 * totalInstrs D.prog + 1000 * D.prog.size + 2 ^ 20 + (BitCodec.encode dOut).length ≤ pqxdhDescH (2 ^ 27) D_A := by
  let c := min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b b.q_ro); have hCGe := stepCostBudget_split_ge_sumL S b b.q_ro; dsimp only at hCGe
  have hTime : bootLen D.prog + (12 * wordsFor w n_in + 39) + T_A + D.budgetB + dispatchOverhead D_A * (Q_eff + 1) ≤ pqxdhTimeH S b b.q_ro T_A nIO := by
    have hPre := Nat.add_le_add hBoot (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hWMin) 39)
    have hNonTA : (bootLen D.prog + (12 * wordsFor w n_in + 39)) + (D.budgetB + dispatchOverhead D_A * (Q_eff + 1)) ≤ 4 * (2 ^ 16 * c) + c * nIO := by
      unfold FunDriver1Spec.budgetB
      refine Nat.le_trans (q8_add (q8_of_const hPre) (q8_add (q8_add (q8_add (q8_scale hSF) (q8_scale hBB)) hAnsQ) hDispQ)) ?_
      exact q8_le_c_budget1 hCGe (by rw [Nat.zero_add]; exact hT_aI) (by rw [Nat.zero_add]; exact hT_bI) (by rw [Nat.zero_add]; exact hT_dI) (by rw [Nat.zero_add]; exact hT_eI) (by rw [Nat.zero_add]; exact hT_aC) (by rw [Nat.zero_add]; exact hT_bC) hT_dC (by rw [Nat.zero_add]; exact hT_eC)
    rw [show bootLen D.prog + (12 * wordsFor w n_in + 39) + T_A + D.budgetB + dispatchOverhead D_A * (Q_eff + 1) = T_A + ((bootLen D.prog + (12 * wordsFor w n_in + 39)) + (D.budgetB + dispatchOverhead D_A * (Q_eff + 1))) by rw [Nat.add_assoc (bootLen D.prog + _ + T_A), Nat.add_comm (bootLen D.prog + _) T_A, Nat.add_assoc T_A]]
    have hGe := pqxdhTimeH_ge S b T_A nIO; dsimp only at hGe; rw [Nat.add_assoc T_A] at hGe; exact Nat.le_trans (Nat.add_le_add_left hNonTA T_A) hGe
  have hFitAddr : Fits w (2 ^ (w - 4) + D.layout.frameBase + D.maxAddr) := by
    have hAddrSmall : D.layout.frameBase + D.maxAddr < 2 ^ (w - 4) :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_trans (Nat.le_trans hAddr (q8_le_c_budget hCGe hM_aI hM_bI hM_dI hM_eI hM_aC hM_bC hM_dC hM_eC)) (Nat.le_trans (Nat.le_add_left _ (2 * T_A)) (two_pqxdhTimeH_ge S b T_A nIO)))
        (Nat.le_trans (Nat.mul_le_mul_left 2 (pqxdhTimeH_le_pqxdhAddrBudget S b T_A nIO)) (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_sub_eq_zero rfl : 2 ≤ 16)) (Nat.le_trans (Nat.le_add_right _ nIO) (Nat.le_add_right _ 1)))))
        (Nat.lt_of_lt_of_le (pqxdhAddrBudget_lt_pow_w_sub_6 hWin hOK) (by rw [← pow_sub_six_mul hWin.1]; exact Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ 3)))
    show 2 ^ (w - 4) + D.layout.frameBase + D.maxAddr < 2 ^ w; rw [Nat.add_assoc]
    refine Nat.lt_of_lt_of_le (Nat.add_lt_add_left hAddrSmall (2 ^ (w - 4))) ?_; rw [← Nat.mul_two, ← pow_sub_four_mul hWin.1]; exact Nat.mul_le_mul_left _ (Nat.le_of_sub_eq_zero rfl : 2 ≤ 16)
  have hD : ramLinkFactor * D_A + 1312 * totalInstrs D.prog + 1000 * D.prog.size + 2 ^ 20 + (BitCodec.encode dOut).length ≤ pqxdhDescH (2 ^ 27) D_A := by
    unfold pqxdhDescH; rw [Nat.add_assoc (ramLinkFactor * D_A), Nat.add_assoc (ramLinkFactor * D_A), Nat.add_assoc (ramLinkFactor * D_A), Nat.add_assoc (ramLinkFactor * D_A)]
    exact Nat.add_le_add_left (Nat.le_trans (Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 1312 hInstrs) (Nat.mul_le_mul_left 1000 hSize)) _) hOutEnc) hDescCap) (Nat.le_add_right (2 ^ 27) ramComposeD)) _
  exact ⟨Nat.lt_of_le_of_lt hBoot hBootLt, hFitAddr, hTime, hD⟩
end Driver1Dom

/-! ## Section 3: Adversary Query-Tightening, Split `QueryCostWithin`, & `capTargetQueries` -/

section QueryTight
variable {ι : Type} {spec : OracleSpec.{0, 0} ι}

theorem queryBind_eq_query_bind {α : Type} (q : spec.Domain) (k : spec.Range q → OracleComp spec α) :
    OracleComp.queryBind q k = ((liftM (spec.query q) : OracleComp spec _) >>= k) := rfl
theorem simulateQ_queryBind' {m : Type → Type} [Monad m] {α : Type} (impl : QueryImpl spec m)
    (q : spec.Domain) (k : spec.Range q → OracleComp spec α) :
    simulateQ impl (OracleComp.queryBind q k) = impl q >>= fun r => simulateQ impl (k r) := rfl
theorem mem_support_map_iff' {α β : Type} (f : α → β) (mx : OracleComp spec α) (y : β) :
    y ∈ support (f <$> mx) ↔ ∃ a ∈ support mx, f a = y := by
  rw [map_eq_bind_pure_comp, mem_support_bind_iff]; simp only [Function.comp_def, mem_support_pure_iff, eq_comm]
theorem isQueryBoundP_queryBind_iff {α : Type} {P : ι → Prop} [DecidablePred P] (q : spec.Domain) (k : spec.Range q → OracleComp spec α) (n : Nat) :
    OracleComp.IsQueryBoundP (OracleComp.queryBind q k) P n ↔
      (¬ P q ∨ 0 < n) ∧ ∀ u, OracleComp.IsQueryBoundP (k u) P (if P q then n - 1 else n) := by
  rw [queryBind_eq_query_bind]; exact OracleComp.isQueryBoundP_query_bind_iff (p := P) q k n
theorem isQueryBoundP_min {α : Type} {P : ι → Prop} [DecidablePred P] {mx : OracleComp spec α} {n1 n2 : Nat}
    (h1 : mx.IsQueryBoundP P n1) (h2 : mx.IsQueryBoundP P n2) : mx.IsQueryBoundP P (min n1 n2) := by
  by_cases h : n1 ≤ n2
  · rw [Nat.min_eq_left h]; exact h1
  · rw [Nat.min_eq_right (Nat.le_of_not_le h)]; exact h2
theorem isQueryBoundP_pure {α : Type} {P : spec.Domain → Prop} [DecidablePred P] {n : Nat} (a : α) :
    (pure a : OracleComp spec α).IsQueryBoundP P n := by
  change OracleComp.IsQueryBoundP (PFunctor.FreeM.pure a : OracleComp spec α) P n; simp [OracleComp.IsQueryBoundP]

theorem isQueryBoundP_mono_pred {α : Type} {P Q : ι → Prop} [DecidablePred P] [DecidablePred Q] (hImp : ∀ q, P q → Q q) :
    ∀ (mx : OracleComp spec α) (n : Nat), mx.IsQueryBoundP Q n → mx.IsQueryBoundP P n
  | .pure _, _, _ => by simp [OracleComp.IsQueryBoundP]
  | .queryBind q k, n, h => by
      rw [isQueryBoundP_queryBind_iff] at h ⊢
      by_cases hP : P q
      · have hQ := hImp q hP; simp only [hP, hQ, not_true_eq_false, false_or, ↓reduceIte] at h ⊢
        exact ⟨h.1, fun u => isQueryBoundP_mono_pred hImp (k u) (n - 1) (h.2 u)⟩
      · simp only [hP, not_false_eq_true, true_or, true_and, ↓reduceIte]; intro u
        by_cases hQ : Q q
        · simp only [hQ, not_true_eq_false, false_or, ↓reduceIte] at h; exact isQueryBoundP_mono_pred hImp (k u) n (OracleComp.IsQueryBoundP.mono (h.2 u) (Nat.sub_le n 1))
        · simp only [hQ, ↓reduceIte] at h; exact isQueryBoundP_mono_pred hImp (k u) n (h.2 u)
theorem isQueryBoundP_map {α β : Type} {P : ι → Prop} [DecidablePred P] (f : α → β) :
    ∀ {mx : OracleComp spec α} {rem : Nat}, mx.IsQueryBoundP P rem → (f <$> mx).IsQueryBoundP P rem
  | .pure _, _, _ => by simp [OracleComp.IsQueryBoundP]
  | .queryBind q k, rem, h => by
      change (OracleComp.queryBind q (fun u => f <$> k u)).IsQueryBoundP P rem
      rw [isQueryBoundP_queryBind_iff] at h ⊢; exact ⟨h.1, fun u => isQueryBoundP_map f (h.2 u)⟩
theorem isQueryBoundP_map_inv {α β : Type} {P : ι → Prop} [DecidablePred P] (f : α → β) :
    ∀ (mx : OracleComp spec α) (rem : Nat), (f <$> mx).IsQueryBoundP P rem → mx.IsQueryBoundP P rem
  | .pure _, _, _ => by simp [OracleComp.IsQueryBoundP]
  | .queryBind q k, rem, hQB => by
      change (OracleComp.queryBind q (fun u => f <$> k u)).IsQueryBoundP P rem at hQB
      rw [isQueryBoundP_queryBind_iff] at hQB ⊢; exact ⟨hQB.1, fun u => isQueryBoundP_map_inv f (k u) _ (hQB.2 u)⟩

theorem isQueryBoundP_bind_zero_right {α β : Type} {m : OracleComp (unifSpec + spec) α} {k : α → OracleComp (unifSpec + spec) β} {rem : Nat}
    (hm0 : m.IsQueryBoundP (fun q => q.isRight = true) 0) (hBind : (m >>= k).IsQueryBoundP (fun q => q.isRight = true) rem)
    {a : α} (ha : a ∈ support m) : (k a).IsQueryBoundP (fun q => q.isRight = true) rem := by
  induction m with
  | pure x => change a ∈ support (pure x) at ha; rw [mem_support_pure_iff] at ha; rw [ha]; change (pure x >>= k).IsQueryBoundP _ rem at hBind; rw [pure_bind] at hBind; exact hBind
  | queryBind u f ih =>
      change (OracleComp.queryBind u (fun v => f v >>= k)).IsQueryBoundP _ rem at hBind; rw [isQueryBoundP_queryBind_iff] at hm0 hBind
      cases u with
      | inl _ => simp only [Sum.isRight, Bool.false_eq_true, not_false_eq_true, true_or, true_and, ↓reduceIte] at hm0 hBind; rw [PFunctor.FreeM.mem_support_liftBind] at ha; rcases ha with ⟨v, hv⟩; exact ih v (hm0 v) (hBind v) hv
      | inr _ => simp only [Sum.isRight, not_true_eq_false, false_or, ↓reduceIte] at hm0; exact absurd hm0.1 (Nat.not_lt_zero 0)
theorem isQueryBoundP_bind_zero {α β : Type} {m : OracleComp (unifSpec + spec) α} {k : α → OracleComp (unifSpec + spec) β}
    (hm0 : m.IsQueryBoundP (fun q => q.isRight = true) 0) (hk0 : ∀ a, (k a).IsQueryBoundP (fun q => q.isRight = true) 0) :
    (m >>= k).IsQueryBoundP (fun q => q.isRight = true) 0 := by
  induction m with
  | pure x => change (pure x >>= k).IsQueryBoundP _ 0; rw [pure_bind]; exact hk0 x
  | queryBind u f ih =>
      change (OracleComp.queryBind u (fun v => f v >>= k)).IsQueryBoundP _ 0; rw [isQueryBoundP_queryBind_iff] at hm0 ⊢
      cases u with
      | inl _ => simp only [Sum.isRight, Bool.false_eq_true, not_false_eq_true, true_or, true_and, ↓reduceIte] at hm0 ⊢; intro v; exact ih v (hm0 v)
      | inr _ => simp only [Sum.isRight, not_true_eq_false, false_or, ↓reduceIte] at hm0; exact absurd hm0.1 (Nat.not_lt_zero 0)

/-- Lifts a `Bool` predicate on `W.Domain` to `(unifSpec + W).Domain`. -/
@[expose] def rightPred (p : ι → Bool) : (Nat ⊕ ι) → Bool
  | .inl _ => false
  | .inr w => p w

variable [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

theorem simulateQ_restrictAnsAt_queryBind_inl (ansB : spec.Domain → Nat) {α : Type}
    (u : unifSpec.Domain) (k : (unifSpec + spec).Range (.inl u) → OracleComp (unifSpec + spec) α) :
    simulateQ (restrictAnsAt (spec := spec) ansB) (OracleComp.queryBind (.inl u) k) =
      OracleComp.queryBind (spec := unifSpec + specAnsAt spec ansB) (.inl u) (fun v => simulateQ (restrictAnsAt (spec := spec) ansB) (k v)) := rfl
theorem simulateQ_restrictAnsAt_queryBind_inr (ansB : spec.Domain → Nat) {α : Type}
    (q : spec.Domain) (k : (unifSpec + spec).Range (.inr q) → OracleComp (unifSpec + spec) α) :
    simulateQ (restrictAnsAt (spec := spec) ansB) (OracleComp.queryBind (.inr q) k) =
      OracleComp.queryBind (spec := unifSpec + specAnsAt spec ansB) (.inr q) (fun a => simulateQ (restrictAnsAt (spec := spec) ansB) (k a.1)) := by
  change (Subtype.val <$> query (spec := unifSpec + specAnsAt spec ansB) (.inr q)) >>= (fun v => simulateQ (restrictAnsAt (spec := spec) ansB) (k v)) = _
  rw [map_eq_bind_pure_comp, bind_assoc]; rfl
theorem mem_support_of_restrictAnsAt (ansB : spec.Domain → Nat) {α : Type} :
    ∀ {m : OracleComp (unifSpec + spec) α} {x : α}, x ∈ support (simulateQ (restrictAnsAt (spec := spec) ansB) m) → x ∈ support m
  | .pure _, _, hx => by simpa using hx
  | .queryBind (.inl u) k, x, hx => by rw [simulateQ_restrictAnsAt_queryBind_inl, PFunctor.FreeM.mem_support_liftBind] at hx; rcases hx with ⟨v, hv⟩; exact PFunctor.FreeM.mem_support_liftBind.mpr ⟨v, mem_support_of_restrictAnsAt ansB hv⟩
  | .queryBind (.inr q) k, x, hx => by rw [simulateQ_restrictAnsAt_queryBind_inr, PFunctor.FreeM.mem_support_liftBind] at hx; rcases hx with ⟨a, ha⟩; exact PFunctor.FreeM.mem_support_liftBind.mpr ⟨a.1, mem_support_of_restrictAnsAt ansB ha⟩

theorem isQueryBoundP_restrictAnsAt_pred (ansB : spec.Domain → Nat) (p : spec.Domain → Bool) {α : Type} :
    ∀ (mx : OracleComp (unifSpec + spec) α) (rem : Nat),
      mx.IsQueryBoundP (fun q => rightPred p q = true) rem →
      (simulateQ (restrictAnsAt (spec := spec) ansB) mx).IsQueryBoundP (fun q => rightPred p q = true) rem
  | .pure _, _, _ => by simp [OracleComp.IsQueryBoundP]
  | .queryBind (.inl u) k, rem, hQB => by
      rw [simulateQ_restrictAnsAt_queryBind_inl, isQueryBoundP_queryBind_iff]; rw [isQueryBoundP_queryBind_iff] at hQB
      simp only [rightPred, Bool.false_eq_true, not_false_eq_true, true_or, true_and, ↓reduceIte] at hQB ⊢
      intro v; exact isQueryBoundP_restrictAnsAt_pred ansB p (k v) rem (hQB v)
  | .queryBind (.inr q) k, rem, hQB => by
      rw [simulateQ_restrictAnsAt_queryBind_inr, isQueryBoundP_queryBind_iff]; rw [isQueryBoundP_queryBind_iff] at hQB
      exact ⟨hQB.1, fun a => isQueryBoundP_restrictAnsAt_pred ansB p (k a.1) _ (hQB.2 a.1)⟩
theorem isQueryBoundP_restrictAnsAt (ansB : spec.Domain → Nat) {α : Type} (mx : OracleComp (unifSpec + spec) α) (rem : Nat)
    (hQB : mx.IsQueryBoundP (fun q => q.isRight = true) rem) :
    (simulateQ (restrictAnsAt (spec := spec) ansB) mx).IsQueryBoundP (fun q => q.isRight = true) rem :=
  isQueryBoundP_mono_pred (fun q hq => by cases q <;> simp [rightPred] at hq ⊢) _ _
    (isQueryBoundP_restrictAnsAt_pred ansB (fun _ => true) mx rem (isQueryBoundP_mono_pred (fun q hq => by cases q <;> simp [rightPred] at hq ⊢) _ _ hQB))
theorem isQueryBoundP_restrictAnsAt_of_coupledOnAns_right {ansBW : spec.Domain → Nat}
    {P : (unifSpec + specAnsAt spec ansBW).Domain → Prop} [DecidablePred P] {α β : Type}
    {m₁ : OracleComp (unifSpec + spec) α} {m₂ : OracleComp (unifSpec + spec) β} {R : α → β → Prop} {rem : Nat}
    (hCoup : CoupledOnAns (W := spec) ansBW m₁ m₂ R)
    (hB₂ : (simulateQ (restrictAnsAt (spec := spec) ansBW) m₂).IsQueryBoundP P rem) :
    (simulateQ (restrictAnsAt (spec := spec) ansBW) m₁).IsQueryBoundP P rem := by
  rcases hCoup with ⟨c, hC1, hC2, _⟩; rw [hC2, simulateQ_map] at hB₂; rw [hC1, simulateQ_map]
  exact isQueryBoundP_map Prod.fst (isQueryBoundP_map_inv Prod.snd _ rem hB₂)

private theorem ramStep_nonQuery_info {r w : Nat} {p : RAMProgram r} {c : RAMCfg r} (hNotQ : ∀ a b d e, p[c.pc]? ≠ some (.query a b d e)) :
    (ramStep (spec := spec) w RAMMacros.none p c).IsQueryBoundP (fun q => q.isRight = true) 0 ∧
    ∀ x ∈ support (ramStep (spec := spec) w RAMMacros.none p c), match x with | .next c' | .halt _ c' => c'.queries = c.queries | .fault => True := by
  unfold ramStep
  cases hp : p[c.pc]? with
  | none => exact ⟨by simp [OracleComp.IsQueryBoundP], fun x hx => by simp only [mem_support_pure_iff] at hx; rw [hx]; trivial⟩
  | some instr =>
      cases instr with
      | query a b d e => exact absurd hp (hNotQ a b d e)
      | rand _ _ =>
          dsimp only; refine ⟨isQueryBoundP_bind_zero ((isQueryBoundP_queryBind_iff (spec := unifSpec + spec) (Sum.inl _) _ 0).2 ⟨Or.inl (by simp [Sum.isRight]), fun _ => isQueryBoundP_pure _⟩) (fun _ => isQueryBoundP_pure _), fun x hx => ?_⟩
          rw [mem_support_bind_iff] at hx; rcases hx with ⟨_, _, hv⟩; simp only [mem_support_pure_iff] at hv; rw [hv]; split_ifs <;> first | rfl | trivial
      | «macro» _ _ _ _ _ =>
          dsimp only [RAMMacros.none]; split_ifs <;> (try simp only [simulateQ_pure, pure_bind]) <;>
            exact ⟨by simp [OracleComp.IsQueryBoundP], fun x hx => by simp only [mem_support_pure_iff] at hx; rw [hx]; trivial⟩
      | halt _ _ | const _ _ | bin _ _ _ _ =>
          dsimp only; split_ifs <;> exact ⟨by simp [OracleComp.IsQueryBoundP], fun x hx => by simp only [mem_support_pure_iff] at hx; cases hx; first | rfl | trivial⟩
      | copy _ _ | load _ _ | store _ _ | jump _ | branch _ _ =>
          exact ⟨by simp [OracleComp.IsQueryBoundP], fun x hx => by simp only [mem_support_pure_iff] at hx; rw [hx]⟩

private theorem ramStepWithin_nonQuery_info {r w maxTime : Nat} {p : RAMProgram r} {c : RAMCfg r}
    (ansB : spec.Domain → Nat) (hNotQ : ∀ a b d e, p[c.pc]? ≠ some (.query a b d e)) :
    (simulateQ (restrictAnsAt (spec := spec) ansB) (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)).IsQueryBoundP (fun q => q.isRight = true) 0 ∧
    ∀ st ∈ supportAnsAt (spec := spec) ansB (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c), match st with | .next c' | .halt _ c' => c'.queries = c.queries | .fault => True := by
  have ⟨hQB0, hQEq⟩ := ramStep_nonQuery_info (spec := spec) (w := w) hNotQ; unfold ramStepWithin
  cases hp : p[c.pc]? with
  | none => exact ⟨by simp [OracleComp.IsQueryBoundP], fun st hst => by simp only [supportAnsAt, simulateQ_pure, mem_support_pure_iff] at hst; rw [hst]; trivial⟩
  | some _ =>
      dsimp only; split_ifs
      · refine ⟨isQueryBoundP_restrictAnsAt ansB _ 0 (isQueryBoundP_bind_zero hQB0 fun s => by cases s <;> dsimp only <;> (try split_ifs) <;> simp [OracleComp.IsQueryBoundP]), fun st hst => ?_⟩
        have hM := mem_support_of_restrictAnsAt ansB hst; rw [mem_support_bind_iff] at hM; rcases hM with ⟨x, hx, hst'⟩; have hxQ := hQEq x hx
        cases x with
        | fault => simp only [mem_support_pure_iff] at hst'; rw [hst']; trivial
        | next _ | halt _ _ => dsimp only at hst' hxQ; split_ifs at hst' <;> (simp only [mem_support_pure_iff] at hst'; rw [hst']; first | exact hxQ | trivial)
      · exact ⟨by simp [OracleComp.IsQueryBoundP], fun st hst => by simp only [supportAnsAt, simulateQ_pure, mem_support_pure_iff] at hst; rw [hst]; trivial⟩

private theorem simulateQ_restrictAnsAt_query_inr (ansB : spec.Domain → Nat) {α : Type} (q : spec.Domain)
    (k : (unifSpec + spec).Range (.inr q) → OracleComp (unifSpec + spec) α) :
    simulateQ (restrictAnsAt (spec := spec) ansB) (query (spec := unifSpec + spec) (.inr q) >>= k) =
      OracleComp.queryBind (spec := unifSpec + specAnsAt spec ansB) (.inr q) (fun a => simulateQ (restrictAnsAt (spec := spec) ansB) (k a.1)) :=
  simulateQ_restrictAnsAt_queryBind_inr ansB q k

private theorem ramStepWithin_query_info {r w maxTime : Nat} {p : RAMProgram r} {c : RAMCfg r}
    (ansB : spec.Domain → Nat) {ptr len out outLen : Fin r} (hp : p[c.pc]? = some (.query ptr len out outLen))
    (hNoFault : RAMStep.fault ∉ supportAnsAt (spec := spec) ansB (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    ∃ (q : spec.Domain) (f : { ans : spec.Range q // ShortAnsAt spec ansB q ans } → RAMStep r),
      simulateQ (restrictAnsAt (spec := spec) ansB) (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) =
        OracleComp.queryBind (Sum.inr q) (fun a => pure (f a)) ∧
      ∀ a, match f a with | .next c' => c'.queries = c.queries + 1 | .halt _ _ => False | .fault => True := by
  unfold ramStepWithin ramStep at hNoFault ⊢; simp only [hp] at hNoFault ⊢; split_ifs at hNoFault ⊢
  · cases hDec : BitCodec.decode (α := spec.Domain) (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
    | none => simp only [hDec, pure_bind, supportAnsAt, simulateQ_pure, mem_support_pure_iff] at hNoFault; exact absurd trivial hNoFault
    | some qr =>
        rcases qr with ⟨q, _⟩; simp only [bind_assoc]; rw [simulateQ_restrictAnsAt_query_inr]
        refine ⟨q, fun a =>
          let bits := BitCodec.encode (⟨q, a.1⟩ : Σ q' : spec.Domain, spec.Range q'); let words := MainSecurity.packBits w bits
          if Fits w bits.length ∧ Fits w (c.data.regs out + words.length) then
            let c' : RAMCfg r := ⟨c.pc + 1, ⟨Function.update c.data.regs outLen bits.length, MainSecurity.writeWords c.data.mem (c.data.regs out) words⟩,
              c.time + 1 + wordsFor w (c.data.regs len) + words.length, c.queries + 1,
              c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪ Finset.Ico (c.data.regs out) (c.data.regs out + words.length)⟩
            if c'.time ≤ maxTime then .next c' else .fault
          else .fault, ?_, fun a => by dsimp only; split_ifs <;> first | rfl | trivial⟩
        congr 1; funext a; dsimp only; split_ifs <;> simp only [pure_bind, simulateQ_pure, ↓reduceIte, *]
  · simp only [pure_bind, supportAnsAt, simulateQ_pure, mem_support_pure_iff] at hNoFault; exact absurd trivial hNoFault
  · simp only [supportAnsAt, simulateQ_pure, mem_support_pure_iff] at hNoFault; exact absurd trivial hNoFault

theorem ramRunHaltsAt_tighten_Q {r w maxTime Q_big Q_tight Sp : Nat} {p : RAMProgram r} {ansB : spec.Domain → Nat}
    {memOK : Finset Nat → Prop} {post : List Bool → MainSecurity.RAMSnapshot r → Prop} (fuel : Nat) :
    ∀ (c : RAMCfg r) (rem : Nat),
      ramRunHaltsAt spec w p maxTime Q_big Sp ansB memOK post fuel c →
      (simulateQ (restrictAnsAt (spec := spec) ansB) (ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c)).IsQueryBoundP (fun q => q.isRight = true) rem →
      c.queries + rem ≤ Q_tight → ramRunHaltsAt spec w p maxTime Q_tight Sp ansB memOK post fuel c := by
  induction fuel with
  | zero => intro _ _ hH _ _; exact hH
  | succ fuel ih =>
      intro c rem hH hQB hLe; rcases hH with ⟨hTm, _, hSp, hMem, hPre, hStep⟩; have hQLe : c.queries ≤ Q_tight := Nat.le_trans (Nat.le_add_right _ _) hLe
      change (simulateQ (restrictAnsAt (spec := spec) ansB) (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c >>= fun st =>
        match st with | .next c' => ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c' | .halt out c' => pure (some (out, c')) | .fault => pure none)).IsQueryBoundP _ rem at hQB
      rw [simulateQ_bind] at hQB
      by_cases hQ : ∃ a b d e, p[c.pc]? = some (.query a b d e)
      · rcases hQ with ⟨ptr, len, out, outLen, hp⟩; obtain ⟨q, f, hEqS, hF⟩ := ramStepWithin_query_info ansB hp (fun hf => hStep .fault hf); rw [hEqS] at hQB
        change (OracleComp.queryBind (spec := unifSpec + specAnsAt spec ansB) (Sum.inr q) (fun a => pure (f a) >>= _)).IsQueryBoundP _ rem at hQB
        rw [isQueryBoundP_queryBind_iff] at hQB; have hPos : 0 < rem := by have h1 := hQB.1; simp only [Sum.isRight, not_true_eq_false, false_or] at h1; exact h1
        refine ⟨hTm, hQLe, hSp, hMem, ?_, ?_⟩
        · unfold ramQueryPreOK at hPre ⊢; simp only [hp] at hPre ⊢; exact ⟨Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hPos) hLe, hPre.2.1, hPre.2.2⟩
        · intro st hStMem; have hSt := hStep st hStMem; unfold supportAnsAt at hStMem
          rw [hEqS, PFunctor.FreeM.mem_support_liftBind] at hStMem; rcases hStMem with ⟨a, ha⟩; rw [mem_support_pure_iff] at ha
          have hFa := hF a; have hQBa := hQB.2 a
          rw [show (if (Sum.inr q : unifSpec.Domain ⊕ (specAnsAt spec ansB).Domain).isRight = true then rem - 1 else rem) = rem - 1 from rfl, pure_bind] at hQBa; rw [ha] at hSt ⊢
          cases hfc : f a with
          | fault => rw [hfc] at hSt; exact hSt
          | halt _ _ => rw [hfc] at hFa; exact False.elim hFa
          | next c' => rw [hfc] at hFa hQBa hSt; dsimp only at hFa hQBa hSt ⊢; exact ih c' (rem - 1) hSt hQBa (by rw [hFa, Nat.add_assoc, Nat.add_comm 1, Nat.sub_add_cancel hPos]; exact hLe)
      · have hNotQ : ∀ a b d e, p[c.pc]? ≠ some (.query a b d e) := fun a b d e h => hQ ⟨a, b, d, e, h⟩
        have ⟨hQB0, hQEq⟩ := ramStepWithin_nonQuery_info (spec := spec) (w := w) (maxTime := maxTime) ansB hNotQ
        refine ⟨hTm, hQLe, hSp, hMem, ?_, ?_⟩
        · unfold ramQueryPreOK; cases hp : p[c.pc]? with | none => trivial | some i => cases i with | query a b d e => exact absurd hp (hNotQ a b d e) | _ => trivial
        · intro st hStMem; have hSt := hStep st hStMem; have hStQ := hQEq st hStMem; have hQBSt := isQueryBoundP_bind_zero_right hQB0 hQB hStMem
          cases st with | fault => exact hSt | halt _ _ => exact ⟨hSt.1, hStQ.symm ▸ hQLe, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2⟩ | next c' => exact ih c' rem hSt hQBSt (hStQ.symm ▸ hLe)

/-- Predicate-indexed target-query capper: truncates to `pure d` outside `ShortAnsAt spec ansBW` or
    once `rem` queries with `p q = true` have been emitted, preserving all other query bounds and `eqOnAnsAt ansBW`. -/
@[expose] noncomputable def capTargetQueriesP (ansBW : spec.Domain → Nat) (p : spec.Domain → Bool) {Out : Type} (d : Out) :
    Nat → OracleComp (unifSpec + spec) Out → OracleComp (unifSpec + spec) Out
  | _, .pure a => pure a
  | rem, .queryBind (.inl u) k => OracleComp.queryBind (.inl u) fun v => capTargetQueriesP ansBW p d rem (k v)
  | rem, .queryBind (.inr q) k =>
      if p q = true ∧ rem = 0 then pure d
      else OracleComp.queryBind (.inr q) fun a => if ShortAnsAt spec ansBW q a then capTargetQueriesP ansBW p d (if p q then rem - 1 else rem) (k a) else pure d

theorem isQueryBoundP_capTargetQueriesP (ansBW : spec.Domain → Nat) (p : spec.Domain → Bool) {Out : Type} (d : Out) :
    ∀ (rem : Nat) (mx : OracleComp (unifSpec + spec) Out), (capTargetQueriesP ansBW p d rem mx).IsQueryBoundP (fun q => rightPred p q = true) rem
  | _, .pure _ => by simp [capTargetQueriesP, OracleComp.IsQueryBoundP]
  | rem, .queryBind (.inl u) k => by
      dsimp only [capTargetQueriesP]; rw [isQueryBoundP_queryBind_iff]; simp only [rightPred, Bool.false_eq_true, not_false_eq_true, true_or, true_and, ↓reduceIte]
      intro v; exact isQueryBoundP_capTargetQueriesP ansBW p d rem (k v)
  | rem, .queryBind (.inr q) k => by
      unfold capTargetQueriesP
      by_cases h0 : p q = true ∧ rem = 0
      · simp only [h0, and_self, ↓reduceIte]; exact isQueryBoundP_pure d
      · simp only [h0, ↓reduceIte]; rw [isQueryBoundP_queryBind_iff]; refine ⟨?_, fun a => ?_⟩
        · cases hp : p q with
          | false => exact Or.inl (by simp [rightPred, hp])
          | true => exact Or.inr (Nat.pos_of_ne_zero fun hz => h0 ⟨hp, hz⟩)
        · by_cases hS : ShortAnsAt spec ansBW q a
          · simp only [hS, ↓reduceIte]; exact isQueryBoundP_capTargetQueriesP ansBW p d _ (k a)
          · simp only [hS, ↓reduceIte]; exact isQueryBoundP_pure d

theorem isQueryBoundP_capTargetQueriesP_pres (ansBW : spec.Domain → Nat) (p : spec.Domain → Bool)
    (Q : (unifSpec + spec).Domain → Prop) [DecidablePred Q] {Out : Type} (d : Out) :
    ∀ (rem n : Nat) (mx : OracleComp (unifSpec + spec) Out), mx.IsQueryBoundP Q n → (capTargetQueriesP ansBW p d rem mx).IsQueryBoundP Q n
  | _, _, .pure _, _ => by simp [capTargetQueriesP, OracleComp.IsQueryBoundP]
  | rem, n, .queryBind (.inl u) k, hQ => by
      dsimp only [capTargetQueriesP]; rw [isQueryBoundP_queryBind_iff] at hQ ⊢; exact ⟨hQ.1, fun v => isQueryBoundP_capTargetQueriesP_pres ansBW p Q d rem _ (k v) (hQ.2 v)⟩
  | rem, n, .queryBind (.inr q) k, hQ => by
      unfold capTargetQueriesP; rw [isQueryBoundP_queryBind_iff] at hQ
      by_cases h0 : p q = true ∧ rem = 0
      · simp only [h0, and_self, ↓reduceIte]; exact isQueryBoundP_pure d
      · simp only [h0, ↓reduceIte]; rw [isQueryBoundP_queryBind_iff]; refine ⟨hQ.1, fun a => ?_⟩
        by_cases hS : ShortAnsAt spec ansBW q a
        · simp only [hS, ↓reduceIte]; exact isQueryBoundP_capTargetQueriesP_pres ansBW p Q d _ _ (k a) (hQ.2 a)
        · simp only [hS, ↓reduceIte]; exact isQueryBoundP_pure d

theorem eqOnAnsAt_capTargetQueriesP (ansBW : spec.Domain → Nat) (p : spec.Domain → Bool) {Out : Type} (d : Out) :
    ∀ (rem : Nat) (mx : OracleComp (unifSpec + spec) Out),
      (simulateQ (restrictAnsAt (spec := spec) ansBW) mx).IsQueryBoundP (fun q => rightPred p q = true) rem →
      eqOnAnsAt (spec := spec) ansBW (capTargetQueriesP ansBW p d rem mx) mx
  | _, .pure _, _ => by simp [eqOnAnsAt, capTargetQueriesP]
  | rem, .queryBind (.inl u) k, hQB => by
      rw [simulateQ_restrictAnsAt_queryBind_inl, isQueryBoundP_queryBind_iff] at hQB
      simp only [rightPred, Bool.false_eq_true, not_false_eq_true, true_or, true_and, ↓reduceIte] at hQB
      unfold eqOnAnsAt; dsimp only [capTargetQueriesP]; rw [simulateQ_restrictAnsAt_queryBind_inl, simulateQ_restrictAnsAt_queryBind_inl]
      congr 1; funext v; exact eqOnAnsAt_capTargetQueriesP ansBW p d rem (k v) (hQB v)
  | rem, .queryBind (.inr q) k, hQB => by
      rw [simulateQ_restrictAnsAt_queryBind_inr, isQueryBoundP_queryBind_iff] at hQB; unfold eqOnAnsAt capTargetQueriesP
      have hNot0 : ¬ (p q = true ∧ rem = 0) := fun ⟨hp, hz⟩ => by
        have h1 := hQB.1; simp only [rightPred, hp, hz, not_true_eq_false, false_or] at h1; exact Nat.lt_irrefl 0 h1
      simp only [hNot0, ↓reduceIte]; rw [simulateQ_restrictAnsAt_queryBind_inr, simulateQ_restrictAnsAt_queryBind_inr]
      congr 1; funext a; simp only [a.2, ↓reduceIte]; exact eqOnAnsAt_capTargetQueriesP ansBW p d _ (k a.1) (hQB.2 a)

/-- Total-query target capper: caps all `W`-queries at `Q_cap` outside `ShortAnsAt spec ansBW` while preserving `eqOnAnsAt ansBW`. -/
@[expose] noncomputable def capTargetQueries (ansBW : spec.Domain → Nat) {Out : Type} (d : Out) (Q_cap : Nat)
    (mx : OracleComp (unifSpec + spec) Out) : OracleComp (unifSpec + spec) Out := capTargetQueriesP ansBW (fun _ => true) d Q_cap mx
theorem isQueryBoundP_capTargetQueries (ansBW : spec.Domain → Nat) {Out : Type} (d : Out) (Q_cap : Nat) (mx : OracleComp (unifSpec + spec) Out) :
    (capTargetQueries ansBW d Q_cap mx).IsQueryBoundP (fun q => q.isRight = true) Q_cap :=
  isQueryBoundP_mono_pred (fun q hq => by cases q <;> simp [rightPred] at hq ⊢) _ _ (isQueryBoundP_capTargetQueriesP ansBW (fun _ => true) d Q_cap mx)
theorem isQueryBoundP_capTargetQueries_pres (ansBW : spec.Domain → Nat) (Q : (unifSpec + spec).Domain → Prop) [DecidablePred Q]
    {Out : Type} (d : Out) (Q_cap n : Nat) (mx : OracleComp (unifSpec + spec) Out) (hQ : mx.IsQueryBoundP Q n) :
    (capTargetQueries ansBW d Q_cap mx).IsQueryBoundP Q n := isQueryBoundP_capTargetQueriesP_pres ansBW (fun _ => true) Q d Q_cap n mx hQ
theorem eqOnAnsAt_capTargetQueries (ansBW : spec.Domain → Nat) {Out : Type} (d : Out) (Q_cap : Nat)
    (mx : OracleComp (unifSpec + spec) Out) (hQB : (simulateQ (restrictAnsAt (spec := spec) ansBW) mx).IsQueryBoundP (fun q => q.isRight = true) Q_cap) :
    eqOnAnsAt (spec := spec) ansBW (capTargetQueries ansBW d Q_cap mx) mx :=
  eqOnAnsAt_capTargetQueriesP ansBW (fun _ => true) d Q_cap mx (isQueryBoundP_mono_pred (fun q hq => by cases q <;> simp [rightPred] at hq ⊢) _ _ hQB)

theorem targetRAMWithin_of_eqOnAnsAt {In Out : Type} [BitCodec In] [BitCodec Out] {w n_in T Q D : Nat}
    {ansBW : spec.Domain → Nat} {f g : In → OracleComp (unifSpec + spec) Out}
    (hTR : TargetRAMWithin spec w n_in ansBW T Q D f) (hEq : ∀ x : In, (BitCodec.encode x).length ≤ n_in → eqOnAnsAt (spec := spec) ansBW (g x) (f x)) :
    TargetRAMWithin spec w n_in ansBW T Q D g := by
  rcases hTR with ⟨Sp, r, p, dOut, hD, hRun⟩; exact ⟨Sp, r, p, dOut, hD, fun x hx => let ⟨hH, hE⟩ := hRun x hx; ⟨hH, hE.trans (hEq x hx).symm⟩⟩
end QueryTight

private theorem not_ro_imp_online {S : Setup} (gq : KeyIndQuery S) (h : ¬ isKeyIndRoQuery (.inr gq)) : isKeyIndOnlineQuery (.inr gq) := by
  cases gq <;> first | exact absurd trivial h | trivial
private theorem ro_imp_not_online {S : Setup} (gq : KeyIndQuery S) (h : isKeyIndRoQuery (.inr gq)) : ¬ isKeyIndOnlineQuery (.inr gq) := by
  cases gq <;> intro h' <;> first | exact h' | exact h

theorem isQueryBoundP_keyInd_total_le_sum {S : Setup} {α : Type} (mx : OracleComp (unifSpec + keyIndSpec S) α) :
    ∀ (mOff mOn : Nat), mx.IsQueryBoundP isKeyIndRoQuery mOff → mx.IsQueryBoundP isKeyIndOnlineQuery mOn →
      mx.IsQueryBoundP (fun q => q.isRight = true) (mOff + mOn) := by
  induction mx with
  | pure _ => intro _ _ _ _; simp [OracleComp.IsQueryBoundP]
  | queryBind q k ih =>
      intro mOff mOn hOff hOn
      cases q with
      | inl _ =>
          rw [isQueryBoundP_queryBind_iff] at hOff hOn ⊢
          simp only [isKeyIndRoQuery, isKeyIndOnlineQuery, Sum.isRight, Bool.false_eq_true, not_false_eq_true, true_or, true_and, ↓reduceIte] at hOff hOn ⊢
          intro v; exact ih v mOff mOn (hOff v) (hOn v)
      | inr gq =>
          rw [isQueryBoundP_queryBind_iff] at hOff hOn ⊢; simp only [Sum.isRight, not_true_eq_false, false_or, ↓reduceIte]
          by_cases hR : isKeyIndRoQuery (.inr gq)
          · have hNotOn := ro_imp_not_online gq hR; simp only [hR, hNotOn, not_true_eq_false, false_or, not_false_eq_true, true_or, true_and, ↓reduceIte] at hOff hOn
            exact ⟨Nat.lt_of_lt_of_le hOff.1 (Nat.le_add_right _ _), fun a => OracleComp.IsQueryBoundP.mono (ih a (mOff - 1) mOn (hOff.2 a) (hOn a)) (Nat.le_of_eq (nat_sub_one_add_eq hOff.1))⟩
          · have hOnQ := not_ro_imp_online gq hR; simp only [hR, hOnQ, not_true_eq_false, false_or, not_false_eq_true, true_or, true_and, ↓reduceIte] at hOff hOn
            exact ⟨Nat.lt_of_lt_of_le hOn.1 (Nat.le_add_left _ _), fun a => OracleComp.IsQueryBoundP.mono (ih a mOff (mOn - 1) (hOff a) (hOn.2 a)) (Nat.le_of_eq (nat_add_sub_one_eq hOn.1))⟩

theorem queryCostWithin_mono {S : Setup} {α : Type} {ansBG : (keyIndSpec S).Domain → Nat} {cost : KeyIndQuery S → Nat} :
    ∀ {mx : OracleComp (unifSpec + keyIndSpec S) α} {q1 q2 b1 b2 : Nat},
      QueryCostWithin ansBG cost mx q1 b1 → q1 ≤ q2 → b1 ≤ b2 → QueryCostWithin ansBG cost mx q2 b2
  | .pure _, _, _, _, _, _, _, _ => trivial
  | .queryBind (.inl _) _, _, _, _, _, h, hq, hb => fun v => queryCostWithin_mono (h v) hq hb
  | .queryBind (.inr gq) _, _, _, _, _, ⟨h1, h2, h3⟩, hq, hb =>
      ⟨Nat.lt_of_lt_of_le h1 hq, Nat.le_trans h2 hb, fun a ha => queryCostWithin_mono (h3 a ha) (Nat.sub_le_sub_right hq 1) (Nat.sub_le_sub_right hb (cost gq))⟩

theorem queryCostWithin_split_nat {S : Setup} {α : Type} {ansBG : (keyIndSpec S).Domain → Nat}
    {cost : KeyIndQuery S → Nat} {cRo cOn : Nat}
    (hRo : ∀ q, isKeyIndRoQuery (.inr q) → cost q ≤ cRo) (hOn : ∀ q, isKeyIndOnlineQuery (.inr q) → cost q ≤ cOn)
    (mx : OracleComp (unifSpec + keyIndSpec S) α) :
    ∀ (mOff mOn mTot : Nat), mx.IsQueryBoundP isKeyIndRoQuery mOff → mx.IsQueryBoundP isKeyIndOnlineQuery mOn →
      mx.IsQueryBoundP (fun q => isGameQuery q = true) mTot →
      QueryCostWithin ansBG cost mx (min mTot (mOff + mOn)) (mOff * cRo + mOn * cOn) := by
  induction mx with
  | pure _ => intro _ _ _ _ _ _; trivial
  | queryBind q k ih =>
      intro mOff mOn mTot hBOff hBOn hBTot
      cases q with
      | inl _ =>
          rw [isQueryBoundP_queryBind_iff] at hBOff hBOn hBTot
          simp only [isKeyIndRoQuery, isKeyIndOnlineQuery, isGameQuery, Bool.false_eq_true, not_false_eq_true, true_or, true_and, ↓reduceIte] at hBOff hBOn hBTot
          intro v; exact ih v mOff mOn mTot (hBOff v) (hBOn v) (hBTot v)
      | inr gq =>
          rw [isQueryBoundP_queryBind_iff] at hBOff hBOn hBTot; simp only [isGameQuery, not_true_eq_false, false_or, ↓reduceIte] at hBTot
          by_cases hR : isKeyIndRoQuery (.inr gq)
          · have hNotOn := ro_imp_not_online gq hR; have hC := hRo gq hR
            simp only [hR, hNotOn, not_true_eq_false, false_or, not_false_eq_true, true_or, true_and, ↓reduceIte] at hBOff hBOn
            refine ⟨nat_min_pos hBTot.1 (Nat.lt_of_lt_of_le hBOff.1 (Nat.le_add_right _ _)), Nat.le_trans hC (Nat.le_trans (Nat.le_mul_of_pos_left cRo hBOff.1) (Nat.le_add_right _ _)), fun a _ => ?_⟩
            have hRec := ih a (mOff - 1) mOn (mTot - 1) (hBOff.2 a) (hBOn a) (hBTot.2 a); rw [nat_sub_one_add_eq hBOff.1, nat_min_sub_one] at hRec
            exact queryCostWithin_mono hRec (Nat.le_refl _) (nat_le_sub_of_add_le_and_le (Nat.le_of_eq (by rw [Nat.add_right_comm, nat_sub_one_mul_add hBOff.1])) hC)
          · have hOnQ := not_ro_imp_online gq hR; have hC := hOn gq hOnQ
            simp only [hR, hOnQ, not_true_eq_false, false_or, not_false_eq_true, true_or, true_and, ↓reduceIte] at hBOff hBOn
            refine ⟨nat_min_pos hBTot.1 (Nat.lt_of_lt_of_le hBOn.1 (Nat.le_add_left _ _)), Nat.le_trans hC (Nat.le_trans (Nat.le_mul_of_pos_left cOn hBOn.1) (Nat.le_add_left _ _)), fun a _ => ?_⟩
            have hRec := ih a mOff (mOn - 1) (mTot - 1) (hBOff a) (hBOn.2 a) (hBTot.2 a); rw [nat_add_sub_one_eq hBOn.1, nat_min_sub_one] at hRec
            exact queryCostWithin_mono hRec (Nat.le_refl _) (nat_le_sub_of_add_le_and_le (Nat.le_of_eq (by rw [Nat.add_assoc, nat_sub_one_mul_add hBOn.1])) hC)

/-- Derives all 4 split `QueryCostWithin` hypotheses (`steps`, `bulk`, `q`, `heap`) on `A.1.run` for ANY `roCost`/`onCost : FCost`. -/
theorem queryCostWithin_split {S : Setup} {b : QueryBudget} {ansBG : (keyIndSpec S).Domain → Nat}
    {handleCost : KeyIndQuery S → FCost} {roCost onCost : FCost} (A : BoundedAdv (KeyIndAdversary S) b)
    (hRo : ∀ q, isKeyIndRoQuery (.inr q) → costLe (handleCost q) roCost)
    (hOn : ∀ q, isKeyIndOnlineQuery (.inr q) → costLe (handleCost q) onCost) :
    let M_off := min b.q_ro b.q_total; let M_on := min b.q_on b.q_total; let Q_eff := min b.q_total (M_off + M_on)
    QueryCostWithin ansBG (fun q => (handleCost q).steps) A.1.run Q_eff (M_off * roCost.steps + M_on * onCost.steps) ∧
    QueryCostWithin ansBG (fun q => (handleCost q).bulk) A.1.run Q_eff (M_off * roCost.bulk + M_on * onCost.bulk) ∧
    QueryCostWithin ansBG (fun q => (handleCost q).q) A.1.run Q_eff (M_off * roCost.q + M_on * onCost.q) ∧
    QueryCostWithin ansBG (fun q => (handleCost q).heap) A.1.run Q_eff (M_off * roCost.heap + M_on * onCost.heap) := by
  dsimp only
  have hBOff := isQueryBoundP_min A.2.1 (isQueryBoundP_mono_pred (fun q hq => by cases q with | inl _ => cases hq | inr _ => rfl) _ _ A.2.2.2.2.1)
  have hBOn := isQueryBoundP_min A.2.2.2.2.2 (isQueryBoundP_mono_pred (fun q hq => by cases q with | inl _ => cases hq | inr _ => rfl) _ _ A.2.2.2.2.1)
  exact ⟨queryCostWithin_split_nat (fun q hq => (hRo q hq).1) (fun q hq => (hOn q hq).1) A.1.run _ _ _ hBOff hBOn A.2.2.2.2.1,
         queryCostWithin_split_nat (fun q hq => (hRo q hq).2.1) (fun q hq => (hOn q hq).2.1) A.1.run _ _ _ hBOff hBOn A.2.2.2.2.1,
         queryCostWithin_split_nat (fun q hq => (hRo q hq).2.2.1) (fun q hq => (hOn q hq).2.2.1) A.1.run _ _ _ hBOff hBOn A.2.2.2.2.1,
         queryCostWithin_split_nat (fun q hq => (hRo q hq).2.2.2) (fun q hq => (hOn q hq).2.2.2) A.1.run _ _ _ hBOff hBOn A.2.2.2.2.1⟩

theorem gameAdvRAMWithin_tighten_Q {S : Setup} {b : QueryBudget} {w n T_A D_A : Nat}
    (A : BoundedAdv (KeyIndAdversary S) b) (hAdv : GameAdvRAMWithin (keyIndSpec S) w n T_A b.q_total D_A A.1.run) :
    GameAdvRAMWithinAt (keyIndSpec S) (2 ^ (w - 4)) w n (fun _ => n) T_A
      (min b.q_total (min b.q_ro b.q_total + min b.q_on b.q_total)) D_A A.1.run := by
  have hBOff := isQueryBoundP_min A.2.1 (isQueryBoundP_mono_pred (fun q hq => by cases q with | inl _ => cases hq | inr _ => rfl) _ _ A.2.2.2.2.1)
  have hBOn := isQueryBoundP_min A.2.2.2.2.2 (isQueryBoundP_mono_pred (fun q hq => by cases q with | inl _ => cases hq | inr _ => rfl) _ _ A.2.2.2.2.1)
  have hBTot := isQueryBoundP_min (isQueryBoundP_mono_pred (fun q hq => by cases q <;> simp [isGameQuery] at hq ⊢) _ _ A.2.2.2.2.1) (isQueryBoundP_keyInd_total_le_sum A.1.run _ _ hBOff hBOn)
  rcases hAdv with ⟨⟨Sp, r, p, dOut, hD, hRun⟩, hFit⟩; refine ⟨⟨Sp, r, p, dOut, hD, fun x hx => ?_⟩, hFit⟩
  rcases hRun x hx with ⟨⟨c0, hLoad, hHalts⟩, hCanon, hEq⟩; refine ⟨⟨c0, hLoad, ?_⟩, hCanon, hEq⟩
  have hQBSim : (simulateQ (restrictAnsAt (spec := keyIndSpec S) (fun _ => n)) (evalOracleRAM w RAMMacros.none p dOut T_A x)).IsQueryBoundP
      (fun q => q.isRight = true) (min b.q_total (min b.q_ro b.q_total + min b.q_on b.q_total)) := by
    rw [hEq]; exact isQueryBoundP_restrictAnsAt (fun _ => n) A.1.run _ hBTot
  have hLoadZero : c0.queries = 0 := by unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad; cases hLoad; rfl
  have hEvalEq : evalOracleRAM w RAMMacros.none p dOut T_A x = (fun o => match o with | some (bs, _) => decodeOrDefault dOut bs | none => dOut) <$>
      ramRunWithin (spec := keyIndSpec S) w RAMMacros.none p T_A T_A c0 := by
    unfold evalOracleRAM ramRunPhase; rw [hLoad]; simp only [map_eq_bind_pure_comp, Function.comp_def]
    congr 1; funext o; cases o with | none => rfl | some p => dsimp only [decodeOrDefault]; cases BitCodec.decode (α := Bool) p.1 <;> rfl
  rw [hEvalEq, simulateQ_map] at hQBSim
  exact ramRunHaltsAt_tighten_Q T_A c0 _ hHalts (isQueryBoundP_map_inv _ _ _ hQBSim) (Nat.le_of_eq (by rw [hLoadZero, Nat.zero_add]))

theorem isQueryBoundP_routeUnifAssoc_iff {ι₁ ι₂ : Type} {W₁ : OracleSpec.{0, 0} ι₁} {W₂ : OracleSpec.{0, 0} ι₂} {α : Type}
    (p : ((unifSpec + W₁) + W₂).Domain → Bool) (q : (unifSpec + (W₁ + W₂)).Domain → Bool)
    (hInl : ∀ u, p (.inl (.inl u)) = q (.inl u)) (hW1 : ∀ x, p (.inl (.inr x)) = q (.inr (.inl x))) (hW2 : ∀ y, p (.inr y) = q (.inr (.inr y))) :
    ∀ (mx : OracleComp (unifSpec + (W₁ + W₂)) α) (n : Nat),
      (simulateQ (routeUnifAssoc W₁ W₂) mx).IsQueryBoundP (fun x => p x = true) n ↔ mx.IsQueryBoundP (fun x => q x = true) n
  | .pure _, _ => by simp [OracleComp.IsQueryBoundP]
  | .queryBind (.inl u) k, n => by
      change (OracleComp.queryBind (spec := (unifSpec + W₁) + W₂) (.inl (.inl u)) (fun v => simulateQ (routeUnifAssoc W₁ W₂) (k v))).IsQueryBoundP _ _ ↔ _
      rw [isQueryBoundP_queryBind_iff, isQueryBoundP_queryBind_iff, hInl u]; exact and_congr Iff.rfl (forall_congr' fun v => isQueryBoundP_routeUnifAssoc_iff p q hInl hW1 hW2 (k v) _)
  | .queryBind (.inr (.inl x)) k, n => by
      change (OracleComp.queryBind (spec := (unifSpec + W₁) + W₂) (.inl (.inr x)) (fun v => simulateQ (routeUnifAssoc W₁ W₂) (k v))).IsQueryBoundP _ _ ↔ _
      rw [isQueryBoundP_queryBind_iff, isQueryBoundP_queryBind_iff, hW1 x]; exact and_congr Iff.rfl (forall_congr' fun v => isQueryBoundP_routeUnifAssoc_iff p q hInl hW1 hW2 (k v) _)
  | .queryBind (.inr (.inr y)) k, n => by
      change (OracleComp.queryBind (spec := (unifSpec + W₁) + W₂) (.inr y) (fun v => simulateQ (routeUnifAssoc W₁ W₂) (k v))).IsQueryBoundP _ _ ↔ _
      rw [isQueryBoundP_queryBind_iff, isQueryBoundP_queryBind_iff, hW2 y]; exact and_congr Iff.rfl (forall_congr' fun v => isQueryBoundP_routeUnifAssoc_iff p q hInl hW1 hW2 (k v) _)

theorem isQueryBoundP_routeUnifAssoc_prim {α : Type} (mx : OracleComp (unifSpec + (primSpec + sigAndDdhSpec)) α) (n : Nat) :
    (simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) mx).IsQueryBoundP (fun q => isPrimQuery q = true) n ↔
      mx.IsQueryBoundP (fun q => rightPred (fun w => w.isLeft) q = true) n :=
  isQueryBoundP_routeUnifAssoc_iff _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) mx n
theorem isQueryBoundP_routeUnifAssoc_sig {α : Type} (mx : OracleComp (unifSpec + (primSpec + sigAndDdhSpec)) α) (n : Nat) :
    (simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) mx).IsQueryBoundP (fun q => isSigChalQuery q = true) n ↔
      mx.IsQueryBoundP (fun q => rightPred (fun w => match w with | .inr (.inl _) => true | _ => false) q = true) n :=
  isQueryBoundP_routeUnifAssoc_iff _ _ (fun _ => rfl) (fun _ => rfl) (fun q => by cases q <;> rfl) mx n
theorem isQueryBoundP_routeUnifAssoc_ddh {α : Type} (mx : OracleComp (unifSpec + (primSpec + sigAndDdhSpec)) α) (n : Nat) :
    (simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) mx).IsQueryBoundP (fun q => isDdhChalQuery q = true) n ↔
      mx.IsQueryBoundP (fun q => rightPred (fun w => match w with | .inr (.inr _) => true | _ => false) q = true) n :=
  isQueryBoundP_routeUnifAssoc_iff _ _ (fun _ => rfl) (fun _ => rfl) (fun q => by cases q <;> rfl) mx n

/-! ## Section 4: Honest `KeyIndResponse` Guard (`guardRespImpl S`) & Primitive Lengths -/

@[expose] def guardRespImpl (S : Setup) : QueryImpl (unifSpec + keyIndSpec S) (OracleComp (unifSpec + keyIndSpec S)) where
  toFun
  | .inl u => query (spec := unifSpec + keyIndSpec S) (.inl u)
  | .inr gq => guardResp <$> query (spec := unifSpec + keyIndSpec S) (.inr gq)

theorem simulateQ_guardRespImpl_inl {S : Setup} {α : Type} (u : Nat)
    (k : (unifSpec + keyIndSpec S).Range (.inl u) → OracleComp (unifSpec + keyIndSpec S) α) :
    simulateQ (guardRespImpl S) (.queryBind (.inl u) k) = .queryBind (.inl u) (fun v => simulateQ (guardRespImpl S) (k v)) := rfl
theorem simulateQ_guardRespImpl_inr {S : Setup} {α : Type} (gq : KeyIndQuery S)
    (k : (unifSpec + keyIndSpec S).Range (.inr gq) → OracleComp (unifSpec + keyIndSpec S) α) :
    simulateQ (guardRespImpl S) (.queryBind (.inr gq) k) = .queryBind (.inr gq) (fun r => simulateQ (guardRespImpl S) (k (guardResp r))) := by
  rw [simulateQ_queryBind']; dsimp only [guardRespImpl]; rw [map_eq_bind_pure_comp, bind_assoc]; rfl

theorem isQueryBoundP_guardRespImpl {S : Setup} {α : Type} (P : (Nat ⊕ KeyIndQuery S) → Prop) [DecidablePred P] :
    ∀ (mx : OracleComp (unifSpec + keyIndSpec S) α) (n : Nat), mx.IsQueryBoundP P n → (simulateQ (guardRespImpl S) mx).IsQueryBoundP P n
  | .pure _, _, _ => by simp [OracleComp.IsQueryBoundP]
  | .queryBind (.inl u) k, n, h => by rw [simulateQ_guardRespImpl_inl, isQueryBoundP_queryBind_iff]; rw [isQueryBoundP_queryBind_iff] at h; exact ⟨h.1, fun v => isQueryBoundP_guardRespImpl P (k v) _ (h.2 v)⟩
  | .queryBind (.inr gq) k, n, h => by rw [simulateQ_guardRespImpl_inr, isQueryBoundP_queryBind_iff]; rw [isQueryBoundP_queryBind_iff] at h; exact ⟨h.1, fun r => isQueryBoundP_guardRespImpl P (k (guardResp r)) _ (h.2 (guardResp r))⟩

@[expose] def A_guarded {S : Setup} {b : QueryBudget} (A : BoundedAdv (KeyIndAdversary S) b) : BoundedAdv (KeyIndAdversary S) b :=
  ⟨⟨simulateQ (guardRespImpl S) A.1.run⟩,
    ⟨isQueryBoundP_guardRespImpl _ _ _ A.2.1, isQueryBoundP_guardRespImpl _ _ _ A.2.2.1,
     isQueryBoundP_guardRespImpl _ _ _ A.2.2.2.1, isQueryBoundP_guardRespImpl _ _ _ A.2.2.2.2.1,
     isQueryBoundP_guardRespImpl _ _ _ A.2.2.2.2.2⟩⟩

theorem guardResp_of_fits {r : KeyIndResponse} (h : respFitsGuard r = true) : guardResp r = r := by unfold guardResp; rw [h]; rfl
theorem sigSign_length_eq_64 {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (sk msg r : Bytes) : (P.sigSign sk msg r).length = 64 := by
  have hV := hP.sig_corr sk msg r; rw [hP.sigVerify_eq_xeddsaVerifyRef] at hV; unfold xeddsaVerifyRef at hV
  split at hV
  · rename_i hCond; simp only [Bool.and_eq_true, beq_iff_eq] at hCond; exact hCond.1.2
  · cases hV
theorem sampleBytes32_length_of_mem_support {bs : Bytes} (h : bs ∈ support sampleBytes32) : bs.length = 32 := by
  simp only [sampleBytes32, mem_support_map_iff'] at h; rcases h with ⟨_, _, rfl⟩; exact List.length_ofFn
theorem sampleDRKey96_byteSum_of_mem_support {dk : DRKey} (h : dk ∈ support sampleDRKey96) : drKeyByteSum dk = 96 := by
  simp only [sampleDRKey96, mem_support_bind_iff, mem_support_pure_iff] at h; rcases h with ⟨rk, hrk, ck, hck, pk, hpk, rfl⟩
  simp only [drKeyByteSum, sampleBytes32_length_of_mem_support hrk, sampleBytes32_length_of_mem_support hck, sampleBytes32_length_of_mem_support hpk]
theorem respFitsGuard_initPrin {a b : Bytes} (ha : a.length = 32) (hb : b.length = 32) : respFitsGuard (.initPrinResp a b) = true := by simp only [respFitsGuard, shcrRespByteCap, ha, hb]; decide
theorem respFitsGuard_corr {a b : Bytes} (ha : a.length = 32) (hb : b.length = 32) : respFitsGuard (.corrResp a b) = true := by simp only [respFitsGuard, shcrRespByteCap, ha, hb]; decide
theorem respFitsGuard_pk {pk : Bytes} (h : pk.length = 32) : respFitsGuard (.pkResp pk) = true := by simp only [respFitsGuard, shcrRespByteCap, h]; decide
theorem respFitsGuard_spkSk {sk : Bytes} (h : sk.length = 32) : respFitsGuard (.spkSkResp sk) = true := by simp only [respFitsGuard, shcrRespByteCap, h]; decide
theorem respFitsGuard_drKey {dk : DRKey} (h : drKeyByteSum dk = 96) : respFitsGuard (.drKeyResp dk) = true := by simp only [respFitsGuard, shcrRespByteCap, h]; decide
theorem respFitsGuard_hdr {hdr : HandshakeHdr} (h : hdrByteSum hdr = 1632) : respFitsGuard (.hdrResp hdr) = true := by simp only [respFitsGuard, shcrRespByteCap, h]; decide
theorem respFitsGuard_initUnfresh {dk : DRKey} {hdr : HandshakeHdr} (hk : drKeyByteSum dk = 96) (hh : hdrByteSum hdr = 1632) : respFitsGuard (.initUnfreshResp dk hdr) = true := by simp only [respFitsGuard, shcrRespByteCap, hk, hh]; decide
theorem respFitsGuard_bundle {b : PreKeyBundleInput} (h1 : b.ikB.length = 32) (h2 : b.spkB.length = 32) (h3 : b.spkSig.length = 64)
    (h4 : b.opkB? = none ∨ ∃ p, b.opkB? = some p ∧ p.2.length = 32) (h5 : b.pqspkB.length = kyberPkLen) (h6 : b.pqspkSig.length = 64) :
    respFitsGuard (.bundleResp b) = true := by
  rcases h4 with h4 | ⟨p, hp, hplen⟩
  · simp only [respFitsGuard, bundleByteSum, shcrRespByteCap, kyberPkLen, h1, h2, h3, h4, h5, h6]; decide
  · simp only [respFitsGuard, bundleByteSum, shcrRespByteCap, kyberPkLen, h1, h2, h3, hp, hplen, h5, h6]; decide

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.BudgetDom
