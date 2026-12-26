/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import GeneratedLean.VDec.MlKemV5Encaps1DecompShards.Meta -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Hash.Keccak
public import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import ProofLib.Arm64.Sep.Tactics

/-!
# ProofLib V5 Phase 1 for `mlkem768::incremental::encapsulate1_serialized` (`b0..b4` -> `b8`)

Steps `mlkemV5Encaps1_l1` under `keptAllocaPlan 16896` from entry block `0` through:
- `b0`: stack-probe zero stores at `ab 0 + {12800, 8704, 4608, 512}` and the `32 ≤ ssLen.toNat`
  guard branching to `b2`, then materializing the remaining uninit stack slices at `b2` op `0`;
- `b2`: spilling entry arguments (`ssPtr, sretPtr, randPtr, esPtr, esLen`) to `stack[0..40)`,
  packing `randBytes ++ hdr64.drop 32` (`64` B) at `stack[2224..2288)` and the dual slice
  descriptor at `stack[14016..14048)`, invoking external `keccak2<72, 0x06>` (`sym 0`, `ccId 1`),
  storing `ss` at `stack[6800..6832)` and `coins` at `stack[6832..6864)`, and zero-initializing
  `stack[5632..5840)`;
- `b3` + `b4`: zero-initializing `stack[5328..5632)`, calling `memset` (`sym 1`, `ccId 1`) on
  `stack[4304..5328)`, calling `memcpy` (`sym 2`, `ccId 1`) 3× to zero `A^T[0..2]` at
  `stack[6864..11472)`, spilling `SampleNTT` pointers (`ab 0 + 0xdc8`, `ab 0 + 0x8bb`), duplicated
  `seed = hdr64.take 32` vectors (`stack[352..416)`), and `.rodata` masks (`stack[48..80)` and
  `stack[336..352)`), and branching to block `8` with `b8Args (ab 0) (envCtx.symAddr 5)`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1V5Prologue

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AsmCore (word64OfBytesLE word128OfBytesLE)
open AtomSep (Dfrac SepProp Entails emp ptsTo ptsTo_append ptsToUninit ptsToUninit_split)
open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open CryptoGames.SHA3 (sha3_512List)
open GeneratedLean.VDec.MlKemV5Encaps1Decomp (mlkemV5Encaps1_l1)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (
  SymVal SymBuf SymBuf.Matches SymBufsMatch
  symBufsMatch_nil symBufsMatch_cons symBufsMatch_cons_elim symBases symBases_agree
  lookupNat symEnvGet stepMlKemOpsFast
  keptAllocaPlan arm64WpFuncM_of_stepMlKemOpsFast
  wpOps_cons_pure_val_arm64 wpOps_cons_load_materialize_arm64 wpOps_cons_store_uninit_arm64
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (dup2x64)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane64)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (sha3_512List_length)

/-! ## 1. Public Interface Contracts, `b8Args`, & Phase-1 Stack Postcondition -/

/-- External `keccak2<72, 0x06>` (`SHA3-512`) contract at `(sym := 0, ccId := 1)` for 64-byte
    single-buffer hashes overwriting initialized 64-byte output slices. -/
@[expose] def Encaps1Keccak72Ok (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (msgPtr : BitVec 64) (msg oldOut0 oldOut1 : List (BitVec 8)),
    msg.length = 64 → oldOut0.length = 64 → oldOut1.length = 64 →
    msgPtr.toNat + 64 ≤ 2 ^ 64 →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 0 1 spec ∧
      (∀ descPtr out0Ptr out1Ptr : BitVec 64,
        descPtr.toNat + 32 ≤ 2 ^ 64 →
        out0Ptr.toNat + 64 ≤ 2 ^ 64 →
        out1Ptr.toNat + 64 ≤ 2 ^ 64 →
        (ptsTo descPtr .full (leBytes64 msgPtr ++ leBytes64 64#64 ++ leBytes64 msgPtr ++ leBytes64 64#64) ∗
          ptsTo msgPtr .full msg ∗
          ptsTo out0Ptr .full oldOut0 ∗
          ptsTo out1Ptr .full oldOut1) ⊢
          spec.pre [.int .w64 descPtr, .int .w64 out0Ptr, .int .w64 out1Ptr]) ∧
      (∀ descPtr out0Ptr out1Ptr : BitVec 64, ∀ rets : List Val,
        spec.post [.int .w64 descPtr, .int .w64 out0Ptr, .int .w64 out1Ptr] rets ⊢
          ptsTo descPtr .full (leBytes64 msgPtr ++ leBytes64 64#64 ++ leBytes64 msgPtr ++ leBytes64 64#64) ∗
          ptsTo msgPtr .full msg ∗
          ptsTo out0Ptr .full (sha3_512List msg) ∗
          ptsTo out1Ptr .full (sha3_512List msg) ∗
          ⌜∃ r0 : BitVec 64, rets = [.int .w64 r0]⌝)

/-- External `memset` contract at `(sym := 1, ccId := 1)` for 1024-byte zero-fills. -/
@[expose] def Encaps1Memset1024Ok (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (oldBs : List (BitVec 8)),
    oldBs.length = 1024 →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 1 1 spec ∧
      (∀ dst : BitVec 64,
        dst.toNat + 1024 ≤ 2 ^ 64 →
        ptsTo dst .full oldBs ⊢
          spec.pre [.int .w64 dst, .int .w64 0#64, .int .w64 1024#64]) ∧
      (∀ dst : BitVec 64, ∀ rets : List Val,
        spec.post [.int .w64 dst, .int .w64 0#64, .int .w64 1024#64] rets ⊢
          ptsTo dst .full (List.replicate 1024 0#8) ∗ ⌜rets = [.int .w64 dst]⌝)

/-- External `memcpy` contract at `(sym := 2, ccId := 1)` for 1536-byte full-ownership copies. -/
@[expose] def Encaps1Memcpy1536Ok (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (dstBs srcBs : List (BitVec 8)),
    dstBs.length = 1536 → srcBs.length = 1536 →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 2 1 spec ∧
      (∀ dst src : BitVec 64,
        dst.toNat + 1536 ≤ 2 ^ 64 → src.toNat + 1536 ≤ 2 ^ 64 →
        (ptsTo dst .full dstBs ∗ ptsTo src .full srcBs) ⊢
          spec.pre [.int .w64 dst, .int .w64 src, .int .w64 1536#64]) ∧
      (∀ dst src : BitVec 64, ∀ rets : List Val,
        spec.post [.int .w64 dst, .int .w64 src, .int .w64 1536#64] rets ⊢
          ptsTo dst .full srcBs ∗ ptsTo src .full srcBs ∗ ⌜rets = [.int .w64 dst]⌝)

/-- Exact 11 entry arguments passed from `b4` into `b8` (`SampleNTT` outer row loop header). -/
@[expose] def b8Args (ab0 keccakRcPtr : BitVec 64) : List Val :=
  [ .int .w64 (ab0 + 16960#64),
    .int .w64 keccakRcPtr,
    .int .w64 (ab0 + 4304#64),
    .int .w64 (ab0 + 12480#64),
    .int .w64 (ab0 + 2488#64),
    .int .w64 544#64,
    .int .w64 (ab0 + 14280#64),
    .int .w64 (ab0 + 14016#64),
    .int .w64 0#64,
    .int .w64 (ab0 + 14027#64),
    .int .w64 256#64 ]

/-- Known stack-slice invariant on `alloca 0` (`16896` B at `ab 0`) upon entering block `8`. -/
structure Encaps1Phase1Stack
    (ab0 sretPtr randPtr esPtr esLen ssPtr : BitVec 64)
    (hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes stack : List (BitVec 8)) : Prop where
  len : stack.length = 16896
  ssPtr_eq : (stack.drop 0).take 8 = leBytes64 ssPtr
  sretPtr_eq : (stack.drop 8).take 8 = leBytes64 sretPtr
  randPtr_eq : (stack.drop 16).take 8 = leBytes64 randPtr
  esPtr_eq : (stack.drop 24).take 8 = leBytes64 esPtr
  esLen_eq : (stack.drop 32).take 8 = leBytes64 esLen
  ptrDc8_eq : (stack.drop 40).take 8 = leBytes64 (ab0 + 3528#64)
  ro20_eq : (stack.drop 48).take 16 = ro20Bytes
  ro10_eq : (stack.drop 64).take 16 = ro10Bytes
  ptr8bb_eq : (stack.drop 88).take 8 = leBytes64 (ab0 + 2235#64)
  ro0_eq : (stack.drop 336).take 16 = ro0Bytes
  seedDup3_eq : (stack.drop 352).take 16 = leBytes128 (dup2x64 (word64OfBytesLE (hdr64.take 32) 24))
  seedDup2_eq : (stack.drop 368).take 16 = leBytes128 (dup2x64 (word64OfBytesLE (hdr64.take 32) 16))
  seedDup1_eq : (stack.drop 384).take 16 = leBytes128 (dup2x64 (word64OfBytesLE (hdr64.take 32) 8))
  seedDup0_eq : (stack.drop 400).take 16 = leBytes128 (dup2x64 (word64OfBytesLE (hdr64.take 32) 0))
  scratchZero_eq : (stack.drop 4304).take 1536 = List.replicate 1536 0#8
  ss_eq : (stack.drop 6800).take 32 = (sha3_512List (randBytes ++ hdr64.drop 32)).take 32
  coins_eq : (stack.drop 6832).take 32 = (sha3_512List (randBytes ++ hdr64.drop 32)).drop 32
  aTransZero_eq : (stack.drop 6864).take 4608 = List.replicate 4608 0#8

/-- `keptAllocaPlan 16896` is valid for `mlkemV5Encaps1_l1` (`O(1)`, without touching `.blocks`). -/
theorem encaps1V5_keptPlan_valid :
    checkMem2Reg mlkemV5Encaps1_l1 (keptAllocaPlan 16896) = true := by
  have hA : mlkemV5Encaps1_l1.allocas = [{ size := 16896, align := 16 }] := rfl
  simp only [checkMem2Reg, checkPlanValid, checkPlanLayout, checkEntryAbs, keptAllocaPlan, hA]
  decide

/-! ## 2. Pure Byte-Slice, BitVec, & Buffer-Framing Lemmas -/

private theorem val_encodeLE_w64_eq (v : BitVec 64) : Val.encodeLE .w64 (.int .w64 v) = leBytes64 v := by
  simp [Val.encodeLE, leBytes64, AsmCore.leBytes64]

private theorem val_encodeLE_w128_eq (v : BitVec 128) : Val.encodeLE .w128 (.v128 v) = leBytes128 v := by
  simp [Val.encodeLE, leBytes128, AsmCore.leBytes128]

private theorem chunk16_of_bytes (bs : List (BitVec 8)) (k : Nat) (hk : 16 * k + 16 ≤ bs.length) :
    (bs.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (word128OfBytesLE bs (16 * k))) := by
  rw [← ProofLib.Core.V5.val_decodeLE_w128_slice bs (16 * k)]
  exact (Val.encodeLE_decodeLE .w128 (by simp; omega)).symm

private theorem leBytes128_word128OfBytesLE_eq {bs : List (BitVec 8)} (hLen : bs.length = 16) :
    leBytes128 (word128OfBytesLE bs 0) = bs := by
  have h := chunk16_of_bytes bs 0 (by omega)
  simp only [Nat.mul_zero, List.drop_zero, val_encodeLE_w128_eq] at h
  rw [← hLen, List.take_length] at h; exact h.symm

private theorem bv64_or_11_of_mod16 (a : BitVec 64) (off : Nat)
    (ha : a.toNat % 16 = 0) (hoff : off % 16 = 0) :
    (a + BitVec.ofNat 64 off) ||| 11#64 = a + BitVec.ofNat 64 (off + 11) := by
  have hSum : (a + BitVec.ofNat 64 off).toNat % 16 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : (2 ^ 64 : Nat) % 16 = 0 := by decide
    omega
  rw [show BitVec.ofNat 64 (off + 11) = BitVec.ofNat 64 off + 11#64 from by simp [BitVec.ofNat_add],
    ← BitVec.add_assoc]
  generalize a + BitVec.ofNat 64 off = x at hSum ⊢; bv_solve

private theorem lane64_word128OfBytesLE_0 (bs : List (BitVec 8)) (off : Nat) :
    lane64 (word128OfBytesLE bs off) 0 = word64OfBytesLE bs off := by
  simp only [lane64, word128OfBytesLE, word64OfBytesLE, AsmCore.word128OfBytesLE, AsmCore.word64OfBytesLE]; bv_solve

private theorem lane64_word128OfBytesLE_1 (bs : List (BitVec 8)) (off : Nat) :
    lane64 (word128OfBytesLE bs off) 1 = word64OfBytesLE bs (off + 8) := by
  simp only [lane64, word128OfBytesLE, word64OfBytesLE, AsmCore.word128OfBytesLE,
    AsmCore.word64OfBytesLE, show off + 8 + 4 = off + 12 by omega]; bv_solve

private theorem word64OfBytesLE_take32 {bs : List (BitVec 8)} {off : Nat} (hoff : off + 8 ≤ 32) :
    word64OfBytesLE (bs.take 32) off = word64OfBytesLE bs off := by
  have hGet : ∀ k < 8, (bs.take 32).getD (off + k) 0#8 = bs.getD (off + k) 0#8 := fun k hk => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : off + k < 32)]
  have hGet0 : (bs.take 32).getD off 0#8 = bs.getD off 0#8 := by simpa only [Nat.add_zero] using hGet 0 (by omega)
  have hGet4 : ∀ k < 4, (bs.take 32).getD (off + 4 + k) 0#8 = bs.getD (off + 4 + k) 0#8 := fun k hk => by
    rw [show off + 4 + k = off + (4 + k) by omega]; exact hGet (4 + k) (by omega)
  have hGet40 : (bs.take 32).getD (off + 4) 0#8 = bs.getD (off + 4) 0#8 := by simpa only [Nat.add_zero] using hGet4 0 (by omega)
  simp only [word64OfBytesLE, AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE,
    hGet0, hGet 1 (by omega), hGet 2 (by omega), hGet 3 (by omega),
    hGet40, hGet4 1 (by omega), hGet4 2 (by omega), hGet4 3 (by omega)]

private theorem map_set_symVal_eval (bases : Nat → BitVec 64) (senv : List SymVal)
    (idx : Nat) (sv : SymVal) (hEq : ∀ old, senv[idx]? = some old → sv.eval bases = old.eval bases) :
    (senv.set idx sv).map (SymVal.eval bases) = senv.map (SymVal.eval bases) := by
  induction senv generalizing idx with
  | nil => rfl
  | cons a tl ih =>
      cases idx with
      | zero => simp only [List.set_cons_zero, List.map_cons]; rw [hEq a rfl]
      | succ n => simp only [List.set_cons_succ, List.map_cons]; rw [ih n (fun old h => hEq old h)]

private theorem slice_concat_eq {bs : List (BitVec 8)} {off len1 len2 : Nat} {a b : List (BitVec 8)}
    (h1 : (bs.drop off).take len1 = a) (h2 : (bs.drop (off + len1)).take len2 = b) :
    (bs.drop off).take (len1 + len2) = a ++ b := by
  rw [List.take_add, List.drop_drop, h1, h2]

private theorem slice_zeros_16_chain {bs : List (BitVec 8)} {off n : Nat}
    (h16 : ∀ j < n, (bs.drop (off + 16 * j)).take 16 = Val.encodeLE .w128 (.v128 0#128)) :
    (bs.drop off).take (16 * n) = List.replicate (16 * n) 0#8 := by
  have hZ : Val.encodeLE .w128 (.v128 0#128) = List.replicate 16 0#8 := by decide +kernel
  induction n with
  | zero => simp
  | succ m ih =>
      rw [show 16 * (m + 1) = 16 * m + 16 by omega, List.take_add, List.drop_drop,
        ih (fun j hj => h16 j (by omega)), h16 m (by omega), hZ, List.replicate_add]

private theorem drop_take_splice_self {pre mid suf : List (BitVec 8)} :
    ((pre ++ mid ++ suf).drop pre.length).take mid.length = mid := by
  simp [List.append_assoc]

private theorem drop_take_splice_lt {pre mid suf : List (BitVec 8)} {off len : Nat} (hLt : off + len ≤ pre.length) :
    ((pre ++ mid ++ suf).drop off).take len = (pre.drop off).take len := by
  rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

private theorem drop_take_splice_ge {pre mid suf : List (BitVec 8)} {off len : Nat} (hGe : pre.length + mid.length ≤ off) :
    ((pre ++ mid ++ suf).drop off).take len = (suf.drop (off - (pre.length + mid.length))).take len := by
  rw [List.drop_append, List.drop_of_length_le (by simp; omega), List.nil_append, List.length_append]

private theorem splice_sub_slice_pres {bs mid' : List (BitVec 8)} {off len off' len' : Nat}
    (hBnd : off + len ≤ bs.length) (hMid : mid'.length = len)
    (hDisj : off' + len' ≤ off ∨ off + len ≤ off') :
    (((bs.take off ++ mid' ++ bs.drop (off + len)).drop off').take len') = (bs.drop off').take len' := by
  have hPreLen : (bs.take off).length = off := by simp; omega
  rcases hDisj with hLt | hGe
  · rw [drop_take_splice_lt (by omega), List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  · rw [drop_take_splice_ge (by omega), hPreLen, hMid, List.drop_drop, show off + len + (off' - (off + len)) = off' by omega]

private theorem drop_take_of_take_eq {bs : List (BitVec 8)} {n off len : Nat} (hLe : off + len ≤ n) :
    ((bs.take n).drop off).take len = (bs.drop off).take len := by
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

private theorem slice_two_16 {bs src : List (BitVec 8)} {off srcOff : Nat}
    (h0 : (bs.drop off).take 16 = Val.encodeLE .w128 (.v128 (word128OfBytesLE src srcOff)))
    (h1 : (bs.drop (off + 16)).take 16 = Val.encodeLE .w128 (.v128 (word128OfBytesLE src (srcOff + 16))))
    (hMod : srcOff % 16 = 0) (hLen : srcOff + 32 ≤ src.length) :
    (bs.drop off).take 32 = (src.drop srcOff).take 32 := by
  obtain ⟨k, rfl⟩ : ∃ k, srcOff = 16 * k := ⟨srcOff / 16, by omega⟩
  have ha := h0.trans (chunk16_of_bytes src k (by omega)).symm
  have hb := h1.trans (by simpa only [show 16 * (k + 1) = 16 * k + 16 by omega] using
    (chunk16_of_bytes src (k + 1) (by omega)).symm)
  rw [show (32 : Nat) = 16 + 16 by decide, slice_concat_eq ha hb, List.take_add, List.drop_drop]

private def ptsToSegs (base : BitVec 64) : List (List (BitVec 8)) → SepProp
  | [] => emp | [b] => ptsTo base .full b
  | b :: c :: bs => ptsTo base .full b ∗ ptsToSegs (base + BitVec.ofNat 64 b.length) (c :: bs)

private theorem ptsToSegs_eq (base : BitVec 64) : ∀ (segs : List (List (BitVec 8))),
    segs ≠ [] → segs.flatten.length ≤ 2 ^ 64 → ptsTo base .full segs.flatten = ptsToSegs base segs
  | [], hNe, _ => absurd rfl hNe
  | [b], _, _ => by simp [ptsToSegs]
  | b :: c :: bs, _, hMax => by
      rw [List.flatten_cons, ptsToSegs,
        ptsTo_append (h := by simpa only [List.flatten_cons, List.length_append] using hMax),
        ptsToSegs_eq (base + BitVec.ofNat 64 b.length) (c :: bs) (by simp)
          (by simp only [List.flatten_cons, List.length_append] at hMax ⊢; omega)]

private theorem ptsTo_split_sub (base : BitVec 64) (bs : List (BitVec 8)) (off len : Nat)
    (hBnd : off + len ≤ bs.length) (hMax : bs.length ≤ 2 ^ 64) :
    ptsTo base .full bs =
      (ptsTo base .full (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 off) .full ((bs.drop off).take len) ∗
       ptsTo (base + BitVec.ofNat 64 (off + len)) .full (bs.drop (off + len))) := by
  have hEq : bs = [bs.take off, (bs.drop off).take len, bs.drop (off + len)].flatten := by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hS := ptsToSegs_eq base [bs.take off, (bs.drop off).take len, bs.drop (off + len)]
    (by simp) (by rw [← hEq]; exact hMax)
  rw [← hEq] at hS
  simpa only [ptsToSegs, show (bs.take off).length = off by simp; omega,
    show ((bs.drop off).take len).length = len by simp; omega, BitVec.add_assoc, ← BitVec.ofNat_add] using hS

private theorem ptsTo_merge_sub (base : BitVec 64) (pre mid suf : List (BitVec 8))
    (hMax : pre.length + mid.length + suf.length ≤ 2 ^ 64) :
    (ptsTo base .full pre ∗ ptsTo (base + BitVec.ofNat 64 pre.length) .full mid ∗
     ptsTo (base + BitVec.ofNat 64 (pre.length + mid.length)) .full suf) =
      ptsTo base .full (pre ++ mid ++ suf) := by
  have hS := ptsToSegs_eq base [pre, mid, suf] (by simp) (by simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append]; omega)
  simpa only [ptsToSegs, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc,
    BitVec.add_assoc, ← BitVec.ofNat_add] using hS.symm

private def ptsToUninitSegs (base : BitVec 64) : List Nat → SepProp
  | [] => emp | [n] => ptsToUninit base n
  | n :: m :: ns => ptsToUninit base n ∗ ptsToUninitSegs (base + BitVec.ofNat 64 n) (m :: ns)

private theorem ptsToUninitSegs_eq (base : BitVec 64) : ∀ (ns : List Nat),
    ns ≠ [] → ns.sum ≤ 2 ^ 64 → ptsToUninit base ns.sum = ptsToUninitSegs base ns
  | [], hNe, _ => absurd rfl hNe
  | [n], _, _ => by simp [ptsToUninitSegs]
  | n :: m :: ns, _, hMax => by
      rw [List.sum_cons, ptsToUninitSegs,
        ptsToUninit_split base n (m :: ns).sum (by simpa only [List.sum_cons] using hMax),
        ptsToUninitSegs_eq (base + BitVec.ofNat 64 n) (m :: ns) (by simp)
          (by simp only [List.sum_cons] at hMax ⊢; omega)]

private theorem lookupNat_mem {α : Type} {l : List (Nat × α)} {k : Nat} {v : α}
    (h : lookupNat l k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => cases h
  | cons hd tl ih =>
      simp only [lookupNat, Nat.beq_eq] at h
      split at h
      · rename_i hEq; cases h; subst hEq; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

private theorem sb_matches_caches {ab0 : BitVec 64} {len : Nat} {stack : List (BitVec 8)}
    {c16 : List (Nat × BitVec 128)} {c8 : List (Nat × BitVec 64)}
    (hLen : stack.length = len) (hBnd : len ≤ 2 ^ 64)
    (h16 : ∀ p ∈ c16, p.1 % 16 = 0 ∧ p.1 + 16 ≤ len ∧
      (stack.drop p.1).take 16 = Val.encodeLE .w128 (.v128 p.2))
    (h8 : ∀ p ∈ c8, p.1 % 8 = 0 ∧ p.1 + 8 ≤ len ∧
      (stack.drop p.1).take 8 = leBytes64 p.2) :
    ({ base := ab0, len := len, cache16 := c16, cache8 := c8 } : SymBuf).Matches (.init ab0 .full stack) :=
  ⟨stack, rfl, hLen, hBnd, fun _ h => (by cases h),
   fun _ _ hLk => h16 _ (lookupNat_mem hLk),
   fun _ _ hLk => by
     rcases h8 _ (lookupNat_mem hLk) with ⟨hA, hB, hE⟩
     exact ⟨hA, hB, by rw [val_encodeLE_w64_eq, hE]⟩,
   fun _ _ h => (by cases h)⟩

private theorem exists_of_bind_eq_some {α γ : Type} {oa : Option α} {f : α → BitVec 64 → Option γ} {c : γ}
    (h : ∀ y : BitVec 64, (oa.bind (fun a => f a y)) = some c) :
    ∃ a, oa = some a ∧ ∀ y : BitVec 64, f a y = some c := by
  cases hA : oa with
  | none => have h0 := h 0#64; rw [hA] at h0; cases h0
  | some a => exact ⟨a, rfl, fun y => by have hy := h y; rwa [hA] at hy⟩

private theorem slice_zeros_16_from_cache {sb : SymBuf} {stack : List (BitVec 8)}
    (hM : sb.Matches (.init sb.base .full stack)) (off n : Nat)
    (hAll : (List.range n).all (fun j => lookupNat sb.cache16 (off + 16 * j) == some 0#128) = true) :
    (stack.drop off).take (16 * n) = List.replicate (16 * n) 0#8 :=
  slice_zeros_16_chain fun j hj => by
    have hMem : j ∈ List.range n := List.mem_range.mpr hj
    have hEq := beq_iff_eq.mp (List.all_eq_true.mp hAll j hMem)
    exact (hM.get_cache16 hEq).2.2

/-! ## 3. `keptAllocaPlan 16896` Unwrap / Rewrap & `b0` Uninit Prologue (`b0 -> b2`) -/

private theorem keptAllocaPlan_parts :
    allSlotPartitions mlkemV5Encaps1_l1.allocas (keptAllocaPlan 16896) =
      [(0, [SlotPiece.kept 0 0 16896])] := by
  have hA : mlkemV5Encaps1_l1.allocas = [{ size := 16896, align := 16 }] := rfl
  simp only [allSlotPartitions, keptAllocaPlan, hA]; rfl

private theorem keptAllocaPlan_fields_emp (ab : AllocaId → BitVec 64) :
    planFieldsRes arm64V4Arch.logic mlkemV5Encaps1_l1.allocas (keptAllocaPlan 16896) ab [] = emp := by
  dsimp only [planFieldsRes]
  rw [keptAllocaPlan_parts]
  change (emp ∗ emp) = emp
  exact AtomSep.sepConj_emp emp

private theorem keptAllocaPlan_pads_eq (ab : AllocaId → BitVec 64) :
    planPadsRes arm64V4Arch.logic mlkemV5Encaps1_l1.allocas (keptAllocaPlan 16896) ab =
      (⌜(ab 0).toNat + 16896 ≤ 2 ^ 64⌝ ∗ emp ∗ emp) := by
  have hA : mlkemV5Encaps1_l1.allocas = [{ size := 16896, align := 16 }] := rfl
  dsimp only [planPadsRes]
  rw [hA]
  rfl

private theorem arm64WpPromotedBlock_kept_intro
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {blkId : BlockId} {args : List Val} {P : SepProp}
    (h : P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg mlkemV5Encaps1_l1 ab
        (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5Encaps1_l1.allocas ab ∗ post rets))
        (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5Encaps1_l1.allocas ab ∗ tailPost rets))
        (fun o _ => onExit o) blkId args) :
    P ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1
        (keptAllocaPlan 16896) post tailPost blkId args [] := by
  dsimp only [arm64WpPromotedBlock, wpPromotedBlock]
  rw [keptAllocaPlan_fields_emp, keptAllocaPlan_pads_eq]
  change P ⊢ (⌜_⌝ -∗ emp -∗ (⌜_⌝ ∗ emp ∗ emp) -∗ _)
  refine AtomSep.sepImp_intro ?_
  refine AtomSep.pure_sepConj_elim_right fun _ => ?_
  refine AtomSep.sepImp_intro ?_
  rw [AtomSep.sepConj_emp]
  refine AtomSep.sepImp_intro ?_
  rw [AtomSep.sepConj_emp, AtomSep.sepConj_emp]
  exact AtomSep.pure_sepConj_elim_right fun _ => h

private theorem arm64WpPromotedBlock_kept_elim
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {blkId : BlockId} {args : List Val} {P : SepProp}
    (hab : (ab 0).toNat + 16896 ≤ 2 ^ 64)
    (h : P ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1
        (keptAllocaPlan 16896) post tailPost blkId args []) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg mlkemV5Encaps1_l1 ab
        (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5Encaps1_l1.allocas ab ∗ post rets))
        (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5Encaps1_l1.allocas ab ∗ tailPost rets))
        (fun o _ => onExit o) blkId args := by
  dsimp only [arm64WpPromotedBlock, wpPromotedBlock] at h
  rw [keptAllocaPlan_fields_emp, keptAllocaPlan_pads_eq] at h
  change P ⊢ (⌜_⌝ -∗ emp -∗ (⌜_⌝ ∗ emp ∗ emp) -∗ _) at h
  have hWf : RegEnvWf (keptAllocaPlan 16896).fields [] ∧
      AbsEnvMatches ab (entryAbsAt (keptAllocaPlan 16896) blkId).reverse args.reverse := by
    refine ⟨?_, ?_⟩
    · simp [RegEnvWf, keptAllocaPlan]
    · intro v; simp [entryAbsAt, keptAllocaPlan, absEnvGet, AbsPtr.matches]
  have h1 := AtomSep.Entails.trans (AtomSep.pure_sepConj_intro_right hWf (AtomSep.Entails.refl P))
    (AtomSep.sepImp_elim h)
  have h2 := AtomSep.sepImp_elim h1
  rw [AtomSep.sepConj_emp] at h2
  have h3 := AtomSep.sepImp_elim h2
  have h4 : P ⊢ (P ∗ (⌜(ab 0).toNat + 16896 ≤ 2 ^ 64⌝ ∗ emp ∗ emp)) := by
    rw [AtomSep.sepConj_emp, AtomSep.sepConj_emp]
    exact AtomSep.pure_sepConj_intro_right hab (AtomSep.Entails.refl P)
  exact AtomSep.Entails.trans h4 h3

private theorem wpBlockTerm_b2_materialize_uninit
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {args : List Val} {uAddr : BitVec 64} {uLen : Nat} {R : SepProp}
    (h : ∀ bs : List (BitVec 8), bs.length = uLen →
      (ptsTo uAddr .full bs ∗ R) ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg mlkemV5Encaps1_l1 ab
        post tailPost (fun o _ => onExit o) 2 args) :
    (ptsToUninit uAddr uLen ∗ R) ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg mlkemV5Encaps1_l1 ab
        post tailPost (fun o _ => onExit o) 2 args := by
  have hBlk2 : mlkemV5Encaps1_l1.blocks[2]? = some (mlkemV5Encaps1_l1.blocks[2]!) := rfl
  have hOps2 : ∃ rest, (mlkemV5Encaps1_l1.blocks[2]!).ops = .load .w128 4 :: rest := ⟨_, rfl⟩
  rcases hOps2 with ⟨rest, hOps2⟩
  refine AtomSep.Entails.trans ?_
    (wpBlockTerm_unfold arm64V4Arch .erased envCtx cfg mlkemV5Encaps1_l1 ab post tailPost (fun o _ => onExit o) 2 args)
  dsimp only [wpBlockStep]; rw [hBlk2]; dsimp only
  rw [arm64V4Arch.emitLeak_erased, arm64V4Arch.logic.emp_sepConj, hOps2]
  refine wpOps_cons_load_materialize_arm64 fun bs hLen => ?_
  have h' := AtomSep.Entails.trans (h bs hLen)
    (wpBlockTerm_elim arm64V4Arch .erased envCtx cfg mlkemV5Encaps1_l1 ab post tailPost (fun o _ => onExit o) 2 args)
  dsimp only [wpBlockStep] at h'; rw [hBlk2] at h'; dsimp only at h'
  rw [arm64V4Arch.emitLeak_erased, arm64V4Arch.logic.emp_sepConj, hOps2] at h'
  exact h'

/-- Step `b0` (`ptsToUninit (ab 0) 16896`, 4 stack-probe stores + `ssLen ≥ 32` branch) to `b2`,
    materializing the remaining uninit stack slices at `b2` op `0` into `ptsTo (ab 0) .full stack0`. -/
private theorem step_b0_uninit_to_b2
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr hdrPtr randPtr esPtr esLen ssPtr ssLen : BitVec 64} {R : SepProp}
    (hab : (ab 0).toNat + 16896 ≤ 2 ^ 64)
    (hss : 32 ≤ ssLen.toNat)
    (hCont : ∀ stack0 : List (BitVec 8), stack0.length = 16896 →
      (ptsTo (ab 0) .full stack0 ∗ R) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
          post tailPost 2
          [.int .w64 sretPtr, .int .w64 hdrPtr, .int .w64 randPtr, .int .w64 esPtr,
           .int .w64 esLen, .int .w64 ssPtr, .int .w64 (ab 0 + 16960#64)] []) :
    (ptsToUninit (ab 0) 16896 ∗ R) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
        post tailPost 0
        [.int .w64 sretPtr, .int .w64 hdrPtr, .int .w64 randPtr, .int .w64 esPtr,
         .int .w64 esLen, .int .w64 ssPtr, .int .w64 ssLen] [] := by
  refine arm64WpPromotedBlock_kept_intro ?_
  refine AtomSep.Entails.trans ?_
    (wpBlockTerm_unfold arm64V4Arch .erased envCtx cfg mlkemV5Encaps1_l1 ab _ _ (fun o _ => onExit o) 0 _)
  dsimp only [wpBlockStep]
  have hBlk0 : mlkemV5Encaps1_l1.blocks[0]? = some (mlkemV5Encaps1_l1.blocks[0]!) := rfl
  rw [hBlk0]; dsimp only
  rw [arm64V4Arch.emitLeak_erased, arm64V4Arch.logic.emp_sepConj]
  have hUninitSplit : ptsToUninit (ab 0) 16896 =
      (ptsToUninit (ab 0) 512 ∗ ptsToUninit (ab 0 + 512#64) 8 ∗
       ptsToUninit (ab 0 + 520#64) 4088 ∗ ptsToUninit (ab 0 + 4608#64) 8 ∗
       ptsToUninit (ab 0 + 4616#64) 4088 ∗ ptsToUninit (ab 0 + 8704#64) 8 ∗
       ptsToUninit (ab 0 + 8712#64) 4088 ∗ ptsToUninit (ab 0 + 12800#64) 8 ∗
       ptsToUninit (ab 0 + 12808#64) 4088) := by
    have hEq := ptsToUninitSegs_eq (ab 0) [512, 8, 4088, 8, 4088, 8, 4088, 8, 4088] (by simp) (by decide)
    simpa only [ptsToUninitSegs, List.sum_cons, List.sum_nil, BitVec.add_assoc,
      ← BitVec.ofNat_add, Nat.reduceAdd] using hEq
  rw [hUninitSplit]
  have hOps0 : (mlkemV5Encaps1_l1.blocks[0]!).ops =
      [ Op.pure (.allocaAddr 0 16960) [],
        Op.pure (.allocaAddr 0 12800) [], Op.pure (.const .w64 0#64) [], Op.store .w64 1 0,
        Op.pure (.allocaAddr 0 8704) [], Op.pure (.const .w64 0#64) [], Op.store .w64 1 0,
        Op.pure (.allocaAddr 0 4608) [], Op.pure (.const .w64 0#64) [], Op.store .w64 1 0,
        Op.pure (.allocaAddr 0 512) [], Op.pure (.const .w64 0#64) [], Op.store .w64 1 0,
        Op.pure (.const .w64 32#64) [], Op.pure (.bin .sub .w64) [10, 0],
        Op.pure (.const .w64 0#64) [], Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1], Op.pure (.cmp .uge .w64) [14, 4],
        Op.pure (.ovf .subS .w64) [15, 5] ] := rfl
  have hTerm0 : (mlkemV5Encaps1_l1.blocks[0]!).term =
      Term.condBr 1 2 [22, 21, 20, 19, 18, 17, 15] 1 [22] := rfl
  have hRev0 :
      ([Val.int .w64 sretPtr, Val.int .w64 hdrPtr, Val.int .w64 randPtr, Val.int .w64 esPtr,
        Val.int .w64 esLen, Val.int .w64 ssPtr, Val.int .w64 ssLen]).reverse =
      [Val.int .w64 ssLen, Val.int .w64 ssPtr, Val.int .w64 esLen, Val.int .w64 esPtr,
       Val.int .w64 randPtr, Val.int .w64 hdrPtr, Val.int .w64 sretPtr] := rfl
  rw [hOps0, hTerm0, hRev0]
  refine wpOps_cons_pure_val_arm64 (.int .w64 (ab 0 + 16960#64)) rfl ?_
  refine wpOps_cons_pure_val_arm64 (.int .w64 (ab 0 + 12800#64)) rfl ?_
  refine wpOps_cons_pure_val_arm64 (.int .w64 0#64) rfl ?_
  refine AtomSep.Entails.trans (by sep_perm)
    (wpOps_cons_store_uninit_arm64 (addr := ab 0 + 12800#64) (v := .int .w64 0#64) rfl rfl ?_)
  refine wpOps_cons_pure_val_arm64 (.int .w64 (ab 0 + 8704#64)) rfl ?_
  refine wpOps_cons_pure_val_arm64 (.int .w64 0#64) rfl ?_
  refine AtomSep.Entails.trans (by sep_perm)
    (wpOps_cons_store_uninit_arm64 (addr := ab 0 + 8704#64) (v := .int .w64 0#64) rfl rfl ?_)
  refine wpOps_cons_pure_val_arm64 (.int .w64 (ab 0 + 4608#64)) rfl ?_
  refine wpOps_cons_pure_val_arm64 (.int .w64 0#64) rfl ?_
  refine AtomSep.Entails.trans (by sep_perm)
    (wpOps_cons_store_uninit_arm64 (addr := ab 0 + 4608#64) (v := .int .w64 0#64) rfl rfl ?_)
  refine wpOps_cons_pure_val_arm64 (.int .w64 (ab 0 + 512#64)) rfl ?_
  refine wpOps_cons_pure_val_arm64 (.int .w64 0#64) rfl ?_
  refine AtomSep.Entails.trans (by sep_perm)
    (wpOps_cons_store_uninit_arm64 (addr := ab 0 + 512#64) (v := .int .w64 0#64) rfl rfl ?_)
  refine wpOps_cons_pure_val_arm64 (.int .w64 32#64) rfl ?_
  refine wpOps_cons_pure_val_arm64 (.int .w64 (ssLen - 32#64)) rfl ?_
  refine wpOps_cons_pure_val_arm64 (.int .w64 0#64) rfl ?_
  refine wpOps_cons_pure_val_arm64 (.bool (BitVec.slt (ssLen - 32#64) 0#64)) rfl ?_
  refine wpOps_cons_pure_val_arm64 (.bool ((ssLen - 32#64) == 0#64)) rfl ?_
  refine wpOps_cons_pure_val_arm64 (.bool true)
    (by simp only [evalCorePureOp, evalCmpPred, Val.asInt, envGetList, envGet, BitVec.ule,
      List.map, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, ↓reduceDIte, Val.bool.injEq, decide_eq_true_eq, BitVec.toNat_ofNat]; exact hss) ?_
  refine MlKemV5BufSim.wpOps_cons_pure_arm64 ?_
  dsimp only [wpOps, wpTerm]
  rw [arm64V4Arch.emitLeak_erased, arm64V4Arch.logic.emp_sepConj]
  change _ ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg mlkemV5Encaps1_l1 ab _ _ (fun o _ => onExit o) 2
    [.int .w64 sretPtr, .int .w64 hdrPtr, .int .w64 randPtr, .int .w64 esPtr,
     .int .w64 esLen, .int .w64 ssPtr, .int .w64 (ab 0 + 16960#64)]
  -- Now at `wpBlockTerm ... 2 [...]`; materialize the 5 uninit slices of `ab 0`
  refine AtomSep.Entails.trans (by sep_perm)
    (wpBlockTerm_b2_materialize_uninit (uAddr := ab 0) (uLen := 512) fun g0 hg0 => ?_)
  refine AtomSep.Entails.trans (by sep_perm)
    (wpBlockTerm_b2_materialize_uninit (uAddr := ab 0 + 520#64) (uLen := 4088) fun g1 hg1 => ?_)
  refine AtomSep.Entails.trans (by sep_perm)
    (wpBlockTerm_b2_materialize_uninit (uAddr := ab 0 + 4616#64) (uLen := 4088) fun g2 hg2 => ?_)
  refine AtomSep.Entails.trans (by sep_perm)
    (wpBlockTerm_b2_materialize_uninit (uAddr := ab 0 + 8712#64) (uLen := 4088) fun g3 hg3 => ?_)
  refine AtomSep.Entails.trans (by sep_perm)
    (wpBlockTerm_b2_materialize_uninit (uAddr := ab 0 + 12808#64) (uLen := 4088) fun g4 hg4 => ?_)
  let z8 : List (BitVec 8) := Val.encodeLE .w64 (.int .w64 0#64)
  have hz8 : z8.length = 8 := by decide
  let stack0 : List (BitVec 8) := [g0, z8, g1, z8, g2, z8, g3, z8, g4].flatten
  have hStack0Len : stack0.length = 16896 := by
    simp only [stack0, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.length_append, hg0, hg1, hg2, hg3, hg4, hz8]
  have hMerge :
      (ptsTo (ab 0) .full g0 ∗ ptsTo (ab 0 + 512#64) .full z8 ∗
       ptsTo (ab 0 + 520#64) .full g1 ∗ ptsTo (ab 0 + 4608#64) .full z8 ∗
       ptsTo (ab 0 + 4616#64) .full g2 ∗ ptsTo (ab 0 + 8704#64) .full z8 ∗
       ptsTo (ab 0 + 8712#64) .full g3 ∗ ptsTo (ab 0 + 12800#64) .full z8 ∗
       ptsTo (ab 0 + 12808#64) .full g4) = ptsTo (ab 0) .full stack0 := by
    have hEq := ptsToSegs_eq (ab 0) [g0, z8, g1, z8, g2, z8, g3, z8, g4] (by simp)
      (by show stack0.length ≤ 2 ^ 64; omega)
    simpa only [ptsToSegs, hg0, hg1, hg2, hg3, hz8, BitVec.add_assoc,
      ← BitVec.ofNat_add, Nat.reduceAdd] using hEq.symm
  refine AtomSep.Entails.trans (Q := ptsTo (ab 0) .full stack0 ∗ R) ?_
    (arm64WpPromotedBlock_kept_elim hab (hCont stack0 hStack0Len))
  rw [← hMerge]; sep_perm

/-! ## 4. Symbolic Buffer Setup & Block `b2` (`SHA3-512` + `ss`/`coins` + Partial Zeroing) -/

private def e1SymMap (rcPtr : BitVec 64) : SymId → Option SymVal
  | 3 => some (.ptr 3 0)
  | 4 => some (.ptr 4 0)
  | 5 => some (.val (.int .w64 rcPtr))
  | 6 => some (.ptr 5 0)
  | _ => none

private def e1AllocaMap : AllocaId → Option SymVal
  | 0 => some (.ptr 0 0)
  | _ => none

private def mkE1BufsGen (hdrPtr randPtr ro0Ptr ro10Ptr ro20Ptr : BitVec 64)
    (dqHdr dqRand : Dfrac) (hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes : List (BitVec 8))
    (fHdr fRand fRo0 fRo10 fRo20 : Nat → BitVec 128) (stackSb : SymBuf) : List SymBuf :=
  [ stackSb,
    { base := hdrPtr, len := 64, dq := dqHdr, constBytes := some hdr64, chunk16 := some fHdr },
    { base := randPtr, len := 32, dq := dqRand, constBytes := some randBytes, chunk16 := some fRand },
    { base := ro0Ptr, len := 16, dq := .discarded, constBytes := some ro0Bytes, chunk16 := some fRo0 },
    { base := ro10Ptr, len := 16, dq := .discarded, constBytes := some ro10Bytes, chunk16 := some fRo10 },
    { base := ro20Ptr, len := 16, dq := .discarded, constBytes := some ro20Bytes, chunk16 := some fRo20 } ]

private abbrev mkE1Bufs (hdrPtr randPtr ro0Ptr ro10Ptr ro20Ptr : BitVec 64)
    (dqHdr dqRand : Dfrac) (hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes : List (BitVec 8))
    (stackSb : SymBuf) : List SymBuf :=
  mkE1BufsGen hdrPtr randPtr ro0Ptr ro10Ptr ro20Ptr dqHdr dqRand
    hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes
    (fun k => word128OfBytesLE hdr64 (16 * k)) (fun k => word128OfBytesLE randBytes (16 * k))
    (fun _ => word128OfBytesLE ro0Bytes 0) (fun _ => word128OfBytesLE ro10Bytes 0)
    (fun _ => word128OfBytesLE ro20Bytes 0) stackSb

private def mkE1Mem (ab0 hdrPtr randPtr ro0Ptr ro10Ptr ro20Ptr : BitVec 64)
    (dqHdr dqRand : Dfrac) (stack hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes : List (BitVec 8)) :
    BufMem :=
  [ .init ab0 .full stack,
    .init hdrPtr dqHdr hdr64,
    .init randPtr dqRand randBytes,
    .init ro0Ptr .discarded ro0Bytes,
    .init ro10Ptr .discarded ro10Bytes,
    .init ro20Ptr .discarded ro20Bytes ]

private theorem interp_mkE1Mem (ab0 hdrPtr randPtr ro0Ptr ro10Ptr ro20Ptr : BitVec 64)
    (dqHdr dqRand : Dfrac) (stack hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes : List (BitVec 8)) :
    interpBufMem arm64V4Arch.logic
      (mkE1Mem ab0 hdrPtr randPtr ro0Ptr ro10Ptr ro20Ptr dqHdr dqRand
        stack hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes) =
      (ptsTo ab0 .full stack ∗ ptsTo hdrPtr dqHdr hdr64 ∗ ptsTo randPtr dqRand randBytes ∗
       ptsTo ro0Ptr .discarded ro0Bytes ∗ ptsTo ro10Ptr .discarded ro10Bytes ∗
       ptsTo ro20Ptr .discarded ro20Bytes ∗ emp) := rfl

private theorem ro16_matches {ptr : BitVec 64} {bs : List (BitVec 8)} (hLen : bs.length = 16) :
    ({ base := ptr, len := 16, dq := .discarded, constBytes := some bs,
       chunk16 := some (fun _ => word128OfBytesLE bs 0) } : SymBuf).Matches (.init ptr .discarded bs) := by
  simpa only [hLen] using SymBuf.Matches.init_chunk16 (base := ptr) (dq := .discarded) (bs := bs)
    (f := fun _ => word128OfBytesLE bs 0) (by omega)
    (fun k hk => by
      have hk0 : k = 0 := by omega
      subst hk0; exact chunk16_of_bytes bs 0 hk)

private theorem mkE1Bufs_matches
    {ab0 hdrPtr randPtr ro0Ptr ro10Ptr ro20Ptr : BitVec 64} {dqHdr dqRand : Dfrac}
    {stack hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes : List (BitVec 8)} {stackSb : SymBuf}
    (hStack : stackSb.Matches (.init ab0 .full stack))
    (hHdr : hdr64.length = 64) (hRand : randBytes.length = 32)
    (hRo0 : ro0Bytes.length = 16) (hRo10 : ro10Bytes.length = 16) (hRo20 : ro20Bytes.length = 16) :
    SymBufsMatch
      (mkE1Bufs hdrPtr randPtr ro0Ptr ro10Ptr ro20Ptr dqHdr dqRand hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes stackSb)
      (mkE1Mem ab0 hdrPtr randPtr ro0Ptr ro10Ptr ro20Ptr dqHdr dqRand stack hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes) := by
  refine symBufsMatch_cons hStack (symBufsMatch_cons ?_ (symBufsMatch_cons ?_
    (symBufsMatch_cons (ro16_matches hRo0) (symBufsMatch_cons (ro16_matches hRo10)
      (symBufsMatch_cons (ro16_matches hRo20) symBufsMatch_nil)))))
  · simpa only [hHdr] using SymBuf.Matches.init_chunk16 (base := hdrPtr) (dq := dqHdr)
      (bs := hdr64) (f := fun k => word128OfBytesLE hdr64 (16 * k)) (by omega) (chunk16_of_bytes hdr64)
  · simpa only [hRand] using SymBuf.Matches.init_chunk16 (base := randPtr) (dq := dqRand)
      (bs := randBytes) (f := fun k => word128OfBytesLE randBytes (16 * k)) (by omega) (chunk16_of_bytes randBytes)

private theorem mkE1Bufs_elim
    {ab0 hdrPtr randPtr ro0Ptr ro10Ptr ro20Ptr : BitVec 64} {dqHdr dqRand : Dfrac}
    {hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes : List (BitVec 8)} {stackSb : SymBuf} {m : BufMem}
    (hBase : stackSb.base = ab0) (hDq : stackSb.dq = .full)
    (hM : SymBufsMatch
      (mkE1Bufs hdrPtr randPtr ro0Ptr ro10Ptr ro20Ptr dqHdr dqRand hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes stackSb) m) :
    ∃ stack',
      m = mkE1Mem ab0 hdrPtr randPtr ro0Ptr ro10Ptr ro20Ptr dqHdr dqRand
        stack' hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes ∧
      stackSb.Matches (.init ab0 .full stack') := by
  rcases symBufsMatch_cons_elim hM with ⟨_, _, rfl, ⟨stack', rfl, hLen0, hB0, hC0, h16_0, h8_0, hCh0⟩, hM1⟩
  rcases symBufsMatch_cons_elim hM1 with ⟨_, _, rfl, ⟨_, rfl, _, _, hConst1, _⟩, hM2⟩
  rcases symBufsMatch_cons_elim hM2 with ⟨_, _, rfl, ⟨_, rfl, _, _, hConst2, _⟩, hM3⟩
  rcases symBufsMatch_cons_elim hM3 with ⟨_, _, rfl, ⟨_, rfl, _, _, hConst3, _⟩, hM4⟩
  rcases symBufsMatch_cons_elim hM4 with ⟨_, _, rfl, ⟨_, rfl, _, _, hConst4, _⟩, hM5⟩
  rcases symBufsMatch_cons_elim hM5 with ⟨_, m6, rfl, ⟨_, rfl, _, _, hConst5, _⟩, hM6⟩
  have := MlKemV5BufSim.symBufsMatch_nil_elim hM6; subst this
  have := hConst1 hdr64 rfl; subst this; have := hConst2 randBytes rfl; subst this
  have := hConst3 ro0Bytes rfl; subst this; have := hConst4 ro10Bytes rfl; subst this
  have := hConst5 ro20Bytes rfl; subst this
  exact ⟨stack', by simp only [mkE1Mem, hBase, hDq],
    ⟨stack', by simp [hBase, hDq], hLen0, hB0, hC0, h16_0, h8_0, hCh0⟩⟩

private def e1Bases (ab0 hdrPtr randPtr ro0Ptr ro10Ptr ro20Ptr : BitVec 64) : Nat → BitVec 64
  | 0 => ab0 | 1 => hdrPtr | 2 => randPtr | 3 => ro0Ptr | 4 => ro10Ptr | 5 => ro20Ptr | _ => 0#64

private theorem e1Bases_mkE1Bufs {ab0 hdrPtr randPtr ro0Ptr ro10Ptr ro20Ptr : BitVec 64}
    {dqHdr dqRand : Dfrac} {hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes : List (BitVec 8)}
    {sb : SymBuf} (hBase : sb.base = ab0) :
    ∀ i b, (mkE1Bufs hdrPtr randPtr ro0Ptr ro10Ptr ro20Ptr dqHdr dqRand
      hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes sb)[i]? = some b →
      b.base = e1Bases ab0 hdrPtr randPtr ro0Ptr ro10Ptr ro20Ptr i := by
  intro i b hi
  match i with
  | 0 => cases hi; exact hBase
  | 1 | 2 | 3 | 4 | 5 => cases hi; rfl
  | _ + 6 => cases hi

private theorem e1SymMap_sound (envCtx : Arm64EnvCtx) (ab0 hdrPtr randPtr : BitVec 64) :
    ∀ s sv, e1SymMap (envCtx.symAddr 5) s = some sv →
      sv.eval (e1Bases ab0 hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4) (envCtx.symAddr 6)) =
        .int .w64 (envCtx.symAddr s) := by
  intro s sv hs
  match s with
  | 3 | 4 | 5 | 6 => cases hs; rfl
  | 0 | 1 | 2 | _ + 7 => cases hs

private theorem e1AllocaMap_sound (ab : AllocaId → BitVec 64) (hdrPtr randPtr ro0Ptr ro10Ptr ro20Ptr : BitVec 64) :
    ∀ slot sv, e1AllocaMap slot = some sv →
      sv.eval (e1Bases (ab 0) hdrPtr randPtr ro0Ptr ro10Ptr ro20Ptr) = .int .w64 (ab slot) := by
  intro slot sv hs
  match slot with
  | 0 => cases hs; rfl
  | _ + 1 => cases hs

private theorem promoteBlock_keptAllocaPlan_ops (blkId : BlockId) (blk : V4Block) :
    (promoteBlock (keptAllocaPlan 16896) blkId blk).ops = blk.ops.map PromotedOp.orig := by
  simp only [promoteBlock, entryAbsAt, keptAllocaPlan]
  exact ProofLib.Core.V5.promoteOps_empty _ blk.ops

private theorem arm64WpPromotedBlock_step_blk_kept
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    (blkId : BlockId) {blk : V4Block} (hBlk : mlkemV5Encaps1_l1.blocks[blkId]? = some blk)
    (args : List Val) :
    arm64WpFuncM envCtx cfg onExit
      (fun out => match out with
        | .jump nb nvs nrs => arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1
            (keptAllocaPlan 16896) post tailPost nb nvs nrs
        | .ret vals _ => |==> (planKeptRes arm64V4Arch.logic mlkemV5Encaps1_l1.allocas
            (keptAllocaPlan 16896) ab ∗ post vals))
      (fun vals => |==> (planKeptRes arm64V4Arch.logic mlkemV5Encaps1_l1.allocas
            (keptAllocaPlan 16896) ab ∗ tailPost vals))
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (blk.ops.map PromotedOp.orig) args.reverse []
        (fun env' regs' => evalPromotedTerm blk.term env' regs')) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1
        (keptAllocaPlan 16896) post tailPost blkId args [] :=
  wpPromotedBlock_step_blk_eq arm64V4Arch envCtx cfg ab (fun o _ => onExit o)
    (arm64WpSyscall_frame_l .erased cfg _) mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
    encaps1V5_keptPlan_valid post tailPost blkId hBlk
    (promoteBlock_keptAllocaPlan_ops blkId blk) args []

private theorem ops_split_prefix (ops : List Op) (n : Nat) :
    ops.map PromotedOp.orig = (ops.take n).map PromotedOp.orig ++ (ops.drop n).map PromotedOp.orig := by
  rw [← List.map_append, List.take_append_drop]

private theorem ops_split_call {ops : List Op} {op : Op} {k : Nat}
    (hAt : ops[k]? = some op) :
    ops.map PromotedOp.orig =
      (ops.take k).map PromotedOp.orig ++ (.orig op :: (ops.drop (k + 1)).map PromotedOp.orig) := by
  have hk : k < ops.length := by
    by_contra hGe
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hGe)] at hAt; cases hAt
  have hEq : ops[k] = op := by
    rw [List.getElem?_eq_getElem hk, Option.some.injEq] at hAt; exact hAt
  rw [ops_split_prefix ops k, List.drop_eq_getElem_cons hk, hEq, List.map_cons]

/-- Step an `arm64WpFuncM` prefix via an explicit `stepMlKemOpsFast ... = some (senv', sbufs')`
    witness, automatically threading the fixed `e1Bases` invariant to the continuation. -/
private theorem step_funcm_eq
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {hdrPtr randPtr : BitVec 64}
    {ops : List Op} {rest : List PromotedOp} {senv senv' : List SymVal} {sbufs sbufs' : List SymBuf}
    {m : BufMem} {F : SepProp} {k : List Val → RegEnv → FuncM α}
    (hBases : ∀ i sb, sbufs[i]? = some sb →
      sb.base = e1Bases (ab 0) hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4) (envCtx.symAddr 6) i)
    (hStep : stepMlKemOpsFast (e1SymMap (envCtx.symAddr 5)) e1AllocaMap ops senv sbufs = some (senv', sbufs'))
    (hMatch : SymBufsMatch sbufs m)
    (hCont :
      (∀ i sb, sbufs'[i]? = some sb →
        sb.base = e1Bases (ab 0) hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4) (envCtx.symAddr 6) i) →
      ∀ m', SymBufsMatch sbufs' m' →
        (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
          arm64WpFuncM envCtx cfg onExit Q Qtail
            (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest
              (senv'.map (SymVal.eval (e1Bases (ab 0) hdrPtr randPtr
                (envCtx.symAddr 3) (envCtx.symAddr 4) (envCtx.symAddr 6)))) [] k)) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map PromotedOp.orig ++ rest)
          (senv.map (SymVal.eval (e1Bases (ab 0) hdrPtr randPtr
            (envCtx.symAddr 3) (envCtx.symAddr 4) (envCtx.symAddr 6)))) [] k) :=
  arm64WpFuncM_of_stepMlKemOpsFast
    hBases
    (e1SymMap_sound envCtx (ab 0) hdrPtr randPtr)
    (e1AllocaMap_sound ab hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4) (envCtx.symAddr 6))
    hStep hMatch
    (hCont (MlKemV5BufSim.stepMlKemOpsFast_preserves_bases hStep hBases))

private def b2EntrySArgs (sretPtr hdrPtr esPtr esLen ssPtr : BitVec 64) : List SymVal :=
  [ .val (.int .w64 sretPtr),
    .val (.int .w64 hdrPtr),
    .ptr 2 0,
    .val (.int .w64 esPtr),
    .val (.int .w64 esLen),
    .val (.int .w64 ssPtr),
    .ptr 0 16960 ]

private def b3EntrySArgs (ab0 : BitVec 64) : List SymVal :=
  [ .ptr 0 4304,
    .val (.int .w64 0#64),
    .val (.int .w64 1024#64),
    .ptr 0 16960,
    .val (.int .w64 (ab0 + 14016#64)),
    .ptr 0 4304,
    .ptr 1 0,
    .ptr 0 6864,
    .ptr 0 2488,
    .val (.int .w64 (ab0 + 2224#64)),
    .ptr 0 14280,
    .ptr 0 14016,
    .val (.v128 0#128) ]

private def runB2Pre77 (rcPtr randPtr ab0 : BitVec 64)
    (senv0 : List SymVal) (bufs0 : List SymBuf) :
    Option (List SymVal × List SymBuf × List SymVal ×
            Option SymVal × Option SymVal × Option SymVal × Option SymVal) :=
  let pre := (mlkemV5Encaps1_l1.blocks[2]!).ops.take 77
  (stepMlKemOpsFast (e1SymMap rcPtr) e1AllocaMap (pre.take 4) senv0 bufs0).bind fun (e1, b1) =>
  (stepMlKemOpsFast (e1SymMap rcPtr) e1AllocaMap ((pre.drop 4).take 12)
    (e1.set 8 (.val (.int .w64 randPtr))) b1).bind fun (e2, b2) =>
  (stepMlKemOpsFast (e1SymMap rcPtr) e1AllocaMap ((pre.drop 16).take 53)
    ((e2.set 0 (.ptr 1 0)).set 18 (.ptr 1 0)) b2).bind fun (e3, b3) =>
  (stepMlKemOpsFast (e1SymMap rcPtr) e1AllocaMap (pre.drop 69)
    (e3.set 33 (.val (.int .w64 (ab0 + 2224#64)))) b3).bind fun (e4, b4) =>
  some (e4, b4, [31, 29, 27].map (symEnvGet e4), e1[8]?, e2[0]?, e2[18]?, e3[33]?)

private def runB2Post78 (rcPtr : BitVec 64) (bufsPost : List SymBuf)
    (preRes : List SymVal × List SymBuf × List SymVal ×
              Option SymVal × Option SymVal × Option SymVal × Option SymVal)
    (r0 : BitVec 64) :
    Option (List SymBuf × List SymVal × List SymBuf × List SymVal ×
            Option SymVal × Option SymVal × Option SymVal × Option SymVal) :=
  (stepMlKemOpsFast (e1SymMap rcPtr) e1AllocaMap
    ((mlkemV5Encaps1_l1.blocks[2]!).ops.drop 78) (.val (.int .w64 r0) :: preRes.1) bufsPost).bind fun (e5, b5) =>
  some (preRes.2.1, preRes.2.2.1, b5,
        [26, 22, 17, 96, 50, 47, 83, 45, 52, 73, 55, 69, 14].map (symEnvGet e5),
        preRes.2.2.2.1, preRes.2.2.2.2.1, preRes.2.2.2.2.2.1, preRes.2.2.2.2.2.2)

set_option maxRecDepth 16384 in
private theorem b2_eval_summary
    (ab0 sretPtr hdrPtr randPtr esPtr esLen ssPtr ro0Ptr ro10Ptr ro20Ptr rcPtr : BitVec 64)
    (dqHdr dqRand : Dfrac)
    (hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes : List (BitVec 8))
    (fHdr fRand fRo0 fRo10 fRo20 : Nat → BitVec 128)
    (h0 h1 h2 h3 : BitVec 128) :
    let mkB := mkE1BufsGen hdrPtr randPtr ro0Ptr ro10Ptr ro20Ptr dqHdr dqRand
      hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes fHdr fRand fRo0 fRo10 fRo20
    let sb0 : SymBuf := { base := ab0, len := 16896 }
    let sb4 : SymBuf :=
      { base := ab0, len := 16896,
        cache16 :=
          [(4304, 0#128), (4320, 0#128), (4336, 0#128), (4352, 0#128),
           (2272, fHdr 3), (2256, fHdr 2), (2240, fRand 1), (2224, fRand 0)],
        cache8 :=
          [(14040, 64#64), (14032, ab0 + 2224#64), (14024, 64#64), (14016, ab0 + 2224#64),
           (32, esLen), (24, esPtr), (16, randPtr), (8, sretPtr), (0, ssPtr)] }
    let sbPost : SymBuf :=
      { base := ab0, len := 16896,
        cache16 := [(4304, h0), (4320, h1), (4336, h2), (4352, h3)],
        cache8 := [(0, ssPtr), (8, sretPtr), (16, randPtr), (24, esPtr), (32, esLen)] }
    let sb5 : SymBuf :=
      { base := ab0, len := 16896,
        cache16 :=
          [(5632, 0#128), (5648, 0#128), (5664, 0#128), (5680, 0#128), (5696, 0#128),
           (5712, 0#128), (5728, 0#128), (5744, 0#128), (5760, 0#128), (5776, 0#128),
           (5792, 0#128), (5808, 0#128), (5824, 0#128),
           (6832, h2), (6848, h3), (6816, h1), (6800, h0),
           (4304, h0), (4320, h1), (4336, h2), (4352, h3)],
        cache8 := [(0, ssPtr), (8, sretPtr), (16, randPtr), (24, esPtr), (32, esLen)] }
    ∀ rv : BitVec 64,
    (runB2Pre77 rcPtr randPtr ab0 (b2EntrySArgs sretPtr hdrPtr esPtr esLen ssPtr).reverse (mkB sb0)).bind
      (fun preRes => runB2Post78 rcPtr (mkB sbPost) preRes rv) =
    some (mkB sb4, [.ptr 0 14016, .ptr 0 4304, .ptr 0 6864], mkB sb5,
      [.ptr 0 4304, .val (.int .w64 0#64), .val (.int .w64 1024#64), .ptr 0 16960,
       .ptr 0 14016, .ptr 0 4304, .ptr 1 0, .ptr 0 6864, .ptr 0 2488,
       .val (.int .w64 (ab0 + 2224#64)), .ptr 0 14280, .ptr 0 14016, .val (.v128 0#128)],
      some (.ptr 2 0), some (.val (.int .w64 (0#64 ||| hdrPtr))),
      some (.val (.int .w64 hdrPtr)), some (.ptr 0 2224)) := fun _ => rfl

/-- Step `b2`: save entry args, pack `randBytes ++ hdr64.drop 32` + keccak descriptor, invoke
    `keccak2<72, 0x06>` (`sym 0`, `ccId 1`), copy `ss`/`coins` to `stack[6800..6864)`,
    zero `stack[5632..5840)`, and jump to `b3`. -/
private theorem step_b2_to_b3
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr hdrPtr randPtr esPtr esLen ssPtr : BitVec 64}
    {dqHdr dqRand : Dfrac}
    {stack0 hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes : List (BitVec 8)} {F : SepProp}
    (hKeccak : Encaps1Keccak72Ok envCtx)
    (hab : (ab 0).toNat + 16896 ≤ 2 ^ 64)
    (hSt0 : stack0.length = 16896)
    (hHdr : hdr64.length = 64) (hRand : randBytes.length = 32)
    (hRo0 : ro0Bytes.length = 16) (hRo10 : ro10Bytes.length = 16) (hRo20 : ro20Bytes.length = 16)
    (hCont : ∀ stack3 : List (BitVec 8),
      stack3.length = 16896 →
      (stack3.drop 0).take 8 = leBytes64 ssPtr →
      (stack3.drop 8).take 8 = leBytes64 sretPtr →
      (stack3.drop 16).take 8 = leBytes64 randPtr →
      (stack3.drop 24).take 8 = leBytes64 esPtr →
      (stack3.drop 32).take 8 = leBytes64 esLen →
      (stack3.drop 5632).take 208 = List.replicate 208 0#8 →
      (stack3.drop 6800).take 32 = (sha3_512List (randBytes ++ hdr64.drop 32)).take 32 →
      (stack3.drop 6832).take 32 = (sha3_512List (randBytes ++ hdr64.drop 32)).drop 32 →
      (interpBufMem arm64V4Arch.logic
        (mkE1Mem (ab 0) hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4) (envCtx.symAddr 6)
          dqHdr dqRand stack3 hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes) ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
          post tailPost 3
          ((b3EntrySArgs (ab 0)).map (SymVal.eval
            (e1Bases (ab 0) hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4) (envCtx.symAddr 6)))) []) :
    (interpBufMem arm64V4Arch.logic
      (mkE1Mem (ab 0) hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4) (envCtx.symAddr 6)
        dqHdr dqRand stack0 hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
        post tailPost 2
        [.int .w64 sretPtr, .int .w64 hdrPtr, .int .w64 randPtr, .int .w64 esPtr,
         .int .w64 esLen, .int .w64 ssPtr, .int .w64 (ab 0 + 16960#64)] [] := by
  have hBlk2 : mlkemV5Encaps1_l1.blocks[2]? = some (mlkemV5Encaps1_l1.blocks[2]!) := rfl
  refine AtomSep.Entails.trans ?_ (arm64WpPromotedBlock_step_blk_kept 2 hBlk2 _)
  let bases := e1Bases (ab 0) hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4) (envCtx.symAddr 6)
  let mkB := mkE1Bufs hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4) (envCtx.symAddr 6)
    dqHdr dqRand hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes
  let msg := randBytes ++ hdr64.drop 32
  have hMsgLen : msg.length = 64 := by simp [msg, hRand, hHdr]
  let hashed := sha3_512List msg
  have hHashLen : hashed.length = 64 := sha3_512List_length msg
  let sb0 : SymBuf := { base := ab 0, len := 16896 }
  let sb4 : SymBuf :=
    { base := ab 0, len := 16896,
      cache16 :=
        [(4304, 0#128), (4320, 0#128), (4336, 0#128), (4352, 0#128),
         (2272, word128OfBytesLE hdr64 48), (2256, word128OfBytesLE hdr64 32),
         (2240, word128OfBytesLE randBytes 16), (2224, word128OfBytesLE randBytes 0)],
      cache8 :=
        [(14040, 64#64), (14032, ab 0 + 2224#64), (14024, 64#64), (14016, ab 0 + 2224#64),
         (32, esLen), (24, esPtr), (16, randPtr), (8, sretPtr), (0, ssPtr)] }
  let sbPost : SymBuf :=
    { base := ab 0, len := 16896,
      cache16 :=
        [(4304, word128OfBytesLE hashed 0), (4320, word128OfBytesLE hashed 16),
         (4336, word128OfBytesLE hashed 32), (4352, word128OfBytesLE hashed 48)],
      cache8 := [(0, ssPtr), (8, sretPtr), (16, randPtr), (24, esPtr), (32, esLen)] }
  let sb5 : SymBuf :=
    { base := ab 0, len := 16896,
      cache16 :=
        [(5632, 0#128), (5648, 0#128), (5664, 0#128), (5680, 0#128), (5696, 0#128),
         (5712, 0#128), (5728, 0#128), (5744, 0#128), (5760, 0#128), (5776, 0#128),
         (5792, 0#128), (5808, 0#128), (5824, 0#128),
         (6832, word128OfBytesLE hashed 32), (6848, word128OfBytesLE hashed 48),
         (6816, word128OfBytesLE hashed 16), (6800, word128OfBytesLE hashed 0),
         (4304, word128OfBytesLE hashed 0), (4320, word128OfBytesLE hashed 16),
         (4336, word128OfBytesLE hashed 32), (4352, word128OfBytesLE hashed 48)],
      cache8 := [(0, ssPtr), (8, sretPtr), (16, randPtr), (24, esPtr), (32, esLen)] }
  have hAll := b2_eval_summary (ab 0) sretPtr hdrPtr randPtr esPtr esLen ssPtr
    (envCtx.symAddr 3) (envCtx.symAddr 4) (envCtx.symAddr 6) (envCtx.symAddr 5)
    dqHdr dqRand hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes
    (fun k => word128OfBytesLE hdr64 (16 * k)) (fun k => word128OfBytesLE randBytes (16 * k))
    (fun _ => word128OfBytesLE ro0Bytes 0) (fun _ => word128OfBytesLE ro10Bytes 0)
    (fun _ => word128OfBytesLE ro20Bytes 0)
    (word128OfBytesLE hashed 0) (word128OfBytesLE hashed 16)
    (word128OfBytesLE hashed 32) (word128OfBytesLE hashed 48)
  rcases exists_of_bind_eq_some hAll with ⟨preRes, hPre, hPost⟩
  have hPreFields := hPost 0#64
  dsimp only [runB2Post78] at hPreFields
  simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hPreFields
  rcases hPreFields with ⟨⟨_, _⟩, _, hPreB4, hPreCall, _, _, hChk1, hChk2a, hChk2b, hChk3⟩
  dsimp only [runB2Pre77] at hPre
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at hPre
  rcases hPre with ⟨⟨e1, b1⟩, hS1, ⟨e2, b2⟩, hS2, ⟨e3, b3⟩, hS3, ⟨e4, b4⟩, hS4, hPreEq⟩
  subst hPreEq; dsimp only at hPreB4 hPreCall hChk1 hChk2a hChk2b hChk3
  subst hPreB4
  have hMatch0 : SymBufsMatch (mkB sb0)
      (mkE1Mem (ab 0) hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4) (envCtx.symAddr 6)
        dqHdr dqRand stack0 hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes) :=
    mkE1Bufs_matches (by simpa only [hSt0] using SymBuf.Matches.init_scratch (base := ab 0) (bs := stack0) (by omega))
      hHdr hRand hRo0 hRo10 hRo20
  have hCallAt77 : (mlkemV5Encaps1_l1.blocks[2]!).ops[77]? = some (.call 0 1 [31, 29, 27]) := rfl
  rw [ops_split_call hCallAt77]
  have hSplitPre : ((mlkemV5Encaps1_l1.blocks[2]!).ops.take 77).map PromotedOp.orig =
      (((mlkemV5Encaps1_l1.blocks[2]!).ops.take 77).take 4).map PromotedOp.orig ++
      ((((mlkemV5Encaps1_l1.blocks[2]!).ops.take 77).drop 4).take 12).map PromotedOp.orig ++
      ((((mlkemV5Encaps1_l1.blocks[2]!).ops.take 77).drop 16).take 53).map PromotedOp.orig ++
      (((mlkemV5Encaps1_l1.blocks[2]!).ops.take 77).drop 69).map PromotedOp.orig := by
    rw [ops_split_prefix ((mlkemV5Encaps1_l1.blocks[2]!).ops.take 77) 4,
      ops_split_prefix (((mlkemV5Encaps1_l1.blocks[2]!).ops.take 77).drop 4) 12, List.drop_drop,
      ops_split_prefix (((mlkemV5Encaps1_l1.blocks[2]!).ops.take 77).drop 16) 53, List.drop_drop,
      List.append_assoc, List.append_assoc]
  rw [hSplitPre, List.append_assoc, List.append_assoc, List.append_assoc]
  have hInitEnv :
      ([Val.int .w64 sretPtr, Val.int .w64 hdrPtr, Val.int .w64 randPtr, Val.int .w64 esPtr,
        Val.int .w64 esLen, Val.int .w64 ssPtr, Val.int .w64 (ab 0 + 16960#64)]).reverse =
      (b2EntrySArgs sretPtr hdrPtr esPtr esLen ssPtr).reverse.map (SymVal.eval bases) := rfl
  rw [hInitEnv]
  refine step_funcm_eq (e1Bases_mkE1Bufs rfl) hS1 hMatch0 fun hB1 m1 hM1 => ?_
  rw [← map_set_symVal_eval bases e1 8 (.val (.int .w64 randPtr))
    (fun old h => by rw [hChk1] at h; cases h; rfl)]
  refine step_funcm_eq hB1 hS2 hM1 fun hB2 m2 hM2 => ?_
  rw [← map_set_symVal_eval bases e2 0 (.ptr 1 0)
    (fun old h => by rw [hChk2a] at h; cases h; change Val.int .w64 hdrPtr = Val.int .w64 (0#64 ||| hdrPtr); rw [BitVec.zero_or])]
  rw [← map_set_symVal_eval bases (e2.set 0 (.ptr 1 0)) 18 (.ptr 1 0)
    (fun old h => by rw [List.getElem?_set_ne (by decide), hChk2b] at h; cases h; rfl)]
  refine step_funcm_eq hB2 hS3 hM2 fun hB3 m3 hM3 => ?_
  rw [← map_set_symVal_eval bases e3 33 (.val (.int .w64 (ab 0 + 2224#64)))
    (fun old h => by rw [hChk3] at h; cases h; rfl)]
  refine step_funcm_eq hB3 hS4 hM3 fun _ m4 hM4 => ?_
  rcases mkE1Bufs_elim rfl rfl hM4 with ⟨stack1, rfl, hSt1M⟩
  have hSt1Len : stack1.length = 16896 := by
    rcases hSt1M with ⟨_, hEq, hL, _⟩; cases hEq; exact hL
  have hC8 : ∀ off v, lookupNat sb4.cache8 off = some v → (stack1.drop off).take 8 = leBytes64 v :=
    fun _ _ hLk => by rw [← val_encodeLE_w64_eq]; exact (hSt1M.get_cache8 hLk).2.2
  have hC16 : ∀ off v, lookupNat sb4.cache16 off = some v → (stack1.drop off).take 16 = Val.encodeLE .w128 (.v128 v) :=
    fun _ _ hLk => (hSt1M.get_cache16 hLk).2.2
  have hSaved0 : (stack1.drop 0).take 8 = leBytes64 ssPtr := hC8 0 ssPtr rfl
  have hSaved8 : (stack1.drop 8).take 8 = leBytes64 sretPtr := hC8 8 sretPtr rfl
  have hSaved16 : (stack1.drop 16).take 8 = leBytes64 randPtr := hC8 16 randPtr rfl
  have hSaved24 : (stack1.drop 24).take 8 = leBytes64 esPtr := hC8 24 esPtr rfl
  have hSaved32 : (stack1.drop 32).take 8 = leBytes64 esLen := hC8 32 esLen rfl
  have hMsgEq : (stack1.drop 2224).take 64 = msg := by
    have hR : (stack1.drop 2224).take 32 = randBytes := by
      simpa only [List.drop_zero, ← hRand, List.take_length] using
        slice_two_16 (hC16 2224 _ rfl) (hC16 2240 _ rfl) (by decide) (by omega)
    have hH : (stack1.drop 2256).take 32 = hdr64.drop 32 :=
      (slice_two_16 (hC16 2256 _ rfl) (hC16 2272 _ rfl) (by decide) (by omega)).trans
        (List.take_of_length_le (by rw [List.length_drop, hHdr]))
    rw [show (64 : Nat) = 32 + 32 by decide, slice_concat_eq hR hH]
  let desc := leBytes64 (ab 0 + 2224#64) ++ leBytes64 64#64 ++ leBytes64 (ab 0 + 2224#64) ++ leBytes64 64#64
  have hDescLen : desc.length = 32 := by simp [desc, leBytes64, AsmCore.leBytes64]
  have hDescEq : (stack1.drop 14016).take 32 = desc := by
    simpa only [desc, List.append_assoc] using slice_concat_eq
      (slice_concat_eq (hC8 14016 _ rfl) (hC8 14024 _ rfl))
      (slice_concat_eq (hC8 14032 _ rfl) (hC8 14040 _ rfl))
  -- Step `Op.call 0 1 [31, 29, 27]` (`keccak2<72, 0x06>`)
  dsimp only [evalPromotedOps]
  rw [MlKemV5BufSim.envGetList_map_symVal, hPreCall]
  change _ ⊢ arm64WpFuncM envCtx cfg onExit _ _ (.call 0 1
    [.int .w64 (ab 0 + 14016#64), .int .w64 (ab 0 + 4304#64), .int .w64 (ab 0 + 6864#64)] _)
  let oldOut0 := (stack1.drop 4304).take 64
  let oldOut1 := (stack1.drop 6864).take 64
  have hOld0Len : oldOut0.length = 64 := by simp [oldOut0, hSt1Len]
  have hOld1Len : oldOut1.length = 64 := by simp [oldOut1, hSt1Len]
  rcases hKeccak (ab 0 + 2224#64) msg oldOut0 oldOut1 hMsgLen hOld0Len hOld1Len
      (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) with
    ⟨spec, hCalls, hSpecPre, hSpecPost⟩
  let g0 := stack1.take 2224
  let g1 := (stack1.drop 2288).take 2016
  let g2 := (stack1.drop 4368).take 2496
  let g3 := (stack1.drop 6928).take 7088
  let g4 := stack1.drop 14048
  have hg0 : g0.length = 2224 := by simp [g0, hSt1Len]
  have hg1 : g1.length = 2016 := by simp [g1, hSt1Len]
  have hg2 : g2.length = 2496 := by simp [g2, hSt1Len]
  have hg3 : g3.length = 7088 := by simp [g3, hSt1Len]
  have hg4 : g4.length = 2848 := by simp [g4, hSt1Len]
  have hStack1Decomp : stack1 = [g0, msg, g1, oldOut0, g2, oldOut1, g3, desc, g4].flatten := by
    rw [← hMsgEq, ← hDescEq]
    have hCat : ∀ (a b : Nat) (l : List (BitVec 8)), (l.drop a).take b ++ l.drop (a + b) = l.drop a :=
      fun a b l => by rw [← List.drop_drop, List.take_append_drop]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, g0, g1, g2, g3, g4, oldOut0, oldOut1]
    rw [hCat 14016 32, hCat 6928 7088, hCat 6864 64, hCat 4368 2496, hCat 4304 64,
      hCat 2288 2016, hCat 2224 64, List.take_append_drop]
  have hSplitPts : ptsTo (ab 0) .full stack1 =
      (ptsTo (ab 0) .full g0 ∗ ptsTo (ab 0 + 2224#64) .full msg ∗
       ptsTo (ab 0 + 2288#64) .full g1 ∗ ptsTo (ab 0 + 4304#64) .full oldOut0 ∗
       ptsTo (ab 0 + 4368#64) .full g2 ∗ ptsTo (ab 0 + 6864#64) .full oldOut1 ∗
       ptsTo (ab 0 + 6928#64) .full g3 ∗ ptsTo (ab 0 + 14016#64) .full desc ∗
       ptsTo (ab 0 + 14048#64) .full g4) := by
    have hEq := ptsToSegs_eq (ab 0) [g0, msg, g1, oldOut0, g2, oldOut1, g3, desc, g4] (by simp)
      (by rw [← hStack1Decomp]; omega)
    rw [← hStack1Decomp] at hEq
    simpa only [ptsToSegs, hg0, hMsgLen, hg1, hOld0Len, hg2, hOld1Len, hg3, hDescLen,
      BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using hEq
  rw [interp_mkE1Mem, hSplitPts]
  let restF : SepProp :=
    ptsTo (ab 0) .full g0 ∗ ptsTo (ab 0 + 2288#64) .full g1 ∗ ptsTo (ab 0 + 4368#64) .full g2 ∗
    ptsTo (ab 0 + 6928#64) .full g3 ∗ ptsTo (ab 0 + 14048#64) .full g4 ∗
    ptsTo hdrPtr dqHdr hdr64 ∗ ptsTo randPtr dqRand randBytes ∗
    ptsTo (envCtx.symAddr 3) .discarded ro0Bytes ∗ ptsTo (envCtx.symAddr 4) .discarded ro10Bytes ∗
    ptsTo (envCtx.symAddr 6) .discarded ro20Bytes ∗ emp ∗ F
  refine arm64WpFuncM_call spec hCalls (P := _) (F := restF) ?_ ?_
  · refine AtomSep.Entails.trans (by dsimp only [restF, desc]; sep_perm)
      (AtomSep.sepConj_mono_left restF (hSpecPre (ab 0 + 14016#64) (ab 0 + 4304#64) (ab 0 + 6864#64)
        (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
  · intro rets
    refine AtomSep.Entails.trans
      (AtomSep.sepConj_mono_right restF (hSpecPost (ab 0 + 14016#64) (ab 0 + 4304#64) (ab 0 + 6864#64) rets)) ?_
    refine AtomSep.Entails.trans
      (Q := ⌜∃ r0 : BitVec 64, rets = [.int .w64 r0]⌝ ∗
        (ptsTo (ab 0 + 14016#64) .full desc ∗ ptsTo (ab 0 + 2224#64) .full msg ∗
         ptsTo (ab 0 + 4304#64) .full hashed ∗ ptsTo (ab 0 + 6864#64) .full hashed ∗ restF))
      (by dsimp only [desc, hashed]; sep_perm)
      (AtomSep.pure_sepConj_elim_left fun ⟨r0, hRets⟩ => ?_)
    subst hRets
    let stack2 := [g0, msg, g1, hashed, g2, hashed, g3, desc, g4].flatten
    have hSt2Len : stack2.length = 16896 := by
      simp only [stack2, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.length_append, hg0, hMsgLen, hg1, hHashLen, hg2, hg3, hDescLen, hg4]
    have hMerge2 :
        (ptsTo (ab 0) .full g0 ∗ ptsTo (ab 0 + 2224#64) .full msg ∗
         ptsTo (ab 0 + 2288#64) .full g1 ∗ ptsTo (ab 0 + 4304#64) .full hashed ∗
         ptsTo (ab 0 + 4368#64) .full g2 ∗ ptsTo (ab 0 + 6864#64) .full hashed ∗
         ptsTo (ab 0 + 6928#64) .full g3 ∗ ptsTo (ab 0 + 14016#64) .full desc ∗
         ptsTo (ab 0 + 14048#64) .full g4) = ptsTo (ab 0) .full stack2 := by
      have hEq := ptsToSegs_eq (ab 0) [g0, msg, g1, hashed, g2, hashed, g3, desc, g4] (by simp)
        (by show stack2.length ≤ 2 ^ 64; omega)
      simpa only [ptsToSegs, hg0, hMsgLen, hg1, hHashLen, hg2, hg3, hDescLen,
        BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using hEq.symm
    have hSt2Pref : ∀ off, off + 8 ≤ 2224 → (stack2.drop off).take 8 = (stack1.drop off).take 8 := fun off hoff => by
      simp only [stack2, List.flatten_cons, List.flatten_nil, List.append_nil]
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hg0]; omega)]
      exact drop_take_of_take_eq hoff
    have hSt2Hash : (stack2.drop 4304).take 64 = hashed := by
      have hP : (g0 ++ msg ++ g1).length = 4304 := by simp [hg0, hMsgLen, hg1]
      have hEq : stack2 = (g0 ++ msg ++ g1) ++ hashed ++ (g2 ++ hashed ++ g3 ++ desc ++ g4) := by
        simp [stack2, List.append_assoc]
      rw [hEq, ← hP, ← hHashLen]; exact drop_take_splice_self
    have hSt2Hash16 : ∀ k < 4, (stack2.drop (4304 + 16 * k)).take 16 =
        Val.encodeLE .w128 (.v128 (word128OfBytesLE hashed (16 * k))) := fun k hk => by
      have hSub : (stack2.drop (4304 + 16 * k)).take 16 = (hashed.drop (16 * k)).take 16 := by
        rw [← hSt2Hash, List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
      rw [hSub]; exact chunk16_of_bytes hashed k (by omega)
    have hSbPostM : sbPost.Matches (.init (ab 0) .full stack2) :=
      sb_matches_caches hSt2Len (by decide)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl | rfl | rfl | rfl) <;> dsimp only
            · exact ⟨by decide, by decide, hSt2Hash16 0 (by decide)⟩
            · exact ⟨by decide, by decide, hSt2Hash16 1 (by decide)⟩
            · exact ⟨by decide, by decide, hSt2Hash16 2 (by decide)⟩
            · exact ⟨by decide, by decide, hSt2Hash16 3 (by decide)⟩)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl | rfl | rfl | rfl | rfl) <;> dsimp only
            · exact ⟨by decide, by decide, by rw [hSt2Pref 0 (by decide), hSaved0]⟩
            · exact ⟨by decide, by decide, by rw [hSt2Pref 8 (by decide), hSaved8]⟩
            · exact ⟨by decide, by decide, by rw [hSt2Pref 16 (by decide), hSaved16]⟩
            · exact ⟨by decide, by decide, by rw [hSt2Pref 24 (by decide), hSaved24]⟩
            · exact ⟨by decide, by decide, by rw [hSt2Pref 32 (by decide), hSaved32]⟩)
    have hMatchPost : SymBufsMatch (mkB sbPost)
        (mkE1Mem (ab 0) hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4) (envCtx.symAddr 6)
          dqHdr dqRand stack2 hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes) :=
      mkE1Bufs_matches hSbPostM hHdr hRand hRo0 hRo10 hRo20
    refine AtomSep.Entails.trans (Q := interpBufMem arm64V4Arch.logic
        (mkE1Mem (ab 0) hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4) (envCtx.symAddr 6)
          dqHdr dqRand stack2 hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes) ∗ F) ?_ ?_
    · rw [interp_mkE1Mem, ← hMerge2]; dsimp only [restF]; sep_perm
    · have hPostR := hPost r0
      dsimp only [runB2Post78] at hPostR
      simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hPostR
      rcases hPostR with ⟨⟨e5, b5⟩, hS5, _, _, hB5Eq, hBr3S, _, _, _, _⟩
      subst hB5Eq
      have hEnvPost : ([Val.int .w64 r0]).reverse ++ e4.map (SymVal.eval bases) =
          (.val (.int .w64 r0) :: e4).map (SymVal.eval bases) := rfl
      rw [hEnvPost, ← List.append_nil (((mlkemV5Encaps1_l1.blocks[2]!).ops.drop 78).map PromotedOp.orig)]
      refine step_funcm_eq (e1Bases_mkE1Bufs rfl) hS5 hMatchPost fun _ m5 hM5 => ?_
      have hTerm2 : (mlkemV5Encaps1_l1.blocks[2]!).term =
          Term.br 3 [26, 22, 17, 96, 50, 47, 83, 45, 52, 73, 55, 69, 14] := rfl
      rw [hTerm2]
      dsimp only [evalPromotedOps, evalPromotedTerm, arm64WpFuncM_ret]
      rw [MlKemV5BufSim.envGetList_map_symVal, hBr3S]
      change _ ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
        post tailPost 3 ((b3EntrySArgs (ab 0)).map (SymVal.eval bases)) []
      rcases mkE1Bufs_elim rfl rfl hM5 with ⟨stack3, rfl, hSt3M⟩
      have hSt3Len : stack3.length = 16896 := by
        rcases hSt3M with ⟨_, hEq, hL, _⟩; cases hEq; exact hL
      have hC8_3 : ∀ off v, lookupNat sb5.cache8 off = some v → (stack3.drop off).take 8 = leBytes64 v :=
        fun _ _ hLk => by rw [← val_encodeLE_w64_eq]; exact (hSt3M.get_cache8 hLk).2.2
      have hC16_3 : ∀ off v, lookupNat sb5.cache16 off = some v → (stack3.drop off).take 16 = Val.encodeLE .w128 (.v128 v) :=
        fun _ _ hLk => (hSt3M.get_cache16 hLk).2.2
      have hZ208 : (stack3.drop 5632).take 208 = List.replicate 208 0#8 :=
        slice_zeros_16_from_cache hSt3M 5632 13 rfl
      have hSs : (stack3.drop 6800).take 32 = hashed.take 32 := by
        simpa only [List.drop_zero] using
          slice_two_16 (hC16_3 6800 _ rfl) (hC16_3 6816 _ rfl) (by decide) (by omega)
      have hCoins : (stack3.drop 6832).take 32 = hashed.drop 32 :=
        (slice_two_16 (hC16_3 6832 _ rfl) (hC16_3 6848 _ rfl) (by decide) (by omega)).trans
          (List.take_of_length_le (by rw [List.length_drop, hHashLen]))
      exact hCont stack3 hSt3Len (hC8_3 0 ssPtr rfl) (hC8_3 8 sretPtr rfl)
        (hC8_3 16 randPtr rfl) (hC8_3 24 esPtr rfl) (hC8_3 32 esLen rfl)
        hZ208 hSs hCoins

/-! ## 5. Blocks `b3 -> b4 -> b8` (`memset`, 3× `memcpy`, `rho` Duplication & Rodata) -/

private theorem stepMlKemOpsFast_pure_any_bufs
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {ops : List Op} {senv senv' : List SymVal} {sbufs1 sbufs1' : List SymBuf}
    (hPure : ops.all (fun | .pure _ _ => true | _ => false) = true)
    (hStep : stepMlKemOpsFast symMap allocaMap ops senv sbufs1 = some (senv', sbufs1'))
    (sbufs2 : List SymBuf) :
    stepMlKemOpsFast symMap allocaMap ops senv sbufs2 = some (senv', sbufs2) := by
  rw [MlKemV5BufSim.stepMlKemOpsFast_eq] at hStep ⊢
  induction ops generalizing senv with
  | nil => cases hStep; rfl
  | cons op rest ih =>
      match op with
      | .pure p args =>
          simp only [List.all_cons, Bool.and_eq_true] at hPure
          simp only [MlKemV5BufSim.stepMlKemOps, MlKemV5BufSim.stepMlKemOp, Option.bind_eq_some_iff,
            Option.map_eq_some_iff] at hStep ⊢
          rcases hStep with ⟨⟨e1, b1⟩, ⟨sv, hP, hEq⟩, hRest⟩
          cases hEq
          exact ⟨(sv :: senv, sbufs2), ⟨sv, hP, rfl⟩, ih hPure.2 hRest⟩
      | .undef _ | .assert _ | .load _ _ | .store _ _ _ | .call _ _ _ | .syscall _ _ | .isaRaw _ _ =>
          simp only [List.all_cons, Bool.and_eq_true] at hPure; cases hPure.1

private theorem step_stack_memcpy1536
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {hdrPtr randPtr : BitVec 64} {dqHdr dqRand : Dfrac}
    {stack hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes : List (BitVec 8)} {F : SepProp}
    {k : List Val → FuncM α} {dstOff : Nat}
    (hMemcpy : Encaps1Memcpy1536Ok envCtx)
    (hab : (ab 0).toNat + 16896 ≤ 2 ^ 64)
    (hLen : stack.length = 16896)
    (hSrc : (stack.drop 4304).take 1536 = List.replicate 1536 0#8)
    (hLo : 5840 ≤ dstOff) (hHi : dstOff + 1536 ≤ 16896)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 16896 →
      (stack'.drop dstOff).take 1536 = List.replicate 1536 0#8 →
      (∀ off' len', (off' + len' ≤ dstOff ∨ dstOff + 1536 ≤ off') →
        (stack'.drop off').take len' = (stack.drop off').take len') →
      (interpBufMem arm64V4Arch.logic
        (mkE1Mem (ab 0) hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4) (envCtx.symAddr 6)
          dqHdr dqRand stack' hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes) ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail (k [.int .w64 (ab 0 + BitVec.ofNat 64 dstOff)])) :
    (interpBufMem arm64V4Arch.logic
      (mkE1Mem (ab 0) hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4) (envCtx.symAddr 6)
        dqHdr dqRand stack hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 2 1 [.int .w64 (ab 0 + BitVec.ofNat 64 dstOff),
                    .int .w64 (ab 0 + 4304#64), .int .w64 1536#64] k) := by
  let z1536 := List.replicate 1536 0#8
  have hzLen : z1536.length = 1536 := List.length_replicate
  let dstBs := (stack.drop dstOff).take 1536
  have hDstLen : dstBs.length = 1536 := by simp [dstBs, hLen]; omega
  rcases hMemcpy dstBs z1536 hDstLen hzLen with ⟨spec, hCalls, hSpecPre, hSpecPost⟩
  let g0 := stack.take 4304
  let g1 := (stack.drop 5840).take (dstOff - 5840)
  let g2 := stack.drop (dstOff + 1536)
  have hg0 : g0.length = 4304 := by simp [g0, hLen]
  have hg1 : g1.length = dstOff - 5840 := by simp [g1, hLen]; omega
  have hg2 : g2.length = 16896 - (dstOff + 1536) := by simp [g2, hLen]
  have hPref : g0 ++ z1536 ++ g1 = stack.take dstOff := by
    dsimp only [z1536]; rw [← hSrc]
    have h1 : (stack.take dstOff).drop 4304 = (stack.drop 4304).take 1536 ++ g1 := by
      rw [List.drop_take, show dstOff - 4304 = 1536 + (dstOff - 5840) by omega, List.take_add, List.drop_drop]
    rw [List.append_assoc, ← h1]
    have h0 : g0 = (stack.take dstOff).take 4304 := by
      dsimp only [g0]; rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [h0, List.take_append_drop]
  have hDecomp : stack = [g0, z1536, g1, dstBs, g2].flatten := by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, ← List.append_assoc, hPref]
    rw [List.append_assoc, show dstBs ++ g2 = stack.drop dstOff by
      simp only [dstBs, g2]; rw [← List.drop_drop, List.take_append_drop], List.take_append_drop]
  have hSplit : ptsTo (ab 0) .full stack =
      (ptsTo (ab 0) .full g0 ∗ ptsTo (ab 0 + 4304#64) .full z1536 ∗
       ptsTo (ab 0 + 5840#64) .full g1 ∗ ptsTo (ab 0 + BitVec.ofNat 64 dstOff) .full dstBs ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (dstOff + 1536)) .full g2) := by
    have hEq := ptsToSegs_eq (ab 0) [g0, z1536, g1, dstBs, g2] (by simp) (by rw [← hDecomp]; omega)
    rw [← hDecomp] at hEq
    simpa only [ptsToSegs, hg0, hzLen, hg1, hDstLen, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 4304 + 1536 = 5840 by decide, show 5840 + (dstOff - 5840) = dstOff by omega] using hEq
  rw [interp_mkE1Mem, hSplit]
  let restF : SepProp :=
    ptsTo (ab 0) .full g0 ∗ ptsTo (ab 0 + 5840#64) .full g1 ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (dstOff + 1536)) .full g2 ∗
    ptsTo hdrPtr dqHdr hdr64 ∗ ptsTo randPtr dqRand randBytes ∗
    ptsTo (envCtx.symAddr 3) .discarded ro0Bytes ∗ ptsTo (envCtx.symAddr 4) .discarded ro10Bytes ∗
    ptsTo (envCtx.symAddr 6) .discarded ro20Bytes ∗ emp ∗ F
  refine arm64WpFuncM_call spec hCalls (P := _) (F := restF) ?_ ?_
  · refine AtomSep.Entails.trans (by dsimp only [restF]; sep_perm)
      (AtomSep.sepConj_mono_left restF (hSpecPre (ab 0 + BitVec.ofNat 64 dstOff) (ab 0 + 4304#64)
        (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
  · intro rets
    refine AtomSep.Entails.trans
      (AtomSep.sepConj_mono_right restF (hSpecPost (ab 0 + BitVec.ofNat 64 dstOff) (ab 0 + 4304#64) rets)) ?_
    refine AtomSep.Entails.trans
      (Q := ⌜rets = [.int .w64 (ab 0 + BitVec.ofNat 64 dstOff)]⌝ ∗
        (ptsTo (ab 0 + BitVec.ofNat 64 dstOff) .full z1536 ∗ ptsTo (ab 0 + 4304#64) .full z1536 ∗ restF))
      (by sep_perm) (AtomSep.pure_sepConj_elim_left fun hRets => ?_)
    subst hRets
    let stack' := stack.take dstOff ++ z1536 ++ g2
    have hSt'Len : stack'.length = 16896 := by simp [stack', hLen, hzLen, hg2]; omega
    have hFlat' : [g0, z1536, g1, z1536, g2].flatten = stack' := by
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, ← List.append_assoc, hPref, stack']
    have hMerge :
        (ptsTo (ab 0) .full g0 ∗ ptsTo (ab 0 + 4304#64) .full z1536 ∗
         ptsTo (ab 0 + 5840#64) .full g1 ∗ ptsTo (ab 0 + BitVec.ofNat 64 dstOff) .full z1536 ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (dstOff + 1536)) .full g2) = ptsTo (ab 0) .full stack' := by
      have hEq := ptsToSegs_eq (ab 0) [g0, z1536, g1, z1536, g2] (by simp) (by rw [hFlat']; omega)
      rw [hFlat'] at hEq
      simpa only [ptsToSegs, hg0, hzLen, hg1, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 4304 + 1536 = 5840 by decide, show 5840 + (dstOff - 5840) = dstOff by omega] using hEq.symm
    refine AtomSep.Entails.trans (Q := interpBufMem arm64V4Arch.logic
        (mkE1Mem (ab 0) hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4) (envCtx.symAddr 6)
          dqHdr dqRand stack' hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes) ∗ F)
      (by rw [interp_mkE1Mem, ← hMerge]; dsimp only [restF]; sep_perm)
      (hCont stack' hSt'Len
        (by simpa only [show (stack.take dstOff).length = dstOff by simp [hLen]; omega, hzLen] using
          (drop_take_splice_self (pre := stack.take dstOff) (mid := z1536) (suf := g2)))
        (fun off' len' hDisj => splice_sub_slice_pres (by omega) hzLen hDisj))

private def runB3B4Summary (rcPtr : BitVec 64)
    (senv0 : List SymVal) (bufsA bufsE : List SymBuf) :
    Option (List SymBuf × List SymVal × List SymVal × List SymVal × List SymVal ×
            List SymBuf × List SymVal) :=
  let ops := (mlkemV5Encaps1_l1.blocks[3]!).ops
  (stepMlKemOpsFast (e1SymMap rcPtr) e1AllocaMap (ops.take 38) senv0 bufsA).bind fun (e1, b1) =>
  (stepMlKemOpsFast (e1SymMap rcPtr) e1AllocaMap ((ops.drop 39).take 8) (.ptr 0 4304 :: e1) []).bind fun (e2, _) =>
  (stepMlKemOpsFast (e1SymMap rcPtr) e1AllocaMap ((ops.drop 48).take 7) (.ptr 0 6864 :: e2) []).bind fun (e3, _) =>
  (stepMlKemOpsFast (e1SymMap rcPtr) e1AllocaMap ((ops.drop 56).take 7) (.ptr 0 8400 :: e3) []).bind fun (e4, _) =>
  (stepMlKemOpsFast (e1SymMap rcPtr) e1AllocaMap (ops.drop 64) (.ptr 0 9936 :: e4) bufsE).bind fun (e5, b5) =>
  let b4Args := [113, 34, 111, 32, 108, 30, 106, 105, 0, 35, 47, 23].map (symEnvGet e5)
  (stepMlKemOpsFast (e1SymMap rcPtr) e1AllocaMap (mlkemV5Encaps1_l1.blocks[4]!).ops b4Args.reverse b5).bind fun (e6, b6) =>
  some (b1,
    [31, 30, 29].map (symEnvGet e1),
    [2, 0, 4].map (symEnvGet e2),
    [4, 0, 2].map (symEnvGet e3),
    [4, 0, 2].map (symEnvGet e4),
    b6,
    [12, 11, 10, 9, 8, 7, 6, 5, 3, 2, 1].map (symEnvGet e6))

set_option maxRecDepth 16384 in
private theorem b3b4_eval_summary
    (ab0 sretPtr hdrPtr randPtr esPtr esLen ssPtr ro0Ptr ro10Ptr ro20Ptr rcPtr : BitVec 64)
    (dqHdr dqRand : Dfrac)
    (hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes : List (BitVec 8))
    (fHdr fRand fRo0 fRo10 fRo20 : Nat → BitVec 128) :
    let mkB := mkE1BufsGen hdrPtr randPtr ro0Ptr ro10Ptr ro20Ptr dqHdr dqRand
      hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes fHdr fRand fRo0 fRo10 fRo20
    let c8Base : List (Nat × BitVec 64) :=
      [(0, ssPtr), (8, sretPtr), (16, randPtr), (24, esPtr), (32, esLen)]
    let sbA0 : SymBuf := { base := ab0, len := 5632, cache8 := c8Base }
    let sbA1 : SymBuf :=
      { base := ab0, len := 5632,
        cache16 := (List.range 19).map (fun j => (5328 + 16 * j, 0#128)),
        cache8 := c8Base }
    let sbE0 : SymBuf := { base := ab0, len := 512, cache8 := c8Base }
    let sbE1 : SymBuf :=
      { base := ab0, len := 512,
        cache16 :=
          [(48, fRo20 0), (64, fRo10 0), (336, fRo0 0),
           (368, dup2x64 (lane64 (fHdr 1) 0)), (352, dup2x64 (lane64 (fHdr 1) 1)),
           (400, dup2x64 (lane64 (fHdr 0) 0)), (384, dup2x64 (lane64 (fHdr 0) 1))],
        cache8 :=
          [(88, (ab0 + 2224#64) ||| 11#64), (40, ab0 + 2224#64 + 1304#64)] ++ c8Base }
    runB3B4Summary rcPtr (b3EntrySArgs ab0).reverse (mkB sbA0) (mkB sbE0) =
      some (mkB sbA1,
        [.ptr 0 4304, .val (.int .w64 0#64), .val (.int .w64 1024#64)],
        [.ptr 0 6864, .ptr 0 4304, .val (.int .w64 1536#64)],
        [.ptr 0 8400, .ptr 0 4304, .val (.int .w64 1536#64)],
        [.ptr 0 9936, .ptr 0 4304, .val (.int .w64 1536#64)],
        mkB sbE1,
        [.ptr 0 16960, .val (.int .w64 (rcPtr + 0#64)), .ptr 0 4304, .ptr 0 12480,
         .ptr 0 2488, .val (.int .w64 544#64), .ptr 0 14280, .ptr 0 14016,
         .val (.int .w64 (0#64 ||| 0#64)), .val (.int .w64 ((ab0 + 14016#64) ||| 11#64)),
         .val (.int .w64 256#64)]) := rfl

/-- Step `b3 -> b4 -> b8`: zero `[5328..5632)`, `memset` `[4304..5328)`, 3× `memcpy` into
    `A^T[0..2]` (`[6864..11472)`), store `rho` duplications, pointer slots, and rodata constants
    into `[0..512)`, and jump to `b8` with `b8Args (ab 0) (envCtx.symAddr 5)`. -/
private theorem step_b3_to_b4_to_b8
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr hdrPtr randPtr esPtr esLen ssPtr : BitVec 64}
    {dqHdr dqRand : Dfrac}
    {stack3 hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes : List (BitVec 8)} {F : SepProp}
    (hMemset : Encaps1Memset1024Ok envCtx) (hMemcpy : Encaps1Memcpy1536Ok envCtx)
    (hab : (ab 0).toNat + 16896 ≤ 2 ^ 64) (habAlign : (ab 0).toNat % 16 = 0)
    (hSt3 : stack3.length = 16896)
    (hHdr : hdr64.length = 64) (hRand : randBytes.length = 32)
    (hRo0 : ro0Bytes.length = 16) (hRo10 : ro10Bytes.length = 16) (hRo20 : ro20Bytes.length = 16)
    (hS0 : (stack3.drop 0).take 8 = leBytes64 ssPtr)
    (hS8 : (stack3.drop 8).take 8 = leBytes64 sretPtr)
    (hS16 : (stack3.drop 16).take 8 = leBytes64 randPtr)
    (hS24 : (stack3.drop 24).take 8 = leBytes64 esPtr)
    (hS32 : (stack3.drop 32).take 8 = leBytes64 esLen)
    (hZ208 : (stack3.drop 5632).take 208 = List.replicate 208 0#8)
    (hSs : (stack3.drop 6800).take 32 = (sha3_512List (randBytes ++ hdr64.drop 32)).take 32)
    (hCoins : (stack3.drop 6832).take 32 = (sha3_512List (randBytes ++ hdr64.drop 32)).drop 32)
    (hCont : ∀ stack : List (BitVec 8),
      Encaps1Phase1Stack (ab 0) sretPtr randPtr esPtr esLen ssPtr
        hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes stack →
      (interpBufMem arm64V4Arch.logic
        (mkE1Mem (ab 0) hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4) (envCtx.symAddr 6)
          dqHdr dqRand stack hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes) ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
          post tailPost 8 (b8Args (ab 0) (envCtx.symAddr 5)) []) :
    (interpBufMem arm64V4Arch.logic
      (mkE1Mem (ab 0) hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4) (envCtx.symAddr 6)
        dqHdr dqRand stack3 hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
        post tailPost 3
        ((b3EntrySArgs (ab 0)).map (SymVal.eval
          (e1Bases (ab 0) hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4) (envCtx.symAddr 6)))) [] := by
  have hBlk3 : mlkemV5Encaps1_l1.blocks[3]? = some (mlkemV5Encaps1_l1.blocks[3]!) := rfl
  have hBlk4 : mlkemV5Encaps1_l1.blocks[4]? = some (mlkemV5Encaps1_l1.blocks[4]!) := rfl
  refine AtomSep.Entails.trans ?_ (arm64WpPromotedBlock_step_blk_kept 3 hBlk3 _)
  let bases := e1Bases (ab 0) hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4) (envCtx.symAddr 6)
  let mkB := mkE1Bufs hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4) (envCtx.symAddr 6)
    dqHdr dqRand hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes
  let c8Base : List (Nat × BitVec 64) := [(0, ssPtr), (8, sretPtr), (16, randPtr), (24, esPtr), (32, esLen)]
  let sbA0 : SymBuf := { base := ab 0, len := 5632, cache8 := c8Base }
  let sbA1 : SymBuf :=
    { base := ab 0, len := 5632,
      cache16 := (List.range 19).map (fun j => (5328 + 16 * j, 0#128)), cache8 := c8Base }
  let sbE0 : SymBuf := { base := ab 0, len := 512, cache8 := c8Base }
  let sbE1 : SymBuf :=
    { base := ab 0, len := 512,
      cache16 :=
        [(48, word128OfBytesLE ro20Bytes 0), (64, word128OfBytesLE ro10Bytes 0),
         (336, word128OfBytesLE ro0Bytes 0),
         (368, dup2x64 (lane64 (word128OfBytesLE hdr64 16) 0)),
         (352, dup2x64 (lane64 (word128OfBytesLE hdr64 16) 1)),
         (400, dup2x64 (lane64 (word128OfBytesLE hdr64 0) 0)),
         (384, dup2x64 (lane64 (word128OfBytesLE hdr64 0) 1))],
      cache8 := [(88, (ab 0 + 2224#64) ||| 11#64), (40, ab 0 + 2224#64 + 1304#64)] ++ c8Base }
  have hSum := b3b4_eval_summary (ab 0) sretPtr hdrPtr randPtr esPtr esLen ssPtr
    (envCtx.symAddr 3) (envCtx.symAddr 4) (envCtx.symAddr 6) (envCtx.symAddr 5)
    dqHdr dqRand hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes
    (fun k => word128OfBytesLE hdr64 (16 * k)) (fun k => word128OfBytesLE randBytes (16 * k))
    (fun _ => word128OfBytesLE ro0Bytes 0) (fun _ => word128OfBytesLE ro10Bytes 0)
    (fun _ => word128OfBytesLE ro20Bytes 0)
  dsimp only [runB3B4Summary] at hSum
  simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hSum
  rcases hSum with ⟨⟨e1, b1⟩, hS1, ⟨e2, b2⟩, hS2, ⟨e3, b3⟩, hS3, ⟨e4, b4⟩, hS4,
    ⟨e5, b5⟩, hS5, ⟨e6, b6⟩, hS6, hB1Eq, hC1, hC2, hC3, hC4, hB6Eq, hB8S⟩
  subst hB1Eq hB6Eq
  have hAt38 : (mlkemV5Encaps1_l1.blocks[3]!).ops[38]? = some (.call 1 1 [31, 30, 29]) := rfl
  have hAt47 : ((mlkemV5Encaps1_l1.blocks[3]!).ops.drop 39)[8]? = some (.call 2 1 [2, 0, 4]) := rfl
  have hAt55 : ((mlkemV5Encaps1_l1.blocks[3]!).ops.drop 48)[7]? = some (.call 2 1 [4, 0, 2]) := rfl
  have hAt63 : ((mlkemV5Encaps1_l1.blocks[3]!).ops.drop 56)[7]? = some (.call 2 1 [4, 0, 2]) := rfl
  rw [ops_split_call hAt38, ← List.map_reverse]
  -- Chunk A (`b3[0..38)`): split `stack3` at `5632`, frame `stack3.drop 5632`
  have hSt3Split : ptsTo (ab 0) .full stack3 =
      (ptsTo (ab 0) .full (stack3.take 5632) ∗ ptsTo (ab 0 + 5632#64) .full (stack3.drop 5632)) := by
    conv_lhs => rw [← List.take_append_drop 5632 stack3]
    rw [ptsTo_append (h := by simp [hSt3]), show (stack3.take 5632).length = 5632 by simp [hSt3]]
  let FtailA : SepProp := ptsTo (ab 0 + 5632#64) .full (stack3.drop 5632) ∗ F
  have hSbA0M : sbA0.Matches (.init (ab 0) .full (stack3.take 5632)) :=
    sb_matches_caches (by simp [hSt3]) (by decide) (by simp)
      (by simp only [c8Base, List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl | rfl | rfl | rfl | rfl) <;> dsimp only
          · exact ⟨by decide, by decide, by rw [drop_take_of_take_eq (by decide), hS0]⟩
          · exact ⟨by decide, by decide, by rw [drop_take_of_take_eq (by decide), hS8]⟩
          · exact ⟨by decide, by decide, by rw [drop_take_of_take_eq (by decide), hS16]⟩
          · exact ⟨by decide, by decide, by rw [drop_take_of_take_eq (by decide), hS24]⟩
          · exact ⟨by decide, by decide, by rw [drop_take_of_take_eq (by decide), hS32]⟩)
  refine AtomSep.Entails.trans (Q := interpBufMem arm64V4Arch.logic
      (mkE1Mem (ab 0) hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4) (envCtx.symAddr 6)
        dqHdr dqRand (stack3.take 5632) hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes) ∗ FtailA)
    (by rw [interp_mkE1Mem, interp_mkE1Mem, hSt3Split]; dsimp only [FtailA]; sep_perm) ?_
  refine step_funcm_eq (e1Bases_mkE1Bufs rfl) hS1 (mkE1Bufs_matches hSbA0M hHdr hRand hRo0 hRo10 hRo20)
    fun _ mA hMA => ?_
  rcases mkE1Bufs_elim rfl rfl hMA with ⟨stA, rfl, hStAM⟩
  have hStALen : stA.length = 5632 := by rcases hStAM with ⟨_, hEq, hL, _⟩; cases hEq; exact hL
  have hCA8 : ∀ off v, lookupNat sbA1.cache8 off = some v → (stA.drop off).take 8 = leBytes64 v :=
    fun _ _ hLk => by rw [← val_encodeLE_w64_eq]; exact (hStAM.get_cache8 hLk).2.2
  have hZ304 : (stA.drop 5328).take 304 = List.replicate 304 0#8 :=
    slice_zeros_16_from_cache hStAM 5328 19 rfl
  let stack3b := stA ++ stack3.drop 5632
  have hSt3bLen : stack3b.length = 16896 := by simp [stack3b, hStALen, hSt3]
  have hMerge3b : (ptsTo (ab 0) .full stA ∗ ptsTo (ab 0 + 5632#64) .full (stack3.drop 5632)) =
      ptsTo (ab 0) .full stack3b := by
    rw [ptsTo_append (h := by simp [hStALen, hSt3]), hStALen]
  have h3bPref : ∀ off len, off + len ≤ 5632 → (stack3b.drop off).take len = (stA.drop off).take len :=
    fun off len h => by rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hStALen]; omega)]
  have h3bSuf : ∀ off len, 5632 ≤ off → (stack3b.drop off).take len = (stack3.drop off).take len :=
    fun off len h => by rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hStALen,
      List.drop_drop, show 5632 + (off - 5632) = off by omega]
  -- Call `[38]`: `memset(ab 0 + 4304, 0, 1024)`
  dsimp only [evalPromotedOps]
  rw [MlKemV5BufSim.envGetList_map_symVal, hC1]
  change _ ⊢ arm64WpFuncM envCtx cfg onExit _ _ (.call 1 1
    [.int .w64 (ab 0 + 4304#64), .int .w64 0#64, .int .w64 1024#64] _)
  rcases hMemset ((stack3b.drop 4304).take 1024) (by simp [hSt3bLen]) with ⟨specM, hCallsM, hPreM, hPostM⟩
  have hSplitM := ptsTo_split_sub (ab 0) stack3b 4304 1024 (by omega) (by omega)
  let restM : SepProp :=
    ptsTo (ab 0) .full (stack3b.take 4304) ∗ ptsTo (ab 0 + 5328#64) .full (stack3b.drop 5328) ∗
    ptsTo hdrPtr dqHdr hdr64 ∗ ptsTo randPtr dqRand randBytes ∗
    ptsTo (envCtx.symAddr 3) .discarded ro0Bytes ∗ ptsTo (envCtx.symAddr 4) .discarded ro10Bytes ∗
    ptsTo (envCtx.symAddr 6) .discarded ro20Bytes ∗ emp ∗ F
  refine AtomSep.Entails.trans (Q := interpBufMem arm64V4Arch.logic
      (mkE1Mem (ab 0) hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4) (envCtx.symAddr 6)
        dqHdr dqRand stack3b hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes) ∗ F)
    (by rw [interp_mkE1Mem, interp_mkE1Mem, ← hMerge3b]; dsimp only [FtailA]; sep_perm) ?_
  rw [interp_mkE1Mem, hSplitM]
  refine arm64WpFuncM_call specM hCallsM (P := _) (F := restM)
    (AtomSep.Entails.trans (by dsimp only [restM]; sep_perm)
      (AtomSep.sepConj_mono_left restM (hPreM (ab 0 + 4304#64) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))))
    fun rets => ?_
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono_right restM (hPostM (ab 0 + 4304#64) rets)) ?_
  refine AtomSep.Entails.trans
    (Q := ⌜rets = [.int .w64 (ab 0 + 4304#64)]⌝ ∗
      (ptsTo (ab 0 + 4304#64) .full (List.replicate 1024 0#8) ∗ restM))
    (by sep_perm) (AtomSep.pure_sepConj_elim_left fun hRets => ?_)
  subst hRets
  let stack3c := stack3b.take 4304 ++ List.replicate 1024 0#8 ++ stack3b.drop 5328
  have hSt3cLen : stack3c.length = 16896 := by
    simp only [stack3c, List.length_append, List.length_take, List.length_replicate, List.length_drop, hSt3bLen]
    decide
  have hMerge3c :
      (ptsTo (ab 0) .full (stack3b.take 4304) ∗ ptsTo (ab 0 + 4304#64) .full (List.replicate 1024 0#8) ∗
       ptsTo (ab 0 + 5328#64) .full (stack3b.drop 5328)) = ptsTo (ab 0) .full stack3c := by
    have hM := ptsTo_merge_sub (ab 0) (stack3b.take 4304) (List.replicate 1024 0#8) (stack3b.drop 5328)
      (by simp only [List.length_take, List.length_replicate, List.length_drop, hSt3bLen]; decide)
    simpa only [show (stack3b.take 4304).length = 4304 by simp only [List.length_take, hSt3bLen]; decide,
      List.length_replicate, show 4304 + 1024 = 5328 by decide] using hM
  have h3cPres : ∀ off' len', (off' + len' ≤ 4304 ∨ 5328 ≤ off') →
      (stack3c.drop off').take len' = (stack3b.drop off').take len' :=
    fun _ _ hD => splice_sub_slice_pres (by omega) List.length_replicate hD
  have hZ1536 : (stack3c.drop 4304).take 1536 = List.replicate 1536 0#8 := by
    have h1024 : (stack3c.drop 4304).take 1024 = List.replicate 1024 0#8 := by
      simpa only [show (stack3b.take 4304).length = 4304 by simp [hSt3bLen], List.length_replicate] using
        (drop_take_splice_self (pre := stack3b.take 4304) (mid := List.replicate 1024 0#8) (suf := stack3b.drop 5328))
    have h304' : (stack3c.drop 5328).take 304 = List.replicate 304 0#8 := by
      rw [h3cPres 5328 304 (by decide), h3bPref 5328 304 (by decide), hZ304]
    have h208' : (stack3c.drop 5632).take 208 = List.replicate 208 0#8 := by
      rw [h3cPres 5632 208 (by decide), h3bSuf 5632 208 (by decide), hZ208]
    have h512 : (stack3c.drop 5328).take 512 = List.replicate 512 0#8 := by
      rw [show (512 : Nat) = 304 + 208 by decide, slice_concat_eq h304' h208', List.replicate_add]
    rw [show (1536 : Nat) = 1024 + 512 by decide, slice_concat_eq h1024 h512, List.replicate_add]
  refine AtomSep.Entails.trans (Q := interpBufMem arm64V4Arch.logic
      (mkE1Mem (ab 0) hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4) (envCtx.symAddr 6)
        dqHdr dqRand stack3c hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes) ∗ F)
    (by rw [interp_mkE1Mem, ← hMerge3c]; dsimp only [restM]; sep_perm) ?_
  -- Chunk B (`b3[39..47)`) + Call `[47]` (`memcpy` to `6864`)
  rw [ops_split_call hAt47, List.drop_drop]
  change _ ⊢ arm64WpFuncM envCtx cfg onExit _ _ (evalPromotedOps _ _ _ _ ((.ptr 0 4304 :: e1).map (SymVal.eval bases)) _ _)
  refine step_funcm_eq (e1Bases_mkE1Bufs rfl)
    (stepMlKemOpsFast_pure_any_bufs rfl hS2 (mkB { base := ab 0, len := 16896, constBytes := some stack3c }))
    (mkE1Bufs_matches (by simpa only [hSt3cLen] using SymBuf.Matches.init_constBytes (base := ab 0) (dq := .full) (bs := stack3c) (by omega))
      hHdr hRand hRo0 hRo10 hRo20) fun _ m2 hM2 => ?_
  rcases mkE1Bufs_elim rfl rfl hM2 with ⟨_, rfl, ⟨_, hEq, _, _, hC, _⟩⟩; cases hEq; have := hC stack3c rfl; subst this
  dsimp only [evalPromotedOps]; rw [MlKemV5BufSim.envGetList_map_symVal, hC2]
  refine step_stack_memcpy1536 (dstOff := 6864) hMemcpy hab hSt3cLen hZ1536 (by decide) (by decide)
    fun stack3d hSt3dLen hAT0 hPresD => ?_
  -- Chunk C (`b3[48..55)`) + Call `[55]` (`memcpy` to `8400`)
  rw [show 39 + (8 + 1) = 48 by decide, ops_split_call hAt55, List.drop_drop]
  change _ ⊢ arm64WpFuncM envCtx cfg onExit _ _ (evalPromotedOps _ _ _ _ ((.ptr 0 6864 :: e2).map (SymVal.eval bases)) _ _)
  refine step_funcm_eq (e1Bases_mkE1Bufs rfl)
    (stepMlKemOpsFast_pure_any_bufs rfl hS3 (mkB { base := ab 0, len := 16896, constBytes := some stack3d }))
    (mkE1Bufs_matches (by simpa only [hSt3dLen] using SymBuf.Matches.init_constBytes (base := ab 0) (dq := .full) (bs := stack3d) (by omega))
      hHdr hRand hRo0 hRo10 hRo20) fun _ m3 hM3 => ?_
  rcases mkE1Bufs_elim rfl rfl hM3 with ⟨_, rfl, ⟨_, hEq, _, _, hC, _⟩⟩; cases hEq; have := hC stack3d rfl; subst this
  dsimp only [evalPromotedOps]; rw [MlKemV5BufSim.envGetList_map_symVal, hC3]
  refine step_stack_memcpy1536 (dstOff := 8400) hMemcpy hab hSt3dLen
    (by rw [hPresD 4304 1536 (by decide), hZ1536]) (by decide) (by decide)
    fun stack3e hSt3eLen hAT1 hPresE => ?_
  -- Chunk D (`b3[56..63)`) + Call `[63]` (`memcpy` to `9936`)
  rw [show 48 + (7 + 1) = 56 by decide, ops_split_call hAt63, List.drop_drop]
  change _ ⊢ arm64WpFuncM envCtx cfg onExit _ _ (evalPromotedOps _ _ _ _ ((.ptr 0 8400 :: e3).map (SymVal.eval bases)) _ _)
  refine step_funcm_eq (e1Bases_mkE1Bufs rfl)
    (stepMlKemOpsFast_pure_any_bufs rfl hS4 (mkB { base := ab 0, len := 16896, constBytes := some stack3e }))
    (mkE1Bufs_matches (by simpa only [hSt3eLen] using SymBuf.Matches.init_constBytes (base := ab 0) (dq := .full) (bs := stack3e) (by omega))
      hHdr hRand hRo0 hRo10 hRo20) fun _ m4 hM4 => ?_
  rcases mkE1Bufs_elim rfl rfl hM4 with ⟨_, rfl, ⟨_, hEq, _, _, hC, _⟩⟩; cases hEq; have := hC stack3e rfl; subst this
  dsimp only [evalPromotedOps]; rw [MlKemV5BufSim.envGetList_map_symVal, hC4]
  refine step_stack_memcpy1536 (dstOff := 9936) hMemcpy hab hSt3eLen
    (by rw [hPresE 4304 1536 (by decide), hPresD 4304 1536 (by decide), hZ1536]) (by decide) (by decide)
    fun stack3f hSt3fLen hAT2 hPresF => ?_
  -- Chunk E (`b3[64..131)` -> `b4[0..2)` -> `b8`): split `stack3f` at `512`, frame `stack3f.drop 512`
  have h3fPresLow : ∀ off len, off + len ≤ 512 → (stack3f.drop off).take len = (stA.drop off).take len := fun off len h => by
    rw [hPresF off len (Or.inl (by omega)), hPresE off len (Or.inl (by omega)),
      hPresD off len (Or.inl (by omega)), h3cPres off len (Or.inl (by omega)), h3bPref off len (by omega)]
  have hSt3fSplit : ptsTo (ab 0) .full stack3f =
      (ptsTo (ab 0) .full (stack3f.take 512) ∗ ptsTo (ab 0 + 512#64) .full (stack3f.drop 512)) := by
    conv_lhs => rw [← List.take_append_drop 512 stack3f]
    rw [ptsTo_append (h := by simp [hSt3fLen]), show (stack3f.take 512).length = 512 by simp [hSt3fLen]]
  let FtailE : SepProp := ptsTo (ab 0 + 512#64) .full (stack3f.drop 512) ∗ F
  have hSbE0M : sbE0.Matches (.init (ab 0) .full (stack3f.take 512)) :=
    sb_matches_caches (by simp [hSt3fLen]) (by decide) (by simp)
      (by simp only [c8Base, List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl | rfl | rfl | rfl | rfl) <;> dsimp only
          · exact ⟨by decide, by decide, by rw [drop_take_of_take_eq (by decide), h3fPresLow 0 8 (by decide), hCA8 0 ssPtr rfl]⟩
          · exact ⟨by decide, by decide, by rw [drop_take_of_take_eq (by decide), h3fPresLow 8 8 (by decide), hCA8 8 sretPtr rfl]⟩
          · exact ⟨by decide, by decide, by rw [drop_take_of_take_eq (by decide), h3fPresLow 16 8 (by decide), hCA8 16 randPtr rfl]⟩
          · exact ⟨by decide, by decide, by rw [drop_take_of_take_eq (by decide), h3fPresLow 24 8 (by decide), hCA8 24 esPtr rfl]⟩
          · exact ⟨by decide, by decide, by rw [drop_take_of_take_eq (by decide), h3fPresLow 32 8 (by decide), hCA8 32 esLen rfl]⟩)
  rw [show 56 + (7 + 1) = 64 by decide, ← List.append_nil (((mlkemV5Encaps1_l1.blocks[3]!).ops.drop 64).map PromotedOp.orig)]
  change _ ⊢ arm64WpFuncM envCtx cfg onExit _ _ (evalPromotedOps _ _ _ _ ((.ptr 0 9936 :: e4).map (SymVal.eval bases)) _ _)
  refine AtomSep.Entails.trans (Q := interpBufMem arm64V4Arch.logic
      (mkE1Mem (ab 0) hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4) (envCtx.symAddr 6)
        dqHdr dqRand (stack3f.take 512) hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes) ∗ FtailE)
    (by rw [interp_mkE1Mem, interp_mkE1Mem, hSt3fSplit]; dsimp only [FtailE]; sep_perm) ?_
  refine step_funcm_eq (e1Bases_mkE1Bufs rfl) hS5 (mkE1Bufs_matches hSbE0M hHdr hRand hRo0 hRo10 hRo20)
    fun hB5 m5 hM5 => ?_
  have hTerm3 : (mlkemV5Encaps1_l1.blocks[3]!).term =
      Term.br 4 [113, 34, 111, 32, 108, 30, 106, 105, 0, 35, 47, 23] := rfl
  rw [hTerm3]; dsimp only [evalPromotedOps, evalPromotedTerm, arm64WpFuncM_ret]
  rw [MlKemV5BufSim.envGetList_map_symVal]
  refine AtomSep.Entails.trans ?_ (arm64WpPromotedBlock_step_blk_kept 4 hBlk4 _)
  rw [← List.map_reverse, ← List.append_nil ((mlkemV5Encaps1_l1.blocks[4]!).ops.map PromotedOp.orig)]
  refine step_funcm_eq hB5 hS6 hM5 fun _ m6 hM6 => ?_
  have hTerm4 : (mlkemV5Encaps1_l1.blocks[4]!).term = Term.br 8 [12, 11, 10, 9, 8, 7, 6, 5, 3, 2, 1] := rfl
  rw [hTerm4]; dsimp only [evalPromotedOps, evalPromotedTerm, arm64WpFuncM_ret]
  rw [MlKemV5BufSim.envGetList_map_symVal, hB8S]
  have hB8Eq :
      ([SymVal.ptr 0 16960, .val (.int .w64 (envCtx.symAddr 5 + 0#64)), .ptr 0 4304, .ptr 0 12480,
        .ptr 0 2488, .val (.int .w64 544#64), .ptr 0 14280, .ptr 0 14016,
        .val (.int .w64 (0#64 ||| 0#64)), .val (.int .w64 ((ab 0 + 14016#64) ||| 11#64)),
        .val (.int .w64 256#64)]).map (SymVal.eval bases) = b8Args (ab 0) (envCtx.symAddr 5) := by
    simp only [List.map_cons, List.map_nil, SymVal.eval, bases, e1Bases, b8Args,
      BitVec.add_zero, BitVec.zero_or, bv64_or_11_of_mod16 (ab 0) 14016 habAlign (by decide)]
  rw [hB8Eq]
  rcases mkE1Bufs_elim rfl rfl hM6 with ⟨st512, rfl, hSt512M⟩
  have h512Len : st512.length = 512 := by rcases hSt512M with ⟨_, hEq, hL, _⟩; cases hEq; exact hL
  let stackFinal := st512 ++ stack3f.drop 512
  have hFinLen : stackFinal.length = 16896 := by simp [stackFinal, h512Len, hSt3fLen]
  have hMergeFin : (ptsTo (ab 0) .full st512 ∗ ptsTo (ab 0 + 512#64) .full (stack3f.drop 512)) =
      ptsTo (ab 0) .full stackFinal := by
    rw [ptsTo_append (h := by simp [h512Len, hSt3fLen]), h512Len]
  have hFinLo : ∀ off len, off + len ≤ 512 → (stackFinal.drop off).take len = (st512.drop off).take len :=
    fun off len h => by rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [h512Len]; omega)]
  have hFinHi : ∀ off len, 512 ≤ off → (stackFinal.drop off).take len = (stack3f.drop off).take len :=
    fun off len h => by rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, h512Len,
      List.drop_drop, show 512 + (off - 512) = off by omega]
  have hE8 : ∀ off v, lookupNat sbE1.cache8 off = some v → (stackFinal.drop off).take 8 = leBytes64 v :=
    fun off v hLk => by
      have ⟨_, hBnd, hVal⟩ := hSt512M.get_cache8 hLk
      rw [hFinLo off 8 (by omega), ← val_encodeLE_w64_eq, hVal]
  have hE16 : ∀ off v, lookupNat sbE1.cache16 off = some v → (stackFinal.drop off).take 16 = leBytes128 v :=
    fun off v hLk => by
      have ⟨_, hBnd, hVal⟩ := hSt512M.get_cache16 hLk
      rw [hFinLo off 16 (by omega), ← val_encodeLE_w128_eq, hVal]
  have hAT : (stackFinal.drop 6864).take 4608 = List.replicate 4608 0#8 := by
    have h0 : (stackFinal.drop 6864).take 1536 = List.replicate 1536 0#8 := by
      rw [hFinHi 6864 1536 (by decide), hPresF 6864 1536 (by decide), hPresE 6864 1536 (by decide), hAT0]
    have h1 : (stackFinal.drop 8400).take 1536 = List.replicate 1536 0#8 := by
      rw [hFinHi 8400 1536 (by decide), hPresF 8400 1536 (by decide), hAT1]
    have h2 : (stackFinal.drop 9936).take 1536 = List.replicate 1536 0#8 := by
      rw [hFinHi 9936 1536 (by decide), hAT2]
    have h12 : (stackFinal.drop 8400).take 3072 = List.replicate 3072 0#8 := by
      rw [show (3072 : Nat) = 1536 + 1536 by decide, slice_concat_eq h1 h2, List.replicate_add]
    rw [show (4608 : Nat) = 1536 + 3072 by decide, slice_concat_eq h0 h12, List.replicate_add]
  have hStackInv : Encaps1Phase1Stack (ab 0) sretPtr randPtr esPtr esLen ssPtr
      hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes stackFinal :=
    { len := hFinLen
      ssPtr_eq := hE8 0 ssPtr rfl
      sretPtr_eq := hE8 8 sretPtr rfl
      randPtr_eq := hE8 16 randPtr rfl
      esPtr_eq := hE8 24 esPtr rfl
      esLen_eq := hE8 32 esLen rfl
      ptrDc8_eq := by
        have h := hE8 40 (ab 0 + 2224#64 + 1304#64) rfl
        rwa [BitVec.add_assoc] at h
      ro20_eq := by rw [hE16 48 _ rfl, leBytes128_word128OfBytesLE_eq hRo20]
      ro10_eq := by rw [hE16 64 _ rfl, leBytes128_word128OfBytesLE_eq hRo10]
      ptr8bb_eq := by
        have h := hE8 88 ((ab 0 + 2224#64) ||| 11#64) rfl
        rwa [bv64_or_11_of_mod16 (ab 0) 2224 habAlign (by decide)] at h
      ro0_eq := by rw [hE16 336 _ rfl, leBytes128_word128OfBytesLE_eq hRo0]
      seedDup3_eq := by rw [hE16 352 _ rfl, lane64_word128OfBytesLE_1, word64OfBytesLE_take32 (by decide)]
      seedDup2_eq := by rw [hE16 368 _ rfl, lane64_word128OfBytesLE_0, word64OfBytesLE_take32 (by decide)]
      seedDup1_eq := by rw [hE16 384 _ rfl, lane64_word128OfBytesLE_1, word64OfBytesLE_take32 (by decide)]
      seedDup0_eq := by rw [hE16 400 _ rfl, lane64_word128OfBytesLE_0, word64OfBytesLE_take32 (by decide)]
      scratchZero_eq := by
        rw [hFinHi 4304 1536 (by decide), hPresF 4304 1536 (by decide),
          hPresE 4304 1536 (by decide), hPresD 4304 1536 (by decide), hZ1536]
      ss_eq := by
        rw [hFinHi 6800 32 (by decide), hPresF 6800 32 (by decide), hPresE 6800 32 (by decide),
          hPresD 6800 32 (by decide), h3cPres 6800 32 (by decide), h3bSuf 6800 32 (by decide), hSs]
      coins_eq := by
        rw [hFinHi 6832 32 (by decide), hPresF 6832 32 (by decide), hPresE 6832 32 (by decide),
          hPresD 6832 32 (by decide), h3cPres 6832 32 (by decide), h3bSuf 6832 32 (by decide), hCoins]
      aTransZero_eq := hAT }
  refine AtomSep.Entails.trans (Q := interpBufMem arm64V4Arch.logic
      (mkE1Mem (ab 0) hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4) (envCtx.symAddr 6)
        dqHdr dqRand stackFinal hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes) ∗ F)
    (by rw [interp_mkE1Mem, interp_mkE1Mem, ← hMergeFin]; dsimp only [FtailE]; sep_perm)
    (hCont stackFinal hStackInv)

/-! ## 6. Public Phase 1 Entry-to-`b8` Theorem -/

public section

/-- Wave 4A Phase 1 (`b0 -> b2 -> b3 -> b4 -> b8`) of `mlkem768::incremental::encapsulate1_serialized`
    under `keptAllocaPlan 16896`: probes and materializes `alloca 0` (`16896` B), checks
    `32 ≤ ssLen`, computes `(ss, coins) = SHA3-512(randBytes ++ hdr64.drop 32)`, zeroes scratch
    and `A^T[0..2]`, initializes `rho` duplications and rodata slots, and hands off to block `8`
    with `b8Args (ab 0) (envCtx.symAddr 5)` and `Encaps1Phase1Stack`. -/
theorem encaps1V5_phase1_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr hdrPtr randPtr esPtr esLen ssPtr ssLen : BitVec 64}
    {dqHdr dqRand : Dfrac}
    {hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes : List (BitVec 8)} {F : SepProp}
    (hKeccak : Encaps1Keccak72Ok envCtx)
    (hMemset : Encaps1Memset1024Ok envCtx)
    (hMemcpy : Encaps1Memcpy1536Ok envCtx)
    (hab : (ab 0).toNat + 16896 ≤ 2 ^ 64)
    (habAlign : (ab 0).toNat % 16 = 0)
    (hss : 32 ≤ ssLen.toNat)
    (hHdr : hdr64.length = 64) (hRand : randBytes.length = 32)
    (hRo0 : ro0Bytes.length = 16) (hRo10 : ro10Bytes.length = 16) (hRo20 : ro20Bytes.length = 16)
    (hCont : ∀ stack : List (BitVec 8),
      Encaps1Phase1Stack (ab 0) sretPtr randPtr esPtr esLen ssPtr
        hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes stack →
      (ptsTo (ab 0) .full stack ∗ ptsTo hdrPtr dqHdr hdr64 ∗ ptsTo randPtr dqRand randBytes ∗
       ptsTo (envCtx.symAddr 3) .discarded ro0Bytes ∗ ptsTo (envCtx.symAddr 4) .discarded ro10Bytes ∗
       ptsTo (envCtx.symAddr 6) .discarded ro20Bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
          post tailPost 8 (b8Args (ab 0) (envCtx.symAddr 5)) []) :
    (ptsToUninit (ab 0) 16896 ∗ ptsTo hdrPtr dqHdr hdr64 ∗ ptsTo randPtr dqRand randBytes ∗
     ptsTo (envCtx.symAddr 3) .discarded ro0Bytes ∗ ptsTo (envCtx.symAddr 4) .discarded ro10Bytes ∗
     ptsTo (envCtx.symAddr 6) .discarded ro20Bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
        post tailPost 0
        [.int .w64 sretPtr, .int .w64 hdrPtr, .int .w64 randPtr, .int .w64 esPtr,
         .int .w64 esLen, .int .w64 ssPtr, .int .w64 ssLen] [] := by
  refine step_b0_uninit_to_b2 hab hss fun stack0 hSt0 => ?_
  refine AtomSep.Entails.trans (Q := interpBufMem arm64V4Arch.logic
      (mkE1Mem (ab 0) hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4) (envCtx.symAddr 6)
        dqHdr dqRand stack0 hdr64 randBytes ro0Bytes ro10Bytes ro20Bytes) ∗ F)
    (by rw [interp_mkE1Mem]; sep_perm) ?_
  refine step_b2_to_b3 hKeccak hab hSt0 hHdr hRand hRo0 hRo10 hRo20
    fun stack3 hSt3 hS0 hS8 hS16 hS24 hS32 hZ208 hSs hCoins => ?_
  refine step_b3_to_b4_to_b8 hMemset hMemcpy hab habAlign hSt3 hHdr hRand hRo0 hRo10 hRo20
    hS0 hS8 hS16 hS24 hS32 hZ208 hSs hCoins fun stack hInv => ?_
  exact AtomSep.Entails.trans (by rw [interp_mkE1Mem]; sep_perm) (hCont stack hInv)

end

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1V5Prologue
