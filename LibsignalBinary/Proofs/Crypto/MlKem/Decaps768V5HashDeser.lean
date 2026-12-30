/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import GeneratedLean.VDec.MlKemV5Decaps768DecompShards.Meta -- proof-setup: allow-public-import
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Hash.Keccak
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import

import ProofLib.Arm64.Sep.Tactics
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.Common.FastSep

/-!
# Wave 4C Phase 4 (`b76..b84 -> b85`) of `decapsulate_compressed_key` (ProofLib V5)

Proves the hash and public-key deserialization phase of
`mlkem768::incremental::decapsulate_compressed_key`
(`GeneratedLean.VDec.MlKemV5Decaps768Decomp.mlkemV5Decaps768_l1`) under `keptAllocaPlan 25792`:
1. `b76..b78`:
   - Spills `m'` (32 B from `stack[20832..20864)`) as 32 zero-extended `u32` words into
     `stack[8..136)` (exact `Decaps768V5ReencV.decaps768MSpillBytes` layout) and packs
     `m' || H(pk)` (64 B, reading `H(pk)` from `dkPtr + 2336`) into `stack[4560..4624)`.
   - Invokes `keccak2<72, 0x06>` (`sym 18`, `ccId 1`) to compute `(kGood, coins) = G(m' || H(pk))`
     and copies `kGood` into `stack[4624..4656)` and `coins` into `stack[4656..4688)`.
   - Reads `z` (`dkPtr + 2368`, 32 B) into `stack[4688..4720)` and `memcpy`s `ct` (`1088` B from
     `stack[3472..4560)`) into `stack[4720..5808)`, forming `z || ct` (`1120` B).
   - Invokes `keccak2<136, 0x1f>` (`sym 19`, `ccId 3`) to compute `kRej = J(z || ct)` (`32` B)
     into `stack[25744..25776)`.
   - Stores `ab 0 + 13520#64` at `stack[240..248)` and zeroes `stack[12496..18160)` (`5664` B).
2. `b79..b84 -> b85`:
   - Runs three 16-iteration NEON 12-bit mod-`3329` deserialization loops unpacking `pk_t[0..2]`
     (`dk[1152..2304)`, `3 * 384` B) into `t0` at `stack[11984..12496)` (`b81` `memcpy`),
     `t1` at `stack[12496..13008)` (`b83` `memcpy`), and `t2` in scratch `stack[5808..6320)`
     (copied to `13008..13520` at the start of `b85`), preserving `stack[13008..18160)` zeroed
     and every byte outside `hashDeserWritten` unchanged.
   - Hands off to `b85` with `decaps768B85Args (ab 0) zetasPtr`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768V5HashDeser
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64.Process (ProcessOutcome)
open AsmCore (leBytes32 leBytes64 leBytes128 word32OfBytesLE word64OfBytesLE)
open AtomSep (Dfrac Entails SepProp emp ptsTo)
open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open CryptoGames.SHA3 (sha3_512List shake256List)
open CryptoGames.MLKEM (Poly16 byteDecodeMod)
open GeneratedLean.VDec.MlKemV5Decaps768Decomp (mlkemV5Decaps768_l1)
open LibsignalBinary.Generated.Crypto (libcrux_ml_kem_cst16_off3c0Atom)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim
  (SymVal disjointRange evalMlKemRaw evalMlKemRaw_sound extractVals keptAllocaPlan
   strictHead symEnvGet evalPromotedOps_append_bind)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (memcpyFullV4Spec)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (keccakSlicePairBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs
  (poly16ToBytes poly16ToBytes_length poly16ToBytes_bytesToPoly16)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs (cst3b70Vec)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
  (deser12RawVec deser12ModVec deser12ModPairAt deser12ModPoly_spec
   polyPairPrefixBytes polyPairPrefixBytes_zero polyPairPrefixBytes_length polyPairPrefixBytes_succ)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (dup4x32 simdIns32)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 pack4x32 lane32)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
  (simdAdd8h simdCmhs8h simdTbl16b simdUshl8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
  (sha3_512List_length shake256List_length)

/-! ## Section 1: Public Interface (Contracts, Entry/Exit Args, & Stack Invariant) -/

public section

/-- V5 `memset` specification overwriting initialized `dstBs` (`sym 1`, `ccId 1`). -/
@[expose] def decaps768MemsetFullV4Spec (ccId : CallConvId) (dstBs : List (BitVec 8)) :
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

/-- V5 `keccak2<72, 0x06>` (`SHA3-512`) single-buffer specification (`sym 18`, `ccId 1`)
    overwriting initialized 64-byte output slices `old0`, `old1`. -/
@[expose] def decaps768Keccak72_06SingleFullV4Spec (ccId : CallConvId)
    (dqDesc dq : Dfrac) (p : BitVec 64)
    (msg old0 old1 : List (BitVec 8)) : V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    let desc := (args.getD 0 (.int .w64 0#64)).as64
    let out0 := (args.getD 1 (.int .w64 0#64)).as64
    let out1 := (args.getD 2 (.int .w64 0#64)).as64
    ⌜msg.length < 72 ∧ p.toNat + msg.length ≤ 2 ^ 64 ∧
      old0.length = 64 ∧ old1.length = 64⌝ ∗
    ptsTo desc dqDesc (keccakSlicePairBytes p msg.length p msg.length) ∗
    ptsTo p dq msg ∗
    ptsTo out0 .full old0 ∗
    ptsTo out1 .full old1
  post := fun args rets =>
    let desc := (args.getD 0 (.int .w64 0#64)).as64
    let out0 := (args.getD 1 (.int .w64 0#64)).as64
    let out1 := (args.getD 2 (.int .w64 0#64)).as64
    ptsTo desc dqDesc (keccakSlicePairBytes p msg.length p msg.length) ∗
    ptsTo p dq msg ∗
    ptsTo out0 .full (sha3_512List msg) ∗
    ptsTo out1 .full (sha3_512List msg) ∗
    ⌜rets.length = 1⌝

/-- V5 `keccak2<136, 0x1f>` (`SHAKE-256`) single-buffer specification (`sym 19`, `ccId 3`)
    overwriting initialized `outLen`-byte output slices `old0`, `old1`
    (definitionally equal to `Decaps768V5ReencNoise.reencNoiseKeccak136_1fSingleFullV4Spec`). -/
@[expose] def decaps768Keccak136_1fSingleFullV4Spec (ccId : CallConvId) (outLen : Nat)
    (dqDesc dq : Dfrac) (p : BitVec 64)
    (msg old0 old1 : List (BitVec 8)) : V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    let desc := (args.getD 0 (.int .w64 0#64)).as64
    let out0 := (args.getD 1 (.int .w64 0#64)).as64
    let len0 := (args.getD 2 (.int .w64 0#64)).as64
    let out1 := (args.getD 3 (.int .w64 0#64)).as64
    let len1 := (args.getD 4 (.int .w64 0#64)).as64
    ⌜(outLen = 32 ∨ outLen = 128) ∧
      len0 = BitVec.ofNat 64 outLen ∧ len1 = BitVec.ofNat 64 outLen ∧
      msg.length < 2 ^ 32 ∧ p.toNat + msg.length ≤ 2 ^ 64 ∧
      old0.length = outLen ∧ old1.length = outLen⌝ ∗
    ptsTo desc dqDesc (keccakSlicePairBytes p msg.length p msg.length) ∗
    ptsTo p dq msg ∗
    ptsTo out0 .full old0 ∗
    ptsTo out1 .full old1
  post := fun args rets =>
    let desc := (args.getD 0 (.int .w64 0#64)).as64
    let out0 := (args.getD 1 (.int .w64 0#64)).as64
    let out1 := (args.getD 3 (.int .w64 0#64)).as64
    ptsTo desc dqDesc (keccakSlicePairBytes p msg.length p msg.length) ∗
    ptsTo p dq msg ∗
    ptsTo out0 .full (shake256List outLen msg) ∗
    ptsTo out1 .full (shake256List outLen msg) ∗
    ⌜rets.length = 1⌝

/-- External callee assumptions needed by Phase 4 (`b76..b84`):
    `sym 0` = `memcpy` (`ccId 1`), `sym 1` = `memset` (`ccId 1`),
    `sym 18` = `keccak2<72, 0x06>` (`ccId 1`), and `sym 19` = `keccak2<136, 0x1f>` (`ccId 3`). -/
structure Decaps768HashDeserCallsOk (envCtx : Arm64EnvCtx) : Prop where
  memcpy_ok : ∀ dstBs srcBs : List (BitVec 8),
    envCtx.calls 0 1 (memcpyFullV4Spec 1 .full dstBs srcBs)
  memset_ok : ∀ dstBs : List (BitVec 8),
    envCtx.calls 1 1 (decaps768MemsetFullV4Spec 1 dstBs)
  keccak72_ok : ∀ (p : BitVec 64) (msg old0 old1 : List (BitVec 8)),
    envCtx.calls 18 1 (decaps768Keccak72_06SingleFullV4Spec 1 .full .full p msg old0 old1)
  keccak1f32_ok : ∀ (p : BitVec 64) (msg old0 old1 : List (BitVec 8)),
    envCtx.calls 19 3 (decaps768Keccak136_1fSingleFullV4Spec 3 32 .full .full p msg old0 old1)

/-- Exact 128-byte spilled layout of `m'` at `ab 0 + 8 .. ab 0 + 136`
    (definitionally equal to `Decaps768V5ReencV.decaps768MSpillBytes`). -/
@[expose] def hashDeserMSpillBytes (m' : List (BitVec 8)) : List (BitVec 8) :=
  let w := fun i => leBytes32 ((m'.getD i 0#8).zeroExtend 32)
  w 1 ++ w 0 ++ w 3 ++ w 2 ++ w 4 ++ w 5 ++ w 7 ++ w 6 ++
  w 8 ++ w 9 ++ w 11 ++ w 10 ++ w 12 ++ w 13 ++ w 14 ++ w 15 ++
  w 17 ++ w 16 ++ w 18 ++ w 19 ++ w 21 ++ w 20 ++ w 22 ++ w 23 ++
  w 25 ++ w 24 ++ w 29 ++ w 26 ++ w 27 ++ w 31 ++ w 30 ++ w 28

/-- Exact 5 entry arguments `[x22, x23, x25, x28, x29]` at block `76`
    (definitionally equal to `Decaps768V5CpaDec.decaps768B76Args`). -/
@[expose] def decaps768B76Args (ab0 dkPtr zetasPtr : BitVec 64) : List Val :=
  [ .int .w64 zetasPtr,
    .int .w64 (dkPtr + 384#64),
    .int .w64 (ab0 + 21096#64),
    .int .w64 (ab0 + 20832#64),
    .int .w64 (ab0 + 25856#64) ]

/-- Exact 4 exit arguments `[x22, x25, x28, x29]` passed from `b84` into block `85`. -/
@[expose] def decaps768B85Args (ab0 zetasPtr : BitVec 64) : List Val :=
  [ .int .w64 zetasPtr,
    .int .w64 (ab0 + 21096#64),
    .int .w64 (ab0 + 20832#64),
    .int .w64 (ab0 + 25856#64) ]

/-- Complete set of stack byte offsets within `alloca 0` (`[0, 25792)`) modified by `b76..b84`.
    Every index outside `hashDeserWritten` is preserved byte-for-byte from `b76` to `b85`. -/
@[expose] def hashDeserWritten (idx : Nat) : Prop :=
  (8 ≤ idx ∧ idx < 136) ∨
  (240 ≤ idx ∧ idx < 248) ∨
  (4560 ≤ idx ∧ idx < 6320) ∨
  (11984 ≤ idx ∧ idx < 18160) ∨
  (22528 ≤ idx ∧ idx < 22560) ∨
  (25744 ≤ idx ∧ idx < 25776)

/-- Complete post-state invariant on `alloca 0` (`25792` B at `ab 0`) upon entering block `85`. -/
structure Decaps768HashDeserStack
    (ab0 : BitVec 64) (dkBs ctBs m' stackIn stackOut : List (BitVec 8)) : Prop where
  len : stackOut.length = 25792
  mSpill_eq : (stackOut.drop 8).take 128 = hashDeserMSpillBytes m'
  ptr240_eq : (stackOut.drop 240).take 8 = leBytes64 (ab0 + 13520#64)
  gIn_eq : (stackOut.drop 4560).take 64 = m' ++ (dkBs.drop 2336).take 32
  kGood_eq : (stackOut.drop 4624).take 32 =
    (sha3_512List (m' ++ (dkBs.drop 2336).take 32)).take 32
  coins_eq : (stackOut.drop 4656).take 32 =
    (sha3_512List (m' ++ (dkBs.drop 2336).take 32)).drop 32
  jIn_eq : (stackOut.drop 4688).take 1120 = (dkBs.drop 2368).take 32 ++ ctBs
  t2_scratch_eq : (stackOut.drop 5808).take 512 =
    poly16ToBytes ((byteDecodeMod 12 ((dkBs.drop 1920).take 384)).map (BitVec.ofNat 16 ·))
  t0_eq : (stackOut.drop 11984).take 512 =
    poly16ToBytes ((byteDecodeMod 12 ((dkBs.drop 1152).take 384)).map (BitVec.ofNat 16 ·))
  t1_eq : (stackOut.drop 12496).take 512 =
    poly16ToBytes ((byteDecodeMod 12 ((dkBs.drop 1536).take 384)).map (BitVec.ofNat 16 ·))
  zeroTail_eq : (stackOut.drop 13008).take 5152 = List.replicate 5152 0#8
  kRej_eq : (stackOut.drop 25744).take 32 =
    shake256List 32 ((dkBs.drop 2368).take 32 ++ ctBs)
  preserved : ∀ idx < 25792, ¬ hashDeserWritten idx → stackOut[idx]? = stackIn[idx]?

/-- O(1) validity of `keptAllocaPlan 25792` for `mlkemV5Decaps768_l1`. -/
theorem decaps768V5_hashDeser_keptPlan_valid :
    checkMem2Reg mlkemV5Decaps768_l1 (keptAllocaPlan 25792) = true := by
  have hA : mlkemV5Decaps768_l1.allocas = [{ size := 25792, align := 16 }] := rfl
  simp only [checkMem2Reg, checkPlanValid, checkPlanLayout, checkEntryAbs, keptAllocaPlan, hA]
  decide

end

/-! ## Section 2: Private Write-Log Symbolic Stepper & Byte-Slice Helpers -/

private theorem checkMem2Reg_kept :
    checkMem2Reg mlkemV5Decaps768_l1 (keptAllocaPlan 25792) = true :=
  decaps768V5_hashDeser_keptPlan_valid

private def decapsBlk (bid : BlockId) : V4Block :=
  mlkemV5Decaps768_l1.blocks.getD bid { params := [], ops := [], term := .unreachable }

private theorem promoteBlock_kept_ops (bid : BlockId) (blk : V4Block) :
    (promoteBlock (keptAllocaPlan 25792) bid blk).ops = blk.ops.map .orig := by
  dsimp only [promoteBlock, keptAllocaPlan]
  exact promoteOps_empty _ _

private theorem updateBytes_length {bs patch : List (BitVec 8)} {off : Nat}
    (h : off + patch.length ≤ bs.length) :
    (updateBytes bs off patch).length = bs.length := by
  unfold updateBytes; simp only [List.length_append, List.length_take, List.length_drop]; omega

private theorem updateBytes_slice_eq {bs patch : List (BitVec 8)} {off n : Nat}
    (hn : patch.length = n) (h : off + n ≤ bs.length) :
    ((updateBytes bs off patch).drop off).take n = patch := by
  unfold updateBytes
  have htake : (bs.take off).length = off := by simp; omega
  rw [List.append_assoc, List.drop_append, htake, Nat.sub_self, List.drop_zero,
      List.drop_eq_nil_of_le (by omega), List.nil_append,
      List.take_append_of_le_length (by omega), ← hn, List.take_length]

private theorem updateBytes_slice_disjoint_left {bs patch : List (BitVec 8)} {off q n : Nat}
    (hoff : off ≤ bs.length) (h : q + n ≤ off) :
    ((updateBytes bs off patch).drop q).take n = (bs.drop q).take n := by
  unfold updateBytes
  have htake : (bs.take off).length = off := by simp; omega
  rw [List.append_assoc, List.drop_append, htake]
  have hsub : q - off = 0 := by omega
  rw [hsub, List.drop_zero, List.take_append_of_le_length (by simp; omega)]
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

private theorem updateBytes_slice_disjoint_right {bs patch : List (BitVec 8)} {off q n : Nat}
    (hoff : off + patch.length ≤ bs.length) (h : off + patch.length ≤ q) :
    ((updateBytes bs off patch).drop q).take n = (bs.drop q).take n := by
  unfold updateBytes
  have hpre : (bs.take off ++ patch).length = off + patch.length := by simp; omega
  rw [List.drop_append, hpre, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_drop,
      show off + patch.length + (q - (off + patch.length)) = q by omega]

private theorem updateBytes_slice_disjoint {bs patch : List (BitVec 8)} {off q n : Nat}
    (hoff : off + patch.length ≤ bs.length) (hdisj : disjointRange q n off patch.length = true) :
    ((updateBytes bs off patch).drop q).take n = (bs.drop q).take n := by
  unfold disjointRange at hdisj
  simp only [Bool.or_eq_true, Nat.ble_eq] at hdisj
  rcases hdisj with hL | hR
  · exact updateBytes_slice_disjoint_left (by omega) hL
  · exact updateBytes_slice_disjoint_right hoff hR

private theorem updateBytes_getElem?_outside {bs patch : List (BitVec 8)} {off idx : Nat}
    (hoff : off + patch.length ≤ bs.length) (hout : idx < off ∨ off + patch.length ≤ idx) :
    (updateBytes bs off patch)[idx]? = bs[idx]? := by
  unfold updateBytes
  have htake : (bs.take off).length = off := by simp; omega
  have hpre : (bs.take off ++ patch).length = off + patch.length := by simp; omega
  rcases hout with hlt | hge
  · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt hlt]
  · rw [List.getElem?_append_right (by omega), hpre, List.getElem?_drop,
        show off + patch.length + (idx - (off + patch.length)) = idx by omega]

private theorem slice_eq_of_getElem? {bs₁ bs₂ : List (BitVec 8)} {off len : Nat}
    (hEq : ∀ j < len, bs₁[off + j]? = bs₂[off + j]?) :
    (bs₁.drop off).take len = (bs₂.drop off).take len := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < len
  · simp only [List.getElem?_take_of_lt hj, List.getElem?_drop]
    exact hEq j hj
  · simp [show ¬ (j < len) from hj]

private theorem slice_concat {bs a b : List (BitVec 8)} {off l1 l2 : Nat}
    (h1 : (bs.drop off).take l1 = a) (h2 : (bs.drop (off + l1)).take l2 = b) :
    (bs.drop off).take (l1 + l2) = a ++ b := by
  rw [← h1, ← h2]
  have htake : ∀ (xs : List (BitVec 8)) (m n : Nat),
      xs.take (m + n) = xs.take m ++ (xs.drop m).take n := by
    intro xs m n
    induction xs generalizing m with
    | nil => simp
    | cons x rest ih =>
        cases m with
        | zero => simp
        | succ m' => simp [Nat.succ_add, ih m']
  rw [htake (bs.drop off) l1 l2, List.drop_drop]

private theorem drop_take_subslice {bs : List (BitVec 8)} {o1 l1 o2 l2 : Nat}
    (h : o2 + l2 ≤ l1) :
    (((bs.drop o1).take l1).drop o2).take l2 = (bs.drop (o1 + o2)).take l2 := by
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]

/-- A recorded store `(off, w, sval)` into `alloca 0` (`stack`, buffer 0). -/
private structure WriteEntry where
  off : Nat
  w : MemW
  sval : SymVal

private def applyWritesRev (bases : Nat → BitVec 64) (bs : List (BitVec 8)) :
    List WriteEntry → List (BitVec 8)
  | [] => bs
  | e :: rest =>
      updateBytes (applyWritesRev bases bs rest) e.off (Val.encodeLE e.w (e.sval.eval bases))

private def wlogValid (len : Nat) (wlog : List WriteEntry) : Bool :=
  wlog.all fun e => Nat.ble (e.off + e.w.bytes) len

private def wlogDisjoint (off len : Nat) (wlog : List WriteEntry) : Bool :=
  wlog.all fun e => disjointRange off len e.off e.w.bytes

private def wlogLookup (off len : Nat) : List WriteEntry → Option (MemW × SymVal)
  | [] => none
  | e :: rest =>
      if Nat.beq e.off off && Nat.beq e.w.bytes len then some (e.w, e.sval)
      else if disjointRange off len e.off e.w.bytes then wlogLookup off len rest
      else none

private def inWrittenBool (off len : Nat) : Bool :=
  (Nat.ble 8 off && Nat.ble (off + len) 136) ||
  (Nat.ble 240 off && Nat.ble (off + len) 248) ||
  (Nat.ble 4560 off && Nat.ble (off + len) 6320) ||
  (Nat.ble 11984 off && Nat.ble (off + len) 18160) ||
  (Nat.ble 22528 off && Nat.ble (off + len) 22560) ||
  (Nat.ble 25744 off && Nat.ble (off + len) 25776)

private theorem inWrittenBool_imp {off len idx : Nat}
    (h : inWrittenBool off len = true) (hlo : off ≤ idx) (hhi : idx < off + len) :
    hashDeserWritten idx := by
  unfold inWrittenBool at h
  unfold hashDeserWritten
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  omega

private theorem applyWritesRev_length (bases : Nat → BitVec 64) (bs : List (BitVec 8))
    (wlog : List WriteEntry) (hVal : wlogValid bs.length wlog = true) :
    (applyWritesRev bases bs wlog).length = bs.length := by
  induction wlog with
  | nil => rfl
  | cons e rest ih =>
      simp only [wlogValid, List.all_cons, Bool.and_eq_true, Nat.ble_eq] at hVal
      have hRest := ih hVal.2
      dsimp only [applyWritesRev]
      rw [updateBytes_length (by rw [Val.encodeLE_length, hRest]; exact hVal.1), hRest]

private theorem applyWritesRev_disjoint (bases : Nat → BitVec 64) (bs : List (BitVec 8))
    (wlog : List WriteEntry) {off len : Nat}
    (hVal : wlogValid bs.length wlog = true)
    (hDisj : wlogDisjoint off len wlog = true) :
    ((applyWritesRev bases bs wlog).drop off).take len = (bs.drop off).take len := by
  induction wlog with
  | nil => rfl
  | cons e rest ih =>
      simp only [wlogValid, List.all_cons, Bool.and_eq_true, Nat.ble_eq] at hVal
      simp only [wlogDisjoint, List.all_cons, Bool.and_eq_true] at hDisj
      have hLen := applyWritesRev_length bases bs rest hVal.2
      dsimp only [applyWritesRev]
      rw [updateBytes_slice_disjoint (by rw [Val.encodeLE_length, hLen]; exact hVal.1)
            (by rw [Val.encodeLE_length]; exact hDisj.1)]
      exact ih hVal.2 hDisj.2

private theorem applyWritesRev_lookup (bases : Nat → BitVec 64) (bs : List (BitVec 8))
    (wlog : List WriteEntry) {off len : Nat} {w : MemW} {sv : SymVal}
    (hVal : wlogValid bs.length wlog = true)
    (hLk : wlogLookup off len wlog = some (w, sv)) :
    ((applyWritesRev bases bs wlog).drop off).take len = Val.encodeLE w (sv.eval bases) := by
  induction wlog with
  | nil => cases hLk
  | cons e rest ih =>
      simp only [wlogValid, List.all_cons, Bool.and_eq_true, Nat.ble_eq] at hVal
      have hLen := applyWritesRev_length bases bs rest hVal.2
      dsimp only [wlogLookup] at hLk
      split at hLk
      · rename_i hHit
        simp only [Bool.and_eq_true, Nat.beq_eq] at hHit
        cases hLk
        dsimp only [applyWritesRev]
        rw [← hHit.1, ← hHit.2]
        exact updateBytes_slice_eq (Val.encodeLE_length _ _) (by rw [hLen]; exact hVal.1)
      · split at hLk
        · rename_i hDisj
          dsimp only [applyWritesRev]
          rw [updateBytes_slice_disjoint (by rw [Val.encodeLE_length, hLen]; exact hVal.1)
                (by rw [Val.encodeLE_length]; exact hDisj)]
          exact ih hVal.2 hLk
        · cases hLk

private theorem applyWritesRev_preserved (bases : Nat → BitVec 64) (bs : List (BitVec 8))
    (wlog : List WriteEntry)
    (hVal : wlogValid bs.length wlog = true)
    (hAll : wlog.all (fun e => inWrittenBool e.off e.w.bytes) = true) :
    ∀ idx < bs.length, ¬ hashDeserWritten idx →
      (applyWritesRev bases bs wlog)[idx]? = bs[idx]? := by
  induction wlog with
  | nil => intro _ _ _; rfl
  | cons e rest ih =>
      simp only [wlogValid, List.all_cons, Bool.and_eq_true, Nat.ble_eq] at hVal
      simp only [List.all_cons, Bool.and_eq_true] at hAll
      intro idx hIdx hNW
      have hLen := applyWritesRev_length bases bs rest hVal.2
      have hOut : idx < e.off ∨ e.off + e.w.bytes ≤ idx := by
        by_contra hIn
        have ⟨h1, h2⟩ : e.off ≤ idx ∧ idx < e.off + e.w.bytes := by omega
        exact hNW (inWrittenBool_imp hAll.1 h1 h2)
      dsimp only [applyWritesRev]
      rw [updateBytes_getElem?_outside (by rw [Val.encodeLE_length, hLen]; exact hVal.1)
            (by rw [Val.encodeLE_length]; exact hOut)]
      exact ih hVal.2 hAll.2 idx hIdx hNW

private theorem applyWritesRev_preserved_outside (bases : Nat → BitVec 64) (bs : List (BitVec 8))
    (wlog : List WriteEntry) {lo hi : Nat}
    (hVal : wlogValid bs.length wlog = true)
    (hAll : wlog.all (fun e => Nat.ble lo e.off && Nat.ble (e.off + e.w.bytes) hi) = true) :
    ∀ idx < bs.length, (idx < lo ∨ hi ≤ idx) →
      (applyWritesRev bases bs wlog)[idx]? = bs[idx]? := by
  induction wlog with
  | nil => intro _ _ _; rfl
  | cons e rest ih =>
      simp only [wlogValid, List.all_cons, Bool.and_eq_true, Nat.ble_eq] at hVal
      simp only [List.all_cons, Bool.and_eq_true, Nat.ble_eq] at hAll
      intro idx hIdx hOut
      have hLen := applyWritesRev_length bases bs rest hVal.2
      dsimp only [applyWritesRev]
      rw [updateBytes_getElem?_outside (by rw [Val.encodeLE_length, hLen]; exact hVal.1)
            (by rw [Val.encodeLE_length]; omega)]
      exact ih hVal.2 hAll.2 idx hIdx hOut

private def evalLogVals (p : CorePureOp) : List SymVal → Option SymVal
  | [] => some (.val (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 p []))
  | [.val v0] => some (.val (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 p [v0]))
  | [.val v0, .val v1] => some (.val (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 p [v0, v1]))
  | _ => none

/-- Lightweight pointer-aware pure op evaluator for `b76..b84` (fast-paths const/zext/trunc/ptr ops). -/
private def stepLogPure (p : CorePureOp) (sargs : List SymVal) : Option SymVal :=
  match p with
  | .const w c => match sargs with | [] => some (.val (.int w c)) | _ => none
  | .const128 c => match sargs with | [] => some (.val (.v128 c)) | _ => none
  | .zext .w8 .w64 => match sargs with | [.val (.int .w8 v)] => some (.val (.int .w64 (v.zeroExtend 64))) | _ => none
  | .zext .w32 .w64 => match sargs with | [.val (.int .w32 v)] => some (.val (.int .w64 (v.zeroExtend 64))) | _ => none
  | .trunc .w64 .w32 => match sargs with | [.val (.int .w64 v)] => some (.val (.int .w32 (v.truncate 32))) | _ => none
  | .trunc .w64 .w8 => match sargs with | [.val (.int .w64 v)] => some (.val (.int .w8 (v.truncate 8))) | _ => none
  | .allocaAddr slot off =>
      if slot == 0 then
        match off with
        | .ofNat n => some (.ptr 0 n)
        | .negSucc _ => none
      else none
  | .bin .add .w64 =>
      match sargs with
      | [.ptr i off, .val (.int .w64 k)] | [.val (.int .w64 k), .ptr i off] =>
          if Nat.ble 0x8000000000000000 k.toNat then
            let neg := 0x10000000000000000 - k.toNat
            if Nat.ble neg off then some (.ptr i (off - neg)) else some (.ptr i (off + k.toNat))
          else some (.ptr i (off + k.toNat))
      | [.val (.int .w64 a), .val (.int .w64 b)] => some (.val (.int .w64 (a + b)))
      | _ => evalLogVals p sargs
  | .bin .sub .w64 =>
      match sargs with
      | [.ptr i off, .val (.int .w64 k)] =>
          if Nat.ble k.toNat off then some (.ptr i (off - k.toNat)) else none
      | [.val (.int .w64 a), .val (.int .w64 b)] => some (.val (.int .w64 (a - b)))
      | _ => evalLogVals p sargs
  | .bin .or .w64 =>
      match sargs with
      | [.val (.int .w64 0#64), .ptr i off] | [.ptr i off, .val (.int .w64 0#64)] =>
          some (.ptr i off)
      | [.val (.int .w64 a), .val (.int .w64 b)] => some (.val (.int .w64 (a ||| b)))
      | _ => evalLogVals p sargs
  | .symAddr _ _ | .tlsBase => none
  | _ => evalLogVals p sargs

private theorem evalCorePureOp_indep (symA : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (p : CorePureOp) (vals : List Val)
    (hNoSym : ∀ s a, p ≠ .symAddr s a)
    (hNoAlloca : ∀ s o, p ≠ .allocaAddr s o)
    (hNoTls : p ≠ .tlsBase) :
    evalCorePureOp symA ab tls p vals = evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 p vals := by
  cases p with
  | symAddr s a => exact absurd rfl (hNoSym s a)
  | allocaAddr s o => exact absurd rfl (hNoAlloca s o)
  | tlsBase => exact absurd rfl hNoTls
  | _ => rfl

private theorem SymVal.eval_ptr' (bases : Nat → BitVec 64) (i off : Nat) :
    (SymVal.ptr i off).eval bases = .int .w64 (bases i + BitVec.ofNat 64 off) := by
  cases off with | zero => simp [SymVal.eval] | succ _ => rfl

private theorem evalLogVals_sound (symA : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (bases : Nat → BitVec 64) (p : CorePureOp) (sargs : List SymVal) (res : SymVal)
    (h1 : ∀ s a, p ≠ .symAddr s a) (h2 : ∀ s o, p ≠ .allocaAddr s o) (h3 : p ≠ .tlsBase)
    (hm : evalLogVals p sargs = some res) :
    evalCorePureOp symA ab tls p (sargs.map (SymVal.eval bases)) = res.eval bases := by
  rcases sargs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · cases hm; exact evalCorePureOp_indep symA ab tls p [] h1 h2 h3
  · cases a <;> cases hm; exact evalCorePureOp_indep symA ab tls p _ h1 h2 h3
  · cases a <;> cases b <;> cases hm; exact evalCorePureOp_indep symA ab tls p _ h1 h2 h3
  · simp [evalLogVals] at hm

private theorem bv64_add_sub_toNat (base : BitVec 64) (off : Nat) (h : off < 2 ^ 64) :
    (base + BitVec.ofNat 64 off - base).toNat = off := by
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hb := base.isLt
  omega

private theorem bv64_add2_sub_toNat (base : BitVec 64) (o1 o2 : Nat) (h : o1 + o2 < 2 ^ 64) :
    (base + BitVec.ofNat 64 o1 + BitVec.ofNat 64 o2 - base).toNat = o1 + o2 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hb := base.isLt
  omega

private theorem stepLogPure_sound (symA : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (bases : Nat → BitVec 64) (hB0 : bases 0 = ab 0)
    (p : CorePureOp) (sargs : List SymVal) (res : SymVal)
    (h : stepLogPure p sargs = some res) :
    evalCorePureOp symA ab tls p (sargs.map (SymVal.eval bases)) = res.eval bases := by
  have hAddPtr : ∀ (i off : Nat) (k : BitVec 64),
      (if Nat.ble 0x8000000000000000 k.toNat then
         let neg := 0x10000000000000000 - k.toNat
         if Nat.ble neg off then some (SymVal.ptr i (off - neg)) else some (SymVal.ptr i (off + k.toNat))
       else some (SymVal.ptr i (off + k.toNat))) = some res →
      .int .w64 ((bases i + BitVec.ofNat 64 off) + k) = res.eval bases := by
    intro i off k hm
    split at hm
    · dsimp only at hm
      split at hm
      · cases hm; rw [SymVal.eval_ptr']; congr 1
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        rename_i h1 h2; simp only [Nat.ble_eq] at h1 h2
        have hb := (bases i).isLt; have hk := k.isLt; omega
      · cases hm; rw [SymVal.eval_ptr']; congr 1
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        have hb := (bases i).isLt; have hk := k.isLt; omega
    · cases hm; rw [SymVal.eval_ptr']; congr 1
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hb := (bases i).isLt; have hk := k.isLt; omega
  cases p with
  | const w c =>
      rcases sargs with _ | _ <;> simp only [stepLogPure] at h
      · cases h; rfl
      · cases h
  | const128 c =>
      rcases sargs with _ | _ <;> simp only [stepLogPure] at h
      · cases h; rfl
      · cases h
  | zext w1 w2 =>
      cases w1 <;> cases w2
      all_goals
        first
        | (simp only [stepLogPure] at h; exact evalLogVals_sound symA ab tls bases _ _ res (by simp) (by simp) (by simp) h)
        | (rcases sargs with _ | ⟨a, _ | _⟩
           · simp only [stepLogPure] at h; cases h
           · cases a with
             | val v => cases v with
               | int vw x => cases vw <;> simp only [stepLogPure] at h <;> first | (cases h; done) | (cases h; rfl)
               | _ => simp only [stepLogPure] at h; cases h
             | _ => simp only [stepLogPure] at h; cases h
           · simp only [stepLogPure] at h; cases h)
  | trunc w1 w2 =>
      cases w1 <;> cases w2
      all_goals
        first
        | (simp only [stepLogPure] at h; exact evalLogVals_sound symA ab tls bases _ _ res (by simp) (by simp) (by simp) h)
        | (rcases sargs with _ | ⟨a, _ | _⟩
           · simp only [stepLogPure] at h; cases h
           · cases a with
             | val v => cases v with
               | int vw x => cases vw <;> simp only [stepLogPure] at h <;> first | (cases h; done) | (cases h; rfl)
               | _ => simp only [stepLogPure] at h; cases h
             | _ => simp only [stepLogPure] at h; cases h
           · simp only [stepLogPure] at h; cases h)
  | allocaAddr slot off =>
      simp only [stepLogPure] at h
      split at h
      · rename_i hS; simp only [beq_iff_eq] at hS; subst hS
        cases off with
        | ofNat n =>
            cases h; rw [SymVal.eval_ptr', hB0]
            simp only [evalCorePureOp]; rfl
        | negSucc _ => cases h
      · cases h
  | symAddr _ _ => simp [stepLogPure] at h
  | tlsBase => simp [stepLogPure] at h
  | bin op w =>
      cases op with
      | add =>
          cases w with
          | w64 =>
              rcases sargs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
              · simp only [stepLogPure] at h
                exact evalLogVals_sound symA ab tls bases _ _ res (by simp) (by simp) (by simp) h
              · simp only [stepLogPure] at h
                exact evalLogVals_sound symA ab tls bases _ _ res (by simp) (by simp) (by simp) h
              · cases a with
                | ptr i off =>
                    cases b with
                    | val v =>
                        cases v with
                        | int vw k =>
                            cases vw with
                            | w64 =>
                                simp only [stepLogPure] at h
                                rw [List.map_cons, List.map_cons, List.map_nil, SymVal.eval_ptr']
                                simpa only [SymVal.eval, evalCorePureOp, evalBinOp, argAt,
                                  List.getD_cons_zero, List.getD_cons_succ, Val.asInt, dite_true]
                                  using hAddPtr i off k h
                            | _ => simp only [stepLogPure, evalLogVals] at h; cases h
                        | _ => simp only [stepLogPure, evalLogVals] at h; cases h
                    | _ => simp only [stepLogPure, evalLogVals] at h; cases h
                | val v =>
                    cases b with
                    | ptr i off =>
                        cases v with
                        | int vw k =>
                            cases vw with
                            | w64 =>
                                simp only [stepLogPure] at h
                                rw [List.map_cons, List.map_cons, List.map_nil, SymVal.eval_ptr']
                                simp only [SymVal.eval, evalCorePureOp, evalBinOp, argAt,
                                  List.getD_cons_zero, List.getD_cons_succ, Val.asInt, dite_true]
                                rw [BitVec.add_comm]; exact hAddPtr i off k h
                            | _ => simp only [stepLogPure, evalLogVals] at h; cases h
                        | _ => simp only [stepLogPure, evalLogVals] at h; cases h
                    | val v2 =>
                        cases v with
                        | int vw1 a1 =>
                            cases vw1 with
                            | w64 =>
                                cases v2 with
                                | int vw2 b1 =>
                                    cases vw2 with
                                    | w64 => simp only [stepLogPure] at h; cases h; rfl
                                    | _ => simp only [stepLogPure] at h; exact evalLogVals_sound symA ab tls bases _ _ res (by simp) (by simp) (by simp) h
                                | _ => simp only [stepLogPure] at h; exact evalLogVals_sound symA ab tls bases _ _ res (by simp) (by simp) (by simp) h
                            | _ => simp only [stepLogPure] at h; exact evalLogVals_sound symA ab tls bases _ _ res (by simp) (by simp) (by simp) h
                        | _ => simp only [stepLogPure] at h; exact evalLogVals_sound symA ab tls bases _ _ res (by simp) (by simp) (by simp) h
                    | _ => simp only [stepLogPure, evalLogVals] at h; cases h
                | _ => simp only [stepLogPure, evalLogVals] at h; cases h
              · simp only [stepLogPure] at h
                exact evalLogVals_sound symA ab tls bases _ _ res (by simp) (by simp) (by simp) h
          | _ => simp only [stepLogPure] at h; exact evalLogVals_sound symA ab tls bases _ _ res (by simp) (by simp) (by simp) h
      | sub =>
          cases w with
          | w64 =>
              rcases sargs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
              · simp only [stepLogPure] at h
                exact evalLogVals_sound symA ab tls bases _ _ res (by simp) (by simp) (by simp) h
              · simp only [stepLogPure] at h
                exact evalLogVals_sound symA ab tls bases _ _ res (by simp) (by simp) (by simp) h
              · cases a with
                | ptr i off =>
                    cases b with
                    | val v =>
                        cases v with
                        | int vw k =>
                            cases vw with
                            | w64 =>
                                simp only [stepLogPure] at h
                                split at h
                                · rename_i hle; simp only [Nat.ble_eq] at hle
                                  cases h
                                  rw [List.map_cons, List.map_cons, List.map_nil, SymVal.eval_ptr', SymVal.eval_ptr']
                                  simp only [SymVal.eval, evalCorePureOp, evalBinOp, argAt,
                                    List.getD_cons_zero, List.getD_cons_succ, Val.asInt, dite_true]; congr 1
                                  apply BitVec.eq_of_toNat_eq
                                  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, W.bits]
                                  have h1 : off = (off - k.toNat) + k.toNat := by omega
                                  have hb : (bases i).toNat < 2 ^ 64 := (bases i).isLt
                                  have hk : k.toNat < 2 ^ 64 := k.isLt
                                  conv_lhs => rw [h1]
                                  omega
                                · cases h
                            | _ => simp only [stepLogPure, evalLogVals] at h; cases h
                        | _ => simp only [stepLogPure, evalLogVals] at h; cases h
                    | _ => simp only [stepLogPure, evalLogVals] at h; cases h
                | val v =>
                    cases b with
                    | val v2 =>
                        cases v with
                        | int vw1 a1 =>
                            cases vw1 with
                            | w64 =>
                                cases v2 with
                                | int vw2 b1 =>
                                    cases vw2 with
                                    | w64 => simp only [stepLogPure] at h; cases h; rfl
                                    | _ => simp only [stepLogPure] at h; exact evalLogVals_sound symA ab tls bases _ _ res (by simp) (by simp) (by simp) h
                                | _ => simp only [stepLogPure] at h; exact evalLogVals_sound symA ab tls bases _ _ res (by simp) (by simp) (by simp) h
                            | _ => simp only [stepLogPure] at h; exact evalLogVals_sound symA ab tls bases _ _ res (by simp) (by simp) (by simp) h
                        | _ => simp only [stepLogPure] at h; exact evalLogVals_sound symA ab tls bases _ _ res (by simp) (by simp) (by simp) h
                    | _ => simp only [stepLogPure, evalLogVals] at h; cases h
                | _ => simp only [stepLogPure, evalLogVals] at h; cases h
              · simp only [stepLogPure] at h
                exact evalLogVals_sound symA ab tls bases _ _ res (by simp) (by simp) (by simp) h
          | _ => simp only [stepLogPure] at h; exact evalLogVals_sound symA ab tls bases _ _ res (by simp) (by simp) (by simp) h
      | or =>
          cases w with
          | w64 =>
              rcases sargs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
              · simp only [stepLogPure] at h
                exact evalLogVals_sound symA ab tls bases _ _ res (by simp) (by simp) (by simp) h
              · simp only [stepLogPure] at h
                exact evalLogVals_sound symA ab tls bases _ _ res (by simp) (by simp) (by simp) h
              · cases a with
                | ptr i off =>
                    cases b with
                    | val v =>
                        cases v with
                        | int vw k =>
                            cases vw with
                            | w64 =>
                                by_cases hk : k = 0#64
                                · subst hk; simp only [stepLogPure] at h; cases h
                                  rw [List.map_cons, List.map_cons, List.map_nil, SymVal.eval_ptr']
                                  simp only [SymVal.eval, evalCorePureOp, evalBinOp, argAt,
                                    List.getD_cons_zero, List.getD_cons_succ, Val.asInt, dite_true,
                                    BitVec.or_zero]
                                · simp only [stepLogPure] at h
                                  split at h
                                  · rename_i h0; simp at h0
                                  · rename_i h0; simp at h0; exact absurd h0.2 hk
                                  · rename_i h0; simp at h0
                                  · simp only [evalLogVals] at h; cases h
                            | _ => simp only [stepLogPure, evalLogVals] at h; cases h
                        | _ => simp only [stepLogPure, evalLogVals] at h; cases h
                    | _ => simp only [stepLogPure, evalLogVals] at h; cases h
                | val v =>
                    cases b with
                    | ptr i off =>
                        cases v with
                        | int vw k =>
                            cases vw with
                            | w64 =>
                                by_cases hk : k = 0#64
                                · subst hk; simp only [stepLogPure] at h; cases h
                                  rw [List.map_cons, List.map_cons, List.map_nil, SymVal.eval_ptr']
                                  simp only [SymVal.eval, evalCorePureOp, evalBinOp, argAt,
                                    List.getD_cons_zero, List.getD_cons_succ, Val.asInt, dite_true,
                                    BitVec.zero_or]
                                · simp only [stepLogPure] at h
                                  split at h
                                  · rename_i h0; simp at h0; exact absurd h0.1 hk
                                  · rename_i h0; simp at h0
                                  · rename_i h0; simp at h0
                                  · simp only [evalLogVals] at h; cases h
                            | _ => simp only [stepLogPure, evalLogVals] at h; cases h
                        | _ => simp only [stepLogPure, evalLogVals] at h; cases h
                    | val v2 =>
                        cases v with
                        | int vw1 a1 =>
                            cases vw1 with
                            | w64 =>
                                cases v2 with
                                | int vw2 b1 =>
                                    cases vw2 with
                                    | w64 => simp only [stepLogPure] at h; cases h; rfl
                                    | _ => simp only [stepLogPure] at h; exact evalLogVals_sound symA ab tls bases _ _ res (by simp) (by simp) (by simp) h
                                | _ => simp only [stepLogPure] at h; exact evalLogVals_sound symA ab tls bases _ _ res (by simp) (by simp) (by simp) h
                            | _ => simp only [stepLogPure] at h; exact evalLogVals_sound symA ab tls bases _ _ res (by simp) (by simp) (by simp) h
                        | _ => simp only [stepLogPure] at h; exact evalLogVals_sound symA ab tls bases _ _ res (by simp) (by simp) (by simp) h
                    | _ => simp only [stepLogPure, evalLogVals] at h; cases h
                | _ => simp only [stepLogPure, evalLogVals] at h; cases h
              · simp only [stepLogPure] at h
                exact evalLogVals_sound symA ab tls bases _ _ res (by simp) (by simp) (by simp) h
          | _ => simp only [stepLogPure] at h; exact evalLogVals_sound symA ab tls bases _ _ res (by simp) (by simp) (by simp) h
      | _ => simp only [stepLogPure] at h; exact evalLogVals_sound symA ab tls bases _ _ res (by simp) (by simp) (by simp) h
  | _ => simp only [stepLogPure] at h; exact evalLogVals_sound symA ab tls bases _ _ res (by simp) (by simp) (by simp) h

/-- Single-op symbolic write-log stepper for call-free segments of `b76..b84`. -/
private def stepLogOp (rd : Nat → MemW → Nat → Option SymVal)
    (op : Op) (senv : List SymVal) (wlog : List WriteEntry) :
    Option (List SymVal × List WriteEntry) :=
  match op with
  | .pure p argVars =>
      (stepLogPure p (argVars.map (symEnvGet senv))).map fun sv => (sv :: senv, wlog)
  | .isaRaw id argVars =>
      (extractVals (argVars.map (symEnvGet senv))).bind fun vals =>
        (evalMlKemRaw id vals).map fun outs => (outs.reverse.map .val ++ senv, wlog)
  | .load w addrVar =>
      match symEnvGet senv addrVar with
      | .ptr 0 off =>
          if wlogDisjoint off w.bytes wlog then
            (rd 0 w off).map fun sv => (sv :: senv, wlog)
          else none
      | .ptr 1 off =>
          (rd 1 w off).map fun sv => (sv :: senv, wlog)
      | _ => none
  | .store w addrVar valVar =>
      match symEnvGet senv addrVar with
      | .ptr 0 off =>
          if Nat.ble (off + w.bytes) 25792 then
            some (senv, { off := off, w := w, sval := symEnvGet senv valVar } :: wlog)
          else none
      | _ => none
  | _ => none

private def stepLogOps (rd : Nat → MemW → Nat → Option SymVal) :
    List Op → List SymVal → List WriteEntry → Option (List SymVal × List WriteEntry)
  | [], senv, wlog => some (senv, wlog)
  | op :: rest, senv, wlog =>
      (stepLogOp rd op senv wlog).bind fun (senv', wlog') => stepLogOps rd rest senv' wlog'

private def strictWlog {β : Type} (wlog : List WriteEntry) (k : List WriteEntry → β) : β :=
  match wlog with
  | [] => k []
  | ⟨off, w, sv⟩ :: rest =>
      match sv with
      | .val v => k (⟨off, w, .val v⟩ :: rest)
      | .ptr i o => k (⟨off, w, .ptr i o⟩ :: rest)
      | .ptrPage i o => k (⟨off, w, .ptrPage i o⟩ :: rest)
      | .ptrPageOff i o => k (⟨off, w, .ptrPageOff i o⟩ :: rest)

private theorem strictWlog_eq {β : Type} (wlog : List WriteEntry) (k : List WriteEntry → β) :
    strictWlog wlog k = k wlog := by
  cases wlog with
  | nil => rfl
  | cons e rest => cases e with | mk off w sv => cases sv <;> rfl

private def stepLogOpsFast (rd : Nat → MemW → Nat → Option SymVal) :
    List Op → List SymVal → List WriteEntry → Option (List SymVal × List WriteEntry)
  | [], senv, wlog => some (senv, wlog)
  | op :: rest, senv, wlog =>
      match stepLogOp rd op senv wlog with
      | none => none
      | some (senv', wlog') =>
          strictHead senv' fun senv'' =>
            strictWlog wlog' fun wlog'' =>
              stepLogOpsFast rd rest senv'' wlog''

private theorem strictHead_eq' {β : Type} (senv : List SymVal) (k : List SymVal → β) :
    strictHead senv k = k senv := by
  cases senv with | nil => rfl | cons sv _ => cases sv <;> rfl

private theorem stepLogOpsFast_eq (rd : Nat → MemW → Nat → Option SymVal)
    (ops : List Op) (senv : List SymVal) (wlog : List WriteEntry) :
    stepLogOpsFast rd ops senv wlog = stepLogOps rd ops senv wlog := by
  induction ops generalizing senv wlog with
  | nil => rfl
  | cons op rest ih =>
      dsimp only [stepLogOpsFast, stepLogOps]
      cases h : stepLogOp rd op senv wlog with
      | none => rfl
      | some p => simp only [Option.bind, strictHead_eq', strictWlog_eq]; exact ih p.1 p.2

private theorem envGet_map_eval (bases : Nat → BitVec 64) (senv : List SymVal) (v : VarId) :
    envGet (senv.map (SymVal.eval bases)) v = (symEnvGet senv v).eval bases := by
  simp only [envGet, symEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases senv[v]? <;> rfl

private theorem envGetList_map_eval (bases : Nat → BitVec 64) (senv : List SymVal)
    (vs : List VarId) :
    envGetList (senv.map (SymVal.eval bases)) vs =
      (vs.map (symEnvGet senv)).map (SymVal.eval bases) := by
  induction vs with
  | nil => rfl
  | cons v rest ih => simp only [envGetList, List.map_cons, envGet_map_eval, ih]

private theorem stepLogOp_valid (rd : Nat → MemW → Nat → Option SymVal)
    {op : Op} {senv senv' : List SymVal} {wlog wlog' : List WriteEntry}
    (hVal : wlogValid 25792 wlog = true)
    (hStep : stepLogOp rd op senv wlog = some (senv', wlog')) :
    wlogValid 25792 wlog' = true := by
  cases op with
  | pure p vs =>
      dsimp only [stepLogOp] at hStep
      cases h : stepLogPure p (vs.map (symEnvGet senv)) <;> rw [h] at hStep <;> cases hStep
      exact hVal
  | isaRaw id vs =>
      dsimp only [stepLogOp] at hStep
      cases h1 : extractVals (vs.map (symEnvGet senv)) with
      | none => simp [h1] at hStep
      | some vals =>
          simp only [h1, Option.bind_some] at hStep
          cases h2 : evalMlKemRaw id vals <;> rw [h2] at hStep <;> cases hStep
          exact hVal
  | load w v =>
      cases hA : symEnvGet senv v with
      | ptr bi off =>
          cases bi with
          | zero =>
              simp only [stepLogOp, hA] at hStep
              split at hStep
              · cases hR : rd 0 w off <;> rw [hR] at hStep <;> cases hStep; exact hVal
              · cases hStep
          | succ bi =>
              cases bi with
              | zero =>
                  simp only [stepLogOp, hA] at hStep
                  cases hR : rd 1 w off <;> rw [hR] at hStep <;> cases hStep; exact hVal
              | succ _ => simp only [stepLogOp, hA] at hStep; cases hStep
      | _ => simp only [stepLogOp, hA] at hStep; cases hStep
  | store w av vv =>
      cases hA : symEnvGet senv av with
      | ptr bi off =>
          cases bi with
          | zero =>
              simp only [stepLogOp, hA] at hStep
              split at hStep
              · rename_i hB; cases hStep
                simp only [wlogValid, List.all_cons, Bool.and_eq_true]
                exact ⟨hB, hVal⟩
              · cases hStep
          | succ _ => simp only [stepLogOp, hA] at hStep; cases hStep
      | _ => simp only [stepLogOp, hA] at hStep; cases hStep
  | _ => cases hStep

private theorem stepLogOps_valid (rd : Nat → MemW → Nat → Option SymVal)
    (ops : List Op) {senv senv' : List SymVal} {wlog wlog' : List WriteEntry}
    (hVal : wlogValid 25792 wlog = true)
    (hStep : stepLogOps rd ops senv wlog = some (senv', wlog')) :
    wlogValid 25792 wlog' = true := by
  induction ops generalizing senv wlog with
  | nil => cases hStep; exact hVal
  | cons op rest ih =>
      simp only [stepLogOps, Option.bind_eq_some_iff] at hStep
      rcases hStep with ⟨⟨e1, w1⟩, h1, h2⟩
      exact ih (stepLogOp_valid rd hVal h1) h2

private theorem extractVals_eval_eq (bases : Nat → BitVec 64) (xs : List SymVal) (vals : List Val)
    (h : extractVals xs = some vals) :
    xs.map (SymVal.eval bases) = vals := by
  induction xs generalizing vals with
  | nil => cases h; rfl
  | cons x rest ih =>
      cases x <;> simp [extractVals] at h
      rcases h with ⟨vs, hRest, rfl⟩
      simp [SymVal.eval, ih vs hRest]

/-- Core `BufFuncMReaches` soundness theorem for `stepLogOpsFast` over
    `m = [.init (ab 0) .full stack0, .init dkBase dqDk dkBs]`, supporting an optional byte offset
    `dkOff` on buffer 1 (`bases 1 = dkBase + BitVec.ofNat 64 dkOff`). -/
private theorem bufFuncMReaches_of_stepLogOpsFast {α : Type}
    {symA : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {bases : Nat → BitVec 64} {dkBase : BitVec 64} {dqDk : Dfrac} {dkOff : Nat}
    {stack0 dkBs : List (BitVec 8)}
    {rd : Nat → MemW → Nat → Option SymVal}
    {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List SymVal} {wlog wlog' : List WriteEntry}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    {Q : α → BufMem → Prop}
    (hB0 : bases 0 = ab 0)
    (hB1 : bases 1 = dkBase + BitVec.ofNat 64 dkOff)
    (hLen0 : stack0.length = 25792)
    (hDkBnd : dkBs.length ≤ 2 ^ 64)
    (hVal0 : wlogValid 25792 wlog = true)
    (hRd0 : ∀ w off sv, rd 0 w off = some sv →
      off + w.bytes ≤ 25792 ∧ Val.decodeLE w ((stack0.drop off).take w.bytes) = sv.eval bases)
    (hRd1 : ∀ w off sv, rd 1 w off = some sv →
      dkOff + off + w.bytes ≤ dkBs.length ∧
      Val.decodeLE w ((dkBs.drop (dkOff + off)).take w.bytes) = sv.eval bases)
    (hStep : stepLogOpsFast rd ops senv wlog = some (senv', wlog'))
    (hCont : BufFuncMReaches
      [.init (ab 0) .full (applyWritesRev bases stack0 wlog'), .init dkBase dqDk dkBs]
      (evalPromotedOps symA ab tls rest (senv'.map (SymVal.eval bases)) regs k) Q arm64BufRawSem) :
    BufFuncMReaches
      [.init (ab 0) .full (applyWritesRev bases stack0 wlog), .init dkBase dqDk dkBs]
      (evalPromotedOps symA ab tls (ops.map .orig ++ rest) (senv.map (SymVal.eval bases)) regs k)
      Q arm64BufRawSem := by
  rw [stepLogOpsFast_eq] at hStep
  induction ops generalizing senv wlog with
  | nil => cases hStep; exact hCont
  | cons op tail ih =>
      simp only [stepLogOps, Option.bind_eq_some_iff] at hStep
      rcases hStep with ⟨⟨senv1, wlog1⟩, h1, hTail⟩
      have hVal1 := stepLogOp_valid rd hVal0 h1
      have hLenCur : (applyWritesRev bases stack0 wlog).length = 25792 := by
        have := applyWritesRev_length bases stack0 wlog (hLen0.symm ▸ hVal0); omega
      simp only [List.map_cons, List.cons_append]
      cases op with
      | pure p argVars =>
          dsimp only [stepLogOp] at h1
          cases hP : stepLogPure p (argVars.map (symEnvGet senv)) with
          | none => simp [hP] at h1
          | some sv =>
              simp only [hP, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
              rcases h1 with ⟨rfl, rfl⟩
              dsimp only [evalPromotedOps]
              rw [envGetList_map_eval, stepLogPure_sound symA ab tls bases hB0 p _ sv hP]
              exact ih hVal1 hTail
      | isaRaw id argVars =>
          dsimp only [stepLogOp] at h1
          cases hG : extractVals (argVars.map (symEnvGet senv)) with
          | none => simp [hG] at h1
          | some vals =>
              simp only [hG, Option.bind_some] at h1
              cases hR : evalMlKemRaw id vals with
              | none => simp [hR] at h1
              | some outs =>
                  simp only [hR, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
                  rcases h1 with ⟨rfl, rfl⟩
                  dsimp only [evalPromotedOps]
                  rw [envGetList_map_eval, extractVals_eval_eq bases _ vals hG]
                  have ⟨eff, timing, retTys, hTab, hDet⟩ := evalMlKemRaw_sound id vals outs hR
                  refine BufFuncMReaches.isaRaw_det (raw := arm64BufRawSem) hTab
                    (fun outs' ⟨c, hRel⟩ => hDet c outs' hRel) ?_
                  have hMap : (outs.reverse.map SymVal.val ++ senv).map (SymVal.eval bases) =
                      outs.reverse ++ senv.map (SymVal.eval bases) := by
                    simp [List.map_append, List.map_map, Function.comp_def, SymVal.eval]
                  rw [← hMap]
                  exact ih hVal1 hTail
      | load w addrVar =>
          cases hA : symEnvGet senv addrVar with
          | ptr bi off =>
              cases bi with
              | zero =>
                  simp only [stepLogOp, hA] at h1
                  split at h1
                  · rename_i hDisj
                    cases hR : rd 0 w off with
                    | none => simp [hR] at h1
                    | some sv =>
                        simp only [hR, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
                        rcases h1 with ⟨rfl, rfl⟩
                        have ⟨hOff, hDec⟩ := hRd0 w off sv hR
                        dsimp only [evalPromotedOps]
                        rw [envGet_map_eval, hA, SymVal.eval_ptr', hB0]
                        refine BufFuncMReaches.load_at (idx := 0) (v := sv.eval bases) rfl ?_ ?_
                        · dsimp only [BufCell.read]
                          rw [bv64_add_sub_toNat (ab 0) off (by omega), hLenCur,
                              ite_eq_left (by omega : 25792 ≤ 2 ^ 64 ∧ off + w.bytes ≤ 25792),
                              applyWritesRev_disjoint bases stack0 wlog (hLen0.symm ▸ hVal0) hDisj, hDec]
                        · exact ih hVal1 hTail
                  · cases h1
              | succ bi =>
                  cases bi with
                  | zero =>
                      simp only [stepLogOp, hA] at h1
                      cases hR : rd 1 w off with
                      | none => simp [hR] at h1
                      | some sv =>
                          simp only [hR, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
                          rcases h1 with ⟨rfl, rfl⟩
                          have ⟨hOff, hDec⟩ := hRd1 w off sv hR
                          have hWPos : 0 < w.bytes := by cases w <;> decide
                          dsimp only [evalPromotedOps]
                          rw [envGet_map_eval, hA, SymVal.eval_ptr', hB1]
                          refine BufFuncMReaches.load_at (idx := 1) (v := sv.eval bases) rfl ?_ ?_
                          · dsimp only [BufCell.read]
                            rw [bv64_add2_sub_toNat dkBase dkOff off (by omega),
                                ite_eq_left ⟨hDkBnd, hOff⟩, hDec]
                          · exact ih hVal1 hTail
                  | succ _ => simp only [stepLogOp, hA] at h1; cases h1
          | _ => simp only [stepLogOp, hA] at h1; cases h1
      | store w addrVar valVar =>
          cases hA : symEnvGet senv addrVar with
          | ptr bi off =>
              cases bi with
              | zero =>
                  simp only [stepLogOp, hA] at h1
                  split at h1
                  · rename_i hBnd; simp only [Nat.ble_eq] at hBnd
                    cases h1
                    dsimp only [evalPromotedOps]
                    rw [envGet_map_eval, envGet_map_eval, hA, SymVal.eval_ptr', hB0]
                    refine BufFuncMReaches.store_at (idx := 0)
                      (cs' := [.init (ab 0) .full
                        (applyWritesRev bases stack0 ({ off := off, w := w, sval := symEnvGet senv valVar } :: wlog))])
                      rfl ?_ ?_
                    · dsimp only [BufCell.write, applyWritesRev]
                      rw [bv64_add_sub_toNat (ab 0) off (by omega), hLenCur]
                      simp only [true_and, show 25792 ≤ 2 ^ 64 ∧ off + w.bytes ≤ 25792 by omega, ↓reduceIte]
                    · exact ih hVal1 hTail
                  · cases h1
              | succ _ => simp only [stepLogOp, hA] at h1; cases h1
          | _ => simp only [stepLogOp, hA] at h1; cases h1
      | _ => cases h1

/-- Lift `stepLogOpsFast` directly to `arm64WpFuncM` on `ptsTo (ab 0) .full stack ∗ ptsTo dkBase dqDk dkBs ∗ F`. -/
private theorem arm64WpFuncM_of_stepLogOpsFast {α : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {bases : Nat → BitVec 64} {dkBase : BitVec 64} {dqDk : Dfrac} {dkOff : Nat}
    {stack0 dkBs : List (BitVec 8)} {F : SepProp}
    {rd : Nat → MemW → Nat → Option SymVal}
    {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List SymVal} {wlog' : List WriteEntry}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    (hB0 : bases 0 = ab 0)
    (hB1 : bases 1 = dkBase + BitVec.ofNat 64 dkOff)
    (hLen0 : stack0.length = 25792)
    (hDkBnd : dkBs.length ≤ 2 ^ 64)
    (hRd0 : ∀ w off sv, rd 0 w off = some sv →
      off + w.bytes ≤ 25792 ∧ Val.decodeLE w ((stack0.drop off).take w.bytes) = sv.eval bases)
    (hRd1 : ∀ w off sv, rd 1 w off = some sv →
      dkOff + off + w.bytes ≤ dkBs.length ∧
      Val.decodeLE w ((dkBs.drop (dkOff + off)).take w.bytes) = sv.eval bases)
    (hStep : stepLogOpsFast rd ops senv [] = some (senv', wlog'))
    (hCont : (ptsTo (ab 0) .full (applyWritesRev bases stack0 wlog') ∗
              ptsTo dkBase dqDk dkBs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest
          (senv'.map (SymVal.eval bases)) regs k)) :
    (ptsTo (ab 0) .full stack0 ∗ ptsTo dkBase dqDk dkBs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest)
          (senv.map (SymVal.eval bases)) regs k) := by
  rw [evalPromotedOps_append_bind]
  dsimp only [arm64WpFuncM]
  have hBind := wpFuncM_bind arm64V4Arch envCtx cfg (fun o _ => onExit o) Q Qtail
    (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig)
      (senv.map (SymVal.eval bases)) regs (fun e r => .ret (e, r)))
    (fun p => evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest p.1 p.2 k)
  rw [hBind]
  have hReach : BufFuncMReaches
      [.init (ab 0) .full stack0, .init dkBase dqDk dkBs]
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig)
        (senv.map (SymVal.eval bases)) regs (fun e r => .ret (e, r)))
      (fun p m' => p = (senv'.map (SymVal.eval bases), regs) ∧
        m' = [.init (ab 0) .full (applyWritesRev bases stack0 wlog'), .init dkBase dqDk dkBs])
      arm64BufRawSem := by
    have h := bufFuncMReaches_of_stepLogOpsFast (symA := envCtx.symAddr) (tls := cfg.tlsBase)
      (rest := []) (wlog := [])
      (k := fun e r => .ret (e, r))
      (Q := fun p m' => p = (senv'.map (SymVal.eval bases), regs) ∧
        m' = [.init (ab 0) .full (applyWritesRev bases stack0 wlog'), .init dkBase dqDk dkBs])
      hB0 hB1 hLen0 hDkBnd rfl hRd0 hRd1 hStep
      (BufFuncMReaches.ret (a := (senv'.map (SymVal.eval bases), regs)) ⟨rfl, rfl⟩)
    simpa [List.append_nil, applyWritesRev] using h
  have hLift := wpFuncM_of_bufFuncMReaches (A := arm64V4Arch) envCtx cfg (fun o _ => onExit o)
    (F := F) (post := fun p => arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest p.1 p.2 k))
    (tailPost := Qtail) hReach (by
      intro ⟨e', r'⟩ m' ⟨hP, hM⟩
      cases hP; subst hM
      refine Entails.trans ?_ hCont
      change (ptsTo (ab 0) .full (applyWritesRev bases stack0 wlog') ∗ (ptsTo dkBase dqDk dkBs ∗ emp)) ∗ F ⊢ _
      sep_perm)
  refine Entails.trans ?_ hLift
  change _ ⊢ (ptsTo (ab 0) .full stack0 ∗ (ptsTo dkBase dqDk dkBs ∗ emp)) ∗ F
  sep_perm

/-- Split a single slice `[off, off + len)` out of `ptsTo base .full bs` and reassemble after
    updating it to `patch` (`patch.length = len`). -/
private theorem ptsTo_split_slice1 (base : BitVec 64) (bs : List (BitVec 8)) (off len : Nat)
    (h : off + len ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo base .full bs =
      ptsTo base .full (bs.take off) ∗
      ptsTo (base + BitVec.ofNat 64 off) .full ((bs.drop off).take len) ∗
      ptsTo (base + BitVec.ofNat 64 (off + len)) .full (bs.drop (off + len)) := by
  have hSplit : bs = bs.take off ++ (bs.drop off).take len ++ bs.drop (off + len) := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hl1 : (bs.take off).length = off := by simp; omega
  have hl2 : ((bs.drop off).take len).length = len := by simp; omega
  conv_lhs => rw [hSplit]
  rw [AtomSep.ptsTo_append (by simp; omega), AtomSep.ptsTo_append (by simp; omega),
      List.length_append, hl1, hl2, AtomSep.sepConj_assoc]

private theorem ptsTo_join_slice1 (base : BitVec 64) (bs patch : List (BitVec 8)) (off len : Nat)
    (h : off + len ≤ bs.length) (hp : patch.length = len) (hbnd : bs.length ≤ 2 ^ 64) :
    (ptsTo base .full (bs.take off) ∗
     ptsTo (base + BitVec.ofNat 64 off) .full patch ∗
     ptsTo (base + BitVec.ofNat 64 (off + len)) .full (bs.drop (off + len))) =
    ptsTo base .full (updateBytes bs off patch) := by
  unfold updateBytes
  have hl1 : (bs.take off).length = off := by simp; omega
  rw [hp, AtomSep.ptsTo_append (by simp [hp]; omega), AtomSep.ptsTo_append (by simp [hp]; omega),
      List.length_append, hl1, hp, AtomSep.sepConj_assoc]

/-- Split two disjoint ordered slices `[o1, o1+l1)` and `[o2, o2+l2)` out of `ptsTo base .full bs`. -/
private theorem ptsTo_split_slice2 (base : BitVec 64) (bs : List (BitVec 8))
    (o1 l1 o2 l2 : Nat) (h1 : o1 + l1 ≤ o2) (h2 : o2 + l2 ≤ bs.length)
    (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo base .full bs =
      ptsTo base .full (bs.take o1) ∗
      ptsTo (base + BitVec.ofNat 64 o1) .full ((bs.drop o1).take l1) ∗
      ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
      ptsTo (base + BitVec.ofNat 64 o2) .full ((bs.drop o2).take l2) ∗
      ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full (bs.drop (o2 + l2)) := by
  have hA := ptsTo_split_slice1 base bs o1 l1 (by omega) hbnd
  have hB := ptsTo_split_slice1 (base + BitVec.ofNat 64 (o1 + l1)) (bs.drop (o1 + l1))
    (o2 - (o1 + l1)) l2 (by simp; omega) (by simp; omega)
  have hAddr1 : base + BitVec.ofNat 64 (o1 + l1) + BitVec.ofNat 64 (o2 - (o1 + l1)) =
      base + BitVec.ofNat 64 o2 := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  have hAddr2 : base + BitVec.ofNat 64 (o1 + l1) + BitVec.ofNat 64 (o2 - (o1 + l1) + l2) =
      base + BitVec.ofNat 64 (o2 + l2) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  rw [hAddr1, hAddr2, List.drop_drop, List.drop_drop,
      show o1 + l1 + (o2 - (o1 + l1)) = o2 by omega,
      show o1 + l1 + (o2 - (o1 + l1) + l2) = o2 + l2 by omega] at hB
  rw [hA, hB]

/-- Split four disjoint ordered slices out of `ptsTo base .full bs` (for single-buffer Keccak calls
    where `msg`, `out0`, `out1`, `desc` all live in `alloca 0`). -/
private theorem ptsTo_split_slice4 (base : BitVec 64) (bs : List (BitVec 8))
    (o1 l1 o2 l2 o3 l3 o4 l4 : Nat)
    (h1 : o1 + l1 ≤ o2) (h2 : o2 + l2 ≤ o3) (h3 : o3 + l3 ≤ o4) (h4 : o4 + l4 ≤ bs.length)
    (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo base .full bs =
      ptsTo base .full (bs.take o1) ∗
      ptsTo (base + BitVec.ofNat 64 o1) .full ((bs.drop o1).take l1) ∗
      ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
      ptsTo (base + BitVec.ofNat 64 o2) .full ((bs.drop o2).take l2) ∗
      ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full ((bs.drop (o2 + l2)).take (o3 - (o2 + l2))) ∗
      ptsTo (base + BitVec.ofNat 64 o3) .full ((bs.drop o3).take l3) ∗
      ptsTo (base + BitVec.ofNat 64 (o3 + l3)) .full ((bs.drop (o3 + l3)).take (o4 - (o3 + l3))) ∗
      ptsTo (base + BitVec.ofNat 64 o4) .full ((bs.drop o4).take l4) ∗
      ptsTo (base + BitVec.ofNat 64 (o4 + l4)) .full (bs.drop (o4 + l4)) := by
  have h12 := ptsTo_split_slice2 base bs o1 l1 o2 l2 h1 (by omega) hbnd
  have h34 := ptsTo_split_slice2 (base + BitVec.ofNat 64 (o2 + l2)) (bs.drop (o2 + l2))
    (o3 - (o2 + l2)) l3 (o4 - (o2 + l2)) l4 (by omega) (by simp; omega) (by simp; omega)
  have hA3 : base + BitVec.ofNat 64 (o2 + l2) + BitVec.ofNat 64 (o3 - (o2 + l2)) =
      base + BitVec.ofNat 64 o3 := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  have hA3e : base + BitVec.ofNat 64 (o2 + l2) + BitVec.ofNat 64 (o3 - (o2 + l2) + l3) =
      base + BitVec.ofNat 64 (o3 + l3) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  have hA4 : base + BitVec.ofNat 64 (o2 + l2) + BitVec.ofNat 64 (o4 - (o2 + l2)) =
      base + BitVec.ofNat 64 o4 := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  have hA4e : base + BitVec.ofNat 64 (o2 + l2) + BitVec.ofNat 64 (o4 - (o2 + l2) + l4) =
      base + BitVec.ofNat 64 (o4 + l4) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  rw [hA3, hA3e, hA4, hA4e, List.drop_drop, List.drop_drop, List.drop_drop, List.drop_drop,
      show o2 + l2 + (o3 - (o2 + l2)) = o3 by omega,
      show o2 + l2 + (o3 - (o2 + l2) + l3) = o3 + l3 by omega,
      show o2 + l2 + (o4 - (o2 + l2)) = o4 by omega,
      show o2 + l2 + (o4 - (o2 + l2) + l4) = o4 + l4 by omega,
      show o4 - (o2 + l2) - (o3 - (o2 + l2) + l3) = o4 - (o3 + l3) by omega] at h34
  rw [h12, h34]

private theorem ptsTo_join_slice2_second (base : BitVec 64) (bs patch2 : List (BitVec 8))
    (o1 l1 o2 l2 : Nat) (h1 : o1 + l1 ≤ o2) (h2 : o2 + l2 ≤ bs.length)
    (hp2 : patch2.length = l2) (hbnd : bs.length ≤ 2 ^ 64) :
    (ptsTo base .full (bs.take o1) ∗
     ptsTo (base + BitVec.ofNat 64 o1) .full ((bs.drop o1).take l1) ∗
     ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
     ptsTo (base + BitVec.ofNat 64 o2) .full patch2 ∗
     ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full (bs.drop (o2 + l2))) =
    ptsTo base .full (updateBytes bs o2 patch2) := by
  have hLen := updateBytes_length (bs := bs) (off := o2) (patch := patch2) (by omega)
  have hSp := ptsTo_split_slice2 base (updateBytes bs o2 patch2) o1 l1 o2 l2 h1 (by omega) (by omega)
  rw [hSp]
  have hTake : (updateBytes bs o2 patch2).take o1 = bs.take o1 := by
    simpa [List.drop_zero] using updateBytes_slice_disjoint_left (bs := bs) (patch := patch2)
      (off := o2) (q := 0) (n := o1) (by omega) (by omega)
  have hDropEnd : (updateBytes bs o2 patch2).drop (o2 + l2) = bs.drop (o2 + l2) := by
    unfold updateBytes
    have hpre : (bs.take o2 ++ patch2).length = o2 + l2 := by simp [hp2]; omega
    rw [List.drop_append, hpre, List.drop_eq_nil_of_le (by omega), List.nil_append,
        Nat.sub_self, List.drop_zero, hp2]
  rw [hTake, hDropEnd,
      updateBytes_slice_disjoint_left (by omega) (by omega),
      updateBytes_slice_disjoint_left (by omega) (by omega),
      updateBytes_slice_eq hp2 h2]

private theorem ptsTo_join_slice2_first (base : BitVec 64) (bs patch1 : List (BitVec 8))
    (o1 l1 o2 l2 : Nat) (h1 : o1 + l1 ≤ o2) (h2 : o2 + l2 ≤ bs.length)
    (hp1 : patch1.length = l1) (hbnd : bs.length ≤ 2 ^ 64) :
    (ptsTo base .full (bs.take o1) ∗
     ptsTo (base + BitVec.ofNat 64 o1) .full patch1 ∗
     ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
     ptsTo (base + BitVec.ofNat 64 o2) .full ((bs.drop o2).take l2) ∗
     ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full (bs.drop (o2 + l2))) =
    ptsTo base .full (updateBytes bs o1 patch1) := by
  have hLen := updateBytes_length (bs := bs) (off := o1) (patch := patch1) (by omega)
  have hSp := ptsTo_split_slice2 base (updateBytes bs o1 patch1) o1 l1 o2 l2 h1 (by omega) (by omega)
  rw [hSp]
  have hTake : (updateBytes bs o1 patch1).take o1 = bs.take o1 := by
    simpa [List.drop_zero] using updateBytes_slice_disjoint_left (bs := bs) (patch := patch1)
      (off := o1) (q := 0) (n := o1) (by omega) (by omega)
  have hDropEnd : (updateBytes bs o1 patch1).drop (o2 + l2) = bs.drop (o2 + l2) := by
    unfold updateBytes
    have hpre : (bs.take o1 ++ patch1).length = o1 + l1 := by simp [hp1]; omega
    rw [List.drop_append, hpre, List.drop_eq_nil_of_le (by omega), List.nil_append,
        List.drop_drop, hp1, show o1 + l1 + (o2 + l2 - (o1 + l1)) = o2 + l2 by omega]
  rw [hTake, hDropEnd,
      updateBytes_slice_eq hp1 (by omega),
      updateBytes_slice_disjoint_right (by omega) (by omega),
      updateBytes_slice_disjoint_right (by omega) (by omega)]

private theorem ptsTo_join_slice4_23 (base : BitVec 64) (bs p2 p3 : List (BitVec 8))
    (o1 l1 o2 l2 o3 l3 o4 l4 : Nat)
    (h1 : o1 + l1 ≤ o2) (h2 : o2 + l2 ≤ o3) (h3 : o3 + l3 ≤ o4) (h4 : o4 + l4 ≤ bs.length)
    (hp2 : p2.length = l2) (hp3 : p3.length = l3) (hbnd : bs.length ≤ 2 ^ 64) :
    (ptsTo base .full (bs.take o1) ∗
     ptsTo (base + BitVec.ofNat 64 o1) .full ((bs.drop o1).take l1) ∗
     ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
     ptsTo (base + BitVec.ofNat 64 o2) .full p2 ∗
     ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full ((bs.drop (o2 + l2)).take (o3 - (o2 + l2))) ∗
     ptsTo (base + BitVec.ofNat 64 o3) .full p3 ∗
     ptsTo (base + BitVec.ofNat 64 (o3 + l3)) .full ((bs.drop (o3 + l3)).take (o4 - (o3 + l3))) ∗
     ptsTo (base + BitVec.ofNat 64 o4) .full ((bs.drop o4).take l4) ∗
     ptsTo (base + BitVec.ofNat 64 (o4 + l4)) .full (bs.drop (o4 + l4))) =
    ptsTo base .full (updateBytes (updateBytes bs o2 p2) o3 p3) := by
  set bs1 := updateBytes bs o2 p2
  have hLen1 : bs1.length = bs.length := updateBytes_length (by omega)
  have hLen2 : (updateBytes bs1 o3 p3).length = bs.length := by
    rw [updateBytes_length (by omega), hLen1]
  rw [ptsTo_split_slice4 base (updateBytes bs1 o3 p3) o1 l1 o2 l2 o3 l3 o4 l4 h1 h2 h3
        (by omega) (by omega)]
  have hT : (updateBytes bs1 o3 p3).take o1 = bs.take o1 := by
    simpa [List.drop_zero, bs1] using
      (updateBytes_slice_disjoint_left (bs := bs1) (patch := p3) (off := o3) (q := 0) (n := o1)
        (by omega) (by omega)).trans
      (updateBytes_slice_disjoint_left (bs := bs) (patch := p2) (off := o2) (q := 0) (n := o1)
        (by omega) (by omega))
  have hD : (updateBytes bs1 o3 p3).drop (o4 + l4) = bs.drop (o4 + l4) := by
    have hD1 : bs1.drop (o4 + l4) = bs.drop (o4 + l4) := by
      unfold bs1 updateBytes
      have hpre : (bs.take o2 ++ p2).length = o2 + l2 := by simp [hp2]; omega
      rw [List.drop_append, hpre, List.drop_eq_nil_of_le (by omega), List.nil_append,
          List.drop_drop, hp2, show o2 + l2 + (o4 + l4 - (o2 + l2)) = o4 + l4 by omega]
    unfold updateBytes
    have hpre : (bs1.take o3 ++ p3).length = o3 + l3 := by simp [hp3, hLen1]; omega
    rw [List.drop_append, hpre, List.drop_eq_nil_of_le (by omega), List.nil_append,
        List.drop_drop, hp3, show o3 + l3 + (o4 + l4 - (o3 + l3)) = o4 + l4 by omega, hD1]
  rw [hT, hD,
      updateBytes_slice_disjoint_left (by omega) (by omega),
      updateBytes_slice_disjoint_left (by omega) (by omega),
      updateBytes_slice_disjoint_left (by omega) (by omega),
      updateBytes_slice_disjoint_left (by omega) (by omega),
      updateBytes_slice_disjoint_left (by omega) (by omega),
      updateBytes_slice_eq hp2 (by omega),
      updateBytes_slice_disjoint_left (by omega) (by omega),
      updateBytes_slice_disjoint_right (by omega) (by omega),
      updateBytes_slice_eq hp3 (by omega),
      updateBytes_slice_disjoint_right (by omega) (by omega),
      updateBytes_slice_disjoint_right (by omega) (by omega),
      updateBytes_slice_disjoint_right (by omega) (by omega),
      updateBytes_slice_disjoint_right (by omega) (by omega)]

private theorem ptsTo_join_slice4_24 (base : BitVec 64) (bs p2 p4 : List (BitVec 8))
    (o1 l1 o2 l2 o3 l3 o4 l4 : Nat)
    (h1 : o1 + l1 ≤ o2) (h2 : o2 + l2 ≤ o3) (h3 : o3 + l3 ≤ o4) (h4 : o4 + l4 ≤ bs.length)
    (hp2 : p2.length = l2) (hp4 : p4.length = l4) (hbnd : bs.length ≤ 2 ^ 64) :
    (ptsTo base .full (bs.take o1) ∗
     ptsTo (base + BitVec.ofNat 64 o1) .full ((bs.drop o1).take l1) ∗
     ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
     ptsTo (base + BitVec.ofNat 64 o2) .full p2 ∗
     ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full ((bs.drop (o2 + l2)).take (o3 - (o2 + l2))) ∗
     ptsTo (base + BitVec.ofNat 64 o3) .full ((bs.drop o3).take l3) ∗
     ptsTo (base + BitVec.ofNat 64 (o3 + l3)) .full ((bs.drop (o3 + l3)).take (o4 - (o3 + l3))) ∗
     ptsTo (base + BitVec.ofNat 64 o4) .full p4 ∗
     ptsTo (base + BitVec.ofNat 64 (o4 + l4)) .full (bs.drop (o4 + l4))) =
    ptsTo base .full (updateBytes (updateBytes bs o2 p2) o4 p4) := by
  set bs1 := updateBytes bs o2 p2
  have hLen1 : bs1.length = bs.length := updateBytes_length (by omega)
  have hLen2 : (updateBytes bs1 o4 p4).length = bs.length := by
    rw [updateBytes_length (by omega), hLen1]
  rw [ptsTo_split_slice4 base (updateBytes bs1 o4 p4) o1 l1 o2 l2 o3 l3 o4 l4 h1 h2 h3
        (by omega) (by omega)]
  have hT : (updateBytes bs1 o4 p4).take o1 = bs.take o1 := by
    simpa [List.drop_zero, bs1] using
      (updateBytes_slice_disjoint_left (bs := bs1) (patch := p4) (off := o4) (q := 0) (n := o1)
        (by omega) (by omega)).trans
      (updateBytes_slice_disjoint_left (bs := bs) (patch := p2) (off := o2) (q := 0) (n := o1)
        (by omega) (by omega))
  have hD : (updateBytes bs1 o4 p4).drop (o4 + l4) = bs.drop (o4 + l4) := by
    have hD1 : bs1.drop (o4 + l4) = bs.drop (o4 + l4) := by
      unfold bs1 updateBytes
      have hpre : (bs.take o2 ++ p2).length = o2 + l2 := by simp [hp2]; omega
      rw [List.drop_append, hpre, List.drop_eq_nil_of_le (by omega), List.nil_append,
          List.drop_drop, hp2, show o2 + l2 + (o4 + l4 - (o2 + l2)) = o4 + l4 by omega]
    unfold updateBytes
    have hpre : (bs1.take o4 ++ p4).length = o4 + l4 := by simp [hp4, hLen1]; omega
    rw [List.drop_append, hpre, List.drop_eq_nil_of_le (by omega), List.nil_append,
        Nat.sub_self, List.drop_zero, hp4, hD1]
  rw [hT, hD,
      updateBytes_slice_disjoint_left (by omega) (by omega),
      updateBytes_slice_disjoint_left (by omega) (by omega),
      updateBytes_slice_disjoint_left (by omega) (by omega),
      updateBytes_slice_disjoint_left (by omega) (by omega),
      updateBytes_slice_disjoint_left (by omega) (by omega),
      updateBytes_slice_eq hp2 (by omega),
      updateBytes_slice_disjoint_left (by omega) (by omega),
      updateBytes_slice_disjoint_right (by omega) (by omega),
      updateBytes_slice_disjoint_left (by omega) (by omega),
      updateBytes_slice_disjoint_right (by omega) (by omega),
      updateBytes_slice_disjoint_left (by omega) (by omega),
      updateBytes_slice_disjoint_right (by omega) (by omega),
      updateBytes_slice_eq hp4 (by omega)]

/-- Extract consecutive written slices from a write log into a concatenated byte list. -/
private def wlogSeqBytes (bases : Nat → BitVec 64) (wlog : List WriteEntry) :
    Nat → List Nat → Option (List (BitVec 8))
  | _, [] => some []
  | off, len :: lens =>
      (wlogLookup off len wlog).bind fun (w, sv) =>
        (wlogSeqBytes bases wlog (off + len) lens).map fun rest =>
          Val.encodeLE w (sv.eval bases) ++ rest

private theorem applyWritesRev_seq (bases : Nat → BitVec 64) (bs : List (BitVec 8))
    (wlog : List WriteEntry) (hVal : wlogValid bs.length wlog = true) :
    ∀ (off : Nat) (lens : List Nat) (expected : List (BitVec 8)),
      wlogSeqBytes bases wlog off lens = some expected →
      ((applyWritesRev bases bs wlog).drop off).take lens.sum = expected
  | _, [], _, h => by cases h; simp
  | off, len :: lens, expected, h => by
      dsimp only [wlogSeqBytes] at h
      cases h1 : wlogLookup off len wlog with
      | none => simp [h1] at h
      | some p =>
          simp only [h1, Option.bind_some] at h
          cases h2 : wlogSeqBytes bases wlog (off + len) lens with
          | none => simp [h2] at h
          | some rest =>
              simp only [h2, Option.map_some, Option.some.injEq] at h
              subst h
              simp only [List.sum_cons]
              exact slice_concat (applyWritesRev_lookup bases bs wlog hVal h1)
                (applyWritesRev_seq bases bs wlog hVal (off + len) lens rest h2)

private theorem pure_intro_l {φ : Prop} {P Q R : SepProp} (hφ : φ) (h : P ⊢ Q ∗ R) :
    P ⊢ (⌜φ⌝ ∗ Q) ∗ R :=
  Entails.trans h (AtomSep.sepConj_mono_left R (AtomSep.pure_sepConj_intro_left hφ (Entails.refl _)))

private theorem pure_elim_r1 {φ : Prop} {F A Q : SepProp} (h : φ → (F ∗ A ⊢ Q)) :
    (F ∗ (A ∗ ⌜φ⌝)) ⊢ Q :=
  Entails.trans (by sep_perm) (AtomSep.pure_sepConj_elim_left h)

private theorem pure_elim_r2 {φ : Prop} {F A B Q : SepProp} (h : φ → (F ∗ A ∗ B ⊢ Q)) :
    (F ∗ (A ∗ B ∗ ⌜φ⌝)) ⊢ Q :=
  Entails.trans (by sep_perm) (AtomSep.pure_sepConj_elim_left h)

private theorem pure_elim_r4 {φ : Prop} {F A B C D Q : SepProp}
    (h : φ → (F ∗ A ∗ B ∗ C ∗ D ⊢ Q)) :
    (F ∗ (A ∗ B ∗ C ∗ D ∗ ⌜φ⌝)) ⊢ Q :=
  Entails.trans (by sep_perm) (AtomSep.pure_sepConj_elim_left h)

private theorem step_stack_memset {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {ab0 : BitVec 64} {stk : List (BitVec 8)} {Frest : SepProp}
    {o n : Nat} {k : List Val → FuncM α}
    (hCalls : Decaps768HashDeserCallsOk envCtx)
    (hAb : ab0.toNat + 25792 ≤ 2 ^ 64) (hLen : stk.length = 25792) (hRng : o + n ≤ 25792)
    (hCont : (ptsTo ab0 .full (updateBytes stk o (List.replicate n 0#8)) ∗ Frest) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (k [.int .w64 (ab0 + BitVec.ofNat 64 o)])) :
    (ptsTo ab0 .full stk ∗ Frest) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 1 1 [.int .w64 (ab0 + BitVec.ofNat 64 o), .int .w64 0#64, .int .w64 (BitVec.ofNat 64 n)] k) := by
  have hSp := ptsTo_split_slice1 ab0 stk o n (by omega) (by omega)
  let Fc : SepProp :=
    ptsTo ab0 .full (stk.take o) ∗
    ptsTo (ab0 + BitVec.ofNat 64 (o + n)) .full (stk.drop (o + n)) ∗ Frest
  refine arm64WpFuncM_call (decaps768MemsetFullV4Spec 1 ((stk.drop o).take n)) (F := Fc)
    (hCalls.memset_ok _) ?_ ?_
  · rw [hSp]
    simp only [decaps768MemsetFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.as64, Fc]
    have hBnd : (ab0 + BitVec.ofNat 64 o).toNat + (BitVec.ofNat 64 n).toNat ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    have hD : ((stk.drop o).take n).length = (BitVec.ofNat 64 n).toNat := by
      rw [BitVec.toNat_ofNat]; simp [hLen]; omega
    exact pure_intro_l ⟨hD, hBnd⟩ (by sep_perm)
  · intro rets
    simp only [decaps768MemsetFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.as64, Fc]
    refine pure_elim_r1 fun hRets => ?_
    subst hRets
    have hN : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
    rw [hN]
    have hJoin := ptsTo_join_slice1 ab0 stk (List.replicate n 0#8) o n (by omega) (by simp) (by omega)
    refine Entails.trans ?_ hCont
    rw [← hJoin]; sep_perm

private theorem step_stack_memcpy_fwd {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {ab0 : BitVec 64} {stk src : List (BitVec 8)} {Frest : SepProp}
    {oSrc oDst n : Nat} {k : List Val → FuncM α}
    (hCalls : Decaps768HashDeserCallsOk envCtx)
    (hAb : ab0.toNat + 25792 ≤ 2 ^ 64) (hLen : stk.length = 25792)
    (hOrd : oSrc + n ≤ oDst) (hRng : oDst + n ≤ 25792)
    (hSrc : (stk.drop oSrc).take n = src) (hSrcLen : src.length = n)
    (hCont : (ptsTo ab0 .full (updateBytes stk oDst src) ∗ Frest) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (k [.int .w64 (ab0 + BitVec.ofNat 64 oDst)])) :
    (ptsTo ab0 .full stk ∗ Frest) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 0 1 [.int .w64 (ab0 + BitVec.ofNat 64 oDst), .int .w64 (ab0 + BitVec.ofNat 64 oSrc),
                    .int .w64 (BitVec.ofNat 64 n)] k) := by
  have hSp := ptsTo_split_slice2 ab0 stk oSrc n oDst n hOrd (by omega) (by omega)
  let Fc : SepProp :=
    ptsTo ab0 .full (stk.take oSrc) ∗
    ptsTo (ab0 + BitVec.ofNat 64 (oSrc + n)) .full ((stk.drop (oSrc + n)).take (oDst - (oSrc + n))) ∗
    ptsTo (ab0 + BitVec.ofNat 64 (oDst + n)) .full (stk.drop (oDst + n)) ∗ Frest
  refine arm64WpFuncM_call (memcpyFullV4Spec 1 .full ((stk.drop oDst).take n) src) (F := Fc)
    (hCalls.memcpy_ok _ _) ?_ ?_
  · rw [hSp, hSrc]
    simp only [memcpyFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.as64, Fc]
    have hN : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
    have hB1 : (ab0 + BitVec.ofNat 64 oDst).toNat + (BitVec.ofNat 64 n).toNat ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    have hB2 : (ab0 + BitVec.ofNat 64 oSrc).toNat + (BitVec.ofNat 64 n).toNat ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    have hD : ((stk.drop oDst).take n).length = (BitVec.ofNat 64 n).toNat := by
      rw [hN]; simp [hLen]; omega
    exact pure_intro_l ⟨hD, hSrcLen.trans hN.symm, hB1, hB2⟩ (by sep_perm)
  · intro rets
    simp only [memcpyFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.as64, Fc]
    refine pure_elim_r2 fun hRets => ?_
    subst hRets
    have hJoin := ptsTo_join_slice2_second ab0 stk src oSrc n oDst n hOrd (by omega) hSrcLen (by omega)
    rw [hSrc] at hJoin
    refine Entails.trans ?_ hCont
    rw [← hJoin]; sep_perm

private theorem step_stack_keccak72 {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {ab0 : BitVec 64} {stk msg : List (BitVec 8)} {Frest : SepProp}
    {k : List Val → FuncM α}
    (hCalls : Decaps768HashDeserCallsOk envCtx)
    (hAb : ab0.toNat + 25792 ≤ 2 ^ 64) (hLen : stk.length = 25792)
    (hMsgLen : msg.length = 64)
    (hMsg : (stk.drop 4560).take 64 = msg)
    (hDesc : (stk.drop 22528).take 32 = keccakSlicePairBytes (ab0 + 4560#64) 64 (ab0 + 4560#64) 64)
    (hCont : ∀ r18 : Val,
      (ptsTo ab0 .full (updateBytes (updateBytes stk 5808 (sha3_512List msg)) 11984 (sha3_512List msg)) ∗ Frest) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail (k [r18])) :
    (ptsTo ab0 .full stk ∗ Frest) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 18 1 [.int .w64 (ab0 + 22528#64), .int .w64 (ab0 + 5808#64), .int .w64 (ab0 + 11984#64)] k) := by
  have hSp := ptsTo_split_slice4 ab0 stk 4560 64 5808 64 11984 64 22528 32
    (by omega) (by omega) (by omega) (by omega) (by omega)
  let Fc : SepProp :=
    ptsTo ab0 .full (stk.take 4560) ∗
    ptsTo (ab0 + BitVec.ofNat 64 (4560 + 64)) .full ((stk.drop (4560 + 64)).take (5808 - (4560 + 64))) ∗
    ptsTo (ab0 + BitVec.ofNat 64 (5808 + 64)) .full ((stk.drop (5808 + 64)).take (11984 - (5808 + 64))) ∗
    ptsTo (ab0 + BitVec.ofNat 64 (11984 + 64)) .full ((stk.drop (11984 + 64)).take (22528 - (11984 + 64))) ∗
    ptsTo (ab0 + BitVec.ofNat 64 (22528 + 32)) .full (stk.drop (22528 + 32)) ∗ Frest
  refine arm64WpFuncM_call
    (decaps768Keccak72_06SingleFullV4Spec 1 .full .full (ab0 + 4560#64) msg
      ((stk.drop 5808).take 64) ((stk.drop 11984).take 64)) (F := Fc)
    (hCalls.keccak72_ok (ab0 + 4560#64) msg _ _) ?_ ?_
  · rw [hSp, hMsg, hDesc]
    simp only [decaps768Keccak72_06SingleFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.as64, Fc]
    have hBnd : (ab0 + 4560#64).toNat + 64 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hO0 : ((stk.drop 5808).take 64).length = 64 := by simp [hLen]
    have hO1 : ((stk.drop 11984).take 64).length = 64 := by simp [hLen]
    rw [hMsgLen]
    exact pure_intro_l ⟨by omega, hBnd, hO0, hO1⟩ (by sep_perm)
  · intro rets
    simp only [decaps768Keccak72_06SingleFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.as64, Fc]
    refine pure_elim_r4 fun hRets => ?_
    rcases List.length_eq_one_iff.mp hRets with ⟨r18, rfl⟩
    have hJoin := ptsTo_join_slice4_23 ab0 stk (sha3_512List msg) (sha3_512List msg)
      4560 64 5808 64 11984 64 22528 32 (by omega) (by omega) (by omega) (by omega)
      (sha3_512List_length _) (sha3_512List_length _) (by omega)
    rw [hMsg, hDesc] at hJoin
    refine Entails.trans ?_ (hCont r18)
    rw [hMsgLen, ← hJoin]; sep_perm

private theorem step_stack_keccak1f32 {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {ab0 : BitVec 64} {stk msg : List (BitVec 8)} {Frest : SepProp}
    {k : List Val → FuncM α}
    (hCalls : Decaps768HashDeserCallsOk envCtx)
    (hAb : ab0.toNat + 25792 ≤ 2 ^ 64) (hLen : stk.length = 25792)
    (hMsgLen : msg.length = 1120)
    (hMsg : (stk.drop 4688).take 1120 = msg)
    (hDesc : (stk.drop 11984).take 32 = keccakSlicePairBytes (ab0 + 4688#64) 1120 (ab0 + 4688#64) 1120)
    (hCont : ∀ r19 : Val,
      (ptsTo ab0 .full (updateBytes (updateBytes stk 5808 (shake256List 32 msg)) 25744 (shake256List 32 msg)) ∗ Frest) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail (k [r19])) :
    (ptsTo ab0 .full stk ∗ Frest) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 19 3 [.int .w64 (ab0 + 11984#64), .int .w64 (ab0 + 25744#64), .int .w64 32#64,
                     .int .w64 (ab0 + 5808#64), .int .w64 32#64] k) := by
  have hSp := ptsTo_split_slice4 ab0 stk 4688 1120 5808 32 11984 32 25744 32
    (by omega) (by omega) (by omega) (by omega) (by omega)
  let Fc : SepProp :=
    ptsTo ab0 .full (stk.take 4688) ∗
    ptsTo (ab0 + BitVec.ofNat 64 (4688 + 1120)) .full ((stk.drop (4688 + 1120)).take (5808 - (4688 + 1120))) ∗
    ptsTo (ab0 + BitVec.ofNat 64 (5808 + 32)) .full ((stk.drop (5808 + 32)).take (11984 - (5808 + 32))) ∗
    ptsTo (ab0 + BitVec.ofNat 64 (11984 + 32)) .full ((stk.drop (11984 + 32)).take (25744 - (11984 + 32))) ∗
    ptsTo (ab0 + BitVec.ofNat 64 (25744 + 32)) .full (stk.drop (25744 + 32)) ∗ Frest
  refine arm64WpFuncM_call
    (decaps768Keccak136_1fSingleFullV4Spec 3 32 .full .full (ab0 + 4688#64) msg
      ((stk.drop 25744).take 32) ((stk.drop 5808).take 32)) (F := Fc)
    (hCalls.keccak1f32_ok (ab0 + 4688#64) msg _ _) ?_ ?_
  · rw [hSp, hMsg, hDesc]
    simp only [decaps768Keccak136_1fSingleFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.as64, Fc]
    have hBnd : (ab0 + 4688#64).toNat + 1120 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hO0 : ((stk.drop 25744).take 32).length = 32 := by simp [hLen]
    have hO1 : ((stk.drop 5808).take 32).length = 32 := by simp [hLen]
    rw [hMsgLen]
    exact pure_intro_l ⟨Or.inl trivial, trivial, trivial, by omega, hBnd, hO0, hO1⟩ (by sep_perm)
  · intro rets
    simp only [decaps768Keccak136_1fSingleFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.as64, Fc]
    refine pure_elim_r4 fun hRets => ?_
    rcases List.length_eq_one_iff.mp hRets with ⟨r19, rfl⟩
    have hJoin := ptsTo_join_slice4_24 ab0 stk (shake256List 32 msg) (shake256List 32 msg)
      4688 1120 5808 32 11984 32 25744 32 (by omega) (by omega) (by omega) (by omega)
      (shake256List_length 32 _) (shake256List_length 32 _) (by omega)
    rw [hMsg, hDesc] at hJoin
    refine Entails.trans ?_ (hCont r19)
    rw [hMsgLen, ← hJoin]; sep_perm

/-! ## Section 3: Blocks `b76..b78 → b79` (`m'` Spill, `G(m' ‖ H(pk))`, `J(z ‖ ct)`, Zeroing) -/

private theorem decaps768_b76_blk : mlkemV5Decaps768_l1.blocks[76]? = some (decapsBlk 76) := rfl
private theorem decaps768_b77_blk : mlkemV5Decaps768_l1.blocks[77]? = some (decapsBlk 77) := rfl
private theorem decaps768_b78_blk : mlkemV5Decaps768_l1.blocks[78]? = some (decapsBlk 78) := rfl
private theorem decaps768_b79_blk : mlkemV5Decaps768_l1.blocks[79]? = some (decapsBlk 79) := rfl
private theorem decaps768_b80_blk : mlkemV5Decaps768_l1.blocks[80]? = some (decapsBlk 80) := rfl
private theorem decaps768_b81_blk : mlkemV5Decaps768_l1.blocks[81]? = some (decapsBlk 81) := rfl
private theorem decaps768_b82_blk : mlkemV5Decaps768_l1.blocks[82]? = some (decapsBlk 82) := rfl
private theorem decaps768_b83_blk : mlkemV5Decaps768_l1.blocks[83]? = some (decapsBlk 83) := rfl
private theorem decaps768_b84_blk : mlkemV5Decaps768_l1.blocks[84]? = some (decapsBlk 84) := rfl

private def phase4Bases (ab0 dkPtr zetasPtr : BitVec 64) : Nat → BitVec 64
  | 0 => ab0
  | 1 => dkPtr
  | _ => zetasPtr

private def b76SArgs : List SymVal :=
  [.ptr 2 0, .ptr 1 384, .ptr 0 21096, .ptr 0 20832, .ptr 0 25856]

private def b76Rd (mByte : Nat → BitVec 8) (hpk0 hpk1 : BitVec 128)
    (bi : Nat) (w : MemW) (off : Nat) : Option SymVal :=
  match bi with
  | 0 =>
      match w with
      | .w64 => if off == 2032 then some (.ptr 1 2336) else none
      | .w8 =>
          if Nat.ble 20832 off && Nat.ble (off + 1) 20864 then
            some (.val (.int .w8 (mByte (off - 20832))))
          else none
      | _ => none
  | 1 =>
      match w with
      | .w128 =>
          if off == 2336 then some (.val (.v128 hpk0))
          else if off == 2352 then some (.val (.v128 hpk1))
          else none
      | _ => none
  | _ => none

private def b77SArgs (mByte : Nat → BitVec 8) (hpk0 hpk1 : BitVec 128) : List SymVal :=
  [ .ptr 0 22528, .ptr 0 5808, .ptr 0 11984,
    .val (.int .w64 ((mByte 13).zeroExtend 64)),
    .val (.int .w64 ((mByte 15).zeroExtend 64)),
    .ptr 0 5808, .ptr 2 0, .ptr 1 384, .ptr 0 21096, .ptr 0 20832, .ptr 0 25856,
    .val (.v128 hpk0), .val (.v128 hpk1),
    .ptr 0 19248, .ptr 0 11984,
    .val (.int .w64 ((mByte 14).zeroExtend 64)),
    .ptr 0 478 ]

private def b78SArgs (mByte : Nat → BitVec 8) (hpk1 : BitVec 128) : List SymVal :=
  [ .ptr 0 22528, .ptr 0 5808, .ptr 0 11984,
    .val (.int .w64 ((mByte 30).zeroExtend 64)),
    .val (.int .w64 ((mByte 31).zeroExtend 64)),
    .ptr 0 5808, .ptr 2 0, .ptr 1 384, .ptr 0 21096, .ptr 0 20832, .ptr 0 25856,
    .val (.v128 0#128), .val (.v128 hpk1),
    .ptr 0 11984,
    .val (.int .w64 ((mByte 29).zeroExtend 64)) ]

private theorem b76_eval_ok (bases : Nat → BitVec 64) (mByte : Nat → BitVec 8)
    (hpk0 hpk1 : BitVec 128) :
    match stepLogOpsFast (b76Rd mByte hpk0 hpk1) (decapsBlk 76).ops b76SArgs.reverse [] with
    | none => False
    | some (e76, w76) =>
        wlogValid 25792 w76 = true ∧
        w76.all (fun e => inWrittenBool e.off e.w.bytes) = true ∧
        wlogDisjoint 20848 16 w76 = true ∧
        [144, 142, 119, 22, 1, 94, 180, 179, 178, 177, 176, 158, 155, 170, 71, 13, 0].map
          (symEnvGet e76) = b77SArgs mByte hpk0 hpk1 ∧
        wlogSeqBytes bases w76 8 (List.replicate 14 4) =
          some ([1, 0, 3, 2, 4, 5, 7, 6, 8, 9, 11, 10, 12, 13].map
            (fun i => leBytes32 (((mByte i).zeroExtend 64).truncate 32))).flatten ∧
        wlogSeqBytes bases w76 4560 (List.replicate 13 1) =
          some ((List.range 13).map fun i => (((mByte i).zeroExtend 64).truncate 8)) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem b77_eval_ok (bases : Nat → BitVec 64) (mByte : Nat → BitVec 8)
    (hpk0 hpk1 : BitVec 128) :
    match stepLogOpsFast (b76Rd mByte hpk0 hpk1) (decapsBlk 77).ops
        (b77SArgs mByte hpk0 hpk1).reverse [] with
    | none => False
    | some (e77, w77) =>
        wlogValid 25792 w77 = true ∧
        w77.all (fun e => inWrittenBool e.off e.w.bytes) = true ∧
        wlogDisjoint 8 56 w77 = true ∧
        wlogDisjoint 4560 13 w77 = true ∧
        [191, 190, 189, 5, 0, 186, 185, 184, 183, 182, 181, 12, 179, 177, 24].map
          (symEnvGet e77) = b78SArgs mByte hpk1 ∧
        wlogSeqBytes bases w77 64 (List.replicate 12 4) =
          some ([14, 15, 17, 16, 18, 19, 21, 20, 22, 23, 25, 24].map
            (fun i => leBytes32 (((mByte i).zeroExtend 64).truncate 32))).flatten ∧
        wlogSeqBytes bases w77 116 [4, 4] =
          some (leBytes32 (((mByte 26).zeroExtend 64).truncate 32) ++
                leBytes32 (((mByte 27).zeroExtend 64).truncate 32)) ∧
        wlogSeqBytes bases w77 132 [4] =
          some (leBytes32 (((mByte 28).zeroExtend 64).truncate 32)) ∧
        wlogSeqBytes bases w77 4573 (List.replicate 16 1) =
          some ((List.range 16).map fun i => (((mByte (13 + i)).zeroExtend 64).truncate 8)) ∧
        wlogSeqBytes bases w77 4592 [16] = some (leBytes128 hpk0) ∧
        wlogSeqBytes bases w77 22528 [8, 8, 8, 8] =
          some (keccakSlicePairBytes (bases 0 + 4560#64) 64 (bases 0 + 4560#64) 64) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem b78a_eval_ok (bases : Nat → BitVec 64) (mByte : Nat → BitVec 8)
    (hpk0 hpk1 : BitVec 128) :
    match stepLogOpsFast (b76Rd mByte hpk0 hpk1) ((decapsBlk 78).ops.take 35)
        (b78SArgs mByte hpk1).reverse [] with
    | none => False
    | some (e78a, w78a) =>
        wlogValid 25792 w78a = true ∧
        w78a.all (fun e => inWrittenBool e.off e.w.bytes) = true ∧
        wlogDisjoint 8 104 w78a = true ∧
        wlogDisjoint 116 8 w78a = true ∧
        wlogDisjoint 132 4 w78a = true ∧
        wlogDisjoint 4560 29 w78a = true ∧
        wlogDisjoint 4592 16 w78a = true ∧
        wlogDisjoint 22528 32 w78a = true ∧
        [38, 37, 36].map (symEnvGet e78a) = [.ptr 0 22528, .ptr 0 5808, .ptr 0 11984] ∧
        wlogSeqBytes bases w78a 112 [4] =
          some (leBytes32 (((mByte 29).zeroExtend 64).truncate 32)) ∧
        wlogSeqBytes bases w78a 124 [4, 4] =
          some (leBytes32 (((mByte 31).zeroExtend 64).truncate 32) ++
                leBytes32 (((mByte 30).zeroExtend 64).truncate 32)) ∧
        wlogSeqBytes bases w78a 4589 [1, 1, 1] =
          some [((mByte 29).zeroExtend 64).truncate 8,
                ((mByte 30).zeroExtend 64).truncate 8,
                ((mByte 31).zeroExtend 64).truncate 8] ∧
        wlogSeqBytes bases w78a 4608 [16] = some (leBytes128 hpk1) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem b76_term_eq :
    (decapsBlk 76).term =
      .br 77 [144, 142, 119, 22, 1, 94, 180, 179, 178, 177, 176, 158, 155, 170, 71, 13, 0] := rfl

private theorem b77_term_eq :
    (decapsBlk 77).term =
      .br 78 [191, 190, 189, 5, 0, 186, 185, 184, 183, 182, 181, 12, 179, 177, 24] := rfl

private theorem b78_term_eq :
    (decapsBlk 78).term = .br 79 [116, 115, 114, 113, 112, 111, 1, 0] := rfl

private theorem b78_ops_split0 :
    (decapsBlk 78).ops =
      (decapsBlk 78).ops.take 35 ++ (.call 18 1 [38, 37, 36] :: (decapsBlk 78).ops.drop 36) := rfl

private theorem b78_ops_split1 :
    (decapsBlk 78).ops.drop 36 =
      ((decapsBlk 78).ops.drop 36).take 24 ++ (.call 1 1 [14, 8, 6] :: (decapsBlk 78).ops.drop 61) := rfl

private theorem b78_ops_split2 :
    (decapsBlk 78).ops.drop 61 =
      ((decapsBlk 78).ops.drop 61).take 18 ++ (.call 0 1 [2, 12, 8] :: (decapsBlk 78).ops.drop 80) := rfl

private theorem b78_ops_split3 :
    (decapsBlk 78).ops.drop 80 =
      ((decapsBlk 78).ops.drop 80).take 32 ++ (.call 19 3 [18, 15, 11, 13, 9] :: (decapsBlk 78).ops.drop 113) := rfl

private theorem b78_ops_split4 :
    (decapsBlk 78).ops.drop 113 =
      ((decapsBlk 78).ops.drop 113).take 17 ++ (.call 1 1 [9, 5, 3] :: (decapsBlk 78).ops.drop 131) := rfl

private theorem list_getD_take32 (m' : List (BitVec 8)) (hm : m'.length = 32) :
    (List.range 32).map (fun i => m'.getD i 0#8) = m' := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 32
  · simp [List.getElem?_map, List.getElem?_range hi, List.getD_eq_getElem?_getD,
      show i < m'.length by omega]
  · simp [show ¬ (i < 32) from hi, List.getElem?_eq_none (by omega : m'.length ≤ i)]

private theorem bv_trunc32_zext64 (b : BitVec 8) :
    (b.zeroExtend 64).truncate 32 = b.zeroExtend 32 := by
  bv_solve

private theorem bv_trunc8_zext64 (b : BitVec 8) :
    (b.zeroExtend 64).truncate 8 = b := by
  bv_solve

/-- Symbolic read oracle for `b78` segments after Call 1 (`keccak2<72, 0x06>`). -/
private def b78PostRd (g0 g1 g2 g3 z0 z1 : BitVec 128)
    (bi : Nat) (w : MemW) (off : Nat) : Option SymVal :=
  match bi with
  | 0 =>
      match w with
      | .w128 =>
          if off == 5808 then some (.val (.v128 g0))
          else if off == 5824 then some (.val (.v128 g1))
          else if off == 5840 then some (.val (.v128 g2))
          else if off == 5856 then some (.val (.v128 g3))
          else none
      | .w64 => if off == 2048 then some (.ptr 1 2368) else none
      | _ => none
  | 1 =>
      match w with
      | .w128 =>
          if off == 2368 then some (.val (.v128 z0))
          else if off == 2384 then some (.val (.v128 z1))
          else none
      | _ => none
  | _ => none

private def noRd : Nat → MemW → Nat → Option SymVal := fun _ _ _ => none

/-- Combined symbolic run for `b78` segments 1..5 (after `b78` op 35 Call 18). -/
private def b78RestRun (mByte : Nat → BitVec 8) (hpk0 hpk1 g0 g1 g2 g3 z0 z1 : BitVec 128)
    (r18 r1a r0 r19 r1b : Val) :=
  let rdA := b76Rd mByte hpk0 hpk1
  let rdB := b78PostRd g0 g1 g2 g3 z0 z1
  match stepLogOpsFast rdA ((decapsBlk 78).ops.take 35) (b78SArgs mByte hpk1).reverse [] with
  | none => none
  | some (e0, _) =>
      match stepLogOpsFast rdB (((decapsBlk 78).ops.drop 36).take 24) (.val r18 :: e0) [] with
      | none => none
      | some (e1, w1) =>
          match stepLogOpsFast rdB (((decapsBlk 78).ops.drop 61).take 18) (.val r1a :: e1) [] with
          | none => none
          | some (e2, w2) =>
              match stepLogOpsFast noRd (((decapsBlk 78).ops.drop 80).take 32) (.val r0 :: e2) [] with
              | none => none
              | some (e3, w3) =>
                  match stepLogOpsFast noRd (((decapsBlk 78).ops.drop 113).take 17) (.val r19 :: e3) [] with
                  | none => none
                  | some (e4, w4) =>
                      match stepLogOpsFast noRd ((decapsBlk 78).ops.drop 131) (.val r1b :: e4) [] with
                      | none => none
                      | some (e5, w5) => some (e0, e1, w1, e2, w2, e3, w3, e4, w4, e5, w5)

private def wlogAllIn (lo hi : Nat) (w : List WriteEntry) : Bool :=
  w.all fun e => Nat.ble lo e.off && Nat.ble (e.off + e.w.bytes) hi

private theorem b78_rest_eval_ok (bases : Nat → BitVec 64)
    (mByte : Nat → BitVec 8) (hpk0 hpk1 g0 g1 g2 g3 z0 z1 : BitVec 128)
    (r18 r1a r0 r19 r1b : Val) :
    match b78RestRun mByte hpk0 hpk1 g0 g1 g2 g3 z0 z1 r18 r1a r0 r19 r1b with
    | none => False
    | some (_, e1, w1, e2, w2, e3, w3, e4, w4, e5, w5) =>
        wlogValid 25792 w1 = true ∧
        w1.all (fun e => inWrittenBool e.off e.w.bytes) = true ∧
        wlogAllIn 4624 4688 w1 = true ∧
        wlogSeqBytes bases w1 4624 [16, 16, 16, 16] =
          some (leBytes128 g0 ++ leBytes128 g1 ++ leBytes128 g2 ++ leBytes128 g3) ∧
        [14, 8, 6].map (symEnvGet e1) =
          [.ptr 0 12016, .val (.int .w64 0#64), .val (.int .w64 1088#64)] ∧
        wlogValid 25792 w2 = true ∧
        w2.all (fun e => inWrittenBool e.off e.w.bytes) = true ∧
        wlogAllIn 4688 4720 w2 = true ∧
        wlogSeqBytes bases w2 4688 [16, 16] = some (leBytes128 z0 ++ leBytes128 z1) ∧
        [2, 12, 8].map (symEnvGet e2) =
          [.ptr 0 4720, .ptr 0 3472, .val (.int .w64 1088#64)] ∧
        wlogValid 25792 w3 = true ∧
        w3.all (fun e => inWrittenBool e.off e.w.bytes) = true ∧
        wlogDisjoint 8 128 w3 = true ∧
        wlogDisjoint 4560 1248 w3 = true ∧
        wlogSeqBytes bases w3 11984 [8, 8, 8, 8] =
          some (keccakSlicePairBytes (bases 0 + 4688#64) 1120 (bases 0 + 4688#64) 1120) ∧
        [18, 15, 11, 13, 9].map (symEnvGet e3) =
          [.ptr 0 11984, .ptr 0 25744, .val (.int .w64 32#64),
           .ptr 0 5808, .val (.int .w64 32#64)] ∧
        wlogValid 25792 w4 = true ∧
        w4.all (fun e => inWrittenBool e.off e.w.bytes) = true ∧
        wlogDisjoint 8 128 w4 = true ∧
        wlogDisjoint 4560 1248 w4 = true ∧
        wlogDisjoint 25744 32 w4 = true ∧
        wlogSeqBytes bases w4 240 [8] = some (leBytes64 (bases 0 + 13520#64)) ∧
        wlogSeqBytes bases w4 18128 [16, 16] = some (leBytes128 0#128 ++ leBytes128 0#128) ∧
        [9, 5, 3].map (symEnvGet e4) =
          [.ptr 0 12496, .val (.int .w64 0#64), .val (.int .w64 5632#64)] ∧
        w5 = [] ∧
        [116, 115, 114, 113, 112, 111, 1, 0].map (symEnvGet e5) =
          [.ptr 0 5808, .ptr 2 0, .ptr 1 384, .ptr 0 21096, .ptr 0 20832, .ptr 0 25856,
           .val (.v128 0#128), .val (.v128 0#128)] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem replicate_concat {n m : Nat} (b : BitVec 8) :
    List.replicate n b ++ List.replicate m b = List.replicate (n + m) b := by
  rw [← List.replicate_add]

private theorem leBytes128_zero : leBytes128 0#128 = List.replicate 16 0#8 := by decide

private theorem step_b76_to_b79
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {dkPtr zetasPtr : BitVec 64} {dqDk : Dfrac}
    {dkBs ctBs m' stack0 : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hCalls : Decaps768HashDeserCallsOk envCtx)
    (hAb : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hLen0 : stack0.length = 25792)
    (hDkLen : dkBs.length = 2400)
    (hCtLen : ctBs.length = 1088)
    (hMLen : m'.length = 32)
    (hHpkPtr : (stack0.drop 2032).take 8 = leBytes64 (dkPtr + 2336#64))
    (hZPtr : (stack0.drop 2048).take 8 = leBytes64 (dkPtr + 2368#64))
    (hCt3472 : (stack0.drop 3472).take 1088 = ctBs)
    (hMPrime : (stack0.drop 20832).take 32 = m')
    (hNext :
      ∀ stack79 : List (BitVec 8),
        let hpk := (dkBs.drop 2336).take 32
        let z := (dkBs.drop 2368).take 32
        let gOut := sha3_512List (m' ++ hpk)
        stack79.length = 25792 →
        (stack79.drop 8).take 128 = hashDeserMSpillBytes m' →
        (stack79.drop 240).take 8 = leBytes64 (ab 0 + 13520#64) →
        (stack79.drop 4560).take 64 = m' ++ hpk →
        (stack79.drop 4624).take 32 = gOut.take 32 →
        (stack79.drop 4656).take 32 = gOut.drop 32 →
        (stack79.drop 4688).take 1120 = z ++ ctBs →
        (stack79.drop 12496).take 5664 = List.replicate 5664 0#8 →
        (stack79.drop 25744).take 32 = shake256List 32 (z ++ ctBs) →
        (∀ idx < 25792, ¬ hashDeserWritten idx → stack79[idx]? = stack0[idx]?) →
        (ptsTo (ab 0) .full stack79 ∗ ptsTo dkPtr dqDk dkBs ∗ F) ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
            post tailPost 79
            [.int .w64 (ab 0 + 5808#64), .int .w64 zetasPtr, .int .w64 (dkPtr + 384#64),
             .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64),
             .int .w64 (ab 0 + 25856#64), .v128 0#128, .v128 0#128] regs) :
    (ptsTo (ab 0) .full stack0 ∗ ptsTo dkPtr dqDk dkBs ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 76 (decaps768B76Args (ab 0) dkPtr zetasPtr) regs := by
  let bases := phase4Bases (ab 0) dkPtr zetasPtr
  have hB0 : bases 0 = ab 0 := rfl
  have hB1 : bases 1 = dkPtr + BitVec.ofNat 64 0 := by simp [bases, phase4Bases]
  let mByte : Nat → BitVec 8 := fun i => m'.getD i 0#8
  let hpk0 := AsmCore.word128OfBytesLE dkBs 2336
  let hpk1 := AsmCore.word128OfBytesLE dkBs 2352
  let hpk := (dkBs.drop 2336).take 32
  let z0 := AsmCore.word128OfBytesLE dkBs 2368
  let z1 := AsmCore.word128OfBytesLE dkBs 2384
  let z := (dkBs.drop 2368).take 32
  let gOut := sha3_512List (m' ++ hpk)
  let g0 := AsmCore.word128OfBytesLE gOut 0
  let g1 := AsmCore.word128OfBytesLE gOut 16
  let g2 := AsmCore.word128OfBytesLE gOut 32
  let g3 := AsmCore.word128OfBytesLE gOut 48
  have hHpkLen : hpk.length = 32 := by simp [hpk, hDkLen]
  have hZLen : z.length = 32 := by simp [z, hDkLen]
  have hGOutLen : gOut.length = 64 := sha3_512List_length _
  have hHpk0 : leBytes128 hpk0 = (dkBs.drop 2336).take 16 :=
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)
  have hHpk1 : leBytes128 hpk1 = (dkBs.drop 2352).take 16 :=
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)
  have hHpkCat : leBytes128 hpk0 ++ leBytes128 hpk1 = hpk := by
    rw [hHpk0, hHpk1]
    exact (slice_concat (bs := dkBs) (off := 2336) (l1 := 16) (l2 := 16) rfl rfl).symm
  have hZ0 : leBytes128 z0 = (dkBs.drop 2368).take 16 :=
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)
  have hZ1 : leBytes128 z1 = (dkBs.drop 2384).take 16 :=
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)
  have hZCat : leBytes128 z0 ++ leBytes128 z1 = z := by
    rw [hZ0, hZ1]
    exact (slice_concat (bs := dkBs) (off := 2368) (l1 := 16) (l2 := 16) rfl rfl).symm
  have hG0 : leBytes128 g0 = (gOut.drop 0).take 16 :=
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)
  have hG1 : leBytes128 g1 = (gOut.drop 16).take 16 :=
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)
  have hG2 : leBytes128 g2 = (gOut.drop 32).take 16 :=
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)
  have hG3 : leBytes128 g3 = (gOut.drop 48).take 16 :=
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)
  have hGCat : leBytes128 g0 ++ leBytes128 g1 ++ leBytes128 g2 ++ leBytes128 g3 = gOut := by
    rw [hG0, hG1, hG2, hG3]
    have h01 := slice_concat (bs := gOut) (off := 0) (l1 := 16) (l2 := 16) rfl rfl
    have h012 := slice_concat (bs := gOut) (off := 0) (l1 := 32) (l2 := 16) h01 rfl
    have h0123 := slice_concat (bs := gOut) (off := 0) (l1 := 48) (l2 := 16) h012 rfl
    have h64 : (gOut.drop 0).take (48 + 16) = gOut := by
      rw [List.drop_zero, show (48 + 16 : Nat) = gOut.length by omega, List.take_length]
    rw [h64] at h0123
    simpa [List.append_assoc] using h0123.symm
  have hRd1_A : ∀ w off sv, b76Rd mByte hpk0 hpk1 1 w off = some sv →
      0 + off + w.bytes ≤ dkBs.length ∧
      Val.decodeLE w ((dkBs.drop (0 + off)).take w.bytes) = sv.eval bases := by
    intro w off sv h
    cases w <;> simp only [b76Rd] at h <;> try cases h
    split at h
    · rename_i hOff; simp only [beq_iff_eq] at hOff; subst hOff; cases h
      refine ⟨by simp [MemW.bytes]; omega, ?_⟩; rw [Nat.zero_add]; exact val_decodeLE_w128_slice dkBs 2336
    · split at h
      · rename_i hOff; simp only [beq_iff_eq] at hOff; subst hOff; cases h
        refine ⟨by simp [MemW.bytes]; omega, ?_⟩; rw [Nat.zero_add]; exact val_decodeLE_w128_slice dkBs 2352
      · cases h
  have hRd0_of : ∀ (stk : List (BitVec 8)),
      stk.length = 25792 →
      (stk.drop 2032).take 8 = leBytes64 (dkPtr + 2336#64) →
      (stk.drop 20832).take 32 = m' →
      ∀ w off sv, b76Rd mByte hpk0 hpk1 0 w off = some sv →
        off + w.bytes ≤ 25792 ∧ Val.decodeLE w ((stk.drop off).take w.bytes) = sv.eval bases := by
    intro stk hSL hHP hMP w off sv h
    cases w <;> simp only [b76Rd] at h <;> try cases h
    · split at h
      · rename_i hRng; simp only [Bool.and_eq_true, Nat.ble_eq] at hRng
        cases h; refine ⟨by simp [MemW.bytes]; omega, ?_⟩
        have hByte : (stk.drop off).take 1 = [mByte (off - 20832)] := by
          have hSub := drop_take_subslice (bs := stk) (o1 := 20832) (l1 := 32)
            (o2 := off - 20832) (l2 := 1) (by omega)
          rw [show 20832 + (off - 20832) = off by omega, hMP] at hSub
          rw [← hSub]
          have hLt : off - 20832 < m'.length := by omega
          rw [List.drop_eq_getElem_cons hLt, List.take_succ_cons, List.take_zero]
          simp [mByte, List.getD_eq_getElem?_getD, hLt]
        rw [hByte, val_decodeLE_w8_singleton]; rfl
      · cases h
    · split at h
      · rename_i hOff; simp only [beq_iff_eq] at hOff; subst hOff; cases h
        refine ⟨by decide, ?_⟩; rw [hHP, val_decodeLE_leBytes64]; rfl
      · cases h
  -- Step 1: Block 76 -> Block 77
  have hEv76 := b76_eval_ok bases mByte hpk0 hpk1
  cases hS76 : stepLogOpsFast (b76Rd mByte hpk0 hpk1) (decapsBlk 76).ops b76SArgs.reverse [] with
  | none => rw [hS76] at hEv76; exact False.elim hEv76
  | some p76 =>
      rcases p76 with ⟨e76, w76⟩
      rw [hS76] at hEv76
      rcases hEv76 with ⟨hV76, hW76, hD76_m, hA77, hSpill76, hM76⟩
      refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_kept)
      rw [evalPromotedBlockStep_of_eq mlkemV5Decaps768_l1 (keptAllocaPlan 25792) _ _ _ 76 decaps768_b76_blk,
          promoteBlock_kept_ops, show decaps768B76Args (ab 0) dkPtr zetasPtr = b76SArgs.map (SymVal.eval bases) by
            simp [decaps768B76Args, b76SArgs, bases, phase4Bases, SymVal.eval],
          ← List.map_reverse]
      have hApp76 : (decapsBlk 76).ops.map PromotedOp.orig = (decapsBlk 76).ops.map PromotedOp.orig ++ [] :=
        (List.append_nil _).symm
      rw [hApp76]
      refine arm64WpFuncM_of_stepLogOpsFast (dkOff := 0) hB0 hB1 hLen0 (by omega)
        (hRd0_of stack0 hLen0 hHpkPtr hMPrime) hRd1_A hS76 ?_
      set stack77 := applyWritesRev bases stack0 w76
      have hLen77 : stack77.length = 25792 := by
        simpa [hLen0] using applyWritesRev_length bases stack0 w76 (hLen0.symm ▸ hV76)
      have hPres77 : ∀ idx < 25792, ¬ hashDeserWritten idx → stack77[idx]? = stack0[idx]? := by
        intro idx hI hNW
        exact applyWritesRev_preserved bases stack0 w76 (hLen0.symm ▸ hV76) hW76 idx (by omega) hNW
      have hHpkPtr77 : (stack77.drop 2032).take 8 = leBytes64 (dkPtr + 2336#64) := by
        rw [slice_eq_of_getElem? (fun j hj => hPres77 (2032 + j) (by omega) (by unfold hashDeserWritten; omega)), hHpkPtr]
      have hMPrime77 : (stack77.drop 20832).take 32 = m' := by
        rw [slice_eq_of_getElem? (fun j hj => hPres77 (20832 + j) (by omega) (by unfold hashDeserWritten; omega)), hMPrime]
      dsimp only [evalPromotedOps]
      rw [b76_term_eq]; dsimp only [evalPromotedTerm]; rw [arm64WpFuncM_ret]
      rw [envGetList_map_eval, hA77]
      -- Step 2: Block 77 -> Block 78
      have hEv77 := b77_eval_ok bases mByte hpk0 hpk1
      cases hS77 : stepLogOpsFast (b76Rd mByte hpk0 hpk1) (decapsBlk 77).ops
          (b77SArgs mByte hpk0 hpk1).reverse [] with
      | none => rw [hS77] at hEv77; exact False.elim hEv77
      | some p77 =>
          rcases p77 with ⟨e77, w77⟩
          rw [hS77] at hEv77
          rcases hEv77 with ⟨hV77, hW77, hD77_sp, hD77_m, hA78, hSpill77a, hSpill77b, hSpill77c,
            hM77, hHpk77, hDesc77⟩
          refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_kept)
          rw [evalPromotedBlockStep_of_eq mlkemV5Decaps768_l1 (keptAllocaPlan 25792) _ _ _ 77 decaps768_b77_blk,
              promoteBlock_kept_ops, ← List.map_reverse]
          have hApp77 : (decapsBlk 77).ops.map PromotedOp.orig = (decapsBlk 77).ops.map PromotedOp.orig ++ [] :=
            (List.append_nil _).symm
          rw [hApp77]
          refine arm64WpFuncM_of_stepLogOpsFast (dkOff := 0) hB0 hB1 hLen77 (by omega)
            (hRd0_of stack77 hLen77 hHpkPtr77 hMPrime77) hRd1_A hS77 ?_
          set stack78 := applyWritesRev bases stack77 w77
          have hLen78 : stack78.length = 25792 := by
            simpa [hLen77] using applyWritesRev_length bases stack77 w77 (hLen77.symm ▸ hV77)
          have hPres78 : ∀ idx < 25792, ¬ hashDeserWritten idx → stack78[idx]? = stack0[idx]? := by
            intro idx hI hNW
            exact (applyWritesRev_preserved bases stack77 w77 (hLen77.symm ▸ hV77) hW77 idx (by omega) hNW).trans
              (hPres77 idx hI hNW)
          have hHpkPtr78 : (stack78.drop 2032).take 8 = leBytes64 (dkPtr + 2336#64) := by
            rw [slice_eq_of_getElem? (fun j hj => hPres78 (2032 + j) (by omega) (by unfold hashDeserWritten; omega)), hHpkPtr]
          have hMPrime78 : (stack78.drop 20832).take 32 = m' := by
            rw [slice_eq_of_getElem? (fun j hj => hPres78 (20832 + j) (by omega) (by unfold hashDeserWritten; omega)), hMPrime]
          dsimp only [evalPromotedOps]
          rw [b77_term_eq]; dsimp only [evalPromotedTerm]; rw [arm64WpFuncM_ret]
          rw [envGetList_map_eval, hA78]
          -- Step 3: Block 78 segment 0 (`ops.take 35`) -> Call 18 (`keccak2<72, 0x06>`)
          have hEv78a := b78a_eval_ok bases mByte hpk0 hpk1
          cases hS78a : stepLogOpsFast (b76Rd mByte hpk0 hpk1) ((decapsBlk 78).ops.take 35)
              (b78SArgs mByte hpk1).reverse [] with
          | none => rw [hS78a] at hEv78a; exact False.elim hEv78a
          | some p78a =>
              rcases p78a with ⟨e78a, w78a⟩
              rw [hS78a] at hEv78a
              rcases hEv78a with ⟨hV78a, hW78a, hD78a_1, hD78a_2, hD78a_3, hD78a_m, hD78a_h, hD78a_d,
                hCall18Args, hSp78a_1, hSp78a_2, hM78a, hHpk78a⟩
              refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_kept)
              rw [evalPromotedBlockStep_of_eq mlkemV5Decaps768_l1 (keptAllocaPlan 25792) _ _ _ 78 decaps768_b78_blk,
                  promoteBlock_kept_ops, ← List.map_reverse, b78_ops_split0, List.map_append]
              refine arm64WpFuncM_of_stepLogOpsFast (dkOff := 0) hB0 hB1 hLen78 (by omega)
                (hRd0_of stack78 hLen78 hHpkPtr78 hMPrime78) hRd1_A hS78a ?_
              set stackA := applyWritesRev bases stack78 w78a
              have hLenA : stackA.length = 25792 := by
                simpa [hLen78] using applyWritesRev_length bases stack78 w78a (hLen78.symm ▸ hV78a)
              have hPresA : ∀ idx < 25792, ¬ hashDeserWritten idx → stackA[idx]? = stack0[idx]? := by
                intro idx hI hNW
                exact (applyWritesRev_preserved bases stack78 w78a (hLen78.symm ▸ hV78a) hW78a idx (by omega) hNW).trans
                  (hPres78 idx hI hNW)
              -- Assemble `mSpill` at `[8..136)` in `stackA`
              have hMSpillA : (stackA.drop 8).take 128 = hashDeserMSpillBytes m' := by
                have hA1 : (stackA.drop 8).take 56 = (stack77.drop 8).take 56 := by
                  rw [applyWritesRev_disjoint bases stack78 w78a (hLen78.symm ▸ hV78a) (by
                        simp only [wlogDisjoint, List.all_eq_true] at hD78a_1 ⊢
                        intro e he; have := hD78a_1 e he; unfold disjointRange at this ⊢
                        simp only [Bool.or_eq_true, Nat.ble_eq] at this ⊢; omega),
                      applyWritesRev_disjoint bases stack77 w77 (hLen77.symm ▸ hV77) hD77_sp]
                have hS1 := applyWritesRev_seq bases stack0 w76 (hLen0.symm ▸ hV76) 8 (List.replicate 14 4) _ hSpill76
                have hS2 := applyWritesRev_seq bases stack77 w77 (hLen77.symm ▸ hV77) 64 (List.replicate 12 4) _ hSpill77a
                have hS3 := applyWritesRev_seq bases stack78 w78a (hLen78.symm ▸ hV78a) 112 [4] _ hSp78a_1
                have hS4 := applyWritesRev_seq bases stack77 w77 (hLen77.symm ▸ hV77) 116 [4, 4] _ hSpill77b
                have hS5 := applyWritesRev_seq bases stack78 w78a (hLen78.symm ▸ hV78a) 124 [4, 4] _ hSp78a_2
                have hS6 := applyWritesRev_seq bases stack77 w77 (hLen77.symm ▸ hV77) 132 [4] _ hSpill77c
                have hA2 : (stackA.drop 64).take 48 = (stack78.drop 64).take 48 := by
                  refine applyWritesRev_disjoint bases stack78 w78a (hLen78.symm ▸ hV78a) ?_
                  simp only [wlogDisjoint, List.all_eq_true] at hD78a_1 ⊢
                  intro e he; have := hD78a_1 e he; unfold disjointRange at this ⊢
                  simp only [Bool.or_eq_true, Nat.ble_eq] at this ⊢; omega
                have hA4 : (stackA.drop 116).take 8 = (stack78.drop 116).take 8 :=
                  applyWritesRev_disjoint bases stack78 w78a (hLen78.symm ▸ hV78a) hD78a_2
                have hA6 : (stackA.drop 132).take 4 = (stack78.drop 132).take 4 :=
                  applyWritesRev_disjoint bases stack78 w78a (hLen78.symm ▸ hV78a) hD78a_3
                have h12 := slice_concat (hA1.trans hS1) (hA2.trans hS2)
                have h123 := slice_concat h12 hS3
                have h1234 := slice_concat h123 (hA4.trans hS4)
                have h12345 := slice_concat h1234 hS5
                have hAll := slice_concat h12345 (hA6.trans hS6)
                dsimp only [List.map, List.flatten] at hAll
                simp only [bv_trunc32_zext64, List.append_eq, List.append_nil, List.append_assoc] at hAll
                refine hAll.trans ?_
                unfold hashDeserMSpillBytes
                simp only [mByte, List.append_assoc]
              -- Assemble `m' ++ hpk` at `[4560..4624)` in `stackA`
              have hGInA : (stackA.drop 4560).take 64 = m' ++ hpk := by
                have hM1 : (stackA.drop 4560).take 13 = (stack77.drop 4560).take 13 := by
                  rw [applyWritesRev_disjoint bases stack78 w78a (hLen78.symm ▸ hV78a) (by
                        simp only [wlogDisjoint, List.all_eq_true] at hD78a_m ⊢
                        intro e he; have := hD78a_m e he; unfold disjointRange at this ⊢
                        simp only [Bool.or_eq_true, Nat.ble_eq] at this ⊢; omega),
                      applyWritesRev_disjoint bases stack77 w77 (hLen77.symm ▸ hV77) hD77_m]
                have hM2 : (stackA.drop 4573).take 16 = (stack78.drop 4573).take 16 := by
                  refine applyWritesRev_disjoint bases stack78 w78a (hLen78.symm ▸ hV78a) ?_
                  simp only [wlogDisjoint, List.all_eq_true] at hD78a_m ⊢
                  intro e he; have := hD78a_m e he; unfold disjointRange at this ⊢
                  simp only [Bool.or_eq_true, Nat.ble_eq] at this ⊢; omega
                have hS1 := applyWritesRev_seq bases stack0 w76 (hLen0.symm ▸ hV76) 4560 (List.replicate 13 1) _ hM76
                have hS2 := applyWritesRev_seq bases stack77 w77 (hLen77.symm ▸ hV77) 4573 (List.replicate 16 1) _ hM77
                have hS3 := applyWritesRev_seq bases stack78 w78a (hLen78.symm ▸ hV78a) 4589 [1, 1, 1] _ hM78a
                have hS4 : (stackA.drop 4592).take 16 = leBytes128 hpk0 := by
                  rw [applyWritesRev_disjoint bases stack78 w78a (hLen78.symm ▸ hV78a) hD78a_h]
                  simpa using applyWritesRev_seq bases stack77 w77 (hLen77.symm ▸ hV77) 4592 [16] _ hHpk77
                have hS5 : (stackA.drop 4608).take 16 = leBytes128 hpk1 := by
                  simpa using applyWritesRev_seq bases stack78 w78a (hLen78.symm ▸ hV78a) 4608 [16] _ hHpk78a
                have hM32 : (stackA.drop 4560).take 32 = m' := by
                  have hC := slice_concat (slice_concat (hM1.trans hS1) (hM2.trans hS2)) hS3
                  rw [← list_getD_take32 m' hMLen]
                  have hR13 : List.range 13 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := rfl
                  have hR16 : List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := rfl
                  have hR32 : List.range 32 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
                    16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := rfl
                  rw [hR13, hR16] at hC; rw [hR32]
                  dsimp only [List.map, List.cons_append, List.nil_append] at hC ⊢
                  simp only [mByte, bv_trunc8_zext64] at hC ⊢
                  exact hC
                have hH32 : (stackA.drop 4592).take 32 = hpk := by
                  rw [← hHpkCat]; exact slice_concat hS4 hS5
                exact slice_concat hM32 hH32
              -- Descriptor at `[22528..22560)` in `stackA`
              have hDesc18 : (stackA.drop 22528).take 32 =
                  keccakSlicePairBytes (ab 0 + 4560#64) 64 (ab 0 + 4560#64) 64 := by
                rw [applyWritesRev_disjoint bases stack78 w78a (hLen78.symm ▸ hV78a) hD78a_d]
                simpa [bases, phase4Bases] using
                  applyWritesRev_seq bases stack77 w77 (hLen77.symm ▸ hV77) 22528 [8, 8, 8, 8] _ hDesc77
              -- Call 1 (`b78` op 35): `keccak2<72, 0x06>` (`sym 18`, `ccId 1`)
              rw [List.map_cons]; dsimp only [evalPromotedOps]
              rw [envGetList_map_eval, hCall18Args]
              dsimp only [List.map, SymVal.eval, bases, phase4Bases]
              refine step_stack_keccak72 hCalls hAb hLenA (by simp [hMLen, hHpkLen]) hGInA hDesc18 fun r18 => ?_
              · set stackB := updateBytes (updateBytes stackA 5808 gOut) 11984 gOut
                have hLenB : stackB.length = 25792 := by
                  have h1 : (updateBytes stackA 5808 gOut).length = 25792 := by
                    rw [updateBytes_length (by omega), hLenA]
                  rw [updateBytes_length (by omega), h1]
                have hPresB : ∀ idx < 25792, ¬ hashDeserWritten idx → stackB[idx]? = stack0[idx]? := by
                  intro idx hI hNW
                  have h1 : (updateBytes stackA 5808 gOut).length = 25792 := by
                    rw [updateBytes_length (by omega), hLenA]
                  rw [updateBytes_getElem?_outside (by omega) (by unfold hashDeserWritten at hNW; omega),
                      updateBytes_getElem?_outside (by omega) (by unfold hashDeserWritten at hNW; omega)]
                  exact hPresA idx hI hNW
                have hGOutB : (stackB.drop 5808).take 64 = gOut := by
                  rw [updateBytes_slice_disjoint_left (by rw [updateBytes_length (by omega), hLenA]; omega) (by omega),
                      updateBytes_slice_eq hGOutLen (by omega)]
                have hMSpillB : (stackB.drop 8).take 128 = hashDeserMSpillBytes m' := by
                  rw [updateBytes_slice_disjoint_left (by rw [updateBytes_length (by omega), hLenA]; omega) (by omega),
                      updateBytes_slice_disjoint_left (by omega) (by omega), hMSpillA]
                have hGInB : (stackB.drop 4560).take 64 = m' ++ hpk := by
                  rw [updateBytes_slice_disjoint_left (by rw [updateBytes_length (by omega), hLenA]; omega) (by omega),
                      updateBytes_slice_disjoint_left (by omega) (by omega), hGInA]
                -- Now run the remaining 5 segments + 4 calls of b78!
                have hRd1_B : ∀ w off sv, b78PostRd g0 g1 g2 g3 z0 z1 1 w off = some sv →
                    0 + off + w.bytes ≤ dkBs.length ∧
                    Val.decodeLE w ((dkBs.drop (0 + off)).take w.bytes) = sv.eval bases := by
                  intro w off sv h
                  cases w <;> simp only [b78PostRd] at h <;> try cases h
                  split at h
                  · rename_i hOff; simp only [beq_iff_eq] at hOff; subst hOff; cases h
                    refine ⟨by simp [MemW.bytes]; omega, ?_⟩; rw [Nat.zero_add]; exact val_decodeLE_w128_slice dkBs 2368
                  · split at h
                    · rename_i hOff; simp only [beq_iff_eq] at hOff; subst hOff; cases h
                      refine ⟨by simp [MemW.bytes]; omega, ?_⟩; rw [Nat.zero_add]; exact val_decodeLE_w128_slice dkBs 2384
                    · cases h
                have hRd0_B : ∀ (stk : List (BitVec 8)),
                    stk.length = 25792 →
                    (stk.drop 2048).take 8 = leBytes64 (dkPtr + 2368#64) →
                    (stk.drop 5808).take 64 = gOut →
                    ∀ w off sv, b78PostRd g0 g1 g2 g3 z0 z1 0 w off = some sv →
                      off + w.bytes ≤ 25792 ∧ Val.decodeLE w ((stk.drop off).take w.bytes) = sv.eval bases := by
                  intro stk hSL hZP hGO w off sv h
                  cases w <;> simp only [b78PostRd] at h <;> try cases h
                  · split at h
                    · rename_i hOff; simp only [beq_iff_eq] at hOff; subst hOff; cases h
                      refine ⟨by decide, ?_⟩; rw [hZP, val_decodeLE_leBytes64]; rfl
                    · cases h
                  · split at h
                    · rename_i hOff; simp only [beq_iff_eq] at hOff; subst hOff; cases h
                      refine ⟨by decide, ?_⟩
                      have hS := drop_take_subslice (bs := stk) (o1 := 5808) (l1 := 64) (o2 := 0) (l2 := 16) (by omega)
                      rw [hGO] at hS; rw [← hS]; exact val_decodeLE_w128_slice gOut 0
                    · split at h
                      · rename_i hOff; simp only [beq_iff_eq] at hOff; subst hOff; cases h
                        refine ⟨by decide, ?_⟩
                        have hS := drop_take_subslice (bs := stk) (o1 := 5808) (l1 := 64) (o2 := 16) (l2 := 16) (by omega)
                        rw [hGO] at hS; rw [← hS]; exact val_decodeLE_w128_slice gOut 16
                      · split at h
                        · rename_i hOff; simp only [beq_iff_eq] at hOff; subst hOff; cases h
                          refine ⟨by decide, ?_⟩
                          have hS := drop_take_subslice (bs := stk) (o1 := 5808) (l1 := 64) (o2 := 32) (l2 := 16) (by omega)
                          rw [hGO] at hS; rw [← hS]; exact val_decodeLE_w128_slice gOut 32
                        · split at h
                          · rename_i hOff; simp only [beq_iff_eq] at hOff; subst hOff; cases h
                            refine ⟨by decide, ?_⟩
                            have hS := drop_take_subslice (bs := stk) (o1 := 5808) (l1 := 64) (o2 := 48) (l2 := 16) (by omega)
                            rw [hGO] at hS; rw [← hS]; exact val_decodeLE_w128_slice gOut 48
                          · cases h
                have hZPtrB : (stackB.drop 2048).take 8 = leBytes64 (dkPtr + 2368#64) := by
                  rw [slice_eq_of_getElem? (fun j hj => hPresB (2048 + j) (by omega) (by unfold hashDeserWritten; omega)), hZPtr]
                -- Extract b78RestRun components once for arbitrary `r1a r0 r19 r1b`
                -- Segment 1 (`ops.drop 36 |>.take 24`) -> Call 1 (`memset 12016 0 1088`)
                have hEvR0 := b78_rest_eval_ok bases mByte hpk0 hpk1 g0 g1 g2 g3 z0 z1
                  r18 (.int .w64 (ab 0 + 12016#64)) (.int .w64 (ab 0 + 4720#64)) (.int .w64 0#64)
                  (.int .w64 (ab 0 + 12496#64))
                dsimp only [b78RestRun] at hEvR0
                simp only [hS78a] at hEvR0
                cases hS78b : stepLogOpsFast (b78PostRd g0 g1 g2 g3 z0 z1) (((decapsBlk 78).ops.drop 36).take 24)
                    (.val r18 :: e78a) [] with
                | none => simp only [hS78b] at hEvR0
                | some p1 =>
                    rcases p1 with ⟨e1, w1⟩
                    simp only [hS78b] at hEvR0
                    cases hS78c : stepLogOpsFast (b78PostRd g0 g1 g2 g3 z0 z1) (((decapsBlk 78).ops.drop 61).take 18)
                        (.val (.int .w64 (ab 0 + 12016#64)) :: e1) [] with
                    | none => simp only [hS78c] at hEvR0
                    | some p2 =>
                        rcases p2 with ⟨e2, w2⟩
                        simp only [hS78c] at hEvR0
                        cases hS78d : stepLogOpsFast noRd (((decapsBlk 78).ops.drop 80).take 32)
                            (.val (.int .w64 (ab 0 + 4720#64)) :: e2) [] with
                        | none => simp only [hS78d] at hEvR0
                        | some p3 =>
                            rcases p3 with ⟨e3, w3⟩
                            simp only [hS78d] at hEvR0
                            have hSeg1 :
                                wlogValid 25792 w1 = true ∧
                                w1.all (fun e => inWrittenBool e.off e.w.bytes) = true ∧
                                w1.all (fun e => Nat.ble 4624 e.off && Nat.ble (e.off + e.w.bytes) 4688) = true ∧
                                wlogSeqBytes bases w1 4624 [16, 16, 16, 16] =
                                  some (leBytes128 g0 ++ leBytes128 g1 ++ leBytes128 g2 ++ leBytes128 g3) ∧
                                [14, 8, 6].map (symEnvGet e1) =
                                  [.ptr 0 12016, .val (.int .w64 0#64), .val (.int .w64 1088#64)] ∧
                                wlogValid 25792 w2 = true ∧
                                w2.all (fun e => inWrittenBool e.off e.w.bytes) = true ∧
                                w2.all (fun e => Nat.ble 4688 e.off && Nat.ble (e.off + e.w.bytes) 4720) = true ∧
                                wlogSeqBytes bases w2 4688 [16, 16] = some (leBytes128 z0 ++ leBytes128 z1) ∧
                                [2, 12, 8].map (symEnvGet e2) =
                                  [.ptr 0 4720, .ptr 0 3472, .val (.int .w64 1088#64)] ∧
                                wlogValid 25792 w3 = true ∧
                                w3.all (fun e => inWrittenBool e.off e.w.bytes) = true ∧
                                wlogDisjoint 8 128 w3 = true ∧
                                wlogDisjoint 4560 1248 w3 = true ∧
                                wlogSeqBytes bases w3 11984 [8, 8, 8, 8] =
                                  some (keccakSlicePairBytes (bases 0 + 4688#64) 1120 (bases 0 + 4688#64) 1120) ∧
                                [18, 15, 11, 13, 9].map (symEnvGet e3) =
                                  [.ptr 0 11984, .ptr 0 25744, .val (.int .w64 32#64),
                                   .ptr 0 5808, .val (.int .w64 32#64)] := by
                              cases h4 : stepLogOpsFast noRd (((decapsBlk 78).ops.drop 113).take 17)
                                  (.val (.int .w64 0#64) :: e3) [] with
                              | none => simp only [h4] at hEvR0
                              | some p4 =>
                                  rcases p4 with ⟨e4, w4⟩; simp only [h4] at hEvR0
                                  cases h5 : stepLogOpsFast noRd ((decapsBlk 78).ops.drop 131)
                                      (.val (.int .w64 (ab 0 + 12496#64)) :: e4) [] with
                                  | none => simp only [h5] at hEvR0
                                  | some p5 =>
                                      rcases p5 with ⟨e5, w5⟩; simp only [h5] at hEvR0
                                      exact ⟨hEvR0.1, hEvR0.2.1, hEvR0.2.2.1, hEvR0.2.2.2.1, hEvR0.2.2.2.2.1,
                                             hEvR0.2.2.2.2.2.1, hEvR0.2.2.2.2.2.2.1, hEvR0.2.2.2.2.2.2.2.1,
                                             hEvR0.2.2.2.2.2.2.2.2.1, hEvR0.2.2.2.2.2.2.2.2.2.1,
                                             hEvR0.2.2.2.2.2.2.2.2.2.2.1, hEvR0.2.2.2.2.2.2.2.2.2.2.2.1,
                                             hEvR0.2.2.2.2.2.2.2.2.2.2.2.2.1, hEvR0.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                                             hEvR0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hEvR0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
                            rcases hSeg1 with ⟨hV1, hW1, hIn1, hGOut1, hCall1aArgs,
                              hV2, hW2, hIn2, hZ2, hCall0Args,
                              hV3, hW3, hD3_m, hD3_g, hDesc19, hCall19Args⟩
                            -- Step Segment 1
                            rw [b78_ops_split1, List.map_append]
                            have hEnv18 : [r18].reverse ++ e78a.map (SymVal.eval bases) =
                                (.val r18 :: e78a).map (SymVal.eval bases) := rfl
                            rw [hEnv18]
                            refine arm64WpFuncM_of_stepLogOpsFast (dkOff := 0) hB0 hB1 hLenB (by omega)
                              (hRd0_B stackB hLenB hZPtrB hGOutB) hRd1_B hS78b ?_
                            set stackC := applyWritesRev bases stackB w1
                            have hLenC : stackC.length = 25792 := by
                              simpa [hLenB] using applyWritesRev_length bases stackB w1 (hLenB.symm ▸ hV1)
                            have hPresC_out := applyWritesRev_preserved_outside bases stackB w1 (hLenB.symm ▸ hV1) hIn1
                            have hPresC : ∀ idx < 25792, ¬ hashDeserWritten idx → stackC[idx]? = stack0[idx]? := by
                              intro idx hI hNW
                              exact (applyWritesRev_preserved bases stackB w1 (hLenB.symm ▸ hV1) hW1 idx (by omega) hNW).trans
                                (hPresB idx hI hNW)
                            have hGOutC : (stackC.drop 4624).take 64 = gOut := by
                              rw [← hGCat]
                              simpa using applyWritesRev_seq bases stackB w1 (hLenB.symm ▸ hV1) 4624 [16, 16, 16, 16] _ hGOut1
                            have hMSpillC : (stackC.drop 8).take 128 = hashDeserMSpillBytes m' := by
                              rw [slice_eq_of_getElem? (fun j hj => hPresC_out (8 + j) (by omega) (by omega)), hMSpillB]
                            have hGInC : (stackC.drop 4560).take 64 = m' ++ hpk := by
                              rw [slice_eq_of_getElem? (fun j hj => hPresC_out (4560 + j) (by omega) (by omega)), hGInB]
                            -- Call 2 (`b78` op 60): `memset(ab 0 + 12016, 0, 1088)`
                            rw [List.map_cons]; dsimp only [evalPromotedOps]
                            rw [envGetList_map_eval, hCall1aArgs]
                            dsimp only [List.map, SymVal.eval, bases, phase4Bases]
                            refine step_stack_memset (o := 12016) (n := 1088) hCalls hAb hLenC (by omega) ?_
                            set stackD := updateBytes stackC 12016 (List.replicate 1088 0#8)
                            have hLenD : stackD.length = 25792 := by
                              rw [updateBytes_length (by simp [hLenC]), hLenC]
                            have hPresD : ∀ idx < 25792, ¬ hashDeserWritten idx → stackD[idx]? = stack0[idx]? := by
                              intro idx hI hNW
                              rw [updateBytes_getElem?_outside (by simp [hLenC]) (by simp; unfold hashDeserWritten at hNW; omega)]
                              exact hPresC idx hI hNW
                            have hMSpillD : (stackD.drop 8).take 128 = hashDeserMSpillBytes m' := by
                              rw [updateBytes_slice_disjoint_left (by omega) (by omega), hMSpillC]
                            have hGInD : (stackD.drop 4560).take 64 = m' ++ hpk := by
                              rw [updateBytes_slice_disjoint_left (by omega) (by omega), hGInC]
                            have hGOutD : (stackD.drop 4624).take 64 = gOut := by
                              rw [updateBytes_slice_disjoint_left (by omega) (by omega), hGOutC]
                            have hZPtrD : (stackD.drop 2048).take 8 = leBytes64 (dkPtr + 2368#64) := by
                              rw [slice_eq_of_getElem? (fun j hj => hPresD (2048 + j) (by omega) (by unfold hashDeserWritten; omega)), hZPtr]
                            have hGOut5808D : (stackD.drop 5808).take 64 = gOut := by
                              rw [updateBytes_slice_disjoint_left (by omega) (by omega),
                                  slice_eq_of_getElem? (fun j hj => hPresC_out (5808 + j) (by omega) (by omega)), hGOutB]
                            -- Segment 2 (`ops.drop 61 |>.take 18`) -> Call 0 (`memcpy 4720 3472 1088`)
                            rw [b78_ops_split2, List.map_append]
                            have hEnv1a : [.int .w64 (ab 0 + 12016#64)].reverse ++ e1.map (SymVal.eval bases) =
                                (.val (.int .w64 (ab 0 + 12016#64)) :: e1).map (SymVal.eval bases) := rfl
                            rw [hEnv1a]
                            refine arm64WpFuncM_of_stepLogOpsFast (dkOff := 0) hB0 hB1 hLenD (by omega)
                              (hRd0_B stackD hLenD hZPtrD hGOut5808D) hRd1_B hS78c ?_
                            set stackE := applyWritesRev bases stackD w2
                            have hLenE : stackE.length = 25792 := by
                              simpa [hLenD] using applyWritesRev_length bases stackD w2 (hLenD.symm ▸ hV2)
                            have hPresE_out := applyWritesRev_preserved_outside bases stackD w2 (hLenD.symm ▸ hV2) hIn2
                            have hPresE : ∀ idx < 25792, ¬ hashDeserWritten idx → stackE[idx]? = stack0[idx]? := by
                              intro idx hI hNW
                              exact (applyWritesRev_preserved bases stackD w2 (hLenD.symm ▸ hV2) hW2 idx (by omega) hNW).trans
                                (hPresD idx hI hNW)
                            have hZE : (stackE.drop 4688).take 32 = z := by
                              rw [← hZCat]
                              simpa using applyWritesRev_seq bases stackD w2 (hLenD.symm ▸ hV2) 4688 [16, 16] _ hZ2
                            have hCtE : (stackE.drop 3472).take 1088 = ctBs := by
                              rw [slice_eq_of_getElem? (fun j hj => hPresE (3472 + j) (by omega) (by unfold hashDeserWritten; omega)), hCt3472]
                            have hMSpillE : (stackE.drop 8).take 128 = hashDeserMSpillBytes m' := by
                              rw [slice_eq_of_getElem? (fun j hj => hPresE_out (8 + j) (by omega) (by omega)), hMSpillD]
                            have hGInE : (stackE.drop 4560).take 64 = m' ++ hpk := by
                              rw [slice_eq_of_getElem? (fun j hj => hPresE_out (4560 + j) (by omega) (by omega)), hGInD]
                            have hGOutE : (stackE.drop 4624).take 64 = gOut := by
                              rw [slice_eq_of_getElem? (fun j hj => hPresE_out (4624 + j) (by omega) (by omega)), hGOutD]
                            -- Call 3 (`b78` op 79): `memcpy(ab 0 + 4720, ab 0 + 3472, 1088)`
                            rw [List.map_cons]; dsimp only [evalPromotedOps]
                            rw [envGetList_map_eval, hCall0Args]
                            dsimp only [List.map, SymVal.eval, bases, phase4Bases]
                            refine step_stack_memcpy_fwd (oSrc := 3472) (oDst := 4720) (n := 1088)
                              hCalls hAb hLenE (by omega) (by omega) hCtE hCtLen ?_
                            set stackF := updateBytes stackE 4720 ctBs
                            have hLenF : stackF.length = 25792 := by
                              rw [updateBytes_length (by omega), hLenE]
                            have hPresF : ∀ idx < 25792, ¬ hashDeserWritten idx → stackF[idx]? = stack0[idx]? := by
                              intro idx hI hNW
                              rw [updateBytes_getElem?_outside (by omega) (by unfold hashDeserWritten at hNW; omega)]
                              exact hPresE idx hI hNW
                            have hJInF : (stackF.drop 4688).take 1120 = z ++ ctBs := by
                              have h1 : (stackF.drop 4688).take 32 = z := by
                                rw [updateBytes_slice_disjoint_left (by omega) (by omega), hZE]
                              have h2 : (stackF.drop 4720).take 1088 = ctBs :=
                                updateBytes_slice_eq hCtLen (by omega)
                              exact slice_concat h1 h2
                            have hMSpillF : (stackF.drop 8).take 128 = hashDeserMSpillBytes m' := by
                              rw [updateBytes_slice_disjoint_left (by omega) (by omega), hMSpillE]
                            have hGInF : (stackF.drop 4560).take 64 = m' ++ hpk := by
                              rw [updateBytes_slice_disjoint_left (by omega) (by omega), hGInE]
                            have hGOutF : (stackF.drop 4624).take 64 = gOut := by
                              rw [updateBytes_slice_disjoint_left (by omega) (by omega), hGOutE]
                            -- Segment 3 (`ops.drop 80 |>.take 32`) -> Call 19 (`keccak2<136, 0x1f>`)
                            have hNoRd0 : ∀ (stk : List (BitVec 8)) w off sv, noRd 0 w off = some sv →
                                off + w.bytes ≤ 25792 ∧ Val.decodeLE w ((stk.drop off).take w.bytes) = sv.eval bases := by
                              intro _ _ _ _ h; cases h
                            have hNoRd1 : ∀ w off sv, noRd 1 w off = some sv →
                                0 + off + w.bytes ≤ dkBs.length ∧
                                Val.decodeLE w ((dkBs.drop (0 + off)).take w.bytes) = sv.eval bases := by
                              intro _ _ _ h; cases h
                            rw [b78_ops_split3, List.map_append]
                            have hEnv0 : [.int .w64 (ab 0 + 4720#64)].reverse ++ e2.map (SymVal.eval bases) =
                                (.val (.int .w64 (ab 0 + 4720#64)) :: e2).map (SymVal.eval bases) := rfl
                            rw [hEnv0]
                            refine arm64WpFuncM_of_stepLogOpsFast (dkOff := 0) hB0 hB1 hLenF (by omega)
                              (hNoRd0 stackF) hNoRd1 hS78d ?_
                            set stackG := applyWritesRev bases stackF w3
                            have hLenG : stackG.length = 25792 := by
                              simpa [hLenF] using applyWritesRev_length bases stackF w3 (hLenF.symm ▸ hV3)
                            have hPresG : ∀ idx < 25792, ¬ hashDeserWritten idx → stackG[idx]? = stack0[idx]? := by
                              intro idx hI hNW
                              exact (applyWritesRev_preserved bases stackF w3 (hLenF.symm ▸ hV3) hW3 idx (by omega) hNW).trans
                                (hPresF idx hI hNW)
                            have hMSpillG : (stackG.drop 8).take 128 = hashDeserMSpillBytes m' := by
                              rw [applyWritesRev_disjoint bases stackF w3 (hLenF.symm ▸ hV3) hD3_m, hMSpillF]
                            have hDisjG_sub : ∀ o l, 4560 ≤ o → o + l ≤ 5808 → wlogDisjoint o l w3 = true := by
                              intro o l ho1 ho2
                              simp only [wlogDisjoint, List.all_eq_true] at hD3_g ⊢
                              intro e he; have := hD3_g e he; unfold disjointRange at this ⊢
                              simp only [Bool.or_eq_true, Nat.ble_eq] at this ⊢; omega
                            have hGInG : (stackG.drop 4560).take 64 = m' ++ hpk := by
                              rw [applyWritesRev_disjoint bases stackF w3 (hLenF.symm ▸ hV3) (hDisjG_sub _ _ (by omega) (by omega)), hGInF]
                            have hGOutG : (stackG.drop 4624).take 64 = gOut := by
                              rw [applyWritesRev_disjoint bases stackF w3 (hLenF.symm ▸ hV3) (hDisjG_sub _ _ (by omega) (by omega)), hGOutF]
                            have hJInG : (stackG.drop 4688).take 1120 = z ++ ctBs := by
                              rw [applyWritesRev_disjoint bases stackF w3 (hLenF.symm ▸ hV3) (hDisjG_sub _ _ (by omega) (by omega)), hJInF]
                            have hDesc19G : (stackG.drop 11984).take 32 =
                                keccakSlicePairBytes (ab 0 + 4688#64) 1120 (ab 0 + 4688#64) 1120 := by
                              simpa [bases, phase4Bases] using
                                applyWritesRev_seq bases stackF w3 (hLenF.symm ▸ hV3) 11984 [8, 8, 8, 8] _ hDesc19
                            -- Call 4 (`b78` op 112): `keccak2<136, 0x1f>` (`sym 19`, `ccId 3`)
                            rw [List.map_cons]; dsimp only [evalPromotedOps]
                            rw [envGetList_map_eval, hCall19Args]
                            dsimp only [List.map, SymVal.eval, bases, phase4Bases]
                            refine step_stack_keccak1f32 hCalls hAb hLenG (by simp [hZLen, hCtLen]) hJInG hDesc19G fun r19 => ?_
                            let kRej := shake256List 32 (z ++ ctBs)
                            have hKRejLen : kRej.length = 32 := shake256List_length 32 _
                            set stackH := updateBytes (updateBytes stackG 5808 kRej) 25744 kRej
                            have hLenH1 : (updateBytes stackG 5808 kRej).length = 25792 := by
                              rw [updateBytes_length (by omega), hLenG]
                            have hLenH : stackH.length = 25792 := by
                              rw [updateBytes_length (by omega), hLenH1]
                            have hPresH : ∀ idx < 25792, ¬ hashDeserWritten idx → stackH[idx]? = stack0[idx]? := by
                              intro idx hI hNW
                              rw [updateBytes_getElem?_outside (by omega) (by unfold hashDeserWritten at hNW; omega),
                                  updateBytes_getElem?_outside (by omega) (by unfold hashDeserWritten at hNW; omega)]
                              exact hPresG idx hI hNW
                            have hMSpillH : (stackH.drop 8).take 128 = hashDeserMSpillBytes m' := by
                              rw [updateBytes_slice_disjoint_left (by omega) (by omega),
                                  updateBytes_slice_disjoint_left (by omega) (by omega), hMSpillG]
                            have hGInH : (stackH.drop 4560).take 64 = m' ++ hpk := by
                              rw [updateBytes_slice_disjoint_left (by omega) (by omega),
                                  updateBytes_slice_disjoint_left (by omega) (by omega), hGInG]
                            have hGOutH : (stackH.drop 4624).take 64 = gOut := by
                              rw [updateBytes_slice_disjoint_left (by omega) (by omega),
                                  updateBytes_slice_disjoint_left (by omega) (by omega), hGOutG]
                            have hJInH : (stackH.drop 4688).take 1120 = z ++ ctBs := by
                              rw [updateBytes_slice_disjoint_left (by omega) (by omega),
                                  updateBytes_slice_disjoint_left (by omega) (by omega), hJInG]
                            have hKRejH : (stackH.drop 25744).take 32 = kRej :=
                              updateBytes_slice_eq hKRejLen (by omega)
                            -- Segment 4 (`ops.drop 113 |>.take 17`) + Segment 5 (`ops.drop 131`) with actual `r19`!
                            have hEvR1 := b78_rest_eval_ok bases mByte hpk0 hpk1 g0 g1 g2 g3 z0 z1
                              r18 (.int .w64 (ab 0 + 12016#64)) (.int .w64 (ab 0 + 4720#64)) r19
                              (.int .w64 (ab 0 + 12496#64))
                            dsimp only [b78RestRun] at hEvR1
                            simp only [hS78a, hS78b, hS78c, hS78d] at hEvR1
                            cases hS78e : stepLogOpsFast noRd (((decapsBlk 78).ops.drop 113).take 17)
                                (.val r19 :: e3) [] with
                            | none => simp only [hS78e] at hEvR1
                            | some p4 =>
                                rcases p4 with ⟨e4, w4⟩; simp only [hS78e] at hEvR1
                                cases hS78f : stepLogOpsFast noRd ((decapsBlk 78).ops.drop 131)
                                    (.val (.int .w64 (ab 0 + 12496#64)) :: e4) [] with
                                | none => simp only [hS78f] at hEvR1
                                | some p5 =>
                                    rcases p5 with ⟨e5, w5⟩; simp only [hS78f] at hEvR1
                                    have ⟨hV4, hW4, hD4_m, hD4_g, hD4_k, hPtr240_w, hZero18128_w, hCall1bArgs, hW5Nil, hB79Args⟩ :
                                        wlogValid 25792 w4 = true ∧
                                        w4.all (fun e => inWrittenBool e.off e.w.bytes) = true ∧
                                        wlogDisjoint 8 128 w4 = true ∧
                                        wlogDisjoint 4560 1248 w4 = true ∧
                                        wlogDisjoint 25744 32 w4 = true ∧
                                        wlogSeqBytes bases w4 240 [8] = some (leBytes64 (bases 0 + 13520#64)) ∧
                                        wlogSeqBytes bases w4 18128 [16, 16] = some (leBytes128 0#128 ++ leBytes128 0#128) ∧
                                        [9, 5, 3].map (symEnvGet e4) =
                                          [.ptr 0 12496, .val (.int .w64 0#64), .val (.int .w64 5632#64)] ∧
                                        w5 = [] ∧
                                        [116, 115, 114, 113, 112, 111, 1, 0].map (symEnvGet e5) =
                                          [.ptr 0 5808, .ptr 2 0, .ptr 1 384, .ptr 0 21096, .ptr 0 20832, .ptr 0 25856,
                                           .val (.v128 0#128), .val (.v128 0#128)] :=
                                      hEvR1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                                    rw [b78_ops_split4, List.map_append]
                                    have hEnv19 : [r19].reverse ++ e3.map (SymVal.eval bases) =
                                        (.val r19 :: e3).map (SymVal.eval bases) := rfl
                                    rw [hEnv19]
                                    refine arm64WpFuncM_of_stepLogOpsFast (dkOff := 0) hB0 hB1 hLenH (by omega)
                                      (hNoRd0 stackH) hNoRd1 hS78e ?_
                                    set stackI := applyWritesRev bases stackH w4
                                    have hLenI : stackI.length = 25792 := by
                                      simpa [hLenH] using applyWritesRev_length bases stackH w4 (hLenH.symm ▸ hV4)
                                    have hPresI : ∀ idx < 25792, ¬ hashDeserWritten idx → stackI[idx]? = stack0[idx]? := by
                                      intro idx hI hNW
                                      exact (applyWritesRev_preserved bases stackH w4 (hLenH.symm ▸ hV4) hW4 idx (by omega) hNW).trans
                                        (hPresH idx hI hNW)
                                    have hMSpillI : (stackI.drop 8).take 128 = hashDeserMSpillBytes m' := by
                                      rw [applyWritesRev_disjoint bases stackH w4 (hLenH.symm ▸ hV4) hD4_m, hMSpillH]
                                    have hDisjI_sub : ∀ o l, 4560 ≤ o → o + l ≤ 5808 → wlogDisjoint o l w4 = true := by
                                      intro o l ho1 ho2
                                      simp only [wlogDisjoint, List.all_eq_true] at hD4_g ⊢
                                      intro e he; have := hD4_g e he; unfold disjointRange at this ⊢
                                      simp only [Bool.or_eq_true, Nat.ble_eq] at this ⊢; omega
                                    have hGInI : (stackI.drop 4560).take 64 = m' ++ hpk := by
                                      rw [applyWritesRev_disjoint bases stackH w4 (hLenH.symm ▸ hV4) (hDisjI_sub _ _ (by omega) (by omega)), hGInH]
                                    have hGOutI : (stackI.drop 4624).take 64 = gOut := by
                                      rw [applyWritesRev_disjoint bases stackH w4 (hLenH.symm ▸ hV4) (hDisjI_sub _ _ (by omega) (by omega)), hGOutH]
                                    have hJInI : (stackI.drop 4688).take 1120 = z ++ ctBs := by
                                      rw [applyWritesRev_disjoint bases stackH w4 (hLenH.symm ▸ hV4) (hDisjI_sub _ _ (by omega) (by omega)), hJInH]
                                    have hKRejI : (stackI.drop 25744).take 32 = kRej := by
                                      rw [applyWritesRev_disjoint bases stackH w4 (hLenH.symm ▸ hV4) hD4_k, hKRejH]
                                    have hPtr240I : (stackI.drop 240).take 8 = leBytes64 (ab 0 + 13520#64) := by
                                      simpa [bases, phase4Bases] using
                                        applyWritesRev_seq bases stackH w4 (hLenH.symm ▸ hV4) 240 [8] _ hPtr240_w
                                    have hZero18128I : (stackI.drop 18128).take 32 = List.replicate 32 0#8 := by
                                      have hZ := applyWritesRev_seq bases stackH w4 (hLenH.symm ▸ hV4) 18128 [16, 16] _ hZero18128_w
                                      simpa [leBytes128_zero, replicate_concat] using hZ
                                    -- Call 5 (`b78` op 130): `memset(ab 0 + 12496, 0, 5632)`
                                    rw [List.map_cons]; dsimp only [evalPromotedOps]
                                    rw [envGetList_map_eval, hCall1bArgs]
                                    dsimp only [List.map, SymVal.eval, bases, phase4Bases]
                                    refine step_stack_memset (o := 12496) (n := 5632) hCalls hAb hLenI (by omega) ?_
                                    set stack79 := updateBytes stackI 12496 (List.replicate 5632 0#8)
                                    have hRep5632 : (List.replicate 5632 (0#8 : BitVec 8)).length = 5632 := List.length_replicate
                                    have hLen79 : stack79.length = 25792 := by
                                      rw [updateBytes_length (by omega), hLenI]
                                    have hPres79 : ∀ idx < 25792, ¬ hashDeserWritten idx → stack79[idx]? = stack0[idx]? := by
                                      intro idx hI hNW
                                      rw [updateBytes_getElem?_outside (by omega) (by rw [hRep5632]; unfold hashDeserWritten at hNW; omega)]
                                      exact hPresI idx hI hNW
                                    have hMSpill79 : (stack79.drop 8).take 128 = hashDeserMSpillBytes m' := by
                                      rw [updateBytes_slice_disjoint_left (by omega) (by omega), hMSpillI]
                                    have hPtr240_79 : (stack79.drop 240).take 8 = leBytes64 (ab 0 + 13520#64) := by
                                      rw [updateBytes_slice_disjoint_left (by omega) (by omega), hPtr240I]
                                    have hGIn79 : (stack79.drop 4560).take 64 = m' ++ hpk := by
                                      rw [updateBytes_slice_disjoint_left (by omega) (by omega), hGInI]
                                    have hGOut79 : (stack79.drop 4624).take 64 = gOut := by
                                      rw [updateBytes_slice_disjoint_left (by omega) (by omega), hGOutI]
                                    have hKGood79 : (stack79.drop 4624).take 32 = gOut.take 32 := by
                                      have hS := drop_take_subslice (bs := stack79) (o1 := 4624) (l1 := 64) (o2 := 0) (l2 := 32) (by omega)
                                      simpa [hGOut79] using hS.symm
                                    have hCoins79 : (stack79.drop 4656).take 32 = gOut.drop 32 := by
                                      have hS := drop_take_subslice (bs := stack79) (o1 := 4624) (l1 := 64) (o2 := 32) (l2 := 32) (by omega)
                                      rw [hGOut79, List.take_of_length_le (by simp [hGOutLen])] at hS
                                      exact hS.symm
                                    have hJIn79 : (stack79.drop 4688).take 1120 = z ++ ctBs := by
                                      rw [updateBytes_slice_disjoint_left (by omega) (by omega), hJInI]
                                    have hZero79 : (stack79.drop 12496).take 5664 = List.replicate 5664 0#8 := by
                                      have hZ1 : (stack79.drop 12496).take 5632 = List.replicate 5632 0#8 :=
                                        updateBytes_slice_eq hRep5632 (by omega)
                                      have hZ2 : (stack79.drop 18128).take 32 = List.replicate 32 0#8 := by
                                        rw [updateBytes_slice_disjoint_right (by omega) (by omega), hZero18128I]
                                      exact (slice_concat hZ1 hZ2).trans (replicate_concat 0#8)
                                    have hKRej79 : (stack79.drop 25744).take 32 = kRej := by
                                      rw [updateBytes_slice_disjoint_right (by omega) (by omega), hKRejI]
                                    -- Segment 5 (`ops.drop 131`) -> `br 79`
                                    have hApp78f : ((decapsBlk 78).ops.drop 131).map PromotedOp.orig =
                                        ((decapsBlk 78).ops.drop 131).map PromotedOp.orig ++ [] :=
                                      (List.append_nil _).symm
                                    rw [hApp78f]
                                    have hEnv1b : [.int .w64 (ab 0 + 12496#64)].reverse ++ e4.map (SymVal.eval bases) =
                                        (.val (.int .w64 (ab 0 + 12496#64)) :: e4).map (SymVal.eval bases) := rfl
                                    rw [hEnv1b]
                                    refine arm64WpFuncM_of_stepLogOpsFast (dkOff := 0) hB0 hB1 hLen79 (by omega)
                                      (hNoRd0 stack79) hNoRd1 hS78f ?_
                                    rw [hW5Nil]; dsimp only [applyWritesRev, evalPromotedOps]
                                    rw [b78_term_eq]; dsimp only [evalPromotedTerm]; rw [arm64WpFuncM_ret]
                                    rw [envGetList_map_eval, hB79Args]
                                    simp only [List.map, SymVal.eval, bases, phase4Bases]
                                    exact hNext stack79 hLen79 hMSpill79 hPtr240_79 hGIn79 hKGood79 hCoins79
                                      hJIn79 hZero79 hKRej79 hPres79

/-! ## Section 4: Blocks `b79..b84 → b85` (`deserialize_12` for `pk_t[0..2]`) -/

private def deserShiftVec : BitVec 128 := 340261597812727650982291982701393870848#128

private def dup3329 : BitVec 128 :=
  dup8x16 (((3329#32 : BitVec 32).zeroExtend 64).truncate 16)

private theorem deserShiftVec_eq : deserShiftVec = dup4x32 0xfffc0000#32 := by decide

private theorem dup3329_eq : dup3329 = dup8x16 3329#16 := by decide

private theorem off3c0Atom_bytes_eq :
    libcrux_ml_kem_cst16_off3c0Atom.bytes = leBytes128 cst3b70Vec := by decide

private theorem simdIns32_eq_setSimdLane2 (vd : BitVec 128) (hi32 : BitVec 32) :
    simdIns32 vd 2 hi32 = Arm64.setSimdLane vd 32 2 ((hi32.zeroExtend 64).zeroExtend 128) := by
  unfold simdIns32 pack4x32 lane32 Arm64.setSimdLane
  bv_solve

/-- Exact hardware NEON formula evaluated by `b80`/`b82`/`b84` ops 2..37. -/
private def hwDeser12ModVec (lo64 : BitVec 64) (hi32 : BitVec 32) : BitVec 128 :=
  let vLoad := simdIns32 (lo64.zeroExtend 128) 2 hi32
  let vRaw := simdUshl8h (simdTbl16b vLoad cst3b70Vec) deserShiftVec &&& dup8x16 0x0fff#16
  simdAdd8h (simdCmhs8h vRaw dup3329 &&& dup8x16 0xf2ff#16) vRaw

private theorem hwDeser12ModVec_eq (lo64 : BitVec 64) (hi32 : BitVec 32) :
    hwDeser12ModVec lo64 hi32 = deser12ModVec (deser12RawVec lo64 hi32) := by
  unfold hwDeser12ModVec deser12ModVec deser12RawVec
  rw [simdIns32_eq_setSimdLane2, deserShiftVec_eq, dup3329_eq]; rfl

private theorem polyPairPrefixBytes_deser12Mod_eq {bs : List (BitVec 8)} (hbs : 384 ≤ bs.length) :
    polyPairPrefixBytes (deser12ModPairAt bs) 16 =
      poly16ToBytes ((byteDecodeMod 12 bs).map (BitVec.ofNat 16 ·)) := by
  have hSpec := (deser12ModPoly_spec hbs).1
  have hLen : (polyPairPrefixBytes (deser12ModPairAt bs) 16).length = 512 :=
    polyPairPrefixBytes_length _ _
  rw [← hSpec, poly16ToBytes_bytesToPoly16 hLen]

private theorem val_decodeLE_w64_slice (bs : List (BitVec 8)) (off : Nat) :
    Val.decodeLE .w64 ((bs.drop off).take 8) = .int .w64 (word64OfBytesLE ((bs.drop off).take 8) 0) :=
  rfl

private theorem val_decodeLE_w32_slice (bs : List (BitVec 8)) (off : Nat) :
    Val.decodeLE .w32 ((bs.drop off).take 4) = .int .w32 (word32OfBytesLE ((bs.drop off).take 4) 0) :=
  rfl

/-- Read oracle for `b79`, `b81`, `b83`: loads `cst3b70Vec` from `ab 0 + 2096`. -/
private def ro3c0Rd (bi : Nat) (w : MemW) (off : Nat) : Option SymVal :=
  match bi with
  | 0 => match w with | .w128 => if off == 2096 then some (.val (.v128 cst3b70Vec)) else none | _ => none
  | _ => none

/-- Read oracle for `b80`, `b82`, `b84` loop iterations: reads 24-byte chunk from buffer 1 at `0, 8, 12, 20`. -/
private def deserRd (lo0 lo1 : BitVec 64) (hi0 hi1 : BitVec 32)
    (bi : Nat) (w : MemW) (off : Nat) : Option SymVal :=
  match bi with
  | 1 =>
      match w with
      | .w64 =>
          if off == 0 then some (.val (.int .w64 lo0))
          else if off == 12 then some (.val (.int .w64 lo1))
          else none
      | .w32 =>
          if off == 8 then some (.val (.int .w32 hi0))
          else if off == 20 then some (.val (.int .w32 hi1))
          else none
      | _ => none
  | _ => none

private def deser12Tail5 : List Op :=
  [ .store .w128 21 1,
    .pure (.const .w64 16#64) [],
    .pure (.bin .add .w64) [22, 0],
    .store .w128 0 2,
    .pure .boolNot [16] ]

private theorem b79_term_eq :
    (decapsBlk 79).term = .br 80 [37, 33, 52, 51, 50, 49, 48, 47, 4, 42, 35, 40] := rfl
private theorem b80_term_eq :
    (decapsBlk 80).term =
      .condBr 0 80 [22, 27, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41] 81 [49, 48, 47, 46, 45, 42] := rfl
private theorem b81_term_eq :
    (decapsBlk 81).term = .br 82 [34, 32, 61, 59, 58, 57, 39, 40, 56, 45, 37] := rfl
private theorem b82_term_eq :
    (decapsBlk 82).term =
      .condBr 0 82 [22, 50, 49, 48, 47, 46, 45, 44, 29, 42, 41] 83 [50, 49, 48, 47, 46] := rfl
private theorem b83_term_eq :
    (decapsBlk 83).term = .br 84 [32, 60, 59, 58, 57, 56, 37, 38, 43, 35] := rfl
private theorem b84_term_eq :
    (decapsBlk 84).term =
      .condBr 0 84 [22, 29, 48, 47, 46, 45, 44, 43, 42, 41] 85 [48, 47, 46, 45] := rfl

private theorem b80_ops_split :
    (decapsBlk 80).ops = (decapsBlk 80).ops.take 38 ++ deser12Tail5 := rfl
private theorem b82_ops_split :
    (decapsBlk 82).ops = (decapsBlk 82).ops.take 38 ++ deser12Tail5 := rfl
private theorem b84_ops_split :
    (decapsBlk 84).ops = (decapsBlk 84).ops.take 38 ++ deser12Tail5 := rfl
private theorem b81_ops_split :
    (decapsBlk 81).ops =
      (decapsBlk 81).ops.take 11 ++ (.call 0 1 [5, 3, 7] :: (decapsBlk 81).ops.drop 12) := rfl
private theorem b83_ops_split :
    (decapsBlk 83).ops =
      (decapsBlk 83).ops.take 13 ++ (.call 0 1 [2, 5, 9] :: (decapsBlk 83).ops.drop 14) := rfl

/-- Shared 5-op tail stepper for `b80`, `b82`, `b84`: stores `v0` at `dstOff` and `v1` at `dstOff + 16`,
    computes `!eqFlag`, and pushes `[.bool (!eqFlag), .int .w64 (ab 0 + dstOff + 16), .int .w64 16#64]` onto `env`. -/
private theorem deser12_tail5_step {α : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {dkPtr : BitVec 64} {dqDk : Dfrac} {stk dkBs : List (BitVec 8)} {F : SepProp}
    {env : List Val} {regs : RegEnv} {dstOff : Nat} {v0 v1 : BitVec 128} {eqFlag : Bool}
    {k : List Val → RegEnv → FuncM α}
    (hLen : stk.length = 25792) (hDst : dstOff + 32 ≤ 25792)
    (hAddr : envGet env 21 = .int .w64 (ab 0 + BitVec.ofNat 64 dstOff))
    (hV0 : envGet env 1 = .v128 v0)
    (hV1 : envGet env 0 = .v128 v1)
    (hFlag : envGet env 14 = .bool eqFlag)
    (hCont :
      let stk' := updateBytes (updateBytes stk dstOff (leBytes128 v0)) (dstOff + 16) (leBytes128 v1)
      let env' := .bool (!eqFlag) :: .int .w64 (ab 0 + BitVec.ofNat 64 (dstOff + 16)) :: .int .w64 16#64 :: env
      (ptsTo (ab 0) .full stk' ∗ ptsTo dkPtr dqDk dkBs ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail (k env' regs)) :
    (ptsTo (ab 0) .full stk ∗ ptsTo dkPtr dqDk dkBs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (deser12Tail5.map PromotedOp.orig) env regs k) := by
  let stk1 := updateBytes stk dstOff (leBytes128 v0)
  let stk2 := updateBytes stk1 (dstOff + 16) (leBytes128 v1)
  let env' := .bool (!eqFlag) :: .int .w64 (ab 0 + BitVec.ofNat 64 (dstOff + 16)) :: .int .w64 16#64 :: env
  have hApp : deser12Tail5.map PromotedOp.orig = deser12Tail5.map PromotedOp.orig ++ [] := (List.append_nil _).symm
  rw [hApp, evalPromotedOps_append_bind]
  dsimp only [arm64WpFuncM]
  rw [wpFuncM_bind arm64V4Arch envCtx cfg (fun o _ => onExit o) Q Qtail]
  have hAddr16 : ab 0 + BitVec.ofNat 64 dstOff + 16#64 = ab 0 + BitVec.ofNat 64 (dstOff + 16) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  have hLen1 : stk1.length = 25792 := by
    dsimp only [stk1]; rw [updateBytes_length (by rw [AtomSep.Pure.leBytes128_length]; omega), hLen]
  have hReach : BufFuncMReaches
      [.init (ab 0) .full stk, .init dkPtr dqDk dkBs]
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (deser12Tail5.map PromotedOp.orig) env regs
        (fun e r => .ret (e, r)))
      (fun p m' => p = (env', regs) ∧ m' = [.init (ab 0) .full stk2, .init dkPtr dqDk dkBs]) := by
    dsimp only [deser12Tail5, List.map, evalPromotedOps]
    rw [hAddr, hV0]
    refine BufFuncMReaches.store_at (idx := 0) (cs' := [.init (ab 0) .full stk1]) rfl ?_ ?_
    · dsimp only [BufCell.write, stk1, Val.encodeLE, MemW.bytes]
      rw [bv64_add_sub_toNat (ab 0) dstOff (by omega), hLen]
      simp only [true_and, show 25792 ≤ 2 ^ 64 ∧ dstOff + 16 ≤ 25792 by omega, ↓reduceIte]
    · dsimp only [evalCorePureOp, envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, argAt, Val.asInt, evalBinOp, W.bits, Val.as64]
      dsimp only [envGet, List.getD] at hAddr hV1 hFlag
      rw [hAddr]
      simp only [↓reduceDIte]
      rw [hAddr16, hV1]
      refine BufFuncMReaches.store_at (idx := 0) (cs' := [.init (ab 0) .full stk2]) rfl ?_ ?_
      · dsimp only [BufCell.write, stk2, Val.encodeLE, MemW.bytes]
        rw [bv64_add_sub_toNat (ab 0) (dstOff + 16) (by omega), hLen1]
        simp only [true_and, show 25792 ≤ 2 ^ 64 ∧ dstOff + 16 + 16 ≤ 25792 by omega, ↓reduceIte]
      · dsimp only [evalCorePureOp, envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, argAt, Val.asBool]
        rw [hFlag]
        exact BufFuncMReaches.ret ⟨rfl, rfl⟩
  have hLift := wpFuncM_of_bufFuncMReaches (A := arm64V4Arch) envCtx cfg (fun o _ => onExit o)
    (F := F) (post := fun p => arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase [] p.1 p.2 k))
    (tailPost := Qtail) hReach (by
      intro ⟨e', r'⟩ m' ⟨hP, hM⟩
      cases hP; subst hM
      dsimp only [evalPromotedOps]
      refine Entails.trans ?_ hCont
      change (ptsTo (ab 0) .full stk2 ∗ (ptsTo dkPtr dqDk dkBs ∗ emp)) ∗ F ⊢ _
      sep_perm)
  refine Entails.trans ?_ hLift
  change _ ⊢ (ptsTo (ab 0) .full stk ∗ (ptsTo dkPtr dqDk dkBs ∗ emp)) ∗ F
  sep_perm

private theorem b79_eval_ok :
    match stepLogOpsFast ro3c0Rd (decapsBlk 79).ops
        ([SymVal.ptr 0 5808, .ptr 2 0, .ptr 1 384, .ptr 0 21096, .ptr 0 20832, .ptr 0 25856,
          .val (.v128 0#128), .val (.v128 0#128)]).reverse [] with
    | none => False
    | some (e79, w79) =>
        wlogValid 25792 w79 = true ∧
        w79.all (fun e => inWrittenBool e.off e.w.bytes) = true ∧
        wlogAllIn 5808 6320 w79 = true ∧
        [37, 33, 52, 51, 50, 49, 48, 47, 4, 42, 35, 40].map (symEnvGet e79) =
          [.val (.int .w64 0#64), .ptr 1 1164, .ptr 0 5808, .ptr 2 0, .ptr 1 384,
           .ptr 0 21096, .ptr 0 20832, .ptr 0 25856,
           .val (.v128 deserShiftVec), .val (.v128 dup3329), .ptr 1 1536, .val (.v128 cst3b70Vec)] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem b81_eval_ok (r0 : Val) :
    match stepLogOpsFast noRd ((decapsBlk 81).ops.take 11)
        ([SymVal.ptr 2 0, .ptr 1 384, .ptr 0 21096, .ptr 0 20832, .ptr 0 25856, .ptr 1 1536]).reverse [] with
    | none => False
    | some (e81a, w81a) =>
        w81a = [] ∧
        [5, 3, 7].map (symEnvGet e81a) = [.ptr 0 11984, .ptr 0 5808, .val (.int .w64 512#64)] ∧
        match stepLogOpsFast ro3c0Rd ((decapsBlk 81).ops.drop 12) (.val r0 :: e81a) [] with
        | none => False
        | some (e81b, w81b) =>
            wlogValid 25792 w81b = true ∧
            w81b.all (fun e => inWrittenBool e.off e.w.bytes) = true ∧
            wlogAllIn 5808 6320 w81b = true ∧
            [34, 32, 61, 59, 58, 57, 39, 40, 56, 45, 37].map (symEnvGet e81b) =
              [.val (.int .w64 0#64), .ptr 1 1920, .ptr 2 0, .ptr 0 21096, .ptr 0 20832, .ptr 0 25856,
               .val (.v128 dup3329), .val (.v128 deserShiftVec), .ptr 1 1536, .ptr 0 5808,
               .val (.v128 cst3b70Vec)] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem b83_eval_ok (r0 : Val) :
    match stepLogOpsFast noRd ((decapsBlk 83).ops.take 13)
        ([SymVal.ptr 1 1920, .ptr 2 0, .ptr 0 21096, .ptr 0 20832, .ptr 0 25856]).reverse [] with
    | none => False
    | some (e83a, w83a) =>
        w83a = [] ∧
        [2, 5, 9].map (symEnvGet e83a) = [.ptr 0 12496, .ptr 0 5808, .val (.int .w64 512#64)] ∧
        match stepLogOpsFast ro3c0Rd ((decapsBlk 83).ops.drop 14) (.val r0 :: e83a) [] with
        | none => False
        | some (e83b, w83b) =>
            wlogValid 25792 w83b = true ∧
            w83b.all (fun e => inWrittenBool e.off e.w.bytes) = true ∧
            wlogAllIn 5808 6320 w83b = true ∧
            [32, 60, 59, 58, 57, 56, 37, 38, 43, 35].map (symEnvGet e83b) =
              [.val (.int .w64 0#64), .ptr 1 1920, .ptr 2 0, .ptr 0 21096, .ptr 0 20832, .ptr 0 25856,
               .val (.v128 dup3329), .val (.v128 deserShiftVec), .ptr 0 5808, .val (.v128 cst3b70Vec)] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem b80_body_eval_ok (dstBase zetas dk384 p21096 p20832 p25856 dk1536 k lo0 lo1 : BitVec 64)
    (hi0 hi1 : BitVec 32) :
    let sargs : List SymVal :=
      [.val (.int .w64 k), .ptr 1 12, .val (.int .w64 dstBase), .val (.int .w64 zetas),
       .val (.int .w64 dk384), .val (.int .w64 p21096), .val (.int .w64 p20832), .val (.int .w64 p25856),
       .val (.v128 deserShiftVec), .val (.v128 dup3329), .val (.int .w64 dk1536), .val (.v128 cst3b70Vec)]
    match stepLogOpsFast (deserRd lo0 lo1 hi0 hi1) ((decapsBlk 80).ops.take 38) sargs.reverse [] with
    | none => False
    | some (e, w) =>
        w = [] ∧
        symEnvGet e 21 = .val (.int .w64 (dstBase + k)) ∧
        symEnvGet e 1 = .val (.v128 (hwDeser12ModVec lo0 hi0)) ∧
        symEnvGet e 0 = .val (.v128 (hwDeser12ModVec lo1 hi1)) ∧
        symEnvGet e 14 = .val (.bool ((k + 32#64 - 512#64) == 0#64)) ∧
        [19, 24, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38].map (symEnvGet e) =
          [.val (.int .w64 (k + 32#64)), .ptr 1 36, .val (.int .w64 dstBase), .val (.int .w64 zetas),
           .val (.int .w64 dk384), .val (.int .w64 p21096), .val (.int .w64 p20832), .val (.int .w64 p25856),
           .val (.v128 deserShiftVec), .val (.v128 dup3329), .val (.int .w64 dk1536), .val (.v128 cst3b70Vec)] ∧
        [46, 45, 44, 43, 42, 39].map (symEnvGet e) =
          [.val (.int .w64 zetas), .val (.int .w64 dk384), .val (.int .w64 p21096),
           .val (.int .w64 p20832), .val (.int .w64 p25856), .val (.int .w64 dk1536)] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem b82_body_eval_ok (dstBase zetas p21096 p20832 p25856 dk1920 k lo0 lo1 : BitVec 64)
    (hi0 hi1 : BitVec 32) :
    let sargs : List SymVal :=
      [.val (.int .w64 k), .val (.int .w64 dk1920), .val (.int .w64 zetas),
       .val (.int .w64 p21096), .val (.int .w64 p20832), .val (.int .w64 p25856),
       .val (.v128 dup3329), .val (.v128 deserShiftVec), .ptr 1 0,
       .val (.int .w64 dstBase), .val (.v128 cst3b70Vec)]
    match stepLogOpsFast (deserRd lo0 lo1 hi0 hi1) ((decapsBlk 82).ops.take 38) sargs.reverse [] with
    | none => False
    | some (e, w) =>
        w = [] ∧
        symEnvGet e 21 = .val (.int .w64 (dstBase + k)) ∧
        symEnvGet e 1 = .val (.v128 (hwDeser12ModVec lo0 hi0)) ∧
        symEnvGet e 0 = .val (.v128 (hwDeser12ModVec lo1 hi1)) ∧
        symEnvGet e 14 = .val (.bool ((k + 32#64 - 512#64) == 0#64)) ∧
        [19, 47, 46, 45, 44, 43, 42, 41, 26, 39, 38].map (symEnvGet e) =
          [.val (.int .w64 (k + 32#64)), .val (.int .w64 dk1920), .val (.int .w64 zetas),
           .val (.int .w64 p21096), .val (.int .w64 p20832), .val (.int .w64 p25856),
           .val (.v128 dup3329), .val (.v128 deserShiftVec), .ptr 1 24,
           .val (.int .w64 dstBase), .val (.v128 cst3b70Vec)] ∧
        [47, 46, 45, 44, 43].map (symEnvGet e) =
          [.val (.int .w64 dk1920), .val (.int .w64 zetas), .val (.int .w64 p21096),
           .val (.int .w64 p20832), .val (.int .w64 p25856)] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem b84_body_eval_ok (dstBase zetas p21096 p20832 p25856 k lo0 lo1 : BitVec 64)
    (hi0 hi1 : BitVec 32) :
    let sargs : List SymVal :=
      [.val (.int .w64 k), .ptr 1 0, .val (.int .w64 zetas),
       .val (.int .w64 p21096), .val (.int .w64 p20832), .val (.int .w64 p25856),
       .val (.v128 dup3329), .val (.v128 deserShiftVec),
       .val (.int .w64 dstBase), .val (.v128 cst3b70Vec)]
    match stepLogOpsFast (deserRd lo0 lo1 hi0 hi1) ((decapsBlk 84).ops.take 38) sargs.reverse [] with
    | none => False
    | some (e, w) =>
        w = [] ∧
        symEnvGet e 21 = .val (.int .w64 (dstBase + k)) ∧
        symEnvGet e 1 = .val (.v128 (hwDeser12ModVec lo0 hi0)) ∧
        symEnvGet e 0 = .val (.v128 (hwDeser12ModVec lo1 hi1)) ∧
        symEnvGet e 14 = .val (.bool ((k + 32#64 - 512#64) == 0#64)) ∧
        [19, 26, 45, 44, 43, 42, 41, 40, 39, 38].map (symEnvGet e) =
          [.val (.int .w64 (k + 32#64)), .ptr 1 24, .val (.int .w64 zetas),
           .val (.int .w64 p21096), .val (.int .w64 p20832), .val (.int .w64 p25856),
           .val (.v128 dup3329), .val (.v128 deserShiftVec),
           .val (.int .w64 dstBase), .val (.v128 cst3b70Vec)] ∧
        [45, 44, 43, 42].map (symEnvGet e) =
          [.val (.int .w64 zetas), .val (.int .w64 p21096),
           .val (.int .w64 p20832), .val (.int .w64 p25856)] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Helper proving `deserRd` holds on `dkBs` at `dkOff = baseOff + 24 * c` for `pkSlice = (dkBs.drop baseOff).take 384`. -/
private theorem deserRd_sound {dkBs : List (BitVec 8)} {bases : Nat → BitVec 64}
    {baseOff c : Nat} (hDkLen : dkBs.length = 2400) (hBase : baseOff + 384 ≤ 2400) (hc : c < 16) :
    let pkSlice := (dkBs.drop baseOff).take 384
    let lo0 := word64OfBytesLE (AtomSep.Pure.readSlice pkSlice (24 * c) 8) 0
    let hi0 := word32OfBytesLE (AtomSep.Pure.readSlice pkSlice (24 * c + 8) 4) 0
    let lo1 := word64OfBytesLE (AtomSep.Pure.readSlice pkSlice (24 * c + 12) 8) 0
    let hi1 := word32OfBytesLE (AtomSep.Pure.readSlice pkSlice (24 * c + 20) 4) 0
    ∀ w off sv, deserRd lo0 lo1 hi0 hi1 1 w off = some sv →
      (baseOff + 24 * c) + off + w.bytes ≤ dkBs.length ∧
      Val.decodeLE w ((dkBs.drop ((baseOff + 24 * c) + off)).take w.bytes) = sv.eval bases := by
  intro pkSlice lo0 hi0 lo1 hi1 w off sv h
  have hSub : ∀ d len, d + len ≤ 24 →
      (dkBs.drop (baseOff + 24 * c + d)).take len = AtomSep.Pure.readSlice pkSlice (24 * c + d) len := by
    intro d len hd
    dsimp only [AtomSep.Pure.readSlice, pkSlice]
    have hS := drop_take_subslice (bs := dkBs) (o1 := baseOff) (l1 := 384)
      (o2 := 24 * c + d) (l2 := len) (by omega)
    rw [show baseOff + (24 * c + d) = baseOff + 24 * c + d by omega] at hS
    exact hS.symm
  cases w <;> simp only [deserRd] at h <;> try cases h
  · split at h
    · rename_i hOff; simp only [beq_iff_eq] at hOff; subst hOff; cases h
      refine ⟨by simp [MemW.bytes]; omega, ?_⟩
      dsimp only [MemW.bytes, SymVal.eval, hi0]
      rw [val_decodeLE_w32_slice, hSub 8 4 (by omega)]
    · split at h
      · rename_i hOff; simp only [beq_iff_eq] at hOff; subst hOff; cases h
        refine ⟨by simp [MemW.bytes]; omega, ?_⟩
        dsimp only [MemW.bytes, SymVal.eval, hi1]
        rw [val_decodeLE_w32_slice, hSub 20 4 (by omega)]
      · cases h
  · split at h
    · rename_i hOff; simp only [beq_iff_eq] at hOff; subst hOff; cases h
      refine ⟨by simp [MemW.bytes]; omega, ?_⟩
      dsimp only [MemW.bytes, SymVal.eval, lo0]
      rw [val_decodeLE_w64_slice, show baseOff + 24 * c + 0 = baseOff + 24 * c by omega]
      congr 2; simpa using hSub 0 8 (by omega)
    · split at h
      · rename_i hOff; simp only [beq_iff_eq] at hOff; subst hOff; cases h
        refine ⟨by simp [MemW.bytes]; omega, ?_⟩
        dsimp only [MemW.bytes, SymVal.eval, lo1]
        rw [val_decodeLE_w64_slice, hSub 12 8 (by omega)]
      · cases h

/-- Advance prefix invariant on `stack[5808..5808 + 32*(c+1))` after storing `(v0, v1)` at `5808 + 32*c`. -/
private theorem deser12_prefix_step {stk : List (BitVec 8)} {pairs : Nat → BitVec 128 × BitVec 128}
    {c : Nat} (hLen : stk.length = 25792) (hc : c < 16)
    (hPref : (stk.drop 5808).take (32 * c) = polyPairPrefixBytes pairs c) :
    let stk' := updateBytes (updateBytes stk (5808 + 32 * c) (leBytes128 (pairs c).1))
      (5808 + 32 * c + 16) (leBytes128 (pairs c).2)
    stk'.length = 25792 ∧
    (stk'.drop 5808).take (32 * (c + 1)) = polyPairPrefixBytes pairs (c + 1) ∧
    (∀ idx < 25792, idx < 5808 ∨ 6320 ≤ idx → stk'[idx]? = stk[idx]?) := by
  dsimp only
  have hl1 : (leBytes128 (pairs c).1).length = 16 := AtomSep.Pure.leBytes128_length _
  have hl2 : (leBytes128 (pairs c).2).length = 16 := AtomSep.Pure.leBytes128_length _
  have hLen1 : (updateBytes stk (5808 + 32 * c) (leBytes128 (pairs c).1)).length = 25792 := by
    rw [updateBytes_length (by omega), hLen]
  refine ⟨by rw [updateBytes_length (by omega), hLen1], ?_, ?_⟩
  · have hP : ((updateBytes (updateBytes stk (5808 + 32 * c) (leBytes128 (pairs c).1))
        (5808 + 32 * c + 16) (leBytes128 (pairs c).2)).drop 5808).take (32 * c) =
        polyPairPrefixBytes pairs c := by
      rw [updateBytes_slice_disjoint_left (by omega) (by omega),
          updateBytes_slice_disjoint_left (by omega) (by omega), hPref]
    have hV0 : ((updateBytes (updateBytes stk (5808 + 32 * c) (leBytes128 (pairs c).1))
        (5808 + 32 * c + 16) (leBytes128 (pairs c).2)).drop (5808 + 32 * c)).take 16 =
        leBytes128 (pairs c).1 := by
      rw [updateBytes_slice_disjoint_left (by omega) (by omega),
          updateBytes_slice_eq hl1 (by omega)]
    have hV1 : ((updateBytes (updateBytes stk (5808 + 32 * c) (leBytes128 (pairs c).1))
        (5808 + 32 * c + 16) (leBytes128 (pairs c).2)).drop (5808 + 32 * c + 16)).take 16 =
        leBytes128 (pairs c).2 :=
      updateBytes_slice_eq hl2 (by omega)
    have hC := slice_concat (slice_concat hP hV0) hV1
    rw [show 32 * c + 16 + 16 = 32 * (c + 1) by omega] at hC
    exact hC.trans (polyPairPrefixBytes_succ pairs c).symm
  · intro idx hI hOut
    rw [updateBytes_getElem?_outside (by omega) (by omega),
        updateBytes_getElem?_outside (by omega) (by omega)]

private theorem deser12_cond_eq (c : Nat) (hc : c < 16) :
    ((BitVec.ofNat 64 (32 * c) + 32#64 - 512#64) == 0#64) = decide (c = 15) := by
  have hSum : BitVec.ofNat 64 (32 * c) + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [hSum]
  by_cases h15 : c = 15
  · subst h15; decide
  · have hNe : BitVec.ofNat 64 (32 * (c + 1)) - 512#64 ≠ 0#64 := by
      intro hEq
      have hT := congrArg BitVec.toNat hEq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hT
      simp at hT; omega
    simp [h15, hNe]

private theorem ro3c0Rd_sound {stk : List (BitVec 8)} {bases : Nat → BitVec 64}
    (hRo : (stk.drop 2096).take 16 = libcrux_ml_kem_cst16_off3c0Atom.bytes) :
    ∀ w off sv, ro3c0Rd 0 w off = some sv →
      off + w.bytes ≤ 25792 ∧ Val.decodeLE w ((stk.drop off).take w.bytes) = sv.eval bases := by
  intro w off sv h
  cases w <;> simp only [ro3c0Rd] at h <;> try cases h
  split at h
  · rename_i hOff; simp only [beq_iff_eq] at hOff; subst hOff; cases h
    refine ⟨by decide, ?_⟩
    rw [show MemW.w128.bytes = 16 from rfl, hRo, off3c0Atom_bytes_eq]
    dsimp only [SymVal.eval]
    decide
  · cases h

private theorem step_b79_to_b80
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {dkPtr zetasPtr : BitVec 64} {dqDk : Dfrac} {dkBs stk : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hLen : stk.length = 25792) (hDkLen : dkBs.length = 2400)
    (hRo : (stk.drop 2096).take 16 = libcrux_ml_kem_cst16_off3c0Atom.bytes)
    (hNext : ∀ stk' : List (BitVec 8),
      stk'.length = 25792 →
      (∀ idx < 25792, idx < 5808 ∨ 6320 ≤ idx → stk'[idx]? = stk[idx]?) →
      (ptsTo (ab 0) .full stk' ∗ ptsTo dkPtr dqDk dkBs ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 80
          [.int .w64 0#64, .int .w64 (dkPtr + 1164#64), .int .w64 (ab 0 + 5808#64),
           .int .w64 zetasPtr, .int .w64 (dkPtr + 384#64), .int .w64 (ab 0 + 21096#64),
           .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64),
           .v128 deserShiftVec, .v128 dup3329, .int .w64 (dkPtr + 1536#64), .v128 cst3b70Vec] regs) :
    (ptsTo (ab 0) .full stk ∗ ptsTo dkPtr dqDk dkBs ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 79
        [.int .w64 (ab 0 + 5808#64), .int .w64 zetasPtr, .int .w64 (dkPtr + 384#64),
         .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64),
         .int .w64 (ab 0 + 25856#64), .v128 0#128, .v128 0#128] regs := by
  let bases := phase4Bases (ab 0) dkPtr zetasPtr
  have hEv := b79_eval_ok
  cases hS : stepLogOpsFast ro3c0Rd (decapsBlk 79).ops
      ([SymVal.ptr 0 5808, .ptr 2 0, .ptr 1 384, .ptr 0 21096, .ptr 0 20832, .ptr 0 25856,
        .val (.v128 0#128), .val (.v128 0#128)]).reverse [] with
  | none => simp only [hS] at hEv
  | some p =>
      rcases p with ⟨e, w⟩; simp only [hS] at hEv
      rcases hEv with ⟨hV, _, hIn, hArgs⟩
      refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_kept)
      rw [evalPromotedBlockStep_of_eq mlkemV5Decaps768_l1 (keptAllocaPlan 25792) _ _ _ 79 decaps768_b79_blk,
          promoteBlock_kept_ops,
          show [Val.int .w64 (ab 0 + 5808#64), .int .w64 zetasPtr, .int .w64 (dkPtr + 384#64),
                .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64),
                .int .w64 (ab 0 + 25856#64), .v128 0#128, .v128 0#128] =
            ([SymVal.ptr 0 5808, .ptr 2 0, .ptr 1 384, .ptr 0 21096, .ptr 0 20832, .ptr 0 25856,
              .val (.v128 0#128), .val (.v128 0#128)]).map (SymVal.eval bases) by
              simp [bases, phase4Bases, SymVal.eval],
          ← List.map_reverse]
      have hApp : (decapsBlk 79).ops.map PromotedOp.orig = (decapsBlk 79).ops.map PromotedOp.orig ++ [] :=
        (List.append_nil _).symm
      rw [hApp]
      refine arm64WpFuncM_of_stepLogOpsFast (dkOff := 0) rfl (by simp [bases, phase4Bases]) hLen (by omega)
        (ro3c0Rd_sound hRo) (fun _ _ _ h => by cases h) hS ?_
      dsimp only [evalPromotedOps]; rw [b79_term_eq]; dsimp only [evalPromotedTerm]; rw [arm64WpFuncM_ret]
      rw [envGetList_map_eval, hArgs]
      simp only [List.map, SymVal.eval, bases, phase4Bases]
      exact hNext (applyWritesRev bases stk w)
        (by simpa [hLen] using applyWritesRev_length bases stk w (hLen.symm ▸ hV))
        (fun idx hI hOut => applyWritesRev_preserved_outside bases stk w (hLen.symm ▸ hV) hIn idx (by omega) hOut)

private theorem bv64_add_ofNat_add (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

private theorem envGetList_cons3 (a b c : Val) (env : List Val) (is : List Nat)
    (hge : is.all (fun i => Nat.ble 3 i) = true) :
    envGetList (a :: b :: c :: env) is = envGetList env (is.map (· - 3)) := by
  induction is with
  | nil => rfl
  | cons i rest ih =>
      simp only [List.all_cons, Bool.and_eq_true, Nat.ble_eq] at hge
      rcases i with _ | _ | _ | j
      · omega
      · omega
      · omega
      · simp only [envGetList, List.map_cons, envGet, List.getD, List.getElem?_cons_succ]
        exact congrArg (_ :: ·) (ih hge.2)

private theorem step_b80_loop
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {dkPtr zetasPtr : BitVec 64} {dqDk : Dfrac} {dkBs stkInit : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hDkLen : dkBs.length = 2400) (hLenInit : stkInit.length = 25792)
    (hNext : ∀ stk' : List (BitVec 8),
      stk'.length = 25792 →
      (stk'.drop 5808).take 512 =
        poly16ToBytes ((byteDecodeMod 12 ((dkBs.drop 1152).take 384)).map (BitVec.ofNat 16 ·)) →
      (∀ idx < 25792, idx < 5808 ∨ 6320 ≤ idx → stk'[idx]? = stkInit[idx]?) →
      (ptsTo (ab 0) .full stk' ∗ ptsTo dkPtr dqDk dkBs ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 81
          [.int .w64 zetasPtr, .int .w64 (dkPtr + 384#64), .int .w64 (ab 0 + 21096#64),
           .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64), .int .w64 (dkPtr + 1536#64)] regs) :
    (ptsTo (ab 0) .full stkInit ∗ ptsTo dkPtr dqDk dkBs ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 80
        [.int .w64 0#64, .int .w64 (dkPtr + 1164#64), .int .w64 (ab 0 + 5808#64),
         .int .w64 zetasPtr, .int .w64 (dkPtr + 384#64), .int .w64 (ab 0 + 21096#64),
         .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64),
         .v128 deserShiftVec, .v128 dup3329, .int .w64 (dkPtr + 1536#64), .v128 cst3b70Vec] regs := by
  let pkSlice := (dkBs.drop 1152).take 384
  have hPkLen : pkSlice.length = 384 := by simp [pkSlice, hDkLen]
  suffices hInd : ∀ (rem c : Nat) (stk : List (BitVec 8)),
      rem + c = 16 → c < 16 → stk.length = 25792 →
      (stk.drop 5808).take (32 * c) = polyPairPrefixBytes (deser12ModPairAt pkSlice) c →
      (∀ idx < 25792, idx < 5808 ∨ 6320 ≤ idx → stk[idx]? = stkInit[idx]?) →
      (ptsTo (ab 0) .full stk ∗ ptsTo dkPtr dqDk dkBs ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 80
          [.int .w64 (BitVec.ofNat 64 (32 * c)), .int .w64 (dkPtr + BitVec.ofNat 64 (1152 + 24 * c) + 12#64),
           .int .w64 (ab 0 + 5808#64), .int .w64 zetasPtr, .int .w64 (dkPtr + 384#64),
           .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64),
           .v128 deserShiftVec, .v128 dup3329, .int .w64 (dkPtr + 1536#64), .v128 cst3b70Vec] regs by
    have h0 := hInd 16 0 stkInit rfl (by omega) hLenInit (by simp [polyPairPrefixBytes_zero]) (fun _ _ _ => rfl)
    have hA : dkPtr + BitVec.ofNat 64 (1152 + 24 * 0) + 12#64 = dkPtr + 1164#64 := by
      rw [BitVec.add_assoc]; rfl
    simpa [hA] using h0
  intro rem
  induction rem with
  | zero => intro c _ hSum hc; omega
  | succ rem' ih =>
      intro c stk hSum hc hLen hPref hPres
      let dkOff := 1152 + 24 * c
      let bases := phase4Bases (ab 0) (dkPtr + BitVec.ofNat 64 dkOff) zetasPtr
      let lo0 := word64OfBytesLE (AtomSep.Pure.readSlice pkSlice (24 * c) 8) 0
      let hi0 := word32OfBytesLE (AtomSep.Pure.readSlice pkSlice (24 * c + 8) 4) 0
      let lo1 := word64OfBytesLE (AtomSep.Pure.readSlice pkSlice (24 * c + 12) 8) 0
      let hi1 := word32OfBytesLE (AtomSep.Pure.readSlice pkSlice (24 * c + 20) 4) 0
      let k := BitVec.ofNat 64 (32 * c)
      let sargs : List SymVal :=
        [.val (.int .w64 k), .ptr 1 12, .val (.int .w64 (ab 0 + 5808#64)), .val (.int .w64 zetasPtr),
         .val (.int .w64 (dkPtr + 384#64)), .val (.int .w64 (ab 0 + 21096#64)),
         .val (.int .w64 (ab 0 + 20832#64)), .val (.int .w64 (ab 0 + 25856#64)),
         .val (.v128 deserShiftVec), .val (.v128 dup3329), .val (.int .w64 (dkPtr + 1536#64)),
         .val (.v128 cst3b70Vec)]
      have hEv := b80_body_eval_ok (ab 0 + 5808#64) zetasPtr (dkPtr + 384#64)
        (ab 0 + 21096#64) (ab 0 + 20832#64) (ab 0 + 25856#64) (dkPtr + 1536#64) k lo0 lo1 hi0 hi1
      dsimp only at hEv
      cases hS : stepLogOpsFast (deserRd lo0 lo1 hi0 hi1) ((decapsBlk 80).ops.take 38) sargs.reverse [] with
      | none => dsimp only [sargs] at hS; simp only [hS] at hEv
      | some p =>
          rcases p with ⟨e, w⟩
          have hS' := hS; dsimp only [sargs] at hS'; simp only [hS'] at hEv
          rcases hEv with ⟨hWNil, hAddr, hV0, hV1, hFlag, hLoopArgs, hExitArgs⟩
          refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_kept)
          rw [evalPromotedBlockStep_of_eq mlkemV5Decaps768_l1 (keptAllocaPlan 25792) _ _ _ 80 decaps768_b80_blk,
              promoteBlock_kept_ops,
              show [Val.int .w64 k, .int .w64 (dkPtr + BitVec.ofNat 64 dkOff + 12#64),
                    .int .w64 (ab 0 + 5808#64), .int .w64 zetasPtr, .int .w64 (dkPtr + 384#64),
                    .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64),
                    .v128 deserShiftVec, .v128 dup3329, .int .w64 (dkPtr + 1536#64), .v128 cst3b70Vec] =
                sargs.map (SymVal.eval bases) by simp [sargs, bases, phase4Bases, SymVal.eval],
              ← List.map_reverse, b80_ops_split, List.map_append]
          refine arm64WpFuncM_of_stepLogOpsFast (dkOff := dkOff) rfl rfl hLen (by omega)
            (fun _ _ _ h => by cases h) (deserRd_sound hDkLen (by omega) hc) hS ?_
          rw [hWNil]; dsimp only [applyWritesRev]
          have hDstEq : ab 0 + 5808#64 + k = ab 0 + BitVec.ofNat 64 (5808 + 32 * c) := by
            rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [k]
          have hAddrE : envGet (e.map (SymVal.eval bases)) 21 = .int .w64 (ab 0 + BitVec.ofNat 64 (5808 + 32 * c)) := by
            rw [envGet_map_eval, hAddr]; simp [SymVal.eval, hDstEq]
          have hV0E : envGet (e.map (SymVal.eval bases)) 1 = .v128 (deser12ModPairAt pkSlice c).1 := by
            rw [envGet_map_eval, hV0]; dsimp only [SymVal.eval]
            rw [hwDeser12ModVec_eq]; rfl
          have hV1E : envGet (e.map (SymVal.eval bases)) 0 = .v128 (deser12ModPairAt pkSlice c).2 := by
            rw [envGet_map_eval, hV1]; dsimp only [SymVal.eval]
            rw [hwDeser12ModVec_eq]; rfl
          have hFlagE : envGet (e.map (SymVal.eval bases)) 14 = .bool (decide (c = 15)) := by
            rw [envGet_map_eval, hFlag]; dsimp only [SymVal.eval]; rw [deser12_cond_eq c hc]
          refine deser12_tail5_step hLen (by omega) hAddrE hV0E hV1E hFlagE ?_
          dsimp only
          have ⟨hLen', hPref', hPresStep⟩ := deser12_prefix_step hLen hc hPref
          set stk' := updateBytes (updateBytes stk (5808 + 32 * c) (leBytes128 (deser12ModPairAt pkSlice c).1))
            (5808 + 32 * c + 16) (leBytes128 (deser12ModPairAt pkSlice c).2)
          have hPres' : ∀ idx < 25792, idx < 5808 ∨ 6320 ≤ idx → stk'[idx]? = stkInit[idx]? :=
            fun idx hI hOut => (hPresStep idx hI hOut).trans (hPres idx hI hOut)
          rw [b80_term_eq]; dsimp only [evalPromotedTerm]
          set env3 : List Val :=
            .bool (!decide (c = 15)) :: .int .w64 (ab 0 + BitVec.ofNat 64 (5808 + 32 * c + 16)) ::
            .int .w64 16#64 :: e.map (SymVal.eval bases)
          by_cases h15 : c = 15
          · subst h15
            have hCondF : (envGet env3 0).asBool = false := rfl
            rw [hCondF]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [arm64WpFuncM_ret]
            have hExitEq : envGetList env3 [49, 48, 47, 46, 45, 42] =
                [Val.int .w64 zetasPtr, .int .w64 (dkPtr + 384#64), .int .w64 (ab 0 + 21096#64),
                 .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64), .int .w64 (dkPtr + 1536#64)] := by
              rw [envGetList_cons3 _ _ _ _ _ rfl]
              dsimp only [List.map]
              rw [envGetList_map_eval, hExitArgs]; rfl
            rw [hExitEq]
            have hFull : (stk'.drop 5808).take 512 =
                poly16ToBytes ((byteDecodeMod 12 pkSlice).map (BitVec.ofNat 16 ·)) := by
              rw [show (512 : Nat) = 32 * (15 + 1) from rfl, hPref',
                  polyPairPrefixBytes_deser12Mod_eq (by omega)]
            exact hNext stk' hLen' hFull hPres'
          · have hCondT : (envGet env3 0).asBool = true := by
              simp [env3, envGet, Val.asBool, h15]
            rw [hCondT]; simp only [↓reduceIte]; rw [arm64WpFuncM_ret]
            have hKNext : k + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) := by
              apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, k]; omega
            have hDkNext : dkPtr + BitVec.ofNat 64 dkOff + 36#64 =
                dkPtr + BitVec.ofNat 64 (1152 + 24 * (c + 1)) + 12#64 := by
              rw [show (36#64 : BitVec 64) = BitVec.ofNat 64 36 from rfl,
                  show (12#64 : BitVec 64) = BitVec.ofNat 64 12 from rfl,
                  bv64_add_ofNat_add, bv64_add_ofNat_add]
              congr 2
            have hLoopEq : envGetList env3 [22, 27, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41] =
                [Val.int .w64 (BitVec.ofNat 64 (32 * (c + 1))),
                 .int .w64 (dkPtr + BitVec.ofNat 64 (1152 + 24 * (c + 1)) + 12#64),
                 .int .w64 (ab 0 + 5808#64), .int .w64 zetasPtr, .int .w64 (dkPtr + 384#64),
                 .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64),
                 .v128 deserShiftVec, .v128 dup3329, .int .w64 (dkPtr + 1536#64), .v128 cst3b70Vec] := by
              rw [envGetList_cons3 _ _ _ _ _ rfl]
              dsimp only [List.map]
              rw [envGetList_map_eval, hLoopArgs]
              simp only [List.map, SymVal.eval, bases, phase4Bases, hKNext, hDkNext]
            rw [hLoopEq]
            exact ih (c + 1) stk' (by omega) (by omega) hLen' hPref' hPres'

private theorem step_b81_to_b82
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {dkPtr zetasPtr : BitVec 64} {dqDk : Dfrac} {dkBs stk t0Bytes : List (BitVec 8)}
    {regs : RegEnv} {F : SepProp}
    (hCalls : Decaps768HashDeserCallsOk envCtx)
    (hAb : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hLen : stk.length = 25792) (hDkLen : dkBs.length = 2400)
    (hRo : (stk.drop 2096).take 16 = libcrux_ml_kem_cst16_off3c0Atom.bytes)
    (hT0 : (stk.drop 5808).take 512 = t0Bytes) (hT0Len : t0Bytes.length = 512)
    (hNext : ∀ stk' : List (BitVec 8),
      stk'.length = 25792 →
      (stk'.drop 11984).take 512 = t0Bytes →
      (∀ idx < 25792, (idx < 5808 ∨ 6320 ≤ idx) → (idx < 11984 ∨ 12496 ≤ idx) → stk'[idx]? = stk[idx]?) →
      (ptsTo (ab 0) .full stk' ∗ ptsTo dkPtr dqDk dkBs ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 82
          [.int .w64 0#64, .int .w64 (dkPtr + 1920#64), .int .w64 zetasPtr,
           .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64),
           .v128 dup3329, .v128 deserShiftVec, .int .w64 (dkPtr + 1536#64),
           .int .w64 (ab 0 + 5808#64), .v128 cst3b70Vec] regs) :
    (ptsTo (ab 0) .full stk ∗ ptsTo dkPtr dqDk dkBs ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 81
        [.int .w64 zetasPtr, .int .w64 (dkPtr + 384#64), .int .w64 (ab 0 + 21096#64),
         .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64), .int .w64 (dkPtr + 1536#64)] regs := by
  let bases := phase4Bases (ab 0) dkPtr zetasPtr
  have hEv := b81_eval_ok (.int .w64 (ab 0 + 11984#64))
  cases hSa : stepLogOpsFast noRd ((decapsBlk 81).ops.take 11)
      ([SymVal.ptr 2 0, .ptr 1 384, .ptr 0 21096, .ptr 0 20832, .ptr 0 25856, .ptr 1 1536]).reverse [] with
  | none => simp only [hSa] at hEv
  | some pa =>
      rcases pa with ⟨ea, wa⟩; simp only [hSa] at hEv
      rcases hEv with ⟨hWaNil, hCallArgs, hEvB⟩
      cases hSb : stepLogOpsFast ro3c0Rd ((decapsBlk 81).ops.drop 12)
          (.val (.int .w64 (ab 0 + 11984#64)) :: ea) [] with
      | none => simp only [hSb] at hEvB
      | some pb =>
          rcases pb with ⟨eb, wb⟩; simp only [hSb] at hEvB
          rcases hEvB with ⟨hVb, _, hInB, hB82Args⟩
          refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_kept)
          rw [evalPromotedBlockStep_of_eq mlkemV5Decaps768_l1 (keptAllocaPlan 25792) _ _ _ 81 decaps768_b81_blk,
              promoteBlock_kept_ops,
              show [Val.int .w64 zetasPtr, .int .w64 (dkPtr + 384#64), .int .w64 (ab 0 + 21096#64),
                    .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64), .int .w64 (dkPtr + 1536#64)] =
                ([SymVal.ptr 2 0, .ptr 1 384, .ptr 0 21096, .ptr 0 20832, .ptr 0 25856, .ptr 1 1536]).map
                  (SymVal.eval bases) by simp [bases, phase4Bases, SymVal.eval],
              ← List.map_reverse, b81_ops_split, List.map_append]
          refine arm64WpFuncM_of_stepLogOpsFast (dkOff := 0) rfl (by simp [bases, phase4Bases]) hLen (by omega)
            (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) hSa ?_
          rw [hWaNil]; dsimp only [applyWritesRev]
          rw [List.map_cons]; dsimp only [evalPromotedOps]
          rw [envGetList_map_eval, hCallArgs]
          dsimp only [List.map, SymVal.eval, bases, phase4Bases]
          refine step_stack_memcpy_fwd (oSrc := 5808) (oDst := 11984) (n := 512)
            hCalls hAb hLen (by omega) (by omega) hT0 hT0Len ?_
          set stk1 := updateBytes stk 11984 t0Bytes
          have hLen1 : stk1.length = 25792 := by rw [updateBytes_length (by omega), hLen]
          have hRo1 : (stk1.drop 2096).take 16 = libcrux_ml_kem_cst16_off3c0Atom.bytes := by
            rw [updateBytes_slice_disjoint_left (by omega) (by omega), hRo]
          have hT0_1 : (stk1.drop 11984).take 512 = t0Bytes := updateBytes_slice_eq hT0Len (by omega)
          have hAppB : ((decapsBlk 81).ops.drop 12).map PromotedOp.orig =
              ((decapsBlk 81).ops.drop 12).map PromotedOp.orig ++ [] := (List.append_nil _).symm
          rw [hAppB]
          have hEnvB : [.int .w64 (ab 0 + 11984#64)].reverse ++ ea.map (SymVal.eval bases) =
              (.val (.int .w64 (ab 0 + 11984#64)) :: ea).map (SymVal.eval bases) := rfl
          rw [hEnvB]
          refine arm64WpFuncM_of_stepLogOpsFast (dkOff := 0) rfl (by simp [bases, phase4Bases]) hLen1 (by omega)
            (ro3c0Rd_sound hRo1) (fun _ _ _ h => by cases h) hSb ?_
          set stk2 := applyWritesRev bases stk1 wb
          have hLen2 : stk2.length = 25792 := by
            simpa [hLen1] using applyWritesRev_length bases stk1 wb (hLen1.symm ▸ hVb)
          have hPresOut := applyWritesRev_preserved_outside bases stk1 wb (hLen1.symm ▸ hVb) hInB
          have hT0_2 : (stk2.drop 11984).take 512 = t0Bytes := by
            rw [slice_eq_of_getElem? (fun j hj => hPresOut (11984 + j) (by omega) (by omega)), hT0_1]
          have hPres2 : ∀ idx < 25792, (idx < 5808 ∨ 6320 ≤ idx) → (idx < 11984 ∨ 12496 ≤ idx) →
              stk2[idx]? = stk[idx]? := by
            intro idx hI hOut1 hOut2
            rw [hPresOut idx (by omega) hOut1, updateBytes_getElem?_outside (by omega) (by omega)]
          dsimp only [evalPromotedOps]; rw [b81_term_eq]; dsimp only [evalPromotedTerm]; rw [arm64WpFuncM_ret]
          rw [envGetList_map_eval, hB82Args]
          simp only [List.map, SymVal.eval, bases, phase4Bases]
          exact hNext stk2 hLen2 hT0_2 hPres2

private theorem step_b82_loop
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {dkPtr zetasPtr : BitVec 64} {dqDk : Dfrac} {dkBs stkInit : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hDkLen : dkBs.length = 2400) (hLenInit : stkInit.length = 25792)
    (hNext : ∀ stk' : List (BitVec 8),
      stk'.length = 25792 →
      (stk'.drop 5808).take 512 =
        poly16ToBytes ((byteDecodeMod 12 ((dkBs.drop 1536).take 384)).map (BitVec.ofNat 16 ·)) →
      (∀ idx < 25792, idx < 5808 ∨ 6320 ≤ idx → stk'[idx]? = stkInit[idx]?) →
      (ptsTo (ab 0) .full stk' ∗ ptsTo dkPtr dqDk dkBs ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 83
          [.int .w64 (dkPtr + 1920#64), .int .w64 zetasPtr, .int .w64 (ab 0 + 21096#64),
           .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64)] regs) :
    (ptsTo (ab 0) .full stkInit ∗ ptsTo dkPtr dqDk dkBs ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 82
        [.int .w64 0#64, .int .w64 (dkPtr + 1920#64), .int .w64 zetasPtr,
         .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64),
         .v128 dup3329, .v128 deserShiftVec, .int .w64 (dkPtr + 1536#64),
         .int .w64 (ab 0 + 5808#64), .v128 cst3b70Vec] regs := by
  let pkSlice := (dkBs.drop 1536).take 384
  have hPkLen : pkSlice.length = 384 := by simp [pkSlice, hDkLen]
  suffices hInd : ∀ (rem c : Nat) (stk : List (BitVec 8)),
      rem + c = 16 → c < 16 → stk.length = 25792 →
      (stk.drop 5808).take (32 * c) = polyPairPrefixBytes (deser12ModPairAt pkSlice) c →
      (∀ idx < 25792, idx < 5808 ∨ 6320 ≤ idx → stk[idx]? = stkInit[idx]?) →
      (ptsTo (ab 0) .full stk ∗ ptsTo dkPtr dqDk dkBs ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 82
          [.int .w64 (BitVec.ofNat 64 (32 * c)), .int .w64 (dkPtr + 1920#64), .int .w64 zetasPtr,
           .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64),
           .v128 dup3329, .v128 deserShiftVec, .int .w64 (dkPtr + BitVec.ofNat 64 (1536 + 24 * c)),
           .int .w64 (ab 0 + 5808#64), .v128 cst3b70Vec] regs by
    exact hInd 16 0 stkInit rfl (by omega) hLenInit (by simp [polyPairPrefixBytes_zero]) (fun _ _ _ => rfl)
  intro rem
  induction rem with
  | zero => intro c _ hSum hc; omega
  | succ rem' ih =>
      intro c stk hSum hc hLen hPref hPres
      let dkOff := 1536 + 24 * c
      let bases := phase4Bases (ab 0) (dkPtr + BitVec.ofNat 64 dkOff) zetasPtr
      let lo0 := word64OfBytesLE (AtomSep.Pure.readSlice pkSlice (24 * c) 8) 0
      let hi0 := word32OfBytesLE (AtomSep.Pure.readSlice pkSlice (24 * c + 8) 4) 0
      let lo1 := word64OfBytesLE (AtomSep.Pure.readSlice pkSlice (24 * c + 12) 8) 0
      let hi1 := word32OfBytesLE (AtomSep.Pure.readSlice pkSlice (24 * c + 20) 4) 0
      let k := BitVec.ofNat 64 (32 * c)
      let sargs : List SymVal :=
        [.val (.int .w64 k), .val (.int .w64 (dkPtr + 1920#64)), .val (.int .w64 zetasPtr),
         .val (.int .w64 (ab 0 + 21096#64)), .val (.int .w64 (ab 0 + 20832#64)),
         .val (.int .w64 (ab 0 + 25856#64)), .val (.v128 dup3329), .val (.v128 deserShiftVec),
         .ptr 1 0, .val (.int .w64 (ab 0 + 5808#64)), .val (.v128 cst3b70Vec)]
      have hEv := b82_body_eval_ok (ab 0 + 5808#64) zetasPtr
        (ab 0 + 21096#64) (ab 0 + 20832#64) (ab 0 + 25856#64) (dkPtr + 1920#64) k lo0 lo1 hi0 hi1
      dsimp only at hEv
      cases hS : stepLogOpsFast (deserRd lo0 lo1 hi0 hi1) ((decapsBlk 82).ops.take 38) sargs.reverse [] with
      | none => dsimp only [sargs] at hS; simp only [hS] at hEv
      | some p =>
          rcases p with ⟨e, w⟩
          have hS' := hS; dsimp only [sargs] at hS'; simp only [hS'] at hEv
          rcases hEv with ⟨hWNil, hAddr, hV0, hV1, hFlag, hLoopArgs, hExitArgs⟩
          refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_kept)
          rw [evalPromotedBlockStep_of_eq mlkemV5Decaps768_l1 (keptAllocaPlan 25792) _ _ _ 82 decaps768_b82_blk,
              promoteBlock_kept_ops,
              show [Val.int .w64 k, .int .w64 (dkPtr + 1920#64), .int .w64 zetasPtr,
                    .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64),
                    .v128 dup3329, .v128 deserShiftVec, .int .w64 (dkPtr + BitVec.ofNat 64 dkOff),
                    .int .w64 (ab 0 + 5808#64), .v128 cst3b70Vec] =
                sargs.map (SymVal.eval bases) by simp [sargs, bases, phase4Bases, SymVal.eval],
              ← List.map_reverse, b82_ops_split, List.map_append]
          refine arm64WpFuncM_of_stepLogOpsFast (dkOff := dkOff) rfl rfl hLen (by omega)
            (fun _ _ _ h => by cases h) (deserRd_sound hDkLen (by omega) hc) hS ?_
          rw [hWNil]; dsimp only [applyWritesRev]
          have hDstEq : ab 0 + 5808#64 + k = ab 0 + BitVec.ofNat 64 (5808 + 32 * c) := by
            rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [k]
          have hAddrE : envGet (e.map (SymVal.eval bases)) 21 = .int .w64 (ab 0 + BitVec.ofNat 64 (5808 + 32 * c)) := by
            rw [envGet_map_eval, hAddr]; simp [SymVal.eval, hDstEq]
          have hV0E : envGet (e.map (SymVal.eval bases)) 1 = .v128 (deser12ModPairAt pkSlice c).1 := by
            rw [envGet_map_eval, hV0]; dsimp only [SymVal.eval]; rw [hwDeser12ModVec_eq]; rfl
          have hV1E : envGet (e.map (SymVal.eval bases)) 0 = .v128 (deser12ModPairAt pkSlice c).2 := by
            rw [envGet_map_eval, hV1]; dsimp only [SymVal.eval]; rw [hwDeser12ModVec_eq]; rfl
          have hFlagE : envGet (e.map (SymVal.eval bases)) 14 = .bool (decide (c = 15)) := by
            rw [envGet_map_eval, hFlag]; dsimp only [SymVal.eval]; rw [deser12_cond_eq c hc]
          refine deser12_tail5_step hLen (by omega) hAddrE hV0E hV1E hFlagE ?_
          dsimp only
          have ⟨hLen', hPref', hPresStep⟩ := deser12_prefix_step hLen hc hPref
          set stk' := updateBytes (updateBytes stk (5808 + 32 * c) (leBytes128 (deser12ModPairAt pkSlice c).1))
            (5808 + 32 * c + 16) (leBytes128 (deser12ModPairAt pkSlice c).2)
          have hPres' : ∀ idx < 25792, idx < 5808 ∨ 6320 ≤ idx → stk'[idx]? = stkInit[idx]? :=
            fun idx hI hOut => (hPresStep idx hI hOut).trans (hPres idx hI hOut)
          rw [b82_term_eq]; dsimp only [evalPromotedTerm]
          set env3 : List Val :=
            .bool (!decide (c = 15)) :: .int .w64 (ab 0 + BitVec.ofNat 64 (5808 + 32 * c + 16)) ::
            .int .w64 16#64 :: e.map (SymVal.eval bases)
          by_cases h15 : c = 15
          · subst h15
            have hCondF : (envGet env3 0).asBool = false := rfl
            rw [hCondF]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [arm64WpFuncM_ret]
            have hExitEq : envGetList env3 [50, 49, 48, 47, 46] =
                [Val.int .w64 (dkPtr + 1920#64), .int .w64 zetasPtr, .int .w64 (ab 0 + 21096#64),
                 .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64)] := by
              rw [envGetList_cons3 _ _ _ _ _ rfl]
              dsimp only [List.map]
              rw [envGetList_map_eval, hExitArgs]; rfl
            rw [hExitEq]
            have hFull : (stk'.drop 5808).take 512 =
                poly16ToBytes ((byteDecodeMod 12 pkSlice).map (BitVec.ofNat 16 ·)) := by
              rw [show (512 : Nat) = 32 * (15 + 1) from rfl, hPref',
                  polyPairPrefixBytes_deser12Mod_eq (by omega)]
            exact hNext stk' hLen' hFull hPres'
          · have hCondT : (envGet env3 0).asBool = true := by
              simp [env3, envGet, Val.asBool, h15]
            rw [hCondT]; simp only [↓reduceIte]; rw [arm64WpFuncM_ret]
            have hKNext : k + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) := by
              apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, k]; omega
            have hDkNext : dkPtr + BitVec.ofNat 64 dkOff + 24#64 =
                dkPtr + BitVec.ofNat 64 (1536 + 24 * (c + 1)) := by
              rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, bv64_add_ofNat_add]
              congr 2
            have hLoopEq : envGetList env3 [22, 50, 49, 48, 47, 46, 45, 44, 29, 42, 41] =
                [Val.int .w64 (BitVec.ofNat 64 (32 * (c + 1))), .int .w64 (dkPtr + 1920#64),
                 .int .w64 zetasPtr, .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64),
                 .int .w64 (ab 0 + 25856#64), .v128 dup3329, .v128 deserShiftVec,
                 .int .w64 (dkPtr + BitVec.ofNat 64 (1536 + 24 * (c + 1))),
                 .int .w64 (ab 0 + 5808#64), .v128 cst3b70Vec] := by
              rw [envGetList_cons3 _ _ _ _ _ rfl]
              dsimp only [List.map]
              rw [envGetList_map_eval, hLoopArgs]
              simp only [List.map, SymVal.eval, bases, phase4Bases, hKNext, hDkNext]
            rw [hLoopEq]
            exact ih (c + 1) stk' (by omega) (by omega) hLen' hPref' hPres'

private theorem step_b83_to_b84
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {dkPtr zetasPtr : BitVec 64} {dqDk : Dfrac} {dkBs stk t1Bytes : List (BitVec 8)}
    {regs : RegEnv} {F : SepProp}
    (hCalls : Decaps768HashDeserCallsOk envCtx)
    (hAb : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hLen : stk.length = 25792) (hDkLen : dkBs.length = 2400)
    (hRo : (stk.drop 2096).take 16 = libcrux_ml_kem_cst16_off3c0Atom.bytes)
    (hT1 : (stk.drop 5808).take 512 = t1Bytes) (hT1Len : t1Bytes.length = 512)
    (hNext : ∀ stk' : List (BitVec 8),
      stk'.length = 25792 →
      (stk'.drop 12496).take 512 = t1Bytes →
      (∀ idx < 25792, (idx < 5808 ∨ 6320 ≤ idx) → (idx < 12496 ∨ 13008 ≤ idx) → stk'[idx]? = stk[idx]?) →
      (ptsTo (ab 0) .full stk' ∗ ptsTo dkPtr dqDk dkBs ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 84
          [.int .w64 0#64, .int .w64 (dkPtr + 1920#64), .int .w64 zetasPtr,
           .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64),
           .v128 dup3329, .v128 deserShiftVec, .int .w64 (ab 0 + 5808#64), .v128 cst3b70Vec] regs) :
    (ptsTo (ab 0) .full stk ∗ ptsTo dkPtr dqDk dkBs ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 83
        [.int .w64 (dkPtr + 1920#64), .int .w64 zetasPtr, .int .w64 (ab 0 + 21096#64),
         .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64)] regs := by
  let bases := phase4Bases (ab 0) dkPtr zetasPtr
  have hEv := b83_eval_ok (.int .w64 (ab 0 + 12496#64))
  cases hSa : stepLogOpsFast noRd ((decapsBlk 83).ops.take 13)
      ([SymVal.ptr 1 1920, .ptr 2 0, .ptr 0 21096, .ptr 0 20832, .ptr 0 25856]).reverse [] with
  | none => simp only [hSa] at hEv
  | some pa =>
      rcases pa with ⟨ea, wa⟩; simp only [hSa] at hEv
      rcases hEv with ⟨hWaNil, hCallArgs, hEvB⟩
      cases hSb : stepLogOpsFast ro3c0Rd ((decapsBlk 83).ops.drop 14)
          (.val (.int .w64 (ab 0 + 12496#64)) :: ea) [] with
      | none => simp only [hSb] at hEvB
      | some pb =>
          rcases pb with ⟨eb, wb⟩; simp only [hSb] at hEvB
          rcases hEvB with ⟨hVb, _, hInB, hB84Args⟩
          refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_kept)
          rw [evalPromotedBlockStep_of_eq mlkemV5Decaps768_l1 (keptAllocaPlan 25792) _ _ _ 83 decaps768_b83_blk,
              promoteBlock_kept_ops,
              show [Val.int .w64 (dkPtr + 1920#64), .int .w64 zetasPtr, .int .w64 (ab 0 + 21096#64),
                    .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64)] =
                ([SymVal.ptr 1 1920, .ptr 2 0, .ptr 0 21096, .ptr 0 20832, .ptr 0 25856]).map
                  (SymVal.eval bases) by simp [bases, phase4Bases, SymVal.eval],
              ← List.map_reverse, b83_ops_split, List.map_append]
          refine arm64WpFuncM_of_stepLogOpsFast (dkOff := 0) rfl (by simp [bases, phase4Bases]) hLen (by omega)
            (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) hSa ?_
          rw [hWaNil]; dsimp only [applyWritesRev]
          rw [List.map_cons]; dsimp only [evalPromotedOps]
          rw [envGetList_map_eval, hCallArgs]
          dsimp only [List.map, SymVal.eval, bases, phase4Bases]
          refine step_stack_memcpy_fwd (oSrc := 5808) (oDst := 12496) (n := 512)
            hCalls hAb hLen (by omega) (by omega) hT1 hT1Len ?_
          set stk1 := updateBytes stk 12496 t1Bytes
          have hLen1 : stk1.length = 25792 := by rw [updateBytes_length (by omega), hLen]
          have hRo1 : (stk1.drop 2096).take 16 = libcrux_ml_kem_cst16_off3c0Atom.bytes := by
            rw [updateBytes_slice_disjoint_left (by omega) (by omega), hRo]
          have hT1_1 : (stk1.drop 12496).take 512 = t1Bytes := updateBytes_slice_eq hT1Len (by omega)
          have hAppB : ((decapsBlk 83).ops.drop 14).map PromotedOp.orig =
              ((decapsBlk 83).ops.drop 14).map PromotedOp.orig ++ [] := (List.append_nil _).symm
          rw [hAppB]
          have hEnvB : [.int .w64 (ab 0 + 12496#64)].reverse ++ ea.map (SymVal.eval bases) =
              (.val (.int .w64 (ab 0 + 12496#64)) :: ea).map (SymVal.eval bases) := rfl
          rw [hEnvB]
          refine arm64WpFuncM_of_stepLogOpsFast (dkOff := 0) rfl (by simp [bases, phase4Bases]) hLen1 (by omega)
            (ro3c0Rd_sound hRo1) (fun _ _ _ h => by cases h) hSb ?_
          set stk2 := applyWritesRev bases stk1 wb
          have hLen2 : stk2.length = 25792 := by
            simpa [hLen1] using applyWritesRev_length bases stk1 wb (hLen1.symm ▸ hVb)
          have hPresOut := applyWritesRev_preserved_outside bases stk1 wb (hLen1.symm ▸ hVb) hInB
          have hT1_2 : (stk2.drop 12496).take 512 = t1Bytes := by
            rw [slice_eq_of_getElem? (fun j hj => hPresOut (12496 + j) (by omega) (by omega)), hT1_1]
          have hPres2 : ∀ idx < 25792, (idx < 5808 ∨ 6320 ≤ idx) → (idx < 12496 ∨ 13008 ≤ idx) →
              stk2[idx]? = stk[idx]? := by
            intro idx hI hOut1 hOut2
            rw [hPresOut idx (by omega) hOut1, updateBytes_getElem?_outside (by omega) (by omega)]
          dsimp only [evalPromotedOps]; rw [b83_term_eq]; dsimp only [evalPromotedTerm]; rw [arm64WpFuncM_ret]
          rw [envGetList_map_eval, hB84Args]
          simp only [List.map, SymVal.eval, bases, phase4Bases]
          exact hNext stk2 hLen2 hT1_2 hPres2

private theorem step_b84_loop
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {dkPtr zetasPtr : BitVec 64} {dqDk : Dfrac} {dkBs stkInit : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hDkLen : dkBs.length = 2400) (hLenInit : stkInit.length = 25792)
    (hNext : ∀ stk' : List (BitVec 8),
      stk'.length = 25792 →
      (stk'.drop 5808).take 512 =
        poly16ToBytes ((byteDecodeMod 12 ((dkBs.drop 1920).take 384)).map (BitVec.ofNat 16 ·)) →
      (∀ idx < 25792, idx < 5808 ∨ 6320 ≤ idx → stk'[idx]? = stkInit[idx]?) →
      (ptsTo (ab 0) .full stk' ∗ ptsTo dkPtr dqDk dkBs ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 85 (decaps768B85Args (ab 0) zetasPtr) regs) :
    (ptsTo (ab 0) .full stkInit ∗ ptsTo dkPtr dqDk dkBs ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 84
        [.int .w64 0#64, .int .w64 (dkPtr + 1920#64), .int .w64 zetasPtr,
         .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64),
         .v128 dup3329, .v128 deserShiftVec, .int .w64 (ab 0 + 5808#64), .v128 cst3b70Vec] regs := by
  let pkSlice := (dkBs.drop 1920).take 384
  have hPkLen : pkSlice.length = 384 := by simp [pkSlice, hDkLen]
  suffices hInd : ∀ (rem c : Nat) (stk : List (BitVec 8)),
      rem + c = 16 → c < 16 → stk.length = 25792 →
      (stk.drop 5808).take (32 * c) = polyPairPrefixBytes (deser12ModPairAt pkSlice) c →
      (∀ idx < 25792, idx < 5808 ∨ 6320 ≤ idx → stk[idx]? = stkInit[idx]?) →
      (ptsTo (ab 0) .full stk ∗ ptsTo dkPtr dqDk dkBs ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 84
          [.int .w64 (BitVec.ofNat 64 (32 * c)), .int .w64 (dkPtr + BitVec.ofNat 64 (1920 + 24 * c)),
           .int .w64 zetasPtr, .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64),
           .int .w64 (ab 0 + 25856#64), .v128 dup3329, .v128 deserShiftVec,
           .int .w64 (ab 0 + 5808#64), .v128 cst3b70Vec] regs by
    exact hInd 16 0 stkInit rfl (by omega) hLenInit (by simp [polyPairPrefixBytes_zero]) (fun _ _ _ => rfl)
  intro rem
  induction rem with
  | zero => intro c _ hSum hc; omega
  | succ rem' ih =>
      intro c stk hSum hc hLen hPref hPres
      let dkOff := 1920 + 24 * c
      let bases := phase4Bases (ab 0) (dkPtr + BitVec.ofNat 64 dkOff) zetasPtr
      let lo0 := word64OfBytesLE (AtomSep.Pure.readSlice pkSlice (24 * c) 8) 0
      let hi0 := word32OfBytesLE (AtomSep.Pure.readSlice pkSlice (24 * c + 8) 4) 0
      let lo1 := word64OfBytesLE (AtomSep.Pure.readSlice pkSlice (24 * c + 12) 8) 0
      let hi1 := word32OfBytesLE (AtomSep.Pure.readSlice pkSlice (24 * c + 20) 4) 0
      let k := BitVec.ofNat 64 (32 * c)
      let sargs : List SymVal :=
        [.val (.int .w64 k), .ptr 1 0, .val (.int .w64 zetasPtr),
         .val (.int .w64 (ab 0 + 21096#64)), .val (.int .w64 (ab 0 + 20832#64)),
         .val (.int .w64 (ab 0 + 25856#64)), .val (.v128 dup3329), .val (.v128 deserShiftVec),
         .val (.int .w64 (ab 0 + 5808#64)), .val (.v128 cst3b70Vec)]
      have hEv := b84_body_eval_ok (ab 0 + 5808#64) zetasPtr
        (ab 0 + 21096#64) (ab 0 + 20832#64) (ab 0 + 25856#64) k lo0 lo1 hi0 hi1
      dsimp only at hEv
      cases hS : stepLogOpsFast (deserRd lo0 lo1 hi0 hi1) ((decapsBlk 84).ops.take 38) sargs.reverse [] with
      | none => dsimp only [sargs] at hS; simp only [hS] at hEv
      | some p =>
          rcases p with ⟨e, w⟩
          have hS' := hS; dsimp only [sargs] at hS'; simp only [hS'] at hEv
          rcases hEv with ⟨hWNil, hAddr, hV0, hV1, hFlag, hLoopArgs, hExitArgs⟩
          refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_kept)
          rw [evalPromotedBlockStep_of_eq mlkemV5Decaps768_l1 (keptAllocaPlan 25792) _ _ _ 84 decaps768_b84_blk,
              promoteBlock_kept_ops,
              show [Val.int .w64 k, .int .w64 (dkPtr + BitVec.ofNat 64 dkOff), .int .w64 zetasPtr,
                    .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64), .int .w64 (ab 0 + 25856#64),
                    .v128 dup3329, .v128 deserShiftVec, .int .w64 (ab 0 + 5808#64), .v128 cst3b70Vec] =
                sargs.map (SymVal.eval bases) by simp [sargs, bases, phase4Bases, SymVal.eval],
              ← List.map_reverse, b84_ops_split, List.map_append]
          refine arm64WpFuncM_of_stepLogOpsFast (dkOff := dkOff) rfl rfl hLen (by omega)
            (fun _ _ _ h => by cases h) (deserRd_sound hDkLen (by omega) hc) hS ?_
          rw [hWNil]; dsimp only [applyWritesRev]
          have hDstEq : ab 0 + 5808#64 + k = ab 0 + BitVec.ofNat 64 (5808 + 32 * c) := by
            rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [k]
          have hAddrE : envGet (e.map (SymVal.eval bases)) 21 = .int .w64 (ab 0 + BitVec.ofNat 64 (5808 + 32 * c)) := by
            rw [envGet_map_eval, hAddr]; simp [SymVal.eval, hDstEq]
          have hV0E : envGet (e.map (SymVal.eval bases)) 1 = .v128 (deser12ModPairAt pkSlice c).1 := by
            rw [envGet_map_eval, hV0]; dsimp only [SymVal.eval]; rw [hwDeser12ModVec_eq]; rfl
          have hV1E : envGet (e.map (SymVal.eval bases)) 0 = .v128 (deser12ModPairAt pkSlice c).2 := by
            rw [envGet_map_eval, hV1]; dsimp only [SymVal.eval]; rw [hwDeser12ModVec_eq]; rfl
          have hFlagE : envGet (e.map (SymVal.eval bases)) 14 = .bool (decide (c = 15)) := by
            rw [envGet_map_eval, hFlag]; dsimp only [SymVal.eval]; rw [deser12_cond_eq c hc]
          refine deser12_tail5_step hLen (by omega) hAddrE hV0E hV1E hFlagE ?_
          dsimp only
          have ⟨hLen', hPref', hPresStep⟩ := deser12_prefix_step hLen hc hPref
          set stk' := updateBytes (updateBytes stk (5808 + 32 * c) (leBytes128 (deser12ModPairAt pkSlice c).1))
            (5808 + 32 * c + 16) (leBytes128 (deser12ModPairAt pkSlice c).2)
          have hPres' : ∀ idx < 25792, idx < 5808 ∨ 6320 ≤ idx → stk'[idx]? = stkInit[idx]? :=
            fun idx hI hOut => (hPresStep idx hI hOut).trans (hPres idx hI hOut)
          rw [b84_term_eq]; dsimp only [evalPromotedTerm]
          set env3 : List Val :=
            .bool (!decide (c = 15)) :: .int .w64 (ab 0 + BitVec.ofNat 64 (5808 + 32 * c + 16)) ::
            .int .w64 16#64 :: e.map (SymVal.eval bases)
          by_cases h15 : c = 15
          · subst h15
            have hCondF : (envGet env3 0).asBool = false := rfl
            rw [hCondF]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [arm64WpFuncM_ret]
            have hExitEq : envGetList env3 [48, 47, 46, 45] = decaps768B85Args (ab 0) zetasPtr := by
              rw [envGetList_cons3 _ _ _ _ _ rfl]
              dsimp only [List.map]
              rw [envGetList_map_eval, hExitArgs]; rfl
            rw [hExitEq]
            have hFull : (stk'.drop 5808).take 512 =
                poly16ToBytes ((byteDecodeMod 12 pkSlice).map (BitVec.ofNat 16 ·)) := by
              rw [show (512 : Nat) = 32 * (15 + 1) from rfl, hPref',
                  polyPairPrefixBytes_deser12Mod_eq (by omega)]
            exact hNext stk' hLen' hFull hPres'
          · have hCondT : (envGet env3 0).asBool = true := by
              simp [env3, envGet, Val.asBool, h15]
            rw [hCondT]; simp only [↓reduceIte]; rw [arm64WpFuncM_ret]
            have hKNext : k + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) := by
              apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, k]; omega
            have hDkNext : dkPtr + BitVec.ofNat 64 dkOff + 24#64 =
                dkPtr + BitVec.ofNat 64 (1920 + 24 * (c + 1)) := by
              rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, bv64_add_ofNat_add]
              congr 2
            have hLoopEq : envGetList env3 [22, 29, 48, 47, 46, 45, 44, 43, 42, 41] =
                [Val.int .w64 (BitVec.ofNat 64 (32 * (c + 1))),
                 .int .w64 (dkPtr + BitVec.ofNat 64 (1920 + 24 * (c + 1))),
                 .int .w64 zetasPtr, .int .w64 (ab 0 + 21096#64), .int .w64 (ab 0 + 20832#64),
                 .int .w64 (ab 0 + 25856#64), .v128 dup3329, .v128 deserShiftVec,
                 .int .w64 (ab 0 + 5808#64), .v128 cst3b70Vec] := by
              rw [envGetList_cons3 _ _ _ _ _ rfl]
              dsimp only [List.map]
              rw [envGetList_map_eval, hLoopArgs]
              simp only [List.map, SymVal.eval, bases, phase4Bases, hKNext, hDkNext]
            rw [hLoopEq]
            exact ih (c + 1) stk' (by omega) (by omega) hLen' hPref' hPres'

/-! ## Section 5: Public Phase 4 Theorem (`b76..b84 → b85`) -/

public section

/-- End-to-end ProofLib V5 correctness theorem for Wave 4C Phase 4 (`b76..b84 → b85`) of
    `mlkem768::incremental::decapsulate_compressed_key` under `keptAllocaPlan 25792`:
    computes `m'` spill (`[8..136)`), `(kGood, coins) = G(m' || H(pk))` (`[4624..4688)`),
    `kRej = J(z || ct)` (`[25744..25776)`), deserializes `pk_t[0..2]` into `t0` (`[11984..12496)`),
    `t1` (`[12496..13008)`), and `t2` scratch (`[5808..6320)`), leaves `[13008..18160)` zeroed and
    every byte outside `hashDeserWritten` preserved, and hands off to block `85` with
    `decaps768B85Args (ab 0) zetasPtr`. -/
theorem decaps768V5_hashDeser_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {dkPtr zetasPtr : BitVec 64} {dqDk : Dfrac}
    {dkBs ctBs m' stackIn : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hCalls : Decaps768HashDeserCallsOk envCtx)
    (hAb : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hLen : stackIn.length = 25792)
    (hDkLen : dkBs.length = 2400)
    (hCtLen : ctBs.length = 1088)
    (hMLen : m'.length = 32)
    (hHpkPtr : (stackIn.drop 2032).take 8 = leBytes64 (dkPtr + 2336#64))
    (hZPtr : (stackIn.drop 2048).take 8 = leBytes64 (dkPtr + 2368#64))
    (hRo3c0 : (stackIn.drop 2096).take 16 = libcrux_ml_kem_cst16_off3c0Atom.bytes)
    (hCt3472 : (stackIn.drop 3472).take 1088 = ctBs)
    (hMPrime : (stackIn.drop 20832).take 32 = m')
    (hCont : ∀ stackOut : List (BitVec 8),
      Decaps768HashDeserStack (ab 0) dkBs ctBs m' stackIn stackOut →
      (ptsTo (ab 0) .full stackOut ∗ ptsTo dkPtr dqDk dkBs ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 85 (decaps768B85Args (ab 0) zetasPtr) regs) :
    (ptsTo (ab 0) .full stackIn ∗ ptsTo dkPtr dqDk dkBs ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 76 (decaps768B76Args (ab 0) dkPtr zetasPtr) regs := by
  refine step_b76_to_b79 hCalls hAb hLen hDkLen hCtLen hMLen hHpkPtr hZPtr hCt3472 hMPrime ?_
  intro s79; dsimp only
  intro hLen79 hMS79 hP240_79 hGIn79 hKG79 hCo79 hJIn79 hZ79 hKR79 hPr79
  have hRo79 : (s79.drop 2096).take 16 = libcrux_ml_kem_cst16_off3c0Atom.bytes := by
    rw [slice_eq_of_getElem? (fun j hj => hPr79 (2096 + j) (by omega) (by unfold hashDeserWritten; omega)), hRo3c0]
  refine step_b79_to_b80 hLen79 hDkLen hRo79 ?_
  intro s80 hLen80 hPr80
  refine step_b80_loop hDkLen hLen80 ?_
  intro s81 hLen81 hT0_81 hPr81
  have hRo81 : (s81.drop 2096).take 16 = libcrux_ml_kem_cst16_off3c0Atom.bytes := by
    rw [slice_eq_of_getElem? (fun j hj => (hPr81 (2096 + j) (by omega) (by omega)).trans
      (hPr80 (2096 + j) (by omega) (by omega))), hRo79]
  have hT0Len : (poly16ToBytes ((byteDecodeMod 12 ((dkBs.drop 1152).take 384)).map (BitVec.ofNat 16 ·))).length = 512 := by
    rw [poly16ToBytes_length]
  refine step_b81_to_b82 hCalls hAb hLen81 hDkLen hRo81 hT0_81 hT0Len ?_
  intro s82 hLen82 hT0_82 hPr82
  refine step_b82_loop hDkLen hLen82 ?_
  intro s83 hLen83 hT1_83 hPr83
  have hRo83 : (s83.drop 2096).take 16 = libcrux_ml_kem_cst16_off3c0Atom.bytes := by
    rw [slice_eq_of_getElem? (fun j hj => (hPr83 (2096 + j) (by omega) (by omega)).trans
      ((hPr82 (2096 + j) (by omega) (by omega) (by omega)).trans
      ((hPr81 (2096 + j) (by omega) (by omega)).trans
      (hPr80 (2096 + j) (by omega) (by omega))))), hRo79]
  have hT1Len : (poly16ToBytes ((byteDecodeMod 12 ((dkBs.drop 1536).take 384)).map (BitVec.ofNat 16 ·))).length = 512 := by
    rw [poly16ToBytes_length]
  refine step_b83_to_b84 hCalls hAb hLen83 hDkLen hRo83 hT1_83 hT1Len ?_
  intro s84 hLen84 hT1_84 hPr84
  refine step_b84_loop hDkLen hLen84 ?_
  intro s85 hLen85 hT2_85 hPr85
  have hFrom79 : ∀ idx < 25792,
      (idx < 5808 ∨ 6320 ≤ idx) → (idx < 11984 ∨ 13008 ≤ idx) → s85[idx]? = s79[idx]? := by
    intro idx hI hA hB
    exact (hPr85 idx hI hA).trans <|
      (hPr84 idx hI hA (by omega)).trans <|
      (hPr83 idx hI hA).trans <|
      (hPr82 idx hI hA (by omega)).trans <|
      (hPr81 idx hI hA).trans (hPr80 idx hI hA)
  have hT0_85 : (s85.drop 11984).take 512 =
      poly16ToBytes ((byteDecodeMod 12 ((dkBs.drop 1152).take 384)).map (BitVec.ofNat 16 ·)) := by
    rw [slice_eq_of_getElem? (fun j hj =>
      (hPr85 (11984 + j) (by omega) (by omega)).trans <|
      (hPr84 (11984 + j) (by omega) (by omega) (by omega)).trans <|
      (hPr83 (11984 + j) (by omega) (by omega))), hT0_82]
  have hT1_85 : (s85.drop 12496).take 512 =
      poly16ToBytes ((byteDecodeMod 12 ((dkBs.drop 1536).take 384)).map (BitVec.ofNat 16 ·)) := by
    rw [slice_eq_of_getElem? (fun j hj => hPr85 (12496 + j) (by omega) (by omega)), hT1_84]
  have hZeroTail : (s85.drop 13008).take 5152 = List.replicate 5152 0#8 := by
    have hSub := drop_take_subslice (bs := s79) (o1 := 12496) (l1 := 5664) (o2 := 512) (l2 := 5152) (by omega)
    rw [hZ79, List.drop_replicate, List.take_replicate, show min 5152 (5664 - 512) = 5152 by decide] at hSub
    rw [slice_eq_of_getElem? (fun j hj => hFrom79 (13008 + j) (by omega) (by omega) (by omega)), ← hSub]
  refine hCont s85 ⟨hLen85, ?_, ?_, ?_, ?_, ?_, ?_, hT2_85, hT0_85, hT1_85, hZeroTail, ?_, ?_⟩
  · rw [slice_eq_of_getElem? (fun j hj => hFrom79 (8 + j) (by omega) (by omega) (by omega)), hMS79]
  · rw [slice_eq_of_getElem? (fun j hj => hFrom79 (240 + j) (by omega) (by omega) (by omega)), hP240_79]
  · rw [slice_eq_of_getElem? (fun j hj => hFrom79 (4560 + j) (by omega) (by omega) (by omega)), hGIn79]
  · rw [slice_eq_of_getElem? (fun j hj => hFrom79 (4624 + j) (by omega) (by omega) (by omega)), hKG79]
  · rw [slice_eq_of_getElem? (fun j hj => hFrom79 (4656 + j) (by omega) (by omega) (by omega)), hCo79]
  · rw [slice_eq_of_getElem? (fun j hj => hFrom79 (4688 + j) (by omega) (by omega) (by omega)), hJIn79]
  · rw [slice_eq_of_getElem? (fun j hj => hFrom79 (25744 + j) (by omega) (by omega) (by omega)), hKR79]
  · intro idx hI hNW
    exact (hFrom79 idx hI (by unfold hashDeserWritten at hNW; omega)
      (by unfold hashDeserWritten at hNW; omega)).trans (hPr79 idx hI hNW)

end

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768V5HashDeser
