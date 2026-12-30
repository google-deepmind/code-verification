/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import GeneratedLean.VDec.MlKemV5KyberDecDecompShards.Meta -- proof-setup: allow-public-import
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Hash.Keccak
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs -- proof-setup: allow-public-import

import ProofLib.Arm64.Sep.Tactics
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs

/-!
# Wave 4C Phase 4 (`b77..b87 → b88`) of `kyber_decapsulate` (ProofLib V5)

Proves the hash and public-key deserialization phase of `neon::kyber_decapsulate`
(`GeneratedLean.VDec.MlKemV5KyberDecDecomp.mlkemV5KyberDec_l1`) under `keptAllocaPlan 34800`:
1. `b77..b79`:
   - Spills `m'` (32 B from `stack[28496..28528)`) as 32 zero-extended `u32` words into
     `stack[0..128)` (`kyberDecMSpillBytes`) and packs `m' || H(pk)` (64 B, reading `H(pk)` from
     `skPtr + 3104`) into `stack[2560..2624)`.
   - Invokes `keccak2<72, 0x06>` (`sym 15`, `ccId 1`) to compute `(kGood, coins) = G(m' || H(pk))`
     and stores `kGood` at `stack[2624..2656)` and `coins` at `stack[2656..2688)`.
   - Reads `z` (`skPtr + 3136`, 32 B) into `stack[2688..2720)` and `memcpy`s `ct` (`1568` B from
     `ctPtr`) into `stack[2720..4288)`, forming `z || ct` (`1600` B).
   - Invokes `keccak2<136, 0x1f>` (`sym 16`, `ccId 3`) to compute `kRej = J(z || ct)` (`32` B)
     into `stack[34560..34592)`.
   - Zeroes `stack[14560..24832)` (`10240` B via `memset` + `32` B via two `w128` stores).
2. `b80..b87 → b88`:
   - Runs four 16-iteration NEON 12-bit mod-`3329` deserialization loops unpacking `pk_t[0..3]`
     (`sk[1536..3072)`, `4 * 384` B) into `t0` (`[22752..23264)`), `t1` (`[23264..23776)`),
     `t2` (`[23776..24288)`), and `t3` scratch (`[4288..4800)`), leaving `A^T` (`[14560..22752)`),
     `t3` destination (`[24288..24800)`), and tail (`[24800..24832)`) zeroed and every byte
     outside `kyberDecHashDeserWritten` preserved.
   - Hands off to `b88` with `kyberDecB88Args (ab 0)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 16384

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecV5HashDeser

open Arm64 (setSimdLane)
open Arm64.Process (ProcessOutcome)
open AsmCore (leBytes32 leBytes64 leBytes128 word16OfBytesLE word32OfBytesLE word64OfBytesLE
  word128OfBytesLE)
open AtomSep (Dfrac Entails SepProp emp ptsTo ptsTo_append)
open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open CryptoGames.SHA3 (sha3_512List shake256List)
open CryptoGames.MLKEM (Poly16 byteDecodeMod bytesToPoly16)
open GeneratedLean.VDec.MlKemV5KyberDecDecomp (mlkemV5KyberDec_l1)
open LibsignalBinary.Generated.Crypto (cst16_off2110Atom)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim
  (disjointRange evalMlKemRaw evalMlKemRaw_sound keptAllocaPlan evalPromotedOps_append_bind)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (memcpyFullV4Spec)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (keccakSlicePairBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs
  (cst3b70Vec poly16ToBytes poly16ToBytes_length pairSlotsBytes pairSlotsBytes_length
   bytesToPoly16_poly16ToBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
  (deser12RawVec deser12ModVec deser12RawPairAt deser12ModPairAt deser12ModPoly_spec
   polyPairPrefixBytes polyPairPrefixBytes_zero polyPairPrefixBytes_length polyPairPrefixBytes_succ
   word128_readSlice16_eq_polyVec128)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (cst16_off2110_word128)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (dup4x32 simdIns32 lane32_simdIns32)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
  (PolyVec128 dup8x16 pack4x32 lane32 ext_lane32)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
  (simdAdd8h simdCmhs8h simdTbl16b simdUshl8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
  (sha3_512List_length shake256List_length)

/-! ## Section 1: Public Interface (Contracts, Entry/Exit Args, & Stack Invariant) -/

public section

/-- V5 `memset` specification overwriting initialized `dstBs` (`sym 0`, `ccId 1`). -/
@[expose] def kyberDecHashMemsetFullV4Spec (ccId : CallConvId) (dstBs : List (BitVec 8)) :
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

/-- V5 `keccak2<72, 0x06>` (`SHA3-512`) single-buffer specification (`sym 15`, `ccId 1`)
    overwriting initialized 64-byte output slices `old0`, `old1`. -/
@[expose] def kyberDecKeccak72_06SingleFullV4Spec (ccId : CallConvId)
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

/-- V5 `keccak2<136, 0x1f>` (`SHAKE-256`) single-buffer specification (`sym 16`, `ccId 3`)
    overwriting initialized `outLen`-byte output slices `old0`, `old1`. -/
@[expose] def kyberDecKeccak136_1fSingleFullV4Spec (ccId : CallConvId) (outLen : Nat)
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

/-- External callee assumptions needed by Phase 4 (`b77..b87`):
    `sym 0` = `memset` (`ccId 1`), `sym 2` = `memcpy` (`ccId 1`),
    `sym 15` = `keccak2<72, 0x06>` (`ccId 1`), and `sym 16` = `keccak2<136, 0x1f>` (`ccId 3`). -/
structure KyberDecHashDeserCallsOk (envCtx : Arm64EnvCtx) (dqCt : Dfrac) : Prop where
  memset_ok : ∀ dstBs : List (BitVec 8),
    envCtx.calls 0 1 (kyberDecHashMemsetFullV4Spec 1 dstBs)
  memcpy_full_ok : ∀ dstBs srcBs : List (BitVec 8),
    envCtx.calls 2 1 (memcpyFullV4Spec 1 .full dstBs srcBs)
  memcpy_ct_ok : ∀ dstBs srcBs : List (BitVec 8),
    envCtx.calls 2 1 (memcpyFullV4Spec 1 dqCt dstBs srcBs)
  keccak72_ok : ∀ (p : BitVec 64) (msg old0 old1 : List (BitVec 8)),
    envCtx.calls 15 1 (kyberDecKeccak72_06SingleFullV4Spec 1 .full .full p msg old0 old1)
  keccak1f32_ok : ∀ (p : BitVec 64) (msg old0 old1 : List (BitVec 8)),
    envCtx.calls 16 3 (kyberDecKeccak136_1fSingleFullV4Spec 3 32 .full .full p msg old0 old1)

/-- Exact 128-byte spilled layout of `m'` at `ab 0 + 0 .. ab 0 + 128`. -/
@[expose] def kyberDecMSpillBytes (m' : List (BitVec 8)) : List (BitVec 8) :=
  let w := fun i => leBytes32 ((m'.getD i 0#8).zeroExtend 32)
  w 1 ++ w 0 ++ w 3 ++ w 2 ++ w 4 ++ w 5 ++ w 7 ++ w 6 ++
  w 8 ++ w 9 ++ w 11 ++ w 10 ++ w 12 ++ w 13 ++ w 14 ++ w 15 ++
  w 17 ++ w 16 ++ w 18 ++ w 19 ++ w 21 ++ w 20 ++ w 22 ++ w 23 ++
  w 25 ++ w 24 ++ w 29 ++ w 26 ++ w 27 ++ w 31 ++ w 30 ++ w 28

/-- Exact 5 entry arguments `[x20, x23, x26, x29, x24]` passed from `b76` into block `77`
    (definitionally equal to `KyberDecV5CpaDec.kyberDecB77Args`). -/
@[expose] def kyberDecB77Args (ab0 skPtr ctPtr : BitVec 64) : List Val :=
  [ .int .w64 (ab0 + 28760#64),
    .int .w64 ctPtr,
    .int .w64 (ab0 + 28496#64),
    .int .w64 (ab0 + 34864#64),
    .int .w64 (skPtr + 384#64) ]

/-- Exact 3 exit arguments `[x20, x26, x29]` passed from `b87` into block `88`. -/
@[expose] def kyberDecB88Args (ab0 : BitVec 64) : List Val :=
  [ .int .w64 (ab0 + 28760#64),
    .int .w64 (ab0 + 28496#64),
    .int .w64 (ab0 + 34864#64) ]

/-- Complete set of stack byte offsets within `alloca 0` (`[0, 34800)`) modified by `b77..b87`.
    Every index outside `kyberDecHashDeserWritten` is preserved byte-for-byte from `b77` to `b88`. -/
@[expose] def kyberDecHashDeserWritten (idx : Nat) : Prop :=
  (0 ≤ idx ∧ idx < 128) ∨
  (2560 ≤ idx ∧ idx < 4800) ∨
  (14560 ≤ idx ∧ idx < 24832) ∨
  (30576 ≤ idx ∧ idx < 30608) ∨
  (34560 ≤ idx ∧ idx < 34592)

/-- Complete post-state invariant on `alloca 0` (`34800` B at `ab 0`) upon entering block `88`. -/
structure KyberDecHashDeserStack
    (skBs ctBs m' stackIn stackOut : List (BitVec 8)) : Prop where
  len : stackOut.length = 34800
  mSpill_eq : (stackOut.drop 0).take 128 = kyberDecMSpillBytes m'
  gIn_eq : (stackOut.drop 2560).take 64 = m' ++ (skBs.drop 3104).take 32
  kGood_eq : (stackOut.drop 2624).take 32 =
    (sha3_512List (m' ++ (skBs.drop 3104).take 32)).take 32
  coins_eq : (stackOut.drop 2656).take 32 =
    (sha3_512List (m' ++ (skBs.drop 3104).take 32)).drop 32
  jIn_eq : (stackOut.drop 2688).take 1600 = (skBs.drop 3136).take 32 ++ ctBs
  t3_scratch_eq : (stackOut.drop 4288).take 512 =
    poly16ToBytes ((byteDecodeMod 12 ((skBs.drop 2688).take 384)).map (BitVec.ofNat 16 ·))
  aZero_eq : (stackOut.drop 14560).take 8192 = List.replicate 8192 0#8
  t0_eq : (stackOut.drop 22752).take 512 =
    poly16ToBytes ((byteDecodeMod 12 ((skBs.drop 1536).take 384)).map (BitVec.ofNat 16 ·))
  t1_eq : (stackOut.drop 23264).take 512 =
    poly16ToBytes ((byteDecodeMod 12 ((skBs.drop 1920).take 384)).map (BitVec.ofNat 16 ·))
  t2_eq : (stackOut.drop 23776).take 512 =
    poly16ToBytes ((byteDecodeMod 12 ((skBs.drop 2304).take 384)).map (BitVec.ofNat 16 ·))
  t3_dstZero_eq : (stackOut.drop 24288).take 512 = List.replicate 512 0#8
  tailZero32_eq : (stackOut.drop 24800).take 32 = List.replicate 32 0#8
  kRej_eq : (stackOut.drop 34560).take 32 =
    shake256List 32 ((skBs.drop 3136).take 32 ++ ctBs)
  preserved : ∀ idx < 34800, ¬ kyberDecHashDeserWritten idx → stackOut[idx]? = stackIn[idx]?

/-- O(1) validity of `keptAllocaPlan 34800` for `mlkemV5KyberDec_l1`. -/
theorem kyberDecV5_hashDeser_keptPlan_valid :
    checkMem2Reg mlkemV5KyberDec_l1 (keptAllocaPlan 34800) = true := by
  have hA : mlkemV5KyberDec_l1.allocas = [{ size := 34800, align := 16 }] := rfl
  simp only [checkMem2Reg, checkPlanValid, checkPlanLayout, checkEntryAbs, keptAllocaPlan, hA]
  decide

end

/-! ## Section 2: Private `updateBytes`, Slice, & `ptsTo` Call-Framing Helpers -/

private theorem bv64_add_toNat_le {base : BitVec 64} {n off len : Nat}
    (hVa : base.toNat + n ≤ 2 ^ 64) (hOff : off + len ≤ n) :
    (base + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  by_cases h0 : len = 0
  · subst h0; have := (base + BitVec.ofNat 64 off).isLt; omega
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
    rw [h1, Nat.mod_eq_of_lt (by omega)]; omega

private theorem updateBytes_length {bs patch : List (BitVec 8)} {off : Nat}
    (hOff : off + patch.length ≤ bs.length) :
    (updateBytes bs off patch).length = bs.length := by
  simp only [updateBytes, List.length_append, List.length_take, List.length_drop]; omega

private theorem updateBytes_getElem?_outside {bs patch : List (BitVec 8)} {off idx : Nat}
    (hOff : off + patch.length ≤ bs.length)
    (hOut : idx < off ∨ off + patch.length ≤ idx) :
    (updateBytes bs off patch)[idx]? = bs[idx]? := by
  unfold updateBytes
  have hTakeLen : (bs.take off).length = off := by rw [List.length_take]; omega
  rcases hOut with hLt | hGe
  · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt hLt]
  · rw [List.getElem?_append_right (by rw [List.length_append, hTakeLen]; omega),
        List.length_append, hTakeLen, List.getElem?_drop,
        show off + patch.length + (idx - (off + patch.length)) = idx by omega]

private theorem updateBytes_slice_eq {bs patch : List (BitVec 8)} {off : Nat}
    (hOff : off + patch.length ≤ bs.length) :
    ((updateBytes bs off patch).drop off).take patch.length = patch := by
  unfold updateBytes
  have hTakeLen : (bs.take off).length = off := by rw [List.length_take]; omega
  rw [List.append_assoc, List.drop_append, hTakeLen, Nat.sub_self, List.drop_zero,
      List.drop_of_length_le (by omega), List.nil_append, List.take_left' rfl]

private theorem updateBytes_slice_disjoint {bs patch : List (BitVec 8)} {off a len : Nat}
    (hOff : off + patch.length ≤ bs.length)
    (hDisj : a + len ≤ off ∨ off + patch.length ≤ a) :
    ((updateBytes bs off patch).drop a).take len = (bs.drop a).take len := by
  have hLen := updateBytes_length hOff
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, List.getElem?_take]
  by_cases hi : i < len
  · simp only [hi, ↓reduceIte, List.getElem?_drop]
    exact updateBytes_getElem?_outside hOff (by omega)
  · simp [hi]

private theorem slice_append_adjacent {bs : List (BitVec 8)} {a l1 l2 : Nat} :
    (bs.drop a).take l1 ++ (bs.drop (a + l1)).take l2 = (bs.drop a).take (l1 + l2) := by
  have h1 : ((bs.drop a).take (l1 + l2)).take l1 = (bs.drop a).take l1 := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have h2 : ((bs.drop a).take (l1 + l2)).drop l1 = (bs.drop (a + l1)).take l2 := by
    rw [List.drop_take, List.drop_drop, show l1 + l2 - l1 = l2 by omega]
  rw [← h1, ← h2, List.take_append_drop]

private theorem slice_sub_eq {bs : List (BitVec 8)} {a b l1 l2 : Nat}
    (hSub : b + l2 ≤ l1) :
    (((bs.drop a).take l1).drop b).take l2 = (bs.drop (a + b)).take l2 := by
  rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]

private theorem ptsTo_split_slice {base : BitVec 64} {bs : List (BitVec 8)} {off len : Nat}
    (hOff : off + len ≤ bs.length) (hVa : base.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo base .full bs =
      (ptsTo base .full (bs.take off) ∗
       ptsTo (base + BitVec.ofNat 64 off) .full ((bs.drop off).take len) ∗
       ptsTo (base + BitVec.ofNat 64 (off + len)) .full (bs.drop (off + len))) := by
  have _ := hVa
  have hDecomp : bs = bs.take off ++ ((bs.drop off).take len ++ bs.drop (off + len)) := by
    have hD : bs.drop off = (bs.drop off).take len ++ bs.drop (off + len) := by
      conv_lhs => rw [← List.take_append_drop len (bs.drop off), List.drop_drop]
    rw [← hD, List.take_append_drop]
  have hL1 : (bs.take off).length = off := by rw [List.length_take]; omega
  have hL2 : ((bs.drop off).take len).length = len := by rw [List.length_take, List.length_drop]; omega
  have hL3 : (bs.drop (off + len)).length = bs.length - (off + len) := List.length_drop
  conv_lhs => rw [hDecomp]
  rw [ptsTo_append (by rw [List.length_append, hL1, hL2, hL3]; omega), hL1,
      ptsTo_append (by rw [hL2, hL3]; omega), hL2,
      BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem ptsTo_unsplit_slice {base : BitVec 64} {bs patch : List (BitVec 8)} {off : Nat}
    (hOff : off + patch.length ≤ bs.length) (hVa : base.toNat + bs.length ≤ 2 ^ 64) :
    (ptsTo base .full (bs.take off) ∗
     ptsTo (base + BitVec.ofNat 64 off) .full patch ∗
     ptsTo (base + BitVec.ofNat 64 (off + patch.length)) .full (bs.drop (off + patch.length))) =
    ptsTo base .full (updateBytes bs off patch) := by
  have hLen := updateBytes_length hOff
  conv_rhs => rw [ptsTo_split_slice (off := off) (len := patch.length) (by rw [hLen]; exact hOff)
                    (by rw [hLen]; exact hVa)]
  have h1 : (updateBytes bs off patch).take off = bs.take off := by
    have := updateBytes_slice_disjoint (a := 0) (len := off) hOff (Or.inl (by omega))
    simpa using this
  have h2 : ((updateBytes bs off patch).drop off).take patch.length = patch :=
    updateBytes_slice_eq hOff
  have h3 : (updateBytes bs off patch).drop (off + patch.length) = bs.drop (off + patch.length) := by
    have := updateBytes_slice_disjoint (a := off + patch.length)
      (len := bs.length - (off + patch.length)) hOff (Or.inr (by omega))
    rw [List.take_of_length_le (by rw [List.length_drop, hLen]),
        List.take_of_length_le (by rw [List.length_drop])] at this
    exact this
  rw [h1, h2, h3]

private theorem ptsTo_split_two_slices {base : BitVec 64} {bs : List (BitVec 8)}
    {a la b lb : Nat} (hAB : a + la ≤ b) (hB : b + lb ≤ bs.length)
    (hVa : base.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo base .full bs =
      (ptsTo (base + BitVec.ofNat 64 a) .full ((bs.drop a).take la) ∗
       ptsTo (base + BitVec.ofNat 64 b) .full ((bs.drop b).take lb) ∗
       (ptsTo base .full (bs.take a) ∗
        ptsTo (base + BitVec.ofNat 64 (a + la)) .full ((bs.drop (a + la)).take (b - (a + la))) ∗
        ptsTo (base + BitVec.ofNat 64 (b + lb)) .full (bs.drop (b + lb)))) := by
  rw [ptsTo_split_slice (off := a) (len := la) (by omega) hVa]
  have hDropLen : (bs.drop (a + la)).length = bs.length - (a + la) := List.length_drop
  have hVa2 : (base + BitVec.ofNat 64 (a + la)).toNat + (bs.drop (a + la)).length ≤ 2 ^ 64 := by
    rw [hDropLen]; exact bv64_add_toNat_le hVa (by omega)
  rw [ptsTo_split_slice (off := b - (a + la)) (len := lb) (by rw [hDropLen]; omega) hVa2]
  simp only [List.take_drop, List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add,
    show a + la + (b - (a + la)) = b by omega,
    show a + la + (b - (a + la) + lb) = b + lb by omega]
  sep_perm

private theorem ptsTo_unsplit_two_slices_second {base : BitVec 64} {bs patchB : List (BitVec 8)}
    {a la b : Nat} (hAB : a + la ≤ b) (hB : b + patchB.length ≤ bs.length)
    (hVa : base.toNat + bs.length ≤ 2 ^ 64) :
    (ptsTo (base + BitVec.ofNat 64 a) .full ((bs.drop a).take la) ∗
     ptsTo (base + BitVec.ofNat 64 b) .full patchB ∗
     (ptsTo base .full (bs.take a) ∗
      ptsTo (base + BitVec.ofNat 64 (a + la)) .full ((bs.drop (a + la)).take (b - (a + la))) ∗
      ptsTo (base + BitVec.ofNat 64 (b + patchB.length)) .full (bs.drop (b + patchB.length)))) =
    ptsTo base .full (updateBytes bs b patchB) := by
  have hLen := updateBytes_length hB
  conv_rhs => rw [ptsTo_split_two_slices (a := a) (la := la) (b := b) (lb := patchB.length) hAB
                    (by rw [hLen]; exact hB) (by rw [hLen]; exact hVa)]
  have h1 : ((updateBytes bs b patchB).drop a).take la = (bs.drop a).take la :=
    updateBytes_slice_disjoint hB (Or.inl hAB)
  have h2 : ((updateBytes bs b patchB).drop b).take patchB.length = patchB :=
    updateBytes_slice_eq hB
  have h3 : (updateBytes bs b patchB).take a = bs.take a := by
    have := updateBytes_slice_disjoint (a := 0) (len := a) hB (Or.inl (by omega))
    simpa using this
  have h4 : ((updateBytes bs b patchB).drop (a + la)).take (b - (a + la)) =
      (bs.drop (a + la)).take (b - (a + la)) :=
    updateBytes_slice_disjoint hB (Or.inl (by omega))
  have h5 : (updateBytes bs b patchB).drop (b + patchB.length) = bs.drop (b + patchB.length) := by
    have := updateBytes_slice_disjoint (a := b + patchB.length)
      (len := bs.length - (b + patchB.length)) hB (Or.inr (by omega))
    rw [List.take_of_length_le (by rw [List.length_drop, hLen]),
        List.take_of_length_le (by rw [List.length_drop])] at this
    exact this
  rw [h1, h2, h3, h4, h5]

private theorem ptsTo_split_four_slices {base : BitVec 64} {bs : List (BitVec 8)}
    {a la b lb c lc d ld : Nat}
    (h1 : a + la ≤ b) (h2 : b + lb ≤ c) (h3 : c + lc ≤ d) (h4 : d + ld ≤ bs.length)
    (hVa : base.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo base .full bs =
      (ptsTo (base + BitVec.ofNat 64 a) .full ((bs.drop a).take la) ∗
       ptsTo (base + BitVec.ofNat 64 b) .full ((bs.drop b).take lb) ∗
       ptsTo (base + BitVec.ofNat 64 c) .full ((bs.drop c).take lc) ∗
       ptsTo (base + BitVec.ofNat 64 d) .full ((bs.drop d).take ld) ∗
       (ptsTo base .full (bs.take a) ∗
        ptsTo (base + BitVec.ofNat 64 (a + la)) .full ((bs.drop (a + la)).take (b - (a + la))) ∗
        ptsTo (base + BitVec.ofNat 64 (b + lb)) .full ((bs.drop (b + lb)).take (c - (b + lb))) ∗
        ptsTo (base + BitVec.ofNat 64 (c + lc)) .full ((bs.drop (c + lc)).take (d - (c + lc))) ∗
        ptsTo (base + BitVec.ofNat 64 (d + ld)) .full (bs.drop (d + ld)))) := by
  rw [ptsTo_split_two_slices (a := a) (la := la) (b := b) (lb := lb) h1 (by omega) hVa]
  have hDropLen : (bs.drop (b + lb)).length = bs.length - (b + lb) := List.length_drop
  have hVa2 : (base + BitVec.ofNat 64 (b + lb)).toNat + (bs.drop (b + lb)).length ≤ 2 ^ 64 := by
    rw [hDropLen]; exact bv64_add_toNat_le hVa (by omega)
  rw [ptsTo_split_two_slices (a := c - (b + lb)) (la := lc) (b := d - (b + lb)) (lb := ld)
        (by omega) (by rw [hDropLen]; omega) hVa2]
  simp only [List.take_drop, List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add,
    show b + lb + (c - (b + lb)) = c by omega,
    show b + lb + (d - (b + lb)) = d by omega,
    show b + lb + (c - (b + lb) + lc) = c + lc by omega,
    show b + lb + (d - (b + lb) + ld) = d + ld by omega,
    show d - (b + lb) - (c - (b + lb) + lc) = d - (c + lc) by omega]
  sep_perm

private theorem ptsTo_unsplit_four_slices {base : BitVec 64} {bs bs' : List (BitVec 8)}
    {a la b lb c lc d ld : Nat}
    (h1 : a + la ≤ b) (h2 : b + lb ≤ c) (h3 : c + lc ≤ d) (h4 : d + ld ≤ bs.length)
    (hLen : bs'.length = bs.length)
    (hVa : base.toNat + bs.length ≤ 2 ^ 64)
    (hG0 : bs'.take a = bs.take a)
    (hG1 : (bs'.drop (a + la)).take (b - (a + la)) = (bs.drop (a + la)).take (b - (a + la)))
    (hG2 : (bs'.drop (b + lb)).take (c - (b + lb)) = (bs.drop (b + lb)).take (c - (b + lb)))
    (hG3 : (bs'.drop (c + lc)).take (d - (c + lc)) = (bs.drop (c + lc)).take (d - (c + lc)))
    (hG4 : bs'.drop (d + ld) = bs.drop (d + ld)) :
    (ptsTo (base + BitVec.ofNat 64 a) .full ((bs'.drop a).take la) ∗
     ptsTo (base + BitVec.ofNat 64 b) .full ((bs'.drop b).take lb) ∗
     ptsTo (base + BitVec.ofNat 64 c) .full ((bs'.drop c).take lc) ∗
     ptsTo (base + BitVec.ofNat 64 d) .full ((bs'.drop d).take ld) ∗
     (ptsTo base .full (bs.take a) ∗
      ptsTo (base + BitVec.ofNat 64 (a + la)) .full ((bs.drop (a + la)).take (b - (a + la))) ∗
      ptsTo (base + BitVec.ofNat 64 (b + lb)) .full ((bs.drop (b + lb)).take (c - (b + lb))) ∗
      ptsTo (base + BitVec.ofNat 64 (c + lc)) .full ((bs.drop (c + lc)).take (d - (c + lc))) ∗
      ptsTo (base + BitVec.ofNat 64 (d + ld)) .full (bs.drop (d + ld)))) =
    ptsTo base .full bs' := by
  conv_rhs => rw [ptsTo_split_four_slices h1 h2 h3 (by rw [hLen]; exact h4) (by rw [hLen]; exact hVa)]
  rw [hG0, hG1, hG2, hG3, hG4]

/-! ### Reusable `FuncM.call` Step Lemmas on `stack` (`ab 0`) -/

private theorem call_memset_stack {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {ab0 : BitVec 64} {stack : List (BitVec 8)} {dstOff len : Nat} {F : SepProp}
    {k : List Val → FuncM α}
    (hMemset : ∀ dstBs : List (BitVec 8),
      envCtx.calls 0 1 (kyberDecHashMemsetFullV4Spec 1 dstBs))
    (hLen : stack.length = 34800)
    (hVa : ab0.toNat + 34800 ≤ 2 ^ 64)
    (hOff : dstOff + len ≤ 34800)
    (hCont : (ptsTo ab0 .full (updateBytes stack dstOff (List.replicate len 0#8)) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (k [.int .w64 (ab0 + BitVec.ofNat 64 dstOff)])) :
    (ptsTo ab0 .full stack ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 0 1 [.int .w64 (ab0 + BitVec.ofNat 64 dstOff), .int .w64 0#64,
                    .int .w64 (BitVec.ofNat 64 len)] k) := by
  have hLenN : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  let oldSlice := (stack.drop dstOff).take len
  have hOldLen : oldSlice.length = len := by
    simp only [oldSlice, List.length_take, List.length_drop, hLen]; omega
  rw [ptsTo_split_slice (by rw [hLen]; exact hOff) (by rw [hLen]; exact hVa)]
  refine Entails.trans ?_ (wpFuncM_call_intro arm64V4Arch envCtx cfg (fun o _ => onExit o)
    (kyberDecHashMemsetFullV4Spec 1 oldSlice) (hMemset oldSlice)
    (P := ptsTo ab0 .full (stack.take dstOff) ∗
          ptsTo (ab0 + BitVec.ofNat 64 (dstOff + len)) .full (stack.drop (dstOff + len)) ∗ F)
    (fun rets => ?_))
  · simp only [kyberDecHashMemsetFullV4Spec, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Val.as64]
    have hPure : oldSlice.length = (BitVec.ofNat 64 len).toNat ∧
        (ab0 + BitVec.ofNat 64 dstOff).toNat + (BitVec.ofNat 64 len).toNat ≤ 2 ^ 64 :=
      ⟨by rw [hLenN, hOldLen], by rw [hLenN]; exact bv64_add_toNat_le hVa hOff⟩
    change _ ⊢ (⌜_⌝ ∗ ptsTo _ .full oldSlice) ∗ _
    refine Entails.trans ?_ (AtomSep.sepConj_mono
      (AtomSep.pure_sepConj_intro_left hPure Entails.rfl) Entails.rfl)
    sep_perm
  · simp only [kyberDecHashMemsetFullV4Spec, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Val.as64, hLenN]
    have hPerm :
        ((ptsTo ab0 .full (stack.take dstOff) ∗
          ptsTo (ab0 + BitVec.ofNat 64 (dstOff + len)) .full (stack.drop (dstOff + len)) ∗ F) ∗
         (ptsTo (ab0 + BitVec.ofNat 64 dstOff) .full (List.replicate len ((0#64 : BitVec 64).truncate 8)) ∗
          ⌜rets = [.int .w64 (ab0 + BitVec.ofNat 64 dstOff)]⌝)) ⊢
        (⌜rets = [.int .w64 (ab0 + BitVec.ofNat 64 dstOff)]⌝ ∗
         (ptsTo ab0 .full (stack.take dstOff) ∗
          ptsTo (ab0 + BitVec.ofNat 64 dstOff) .full (List.replicate len ((0#64 : BitVec 64).truncate 8)) ∗
          ptsTo (ab0 + BitVec.ofNat 64 (dstOff + len)) .full (stack.drop (dstOff + len)) ∗ F)) := by
      sep_perm
    refine Entails.trans hPerm (AtomSep.pure_sepConj_elim_left fun hRet => ?_)
    subst hRet
    have hZ : (0#64 : BitVec 64).truncate 8 = 0#8 := rfl
    rw [hZ]
    have hMerge := ptsTo_unsplit_slice (base := ab0) (bs := stack)
      (patch := List.replicate len 0#8) (off := dstOff)
      (by rw [List.length_replicate, hLen]; exact hOff) (by rw [hLen]; exact hVa)
    rw [List.length_replicate] at hMerge
    refine Entails.trans ?_ hCont
    rw [← hMerge]; sep_perm

private theorem call_memcpy_ext_stack {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {ab0 srcPtr : BitVec 64} {dqSrc : Dfrac} {stack srcBs : List (BitVec 8)}
    {dstOff len : Nat} {F : SepProp} {k : List Val → FuncM α}
    (hMemcpy : ∀ dstBs sBs : List (BitVec 8),
      envCtx.calls 2 1 (memcpyFullV4Spec 1 dqSrc dstBs sBs))
    (hLen : stack.length = 34800)
    (hVa : ab0.toNat + 34800 ≤ 2 ^ 64)
    (hSrcVa : srcPtr.toNat + len ≤ 2 ^ 64)
    (hSrcLen : srcBs.length = len)
    (hOff : dstOff + len ≤ 34800)
    (hCont : (ptsTo ab0 .full (updateBytes stack dstOff srcBs) ∗ ptsTo srcPtr dqSrc srcBs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (k [.int .w64 (ab0 + BitVec.ofNat 64 dstOff)])) :
    (ptsTo ab0 .full stack ∗ ptsTo srcPtr dqSrc srcBs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 2 1 [.int .w64 (ab0 + BitVec.ofNat 64 dstOff), .int .w64 srcPtr,
                    .int .w64 (BitVec.ofNat 64 len)] k) := by
  have hLenN : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  let oldSlice := (stack.drop dstOff).take len
  have hOldLen : oldSlice.length = len := by
    simp only [oldSlice, List.length_take, List.length_drop, hLen]; omega
  rw [ptsTo_split_slice (by rw [hLen]; exact hOff) (by rw [hLen]; exact hVa)]
  refine Entails.trans ?_ (wpFuncM_call_intro arm64V4Arch envCtx cfg (fun o _ => onExit o)
    (memcpyFullV4Spec 1 dqSrc oldSlice srcBs) (hMemcpy oldSlice srcBs)
    (P := ptsTo ab0 .full (stack.take dstOff) ∗
          ptsTo (ab0 + BitVec.ofNat 64 (dstOff + len)) .full (stack.drop (dstOff + len)) ∗ F)
    (fun rets => ?_))
  · simp only [memcpyFullV4Spec, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Val.as64]
    have hPure : oldSlice.length = (BitVec.ofNat 64 len).toNat ∧
        srcBs.length = (BitVec.ofNat 64 len).toNat ∧
        (ab0 + BitVec.ofNat 64 dstOff).toNat + (BitVec.ofNat 64 len).toNat ≤ 2 ^ 64 ∧
        srcPtr.toNat + (BitVec.ofNat 64 len).toNat ≤ 2 ^ 64 :=
      ⟨by rw [hLenN, hOldLen], by rw [hLenN, hSrcLen],
       by rw [hLenN]; exact bv64_add_toNat_le hVa hOff, by rw [hLenN]; exact hSrcVa⟩
    change _ ⊢ (⌜_⌝ ∗ ptsTo _ .full oldSlice ∗ ptsTo srcPtr dqSrc srcBs) ∗ _
    refine Entails.trans ?_ (AtomSep.sepConj_mono
      (AtomSep.pure_sepConj_intro_left hPure Entails.rfl) Entails.rfl)
    sep_perm
  · simp only [memcpyFullV4Spec, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Val.as64]
    have hPerm :
        ((ptsTo ab0 .full (stack.take dstOff) ∗
          ptsTo (ab0 + BitVec.ofNat 64 (dstOff + len)) .full (stack.drop (dstOff + len)) ∗ F) ∗
         (ptsTo (ab0 + BitVec.ofNat 64 dstOff) .full srcBs ∗ ptsTo srcPtr dqSrc srcBs ∗
          ⌜rets = [.int .w64 (ab0 + BitVec.ofNat 64 dstOff)]⌝)) ⊢
        (⌜rets = [.int .w64 (ab0 + BitVec.ofNat 64 dstOff)]⌝ ∗
         (ptsTo ab0 .full (stack.take dstOff) ∗
          ptsTo (ab0 + BitVec.ofNat 64 dstOff) .full srcBs ∗
          ptsTo (ab0 + BitVec.ofNat 64 (dstOff + len)) .full (stack.drop (dstOff + len)) ∗
          ptsTo srcPtr dqSrc srcBs ∗ F)) := by
      sep_perm
    refine Entails.trans hPerm (AtomSep.pure_sepConj_elim_left fun hRet => ?_)
    subst hRet
    have hMerge := ptsTo_unsplit_slice (base := ab0) (bs := stack)
      (patch := srcBs) (off := dstOff)
      (by rw [hSrcLen, hLen]; exact hOff) (by rw [hLen]; exact hVa)
    rw [hSrcLen] at hMerge
    refine Entails.trans ?_ hCont
    rw [← hMerge]; sep_perm

private theorem call_memcpy_self_stack {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {ab0 : BitVec 64} {stack : List (BitVec 8)} {srcOff dstOff len : Nat} {F : SepProp}
    {k : List Val → FuncM α}
    (hMemcpy : ∀ dstBs sBs : List (BitVec 8),
      envCtx.calls 2 1 (memcpyFullV4Spec 1 .full dstBs sBs))
    (hLen : stack.length = 34800)
    (hVa : ab0.toNat + 34800 ≤ 2 ^ 64)
    (hDisj : srcOff + len ≤ dstOff)
    (hDst : dstOff + len ≤ 34800)
    (hCont : (ptsTo ab0 .full (updateBytes stack dstOff ((stack.drop srcOff).take len)) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (k [.int .w64 (ab0 + BitVec.ofNat 64 dstOff)])) :
    (ptsTo ab0 .full stack ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 2 1 [.int .w64 (ab0 + BitVec.ofNat 64 dstOff),
                    .int .w64 (ab0 + BitVec.ofNat 64 srcOff),
                    .int .w64 (BitVec.ofNat 64 len)] k) := by
  have hLenN : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  let srcSlice := (stack.drop srcOff).take len
  let oldSlice := (stack.drop dstOff).take len
  have hSrcLen : srcSlice.length = len := by
    simp only [srcSlice, List.length_take, List.length_drop, hLen]; omega
  have hOldLen : oldSlice.length = len := by
    simp only [oldSlice, List.length_take, List.length_drop, hLen]; omega
  rw [ptsTo_split_two_slices hDisj (by rw [hLen]; exact hDst) (by rw [hLen]; exact hVa)]
  refine Entails.trans ?_ (wpFuncM_call_intro arm64V4Arch envCtx cfg (fun o _ => onExit o)
    (memcpyFullV4Spec 1 .full oldSlice srcSlice) (hMemcpy oldSlice srcSlice)
    (P := (ptsTo ab0 .full (stack.take srcOff) ∗
           ptsTo (ab0 + BitVec.ofNat 64 (srcOff + len)) .full
             ((stack.drop (srcOff + len)).take (dstOff - (srcOff + len))) ∗
           ptsTo (ab0 + BitVec.ofNat 64 (dstOff + len)) .full (stack.drop (dstOff + len))) ∗ F)
    (fun rets => ?_))
  · simp only [memcpyFullV4Spec, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Val.as64]
    have hPure : oldSlice.length = (BitVec.ofNat 64 len).toNat ∧
        srcSlice.length = (BitVec.ofNat 64 len).toNat ∧
        (ab0 + BitVec.ofNat 64 dstOff).toNat + (BitVec.ofNat 64 len).toNat ≤ 2 ^ 64 ∧
        (ab0 + BitVec.ofNat 64 srcOff).toNat + (BitVec.ofNat 64 len).toNat ≤ 2 ^ 64 :=
      ⟨by rw [hLenN, hOldLen], by rw [hLenN, hSrcLen],
       by rw [hLenN]; exact bv64_add_toNat_le hVa hDst,
       by rw [hLenN]; exact bv64_add_toNat_le hVa (by omega)⟩
    change _ ⊢ (⌜_⌝ ∗ ptsTo _ .full oldSlice ∗ ptsTo _ .full srcSlice) ∗ _
    refine Entails.trans ?_ (AtomSep.sepConj_mono
      (AtomSep.pure_sepConj_intro_left hPure Entails.rfl) Entails.rfl)
    sep_perm
  · simp only [memcpyFullV4Spec, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Val.as64]
    have hPerm :
        (((ptsTo ab0 .full (stack.take srcOff) ∗
           ptsTo (ab0 + BitVec.ofNat 64 (srcOff + len)) .full
             ((stack.drop (srcOff + len)).take (dstOff - (srcOff + len))) ∗
           ptsTo (ab0 + BitVec.ofNat 64 (dstOff + len)) .full (stack.drop (dstOff + len))) ∗ F) ∗
         (ptsTo (ab0 + BitVec.ofNat 64 dstOff) .full srcSlice ∗
          ptsTo (ab0 + BitVec.ofNat 64 srcOff) .full srcSlice ∗
          ⌜rets = [.int .w64 (ab0 + BitVec.ofNat 64 dstOff)]⌝)) ⊢
        (⌜rets = [.int .w64 (ab0 + BitVec.ofNat 64 dstOff)]⌝ ∗
         ((ptsTo (ab0 + BitVec.ofNat 64 srcOff) .full srcSlice ∗
           ptsTo (ab0 + BitVec.ofNat 64 dstOff) .full srcSlice ∗
           (ptsTo ab0 .full (stack.take srcOff) ∗
            ptsTo (ab0 + BitVec.ofNat 64 (srcOff + len)) .full
              ((stack.drop (srcOff + len)).take (dstOff - (srcOff + len))) ∗
            ptsTo (ab0 + BitVec.ofNat 64 (dstOff + len)) .full (stack.drop (dstOff + len)))) ∗ F)) := by
      sep_perm
    refine Entails.trans hPerm (AtomSep.pure_sepConj_elim_left fun hRet => ?_)
    subst hRet
    have hMerge := ptsTo_unsplit_two_slices_second (base := ab0) (bs := stack)
      (a := srcOff) (la := len) (b := dstOff) (patchB := srcSlice)
      hDisj (by rw [hSrcLen, hLen]; exact hDst) (by rw [hLen]; exact hVa)
    rw [hSrcLen] at hMerge
    refine Entails.trans ?_ hCont
    rw [← hMerge]; sep_perm

private theorem call_keccak72_stack {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {ab0 : BitVec 64} {stack msg : List (BitVec 8)} {F : SepProp} {k : List Val → FuncM α}
    (hKeccak : ∀ (p : BitVec 64) (m old0 old1 : List (BitVec 8)),
      envCtx.calls 15 1 (kyberDecKeccak72_06SingleFullV4Spec 1 .full .full p m old0 old1))
    (hLen : stack.length = 34800)
    (hVa : ab0.toNat + 34800 ≤ 2 ^ 64)
    (hMsgLen : msg.length = 64)
    (hMsg : (stack.drop 2560).take 64 = msg)
    (hDesc : (stack.drop 30576).take 32 =
      keccakSlicePairBytes (ab0 + 2560#64) 64 (ab0 + 2560#64) 64)
    (hCont : ∀ r0 : Val,
      (ptsTo ab0 .full (updateBytes (updateBytes stack 4288 (sha3_512List msg))
        14560 (sha3_512List msg)) ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail (k [r0])) :
    (ptsTo ab0 .full stack ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 15 1 [.int .w64 (ab0 + 30576#64), .int .w64 (ab0 + 4288#64),
                     .int .w64 (ab0 + 14560#64)] k) := by
  let old0 := (stack.drop 4288).take 64
  let old1 := (stack.drop 14560).take 64
  have hOld0 : old0.length = 64 := by simp only [old0, List.length_take, List.length_drop, hLen]; decide
  have hOld1 : old1.length = 64 := by simp only [old1, List.length_take, List.length_drop, hLen]; decide
  have hOutLen : (sha3_512List msg).length = 64 := sha3_512List_length msg
  rw [ptsTo_split_four_slices (a := 2560) (la := 64) (b := 4288) (lb := 64)
        (c := 14560) (lc := 64) (d := 30576) (ld := 32)
        (by omega) (by omega) (by omega) (by omega) (by rw [hLen]; exact hVa)]
  rw [hMsg, hDesc]
  refine Entails.trans ?_ (wpFuncM_call_intro arm64V4Arch envCtx cfg (fun o _ => onExit o)
    (kyberDecKeccak72_06SingleFullV4Spec 1 .full .full (ab0 + 2560#64) msg old0 old1)
    (hKeccak (ab0 + 2560#64) msg old0 old1)
    (P := (ptsTo ab0 .full (stack.take 2560) ∗
           ptsTo (ab0 + BitVec.ofNat 64 (2560 + 64)) .full ((stack.drop (2560 + 64)).take (4288 - (2560 + 64))) ∗
           ptsTo (ab0 + BitVec.ofNat 64 (4288 + 64)) .full ((stack.drop (4288 + 64)).take (14560 - (4288 + 64))) ∗
           ptsTo (ab0 + BitVec.ofNat 64 (14560 + 64)) .full ((stack.drop (14560 + 64)).take (30576 - (14560 + 64))) ∗
           ptsTo (ab0 + BitVec.ofNat 64 (30576 + 32)) .full (stack.drop (30576 + 32))) ∗ F)
    (fun rets => ?_))
  · simp only [kyberDecKeccak72_06SingleFullV4Spec, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Val.as64, hMsgLen]
    have hPure : 64 < 72 ∧ (ab0 + 2560#64).toNat + 64 ≤ 2 ^ 64 ∧
        old0.length = 64 ∧ old1.length = 64 :=
      ⟨by omega, bv64_add_toNat_le hVa (by omega), hOld0, hOld1⟩
    change _ ⊢ (⌜_⌝ ∗ ptsTo _ .full _ ∗ ptsTo _ .full msg ∗ ptsTo _ .full old0 ∗ ptsTo _ .full old1) ∗ _
    refine Entails.trans ?_ (AtomSep.sepConj_mono
      (AtomSep.pure_sepConj_intro_left hPure Entails.rfl) Entails.rfl)
    sep_perm
  · simp only [kyberDecKeccak72_06SingleFullV4Spec, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Val.as64, hMsgLen]
    let Gaps := ptsTo ab0 .full (stack.take 2560) ∗
           ptsTo (ab0 + BitVec.ofNat 64 (2560 + 64)) .full ((stack.drop (2560 + 64)).take (4288 - (2560 + 64))) ∗
           ptsTo (ab0 + BitVec.ofNat 64 (4288 + 64)) .full ((stack.drop (4288 + 64)).take (14560 - (4288 + 64))) ∗
           ptsTo (ab0 + BitVec.ofNat 64 (14560 + 64)) .full ((stack.drop (14560 + 64)).take (30576 - (14560 + 64))) ∗
           ptsTo (ab0 + BitVec.ofNat 64 (30576 + 32)) .full (stack.drop (30576 + 32))
    have hPerm :
        ((Gaps ∗ F) ∗
         (ptsTo (ab0 + 30576#64) .full (keccakSlicePairBytes (ab0 + 2560#64) 64 (ab0 + 2560#64) 64) ∗
          ptsTo (ab0 + 2560#64) .full msg ∗
          ptsTo (ab0 + 4288#64) .full (sha3_512List msg) ∗
          ptsTo (ab0 + 14560#64) .full (sha3_512List msg) ∗
          ⌜rets.length = 1⌝)) ⊢
        (⌜rets.length = 1⌝ ∗
         ((ptsTo (ab0 + 2560#64) .full msg ∗
           ptsTo (ab0 + 4288#64) .full (sha3_512List msg) ∗
           ptsTo (ab0 + 14560#64) .full (sha3_512List msg) ∗
           ptsTo (ab0 + 30576#64) .full (keccakSlicePairBytes (ab0 + 2560#64) 64 (ab0 + 2560#64) 64) ∗
           Gaps) ∗ F)) := by sep_perm
    refine Entails.trans hPerm (AtomSep.pure_sepConj_elim_left fun hRetLen => ?_)
    rcases rets with _ | ⟨r0, _ | _⟩
    · simp at hRetLen
    · let s1 := updateBytes stack 4288 (sha3_512List msg)
      let s2 := updateBytes s1 14560 (sha3_512List msg)
      have hs1Len : s1.length = 34800 := by
        rw [updateBytes_length (by rw [hOutLen, hLen]; omega), hLen]
      have hs2Len : s2.length = 34800 := by
        rw [updateBytes_length (by rw [hOutLen, hs1Len]; omega), hs1Len]
      have hMerge := ptsTo_unsplit_four_slices (base := ab0) (bs := stack) (bs' := s2)
        (a := 2560) (la := 64) (b := 4288) (lb := 64) (c := 14560) (lc := 64)
        (d := 30576) (ld := 32)
        (by omega) (by omega) (by omega) (by omega) (by rw [hs2Len, hLen])
        (by rw [hLen]; exact hVa)
        (by have := updateBytes_slice_disjoint (bs := s1) (off := 14560) (patch := sha3_512List msg)
              (a := 0) (len := 2560) (by rw [hOutLen, hs1Len]; omega) (Or.inl (by omega))
            have := this.trans (updateBytes_slice_disjoint (bs := stack) (off := 4288)
              (patch := sha3_512List msg) (a := 0) (len := 2560)
              (by rw [hOutLen, hLen]; omega) (Or.inl (by omega)))
            simpa [s2, s1] using this)
        (by refine (updateBytes_slice_disjoint (by rw [hOutLen, hs1Len]; omega) (Or.inl (by omega))).trans ?_
            exact updateBytes_slice_disjoint (by rw [hOutLen, hLen]; omega) (Or.inl (by omega)))
        (by refine (updateBytes_slice_disjoint (by rw [hOutLen, hs1Len]; omega) (Or.inl (by omega))).trans ?_
            exact updateBytes_slice_disjoint (by rw [hOutLen, hLen]; omega) (Or.inr (by rw [hOutLen])))
        (by refine (updateBytes_slice_disjoint (by rw [hOutLen, hs1Len]; omega) (Or.inr (by rw [hOutLen]))).trans ?_
            exact updateBytes_slice_disjoint (by rw [hOutLen, hLen]; omega) (Or.inr (by rw [hOutLen]; omega)))
        (by have hD := (updateBytes_slice_disjoint (bs := s1) (off := 14560) (patch := sha3_512List msg)
              (a := 30576 + 32) (len := 34800 - (30576 + 32))
              (by rw [hOutLen, hs1Len]; omega) (Or.inr (by rw [hOutLen]; omega))).trans
              (updateBytes_slice_disjoint (bs := stack) (off := 4288) (patch := sha3_512List msg)
              (a := 30576 + 32) (len := 34800 - (30576 + 32))
              (by rw [hOutLen, hLen]; omega) (Or.inr (by rw [hOutLen]; omega)))
            rw [List.take_of_length_le (by rw [List.length_drop, hs2Len]),
                List.take_of_length_le (by rw [List.length_drop, hLen])] at hD
            exact hD)
      have hS2a : (s2.drop 2560).take 64 = msg := by
        rw [updateBytes_slice_disjoint (by rw [hOutLen, hs1Len]; omega) (Or.inl (by omega)),
            updateBytes_slice_disjoint (by rw [hOutLen, hLen]; omega) (Or.inl (by omega)), hMsg]
      have hS2b : (s2.drop 4288).take 64 = sha3_512List msg := by
        rw [updateBytes_slice_disjoint (by rw [hOutLen, hs1Len]; omega) (Or.inl (by omega))]
        have := updateBytes_slice_eq (bs := stack) (off := 4288) (patch := sha3_512List msg)
          (by rw [hOutLen, hLen]; omega)
        rwa [hOutLen] at this
      have hS2c : (s2.drop 14560).take 64 = sha3_512List msg := by
        have := updateBytes_slice_eq (bs := s1) (off := 14560) (patch := sha3_512List msg)
          (by rw [hOutLen, hs1Len]; omega)
        rwa [hOutLen] at this
      have hS2d : (s2.drop 30576).take 32 =
          keccakSlicePairBytes (ab0 + 2560#64) 64 (ab0 + 2560#64) 64 := by
        rw [updateBytes_slice_disjoint (by rw [hOutLen, hs1Len]; omega) (Or.inr (by rw [hOutLen]; omega)),
            updateBytes_slice_disjoint (by rw [hOutLen, hLen]; omega) (Or.inr (by rw [hOutLen]; omega)), hDesc]
      rw [hS2a, hS2b, hS2c, hS2d] at hMerge
      refine Entails.trans ?_ (hCont r0)
      dsimp only [Gaps]; rw [← hMerge]; sep_perm
    · simp at hRetLen

private theorem call_keccak136_1f32_stack {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {ab0 : BitVec 64} {stack msg : List (BitVec 8)} {F : SepProp} {k : List Val → FuncM α}
    (hKeccak : ∀ (p : BitVec 64) (m old0 old1 : List (BitVec 8)),
      envCtx.calls 16 3 (kyberDecKeccak136_1fSingleFullV4Spec 3 32 .full .full p m old0 old1))
    (hLen : stack.length = 34800)
    (hVa : ab0.toNat + 34800 ≤ 2 ^ 64)
    (hMsgLen : msg.length = 1600)
    (hMsg : (stack.drop 2688).take 1600 = msg)
    (hDesc : (stack.drop 14560).take 32 =
      keccakSlicePairBytes (ab0 + 2688#64) 1600 (ab0 + 2688#64) 1600)
    (hCont : ∀ r0 : Val,
      (ptsTo ab0 .full (updateBytes (updateBytes stack 34560 (shake256List 32 msg))
        4288 (shake256List 32 msg)) ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail (k [r0])) :
    (ptsTo ab0 .full stack ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 16 3 [.int .w64 (ab0 + 14560#64), .int .w64 (ab0 + 34560#64), .int .w64 32#64,
                     .int .w64 (ab0 + 4288#64), .int .w64 32#64] k) := by
  let old0 := (stack.drop 34560).take 32
  let old1 := (stack.drop 4288).take 32
  have hOld0 : old0.length = 32 := by simp only [old0, List.length_take, List.length_drop, hLen]; decide
  have hOld1 : old1.length = 32 := by simp only [old1, List.length_take, List.length_drop, hLen]; decide
  have hOutLen : (shake256List 32 msg).length = 32 := shake256List_length 32 msg
  rw [ptsTo_split_four_slices (a := 2688) (la := 1600) (b := 4288) (lb := 32)
        (c := 14560) (lc := 32) (d := 34560) (ld := 32)
        (by omega) (by omega) (by omega) (by omega) (by rw [hLen]; exact hVa)]
  rw [hMsg, hDesc]
  refine Entails.trans ?_ (wpFuncM_call_intro arm64V4Arch envCtx cfg (fun o _ => onExit o)
    (kyberDecKeccak136_1fSingleFullV4Spec 3 32 .full .full (ab0 + 2688#64) msg old0 old1)
    (hKeccak (ab0 + 2688#64) msg old0 old1)
    (P := (ptsTo ab0 .full (stack.take 2688) ∗
           ptsTo (ab0 + BitVec.ofNat 64 (2688 + 1600)) .full ((stack.drop (2688 + 1600)).take (4288 - (2688 + 1600))) ∗
           ptsTo (ab0 + BitVec.ofNat 64 (4288 + 32)) .full ((stack.drop (4288 + 32)).take (14560 - (4288 + 32))) ∗
           ptsTo (ab0 + BitVec.ofNat 64 (14560 + 32)) .full ((stack.drop (14560 + 32)).take (34560 - (14560 + 32))) ∗
           ptsTo (ab0 + BitVec.ofNat 64 (34560 + 32)) .full (stack.drop (34560 + 32))) ∗ F)
    (fun rets => ?_))
  · simp only [kyberDecKeccak136_1fSingleFullV4Spec, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Val.as64, hMsgLen]
    change _ ⊢ (⌜_⌝ ∗ ptsTo _ .full _ ∗ ptsTo _ .full msg ∗ ptsTo _ .full old0 ∗ ptsTo _ .full old1) ∗ _
    refine Entails.trans ?_ (AtomSep.sepConj_mono
      (AtomSep.pure_sepConj_intro_left
        (by refine ⟨Or.inl trivial, trivial, trivial, by omega, bv64_add_toNat_le hVa (by omega), hOld0, hOld1⟩)
        Entails.rfl) Entails.rfl)
    sep_perm
  · simp only [kyberDecKeccak136_1fSingleFullV4Spec, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Val.as64, hMsgLen]
    let Gaps := ptsTo ab0 .full (stack.take 2688) ∗
           ptsTo (ab0 + BitVec.ofNat 64 (2688 + 1600)) .full ((stack.drop (2688 + 1600)).take (4288 - (2688 + 1600))) ∗
           ptsTo (ab0 + BitVec.ofNat 64 (4288 + 32)) .full ((stack.drop (4288 + 32)).take (14560 - (4288 + 32))) ∗
           ptsTo (ab0 + BitVec.ofNat 64 (14560 + 32)) .full ((stack.drop (14560 + 32)).take (34560 - (14560 + 32))) ∗
           ptsTo (ab0 + BitVec.ofNat 64 (34560 + 32)) .full (stack.drop (34560 + 32))
    have hPerm :
        ((Gaps ∗ F) ∗
         (ptsTo (ab0 + 14560#64) .full (keccakSlicePairBytes (ab0 + 2688#64) 1600 (ab0 + 2688#64) 1600) ∗
          ptsTo (ab0 + 2688#64) .full msg ∗
          ptsTo (ab0 + 34560#64) .full (shake256List 32 msg) ∗
          ptsTo (ab0 + 4288#64) .full (shake256List 32 msg) ∗
          ⌜rets.length = 1⌝)) ⊢
        (⌜rets.length = 1⌝ ∗
         ((ptsTo (ab0 + 2688#64) .full msg ∗
           ptsTo (ab0 + 4288#64) .full (shake256List 32 msg) ∗
           ptsTo (ab0 + 14560#64) .full (keccakSlicePairBytes (ab0 + 2688#64) 1600 (ab0 + 2688#64) 1600) ∗
           ptsTo (ab0 + 34560#64) .full (shake256List 32 msg) ∗
           Gaps) ∗ F)) := by sep_perm
    refine Entails.trans hPerm (AtomSep.pure_sepConj_elim_left fun hRetLen => ?_)
    rcases rets with _ | ⟨r0, _ | _⟩
    · simp at hRetLen
    · let s1 := updateBytes stack 34560 (shake256List 32 msg)
      let s2 := updateBytes s1 4288 (shake256List 32 msg)
      have hs1Len : s1.length = 34800 := by
        rw [updateBytes_length (by rw [hOutLen, hLen]; omega), hLen]
      have hs2Len : s2.length = 34800 := by
        rw [updateBytes_length (by rw [hOutLen, hs1Len]; omega), hs1Len]
      have hMerge := ptsTo_unsplit_four_slices (base := ab0) (bs := stack) (bs' := s2)
        (a := 2688) (la := 1600) (b := 4288) (lb := 32) (c := 14560) (lc := 32)
        (d := 34560) (ld := 32)
        (by omega) (by omega) (by omega) (by omega) (by rw [hs2Len, hLen])
        (by rw [hLen]; exact hVa)
        (by have := (updateBytes_slice_disjoint (bs := s1) (off := 4288)
              (patch := shake256List 32 msg) (a := 0) (len := 2688)
              (by rw [hOutLen, hs1Len]; omega) (Or.inl (by omega))).trans
              (updateBytes_slice_disjoint (bs := stack) (off := 34560)
              (patch := shake256List 32 msg) (a := 0) (len := 2688)
              (by rw [hOutLen, hLen]; omega) (Or.inl (by omega)))
            simpa [s2, s1] using this)
        (by simp)
        (by refine (updateBytes_slice_disjoint (by rw [hOutLen, hs1Len]; omega) (Or.inr (by rw [hOutLen]))).trans ?_
            exact updateBytes_slice_disjoint (by rw [hOutLen, hLen]; omega) (Or.inl (by omega)))
        (by refine (updateBytes_slice_disjoint (by rw [hOutLen, hs1Len]; omega) (Or.inr (by rw [hOutLen]; omega))).trans ?_
            exact updateBytes_slice_disjoint (by rw [hOutLen, hLen]; omega) (Or.inl (by omega)))
        (by have hD := (updateBytes_slice_disjoint (bs := s1) (off := 4288)
              (patch := shake256List 32 msg) (a := 34560 + 32) (len := 34800 - (34560 + 32))
              (by rw [hOutLen, hs1Len]; omega) (Or.inr (by rw [hOutLen]; omega))).trans
              (updateBytes_slice_disjoint (bs := stack) (off := 34560)
              (patch := shake256List 32 msg) (a := 34560 + 32) (len := 34800 - (34560 + 32))
              (by rw [hOutLen, hLen]; omega) (Or.inr (by rw [hOutLen])))
            rw [List.take_of_length_le (by rw [List.length_drop, hs2Len]),
                List.take_of_length_le (by rw [List.length_drop, hLen])] at hD
            exact hD)
      have hS2a : (s2.drop 2688).take 1600 = msg := by
        rw [updateBytes_slice_disjoint (by rw [hOutLen, hs1Len]; omega) (Or.inl (by omega)),
            updateBytes_slice_disjoint (by rw [hOutLen, hLen]; omega) (Or.inl (by omega)), hMsg]
      have hS2b : (s2.drop 4288).take 32 = shake256List 32 msg := by
        have := updateBytes_slice_eq (bs := s1) (off := 4288) (patch := shake256List 32 msg)
          (by rw [hOutLen, hs1Len]; omega)
        rwa [hOutLen] at this
      have hS2c : (s2.drop 14560).take 32 =
          keccakSlicePairBytes (ab0 + 2688#64) 1600 (ab0 + 2688#64) 1600 := by
        rw [updateBytes_slice_disjoint (by rw [hOutLen, hs1Len]; omega) (Or.inr (by rw [hOutLen]; omega)),
            updateBytes_slice_disjoint (by rw [hOutLen, hLen]; omega) (Or.inl (by omega)), hDesc]
      have hS2d : (s2.drop 34560).take 32 = shake256List 32 msg := by
        rw [updateBytes_slice_disjoint (by rw [hOutLen, hs1Len]; omega) (Or.inr (by rw [hOutLen]; omega))]
        have := updateBytes_slice_eq (bs := stack) (off := 34560) (patch := shake256List 32 msg)
          (by rw [hOutLen, hLen]; omega)
        rwa [hOutLen] at this
      rw [hS2a, hS2b, hS2c, hS2d] at hMerge
      refine Entails.trans ?_ (hCont r0)
      dsimp only [Gaps]; rw [← hMerge]; sep_perm
    · simp at hRetLen

/-! ## Section 3: Private Write-Log Symbolic Stepper (`LogVal`, `stepLogOpsFast`, `applyLog`) -/

private inductive LogVal where
  | val (v : Val)
  | ptr (bufIdx : Nat) (dyn : Nat) (constOff : Nat)
  | u64Const (k : Nat)
  | u64Dyn (d : Nat)

private def LogVal.eval (bases : Nat → BitVec 64) : LogVal → Val
  | .val v => v
  | .ptr i dyn c => .int .w64 (bases i + BitVec.ofNat 64 (dyn + c))
  | .u64Const k => .int .w64 (BitVec.ofNat 64 k)
  | .u64Dyn d => .int .w64 (BitVec.ofNat 64 d)

private def LogVal.toVal? : LogVal → Option Val
  | .val v => some v
  | .u64Const k => some (.int .w64 (BitVec.ofNat 64 k))
  | .u64Dyn d => some (.int .w64 (BitVec.ofNat 64 d))
  | .ptr _ _ _ => none

private theorem LogVal.toVal?_sound (bases : Nat → BitVec 64) {lv : LogVal} {v : Val}
    (h : lv.toVal? = some v) : lv.eval bases = v := by
  cases lv <;> simp [LogVal.toVal?, LogVal.eval] at h ⊢ <;> exact h

private def extractLogVals : List LogVal → Option (List Val)
  | [] => some []
  | lv :: rest => (lv.toVal?).bind fun v => (extractLogVals rest).map (v :: ·)

private theorem extractLogVals_sound (bases : Nat → BitVec 64) :
    ∀ {lvs : List LogVal} {vs : List Val},
      extractLogVals lvs = some vs → lvs.map (LogVal.eval bases) = vs
  | [], _, h => by cases h; rfl
  | lv :: rest, vs, h => by
      simp only [extractLogVals, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      rcases h with ⟨v, hv, tl, htl, rfl⟩
      simp [LogVal.toVal?_sound bases hv, extractLogVals_sound bases htl]

private def logEnvGet (senv : List LogVal) (v : VarId) : LogVal :=
  senv.getD v (.val (.int .w64 0#64))

private theorem logEnvGet_eval (bases : Nat → BitVec 64) (senv : List LogVal) (v : VarId) :
    (logEnvGet senv v).eval bases = envGet (senv.map (LogVal.eval bases)) v := by
  unfold logEnvGet envGet
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases senv[v]? <;> rfl

private def decodeSliceVal (bs : List (BitVec 8)) (off : Nat) : MemW → Val
  | .w8 => .int .w8 (bs.getD off 0#8)
  | .w16 => .int .w16 (word16OfBytesLE bs off)
  | .w32 => .int .w32 (word32OfBytesLE bs off)
  | .w64 => .int .w64 (word64OfBytesLE bs off)
  | .w128 => .v128 (word128OfBytesLE bs off)

private theorem decodeSliceVal_eq_decodeLE (bs : List (BitVec 8)) (off : Nat) (w : MemW)
    (hRange : off + w.bytes ≤ bs.length) :
    decodeSliceVal bs off w = Val.decodeLE w ((bs.drop off).take w.bytes) := by
  cases w with
  | w8 =>
      dsimp only [MemW.bytes] at hRange
      dsimp only [decodeSliceVal, MemW.bytes, Val.decodeLE]
      have hLt : off < bs.length := by omega
      have hTake : (bs.drop off).take 1 = [bs[off]] := by
        rw [List.drop_eq_getElem_cons hLt]; rfl
      rw [hTake]
      simp [List.getD_eq_getElem?_getD, hLt]
  | w16 => exact (val_decodeLE_w16_slice bs off).symm
  | w32 => exact (val_decodeLE_w32_slice bs off).symm
  | w64 => exact (val_decodeLE_w64_slice bs off).symm
  | w128 => exact (val_decodeLE_w128_slice bs off).symm

private abbrev WriteLog := List (Nat × MemW × LogVal)

private def applyLog (base : List (BitVec 8)) (bases : Nat → BitVec 64) :
    WriteLog → List (BitVec 8)
  | [] => base
  | (off, w, lv) :: rest =>
      updateBytes (applyLog base bases rest) off (Val.encodeLE w (lv.eval bases))

private def LogWf (n : Nat) (wlog : WriteLog) : Prop :=
  ∀ e ∈ wlog, e.1 + e.2.1.bytes ≤ n

private def logWfBool (n : Nat) : WriteLog → Bool
  | [] => true
  | (off, w, _) :: rest => Nat.ble (off + w.bytes) n && logWfBool n rest

private theorem logWf_of_bool {n : Nat} {wlog : WriteLog} (h : logWfBool n wlog = true) :
    LogWf n wlog := by
  induction wlog with
  | nil => intro e he; cases he
  | cons hd tl ih =>
      rcases hd with ⟨off, w, lv⟩
      simp only [logWfBool, Bool.and_eq_true, Nat.ble_eq] at h
      intro e he
      rcases List.mem_cons.mp he with rfl | hMem
      · exact h.1
      · exact ih h.2 e hMem

private theorem applyLog_length {base : List (BitVec 8)} {bases : Nat → BitVec 64}
    {wlog : WriteLog} (hWf : LogWf base.length wlog) :
    (applyLog base bases wlog).length = base.length := by
  induction wlog with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨off, w, lv⟩
      have hHead := hWf (off, w, lv) (List.mem_cons_self ..)
      have hTl : LogWf base.length tl := fun e he => hWf e (List.mem_cons_of_mem _ he)
      dsimp only [applyLog]
      rw [updateBytes_length (by rw [Val.encodeLE_length, ih hTl]; exact hHead), ih hTl]

private def inWrittenBool (off len : Nat) : Bool :=
  (Nat.ble 0 off && Nat.ble (off + len) 128) ||
  (Nat.ble 2560 off && Nat.ble (off + len) 4800) ||
  (Nat.ble 14560 off && Nat.ble (off + len) 24832) ||
  (Nat.ble 30576 off && Nat.ble (off + len) 30608) ||
  (Nat.ble 34560 off && Nat.ble (off + len) 34592)

private theorem inWritten_sound {off len idx : Nat}
    (hIn : inWrittenBool off len = true) (hLo : off ≤ idx) (hHi : idx < off + len) :
    kyberDecHashDeserWritten idx := by
  unfold inWrittenBool at hIn
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hIn
  unfold kyberDecHashDeserWritten
  omega

private def logAllWrittenBool : WriteLog → Bool
  | [] => true
  | (off, w, _) :: rest => inWrittenBool off w.bytes && logAllWrittenBool rest

private theorem applyLog_preserved {base : List (BitVec 8)} {bases : Nat → BitVec 64}
    {wlog : WriteLog} (hWf : LogWf base.length wlog) (hAll : logAllWrittenBool wlog = true)
    {idx : Nat} (hNot : ¬ kyberDecHashDeserWritten idx) :
    (applyLog base bases wlog)[idx]? = base[idx]? := by
  induction wlog with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨off, w, lv⟩
      have hHead := hWf (off, w, lv) (List.mem_cons_self ..)
      have hTl : LogWf base.length tl := fun e he => hWf e (List.mem_cons_of_mem _ he)
      simp only [logAllWrittenBool, Bool.and_eq_true] at hAll
      dsimp only [applyLog]
      have hOut : idx < off ∨ off + w.bytes ≤ idx := by
        by_contra hC
        exact hNot (inWritten_sound hAll.1 (by omega) (by omega))
      rw [updateBytes_getElem?_outside (by rw [Val.encodeLE_length, applyLog_length hTl]; exact hHead)
            (by rw [Val.encodeLE_length]; exact hOut)]
      exact ih hTl hAll.2

private def logDisjointBool (a len : Nat) : WriteLog → Bool
  | [] => true
  | (off, w, _) :: rest => disjointRange off w.bytes a len && logDisjointBool a len rest

private theorem disjointRange_iff (a la b lb : Nat) :
    disjointRange a la b lb = true ↔ a + la ≤ b ∨ b + lb ≤ a := by
  simp [disjointRange]

private theorem applyLog_slice_disjoint {base : List (BitVec 8)} {bases : Nat → BitVec 64}
    {wlog : WriteLog} {a len : Nat}
    (hWf : LogWf base.length wlog) (hDisj : logDisjointBool a len wlog = true) :
    ((applyLog base bases wlog).drop a).take len = (base.drop a).take len := by
  induction wlog with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨off, w, lv⟩
      have hHead := hWf (off, w, lv) (List.mem_cons_self ..)
      have hTl : LogWf base.length tl := fun e he => hWf e (List.mem_cons_of_mem _ he)
      simp only [logDisjointBool, Bool.and_eq_true, disjointRange_iff] at hDisj
      dsimp only [applyLog]
      rw [updateBytes_slice_disjoint (by rw [Val.encodeLE_length, applyLog_length hTl]; exact hHead)
            (by rw [Val.encodeLE_length]; omega)]
      exact ih hTl hDisj.2

private def findExactWrite (pos : Nat) (w : MemW) : WriteLog → Option LogVal
  | [] => none
  | (off, w', lv) :: rest =>
      if Nat.beq off pos && Nat.beq w'.bytes w.bytes then some lv
      else if disjointRange off w'.bytes pos w.bytes then findExactWrite pos w rest
      else none

private theorem applyLog_findExactWrite {base : List (BitVec 8)} {bases : Nat → BitVec 64}
    {wlog : WriteLog} {pos : Nat} {w : MemW} {lv : LogVal}
    (hWf : LogWf base.length wlog) (hFind : findExactWrite pos w wlog = some lv) :
    ((applyLog base bases wlog).drop pos).take w.bytes = Val.encodeLE w (lv.eval bases) := by
  induction wlog with
  | nil => cases hFind
  | cons hd tl ih =>
      rcases hd with ⟨off, w', lv'⟩
      have hHead := hWf (off, w', lv') (List.mem_cons_self ..)
      have hTl : LogWf base.length tl := fun e he => hWf e (List.mem_cons_of_mem _ he)
      dsimp only [findExactWrite] at hFind
      by_cases hEq : (Nat.beq off pos && Nat.beq w'.bytes w.bytes) = true
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hFind
        simp only [Bool.and_eq_true, Nat.beq_eq] at hEq
        rcases hEq with ⟨hOff, hW⟩
        have hWeq : w' = w := by cases w' <;> cases w <;> simp [MemW.bytes] at hW ⊢
        subst hFind; subst hOff; subst hWeq
        dsimp only [applyLog]
        have hSlice := updateBytes_slice_eq (bs := applyLog base bases tl)
          (off := off) (patch := Val.encodeLE w' (lv'.eval bases))
          (by rw [Val.encodeLE_length, applyLog_length hTl]; exact hHead)
        rwa [Val.encodeLE_length] at hSlice
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hFind
        by_cases hDisj : disjointRange off w'.bytes pos w.bytes = true
        · simp only [hDisj, ↓reduceIte] at hFind
          rw [disjointRange_iff] at hDisj
          dsimp only [applyLog]
          rw [updateBytes_slice_disjoint (by rw [Val.encodeLE_length, applyLog_length hTl]; exact hHead)
                (by rw [Val.encodeLE_length]; omega)]
          exact ih hTl hFind
        · simp [hDisj] at hFind

private def findContigWrites (pos : Nat) (ws : List MemW) (wlog : WriteLog) :
    Option (List (MemW × LogVal)) :=
  match ws with
  | [] => some []
  | w :: rest =>
      (findExactWrite pos w wlog).bind fun lv =>
        (findContigWrites (pos + w.bytes) rest wlog).map fun tl => (w, lv) :: tl

private def sumMemWBytes : List MemW → Nat
  | [] => 0
  | w :: rest => w.bytes + sumMemWBytes rest

private theorem applyLog_findContigWrites {base : List (BitVec 8)} {bases : Nat → BitVec 64}
    {wlog : WriteLog} {pos : Nat} {ws : List MemW} {out : List (MemW × LogVal)}
    (hWf : LogWf base.length wlog) (hFind : findContigWrites pos ws wlog = some out) :
    ((applyLog base bases wlog).drop pos).take (sumMemWBytes ws) =
      (out.map fun p => Val.encodeLE p.1 (p.2.eval bases)).flatten := by
  induction ws generalizing pos out with
  | nil =>
      cases hFind; simp [sumMemWBytes]
  | cons w rest ih =>
      simp only [findContigWrites, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hFind
      rcases hFind with ⟨lv, hExact, tl, hRest, rfl⟩
      simp only [sumMemWBytes, List.map_cons, List.flatten_cons]
      rw [← slice_append_adjacent, applyLog_findExactWrite hWf hExact, ih hRest]

private def GuardsOk (n : Nat) (guards : List (Nat × Nat)) : Prop :=
  ∀ g ∈ guards, g.1 + g.2 ≤ n

private def guardsOkBool (n : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (off, len) :: rest => Nat.ble (off + len) n && guardsOkBool n rest

private theorem guardsOk_of_bool {n : Nat} {gs : List (Nat × Nat)} (h : guardsOkBool n gs = true) :
    GuardsOk n gs := by
  induction gs with
  | nil => intro g hg; cases hg
  | cons hd tl ih =>
      rcases hd with ⟨off, len⟩
      simp only [guardsOkBool, Bool.and_eq_true, Nat.ble_eq] at h
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hMem
      · exact h.1
      · exact ih h.2 g hMem

/-- Symbolic evaluation of `CorePureOp` preserving dynamic-offset pointers (`LogVal.ptr i dyn c`)
    and `u64Const`/`u64Dyn` arithmetic. -/
private def stepLogPure (p : CorePureOp) (sargs : List LogVal) : Option LogVal :=
  let fallback := (extractLogVals sargs).map fun vals =>
    .val (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 p vals)
  match p with
  | .allocaAddr 0 (.ofNat off) => some (.ptr 0 0 off)
  | .allocaAddr _ _ => none
  | .symAddr _ _ => none
  | .tlsBase => none
  | .const .w64 k =>
      if Nat.ble 0x8000000000000000 k.toNat then some (.val (.int .w64 k))
      else some (.u64Const k.toNat)
  | .zext .w32 .w64 => match sargs with
      | [.val (.int .w32 k)] => some (.u64Const k.toNat)
      | _ => fallback
  | .zext .w8 .w64 => match sargs with
      | [.val (.int .w8 b)] => some (.val (.int .w64 (b.zeroExtend 64)))
      | _ => fallback
  | .trunc .w64 .w32 => match sargs with
      | [.val (.int .w64 v)] => some (.val (.int .w32 (v.truncate 32)))
      | _ => fallback
  | .trunc .w64 .w8 => match sargs with
      | [.val (.int .w64 v)] => some (.val (.int .w8 (v.truncate 8)))
      | _ => fallback
  | .bin .or .w64 => match sargs with
      | [.u64Const 0, .ptr i d c] | [.ptr i d c, .u64Const 0] => some (.ptr i d c)
      | [.u64Const 0, .u64Const k] | [.u64Const k, .u64Const 0] => some (.u64Const k)
      | [.u64Const 0, .u64Dyn d] | [.u64Dyn d, .u64Const 0] => some (.u64Dyn d)
      | [.u64Const 0, .val (.int .w64 v)] | [.val (.int .w64 v), .u64Const 0] => some (.val (.int .w64 v))
      | _ => fallback
  | .bin .add .w64 => match sargs with
      | [.ptr i dyn c, .u64Const k] | [.u64Const k, .ptr i dyn c] => some (.ptr i dyn (c + k))
      | [.ptr i dyn c, .u64Dyn d] | [.u64Dyn d, .ptr i dyn c] => some (.ptr i (dyn + d) c)
      | [.ptr i dyn c, .val (.int .w64 k)] | [.val (.int .w64 k), .ptr i dyn c] =>
          if Nat.ble 0x8000000000000000 k.toNat then
            let neg := 0x10000000000000000 - k.toNat
            if Nat.ble neg c then some (.ptr i dyn (c - neg)) else none
          else some (.ptr i dyn (c + k.toNat))
      | [.u64Dyn d, .u64Const k] | [.u64Const k, .u64Dyn d] => some (.u64Dyn (d + k))
      | [.u64Const a, .u64Const b] => some (.u64Const (a + b))
      | _ => fallback
  | .bin .sub .w64 => match sargs with
      | [.ptr i dyn c, .u64Const k] =>
          if Nat.ble k c then some (.ptr i dyn (c - k)) else none
      | _ => fallback
  | _ => fallback

private theorem bv64_add_ofNat_neg (base : BitVec 64) (dyn c : Nat) (k : BitVec 64)
    (hNeg : 0x8000000000000000 ≤ k.toNat) (hLe : 0x10000000000000000 - k.toNat ≤ c) :
    base + BitVec.ofNat 64 (dyn + c) + k =
      base + BitVec.ofNat 64 (dyn + (c - (0x10000000000000000 - k.toNat))) := by
  have hkLt := k.isLt
  have h1 : BitVec.ofNat 64 (dyn + c) + k =
      BitVec.ofNat 64 (dyn + (c - (0x10000000000000000 - k.toNat))) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hEq : dyn + c + k.toNat = dyn + (c - (0x10000000000000000 - k.toNat)) + 2 ^ 64 := by omega
    rw [Nat.mod_add_mod, hEq, Nat.add_mod_right]
  rw [BitVec.add_assoc, h1]

private theorem bv64_sub_ofNat_le (base : BitVec 64) (dyn c k : Nat) (hLe : k ≤ c) :
    base + BitVec.ofNat 64 (dyn + c) - BitVec.ofNat 64 k =
      base + BitVec.ofNat 64 (dyn + (c - k)) := by
  have h1 : BitVec.ofNat 64 (dyn + c) = BitVec.ofNat 64 (dyn + (c - k)) + BitVec.ofNat 64 k := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [h1, ← BitVec.add_assoc]; bv_solve

private theorem evalCorePureOp_noEnv (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (p : CorePureOp) (vals : List Val)
    (hNotSym : ∀ s a, p ≠ .symAddr s a) (hNotAlloca : ∀ s o, p ≠ .allocaAddr s o)
    (hNotTls : p ≠ .tlsBase) :
    evalCorePureOp symAddr ab tls p vals =
      evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 p vals := by
  cases p with
  | symAddr s a => exact absurd rfl (hNotSym s a)
  | allocaAddr s o => exact absurd rfl (hNotAlloca s o)
  | tlsBase => exact absurd rfl hNotTls
  | _ => rfl

private theorem stepLogPure_sound {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {bases : Nat → BitVec 64} (hBase0 : bases 0 = ab 0)
    {p : CorePureOp} {sargs : List LogVal} {res : LogVal}
    (hStep : stepLogPure p sargs = some res) :
    evalCorePureOp symAddr ab tls p (sargs.map (LogVal.eval bases)) = res.eval bases := by
  unfold stepLogPure at hStep
  have hFallback : ∀ (hNotS : ∀ s a, p ≠ .symAddr s a) (hNotA : ∀ s o, p ≠ .allocaAddr s o)
      (hNotT : p ≠ .tlsBase),
      ((extractLogVals sargs).map fun vals =>
        LogVal.val (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 p vals)) = some res →
      evalCorePureOp symAddr ab tls p (sargs.map (LogVal.eval bases)) = res.eval bases := by
    intro hNotS hNotA hNotT hF
    simp only [Option.map_eq_some_iff] at hF
    rcases hF with ⟨vals, hEx, rfl⟩
    rw [extractLogVals_sound bases hEx, evalCorePureOp_noEnv _ _ _ _ _ hNotS hNotA hNotT]
    rfl
  cases p with
  | symAddr _ _ => cases hStep
  | tlsBase => cases hStep
  | allocaAddr slot off =>
      cases slot with
      | succ _ => cases hStep
      | zero =>
          cases off with
          | negSucc _ => cases hStep
          | ofNat n =>
              cases hStep
              simp [evalCorePureOp, LogVal.eval, hBase0, BitVec.ofInt_natCast]
  | const w k =>
      cases w with
      | w64 =>
          dsimp only at hStep
          split at hStep <;> cases hStep
          · rfl
          · simp [evalCorePureOp, LogVal.eval]
      | _ => exact hFallback (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro h; cases h) hStep
  | zext w1 w2 =>
      cases w1 <;> cases w2
      all_goals try exact hFallback (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro h; cases h) hStep
      · -- zext .w8 .w64
        dsimp only at hStep
        split at hStep
        · cases hStep; rfl
        · exact hFallback (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro h; cases h) hStep
      · -- zext .w32 .w64
        dsimp only at hStep
        cases sargs with
        | cons a tl =>
            cases a with
            | val v =>
                cases v with
                | int wt kv =>
                    cases wt <;> cases tl
                    all_goals try exact hFallback (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro h; cases h) hStep
                    cases hStep
                    dsimp only [List.map, evalCorePureOp, argAt, Val.asInt, W.bits, LogVal.eval]
                    congr 1; bv_solve
                | _ => exact hFallback (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro h; cases h) hStep
            | _ => exact hFallback (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro h; cases h) hStep
        | nil => exact hFallback (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro h; cases h) hStep
  | trunc w1 w2 =>
      cases w1 <;> cases w2
      all_goals try exact hFallback (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro h; cases h) hStep
      · -- trunc .w64 .w8
        dsimp only at hStep
        split at hStep
        · cases hStep; rfl
        · exact hFallback (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro h; cases h) hStep
      · -- trunc .w64 .w32
        dsimp only at hStep
        split at hStep
        · cases hStep; rfl
        · exact hFallback (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro h; cases h) hStep
  | bin op w =>
      cases op <;> cases w
      all_goals try exact hFallback (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro h; cases h) hStep
      · -- add .w64
        dsimp only at hStep
        split at hStep
        · cases hStep
          simp only [List.map, evalCorePureOp, evalBinOp, argAt, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            Val.asInt, W.bits, LogVal.eval, ↓reduceDIte]
          congr 1; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
        · cases hStep
          simp only [List.map, evalCorePureOp, evalBinOp, argAt, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            Val.asInt, W.bits, LogVal.eval, ↓reduceDIte]
          congr 1; rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
        · cases hStep
          simp only [List.map, evalCorePureOp, evalBinOp, argAt, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            Val.asInt, W.bits, LogVal.eval, ↓reduceDIte]
          congr 1; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
        · cases hStep
          simp only [List.map, evalCorePureOp, evalBinOp, argAt, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            Val.asInt, W.bits, LogVal.eval, ↓reduceDIte]
          congr 1; rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
        · split at hStep
          · rename_i hNeg
            split at hStep
            · rename_i hLe; cases hStep
              simp only [List.map, evalCorePureOp, evalBinOp, argAt, List.getD,
                List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                Val.asInt, W.bits, LogVal.eval, ↓reduceDIte]
              congr 1; exact bv64_add_ofNat_neg _ _ _ _ (Nat.ble_eq.mp hNeg) (Nat.ble_eq.mp hLe)
            · cases hStep
          · cases hStep
            simp only [List.map, evalCorePureOp, evalBinOp, argAt, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
              Val.asInt, W.bits, LogVal.eval, ↓reduceDIte]
            congr 1; simp only [BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        · split at hStep
          · rename_i hNeg
            split at hStep
            · rename_i hLe; cases hStep
              simp only [List.map, evalCorePureOp, evalBinOp, argAt, List.getD,
                List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                Val.asInt, W.bits, LogVal.eval, ↓reduceDIte]
              congr 1; rw [BitVec.add_comm]
              exact bv64_add_ofNat_neg _ _ _ _ (Nat.ble_eq.mp hNeg) (Nat.ble_eq.mp hLe)
            · cases hStep
          · cases hStep
            simp only [List.map, evalCorePureOp, evalBinOp, argAt, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
              Val.asInt, W.bits, LogVal.eval, ↓reduceDIte]
            congr 1; rw [BitVec.add_comm]
            simp only [BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        · cases hStep
          simp only [List.map, evalCorePureOp, evalBinOp, argAt, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            Val.asInt, W.bits, LogVal.eval, ↓reduceDIte]
          congr 1; exact (BitVec.ofNat_add (n := 64) _ _).symm
        · cases hStep
          simp only [List.map, evalCorePureOp, evalBinOp, argAt, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            Val.asInt, W.bits, LogVal.eval, ↓reduceDIte]
          congr 1; rw [BitVec.add_comm, ← BitVec.ofNat_add]
        · cases hStep
          simp only [List.map, evalCorePureOp, evalBinOp, argAt, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            Val.asInt, W.bits, LogVal.eval, ↓reduceDIte]
          congr 1; exact (BitVec.ofNat_add (n := 64) _ _).symm
        · exact hFallback (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro h; cases h) hStep
      · -- sub .w64
        dsimp only at hStep
        split at hStep
        · split at hStep
          · rename_i hLe; cases hStep
            simp only [List.map, evalCorePureOp, evalBinOp, argAt, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
              Val.asInt, W.bits, LogVal.eval, ↓reduceDIte]
            congr 1; exact bv64_sub_ofNat_le _ _ _ _ (Nat.ble_eq.mp hLe)
          · cases hStep
        · exact hFallback (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro h; cases h) hStep
      · -- or .w64
        dsimp only at hStep
        split at hStep
        · cases hStep
          simp only [List.map, LogVal.eval, evalCorePureOp, evalBinOp, argAt, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            Val.asInt, W.bits, ↓reduceDIte]; congr 1; bv_solve
        · cases hStep
          simp only [List.map, LogVal.eval, evalCorePureOp, evalBinOp, argAt, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            Val.asInt, W.bits, ↓reduceDIte]; congr 1; bv_solve
        · cases hStep
          simp only [List.map, LogVal.eval, evalCorePureOp, evalBinOp, argAt, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            Val.asInt, W.bits, ↓reduceDIte]; congr 1; bv_solve
        · cases hStep
          simp only [List.map, LogVal.eval, evalCorePureOp, evalBinOp, argAt, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            Val.asInt, W.bits, ↓reduceDIte]; congr 1; bv_solve
        · cases hStep
          simp only [List.map, LogVal.eval, evalCorePureOp, evalBinOp, argAt, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            Val.asInt, W.bits, ↓reduceDIte]; congr 1; bv_solve
        · cases hStep
          simp only [List.map, LogVal.eval, evalCorePureOp, evalBinOp, argAt, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            Val.asInt, W.bits, ↓reduceDIte]; congr 1; bv_solve
        · cases hStep
          simp only [List.map, LogVal.eval, evalCorePureOp, evalBinOp, argAt, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            Val.asInt, W.bits, ↓reduceDIte]; congr 1; bv_solve
        · cases hStep
          simp only [List.map, LogVal.eval, evalCorePureOp, evalBinOp, argAt, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            Val.asInt, W.bits, ↓reduceDIte]; congr 1; bv_solve
        · exact hFallback (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro h; cases h) hStep
  | _ => exact hFallback (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro h; cases h) hStep

/-- Step a single V4 `Op` symbolically over `(senv, wlog, guards)`. -/
private def stepLogOp (rd0 : Nat → MemW → Option LogVal) (skBs : List (BitVec 8))
    (op : Op) (senv : List LogVal) (wlog : WriteLog) (guards : List (Nat × Nat)) :
    Option (List LogVal × WriteLog × List (Nat × Nat)) :=
  match op with
  | .pure p argVars =>
      (stepLogPure p (argVars.map (logEnvGet senv))).map fun lv => (lv :: senv, wlog, guards)
  | .isaRaw id argVars =>
      (extractLogVals (argVars.map (logEnvGet senv))).bind fun vals =>
        (evalMlKemRaw id vals).map fun outs => (outs.reverse.map .val ++ senv, wlog, guards)
  | .load w addrVar =>
      match logEnvGet senv addrVar with
      | .ptr 0 0 off =>
          if logDisjointBool off w.bytes wlog then
            (rd0 off w).map fun lv => (lv :: senv, wlog, guards)
          else none
      | .ptr 1 dyn c =>
          some (.val (decodeSliceVal skBs (dyn + c) w) :: senv, wlog, (dyn + c, w.bytes) :: guards)
      | _ => none
  | .store w addrVar valVar =>
      match logEnvGet senv addrVar with
      | .ptr 0 dyn c =>
          some (senv, (dyn + c, w, logEnvGet senv valVar) :: wlog, guards)
      | _ => none
  | _ => none

private def strictLogHead {β : Type} (senv : List LogVal) (k : List LogVal → β) : β :=
  match senv with
  | [] => k []
  | .val v :: r => k (.val v :: r)
  | .ptr i d c :: r => k (.ptr i d c :: r)
  | .u64Const x :: r => k (.u64Const x :: r)
  | .u64Dyn x :: r => k (.u64Dyn x :: r)

private def stepLogOpsFast (rd0 : Nat → MemW → Option LogVal) (skBs : List (BitVec 8)) :
    List Op → List LogVal → WriteLog → List (Nat × Nat) →
    Option (List LogVal × WriteLog × List (Nat × Nat))
  | [], senv, wlog, guards => some (senv, wlog, guards)
  | op :: rest, senv, wlog, guards =>
      match stepLogOp rd0 skBs op senv wlog guards with
      | none => none
      | some (senv', wlog', guards') =>
          strictLogHead senv' fun senv'' =>
            stepLogOpsFast rd0 skBs rest senv'' wlog' guards'

private theorem strictLogHead_eq {β : Type} (senv : List LogVal) (k : List LogVal → β) :
    strictLogHead senv k = k senv := by
  cases senv with
  | nil => rfl
  | cons lv _ => cases lv <;> rfl

private theorem bufFuncMReaches_of_stepLogOpsFast {α : Type}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {skPtr : BitVec 64} {dqSk : Dfrac} {base0 skBs : List (BitVec 8)}
    {rd0 : Nat → MemW → Option LogVal}
    {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List LogVal} {wlog wlog' : WriteLog} {guards guards' : List (Nat × Nat)}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop}
    (hLen0 : base0.length = 34800) (hLen1 : skBs.length = 3168)
    (hRd0 : ∀ off w lv, rd0 off w = some lv →
      off + w.bytes ≤ 34800 ∧
      lv.eval (fun i => if i == 0 then ab 0 else skPtr) =
        Val.decodeLE w ((base0.drop off).take w.bytes))
    (hStep : stepLogOpsFast rd0 skBs ops senv wlog guards = some (senv', wlog', guards'))
    (hWfEnd : LogWf 34800 wlog')
    (hGuardsEnd : GuardsOk 3168 guards')
    (hCont : BufFuncMReaches
      [.init (ab 0) .full (applyLog base0 (fun i => if i == 0 then ab 0 else skPtr) wlog'),
       .init skPtr dqSk skBs]
      (evalPromotedOps symAddr ab tls rest
        (senv'.map (LogVal.eval (fun i => if i == 0 then ab 0 else skPtr))) regs k)
      Q arm64BufRawSem) :
    BufFuncMReaches
      [.init (ab 0) .full (applyLog base0 (fun i => if i == 0 then ab 0 else skPtr) wlog),
       .init skPtr dqSk skBs]
      (evalPromotedOps symAddr ab tls (ops.map .orig ++ rest)
        (senv.map (LogVal.eval (fun i => if i == 0 then ab 0 else skPtr))) regs k)
      Q arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun i => if i == 0 then ab 0 else skPtr
  have hB0 : bases 0 = ab 0 := rfl
  have hB1 : bases 1 = skPtr := rfl
  induction ops generalizing senv wlog guards with
  | nil =>
      cases hStep; exact hCont
  | cons op tl ih =>
      dsimp only [stepLogOpsFast] at hStep
      cases hOp : stepLogOp rd0 skBs op senv wlog guards with
      | none => rw [hOp] at hStep; cases hStep
      | some st1 =>
          rcases st1 with ⟨senv1, wlog1, guards1⟩
          rw [hOp] at hStep
          dsimp only at hStep
          rw [strictLogHead_eq] at hStep
          have hSubLog : ∀ e ∈ wlog1, e ∈ wlog' := by
            clear hCont ih hOp hB0 hB1 hRd0 hLen0 hLen1 hWfEnd hGuardsEnd
            induction tl generalizing senv1 wlog1 guards1 with
            | nil => cases hStep; intro e he; exact he
            | cons o2 r2 ih2 =>
                dsimp only [stepLogOpsFast] at hStep
                cases hO2 : stepLogOp rd0 skBs o2 senv1 wlog1 guards1 with
                | none => rw [hO2] at hStep; cases hStep
                | some st2 =>
                    rcases st2 with ⟨se2, wl2, gd2⟩
                    rw [hO2] at hStep; dsimp only at hStep; rw [strictLogHead_eq] at hStep
                    intro e he
                    apply ih2 se2 wl2 gd2 hStep
                    cases o2 with
                    | pure _ _ =>
                        simp only [stepLogOp, Option.map_eq_some_iff] at hO2
                        rcases hO2 with ⟨_, _, hEq⟩; cases hEq; exact he
                    | isaRaw _ _ =>
                        simp only [stepLogOp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hO2
                        rcases hO2 with ⟨_, _, _, _, hEq⟩; cases hEq; exact he
                    | load w av =>
                        dsimp only [stepLogOp] at hO2
                        split at hO2
                        · split at hO2
                          · simp only [Option.map_eq_some_iff] at hO2
                            rcases hO2 with ⟨_, _, hEq⟩; cases hEq; exact he
                          · cases hO2
                        · cases hO2; exact he
                        · cases hO2
                    | store w av vv =>
                        dsimp only [stepLogOp] at hO2
                        split at hO2
                        · cases hO2; exact List.mem_cons_of_mem _ he
                        · cases hO2
                    | _ => cases hO2
          have hSubG : ∀ g ∈ guards1, g ∈ guards' := by
            clear hCont ih hOp hB0 hB1 hRd0 hLen0 hLen1 hWfEnd hGuardsEnd hSubLog
            induction tl generalizing senv1 wlog1 guards1 with
            | nil => cases hStep; intro g hg; exact hg
            | cons o2 r2 ih2 =>
                dsimp only [stepLogOpsFast] at hStep
                cases hO2 : stepLogOp rd0 skBs o2 senv1 wlog1 guards1 with
                | none => rw [hO2] at hStep; cases hStep
                | some st2 =>
                    rcases st2 with ⟨se2, wl2, gd2⟩
                    rw [hO2] at hStep; dsimp only at hStep; rw [strictLogHead_eq] at hStep
                    intro g hg
                    apply ih2 se2 wl2 gd2 hStep
                    cases o2 with
                    | pure _ _ =>
                        simp only [stepLogOp, Option.map_eq_some_iff] at hO2
                        rcases hO2 with ⟨_, _, hEq⟩; cases hEq; exact hg
                    | isaRaw _ _ =>
                        simp only [stepLogOp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hO2
                        rcases hO2 with ⟨_, _, _, _, hEq⟩; cases hEq; exact hg
                    | load w av =>
                        dsimp only [stepLogOp] at hO2
                        split at hO2
                        · split at hO2
                          · simp only [Option.map_eq_some_iff] at hO2
                            rcases hO2 with ⟨_, _, hEq⟩; cases hEq; exact hg
                          · cases hO2
                        · cases hO2; exact List.mem_cons_of_mem _ hg
                        · cases hO2
                    | store w av vv =>
                        dsimp only [stepLogOp] at hO2
                        split at hO2
                        · cases hO2; exact hg
                        · cases hO2
                    | _ => cases hO2
          have hWf1 : LogWf 34800 wlog1 := fun e he => hWfEnd e (hSubLog e he)
          have hG1 : GuardsOk 3168 guards1 := fun g hg => hGuardsEnd g (hSubG g hg)
          simp only [List.map_cons, List.cons_append]
          cases op with
          | pure pop argVars =>
              simp only [stepLogOp, Option.map_eq_some_iff] at hOp
              rcases hOp with ⟨lv, hPure, hEq⟩; cases hEq
              have hArgs : envGetList (senv.map (LogVal.eval bases)) argVars =
                  (argVars.map (logEnvGet senv)).map (LogVal.eval bases) := by
                simp [envGetList, List.map_map, logEnvGet_eval]
              have hEv : evalCorePureOp symAddr ab tls pop
                  (envGetList (senv.map (LogVal.eval bases)) argVars) = lv.eval bases := by
                rw [hArgs]; exact stepLogPure_sound hB0 hPure
              exact buf_step_pure_val hEv (ih hStep)
          | isaRaw id argVars =>
              simp only [stepLogOp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hOp
              rcases hOp with ⟨vals, hEx, outs, hRaw, hEq⟩; cases hEq
              have ⟨eff, timing, retTys, hTab, hDet⟩ := evalMlKemRaw_sound id vals outs hRaw
              have hArgs : envGetList (senv.map (LogVal.eval bases)) argVars = vals := by
                have h1 : envGetList (senv.map (LogVal.eval bases)) argVars =
                    (argVars.map (logEnvGet senv)).map (LogVal.eval bases) := by
                  simp [envGetList, List.map_map, logEnvGet_eval]
                rw [h1]; exact extractLogVals_sound bases hEx
              dsimp only [evalPromotedOps]
              rw [hArgs]
              refine BufFuncMReaches.isaRaw_det (eff := eff) (timing := timing) (retTys := retTys)
                (outs := outs) hTab (fun outs' ⟨c, hRel⟩ => hDet c outs' hRel) ?_
              have hNext := ih hStep
              have hMapEq : List.map (LogVal.eval bases) (List.map LogVal.val outs.reverse ++ senv) =
                  outs.reverse ++ List.map (LogVal.eval bases) senv := by
                simp [List.map_append, List.map_map, Function.comp_def, LogVal.eval]
              rwa [hMapEq] at hNext
          | load w addrVar =>
              dsimp only [stepLogOp] at hOp
              cases hA : logEnvGet senv addrVar with
              | ptr bi dyn c =>
                  rw [hA] at hOp
                  cases bi with
                  | zero =>
                      cases dyn with
                      | zero =>
                          by_cases hDisj : logDisjointBool c w.bytes wlog = true
                          · simp only [hDisj, ↓reduceIte, Option.map_eq_some_iff] at hOp
                            rcases hOp with ⟨lv, hRd, hEq⟩; cases hEq
                            have ⟨hIn, hLvEq⟩ := hRd0 c w lv hRd
                            have hCurLen : (applyLog base0 bases wlog).length = 34800 := by
                              rw [applyLog_length (by rw [hLen0]; exact hWf1), hLen0]
                            have hSliceEq : ((applyLog base0 bases wlog).drop c).take w.bytes =
                                (base0.drop c).take w.bytes :=
                              applyLog_slice_disjoint (by rw [hLen0]; exact hWf1) hDisj
                            have hAddr : (envGet (senv.map (LogVal.eval bases)) addrVar).as64 =
                                ab 0 + BitVec.ofNat 64 c := by
                              rw [← logEnvGet_eval, hA]; simp [LogVal.eval, Val.as64, hB0]
                            have hRead : (BufCell.init (ab 0) .full (applyLog base0 bases wlog)).read
                                (ab 0 + BitVec.ofNat 64 c) w = some (lv.eval bases) := by
                              rw [BufCell.read_init_at _ _ _ _ _ (by omega) (by omega),
                                  hSliceEq, hLvEq]
                            exact buf_step_load_at 0 hAddr rfl hRead (ih hStep)
                          · simp [hDisj] at hOp
                      | succ _ => cases hOp
                  | succ bi' =>
                      cases bi' with
                      | zero =>
                          cases hOp
                          have hBound : dyn + c + w.bytes ≤ 3168 := hG1 _ (List.mem_cons_self ..)
                          have hAddr : (envGet (senv.map (LogVal.eval bases)) addrVar).as64 =
                              skPtr + BitVec.ofNat 64 (dyn + c) := by
                            rw [← logEnvGet_eval, hA]; simp [LogVal.eval, Val.as64, hB1]
                          have hRead : (BufCell.init skPtr dqSk skBs).read
                              (skPtr + BitVec.ofNat 64 (dyn + c)) w =
                              some (decodeSliceVal skBs (dyn + c) w) := by
                            rw [BufCell.read_init_at _ _ _ _ _ (by omega) (by omega),
                                decodeSliceVal_eq_decodeLE skBs (dyn + c) w (by omega)]
                          exact buf_step_load_at 1 hAddr rfl hRead (ih hStep)
                      | succ _ => cases hOp
              | _ => rw [hA] at hOp; cases hOp
          | store w addrVar valVar =>
              dsimp only [stepLogOp] at hOp
              cases hA : logEnvGet senv addrVar with
              | ptr bi dyn c =>
                  rw [hA] at hOp
                  cases bi with
                  | zero =>
                      cases hOp
                      have hHead : dyn + c + w.bytes ≤ 34800 := hWf1 _ (List.mem_cons_self ..)
                      have hWfPrev : LogWf 34800 wlog := fun e he => hWf1 e (List.mem_cons_of_mem _ he)
                      have hCurLen : (applyLog base0 bases wlog).length = 34800 := by
                        rw [applyLog_length (by rw [hLen0]; exact hWfPrev), hLen0]
                      have hAddr : (envGet (senv.map (LogVal.eval bases)) addrVar).as64 =
                          ab 0 + BitVec.ofNat 64 (dyn + c) := by
                        rw [← logEnvGet_eval, hA]; simp [LogVal.eval, Val.as64, hB0]
                      have hWrite : (BufCell.init (ab 0) .full (applyLog base0 bases wlog)).write
                          (ab 0 + BitVec.ofNat 64 (dyn + c)) w
                          (envGet (senv.map (LogVal.eval bases)) valVar) =
                          some [.init (ab 0) .full
                            (applyLog base0 bases ((dyn + c, w, logEnvGet senv valVar) :: wlog))] := by
                        rw [BufCell.write_init_at _ _ _ _ _ (by omega) (by omega),
                            ← logEnvGet_eval bases senv valVar]
                        rfl
                      dsimp only [evalPromotedOps]
                      rw [hAddr]
                      refine BufFuncMReaches.store_at (idx := 0) (c := .init (ab 0) .full (applyLog base0 bases wlog))
                        (cs' := [.init (ab 0) .full (applyLog base0 bases ((dyn + c, w, logEnvGet senv valVar) :: wlog))])
                        rfl hWrite ?_
                      exact ih hStep
                  | succ _ => cases hOp
              | _ => rw [hA] at hOp; cases hOp
          | _ => cases hOp

private theorem arm64WpFuncM_of_stepLogOpsFast {α : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {skPtr : BitVec 64} {dqSk : Dfrac} {base0 skBs : List (BitVec 8)}
    {rd0 : Nat → MemW → Option LogVal}
    {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List LogVal} {wlog' : WriteLog} {guards' : List (Nat × Nat)}
    {regs : RegEnv} {F : SepProp} {k : List Val → RegEnv → FuncM α}
    (hLen0 : base0.length = 34800) (hLen1 : skBs.length = 3168)
    (hRd0 : ∀ off w lv, rd0 off w = some lv →
      off + w.bytes ≤ 34800 ∧
      lv.eval (fun i => if i == 0 then ab 0 else skPtr) =
        Val.decodeLE w ((base0.drop off).take w.bytes))
    (hStep : stepLogOpsFast rd0 skBs ops senv [] [] = some (senv', wlog', guards'))
    (hWfEnd : LogWf 34800 wlog')
    (hGuardsEnd : GuardsOk 3168 guards')
    (hCont :
      (ptsTo (ab 0) .full (applyLog base0 (fun i => if i == 0 then ab 0 else skPtr) wlog') ∗
       ptsTo skPtr dqSk skBs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest
          (senv'.map (LogVal.eval (fun i => if i == 0 then ab 0 else skPtr))) regs k)) :
    (ptsTo (ab 0) .full base0 ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest)
          (senv.map (LogVal.eval (fun i => if i == 0 then ab 0 else skPtr))) regs k) := by
  rw [evalPromotedOps_append_bind]
  dsimp only [arm64WpFuncM]
  rw [wpFuncM_bind arm64V4Arch envCtx cfg (fun o _ => onExit o)]
  have hReach : BufFuncMReaches
      [.init (ab 0) .full base0, .init skPtr dqSk skBs]
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ [])
        (senv.map (LogVal.eval (fun i => if i == 0 then ab 0 else skPtr))) regs
        (fun e r => .ret (e, r)))
      (fun p m' =>
        p = (senv'.map (LogVal.eval (fun i => if i == 0 then ab 0 else skPtr)), regs) ∧
        m' = [.init (ab 0) .full (applyLog base0 (fun i => if i == 0 then ab 0 else skPtr) wlog'),
              .init skPtr dqSk skBs])
      arm64BufRawSem :=
    bufFuncMReaches_of_stepLogOpsFast hLen0 hLen1 hRd0 hStep hWfEnd hGuardsEnd
      (BufFuncMReaches.ret ⟨rfl, rfl⟩)
  rw [List.append_nil] at hReach
  refine Entails.trans ?_ (wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o)
    (F := F) hReach (fun _ m' ⟨hp, hm'⟩ => by
      subst hp; subst hm'
      change ((ptsTo (ab 0) .full (applyLog base0 (fun i => if i == 0 then ab 0 else skPtr) wlog') ∗
               (ptsTo skPtr dqSk skBs ∗ emp)) ∗ F) ⊢ _
      refine Entails.trans ?_ hCont
      sep_perm))
  change _ ⊢ ((ptsTo (ab 0) .full base0 ∗ (ptsTo skPtr dqSk skBs ∗ emp)) ∗ F)
  sep_perm

private theorem list_split_at {α : Type} (xs : List α) (k : Nat) (x : α) (h : xs[k]? = some x) :
    xs = xs.take k ++ x :: xs.drop (k + 1) := by
  have hk : k < xs.length := by
    by_contra hGe
    rw [List.getElem?_eq_none (by omega)] at h; cases h
  have hx : xs[k] = x := by
    rw [List.getElem?_eq_getElem hk] at h; exact Option.some.inj h
  conv_lhs => rw [← List.take_append_drop k xs]
  rw [List.drop_eq_getElem_cons hk, hx]

private theorem enter_kdec_block {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp} {bid : BlockId} {blk : V4Block}
    {args : List Val} {regs : RegEnv} {P : SepProp}
    (hBlk : mlkemV5KyberDec_l1.blocks[bid]? = some blk)
    (hBody : P ⊢ arm64WpFuncM envCtx cfg onExit
      (fun out => match out with
        | .jump nb nvs nrs =>
            arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
              (keptAllocaPlan 34800) post tailPost nb nvs nrs
        | .ret vals _ =>
            |==> (planKeptRes arm64V4Arch.logic mlkemV5KyberDec_l1.allocas
                    (keptAllocaPlan 34800) ab ∗ post vals))
      (fun vals =>
        |==> (planKeptRes arm64V4Arch.logic mlkemV5KyberDec_l1.allocas
                (keptAllocaPlan 34800) ab ∗ tailPost vals))
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (blk.ops.map .orig) args.reverse regs
        (fun env' regs' => evalPromotedTerm blk.term env' regs'))) :
    P ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost bid args regs := by
  refine Entails.trans ?_ (arm64WpPromotedBlock_step kyberDecV5_hashDeser_keptPlan_valid)
  rw [evalPromotedBlockStep_of_eq mlkemV5KyberDec_l1 (keptAllocaPlan 34800) _ _ _ bid hBlk]
  have hOps : (promoteBlock (keptAllocaPlan 34800) bid blk).ops = blk.ops.map .orig := by
    simp only [promoteBlock, keptAllocaPlan, promoteOps_empty]
  rw [hOps]
  exact hBody

/-! ## Section 4: Pure `deserialize_12`, `m'`-Spill, & Byte-Slice Bridges -/

private theorem bv8_zext64_trunc8 (b : BitVec 8) :
    ((b.zeroExtend 64).truncate 8) = b := by
  bv_solve

private theorem bv8_zext64_trunc32 (b : BitVec 8) :
    ((b.zeroExtend 64).truncate 32) = b.zeroExtend 32 := by
  bv_solve

private theorem bytes_ext_getD_32 {bs : List (BitVec 8)} (hLen : bs.length = 32) :
    (List.ofFn (n := 32) fun i => bs.getD i.val 0#8) = bs := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 32
  · rw [List.getElem?_ofFn]
    simp only [hi, ↓reduceDIte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : i < bs.length), Option.getD_some]
  · rw [List.getElem?_ofFn]
    simp only [hi, ↓reduceDIte, List.getElem?_eq_none (by omega : bs.length ≤ i)]

private theorem leBytes128_word128_slice {bs : List (BitVec 8)} {off : Nat}
    (hOff : off + 16 ≤ bs.length) :
    leBytes128 (word128OfBytesLE bs off) = (bs.drop off).take 16 := by
  have h1 := val_decodeLE_w128_slice bs off
  have h2 := Val.encodeLE_decodeLE .w128 (bs := (bs.drop off).take 16)
    (by simp [List.length_take, List.length_drop]; omega)
  rw [h1, ProofLib.V4.Tactics.val_encodeLE_w128] at h2
  exact h2

private theorem val_int_w32_inj {a b : BitVec 32} (h : Val.int .w32 a = Val.int .w32 b) :
    a = b := by
  have h' : (Val.int .w32 a).asInt .w32 = (Val.int .w32 b).asInt .w32 := congrArg (Val.asInt .w32) h
  simpa [Val.asInt] using h'

private theorem simdIns32_2_eq_setSimdLane (lo64 : BitVec 64) (hi32 : BitVec 32) :
    simdIns32 (lo64.zeroExtend 128) 2 hi32 =
      setSimdLane (lo64.zeroExtend 128) 32 2 ((hi32.zeroExtend 64).zeroExtend 128) := by
  apply ext_lane32
  intro i
  rw [lane32_simdIns32]
  rcases i with ⟨_ | _ | _ | _ | n, hi⟩
  · dsimp only [lane32, setSimdLane]; bv_solve
  · dsimp only [lane32, setSimdLane]; bv_solve
  · dsimp only [lane32, setSimdLane]; bv_solve
  · dsimp only [lane32, setSimdLane]; bv_solve
  · omega

private theorem deser12_neon_eq_modVec (skBs : List (BitVec 8)) (polyOff c halfOff : Nat)
    (hc : c < 16) (hHalf : halfOff = 0 ∨ halfOff = 12) :
    let vRaw :=
      simdUshl8h
        (simdTbl16b
          (simdIns32 ((word64OfBytesLE skBs (24 * c + (polyOff + halfOff))).zeroExtend 128)
            2 (word32OfBytesLE skBs (24 * c + (polyOff + halfOff + 8))))
          0x0b0a0a09080707060504040302010100#128)
        0xfffc0000fffc0000fffc0000fffc0000#128 &&& dup8x16 0x0fff#16
    simdAdd8h (simdCmhs8h vRaw (dup8x16 3329#16) &&& dup8x16 0xf2ff#16) vRaw =
      deser12ModVec
        (deser12RawVec
          (word64OfBytesLE (AtomSep.Pure.readSlice ((skBs.drop polyOff).take 384) (24 * c + halfOff) 8) 0)
          (word32OfBytesLE (AtomSep.Pure.readSlice ((skBs.drop polyOff).take 384) (24 * c + halfOff + 8) 4) 0)) := by
  dsimp only
  unfold deser12ModVec deser12RawVec
  have hDup : (0xfffc0000fffc0000fffc0000fffc0000#128 : BitVec 128) =
      Ntt1024Base.dup4x32 0xfffc0000#32 := by
    decide
  have hW64 : word64OfBytesLE skBs (24 * c + (polyOff + halfOff)) =
      word64OfBytesLE (AtomSep.Pure.readSlice ((skBs.drop polyOff).take 384) (24 * c + halfOff) 8) 0 := by
    have hS : AtomSep.Pure.readSlice ((skBs.drop polyOff).take 384) (24 * c + halfOff) 8 =
        (skBs.drop (24 * c + (polyOff + halfOff))).take 8 := by
      dsimp only [AtomSep.Pure.readSlice]
      rw [slice_sub_eq (by omega)]
      congr 2; omega
    rw [hS]
    have h1 := val_decodeLE_w64_slice skBs (24 * c + (polyOff + halfOff))
    have h2 := val_decodeLE_w64_slice ((skBs.drop (24 * c + (polyOff + halfOff))).take 8) 0
    simp only [List.drop_zero, List.take_take, Nat.min_self] at h2
    exact congrArg Val.as64 (h1.symm.trans h2)
  have hW32 : word32OfBytesLE skBs (24 * c + (polyOff + halfOff + 8)) =
      word32OfBytesLE (AtomSep.Pure.readSlice ((skBs.drop polyOff).take 384) (24 * c + halfOff + 8) 4) 0 := by
    have hS : AtomSep.Pure.readSlice ((skBs.drop polyOff).take 384) (24 * c + halfOff + 8) 4 =
        (skBs.drop (24 * c + (polyOff + halfOff + 8))).take 4 := by
      dsimp only [AtomSep.Pure.readSlice]
      rw [slice_sub_eq (by omega)]
      congr 2; omega
    rw [hS]
    have h1 := val_decodeLE_w32_slice skBs (24 * c + (polyOff + halfOff + 8))
    have h2 := val_decodeLE_w32_slice ((skBs.drop (24 * c + (polyOff + halfOff + 8))).take 4) 0
    simp only [List.drop_zero, List.take_take, Nat.min_self] at h2
    exact val_int_w32_inj (h1.symm.trans h2)
  dsimp only [deser12ModVec, deser12RawVec]
  rw [hDup, hW64, hW32, simdIns32_2_eq_setSimdLane]

private theorem polyPairPrefixBytes_eq_pairSlotsBytes (pairs : Nat → BitVec 128 × BitVec 128) :
    ∀ n : Nat, polyPairPrefixBytes pairs n = pairSlotsBytes n pairs := by
  intro n
  have hGen : ∀ (k : Nat) (f : Nat → BitVec 128 × BitVec 128),
      polyPairPrefixBytes f k = pairSlotsBytes k f := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro f
        have hStep : ∀ m : Nat,
            polyPairPrefixBytes f (m + 1) =
              leBytes128 (f 0).1 ++ leBytes128 (f 0).2 ++
                polyPairPrefixBytes (fun i => f (i + 1)) m := by
          intro m
          induction m with
          | zero => simp [polyPairPrefixBytes_succ, polyPairPrefixBytes_zero]
          | succ m ihm =>
              rw [polyPairPrefixBytes_succ f (m + 1), ihm,
                  polyPairPrefixBytes_succ (fun i => f (i + 1)) m]
              simp only [List.append_assoc]
        rw [hStep k, ih (fun i => f (i + 1))]
        rfl
  exact hGen n pairs

private theorem polyPairPrefixBytes_deser12_eq_poly16ToBytes {bs : List (BitVec 8)}
    (hbs : 384 ≤ bs.length) :
    polyPairPrefixBytes (deser12ModPairAt bs) 16 =
      poly16ToBytes ((byteDecodeMod 12 bs).map (BitVec.ofNat 16 ·)) := by
  have ⟨hPoly, _, _⟩ := deser12ModPoly_spec hbs
  let outBytes := polyPairPrefixBytes (deser12ModPairAt bs) 16
  have hOutLen : outBytes.length = 512 := polyPairPrefixBytes_length _ 16
  rw [polyPairPrefixBytes_eq_pairSlotsBytes]
  dsimp only [poly16ToBytes]
  have hPairs : ∀ c < 16,
      deser12ModPairAt bs c =
        (PolyVec128 ((byteDecodeMod 12 bs).map (BitVec.ofNat 16 ·)) ⟨(2 * c) % 32, by omega⟩,
         PolyVec128 ((byteDecodeMod 12 bs).map (BitVec.ofNat 16 ·)) ⟨(2 * c + 1) % 32, by omega⟩) := by
    intro c hc
    rw [← hPoly]
    have hV0 := word128_readSlice16_eq_polyVec128 hOutLen ⟨2 * c, by omega⟩
    have hV1 := word128_readSlice16_eq_polyVec128 hOutLen ⟨2 * c + 1, by omega⟩
    have hMod0 : (2 * c) % 32 = 2 * c := Nat.mod_eq_of_lt (by omega)
    have hMod1 : (2 * c + 1) % 32 = 2 * c + 1 := Nat.mod_eq_of_lt (by omega)
    have hSlice : ∀ (v : Nat) (hv : v < 32),
        AtomSep.Pure.readSlice outBytes (16 * v) 16 =
          leBytes128 (if v % 2 = 0 then (deser12ModPairAt bs (v / 2)).1
                      else (deser12ModPairAt bs (v / 2)).2) := by
      intro v hv
      have hExt : ∀ j < 16,
          (AtomSep.Pure.readSlice outBytes (16 * v) 16).getD j 0#8 =
            (leBytes128 (if v % 2 = 0 then (deser12ModPairAt bs (v / 2)).1
                         else (deser12ModPairAt bs (v / 2)).2)).getD j 0#8 := by
        intro j hj
        have h1 : (AtomSep.Pure.readSlice outBytes (16 * v) 16).getD j 0#8 =
            outBytes.getD (16 * v + j) 0#8 := by
          simp [AtomSep.Pure.readSlice, List.getD_eq_getElem?_getD, hj]
        rw [h1]
        exact Ntt1024Deser12Base.getD_polyVecPrefixBytes _ 32 (16 * v + j) (by omega)
          |>.trans (by rw [show (16 * v + j) / 16 = v by omega,
                           show (16 * v + j) % 16 = j by omega])
      apply List.ext_getElem?
      intro j
      by_cases hj : j < 16
      · have hl1 : (AtomSep.Pure.readSlice outBytes (16 * v) 16).length = 16 :=
          AtomSep.Pure.readSlice_length (by omega)
        let tgtVec := if v % 2 = 0 then (deser12ModPairAt bs (v / 2)).1
                      else (deser12ModPairAt bs (v / 2)).2
        have hl2 : (leBytes128 tgtVec).length = 16 := AtomSep.Pure.leBytes128_length tgtVec
        have hg := hExt j hj
        have hGet1 : (AtomSep.Pure.readSlice outBytes (16 * v) 16)[j]? =
            some ((AtomSep.Pure.readSlice outBytes (16 * v) 16)[j]'(by omega)) :=
          List.getElem?_eq_getElem (by omega)
        have hGet2 : (leBytes128 tgtVec)[j]? = some ((leBytes128 tgtVec)[j]'(by omega)) :=
          List.getElem?_eq_getElem (by omega)
        change (AtomSep.Pure.readSlice outBytes (16 * v) 16).getD j 0#8 =
            (leBytes128 tgtVec).getD j 0#8 at hg
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hGet1, hGet2] at hg
        change (AtomSep.Pure.readSlice outBytes (16 * v) 16)[j]? = (leBytes128 tgtVec)[j]?
        rw [hGet1, hGet2]; exact congrArg some hg
      · let tgtVec := if v % 2 = 0 then (deser12ModPairAt bs (v / 2)).1
                      else (deser12ModPairAt bs (v / 2)).2
        change (AtomSep.Pure.readSlice outBytes (16 * v) 16)[j]? = (leBytes128 tgtVec)[j]?
        rw [List.getElem?_eq_none (by rw [AtomSep.Pure.readSlice_length (by omega)]; omega),
            List.getElem?_eq_none (by rw [AtomSep.Pure.leBytes128_length tgtVec]; omega)]
    have hFst : (deser12ModPairAt bs c).1 =
        PolyVec128 (bytesToPoly16 outBytes) ⟨2 * c, by omega⟩ := by
      rw [← hV0, hSlice (2 * c) (by omega)]
      simp only [show (2 * c) % 2 = 0 by omega, ↓reduceIte, show (2 * c) / 2 = c by omega]
      exact (AtomSep.Pure.word128OfBytesLE_leBytes128 _).symm
    have hSnd : (deser12ModPairAt bs c).2 =
        PolyVec128 (bytesToPoly16 outBytes) ⟨2 * c + 1, by omega⟩ := by
      rw [← hV1, hSlice (2 * c + 1) (by omega)]
      simp only [show (2 * c + 1) % 2 = 1 by omega, show (1 = 0) = False from by decide,
        ↓reduceIte, show (2 * c + 1) / 2 = c by omega]
      exact (AtomSep.Pure.word128OfBytesLE_leBytes128 _).symm
    exact Prod.ext (by simpa [hMod0] using hFst) (by simpa [hMod1] using hSnd)
  have hCongr : ∀ (n : Nat) (f g : Nat → BitVec 128 × BitVec 128),
      (∀ i < n, f i = g i) → pairSlotsBytes n f = pairSlotsBytes n g := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
        intro f g hEq
        dsimp only [pairSlotsBytes]
        rw [hEq 0 (by omega), ih (fun i => f (i + 1)) (fun i => g (i + 1))
          (fun i hi => hEq (i + 1) (by omega))]
  exact hCongr 16 _ _ hPairs

/-! ## Section 5: The 4 `deserialize_12` Loops (`b81`, `b83`, `b85`, `b87`) -/

private def deserMaskVec : BitVec 128 := 0xfffc0000fffc0000fffc0000fffc0000#128
private def deserQVec : BitVec 128 := dup8x16 3329#16
private def deserTblVec : BitVec 128 := 0x0b0a0a09080707060504040302010100#128

private theorem deser12_cond_eq (c : Nat) (hc : c < 16) :
    (!(BitVec.ofNat 64 (32 * c + 32) - 512#64 == 0#64)) = decide (c < 15) := by
  by_cases h15 : c = 15
  · subst h15; decide
  · have hNe : BitVec.ofNat 64 (32 * c + 32) - 512#64 ≠ 0#64 := by
      intro h
      have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at ht
      change (2 ^ 64 - 512 + (32 * c + 32) % 2 ^ 64) % 2 ^ 64 = 0 at ht
      omega
    have hBeq : (BitVec.ofNat 64 (32 * c + 32) - 512#64 == 0#64) = false :=
      beq_false_of_ne hNe
    have hDec : decide (c < 15) = true := decide_eq_true (by omega)
    rw [hBeq, hDec]; rfl

private theorem deser12_apply_two (stack polyBs : List (BitVec 8)) (c : Nat)
    (v0 v1 : BitVec 128) (hLen : stack.length = 34800) (hc : c < 16)
    (hPref : (stack.drop 4288).take (32 * c) = polyPairPrefixBytes (deser12ModPairAt polyBs) c)
    (hv0 : v0 = (deser12ModPairAt polyBs c).1) (hv1 : v1 = (deser12ModPairAt polyBs c).2) :
    let s' := updateBytes (updateBytes stack (0 + 32 * c + 4288) (leBytes128 v0))
                (0 + 32 * c + 4304) (leBytes128 v1)
    s'.length = 34800 ∧
    (s'.drop 4288).take (32 * (c + 1)) = polyPairPrefixBytes (deser12ModPairAt polyBs) (c + 1) ∧
    (∀ i, ¬(4288 ≤ i ∧ i < 4800) → s'[i]? = stack[i]?) := by
  dsimp only
  let s1 := updateBytes stack (0 + 32 * c + 4288) (leBytes128 v0)
  let s2 := updateBytes s1 (0 + 32 * c + 4304) (leBytes128 v1)
  have hl0 : (leBytes128 v0).length = 16 := AtomSep.Pure.leBytes128_length v0
  have hl1 : (leBytes128 v1).length = 16 := AtomSep.Pure.leBytes128_length v1
  have hs1Len : s1.length = 34800 := by
    rw [updateBytes_length (by rw [hl0, hLen]; omega), hLen]
  have hs2Len : s2.length = 34800 := by
    rw [updateBytes_length (by rw [hl1, hs1Len]; omega), hs1Len]
  refine ⟨hs2Len, ?_, ?_⟩
  · have hA : (s2.drop 4288).take (32 * c) = polyPairPrefixBytes (deser12ModPairAt polyBs) c := by
      rw [updateBytes_slice_disjoint (by rw [hl1, hs1Len]; omega) (Or.inl (by omega)),
          updateBytes_slice_disjoint (by rw [hl0, hLen]; omega) (Or.inl (by omega)), hPref]
    have hB : (s2.drop (4288 + 32 * c)).take 16 = leBytes128 v0 := by
      rw [updateBytes_slice_disjoint (by rw [hl1, hs1Len]; omega) (Or.inl (by omega))]
      have hEq := updateBytes_slice_eq (bs := stack) (off := 0 + 32 * c + 4288)
        (patch := leBytes128 v0) (by rw [hl0, hLen]; omega)
      rw [hl0] at hEq
      have hOff : 4288 + 32 * c = 0 + 32 * c + 4288 := by omega
      rw [hOff]; exact hEq
    have hC : (s2.drop (4288 + 32 * c + 16)).take 16 = leBytes128 v1 := by
      have hEq := updateBytes_slice_eq (bs := s1) (off := 0 + 32 * c + 4304)
        (patch := leBytes128 v1) (by rw [hl1, hs1Len]; omega)
      rw [hl1] at hEq
      have hOff : 4288 + 32 * c + 16 = 0 + 32 * c + 4304 := by omega
      rw [hOff]; exact hEq
    have hSplit1 : (s2.drop 4288).take (32 * (c + 1)) =
        (s2.drop 4288).take (32 * c) ++ (s2.drop (4288 + 32 * c)).take 32 := by
      have := (slice_append_adjacent (bs := s2) (a := 4288) (l1 := 32 * c) (l2 := 32)).symm
      rwa [show 32 * c + 32 = 32 * (c + 1) by omega] at this
    have hSplit2 : (s2.drop (4288 + 32 * c)).take 32 =
        (s2.drop (4288 + 32 * c)).take 16 ++ (s2.drop (4288 + 32 * c + 16)).take 16 :=
      (slice_append_adjacent (bs := s2) (a := 4288 + 32 * c) (l1 := 16) (l2 := 16)).symm
    rw [hSplit1, hSplit2, hA, hB, hC, hv0, hv1, polyPairPrefixBytes_succ, List.append_assoc]
  · intro i hi
    rw [updateBytes_getElem?_outside (by rw [hl1, hs1Len]; omega) (by rw [hl1]; omega),
        updateBytes_getElem?_outside (by rw [hl0, hLen]; omega) (by rw [hl0]; omega)]

private def b81LogArgs (c : Nat) : List LogVal :=
  [.u64Dyn (32 * c), .ptr 1 (24 * c) 1548, .ptr 0 0 4288, .ptr 0 0 28760,
   .ptr 0 0 14560, .ptr 0 0 28496, .ptr 0 0 34864, .val (.v128 deserMaskVec),
   .val (.v128 deserQVec), .ptr 1 0 1920, .ptr 1 0 384, .val (.v128 deserTblVec)]

private def b82LogArgs : List LogVal :=
  [.ptr 0 0 28760, .ptr 0 0 14560, .ptr 0 0 28496, .ptr 0 0 34864, .ptr 1 0 1920, .ptr 1 0 384]

private def b83LogArgs (c : Nat) : List LogVal :=
  [.u64Dyn (32 * c), .ptr 1 0 2304, .ptr 0 0 28760, .ptr 0 0 4288,
   .ptr 0 0 28496, .ptr 0 0 34864, .val (.v128 deserMaskVec), .val (.v128 deserQVec),
   .ptr 1 (24 * c) 1920, .ptr 1 0 384, .val (.v128 deserTblVec)]

private def b84LogArgs : List LogVal :=
  [.ptr 1 0 2304, .ptr 0 0 28760, .ptr 0 0 28496, .ptr 0 0 34864, .ptr 1 0 384]

private def b85LogArgs (c : Nat) : List LogVal :=
  [.u64Dyn (32 * c), .ptr 1 (24 * c) 2304, .ptr 0 0 28760, .ptr 0 0 4288,
   .ptr 0 0 28496, .ptr 0 0 34864, .val (.v128 deserQVec), .val (.v128 deserMaskVec),
   .ptr 1 0 2688, .val (.v128 deserTblVec)]

private def b86LogArgs : List LogVal :=
  [.ptr 0 0 28760, .ptr 0 0 28496, .ptr 0 0 34864, .ptr 1 0 2688]

private def b87LogArgs (c : Nat) : List LogVal :=
  [.u64Dyn (32 * c), .ptr 0 0 4288, .ptr 0 0 28760, .ptr 0 0 28496,
   .ptr 0 0 34864, .val (.v128 deserQVec), .val (.v128 deserMaskVec),
   .ptr 1 (24 * c) 2688, .val (.v128 deserTblVec)]

private theorem envGetList_map_logVal (bases : Nat → BitVec 64) (senv : List LogVal)
    (idxs : List Nat) (hBound : idxs.all (fun v => Nat.blt v senv.length) = true) :
    envGetList (senv.map (LogVal.eval bases)) idxs =
      (idxs.map (logEnvGet senv)).map (LogVal.eval bases) := by
  induction idxs with
  | nil => rfl
  | cons v vs ih =>
      simp only [List.all_cons, Bool.and_eq_true, Nat.blt_eq] at hBound
      simp only [envGetList, List.map_cons]
      refine congrArg₂ List.cons ?_ (ih hBound.2)
      simp only [envGet, logEnvGet, List.getD, List.getElem?_map,
        List.getElem?_eq_getElem hBound.1, Option.map_some, Option.getD_some]

private theorem logWf_two_128 {o1 o2 : Nat} {v1 v2 : LogVal}
    (h1 : o1 + 16 ≤ 34800) (h2 : o2 + 16 ≤ 34800) :
    LogWf 34800 [(o1, .w128, v1), (o2, .w128, v2)] := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact h1
  · rcases List.mem_cons.mp hw with rfl | hw
    · exact h2
    · cases hw

private theorem guardsOk_four {a la b lb c lc d ld : Nat}
    (ha : a + la ≤ 3168) (hb : b + lb ≤ 3168) (hc : c + lc ≤ 3168) (hd : d + ld ≤ 3168) :
    GuardsOk 3168 [(a, la), (b, lb), (c, lc), (d, ld)] := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · exact ha
  · rcases List.mem_cons.mp hg with rfl | hg
    · exact hb
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact hc
      · rcases List.mem_cons.mp hg with rfl | hg
        · exact hd
        · cases hg

private theorem b81_loop_aux {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp} {skPtr : BitVec 64} {dqSk : Dfrac}
    {skBs : List (BitVec 8)} {F : SepProp}
    (hSkLen : skBs.length = 3168)
    (rem : Nat) (hRem : 1 ≤ rem ∧ rem ≤ 16) :
    ∀ (stack : List (BitVec 8)) (regs : RegEnv),
      stack.length = 34800 →
      (stack.drop 4288).take (32 * (16 - rem)) =
        polyPairPrefixBytes (deser12ModPairAt ((skBs.drop 1536).take 384)) (16 - rem) →
      (∀ stackOut : List (BitVec 8),
        stackOut.length = 34800 →
        (stackOut.drop 4288).take 512 =
          poly16ToBytes ((byteDecodeMod 12 ((skBs.drop 1536).take 384)).map (BitVec.ofNat 16 ·)) →
        (∀ i, ¬(4288 ≤ i ∧ i < 4800) → stackOut[i]? = stack[i]?) →
        (ptsTo (ab 0) .full stackOut ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
            (keptAllocaPlan 34800) post tailPost 82
            (b82LogArgs.map (LogVal.eval (fun i => if i == 0 then ab 0 else skPtr))) regs) →
      (ptsTo (ab 0) .full stack ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost 81
          ((b81LogArgs (16 - rem)).map (LogVal.eval (fun i => if i == 0 then ab 0 else skPtr))) regs := by
  have hBlk : mlkemV5KyberDec_l1.blocks[81]? = some (mlkemV5KyberDec_l1.blocks[81]'(by decide)) := rfl
  let blk := mlkemV5KyberDec_l1.blocks[81]'(by decide)
  let bases : Nat → BitVec 64 := fun i => if i == 0 then ab 0 else skPtr
  induction rem with
  | zero => intro _ _ _ _ _; omega
  | succ rem ih =>
      intro stack regs hLen hPref hCont
      let c := 16 - (rem + 1)
      have hc : c < 16 := by omega
      have hBlk' : mlkemV5KyberDec_l1.blocks[81]? = some blk := hBlk
      refine enter_kdec_block hBlk' ?_
      have hRev : ((b81LogArgs c).map (LogVal.eval bases)).reverse =
          (b81LogArgs c).reverse.map (LogVal.eval bases) := (List.map_reverse).symm
      rw [hRev]
      let o := stepLogOpsFast (fun _ _ => none) skBs blk.ops (b81LogArgs c).reverse [] []
      have hs : o.isSome = true := rfl
      have hStep : o = some (o.get hs) := (Option.some_get hs).symm
      rw [show blk.ops.map PromotedOp.orig = blk.ops.map PromotedOp.orig ++ [] from (List.append_nil _).symm]
      refine arm64WpFuncM_of_stepLogOpsFast (rd0 := fun _ _ => none) (skBs := skBs)
        (ops := blk.ops) (senv := (b81LogArgs c).reverse)
        (senv' := (o.get hs).1) (wlog' := (o.get hs).2.1) (guards' := (o.get hs).2.2)
        hLen hSkLen (fun _ _ _ h => by cases h) hStep
        (logWf_two_128 (by change (0 + 32 * c + 4304) + 16 ≤ 34800; omega) (by omega))
        (guardsOk_four (by change (24 * c + 1556) + 4 ≤ 3168; omega)
          (by change (24 * c + 1544) + 4 ≤ 3168; omega)
          (by change (24 * c + 1548) + 8 ≤ 3168; omega)
          (by change (24 * c + 1536) + 8 ≤ 3168; omega)) ?_
      · have hTerm : blk.term =
            .condBr 0 81 [22, 27, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41] 82 [49, 48, 47, 46, 43, 42] := rfl
        dsimp only [evalPromotedOps, evalPromotedTerm]
        rw [hTerm]; dsimp only
        have hV0 := deser12_neon_eq_modVec skBs 1536 c 0 hc (Or.inl rfl)
        have hV1 := deser12_neon_eq_modVec skBs 1536 c 12 hc (Or.inr rfl)
        have hUpd := deser12_apply_two stack ((skBs.drop 1536).take 384) c _ _ hLen hc hPref hV0 hV1
        rcases hUpd with ⟨hLen', hPref', hPres'⟩
        have hCond : envGet ((o.get hs).1.map (LogVal.eval bases)) 0 =
            .bool (decide (c < 15)) := by
          change Val.bool (!(BitVec.ofNat 64 (32 * c + 32) - 512#64 == 0#64)) = _
          rw [deser12_cond_eq c hc]
        by_cases hRem0 : rem = 0
        · subst hRem0
          have hc15 : c = 15 := rfl
          have hCondF : decide (c < 15) = false := by rw [hc15]; decide
          rw [hCond, hCondF]
          simp only [Val.asBool, Bool.false_eq_true, ↓reduceIte]
          rw [arm64WpFuncM_ret]
          have hPolyOut :
              ((applyLog stack bases (o.get hs).2.1).drop 4288).take 512 =
                poly16ToBytes ((byteDecodeMod 12 ((skBs.drop 1536).take 384)).map (BitVec.ofNat 16 ·)) := by
            have hSubLen : ((skBs.drop 1536).take 384).length = 384 := by
              rw [List.length_take, List.length_drop, hSkLen]; decide
            have h16 := polyPairPrefixBytes_deser12_eq_poly16ToBytes hSubLen.ge
            exact hPref'.trans h16
          rw [envGetList_map_logVal _ _ _ rfl]
          exact hCont _ hLen' hPolyOut hPres'
        · have hCondT : decide (c < 15) = true := decide_eq_true (by omega)
          rw [hCond, hCondT]
          simp only [Val.asBool, ↓reduceIte]
          rw [arm64WpFuncM_ret]
          have hCnext : c + 1 = 16 - rem := by omega
          have hLogNext :
              [22, 27, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41].map (logEnvGet (o.get hs).1) =
              [.u64Dyn (32 * c + 32), .ptr 1 (24 * c) 1572, .ptr 0 0 4288, .ptr 0 0 28760,
               .ptr 0 0 14560, .ptr 0 0 28496, .ptr 0 0 34864, .val (.v128 deserMaskVec),
               .val (.v128 deserQVec), .ptr 1 0 1920, .ptr 1 0 384, .val (.v128 deserTblVec)] := rfl
          have hNextArgs :
              envGetList ((o.get hs).1.map (LogVal.eval bases))
                [22, 27, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41] =
              (b81LogArgs (16 - rem)).map (LogVal.eval bases) := by
            rw [envGetList_map_logVal _ _ _ rfl, hLogNext]
            dsimp only [b81LogArgs, List.map, LogVal.eval]
            refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl)
            · congr 1; congr 1; omega
            · congr 1; congr 1; congr 1; omega
          rw [hNextArgs]
          refine ih ⟨by omega, by omega⟩ _ regs hLen' (by rw [← hCnext]; exact hPref') ?_
          intro stackOut hOutLen hOutPoly hOutPres
          exact hCont stackOut hOutLen hOutPoly (fun i hi => (hOutPres i hi).trans (hPres' i hi))

private theorem b83_loop_aux {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp} {skPtr : BitVec 64} {dqSk : Dfrac}
    {skBs : List (BitVec 8)} {F : SepProp}
    (hSkLen : skBs.length = 3168)
    (rem : Nat) (hRem : 1 ≤ rem ∧ rem ≤ 16) :
    ∀ (stack : List (BitVec 8)) (regs : RegEnv),
      stack.length = 34800 →
      (stack.drop 4288).take (32 * (16 - rem)) =
        polyPairPrefixBytes (deser12ModPairAt ((skBs.drop 1920).take 384)) (16 - rem) →
      (∀ stackOut : List (BitVec 8),
        stackOut.length = 34800 →
        (stackOut.drop 4288).take 512 =
          poly16ToBytes ((byteDecodeMod 12 ((skBs.drop 1920).take 384)).map (BitVec.ofNat 16 ·)) →
        (∀ i, ¬(4288 ≤ i ∧ i < 4800) → stackOut[i]? = stack[i]?) →
        (ptsTo (ab 0) .full stackOut ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
            (keptAllocaPlan 34800) post tailPost 84
            (b84LogArgs.map (LogVal.eval (fun i => if i == 0 then ab 0 else skPtr))) regs) →
      (ptsTo (ab 0) .full stack ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost 83
          ((b83LogArgs (16 - rem)).map (LogVal.eval (fun i => if i == 0 then ab 0 else skPtr))) regs := by
  have hBlk : mlkemV5KyberDec_l1.blocks[83]? = some (mlkemV5KyberDec_l1.blocks[83]'(by decide)) := rfl
  let blk := mlkemV5KyberDec_l1.blocks[83]'(by decide)
  let bases : Nat → BitVec 64 := fun i => if i == 0 then ab 0 else skPtr
  induction rem with
  | zero => intro _ _ _ _ _; omega
  | succ rem ih =>
      intro stack regs hLen hPref hCont
      let c := 16 - (rem + 1)
      have hc : c < 16 := by omega
      refine enter_kdec_block hBlk ?_
      rw [(List.map_reverse (f := LogVal.eval bases) (l := b83LogArgs c)).symm]
      let o := stepLogOpsFast (fun _ _ => none) skBs blk.ops (b83LogArgs c).reverse [] []
      have hs : o.isSome = true := rfl
      have hStep : o = some (o.get hs) := (Option.some_get hs).symm
      rw [show blk.ops.map PromotedOp.orig = blk.ops.map PromotedOp.orig ++ [] from (List.append_nil _).symm]
      refine arm64WpFuncM_of_stepLogOpsFast (rd0 := fun _ _ => none) (skBs := skBs)
        (ops := blk.ops) (senv := (b83LogArgs c).reverse)
        (senv' := (o.get hs).1) (wlog' := (o.get hs).2.1) (guards' := (o.get hs).2.2)
        hLen hSkLen (fun _ _ _ h => by cases h) hStep
        (logWf_two_128 (by change (0 + 32 * c + 4304) + 16 ≤ 34800; omega) (by omega))
        (guardsOk_four (by change (24 * c + 1940) + 4 ≤ 3168; omega)
          (by change (24 * c + 1928) + 4 ≤ 3168; omega)
          (by change (24 * c + 1932) + 8 ≤ 3168; omega)
          (by change (24 * c + 1920) + 8 ≤ 3168; omega)) ?_
      · have hTerm : blk.term =
            .condBr 0 83 [22, 50, 49, 48, 47, 46, 45, 44, 29, 42, 41] 84 [50, 49, 47, 46, 42] := rfl
        dsimp only [evalPromotedOps, evalPromotedTerm]
        rw [hTerm]; dsimp only
        have hV0 := deser12_neon_eq_modVec skBs 1920 c 0 hc (Or.inl rfl)
        have hV1 := deser12_neon_eq_modVec skBs 1920 c 12 hc (Or.inr rfl)
        have hUpd := deser12_apply_two stack ((skBs.drop 1920).take 384) c _ _ hLen hc hPref hV0 hV1
        rcases hUpd with ⟨hLen', hPref', hPres'⟩
        have hCond : envGet ((o.get hs).1.map (LogVal.eval bases)) 0 = .bool (decide (c < 15)) := by
          change Val.bool (!(BitVec.ofNat 64 (32 * c + 32) - 512#64 == 0#64)) = _
          rw [deser12_cond_eq c hc]
        by_cases hRem0 : rem = 0
        · subst hRem0
          have hc15 : c = 15 := rfl
          rw [hCond, show decide (c < 15) = false by rw [hc15]; decide]
          simp only [Val.asBool, Bool.false_eq_true, ↓reduceIte]
          rw [arm64WpFuncM_ret]
          have hPolyOut :
              ((applyLog stack bases (o.get hs).2.1).drop 4288).take 512 =
                poly16ToBytes ((byteDecodeMod 12 ((skBs.drop 1920).take 384)).map (BitVec.ofNat 16 ·)) := by
            have hSubLen : ((skBs.drop 1920).take 384).length = 384 := by
              rw [List.length_take, List.length_drop, hSkLen]; decide
            exact hPref'.trans (polyPairPrefixBytes_deser12_eq_poly16ToBytes hSubLen.ge)
          rw [envGetList_map_logVal _ _ _ rfl]
          exact hCont _ hLen' hPolyOut hPres'
        · rw [hCond, show decide (c < 15) = true from decide_eq_true (by omega)]
          simp only [Val.asBool, ↓reduceIte]
          rw [arm64WpFuncM_ret]
          have hCnext : c + 1 = 16 - rem := by omega
          have hLogNext :
              [22, 50, 49, 48, 47, 46, 45, 44, 29, 42, 41].map (logEnvGet (o.get hs).1) =
              [.u64Dyn (32 * c + 32), .ptr 1 0 2304, .ptr 0 0 28760, .ptr 0 0 4288,
               .ptr 0 0 28496, .ptr 0 0 34864, .val (.v128 deserMaskVec), .val (.v128 deserQVec),
               .ptr 1 (24 * c) 1944, .ptr 1 0 384, .val (.v128 deserTblVec)] := rfl
          have hNextArgs :
              envGetList ((o.get hs).1.map (LogVal.eval bases))
                [22, 50, 49, 48, 47, 46, 45, 44, 29, 42, 41] =
              (b83LogArgs (16 - rem)).map (LogVal.eval bases) := by
            rw [envGetList_map_logVal _ _ _ rfl, hLogNext]
            dsimp only [b83LogArgs, List.map, LogVal.eval]
            refine congrArg₂ List.cons (by congr 1; congr 1; omega) ?_
            refine congrArg₂ List.cons rfl (congrArg₂ List.cons rfl (congrArg₂ List.cons rfl
              (congrArg₂ List.cons rfl (congrArg₂ List.cons rfl (congrArg₂ List.cons rfl
                (congrArg₂ List.cons rfl (congrArg₂ List.cons (by congr 1; congr 1; congr 1; omega) rfl)))))))
          rw [hNextArgs]
          refine ih ⟨by omega, by omega⟩ _ regs hLen' (by rw [← hCnext]; exact hPref') ?_
          intro stackOut hOutLen hOutPoly hOutPres
          exact hCont stackOut hOutLen hOutPoly (fun i hi => (hOutPres i hi).trans (hPres' i hi))

private theorem b85_loop_aux {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp} {skPtr : BitVec 64} {dqSk : Dfrac}
    {skBs : List (BitVec 8)} {F : SepProp}
    (hSkLen : skBs.length = 3168)
    (rem : Nat) (hRem : 1 ≤ rem ∧ rem ≤ 16) :
    ∀ (stack : List (BitVec 8)) (regs : RegEnv),
      stack.length = 34800 →
      (stack.drop 4288).take (32 * (16 - rem)) =
        polyPairPrefixBytes (deser12ModPairAt ((skBs.drop 2304).take 384)) (16 - rem) →
      (∀ stackOut : List (BitVec 8),
        stackOut.length = 34800 →
        (stackOut.drop 4288).take 512 =
          poly16ToBytes ((byteDecodeMod 12 ((skBs.drop 2304).take 384)).map (BitVec.ofNat 16 ·)) →
        (∀ i, ¬(4288 ≤ i ∧ i < 4800) → stackOut[i]? = stack[i]?) →
        (ptsTo (ab 0) .full stackOut ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
            (keptAllocaPlan 34800) post tailPost 86
            (b86LogArgs.map (LogVal.eval (fun i => if i == 0 then ab 0 else skPtr))) regs) →
      (ptsTo (ab 0) .full stack ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost 85
          ((b85LogArgs (16 - rem)).map (LogVal.eval (fun i => if i == 0 then ab 0 else skPtr))) regs := by
  have hBlk : mlkemV5KyberDec_l1.blocks[85]? = some (mlkemV5KyberDec_l1.blocks[85]'(by decide)) := rfl
  let blk := mlkemV5KyberDec_l1.blocks[85]'(by decide)
  let bases : Nat → BitVec 64 := fun i => if i == 0 then ab 0 else skPtr
  induction rem with
  | zero => intro _ _ _ _ _; omega
  | succ rem ih =>
      intro stack regs hLen hPref hCont
      let c := 16 - (rem + 1)
      have hc : c < 16 := by omega
      refine enter_kdec_block hBlk ?_
      rw [(List.map_reverse (f := LogVal.eval bases) (l := b85LogArgs c)).symm]
      let o := stepLogOpsFast (fun _ _ => none) skBs blk.ops (b85LogArgs c).reverse [] []
      have hs : o.isSome = true := rfl
      have hStep : o = some (o.get hs) := (Option.some_get hs).symm
      rw [show blk.ops.map PromotedOp.orig = blk.ops.map PromotedOp.orig ++ [] from (List.append_nil _).symm]
      refine arm64WpFuncM_of_stepLogOpsFast (rd0 := fun _ _ => none) (skBs := skBs)
        (ops := blk.ops) (senv := (b85LogArgs c).reverse)
        (senv' := (o.get hs).1) (wlog' := (o.get hs).2.1) (guards' := (o.get hs).2.2)
        hLen hSkLen (fun _ _ _ h => by cases h) hStep
        (logWf_two_128 (by change (0 + 32 * c + 4304) + 16 ≤ 34800; omega) (by omega))
        (guardsOk_four (by change (24 * c + 2324) + 4 ≤ 3168; omega)
          (by change (24 * c + 2312) + 4 ≤ 3168; omega)
          (by change (24 * c + 2316) + 8 ≤ 3168; omega)
          (by change (24 * c + 2304) + 8 ≤ 3168; omega)) ?_
      · have hTerm : blk.term =
            .condBr 0 85 [22, 29, 48, 47, 46, 45, 44, 43, 42, 41] 86 [48, 46, 45, 42] := rfl
        dsimp only [evalPromotedOps, evalPromotedTerm]
        rw [hTerm]; dsimp only
        have hV0 := deser12_neon_eq_modVec skBs 2304 c 0 hc (Or.inl rfl)
        have hV1 := deser12_neon_eq_modVec skBs 2304 c 12 hc (Or.inr rfl)
        have hUpd := deser12_apply_two stack ((skBs.drop 2304).take 384) c _ _ hLen hc hPref hV0 hV1
        rcases hUpd with ⟨hLen', hPref', hPres'⟩
        have hCond : envGet ((o.get hs).1.map (LogVal.eval bases)) 0 = .bool (decide (c < 15)) := by
          change Val.bool (!(BitVec.ofNat 64 (32 * c + 32) - 512#64 == 0#64)) = _
          rw [deser12_cond_eq c hc]
        by_cases hRem0 : rem = 0
        · subst hRem0
          have hc15 : c = 15 := rfl
          rw [hCond, show decide (c < 15) = false by rw [hc15]; decide]
          simp only [Val.asBool, Bool.false_eq_true, ↓reduceIte]
          rw [arm64WpFuncM_ret]
          have hPolyOut :
              ((applyLog stack bases (o.get hs).2.1).drop 4288).take 512 =
                poly16ToBytes ((byteDecodeMod 12 ((skBs.drop 2304).take 384)).map (BitVec.ofNat 16 ·)) := by
            have hSubLen : ((skBs.drop 2304).take 384).length = 384 := by
              rw [List.length_take, List.length_drop, hSkLen]; decide
            exact hPref'.trans (polyPairPrefixBytes_deser12_eq_poly16ToBytes hSubLen.ge)
          rw [envGetList_map_logVal _ _ _ rfl]
          exact hCont _ hLen' hPolyOut hPres'
        · rw [hCond, show decide (c < 15) = true from decide_eq_true (by omega)]
          simp only [Val.asBool, ↓reduceIte]
          rw [arm64WpFuncM_ret]
          have hCnext : c + 1 = 16 - rem := by omega
          have hLogNext :
              [22, 29, 48, 47, 46, 45, 44, 43, 42, 41].map (logEnvGet (o.get hs).1) =
              [.u64Dyn (32 * c + 32), .ptr 1 (24 * c) 2328, .ptr 0 0 28760, .ptr 0 0 4288,
               .ptr 0 0 28496, .ptr 0 0 34864, .val (.v128 deserQVec), .val (.v128 deserMaskVec),
               .ptr 1 0 2688, .val (.v128 deserTblVec)] := rfl
          have hNextArgs :
              envGetList ((o.get hs).1.map (LogVal.eval bases))
                [22, 29, 48, 47, 46, 45, 44, 43, 42, 41] =
              (b85LogArgs (16 - rem)).map (LogVal.eval bases) := by
            rw [envGetList_map_logVal _ _ _ rfl, hLogNext]
            dsimp only [b85LogArgs, List.map, LogVal.eval]
            refine congrArg₂ List.cons (by congr 1; congr 1; omega)
              (congrArg₂ List.cons (by congr 1; congr 1; congr 1; omega) rfl)
          rw [hNextArgs]
          refine ih ⟨by omega, by omega⟩ _ regs hLen' (by rw [← hCnext]; exact hPref') ?_
          intro stackOut hOutLen hOutPoly hOutPres
          exact hCont stackOut hOutLen hOutPoly (fun i hi => (hOutPres i hi).trans (hPres' i hi))

private theorem b87_loop_aux {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp} {skPtr : BitVec 64} {dqSk : Dfrac}
    {skBs : List (BitVec 8)} {F : SepProp}
    (hSkLen : skBs.length = 3168)
    (rem : Nat) (hRem : 1 ≤ rem ∧ rem ≤ 16) :
    ∀ (stack : List (BitVec 8)) (regs : RegEnv),
      stack.length = 34800 →
      (stack.drop 4288).take (32 * (16 - rem)) =
        polyPairPrefixBytes (deser12ModPairAt ((skBs.drop 2688).take 384)) (16 - rem) →
      (∀ stackOut : List (BitVec 8),
        stackOut.length = 34800 →
        (stackOut.drop 4288).take 512 =
          poly16ToBytes ((byteDecodeMod 12 ((skBs.drop 2688).take 384)).map (BitVec.ofNat 16 ·)) →
        (∀ i, ¬(4288 ≤ i ∧ i < 4800) → stackOut[i]? = stack[i]?) →
        (ptsTo (ab 0) .full stackOut ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
            (keptAllocaPlan 34800) post tailPost 88 (kyberDecB88Args (ab 0)) regs) →
      (ptsTo (ab 0) .full stack ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost 87
          ((b87LogArgs (16 - rem)).map (LogVal.eval (fun i => if i == 0 then ab 0 else skPtr))) regs := by
  have hBlk : mlkemV5KyberDec_l1.blocks[87]? = some (mlkemV5KyberDec_l1.blocks[87]'(by decide)) := rfl
  let blk := mlkemV5KyberDec_l1.blocks[87]'(by decide)
  let bases : Nat → BitVec 64 := fun i => if i == 0 then ab 0 else skPtr
  induction rem with
  | zero => intro _ _ _ _ _; omega
  | succ rem ih =>
      intro stack regs hLen hPref hCont
      let c := 16 - (rem + 1)
      have hc : c < 16 := by omega
      refine enter_kdec_block hBlk ?_
      rw [(List.map_reverse (f := LogVal.eval bases) (l := b87LogArgs c)).symm]
      let o := stepLogOpsFast (fun _ _ => none) skBs blk.ops (b87LogArgs c).reverse [] []
      have hs : o.isSome = true := rfl
      have hStep : o = some (o.get hs) := (Option.some_get hs).symm
      rw [show blk.ops.map PromotedOp.orig = blk.ops.map PromotedOp.orig ++ [] from (List.append_nil _).symm]
      refine arm64WpFuncM_of_stepLogOpsFast (rd0 := fun _ _ => none) (skBs := skBs)
        (ops := blk.ops) (senv := (b87LogArgs c).reverse)
        (senv' := (o.get hs).1) (wlog' := (o.get hs).2.1) (guards' := (o.get hs).2.2)
        hLen hSkLen (fun _ _ _ h => by cases h) hStep
        (logWf_two_128 (by change (0 + 32 * c + 4304) + 16 ≤ 34800; omega) (by omega))
        (guardsOk_four (by change (24 * c + 2708) + 4 ≤ 3168; omega)
          (by change (24 * c + 2696) + 4 ≤ 3168; omega)
          (by change (24 * c + 2700) + 8 ≤ 3168; omega)
          (by change (24 * c + 2688) + 8 ≤ 3168; omega)) ?_
      · have hTerm : blk.term =
            .condBr 0 87 [22, 48, 47, 46, 45, 44, 43, 29, 41] 88 [47, 46, 45] := rfl
        dsimp only [evalPromotedOps, evalPromotedTerm]
        rw [hTerm]; dsimp only
        have hV0 := deser12_neon_eq_modVec skBs 2688 c 0 hc (Or.inl rfl)
        have hV1 := deser12_neon_eq_modVec skBs 2688 c 12 hc (Or.inr rfl)
        have hUpd := deser12_apply_two stack ((skBs.drop 2688).take 384) c _ _ hLen hc hPref hV0 hV1
        rcases hUpd with ⟨hLen', hPref', hPres'⟩
        have hCond : envGet ((o.get hs).1.map (LogVal.eval bases)) 0 = .bool (decide (c < 15)) := by
          change Val.bool (!(BitVec.ofNat 64 (32 * c + 32) - 512#64 == 0#64)) = _
          rw [deser12_cond_eq c hc]
        by_cases hRem0 : rem = 0
        · subst hRem0
          have hc15 : c = 15 := rfl
          rw [hCond, show decide (c < 15) = false by rw [hc15]; decide]
          simp only [Val.asBool, Bool.false_eq_true, ↓reduceIte]
          rw [arm64WpFuncM_ret]
          have hPolyOut :
              ((applyLog stack bases (o.get hs).2.1).drop 4288).take 512 =
                poly16ToBytes ((byteDecodeMod 12 ((skBs.drop 2688).take 384)).map (BitVec.ofNat 16 ·)) := by
            have hSubLen : ((skBs.drop 2688).take 384).length = 384 := by
              rw [List.length_take, List.length_drop, hSkLen]; decide
            exact hPref'.trans (polyPairPrefixBytes_deser12_eq_poly16ToBytes hSubLen.ge)
          rw [envGetList_map_logVal _ _ _ rfl]
          exact hCont _ hLen' hPolyOut hPres'
        · rw [hCond, show decide (c < 15) = true from decide_eq_true (by omega)]
          simp only [Val.asBool, ↓reduceIte]
          rw [arm64WpFuncM_ret]
          have hCnext : c + 1 = 16 - rem := by omega
          have hLogNext :
              [22, 48, 47, 46, 45, 44, 43, 29, 41].map (logEnvGet (o.get hs).1) =
              [.u64Dyn (32 * c + 32), .ptr 0 0 4288, .ptr 0 0 28760, .ptr 0 0 28496,
               .ptr 0 0 34864, .val (.v128 deserQVec), .val (.v128 deserMaskVec),
               .ptr 1 (24 * c) 2712, .val (.v128 deserTblVec)] := rfl
          have hNextArgs :
              envGetList ((o.get hs).1.map (LogVal.eval bases))
                [22, 48, 47, 46, 45, 44, 43, 29, 41] =
              (b87LogArgs (16 - rem)).map (LogVal.eval bases) := by
            rw [envGetList_map_logVal _ _ _ rfl, hLogNext]
            dsimp only [b87LogArgs, List.map, LogVal.eval]
            refine congrArg₂ List.cons (by congr 1; congr 1; omega) ?_
            refine congrArg₂ List.cons rfl (congrArg₂ List.cons rfl (congrArg₂ List.cons rfl
              (congrArg₂ List.cons rfl (congrArg₂ List.cons rfl (congrArg₂ List.cons rfl
                (congrArg₂ List.cons (by congr 1; congr 1; congr 1; omega) rfl))))))
          rw [hNextArgs]
          refine ih ⟨by omega, by omega⟩ _ regs hLen' (by rw [← hCnext]; exact hPref') ?_
          intro stackOut hOutLen hOutPoly hOutPres
          exact hCont stackOut hOutLen hOutPoly (fun i hi => (hOutPres i hi).trans (hPres' i hi))

/-! ## Section 6: Straight-Line & Call Staging (`b77..b80`, `b82`, `b84`, `b86`) & Top Theorem -/

private theorem slice_eq_of_getElem?_eq {xs ys : List (BitVec 8)} {a len : Nat}
    (h : ∀ i, a ≤ i ∧ i < a + len → xs[i]? = ys[i]?) :
    (xs.drop a).take len = (ys.drop a).take len := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < len
  · simp only [List.getElem?_take_of_lt hj, List.getElem?_drop]
    exact h (a + j) ⟨by omega, by omega⟩
  · rw [List.getElem?_eq_none (by rw [List.length_take]; omega),
        List.getElem?_eq_none (by rw [List.length_take]; omega)]

private theorem slice_replicate_sub {xs : List (BitVec 8)} {a n off len : Nat} {v : BitVec 8}
    (h : (xs.drop a).take n = List.replicate n v) (hLe : off + len ≤ n) :
    (xs.drop (a + off)).take len = List.replicate len v := by
  rw [← slice_sub_eq hLe, h, List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega)]

private def logInRangesBool (rs : List (Nat × Nat)) : WriteLog → Bool
  | [] => true
  | (off, w, _) :: rest =>
      rs.any (fun r => Nat.ble r.1 off && Nat.ble (off + w.bytes) r.2) && logInRangesBool rs rest

private theorem applyLog_preserved_ranges {base : List (BitVec 8)} {bases : Nat → BitVec 64}
    {wlog : WriteLog} {rs : List (Nat × Nat)}
    (hWf : LogWf base.length wlog) (hIn : logInRangesBool rs wlog = true)
    {idx : Nat} (hNot : ∀ r ∈ rs, ¬(r.1 ≤ idx ∧ idx < r.2)) :
    (applyLog base bases wlog)[idx]? = base[idx]? := by
  induction wlog with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨off, w, lv⟩
      have hHead := hWf (off, w, lv) (List.mem_cons_self ..)
      have hTl : LogWf base.length tl := fun e he => hWf e (List.mem_cons_of_mem _ he)
      simp only [logInRangesBool, Bool.and_eq_true, List.any_eq_true, Nat.ble_eq] at hIn
      rcases hIn with ⟨⟨r, hrMem, hLo, hHi⟩, hRest⟩
      dsimp only [applyLog]
      have hOut : idx < off ∨ off + w.bytes ≤ idx := by
        by_contra hC
        exact hNot r hrMem ⟨by omega, by omega⟩
      rw [updateBytes_getElem?_outside (by rw [Val.encodeLE_length, applyLog_length hTl]; exact hHead)
            (by rw [Val.encodeLE_length]; exact hOut)]
      exact ih hTl hRest

private def checkStep {α : Type} (rd0 : Nat → MemW → Option LogVal) (skBs : List (BitVec 8))
    (ops : List Op) (senv : List LogVal) (rs : List (Nat × Nat))
    (extract : List LogVal → WriteLog → Option α) : Option α :=
  match stepLogOpsFast rd0 skBs ops senv [] [] with
  | none => none
  | some (se, wl, gd) =>
      if logWfBool 34800 wl && guardsOkBool 3168 gd && logInRangesBool rs wl then
        extract se wl
      else none

private theorem checkStep_sound {α : Type}
    {rd0 : Nat → MemW → Option LogVal} {skBs : List (BitVec 8)}
    {ops : List Op} {senv : List LogVal} {rs : List (Nat × Nat)}
    {extract : List LogVal → WriteLog → Option α} {ans : α}
    (h : checkStep rd0 skBs ops senv rs extract = some ans) :
    ∃ se wl gd,
      stepLogOpsFast rd0 skBs ops senv [] [] = some (se, wl, gd) ∧
      LogWf 34800 wl ∧ GuardsOk 3168 gd ∧ logInRangesBool rs wl = true ∧
      extract se wl = some ans := by
  unfold checkStep at h
  cases hO : stepLogOpsFast rd0 skBs ops senv [] [] with
  | none => rw [hO] at h; cases h
  | some p =>
      rcases p with ⟨se, wl, gd⟩
      rw [hO] at h; dsimp only at h
      split at h
      · rename_i hC
        simp only [Bool.and_eq_true] at hC
        exact ⟨se, wl, gd, rfl, logWf_of_bool hC.1.1, guardsOk_of_bool hC.1.2, hC.2, h⟩
      · cases h

private theorem applyLog_append (base : List (BitVec 8)) (bases : Nat → BitVec 64)
    (wl1 wl2 : WriteLog) :
    applyLog (applyLog base bases wl1) bases wl2 = applyLog base bases (wl2 ++ wl1) := by
  induction wl2 with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨off, w, lv⟩
      simp only [List.cons_append, applyLog, ih]

private theorem logWf_append {n : Nat} {wl1 wl2 : WriteLog}
    (h1 : LogWf n wl1) (h2 : LogWf n wl2) : LogWf n (wl2 ++ wl1) :=
  fun w hw => (List.mem_append.mp hw).elim (h2 w) (h1 w)

private def checkStep2 {α : Type}
    (rd1 rd2 : Nat → MemW → Option LogVal) (skBs : List (BitVec 8))
    (ops1 ops2 : List Op) (senv0 : List LogVal) (ret1 : List LogVal → List LogVal)
    (rs1 rs2 : List (Nat × Nat))
    (ext : List LogVal → WriteLog → List LogVal → WriteLog → Option α) : Option α :=
  match stepLogOpsFast rd1 skBs ops1 senv0 [] [] with
  | none => none
  | some (se1, wl1, gd1) =>
      if logWfBool 34800 wl1 && guardsOkBool 3168 gd1 && logInRangesBool rs1 wl1 then
        match stepLogOpsFast rd2 skBs ops2 (ret1 se1) [] [] with
        | none => none
        | some (se2, wl2, gd2) =>
            if logWfBool 34800 wl2 && guardsOkBool 3168 gd2 && logInRangesBool rs2 wl2 then
              ext se1 wl1 se2 wl2
            else none
      else none

private theorem checkStep2_sound {α : Type}
    {rd1 rd2 : Nat → MemW → Option LogVal} {skBs : List (BitVec 8)}
    {ops1 ops2 : List Op} {senv0 : List LogVal} {ret1 : List LogVal → List LogVal}
    {rs1 rs2 : List (Nat × Nat)}
    {ext : List LogVal → WriteLog → List LogVal → WriteLog → Option α} {ans : α}
    (h : checkStep2 rd1 rd2 skBs ops1 ops2 senv0 ret1 rs1 rs2 ext = some ans) :
    ∃ se1 wl1 gd1 se2 wl2 gd2,
      stepLogOpsFast rd1 skBs ops1 senv0 [] [] = some (se1, wl1, gd1) ∧
      LogWf 34800 wl1 ∧ GuardsOk 3168 gd1 ∧ logInRangesBool rs1 wl1 = true ∧
      stepLogOpsFast rd2 skBs ops2 (ret1 se1) [] [] = some (se2, wl2, gd2) ∧
      LogWf 34800 wl2 ∧ GuardsOk 3168 gd2 ∧ logInRangesBool rs2 wl2 = true ∧
      ext se1 wl1 se2 wl2 = some ans := by
  unfold checkStep2 at h
  cases hO1 : stepLogOpsFast rd1 skBs ops1 senv0 [] [] with
  | none => rw [hO1] at h; cases h
  | some p1 =>
      rcases p1 with ⟨se1, wl1, gd1⟩
      rw [hO1] at h; dsimp only at h
      split at h
      · rename_i hC1
        cases hO2 : stepLogOpsFast rd2 skBs ops2 (ret1 se1) [] [] with
        | none => rw [hO2] at h; cases h
        | some p2 =>
            rcases p2 with ⟨se2, wl2, gd2⟩
            rw [hO2] at h; dsimp only at h
            split at h
            · rename_i hC2
              simp only [Bool.and_eq_true] at hC1 hC2
              exact ⟨se1, wl1, gd1, se2, wl2, gd2, rfl,
                logWf_of_bool hC1.1.1, guardsOk_of_bool hC1.1.2, hC1.2, hO2,
                logWf_of_bool hC2.1.1, guardsOk_of_bool hC2.1.2, hC2.2, h⟩
            · cases h
      · cases h

private def checkStep3 {α β : Type}
    (rd1 rd2 rd3 : Nat → MemW → Option LogVal) (skBs : List (BitVec 8))
    (ops1 ops2 ops3 : List Op) (senv0 : List LogVal) (ret2 : List LogVal → List LogVal)
    (rs1 rs2 rs3 : List (Nat × Nat))
    (ext1 : List LogVal → WriteLog → Option α)
    (ext23 : List LogVal → WriteLog → List LogVal → WriteLog → Option β)
    (r1 : Val) : Option (α × β) :=
  match stepLogOpsFast rd1 skBs ops1 senv0 [] [] with
  | none => none
  | some (se1, wl1, gd1) =>
      if logWfBool 34800 wl1 && guardsOkBool 3168 gd1 && logInRangesBool rs1 wl1 then
        (ext1 se1 wl1).bind fun a1 =>
          match stepLogOpsFast rd2 skBs ops2 (.val r1 :: se1) [] [] with
          | none => none
          | some (se2, wl2, gd2) =>
              if logWfBool 34800 wl2 && guardsOkBool 3168 gd2 && logInRangesBool rs2 wl2 then
                match stepLogOpsFast rd3 skBs ops3 (ret2 se2) [] [] with
                | none => none
                | some (se3, wl3, gd3) =>
                    if logWfBool 34800 wl3 && guardsOkBool 3168 gd3 && logInRangesBool rs3 wl3 then
                      (ext23 se2 wl2 se3 wl3).map fun a23 => (a1, a23)
                    else none
              else none
      else none

private theorem checkStep3_sound {α β : Type}
    {rd1 rd2 rd3 : Nat → MemW → Option LogVal} {skBs : List (BitVec 8)}
    {ops1 ops2 ops3 : List Op} {senv0 : List LogVal} {ret2 : List LogVal → List LogVal}
    {rs1 rs2 rs3 : List (Nat × Nat)}
    {ext1 : List LogVal → WriteLog → Option α}
    {ext23 : List LogVal → WriteLog → List LogVal → WriteLog → Option β}
    {ans1 : α} {ans23 : β}
    (h : ∀ r1 : Val, checkStep3 rd1 rd2 rd3 skBs ops1 ops2 ops3 senv0 ret2 rs1 rs2 rs3 ext1 ext23 r1 =
      some (ans1, ans23)) :
    ∃ se1 wl1 gd1,
      stepLogOpsFast rd1 skBs ops1 senv0 [] [] = some (se1, wl1, gd1) ∧
      LogWf 34800 wl1 ∧ GuardsOk 3168 gd1 ∧ logInRangesBool rs1 wl1 = true ∧
      ext1 se1 wl1 = some ans1 ∧
      ∀ r1 : Val, ∃ se2 wl2 gd2 se3 wl3 gd3,
        stepLogOpsFast rd2 skBs ops2 (.val r1 :: se1) [] [] = some (se2, wl2, gd2) ∧
        LogWf 34800 wl2 ∧ GuardsOk 3168 gd2 ∧ logInRangesBool rs2 wl2 = true ∧
        stepLogOpsFast rd3 skBs ops3 (ret2 se2) [] [] = some (se3, wl3, gd3) ∧
        LogWf 34800 wl3 ∧ GuardsOk 3168 gd3 ∧ logInRangesBool rs3 wl3 = true ∧
        ext23 se2 wl2 se3 wl3 = some ans23 := by
  have h0 := h (.int .w64 0#64)
  unfold checkStep3 at h0
  cases hO1 : stepLogOpsFast rd1 skBs ops1 senv0 [] [] with
  | none => rw [hO1] at h0; cases h0
  | some p1 =>
      rcases p1 with ⟨se1, wl1, gd1⟩
      rw [hO1] at h0; dsimp only at h0
      split at h0
      · rename_i hC1
        cases hE1 : ext1 se1 wl1 with
        | none => rw [hE1] at h0; cases h0
        | some a1 =>
            rw [hE1] at h0; simp only [Option.bind_some] at h0
            have hA1 : a1 = ans1 := by
              cases hO2 : stepLogOpsFast rd2 skBs ops2 (.val (.int .w64 0#64) :: se1) [] [] with
              | none => rw [hO2] at h0; cases h0
              | some p2 =>
                  rcases p2 with ⟨se2, wl2, gd2⟩; rw [hO2] at h0; dsimp only at h0
                  split at h0
                  · cases hO3 : stepLogOpsFast rd3 skBs ops3 (ret2 se2) [] [] with
                    | none => rw [hO3] at h0; cases h0
                    | some p3 =>
                        rcases p3 with ⟨se3, wl3, gd3⟩; rw [hO3] at h0; dsimp only at h0
                        split at h0
                        · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h0
                          rcases h0 with ⟨_, _, hEq, _⟩; exact hEq
                        · cases h0
                  · cases h0
            subst hA1
            have hC1' := hC1
            simp only [Bool.and_eq_true] at hC1'
            refine ⟨se1, wl1, gd1, rfl, logWf_of_bool hC1'.1.1, guardsOk_of_bool hC1'.1.2, hC1'.2,
              hE1, fun r1 => ?_⟩
            have hr := h r1
            unfold checkStep3 at hr
            rw [hO1] at hr; dsimp only at hr
            simp only [hC1, ↓reduceIte, hE1, Option.bind_some] at hr
            cases hO2 : stepLogOpsFast rd2 skBs ops2 (.val r1 :: se1) [] [] with
            | none => rw [hO2] at hr; cases hr
            | some p2 =>
                rcases p2 with ⟨se2, wl2, gd2⟩; rw [hO2] at hr; dsimp only at hr
                split at hr
                · rename_i hC2
                  cases hO3 : stepLogOpsFast rd3 skBs ops3 (ret2 se2) [] [] with
                  | none => rw [hO3] at hr; cases hr
                  | some p3 =>
                      rcases p3 with ⟨se3, wl3, gd3⟩; rw [hO3] at hr; dsimp only at hr
                      split at hr
                      · rename_i hC3
                        simp only [Bool.and_eq_true] at hC2 hC3
                        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hr
                        rcases hr with ⟨b, hE23, _, rfl⟩
                        exact ⟨se2, wl2, gd2, se3, wl3, gd3, rfl,
                          logWf_of_bool hC2.1.1, guardsOk_of_bool hC2.1.2, hC2.2, hO3,
                          logWf_of_bool hC3.1.1, guardsOk_of_bool hC3.1.2, hC3.2, hE23⟩
                      · cases hr
                · cases hr
      · cases h0

private def checkStep4 {α β : Type}
    (rd1 rd2 rd3 rd4 : Nat → MemW → Option LogVal) (skBs : List (BitVec 8))
    (ops1 ops2 ops3 ops4 : List Op) (senv0 : List LogVal)
    (ret1 ret3 : List LogVal → List LogVal)
    (rs1 rs2 rs3 rs4 : List (Nat × Nat))
    (ext12 : List LogVal → WriteLog → List LogVal → WriteLog → Option α)
    (ext34 : List LogVal → WriteLog → List LogVal → WriteLog → Option β)
    (r2 : Val) : Option (α × β) :=
  match stepLogOpsFast rd1 skBs ops1 senv0 [] [] with
  | none => none
  | some (se1, wl1, gd1) =>
      if logWfBool 34800 wl1 && guardsOkBool 3168 gd1 && logInRangesBool rs1 wl1 then
        match stepLogOpsFast rd2 skBs ops2 (ret1 se1) [] [] with
        | none => none
        | some (se2, wl2, gd2) =>
            if logWfBool 34800 wl2 && guardsOkBool 3168 gd2 && logInRangesBool rs2 wl2 then
              (ext12 se1 wl1 se2 wl2).bind fun a12 =>
                match stepLogOpsFast rd3 skBs ops3 (.val r2 :: se2) [] [] with
                | none => none
                | some (se3, wl3, gd3) =>
                    if logWfBool 34800 wl3 && guardsOkBool 3168 gd3 && logInRangesBool rs3 wl3 then
                      match stepLogOpsFast rd4 skBs ops4 (ret3 se3) [] [] with
                      | none => none
                      | some (se4, wl4, gd4) =>
                          if logWfBool 34800 wl4 && guardsOkBool 3168 gd4 && logInRangesBool rs4 wl4 then
                            (ext34 se3 wl3 se4 wl4).map fun a34 => (a12, a34)
                          else none
                    else none
            else none
      else none

private theorem checkStep4_sound {α β : Type}
    {rd1 rd2 rd3 rd4 : Nat → MemW → Option LogVal} {skBs : List (BitVec 8)}
    {ops1 ops2 ops3 ops4 : List Op} {senv0 : List LogVal}
    {ret1 ret3 : List LogVal → List LogVal}
    {rs1 rs2 rs3 rs4 : List (Nat × Nat)}
    {ext12 : List LogVal → WriteLog → List LogVal → WriteLog → Option α}
    {ext34 : List LogVal → WriteLog → List LogVal → WriteLog → Option β}
    {ans12 : α} {ans34 : β}
    (h : ∀ r2 : Val, checkStep4 rd1 rd2 rd3 rd4 skBs ops1 ops2 ops3 ops4 senv0 ret1 ret3
      rs1 rs2 rs3 rs4 ext12 ext34 r2 = some (ans12, ans34)) :
    ∃ se1 wl1 gd1 se2 wl2 gd2,
      stepLogOpsFast rd1 skBs ops1 senv0 [] [] = some (se1, wl1, gd1) ∧
      LogWf 34800 wl1 ∧ GuardsOk 3168 gd1 ∧ logInRangesBool rs1 wl1 = true ∧
      stepLogOpsFast rd2 skBs ops2 (ret1 se1) [] [] = some (se2, wl2, gd2) ∧
      LogWf 34800 wl2 ∧ GuardsOk 3168 gd2 ∧ logInRangesBool rs2 wl2 = true ∧
      ext12 se1 wl1 se2 wl2 = some ans12 ∧
      ∀ r2 : Val, ∃ se3 wl3 gd3 se4 wl4 gd4,
        stepLogOpsFast rd3 skBs ops3 (.val r2 :: se2) [] [] = some (se3, wl3, gd3) ∧
        LogWf 34800 wl3 ∧ GuardsOk 3168 gd3 ∧ logInRangesBool rs3 wl3 = true ∧
        stepLogOpsFast rd4 skBs ops4 (ret3 se3) [] [] = some (se4, wl4, gd4) ∧
        LogWf 34800 wl4 ∧ GuardsOk 3168 gd4 ∧ logInRangesBool rs4 wl4 = true ∧
        ext34 se3 wl3 se4 wl4 = some ans34 := by
  have h0 := h (.int .w64 0#64)
  unfold checkStep4 at h0
  cases hO1 : stepLogOpsFast rd1 skBs ops1 senv0 [] [] with
  | none => rw [hO1] at h0; cases h0
  | some p1 =>
      rcases p1 with ⟨se1, wl1, gd1⟩; rw [hO1] at h0; dsimp only at h0
      split at h0
      · rename_i hC1
        cases hO2 : stepLogOpsFast rd2 skBs ops2 (ret1 se1) [] [] with
        | none => rw [hO2] at h0; cases h0
        | some p2 =>
            rcases p2 with ⟨se2, wl2, gd2⟩; rw [hO2] at h0; dsimp only at h0
            split at h0
            · rename_i hC2
              cases hE12 : ext12 se1 wl1 se2 wl2 with
              | none => rw [hE12] at h0; cases h0
              | some a12 =>
                  rw [hE12] at h0; simp only [Option.bind_some] at h0
                  have hA12 : a12 = ans12 := by
                    cases hO3 : stepLogOpsFast rd3 skBs ops3 (.val (.int .w64 0#64) :: se2) [] [] with
                    | none => rw [hO3] at h0; cases h0
                    | some p3 =>
                        rcases p3 with ⟨se3, wl3, gd3⟩; rw [hO3] at h0; dsimp only at h0
                        split at h0
                        · cases hO4 : stepLogOpsFast rd4 skBs ops4 (ret3 se3) [] [] with
                          | none => rw [hO4] at h0; cases h0
                          | some p4 =>
                              rcases p4 with ⟨se4, wl4, gd4⟩; rw [hO4] at h0; dsimp only at h0
                              split at h0
                              · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h0
                                rcases h0 with ⟨_, _, hEq, _⟩; exact hEq
                              · cases h0
                        · cases h0
                  subst hA12
                  have hC1' := hC1; have hC2' := hC2
                  simp only [Bool.and_eq_true] at hC1' hC2'
                  refine ⟨se1, wl1, gd1, se2, wl2, gd2, rfl,
                    logWf_of_bool hC1'.1.1, guardsOk_of_bool hC1'.1.2, hC1'.2, hO2,
                    logWf_of_bool hC2'.1.1, guardsOk_of_bool hC2'.1.2, hC2'.2, hE12, fun r2 => ?_⟩
                  have hr := h r2
                  unfold checkStep4 at hr
                  rw [hO1] at hr; dsimp only at hr
                  simp only [hC1, ↓reduceIte, hO2, hC2, hE12, Option.bind_some] at hr
                  cases hO3 : stepLogOpsFast rd3 skBs ops3 (.val r2 :: se2) [] [] with
                  | none => rw [hO3] at hr; cases hr
                  | some p3 =>
                      rcases p3 with ⟨se3, wl3, gd3⟩; rw [hO3] at hr; dsimp only at hr
                      split at hr
                      · rename_i hC3
                        cases hO4 : stepLogOpsFast rd4 skBs ops4 (ret3 se3) [] [] with
                        | none => rw [hO4] at hr; cases hr
                        | some p4 =>
                            rcases p4 with ⟨se4, wl4, gd4⟩; rw [hO4] at hr; dsimp only at hr
                            split at hr
                            · rename_i hC4
                              simp only [Bool.and_eq_true] at hC3 hC4
                              simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hr
                              rcases hr with ⟨b, hE34, _, rfl⟩
                              exact ⟨se3, wl3, gd3, se4, wl4, gd4, rfl,
                                logWf_of_bool hC3.1.1, guardsOk_of_bool hC3.1.2, hC3.2, hO4,
                                logWf_of_bool hC4.1.1, guardsOk_of_bool hC4.1.2, hC4.2, hE34⟩
                            · cases hr
                      · cases hr
            · cases h0
      · cases h0

private def extractIdxArgs (idxs : List Nat) (se : List LogVal) : Option (List LogVal) :=
  if idxs.all (fun v => Nat.blt v se.length) then some (idxs.map (logEnvGet se)) else none

private theorem evalPromotedOps_call {α : Type} (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (sid : SymId) (cc : CallConvId) (argVars : List Nat) (rest : List PromotedOp)
    (env : List Val) (regs : RegEnv) (k : List Val → RegEnv → FuncM α) :
    evalPromotedOps symAddr ab tls (.orig (.call sid cc argVars) :: rest) env regs k =
      .call sid cc (envGetList env argVars) (fun rs =>
        evalPromotedOps symAddr ab tls rest (rs.reverse ++ env) regs k) := rfl

private theorem extractIdxArgs_sound {idxs : List Nat} {se out : List LogVal}
    (h : extractIdxArgs idxs se = some out) :
    idxs.all (fun v => Nat.blt v se.length) = true ∧ idxs.map (logEnvGet se) = out := by
  unfold extractIdxArgs at h
  split at h
  · rename_i hAll; cases h; exact ⟨hAll, rfl⟩
  · cases h

private def rdRo2110 (off : Nat) (w : MemW) : Option LogVal :=
  match w with
  | .w128 => if Nat.beq off 2208 then some (.val (.v128 deserTblVec)) else none
  | _ => none

private theorem rdRo2110_sound {ab0 skPtr : BitVec 64} {stack : List (BitVec 8)}
    (hRo : (stack.drop 2208).take 16 = cst16_off2110Atom.bytes) :
    ∀ off w lv, rdRo2110 off w = some lv →
      off + w.bytes ≤ 34800 ∧
      lv.eval (fun i => if i == 0 then ab0 else skPtr) =
        Val.decodeLE w ((stack.drop off).take w.bytes) := by
  intro off w lv h
  unfold rdRo2110 at h
  cases w <;> dsimp only at h
  · cases h
  · cases h
  · cases h
  · cases h
  · split at h
    · rename_i hEq
      cases h
      have hOff : off = 2208 := Nat.beq_eq.mp hEq
      subst hOff
      refine ⟨by decide, ?_⟩
      rw [show MemW.w128.bytes = 16 from rfl, hRo]
      dsimp only [LogVal.eval, deserTblVec]
      have hD := val_decodeLE_w128_slice cst16_off2110Atom.bytes 0
      simp only [List.drop_zero, List.take_of_length_le (show cst16_off2110Atom.bytes.length ≤ 16 by decide)] at hD
      rw [hD, Ntt1024Rodata.cst16_off2110_word128]
    · cases h

private def b80LogArgs : List LogVal :=
  [.u64Const 0, .ptr 1 0 1548, .ptr 0 0 4288, .ptr 0 0 28760, .ptr 0 0 14560,
   .ptr 0 0 28496, .ptr 0 0 34864, .val (.v128 0#128), .val (.v128 deserQVec),
   .ptr 1 0 1920, .ptr 1 0 384, .val (.v128 0#128), .val (.v128 deserTblVec)]

private theorem b80_to_b82_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp} {skPtr : BitVec 64} {dqSk : Dfrac}
    {skBs stack : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hLen : stack.length = 34800) (hSkLen : skBs.length = 3168)
    (hCont : ∀ stackOut : List (BitVec 8),
      stackOut.length = 34800 →
      (stackOut.drop 4288).take 512 =
        poly16ToBytes ((byteDecodeMod 12 ((skBs.drop 1536).take 384)).map (BitVec.ofNat 16 ·)) →
      (∀ i, ¬(4288 ≤ i ∧ i < 4800) → stackOut[i]? = stack[i]?) →
      (ptsTo (ab 0) .full stackOut ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost 82
          (b82LogArgs.map (LogVal.eval (fun i => if i == 0 then ab 0 else skPtr))) regs) :
    (ptsTo (ab 0) .full stack ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
        (keptAllocaPlan 34800) post tailPost 80
        (b80LogArgs.map (LogVal.eval (fun i => if i == 0 then ab 0 else skPtr))) regs := by
  have hBlk : mlkemV5KyberDec_l1.blocks[80]? = some (mlkemV5KyberDec_l1.blocks[80]'(by decide)) := rfl
  let blk := mlkemV5KyberDec_l1.blocks[80]'(by decide)
  let bases : Nat → BitVec 64 := fun i => if i == 0 then ab 0 else skPtr
  refine enter_kdec_block hBlk ?_
  rw [(List.map_reverse (f := LogVal.eval bases) (l := b80LogArgs)).symm]
  obtain ⟨se, wl, gd, hStep, hWf, hGd, hIn, hExt⟩ := checkStep_sound
    (rd0 := fun _ _ => none) (skBs := skBs) (ops := blk.ops) (senv := b80LogArgs.reverse)
    (rs := [(4288, 4800)])
    (extract := fun se _ => extractIdxArgs [18, 17, 16, 15, 14, 13, 12, 4, 10, 9, 8, 6] se)
    (ans := [.u64Const 0, .ptr 1 0 1548, .ptr 0 0 4288, .ptr 0 0 28760, .ptr 0 0 14560,
             .ptr 0 0 28496, .ptr 0 0 34864, .val (.v128 deserMaskVec), .val (.v128 deserQVec),
             .ptr 1 0 1920, .ptr 1 0 384, .val (.v128 deserTblVec)]) rfl
  rcases extractIdxArgs_sound hExt with ⟨hBound, hBrArgs⟩
  rw [show blk.ops.map PromotedOp.orig = blk.ops.map PromotedOp.orig ++ [] from (List.append_nil _).symm]
  refine arm64WpFuncM_of_stepLogOpsFast (rd0 := fun _ _ => none) (skBs := skBs)
    (ops := blk.ops) (senv := b80LogArgs.reverse)
    hLen hSkLen (fun _ _ _ h => by cases h) hStep hWf hGd ?_
  have hTerm : blk.term = .br 81 [18, 17, 16, 15, 14, 13, 12, 4, 10, 9, 8, 6] := rfl
  dsimp only [evalPromotedOps, evalPromotedTerm]
  rw [hTerm]; dsimp only
  rw [arm64WpFuncM_ret, envGetList_map_logVal _ _ _ hBound, hBrArgs]
  have hLen1 : (applyLog stack bases wl).length = 34800 := by
    rw [applyLog_length (by rw [hLen]; exact hWf), hLen]
  have hPres1 : ∀ i, ¬(4288 ≤ i ∧ i < 4800) → (applyLog stack bases wl)[i]? = stack[i]? :=
    fun i hi => applyLog_preserved_ranges (by rw [hLen]; exact hWf) hIn
      (fun r hr => by rcases List.mem_singleton.mp hr with rfl; exact hi)
  refine b81_loop_aux hSkLen 16 ⟨by omega, by omega⟩ _ regs hLen1 rfl ?_
  intro stackOut hOutLen hOutPoly hOutPres
  exact hCont stackOut hOutLen hOutPoly (fun i hi => (hOutPres i hi).trans (hPres1 i hi))

private theorem b82_to_b84_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp} {skPtr : BitVec 64} {dqSk : Dfrac}
    {skBs stack t0 : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hMemcpy : ∀ dstBs srcBs : List (BitVec 8),
      envCtx.calls 2 1 (memcpyFullV4Spec 1 .full dstBs srcBs))
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hLen : stack.length = 34800) (hSkLen : skBs.length = 3168) (hT0Len : t0.length = 512)
    (hT0 : (stack.drop 4288).take 512 = t0)
    (hRo : (stack.drop 2208).take 16 = cst16_off2110Atom.bytes)
    (hCont : ∀ stackOut : List (BitVec 8),
      stackOut.length = 34800 →
      (stackOut.drop 22752).take 512 = t0 →
      (stackOut.drop 4288).take 512 =
        poly16ToBytes ((byteDecodeMod 12 ((skBs.drop 1920).take 384)).map (BitVec.ofNat 16 ·)) →
      (∀ i, ¬(4288 ≤ i ∧ i < 4800) → ¬(22752 ≤ i ∧ i < 23264) → stackOut[i]? = stack[i]?) →
      (ptsTo (ab 0) .full stackOut ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost 84
          (b84LogArgs.map (LogVal.eval (fun i => if i == 0 then ab 0 else skPtr))) regs) :
    (ptsTo (ab 0) .full stack ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
        (keptAllocaPlan 34800) post tailPost 82
        (b82LogArgs.map (LogVal.eval (fun i => if i == 0 then ab 0 else skPtr))) regs := by
  have hBlk : mlkemV5KyberDec_l1.blocks[82]? = some (mlkemV5KyberDec_l1.blocks[82]'(by decide)) := rfl
  let blk := mlkemV5KyberDec_l1.blocks[82]'(by decide)
  let bases : Nat → BitVec 64 := fun i => if i == 0 then ab 0 else skPtr
  have hSplit : blk.ops = blk.ops.take 10 ++ Op.call 2 1 [7, 3, 5] :: blk.ops.drop 11 :=
    list_split_at blk.ops 10 _ rfl
  refine enter_kdec_block hBlk ?_
  rw [(List.map_reverse (f := LogVal.eval bases) (l := b82LogArgs)).symm, hSplit,
      List.map_append, List.map_cons]
  obtain ⟨se1, wl1, gd1, se2, wl2, gd2, hStep1, hWf1, hGd1, _, hStep2, hWf2, hGd2, hIn2, hExt⟩ :=
    checkStep2_sound
      (rd1 := fun _ _ => none) (rd2 := rdRo2110) (skBs := skBs)
      (ops1 := blk.ops.take 10) (ops2 := blk.ops.drop 11)
      (senv0 := b82LogArgs.reverse) (ret1 := fun se => .ptr 0 0 22752 :: se)
      (rs1 := []) (rs2 := [(4288, 4800)])
      (ext := fun se1 wl1 se2 _ =>
        if wl1.isEmpty then
          (extractIdxArgs [7, 3, 5] se1).bind fun a1 =>
            (extractIdxArgs [34, 32, 60, 45, 58, 57, 40, 39, 56, 55, 37] se2).map fun a2 => (a1, a2)
        else none)
      (ans := ([.ptr 0 0 22752, .ptr 0 0 4288, .u64Const 512],
               [.u64Const 0, .ptr 1 0 2304, .ptr 0 0 28760, .ptr 0 0 4288, .ptr 0 0 28496,
                .ptr 0 0 34864, .val (.v128 deserMaskVec), .val (.v128 deserQVec),
                .ptr 1 0 1920, .ptr 1 0 384, .val (.v128 deserTblVec)])) rfl
  have hW1Nil : wl1 = [] := by
    split at hExt
    · exact List.isEmpty_iff.mp ‹_›
    · cases hExt
  rw [hW1Nil] at hExt
  simp only [List.isEmpty_nil, ↓reduceIte, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Prod.mk.injEq] at hExt
  rcases hExt with ⟨_, hIdx1, _, hIdx2, rfl, rfl⟩
  rcases extractIdxArgs_sound hIdx1 with ⟨hBnd1, hCallArgs1⟩
  rcases extractIdxArgs_sound hIdx2 with ⟨hBnd2, hBrArgs2⟩
  refine arm64WpFuncM_of_stepLogOpsFast (rd0 := fun _ _ => none) (skBs := skBs)
    (ops := blk.ops.take 10) (senv := b82LogArgs.reverse)
    hLen hSkLen (fun _ _ _ h => by cases h) hStep1 hWf1 hGd1 ?_
  rw [hW1Nil]; dsimp only [applyLog]; rw [evalPromotedOps_call]
  rw [envGetList_map_logVal _ _ _ hBnd1, hCallArgs1]
  refine call_memcpy_self_stack (F := ptsTo skPtr dqSk skBs ∗ F)
    hMemcpy hLen hAb (by omega) (by omega) ?_
  rw [hT0]
  let s1 := updateBytes stack 22752 t0
  have hs1Len : s1.length = 34800 := by
    rw [updateBytes_length (by rw [hT0Len, hLen]; omega), hLen]
  have hs1Ro : (s1.drop 2208).take 16 = cst16_off2110Atom.bytes := by
    rw [updateBytes_slice_disjoint (by rw [hT0Len, hLen]; omega) (Or.inl (by omega)), hRo]
  have hs1T0 : (s1.drop 22752).take 512 = t0 := by
    have hEq := updateBytes_slice_eq (bs := stack) (off := 22752) (patch := t0)
      (by rw [hT0Len, hLen]; omega)
    rwa [hT0Len] at hEq
  have hs1Pres : ∀ i, ¬(22752 ≤ i ∧ i < 23264) → s1[i]? = stack[i]? := fun i hi =>
    updateBytes_getElem?_outside (by rw [hT0Len, hLen]; omega) (by rw [hT0Len]; omega)
  rw [show ([Val.int .w64 (ab 0 + BitVec.ofNat 64 22752)].reverse ++ se1.map (LogVal.eval bases)) =
        (.ptr 0 0 22752 :: se1).map (LogVal.eval bases) from rfl]
  rw [show (blk.ops.drop 11).map PromotedOp.orig = (blk.ops.drop 11).map PromotedOp.orig ++ []
      from (List.append_nil _).symm]
  refine arm64WpFuncM_of_stepLogOpsFast (rd0 := rdRo2110) (skBs := skBs)
    (ops := blk.ops.drop 11) (senv := .ptr 0 0 22752 :: se1)
    hs1Len hSkLen (rdRo2110_sound hs1Ro) hStep2 hWf2 hGd2 ?_
  have hTerm : blk.term = .br 83 [34, 32, 60, 45, 58, 57, 40, 39, 56, 55, 37] := rfl
  dsimp only [evalPromotedOps, evalPromotedTerm]
  rw [hTerm]; dsimp only
  rw [arm64WpFuncM_ret, envGetList_map_logVal _ _ _ hBnd2, hBrArgs2]
  have hs2Len : (applyLog s1 bases wl2).length = 34800 := by
    rw [applyLog_length (by rw [hs1Len]; exact hWf2), hs1Len]
  have hs2Pres : ∀ i, ¬(4288 ≤ i ∧ i < 4800) → (applyLog s1 bases wl2)[i]? = s1[i]? :=
    fun i hi => applyLog_preserved_ranges (by rw [hs1Len]; exact hWf2) hIn2
      (fun r hr => by rcases List.mem_singleton.mp hr with rfl; exact hi)
  refine b83_loop_aux hSkLen 16 ⟨by omega, by omega⟩ _ regs hs2Len rfl ?_
  intro stackOut hOutLen hOutPoly hOutPres
  have hAllPres : ∀ i, ¬(4288 ≤ i ∧ i < 4800) → ¬(22752 ≤ i ∧ i < 23264) → stackOut[i]? = stack[i]? :=
    fun i h1 h2 => (hOutPres i h1).trans ((hs2Pres i h1).trans (hs1Pres i h2))
  have hOutT0 : (stackOut.drop 22752).take 512 = t0 := by
    rw [slice_eq_of_getElem?_eq (ys := s1) (fun i hi => (hOutPres i (by omega)).trans (hs2Pres i (by omega))),
        hs1T0]
  exact hCont stackOut hOutLen hOutT0 hOutPoly hAllPres

private theorem b84_to_b86_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp} {skPtr : BitVec 64} {dqSk : Dfrac}
    {skBs stack t1 : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hMemcpy : ∀ dstBs srcBs : List (BitVec 8),
      envCtx.calls 2 1 (memcpyFullV4Spec 1 .full dstBs srcBs))
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hLen : stack.length = 34800) (hSkLen : skBs.length = 3168) (hT1Len : t1.length = 512)
    (hT1 : (stack.drop 4288).take 512 = t1)
    (hRo : (stack.drop 2208).take 16 = cst16_off2110Atom.bytes)
    (hCont : ∀ stackOut : List (BitVec 8),
      stackOut.length = 34800 →
      (stackOut.drop 23264).take 512 = t1 →
      (stackOut.drop 4288).take 512 =
        poly16ToBytes ((byteDecodeMod 12 ((skBs.drop 2304).take 384)).map (BitVec.ofNat 16 ·)) →
      (∀ i, ¬(4288 ≤ i ∧ i < 4800) → ¬(23264 ≤ i ∧ i < 23776) → stackOut[i]? = stack[i]?) →
      (ptsTo (ab 0) .full stackOut ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost 86
          (b86LogArgs.map (LogVal.eval (fun i => if i == 0 then ab 0 else skPtr))) regs) :
    (ptsTo (ab 0) .full stack ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
        (keptAllocaPlan 34800) post tailPost 84
        (b84LogArgs.map (LogVal.eval (fun i => if i == 0 then ab 0 else skPtr))) regs := by
  have hBlk : mlkemV5KyberDec_l1.blocks[84]? = some (mlkemV5KyberDec_l1.blocks[84]'(by decide)) := rfl
  let blk := mlkemV5KyberDec_l1.blocks[84]'(by decide)
  let bases : Nat → BitVec 64 := fun i => if i == 0 then ab 0 else skPtr
  have hSplit : blk.ops = blk.ops.take 14 ++ Op.call 2 1 [3, 6, 4] :: blk.ops.drop 15 :=
    list_split_at blk.ops 14 _ rfl
  refine enter_kdec_block hBlk ?_
  rw [(List.map_reverse (f := LogVal.eval bases) (l := b84LogArgs)).symm, hSplit,
      List.map_append, List.map_cons]
  obtain ⟨se1, wl1, gd1, se2, wl2, gd2, hStep1, hWf1, hGd1, _, hStep2, hWf2, hGd2, hIn2, hExt⟩ :=
    checkStep2_sound
      (rd1 := fun _ _ => none) (rd2 := rdRo2110) (skBs := skBs)
      (ops1 := blk.ops.take 14) (ops2 := blk.ops.drop 15)
      (senv0 := b84LogArgs.reverse) (ret1 := fun se => .ptr 0 0 23264 :: se)
      (rs1 := []) (rs2 := [(4288, 4800)])
      (ext := fun se1 wl1 se2 _ =>
        if wl1.isEmpty then
          (extractIdxArgs [3, 6, 4] se1).bind fun a1 =>
            (extractIdxArgs [34, 63, 62, 45, 61, 60, 39, 40, 32, 37] se2).map fun a2 => (a1, a2)
        else none)
      (ans := ([.ptr 0 0 23264, .ptr 0 0 4288, .u64Const 512],
               [.u64Const 0, .ptr 1 0 2304, .ptr 0 0 28760, .ptr 0 0 4288, .ptr 0 0 28496,
                .ptr 0 0 34864, .val (.v128 deserQVec), .val (.v128 deserMaskVec),
                .ptr 1 0 2688, .val (.v128 deserTblVec)])) rfl
  have hW1Nil : wl1 = [] := by
    split at hExt
    · exact List.isEmpty_iff.mp ‹_›
    · cases hExt
  rw [hW1Nil] at hExt
  simp only [List.isEmpty_nil, ↓reduceIte, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Prod.mk.injEq] at hExt
  rcases hExt with ⟨_, hIdx1, _, hIdx2, rfl, rfl⟩
  rcases extractIdxArgs_sound hIdx1 with ⟨hBnd1, hCallArgs1⟩
  rcases extractIdxArgs_sound hIdx2 with ⟨hBnd2, hBrArgs2⟩
  refine arm64WpFuncM_of_stepLogOpsFast (rd0 := fun _ _ => none) (skBs := skBs)
    (ops := blk.ops.take 14) (senv := b84LogArgs.reverse)
    hLen hSkLen (fun _ _ _ h => by cases h) hStep1 hWf1 hGd1 ?_
  rw [hW1Nil]; dsimp only [applyLog]; rw [evalPromotedOps_call]
  rw [envGetList_map_logVal _ _ _ hBnd1, hCallArgs1]
  refine call_memcpy_self_stack (F := ptsTo skPtr dqSk skBs ∗ F)
    hMemcpy hLen hAb (by omega) (by omega) ?_
  rw [hT1]
  let s1 := updateBytes stack 23264 t1
  have hs1Len : s1.length = 34800 := by
    rw [updateBytes_length (by rw [hT1Len, hLen]; omega), hLen]
  have hs1Ro : (s1.drop 2208).take 16 = cst16_off2110Atom.bytes := by
    rw [updateBytes_slice_disjoint (by rw [hT1Len, hLen]; omega) (Or.inl (by omega)), hRo]
  have hs1T1 : (s1.drop 23264).take 512 = t1 := by
    have hEq := updateBytes_slice_eq (bs := stack) (off := 23264) (patch := t1)
      (by rw [hT1Len, hLen]; omega)
    rwa [hT1Len] at hEq
  have hs1Pres : ∀ i, ¬(23264 ≤ i ∧ i < 23776) → s1[i]? = stack[i]? := fun i hi =>
    updateBytes_getElem?_outside (by rw [hT1Len, hLen]; omega) (by rw [hT1Len]; omega)
  rw [show ([Val.int .w64 (ab 0 + BitVec.ofNat 64 23264)].reverse ++ se1.map (LogVal.eval bases)) =
        (.ptr 0 0 23264 :: se1).map (LogVal.eval bases) from rfl]
  rw [show (blk.ops.drop 15).map PromotedOp.orig = (blk.ops.drop 15).map PromotedOp.orig ++ []
      from (List.append_nil _).symm]
  refine arm64WpFuncM_of_stepLogOpsFast (rd0 := rdRo2110) (skBs := skBs)
    (ops := blk.ops.drop 15) (senv := .ptr 0 0 23264 :: se1)
    hs1Len hSkLen (rdRo2110_sound hs1Ro) hStep2 hWf2 hGd2 ?_
  have hTerm : blk.term = .br 85 [34, 63, 62, 45, 61, 60, 39, 40, 32, 37] := rfl
  dsimp only [evalPromotedOps, evalPromotedTerm]
  rw [hTerm]; dsimp only
  rw [arm64WpFuncM_ret, envGetList_map_logVal _ _ _ hBnd2, hBrArgs2]
  have hs2Len : (applyLog s1 bases wl2).length = 34800 := by
    rw [applyLog_length (by rw [hs1Len]; exact hWf2), hs1Len]
  have hs2Pres : ∀ i, ¬(4288 ≤ i ∧ i < 4800) → (applyLog s1 bases wl2)[i]? = s1[i]? :=
    fun i hi => applyLog_preserved_ranges (by rw [hs1Len]; exact hWf2) hIn2
      (fun r hr => by rcases List.mem_singleton.mp hr with rfl; exact hi)
  refine b85_loop_aux hSkLen 16 ⟨by omega, by omega⟩ _ regs hs2Len rfl ?_
  intro stackOut hOutLen hOutPoly hOutPres
  have hAllPres : ∀ i, ¬(4288 ≤ i ∧ i < 4800) → ¬(23264 ≤ i ∧ i < 23776) → stackOut[i]? = stack[i]? :=
    fun i h1 h2 => (hOutPres i h1).trans ((hs2Pres i h1).trans (hs1Pres i h2))
  have hOutT1 : (stackOut.drop 23264).take 512 = t1 := by
    rw [slice_eq_of_getElem?_eq (ys := s1) (fun i hi => (hOutPres i (by omega)).trans (hs2Pres i (by omega))),
        hs1T1]
  exact hCont stackOut hOutLen hOutT1 hOutPoly hAllPres

private theorem b86_to_b88_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp} {skPtr : BitVec 64} {dqSk : Dfrac}
    {skBs stack t2 : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hMemcpy : ∀ dstBs srcBs : List (BitVec 8),
      envCtx.calls 2 1 (memcpyFullV4Spec 1 .full dstBs srcBs))
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hLen : stack.length = 34800) (hSkLen : skBs.length = 3168) (hT2Len : t2.length = 512)
    (hT2 : (stack.drop 4288).take 512 = t2)
    (hRo : (stack.drop 2208).take 16 = cst16_off2110Atom.bytes)
    (hCont : ∀ stackOut : List (BitVec 8),
      stackOut.length = 34800 →
      (stackOut.drop 23776).take 512 = t2 →
      (stackOut.drop 4288).take 512 =
        poly16ToBytes ((byteDecodeMod 12 ((skBs.drop 2688).take 384)).map (BitVec.ofNat 16 ·)) →
      (∀ i, ¬(4288 ≤ i ∧ i < 4800) → ¬(23776 ≤ i ∧ i < 24288) → stackOut[i]? = stack[i]?) →
      (ptsTo (ab 0) .full stackOut ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost 88 (kyberDecB88Args (ab 0)) regs) :
    (ptsTo (ab 0) .full stack ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
        (keptAllocaPlan 34800) post tailPost 86
        (b86LogArgs.map (LogVal.eval (fun i => if i == 0 then ab 0 else skPtr))) regs := by
  have hBlk : mlkemV5KyberDec_l1.blocks[86]? = some (mlkemV5KyberDec_l1.blocks[86]'(by decide)) := rfl
  let blk := mlkemV5KyberDec_l1.blocks[86]'(by decide)
  let bases : Nat → BitVec 64 := fun i => if i == 0 then ab 0 else skPtr
  have hSplit : blk.ops = blk.ops.take 14 ++ Op.call 2 1 [3, 6, 4] :: blk.ops.drop 15 :=
    list_split_at blk.ops 14 _ rfl
  refine enter_kdec_block hBlk ?_
  rw [(List.map_reverse (f := LogVal.eval bases) (l := b86LogArgs)).symm, hSplit,
      List.map_append, List.map_cons]
  obtain ⟨se1, wl1, gd1, se2, wl2, gd2, hStep1, hWf1, hGd1, _, hStep2, hWf2, hGd2, hIn2, hExt⟩ :=
    checkStep2_sound
      (rd1 := fun _ _ => none) (rd2 := rdRo2110) (skBs := skBs)
      (ops1 := blk.ops.take 14) (ops2 := blk.ops.drop 15)
      (senv0 := b86LogArgs.reverse) (ret1 := fun se => .ptr 0 0 23776 :: se)
      (rs1 := []) (rs2 := [(4288, 4800)])
      (ext := fun se1 wl1 se2 _ =>
        if wl1.isEmpty then
          (extractIdxArgs [3, 6, 4] se1).bind fun a1 =>
            (extractIdxArgs [32, 43, 60, 59, 58, 37, 38, 57, 35] se2).map fun a2 => (a1, a2)
        else none)
      (ans := ([.ptr 0 0 23776, .ptr 0 0 4288, .u64Const 512],
               [.u64Const 0, .ptr 0 0 4288, .ptr 0 0 28760, .ptr 0 0 28496, .ptr 0 0 34864,
                .val (.v128 deserQVec), .val (.v128 deserMaskVec),
                .ptr 1 0 2688, .val (.v128 deserTblVec)])) rfl
  have hW1Nil : wl1 = [] := by
    split at hExt
    · exact List.isEmpty_iff.mp ‹_›
    · cases hExt
  rw [hW1Nil] at hExt
  simp only [List.isEmpty_nil, ↓reduceIte, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Prod.mk.injEq] at hExt
  rcases hExt with ⟨_, hIdx1, _, hIdx2, rfl, rfl⟩
  rcases extractIdxArgs_sound hIdx1 with ⟨hBnd1, hCallArgs1⟩
  rcases extractIdxArgs_sound hIdx2 with ⟨hBnd2, hBrArgs2⟩
  refine arm64WpFuncM_of_stepLogOpsFast (rd0 := fun _ _ => none) (skBs := skBs)
    (ops := blk.ops.take 14) (senv := b86LogArgs.reverse)
    hLen hSkLen (fun _ _ _ h => by cases h) hStep1 hWf1 hGd1 ?_
  rw [hW1Nil]; dsimp only [applyLog]; rw [evalPromotedOps_call]
  rw [envGetList_map_logVal _ _ _ hBnd1, hCallArgs1]
  refine call_memcpy_self_stack (F := ptsTo skPtr dqSk skBs ∗ F)
    hMemcpy hLen hAb (by omega) (by omega) ?_
  rw [hT2]
  let s1 := updateBytes stack 23776 t2
  have hs1Len : s1.length = 34800 := by
    rw [updateBytes_length (by rw [hT2Len, hLen]; omega), hLen]
  have hs1Ro : (s1.drop 2208).take 16 = cst16_off2110Atom.bytes := by
    rw [updateBytes_slice_disjoint (by rw [hT2Len, hLen]; omega) (Or.inl (by omega)), hRo]
  have hs1T2 : (s1.drop 23776).take 512 = t2 := by
    have hEq := updateBytes_slice_eq (bs := stack) (off := 23776) (patch := t2)
      (by rw [hT2Len, hLen]; omega)
    rwa [hT2Len] at hEq
  have hs1Pres : ∀ i, ¬(23776 ≤ i ∧ i < 24288) → s1[i]? = stack[i]? := fun i hi =>
    updateBytes_getElem?_outside (by rw [hT2Len, hLen]; omega) (by rw [hT2Len]; omega)
  rw [show ([Val.int .w64 (ab 0 + BitVec.ofNat 64 23776)].reverse ++ se1.map (LogVal.eval bases)) =
        (.ptr 0 0 23776 :: se1).map (LogVal.eval bases) from rfl]
  rw [show (blk.ops.drop 15).map PromotedOp.orig = (blk.ops.drop 15).map PromotedOp.orig ++ []
      from (List.append_nil _).symm]
  refine arm64WpFuncM_of_stepLogOpsFast (rd0 := rdRo2110) (skBs := skBs)
    (ops := blk.ops.drop 15) (senv := .ptr 0 0 23776 :: se1)
    hs1Len hSkLen (rdRo2110_sound hs1Ro) hStep2 hWf2 hGd2 ?_
  have hTerm : blk.term = .br 87 [32, 43, 60, 59, 58, 37, 38, 57, 35] := rfl
  dsimp only [evalPromotedOps, evalPromotedTerm]
  rw [hTerm]; dsimp only
  rw [arm64WpFuncM_ret, envGetList_map_logVal _ _ _ hBnd2, hBrArgs2]
  have hs2Len : (applyLog s1 bases wl2).length = 34800 := by
    rw [applyLog_length (by rw [hs1Len]; exact hWf2), hs1Len]
  have hs2Pres : ∀ i, ¬(4288 ≤ i ∧ i < 4800) → (applyLog s1 bases wl2)[i]? = s1[i]? :=
    fun i hi => applyLog_preserved_ranges (by rw [hs1Len]; exact hWf2) hIn2
      (fun r hr => by rcases List.mem_singleton.mp hr with rfl; exact hi)
  refine b87_loop_aux hSkLen 16 ⟨by omega, by omega⟩ _ regs hs2Len rfl ?_
  intro stackOut hOutLen hOutPoly hOutPres
  have hAllPres : ∀ i, ¬(4288 ≤ i ∧ i < 4800) → ¬(23776 ≤ i ∧ i < 24288) → stackOut[i]? = stack[i]? :=
    fun i h1 h2 => (hOutPres i h1).trans ((hs2Pres i h1).trans (hs1Pres i h2))
  have hOutT2 : (stackOut.drop 23776).take 512 = t2 := by
    rw [slice_eq_of_getElem?_eq (ys := s1) (fun i hi => (hOutPres i (by omega)).trans (hs2Pres i (by omega))),
        hs1T2]
  exact hCont stackOut hOutLen hOutT2 hOutPoly hAllPres

private theorem val_decodeLE_w64_leBytes64 (x : BitVec 64) :
    Val.decodeLE .w64 (leBytes64 x) = .int .w64 x := by
  have hD := val_decodeLE_w64_slice (leBytes64 x) 0
  simp only [List.drop_zero,
    List.take_of_length_le (show (leBytes64 x).length ≤ 8 by rw [AtomSep.Pure.leBytes64_length])] at hD
  rw [hD, AtomSep.Pure.word64OfBytesLE_leBytes64]

private def rdB77 (m' : List (BitVec 8)) (off : Nat) (w : MemW) : Option LogVal :=
  match w with
  | .w64 => if Nat.beq off 2128 then some (.ptr 1 0 3104) else none
  | .w8 =>
      if Nat.ble 28496 off && Nat.blt off 28528 then
        some (.val (.int .w8 (m'.getD (off - 28496) 0#8)))
      else none
  | _ => none

private theorem rdB77_sound {ab0 skPtr : BitVec 64} {stack m' : List (BitVec 8)}
    (hMLen : m'.length = 32)
    (hHpkPtr : (stack.drop 2128).take 8 = leBytes64 (skPtr + 3104#64))
    (hMPrime : (stack.drop 28496).take 32 = m') :
    ∀ off w lv, rdB77 m' off w = some lv →
      off + w.bytes ≤ 34800 ∧
      lv.eval (fun i => if i == 0 then ab0 else skPtr) =
        Val.decodeLE w ((stack.drop off).take w.bytes) := by
  intro off w lv h
  unfold rdB77 at h
  cases w <;> dsimp only at h
  · split at h
    · rename_i hIn
      cases h
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hIn
      refine ⟨by dsimp only [MemW.bytes]; omega, ?_⟩
      have hSub : (stack.drop off).take 1 = [m'.getD (off - 28496) 0#8] := by
        have hS := slice_sub_eq (bs := stack) (a := 28496) (b := off - 28496)
          (l1 := 32) (l2 := 1) (by omega)
        rw [show 28496 + (off - 28496) = off by omega] at hS
        rw [← hS, hMPrime]
        have hLt : off - 28496 < m'.length := by omega
        rw [List.drop_eq_getElem_cons hLt, List.take_succ_cons, List.take_zero]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLt, Option.getD_some]
      rw [show MemW.w8.bytes = 1 from rfl, hSub]
      simp [LogVal.eval, Val.decodeLE]
    · cases h
  · cases h
  · cases h
  · split at h
    · rename_i hEq
      cases h
      have hOff : off = 2128 := Nat.beq_eq.mp hEq
      subst hOff
      refine ⟨by decide, ?_⟩
      rw [show MemW.w64.bytes = 8 from rfl, hHpkPtr, val_decodeLE_w64_leBytes64]; rfl
    · cases h
  · cases h

private def rdGOut (gOut : List (BitVec 8)) (off : Nat) (w : MemW) : Option LogVal :=
  match w with
  | .w128 =>
      if Nat.beq off 4288 then some (.val (.v128 (word128OfBytesLE gOut 0)))
      else if Nat.beq off 4304 then some (.val (.v128 (word128OfBytesLE gOut 16)))
      else if Nat.beq off 4320 then some (.val (.v128 (word128OfBytesLE gOut 32)))
      else if Nat.beq off 4336 then some (.val (.v128 (word128OfBytesLE gOut 48)))
      else none
  | _ => none

private theorem rdGOut_sound {ab0 skPtr : BitVec 64} {stack gOut : List (BitVec 8)}
    (hGOut : (stack.drop 4288).take 64 = gOut) :
    ∀ off w lv, rdGOut gOut off w = some lv →
      off + w.bytes ≤ 34800 ∧
      lv.eval (fun i => if i == 0 then ab0 else skPtr) =
        Val.decodeLE w ((stack.drop off).take w.bytes) := by
  have hChunk : ∀ k, k + 16 ≤ 64 →
      Val.v128 (word128OfBytesLE gOut k) =
        Val.decodeLE .w128 ((stack.drop (4288 + k)).take 16) := by
    intro k hk
    have hSub : (stack.drop (4288 + k)).take 16 = (gOut.drop k).take 16 := by
      rw [← hGOut, slice_sub_eq hk]
    rw [hSub, val_decodeLE_w128_slice]
  intro off w lv h
  unfold rdGOut at h
  cases w <;> dsimp only at h
  · cases h
  · cases h
  · cases h
  · cases h
  · split at h
    · rename_i hEq; cases h; have hOff : off = 4288 := Nat.beq_eq.mp hEq; subst hOff
      exact ⟨by decide, hChunk 0 (by omega)⟩
    · split at h
      · rename_i hEq; cases h; have hOff : off = 4304 := Nat.beq_eq.mp hEq; subst hOff
        exact ⟨by decide, hChunk 16 (by omega)⟩
      · split at h
        · rename_i hEq; cases h; have hOff : off = 4320 := Nat.beq_eq.mp hEq; subst hOff
          exact ⟨by decide, hChunk 32 (by omega)⟩
        · split at h
          · rename_i hEq; cases h; have hOff : off = 4336 := Nat.beq_eq.mp hEq; subst hOff
            exact ⟨by decide, hChunk 48 (by omega)⟩
          · cases h

private def rdZPtr (off : Nat) (w : MemW) : Option LogVal :=
  match w with
  | .w64 => if Nat.beq off 2160 then some (.ptr 1 0 3136) else none
  | _ => none

private theorem rdZPtr_sound {ab0 skPtr : BitVec 64} {stack : List (BitVec 8)}
    (hZPtr : (stack.drop 2160).take 8 = leBytes64 (skPtr + 3136#64)) :
    ∀ off w lv, rdZPtr off w = some lv →
      off + w.bytes ≤ 34800 ∧
      lv.eval (fun i => if i == 0 then ab0 else skPtr) =
        Val.decodeLE w ((stack.drop off).take w.bytes) := by
  intro off w lv h
  unfold rdZPtr at h
  cases w <;> dsimp only at h
  · cases h
  · cases h
  · cases h
  · split at h
    · rename_i hEq
      cases h
      have hOff : off = 2160 := Nat.beq_eq.mp hEq
      subst hOff
      refine ⟨by decide, ?_⟩
      rw [show MemW.w64.bytes = 8 from rfl, hZPtr, val_decodeLE_w64_leBytes64]; rfl
    · cases h
  · cases h

private def b79LogArgs (ctPtr : BitVec 64) (skBs : List (BitVec 8)) : List LogVal :=
  [.ptr 0 0 2720, .val (.int .w64 ctPtr), .u64Const 1568, .ptr 0 0 4288,
   .ptr 0 0 28760, .ptr 0 0 28496, .ptr 0 0 34864,
   .val (.v128 (word128OfBytesLE skBs 3152)), .ptr 0 0 2688, .ptr 1 0 384]

private def b78LogArgs (ctPtr : BitVec 64) (skBs m' : List (BitVec 8)) : List LogVal :=
  [.ptr 0 0 30576, .ptr 0 0 4288, .ptr 0 0 14560,
   .val (.int .w64 ((m'.getD 20 0#8).zeroExtend 64)),
   .val (.int .w64 ((m'.getD 19 0#8).zeroExtend 64)),
   .ptr 0 0 26400, .ptr 0 0 4288, .ptr 0 0 28760,
   .val (.int .w64 ctPtr), .ptr 0 0 28496, .ptr 0 0 34864,
   .val (.v128 (word128OfBytesLE skBs 3104)),
   .val (.v128 (word128OfBytesLE skBs 3120)),
   .ptr 0 0 14560, .ptr 1 0 384,
   .val (.int .w64 ((m'.getD 18 0#8).zeroExtend 64)),
   .val (.int .w64 ((m'.getD 21 0#8).zeroExtend 64))]

private theorem b79_to_b80_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp} {skPtr ctPtr : BitVec 64} {dqSk dqCt : Dfrac}
    {skBs ctBs stack : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hCalls : KyberDecHashDeserCallsOk envCtx dqCt)
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hCt : ctPtr.toNat + 1568 ≤ 2 ^ 64)
    (hLen : stack.length = 34800) (hSkLen : skBs.length = 3168) (hCtLen : ctBs.length = 1568)
    (hZ0 : (stack.drop 2688).take 16 = (skBs.drop 3136).take 16)
    (hRo : (stack.drop 2208).take 16 = cst16_off2110Atom.bytes)
    (hCont : ∀ stackOut : List (BitVec 8),
      stackOut.length = 34800 →
      (stackOut.drop 2688).take 1600 = (skBs.drop 3136).take 32 ++ ctBs →
      (stackOut.drop 34560).take 32 = shake256List 32 ((skBs.drop 3136).take 32 ++ ctBs) →
      (stackOut.drop 14560).take 8192 = List.replicate 8192 0#8 →
      (stackOut.drop 24288).take 512 = List.replicate 512 0#8 →
      (stackOut.drop 24800).take 32 = List.replicate 32 0#8 →
      (∀ i, ¬(2704 ≤ i ∧ i < 4800) → ¬(14560 ≤ i ∧ i < 24832) → ¬(34560 ≤ i ∧ i < 34592) →
        stackOut[i]? = stack[i]?) →
      (ptsTo (ab 0) .full stackOut ∗ ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost 80
          (b80LogArgs.map (LogVal.eval (fun i => if i == 0 then ab 0 else skPtr))) regs) :
    (ptsTo (ab 0) .full stack ∗ ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
        (keptAllocaPlan 34800) post tailPost 79
        ((b79LogArgs ctPtr skBs).map (LogVal.eval (fun i => if i == 0 then ab 0 else skPtr))) regs := by
  have hBlk : mlkemV5KyberDec_l1.blocks[79]? = some (mlkemV5KyberDec_l1.blocks[79]'(by decide)) := rfl
  let blk := mlkemV5KyberDec_l1.blocks[79]'(by decide)
  let bases : Nat → BitVec 64 := fun i => if i == 0 then ab 0 else skPtr
  have hSp1 : blk.ops = blk.ops.take 2 ++ Op.call 2 1 [10, 9, 8] :: blk.ops.drop 3 :=
    list_split_at blk.ops 2 _ rfl
  have hSp2 : blk.ops.drop 3 =
      (blk.ops.drop 3).take 31 ++ Op.call 16 3 [17, 15, 11, 13, 9] :: (blk.ops.drop 3).drop 32 :=
    list_split_at (blk.ops.drop 3) 31 _ rfl
  have hSp3 : (blk.ops.drop 3).drop 32 =
      ((blk.ops.drop 3).drop 32).take 14 ++ Op.call 0 1 [4, 6, 2] :: ((blk.ops.drop 3).drop 32).drop 15 :=
    list_split_at ((blk.ops.drop 3).drop 32) 14 _ rfl
  refine enter_kdec_block hBlk ?_
  rw [(List.map_reverse (f := LogVal.eval bases) (l := b79LogArgs ctPtr skBs)).symm,
      hSp1, List.map_append, List.map_cons]
  let ops1 := blk.ops.take 2
  let ops2 := (blk.ops.drop 3).take 31
  let ops3 := ((blk.ops.drop 3).drop 32).take 14
  let ops4 := ((blk.ops.drop 3).drop 32).drop 15
  obtain ⟨se1, wl1, gd1, se2, wl2, gd2, hStep1, hWf1, hGd1, hIn1,
          hStep2, hWf2, hGd2, hIn2, hExt12, hAfter2⟩ :=
    checkStep4_sound
      (rd1 := fun _ _ => none) (rd2 := fun _ _ => none)
      (rd3 := fun _ _ => none) (rd4 := rdRo2110) (skBs := skBs)
      (ops1 := ops1) (ops2 := ops2) (ops3 := ops3) (ops4 := ops4)
      (senv0 := (b79LogArgs ctPtr skBs).reverse)
      (ret1 := fun se => .ptr 0 0 2720 :: se) (ret3 := fun se => .ptr 0 0 14560 :: se)
      (rs1 := [(2704, 2720)]) (rs2 := [(14560, 14592), (34560, 34592)])
      (rs3 := [(24800, 24832)]) (rs4 := [(4288, 4800)])
      (ext12 := fun se1 wl1 se2 wl2 =>
        (findContigWrites 2704 [.w128] wl1).bind fun w1 =>
        (extractIdxArgs [10, 9, 8] se1).bind fun a1 =>
        (findContigWrites 14560 [.w64, .w64, .w64, .w64] wl2).bind fun w2 =>
        (extractIdxArgs [17, 15, 11, 13, 9] se2).map fun a2 => (w1, a1, w2, a2))
      (ext34 := fun se3 wl3 se4 _ =>
        (findContigWrites 24800 [.w128, .w128] wl3).bind fun w3 =>
        (extractIdxArgs [4, 6, 2] se3).bind fun a3 =>
        (extractIdxArgs [31, 27, 88, 87, 59, 86, 85, 40, 36, 29, 82, 39, 34] se4).map fun a4 =>
          (w3, a3, a4))
      (ans12 := ([(.w128, .val (.v128 (word128OfBytesLE skBs 3152)))],
                 [.ptr 0 0 2720, .val (.int .w64 ctPtr), .u64Const 1568],
                 [(.w64, .ptr 0 0 2688), (.w64, .u64Const 1600),
                  (.w64, .ptr 0 0 2688), (.w64, .u64Const 1600)],
                 [.ptr 0 0 14560, .ptr 0 0 34560, .u64Const 32, .ptr 0 0 4288, .u64Const 32]))
      (ans34 := ([(.w128, .val (.v128 0#128)), (.w128, .val (.v128 0#128))],
                 [.ptr 0 0 14560, .u64Const 0, .u64Const 10240],
                 b80LogArgs))
      (fun _ => rfl)
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hExt12
  rcases hExt12 with ⟨_, hFind1, _, hIdx1, _, hFind2, _, hIdx2, rfl, rfl, rfl, rfl⟩
  rcases extractIdxArgs_sound hIdx1 with ⟨hBnd1, hCallArgs1⟩
  rcases extractIdxArgs_sound hIdx2 with ⟨hBnd2, hCallArgs2⟩
  -- Segment 1: [0..2) -> writes z[16..32) at 2704..2720
  refine arm64WpFuncM_of_stepLogOpsFast (F := ptsTo ctPtr dqCt ctBs ∗ F)
    (rd0 := fun _ _ => none) (skBs := skBs)
    (ops := ops1) (senv := (b79LogArgs ctPtr skBs).reverse)
    hLen hSkLen (fun _ _ _ h => by cases h) hStep1 hWf1 hGd1 ?_
  let s1 := applyLog stack bases wl1
  have hs1Len : s1.length = 34800 := by
    rw [applyLog_length (by rw [hLen]; exact hWf1), hLen]
  have hs1Pres : ∀ i, ¬(2704 ≤ i ∧ i < 2720) → s1[i]? = stack[i]? := fun i hi =>
    applyLog_preserved_ranges (by rw [hLen]; exact hWf1) hIn1
      (fun r hr => by rcases List.mem_singleton.mp hr with rfl; exact hi)
  have hs1Z1 : (s1.drop 2704).take 16 = (skBs.drop 3152).take 16 := by
    have hF := applyLog_findContigWrites (base := stack) (bases := bases)
      (pos := 2704) (ws := [.w128]) (by rw [hLen]; exact hWf1) hFind1
    rw [show sumMemWBytes [.w128] = 16 from rfl] at hF
    simp only [List.map, LogVal.eval, Val.encodeLE, Val.as128, List.flatten_cons,
      List.flatten_nil, List.append_nil] at hF
    rw [hF, leBytes128_word128_slice (by omega)]
  -- Call 1: memcpy(ab0 + 2720, ctPtr, 1568)
  rw [evalPromotedOps_call, envGetList_map_logVal _ _ _ hBnd1, hCallArgs1]
  have hReassoc1 :
      (ptsTo (ab 0) .full s1 ∗ ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs ∗ F) ⊢
      (ptsTo (ab 0) .full s1 ∗ ptsTo ctPtr dqCt ctBs ∗ (ptsTo skPtr dqSk skBs ∗ F)) := by sep_perm
  refine Entails.trans hReassoc1 (call_memcpy_ext_stack (F := ptsTo skPtr dqSk skBs ∗ F)
    hCalls.memcpy_ct_ok hs1Len hAb hCt hCtLen (by omega) ?_)
  have hReassoc1b :
      (ptsTo (ab 0) .full (updateBytes s1 2720 ctBs) ∗ ptsTo ctPtr dqCt ctBs ∗
        (ptsTo skPtr dqSk skBs ∗ F)) ⊢
      (ptsTo (ab 0) .full (updateBytes s1 2720 ctBs) ∗ ptsTo skPtr dqSk skBs ∗
        ptsTo ctPtr dqCt ctBs ∗ F) := by sep_perm
  refine Entails.trans hReassoc1b ?_
  let s2 := updateBytes s1 2720 ctBs
  have hs2Len : s2.length = 34800 := by
    rw [updateBytes_length (by rw [hCtLen, hs1Len]; omega), hs1Len]
  have hs2Pres : ∀ i, ¬(2720 ≤ i ∧ i < 4288) → s2[i]? = s1[i]? := fun i hi =>
    updateBytes_getElem?_outside (by rw [hCtLen, hs1Len]; omega) (by rw [hCtLen]; omega)
  have hs2Msg : (s2.drop 2688).take 1600 = (skBs.drop 3136).take 32 ++ ctBs := by
    have hA : (s2.drop 2688).take 16 = (skBs.drop 3136).take 16 := by
      rw [slice_eq_of_getElem?_eq (ys := stack)
            (fun i hi => (hs2Pres i (by omega)).trans (hs1Pres i (by omega))), hZ0]
    have hB : (s2.drop 2704).take 16 = (skBs.drop 3152).take 16 := by
      rw [slice_eq_of_getElem?_eq (ys := s1) (fun i hi => hs2Pres i (by omega)), hs1Z1]
    have hC : (s2.drop 2720).take 1568 = ctBs := by
      have hEq := updateBytes_slice_eq (bs := s1) (off := 2720) (patch := ctBs)
        (by rw [hCtLen, hs1Len]; omega)
      rwa [hCtLen] at hEq
    have hZ : (skBs.drop 3136).take 16 ++ (skBs.drop 3152).take 16 = (skBs.drop 3136).take 32 :=
      slice_append_adjacent (bs := skBs) (a := 3136) (l1 := 16) (l2 := 16)
    have h1 := (slice_append_adjacent (bs := s2) (a := 2688) (l1 := 32) (l2 := 1568)).symm
    have h2 := (slice_append_adjacent (bs := s2) (a := 2688) (l1 := 16) (l2 := 16)).symm
    rw [h1, h2, hA, hB, hC, hZ]
  -- Segment 2: [3..34) -> packs desc136 at 14560..14592, zeroes 34560..34592
  rw [hSp2, List.map_append, List.map_cons]
  rw [show ([Val.int .w64 (ab 0 + BitVec.ofNat 64 2720)].reverse ++ se1.map (LogVal.eval bases)) =
        (.ptr 0 0 2720 :: se1).map (LogVal.eval bases) from rfl]
  refine arm64WpFuncM_of_stepLogOpsFast (F := ptsTo ctPtr dqCt ctBs ∗ F)
    (rd0 := fun _ _ => none) (skBs := skBs)
    (ops := ops2) (senv := .ptr 0 0 2720 :: se1)
    hs2Len hSkLen (fun _ _ _ h => by cases h) hStep2 hWf2 hGd2 ?_
  let s3 := applyLog s2 bases wl2
  have hs3Len : s3.length = 34800 := by
    rw [applyLog_length (by rw [hs2Len]; exact hWf2), hs2Len]
  have hs3Pres : ∀ i, ¬(14560 ≤ i ∧ i < 14592) → ¬(34560 ≤ i ∧ i < 34592) → s3[i]? = s2[i]? :=
    fun i h1 h2 => applyLog_preserved_ranges (by rw [hs2Len]; exact hWf2) hIn2
      (fun r hr => by
        rcases List.mem_cons.mp hr with rfl | hr
        · exact h1
        · rcases List.mem_singleton.mp hr with rfl; exact h2)
  have hs3Msg : (s3.drop 2688).take 1600 = (skBs.drop 3136).take 32 ++ ctBs := by
    rw [slice_eq_of_getElem?_eq (ys := s2) (fun i hi => hs3Pres i (by omega) (by omega)), hs2Msg]
  have hs3Desc : (s3.drop 14560).take 32 =
      keccakSlicePairBytes (ab 0 + 2688#64) 1600 (ab 0 + 2688#64) 1600 := by
    have hF := applyLog_findContigWrites (base := s2) (bases := bases)
      (pos := 14560) (ws := [.w64, .w64, .w64, .w64]) (by rw [hs2Len]; exact hWf2) hFind2
    rw [show sumMemWBytes [.w64, .w64, .w64, .w64] = 32 from rfl] at hF
    dsimp only [List.map, LogVal.eval, Val.encodeLE, Val.as64, List.flatten] at hF
    rw [hF]; simp only [keccakSlicePairBytes, List.append_assoc]; rfl
  -- Call 2: keccak2_136_1f(14560, 34560, 32, 4288, 32)
  rw [evalPromotedOps_call, envGetList_map_logVal _ _ _ hBnd2, hCallArgs2]
  let zct := (skBs.drop 3136).take 32 ++ ctBs
  have hZctLen : zct.length = 1600 := by
    simp only [zct, List.length_append, List.length_take, List.length_drop, hSkLen, hCtLen]; decide
  refine call_keccak136_1f32_stack (F := ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs ∗ F)
    hCalls.keccak1f32_ok hs3Len hAb hZctLen hs3Msg hs3Desc ?_
  intro r2
  obtain ⟨se3, wl3, gd3, se4, wl4, gd4, hStep3, hWf3, hGd3, hIn3,
          hStep4, hWf4, hGd4, hIn4, hExt34⟩ := hAfter2 r2
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hExt34
  rcases hExt34 with ⟨_, hFind3, _, hIdx3, _, hIdx4, rfl, rfl, rfl⟩
  rcases extractIdxArgs_sound hIdx3 with ⟨hBnd3, hCallArgs3⟩
  rcases extractIdxArgs_sound hIdx4 with ⟨hBnd4, hBrArgs4⟩
  let kRej := shake256List 32 zct
  have hkRejLen : kRej.length = 32 := shake256List_length 32 zct
  let s4 := updateBytes (updateBytes s3 34560 kRej) 4288 kRej
  have hs4aLen : (updateBytes s3 34560 kRej).length = 34800 := by
    rw [updateBytes_length (by rw [hkRejLen, hs3Len]; omega), hs3Len]
  have hs4Len : s4.length = 34800 := by
    rw [updateBytes_length (by rw [hkRejLen, hs4aLen]; omega), hs4aLen]
  have hs4Pres : ∀ i, ¬(4288 ≤ i ∧ i < 4320) → ¬(34560 ≤ i ∧ i < 34592) → s4[i]? = s3[i]? :=
    fun i h1 h2 => by
      rw [updateBytes_getElem?_outside (by rw [hkRejLen, hs4aLen]; omega) (by rw [hkRejLen]; omega),
          updateBytes_getElem?_outside (by rw [hkRejLen, hs3Len]; omega) (by rw [hkRejLen]; omega)]
  have hs4KRej : (s4.drop 34560).take 32 = kRej := by
    rw [updateBytes_slice_disjoint (by rw [hkRejLen, hs4aLen]; omega) (Or.inr (by rw [hkRejLen]; omega))]
    have hEq := updateBytes_slice_eq (bs := s3) (off := 34560) (patch := kRej)
      (by rw [hkRejLen, hs3Len]; omega)
    rwa [hkRejLen] at hEq
  -- Segment 3: [35..49) -> zeroes 24800..24832
  rw [hSp3, List.map_append, List.map_cons]
  rw [show ([r2].reverse ++ se2.map (LogVal.eval bases)) =
        (.val r2 :: se2).map (LogVal.eval bases) from rfl]
  refine arm64WpFuncM_of_stepLogOpsFast (F := ptsTo ctPtr dqCt ctBs ∗ F)
    (rd0 := fun _ _ => none) (skBs := skBs)
    (ops := ops3) (senv := .val r2 :: se2)
    hs4Len hSkLen (fun _ _ _ h => by cases h) hStep3 hWf3 hGd3 ?_
  let s5 := applyLog s4 bases wl3
  have hs5Len : s5.length = 34800 := by
    rw [applyLog_length (by rw [hs4Len]; exact hWf3), hs4Len]
  have hs5Pres : ∀ i, ¬(24800 ≤ i ∧ i < 24832) → s5[i]? = s4[i]? := fun i hi =>
    applyLog_preserved_ranges (by rw [hs4Len]; exact hWf3) hIn3
      (fun r hr => by rcases List.mem_singleton.mp hr with rfl; exact hi)
  have hs5ZeroTail : (s5.drop 24800).take 32 = List.replicate 32 0#8 := by
    have hF := applyLog_findContigWrites (base := s4) (bases := bases)
      (pos := 24800) (ws := [.w128, .w128]) (by rw [hs4Len]; exact hWf3) hFind3
    rw [show sumMemWBytes [.w128, .w128] = 32 from rfl] at hF
    dsimp only [List.map, LogVal.eval, Val.encodeLE, Val.as128, List.flatten] at hF
    rw [hF]; decide
  -- Call 3: memset(ab0 + 14560, 0, 10240)
  rw [evalPromotedOps_call, envGetList_map_logVal _ _ _ hBnd3, hCallArgs3]
  refine call_memset_stack (F := ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs ∗ F)
    hCalls.memset_ok hs5Len hAb (by omega) ?_
  let s6 := updateBytes s5 14560 (List.replicate 10240 0#8)
  have hs6Len : s6.length = 34800 := by
    rw [updateBytes_length (by rw [List.length_replicate, hs5Len]; omega), hs5Len]
  have hs6Pres : ∀ i, ¬(14560 ≤ i ∧ i < 24800) → s6[i]? = s5[i]? := fun i hi =>
    updateBytes_getElem?_outside (by rw [List.length_replicate, hs5Len]; omega)
      (by rw [List.length_replicate]; omega)
  have hs6Zero10240 : (s6.drop 14560).take 10240 = List.replicate 10240 0#8 := by
    have hEq := updateBytes_slice_eq (bs := s5) (off := 14560) (patch := List.replicate 10240 0#8)
      (by rw [List.length_replicate, hs5Len]; omega)
    rwa [List.length_replicate] at hEq
  have hs6Ro : (s6.drop 2208).take 16 = cst16_off2110Atom.bytes := by
    rw [slice_eq_of_getElem?_eq (ys := stack) (fun i hi =>
      (hs6Pres i (by omega)).trans ((hs5Pres i (by omega)).trans ((hs4Pres i (by omega) (by omega)).trans
        ((hs3Pres i (by omega) (by omega)).trans ((hs2Pres i (by omega)).trans (hs1Pres i (by omega))))))),
      hRo]
  -- Segment 4: [50..118) -> reads ro2110, zeroes [4368..4800), branches to b80
  rw [show ([Val.int .w64 (ab 0 + BitVec.ofNat 64 14560)].reverse ++ se3.map (LogVal.eval bases)) =
        (.ptr 0 0 14560 :: se3).map (LogVal.eval bases) from rfl]
  rw [show ops4.map PromotedOp.orig = ops4.map PromotedOp.orig ++ [] from (List.append_nil _).symm]
  refine arm64WpFuncM_of_stepLogOpsFast (F := ptsTo ctPtr dqCt ctBs ∗ F)
    (rd0 := rdRo2110) (skBs := skBs)
    (ops := ops4) (senv := .ptr 0 0 14560 :: se3)
    hs6Len hSkLen (rdRo2110_sound hs6Ro) hStep4 hWf4 hGd4 ?_
  let s7 := applyLog s6 bases wl4
  have hs7Len : s7.length = 34800 := by
    rw [applyLog_length (by rw [hs6Len]; exact hWf4), hs6Len]
  have hs7Pres : ∀ i, ¬(4288 ≤ i ∧ i < 4800) → s7[i]? = s6[i]? := fun i hi =>
    applyLog_preserved_ranges (by rw [hs6Len]; exact hWf4) hIn4
      (fun r hr => by rcases List.mem_singleton.mp hr with rfl; exact hi)
  have hTerm : blk.term = .br 80 [31, 27, 88, 87, 59, 86, 85, 40, 36, 29, 82, 39, 34] := rfl
  dsimp only [evalPromotedOps, evalPromotedTerm]
  rw [hTerm]; dsimp only
  rw [arm64WpFuncM_ret, envGetList_map_logVal _ _ _ hBnd4, hBrArgs4]
  have hs7Msg : (s7.drop 2688).take 1600 = zct := by
    rw [slice_eq_of_getElem?_eq (ys := s3) (fun i hi =>
      (hs7Pres i (by omega)).trans ((hs6Pres i (by omega)).trans
        ((hs5Pres i (by omega)).trans (hs4Pres i (by omega) (by omega))))), hs3Msg]
  have hs7KRej : (s7.drop 34560).take 32 = kRej := by
    rw [slice_eq_of_getElem?_eq (ys := s4) (fun i hi =>
      (hs7Pres i (by omega)).trans ((hs6Pres i (by omega)).trans (hs5Pres i (by omega)))), hs4KRej]
  have hs7AT : (s7.drop 14560).take 8192 = List.replicate 8192 0#8 := by
    rw [slice_eq_of_getElem?_eq (ys := s6) (fun i hi => hs7Pres i (by omega))]
    exact slice_replicate_sub (a := 14560) (off := 0) (len := 8192) hs6Zero10240 (by omega)
  have hs7T3Z : (s7.drop 24288).take 512 = List.replicate 512 0#8 := by
    rw [slice_eq_of_getElem?_eq (ys := s6) (fun i hi => hs7Pres i (by omega))]
    exact slice_replicate_sub (a := 14560) (off := 9728) (len := 512) hs6Zero10240 (by omega)
  have hs7Tail : (s7.drop 24800).take 32 = List.replicate 32 0#8 := by
    rw [slice_eq_of_getElem?_eq (ys := s5) (fun i hi =>
      (hs7Pres i (by omega)).trans (hs6Pres i (by omega))), hs5ZeroTail]
  have hs7AllPres : ∀ i, ¬(2704 ≤ i ∧ i < 4800) → ¬(14560 ≤ i ∧ i < 24832) →
      ¬(34560 ≤ i ∧ i < 34592) → s7[i]? = stack[i]? := fun i h1 h2 h3 =>
    (hs7Pres i (by omega)).trans ((hs6Pres i (by omega)).trans ((hs5Pres i (by omega)).trans
      ((hs4Pres i (by omega) h3).trans ((hs3Pres i (by omega) h3).trans
        ((hs2Pres i (by omega)).trans (hs1Pres i (by omega)))))))
  exact hCont s7 hs7Len hs7Msg hs7KRej hs7AT hs7T3Z hs7Tail hs7AllPres

private theorem flatten_map_singleton {α β : Type} (f : α → β) (l : List α) :
    (l.map fun x => [f x]).flatten = l.map f := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.flatten_cons, List.cons_append, List.nil_append, ih]

private theorem b78_to_b79_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp} {skPtr ctPtr : BitVec 64} {dqSk : Dfrac}
    {skBs m' stack : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hMemset : ∀ dstBs : List (BitVec 8),
      envCtx.calls 0 1 (kyberDecHashMemsetFullV4Spec 1 dstBs))
    (hKeccak72 : ∀ (p : BitVec 64) (m old0 old1 : List (BitVec 8)),
      envCtx.calls 15 1 (kyberDecKeccak72_06SingleFullV4Spec 1 .full .full p m old0 old1))
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hLen : stack.length = 34800) (hSkLen : skBs.length = 3168) (hMLen : m'.length = 32)
    (hHpkPtr : (stack.drop 2128).take 8 = leBytes64 (skPtr + 3104#64))
    (hZPtr : (stack.drop 2160).take 8 = leBytes64 (skPtr + 3136#64))
    (hMPrime : (stack.drop 28496).take 32 = m')
    (hSpill0 : (stack.drop 0).take 80 =
      ([1, 0, 3, 2, 4, 5, 7, 6, 8, 9, 11, 10, 12, 13, 14, 15, 17, 16, 18, 19].map
        (fun j => leBytes32 ((m'.getD j 0#8).zeroExtend 32))).flatten)
    (hM0 : (stack.drop 2560).take 18 =
      ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17].map
        (fun j => m'.getD j 0#8)))
    (hCont : ∀ stackOut : List (BitVec 8),
      stackOut.length = 34800 →
      (stackOut.drop 0).take 128 = kyberDecMSpillBytes m' →
      (stackOut.drop 2560).take 64 = m' ++ (skBs.drop 3104).take 32 →
      (stackOut.drop 2624).take 64 = sha3_512List (m' ++ (skBs.drop 3104).take 32) →
      (stackOut.drop 2688).take 16 = (skBs.drop 3136).take 16 →
      (∀ i, ¬(80 ≤ i ∧ i < 128) → ¬(2578 ≤ i ∧ i < 2704) → ¬(4288 ≤ i ∧ i < 4352) →
            ¬(14560 ≤ i ∧ i < 16160) → ¬(30576 ≤ i ∧ i < 30608) → stackOut[i]? = stack[i]?) →
      (ptsTo (ab 0) .full stackOut ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost 79
          ((b79LogArgs ctPtr skBs).map (LogVal.eval (fun i => if i == 0 then ab 0 else skPtr))) regs) :
    (ptsTo (ab 0) .full stack ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
        (keptAllocaPlan 34800) post tailPost 78
        ((b78LogArgs ctPtr skBs m').map (LogVal.eval (fun i => if i == 0 then ab 0 else skPtr))) regs := by
  have hBlk : mlkemV5KyberDec_l1.blocks[78]? = some (mlkemV5KyberDec_l1.blocks[78]'(by decide)) := rfl
  let blk := mlkemV5KyberDec_l1.blocks[78]'(by decide)
  let bases : Nat → BitVec 64 := fun i => if i == 0 then ab 0 else skPtr
  have hSp1 : blk.ops = blk.ops.take 147 ++ Op.call 15 1 [127, 126, 125] :: blk.ops.drop 148 :=
    list_split_at blk.ops 147 _ rfl
  have hSp2 : blk.ops.drop 148 =
      (blk.ops.drop 148).take 24 ++ Op.call 0 1 [14, 8, 6] :: (blk.ops.drop 148).drop 25 :=
    list_split_at (blk.ops.drop 148) 24 _ rfl
  refine enter_kdec_block hBlk ?_
  rw [(List.map_reverse (f := LogVal.eval bases) (l := b78LogArgs ctPtr skBs m')).symm,
      hSp1, List.map_append, List.map_cons]
  let mhpk := m' ++ (skBs.drop 3104).take 32
  let gOut := sha3_512List mhpk
  let ops1 := blk.ops.take 147
  let ops2 := (blk.ops.drop 148).take 24
  let ops3 := (blk.ops.drop 148).drop 25
  have hCheck78 : ∀ r1 : Val,
      checkStep3
        (rdB77 m') (rdGOut gOut) rdZPtr skBs ops1 ops2 ops3
        (b78LogArgs ctPtr skBs m').reverse (fun se => .ptr 0 0 14592 :: se)
        [(80, 128), (2578, 2624), (4288, 4352), (30576, 30608)] [(2624, 2688)] [(2688, 2704)]
        (fun se wl =>
          (findContigWrites 80 (List.replicate 12 .w32) wl).bind fun w0 =>
          (findContigWrites 2578 (List.replicate 14 .w8) wl).bind fun w1 =>
          (findContigWrites 2592 [.w128, .w128] wl).bind fun w2 =>
          (findContigWrites 30576 [.w64, .w64, .w64, .w64] wl).bind fun w3 =>
          (extractIdxArgs [127, 126, 125] se).map fun a => (w0, w1, w2, w3, a))
        (fun se2 wl2 se3 wl3 =>
          (findContigWrites 2624 [.w128, .w128, .w128, .w128] wl2).bind fun w2 =>
          (extractIdxArgs [14, 8, 6] se2).bind fun a2 =>
          (findContigWrites 2688 [.w128] wl3).bind fun w3 =>
          (extractIdxArgs [7, 9, 5, 157, 156, 154, 153, 1, 11, 149] se3).map fun a3 => (w2, a2, w3, a3))
        r1 =
      some
        ((([21, 20, 22, 23, 25, 24, 29, 26, 27, 31, 30, 28].map fun j =>
            (.w32, .val (.int .w32 (((m'.getD j 0#8).zeroExtend 64).truncate 32)))),
          ([18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31].map fun j =>
            (.w8, .val (.int .w8 (((m'.getD j 0#8).zeroExtend 64).truncate 8)))),
          [(.w128, .val (.v128 (word128OfBytesLE skBs 3104))),
           (.w128, .val (.v128 (word128OfBytesLE skBs 3120)))],
          [(.w64, .ptr 0 0 2560), (.w64, .u64Const 64),
           (.w64, .ptr 0 0 2560), (.w64, .u64Const 64)],
          [.ptr 0 0 30576, .ptr 0 0 4288, .ptr 0 0 14560]),
         ([(.w128, .val (.v128 (word128OfBytesLE gOut 0))),
           (.w128, .val (.v128 (word128OfBytesLE gOut 16))),
           (.w128, .val (.v128 (word128OfBytesLE gOut 32))),
           (.w128, .val (.v128 (word128OfBytesLE gOut 48)))],
          [.ptr 0 0 14592, .u64Const 0, .u64Const 1568],
          [(.w128, .val (.v128 (word128OfBytesLE skBs 3136)))],
          b79LogArgs ctPtr skBs)) := fun _ => rfl
  obtain ⟨se1, wl1, gd1, hStep1, hWf1, hGd1, hIn1, hExt1, hAfter1⟩ := checkStep3_sound hCheck78
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hExt1
  rcases hExt1 with ⟨_, hF1a, _, hF1b, _, hF1c, _, hF1d, _, hIdx1, rfl, rfl, rfl, rfl, rfl⟩
  rcases extractIdxArgs_sound hIdx1 with ⟨hBnd1, hCallArgs1⟩
  -- Segment 1: [0..147)
  refine arm64WpFuncM_of_stepLogOpsFast (rd0 := rdB77 m') (skBs := skBs)
    (ops := ops1) (senv := (b78LogArgs ctPtr skBs m').reverse)
    hLen hSkLen (rdB77_sound hMLen hHpkPtr hMPrime) hStep1 hWf1 hGd1 ?_
  let s1 := applyLog stack bases wl1
  have hs1Len : s1.length = 34800 := by
    rw [applyLog_length (by rw [hLen]; exact hWf1), hLen]
  have hs1Pres : ∀ i, ¬(80 ≤ i ∧ i < 128) → ¬(2578 ≤ i ∧ i < 2624) →
      ¬(4288 ≤ i ∧ i < 4352) → ¬(30576 ≤ i ∧ i < 30608) → s1[i]? = stack[i]? :=
    fun i h1 h2 h3 h4 => applyLog_preserved_ranges (by rw [hLen]; exact hWf1) hIn1
      (fun r hr => by
        rcases List.mem_cons.mp hr with rfl | hr; · exact h1
        rcases List.mem_cons.mp hr with rfl | hr; · exact h2
        rcases List.mem_cons.mp hr with rfl | hr; · exact h3
        rcases List.mem_singleton.mp hr with rfl; exact h4)
  have hs1Spill : (s1.drop 0).take 128 = kyberDecMSpillBytes m' := by
    have hA : (s1.drop 0).take 80 =
        ([1, 0, 3, 2, 4, 5, 7, 6, 8, 9, 11, 10, 12, 13, 14, 15, 17, 16, 18, 19].map
          (fun j => leBytes32 ((m'.getD j 0#8).zeroExtend 32))).flatten := by
      rw [slice_eq_of_getElem?_eq (ys := stack)
            (fun i hi => hs1Pres i (by omega) (by omega) (by omega) (by omega)), hSpill0]
    have hF := applyLog_findContigWrites (base := stack) (bases := bases)
      (pos := 80) (ws := List.replicate 12 .w32) (by rw [hLen]; exact hWf1) hF1a
    have hB : (s1.drop 80).take 48 =
        ([21, 20, 22, 23, 25, 24, 29, 26, 27, 31, 30, 28].map
          (fun j => leBytes32 ((m'.getD j 0#8).zeroExtend 32))).flatten := by
      rw [show sumMemWBytes (List.replicate 12 .w32) = 48 from rfl] at hF
      rw [hF]; simp only [List.map_map, Function.comp_def, LogVal.eval, Val.encodeLE, Val.asInt,
        ↓reduceDIte, bv8_zext64_trunc32]
    rw [← slice_append_adjacent (bs := s1) (a := 0) (l1 := 80) (l2 := 48), hA, hB]
    have hFlat : ∀ (w : Nat → List (BitVec 8)),
        ([1, 0, 3, 2, 4, 5, 7, 6, 8, 9, 11, 10, 12, 13, 14, 15, 17, 16, 18, 19].map w).flatten ++
        ([21, 20, 22, 23, 25, 24, 29, 26, 27, 31, 30, 28].map w).flatten =
        w 1 ++ w 0 ++ w 3 ++ w 2 ++ w 4 ++ w 5 ++ w 7 ++ w 6 ++
        w 8 ++ w 9 ++ w 11 ++ w 10 ++ w 12 ++ w 13 ++ w 14 ++ w 15 ++
        w 17 ++ w 16 ++ w 18 ++ w 19 ++ w 21 ++ w 20 ++ w 22 ++ w 23 ++
        w 25 ++ w 24 ++ w 29 ++ w 26 ++ w 27 ++ w 31 ++ w 30 ++ w 28 := by
      intro w
      simp only [List.map, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
    exact hFlat _
  have hs1Msg : (s1.drop 2560).take 64 = m' ++ (skBs.drop 3104).take 32 := by
    have hA : (s1.drop 2560).take 18 =
        ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17].map
          (fun j => m'.getD j 0#8)) := by
      rw [slice_eq_of_getElem?_eq (ys := stack)
            (fun i hi => hs1Pres i (by omega) (by omega) (by omega) (by omega)), hM0]
    have hF1 := applyLog_findContigWrites (base := stack) (bases := bases)
      (pos := 2578) (ws := List.replicate 14 .w8) (by rw [hLen]; exact hWf1) hF1b
    have hB : (s1.drop 2578).take 14 =
        ([18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31].map
          (fun j => m'.getD j 0#8)) := by
      rw [show sumMemWBytes (List.replicate 14 .w8) = 14 from rfl] at hF1
      rw [hF1]; simp only [List.map_map, Function.comp_def, LogVal.eval, Val.encodeLE, Val.asInt,
        ↓reduceDIte, bv8_zext64_trunc8]
      exact flatten_map_singleton _ _
    have hF2 := applyLog_findContigWrites (base := stack) (bases := bases)
      (pos := 2592) (ws := [.w128, .w128]) (by rw [hLen]; exact hWf1) hF1c
    have hC : (s1.drop 2592).take 32 = (skBs.drop 3104).take 32 := by
      rw [show sumMemWBytes [.w128, .w128] = 32 from rfl] at hF2
      simp only [List.map, LogVal.eval, Val.encodeLE, Val.as128, List.flatten_cons,
        List.flatten_nil, List.append_nil] at hF2
      rw [hF2, leBytes128_word128_slice (by omega), leBytes128_word128_slice (by omega)]
      exact slice_append_adjacent (bs := skBs) (a := 3104) (l1 := 16) (l2 := 16)
    have hM32 : (s1.drop 2560).take 32 = m' := by
      rw [← slice_append_adjacent (bs := s1) (a := 2560) (l1 := 18) (l2 := 14), hA, hB]
      have hOfFn := bytes_ext_getD_32 hMLen
      simpa [List.ofFn_succ, List.ofFn_zero] using hOfFn
    rw [← slice_append_adjacent (bs := s1) (a := 2560) (l1 := 32) (l2 := 32), hM32, hC]
  have hs1Desc : (s1.drop 30576).take 32 =
      keccakSlicePairBytes (ab 0 + 2560#64) 64 (ab 0 + 2560#64) 64 := by
    have hF := applyLog_findContigWrites (base := stack) (bases := bases)
      (pos := 30576) (ws := [.w64, .w64, .w64, .w64]) (by rw [hLen]; exact hWf1) hF1d
    rw [show sumMemWBytes [.w64, .w64, .w64, .w64] = 32 from rfl] at hF
    dsimp only [List.map, LogVal.eval, Val.encodeLE, Val.as64, List.flatten] at hF
    rw [hF]; simp only [keccakSlicePairBytes, List.append_assoc]; rfl
  -- Call 1: keccak2_72_06(30576, 4288, 14560)
  rw [evalPromotedOps_call, envGetList_map_logVal _ _ _ hBnd1, hCallArgs1]
  have hMhpkLen : mhpk.length = 64 := by
    simp only [mhpk, List.length_append, List.length_take, List.length_drop, hMLen, hSkLen]; decide
  refine call_keccak72_stack (F := ptsTo skPtr dqSk skBs ∗ F)
    hKeccak72 hs1Len hAb hMhpkLen hs1Msg hs1Desc ?_
  intro r1
  obtain ⟨se2, wl2, gd2, se3, wl3, gd3, hStep2, hWf2, hGd2, hIn2,
          hStep3, hWf3, hGd3, hIn3, hExt23⟩ := hAfter1 r1
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hExt23
  rcases hExt23 with ⟨_, hFind2, _, hIdx2, _, hFind3, _, hIdx3, rfl, rfl, rfl, rfl⟩
  rcases extractIdxArgs_sound hIdx2 with ⟨hBnd2, hCallArgs2⟩
  rcases extractIdxArgs_sound hIdx3 with ⟨hBnd3, hBrArgs3⟩
  have hGOutLen : gOut.length = 64 := sha3_512List_length mhpk
  let s2 := updateBytes (updateBytes s1 4288 gOut) 14560 gOut
  have hs2aLen : (updateBytes s1 4288 gOut).length = 34800 := by
    rw [updateBytes_length (by rw [hGOutLen, hs1Len]; omega), hs1Len]
  have hs2Len : s2.length = 34800 := by
    rw [updateBytes_length (by rw [hGOutLen, hs2aLen]; omega), hs2aLen]
  have hs2Pres : ∀ i, ¬(4288 ≤ i ∧ i < 4352) → ¬(14560 ≤ i ∧ i < 14624) → s2[i]? = s1[i]? :=
    fun i h1 h2 => by
      rw [updateBytes_getElem?_outside (by rw [hGOutLen, hs2aLen]; omega) (by rw [hGOutLen]; omega),
          updateBytes_getElem?_outside (by rw [hGOutLen, hs1Len]; omega) (by rw [hGOutLen]; omega)]
  have hs2GOut : (s2.drop 4288).take 64 = gOut := by
    rw [updateBytes_slice_disjoint (by rw [hGOutLen, hs2aLen]; omega) (Or.inl (by omega))]
    have hEq := updateBytes_slice_eq (bs := s1) (off := 4288) (patch := gOut)
      (by rw [hGOutLen, hs1Len]; omega)
    rwa [hGOutLen] at hEq
  -- Segment 2: [148..172) -> copies gOut (4288..4352) into 2624..2688
  rw [hSp2, List.map_append, List.map_cons]
  rw [show ([r1].reverse ++ se1.map (LogVal.eval bases)) =
        (.val r1 :: se1).map (LogVal.eval bases) from rfl]
  refine arm64WpFuncM_of_stepLogOpsFast (rd0 := rdGOut gOut) (skBs := skBs)
    (ops := ops2) (senv := .val r1 :: se1)
    hs2Len hSkLen (rdGOut_sound hs2GOut) hStep2 hWf2 hGd2 ?_
  let s3 := applyLog s2 bases wl2
  have hs3Len : s3.length = 34800 := by
    rw [applyLog_length (by rw [hs2Len]; exact hWf2), hs2Len]
  have hs3Pres : ∀ i, ¬(2624 ≤ i ∧ i < 2688) → s3[i]? = s2[i]? := fun i hi =>
    applyLog_preserved_ranges (by rw [hs2Len]; exact hWf2) hIn2
      (fun r hr => by rcases List.mem_singleton.mp hr with rfl; exact hi)
  have hs3GOut : (s3.drop 2624).take 64 = gOut := by
    have hF := applyLog_findContigWrites (base := s2) (bases := bases)
      (pos := 2624) (ws := [.w128, .w128, .w128, .w128]) (by rw [hs2Len]; exact hWf2) hFind2
    rw [show sumMemWBytes [.w128, .w128, .w128, .w128] = 64 from rfl] at hF
    simp only [List.map, LogVal.eval, Val.encodeLE, Val.as128, List.flatten_cons,
      List.flatten_nil, List.append_nil] at hF
    rw [hF, leBytes128_word128_slice (by omega), leBytes128_word128_slice (by omega),
        leBytes128_word128_slice (by omega), leBytes128_word128_slice (by omega)]
    rw [← List.append_assoc, slice_append_adjacent (bs := gOut) (a := 0) (l1 := 16) (l2 := 16),
        ← List.append_assoc, slice_append_adjacent (bs := gOut) (a := 0) (l1 := 32) (l2 := 16),
        slice_append_adjacent (bs := gOut) (a := 0) (l1 := 48) (l2 := 16),
        List.drop_zero, List.take_of_length_le (by omega)]
  -- Call 2: memset(ab0 + 14592, 0, 1568)
  rw [evalPromotedOps_call, envGetList_map_logVal _ _ _ hBnd2, hCallArgs2]
  refine call_memset_stack (F := ptsTo skPtr dqSk skBs ∗ F)
    hMemset hs3Len hAb (by omega) ?_
  let s4 := updateBytes s3 14592 (List.replicate 1568 0#8)
  have hs4Len : s4.length = 34800 := by
    rw [updateBytes_length (by rw [List.length_replicate, hs3Len]; omega), hs3Len]
  have hs4Pres : ∀ i, ¬(14592 ≤ i ∧ i < 16160) → s4[i]? = s3[i]? := fun i hi =>
    updateBytes_getElem?_outside (by rw [List.length_replicate, hs3Len]; omega)
      (by rw [List.length_replicate]; omega)
  have hs4ZPtr : (s4.drop 2160).take 8 = leBytes64 (skPtr + 3136#64) := by
    rw [slice_eq_of_getElem?_eq (ys := stack) (fun i hi =>
      (hs4Pres i (by omega)).trans ((hs3Pres i (by omega)).trans
        ((hs2Pres i (by omega) (by omega)).trans (hs1Pres i (by omega) (by omega) (by omega) (by omega))))),
      hZPtr]
  -- Segment 3: [173..188) -> reads zPtr, writes z[0..16) to 2688..2704, branches to b79
  rw [show ([Val.int .w64 (ab 0 + BitVec.ofNat 64 14592)].reverse ++ se2.map (LogVal.eval bases)) =
        (.ptr 0 0 14592 :: se2).map (LogVal.eval bases) from rfl]
  rw [show ops3.map PromotedOp.orig = ops3.map PromotedOp.orig ++ [] from (List.append_nil _).symm]
  refine arm64WpFuncM_of_stepLogOpsFast (rd0 := rdZPtr) (skBs := skBs)
    (ops := ops3) (senv := .ptr 0 0 14592 :: se2)
    hs4Len hSkLen (rdZPtr_sound hs4ZPtr) hStep3 hWf3 hGd3 ?_
  let s5 := applyLog s4 bases wl3
  have hs5Len : s5.length = 34800 := by
    rw [applyLog_length (by rw [hs4Len]; exact hWf3), hs4Len]
  have hs5Pres : ∀ i, ¬(2688 ≤ i ∧ i < 2704) → s5[i]? = s4[i]? := fun i hi =>
    applyLog_preserved_ranges (by rw [hs4Len]; exact hWf3) hIn3
      (fun r hr => by rcases List.mem_singleton.mp hr with rfl; exact hi)
  have hs5Z0 : (s5.drop 2688).take 16 = (skBs.drop 3136).take 16 := by
    have hF := applyLog_findContigWrites (base := s4) (bases := bases)
      (pos := 2688) (ws := [.w128]) (by rw [hs4Len]; exact hWf3) hFind3
    rw [show sumMemWBytes [.w128] = 16 from rfl] at hF
    simp only [List.map, LogVal.eval, Val.encodeLE, Val.as128, List.flatten_cons,
      List.flatten_nil, List.append_nil] at hF
    rw [hF, leBytes128_word128_slice (by omega)]
  have hTerm : blk.term = .br 79 [7, 9, 5, 157, 156, 154, 153, 1, 11, 149] := rfl
  dsimp only [evalPromotedOps, evalPromotedTerm]
  rw [hTerm]; dsimp only
  rw [arm64WpFuncM_ret, envGetList_map_logVal _ _ _ hBnd3, hBrArgs3]
  have hs5Spill : (s5.drop 0).take 128 = kyberDecMSpillBytes m' := by
    rw [slice_eq_of_getElem?_eq (ys := s1) (fun i hi =>
      (hs5Pres i (by omega)).trans ((hs4Pres i (by omega)).trans
        ((hs3Pres i (by omega)).trans (hs2Pres i (by omega) (by omega))))), hs1Spill]
  have hs5Msg : (s5.drop 2560).take 64 = mhpk := by
    rw [slice_eq_of_getElem?_eq (ys := s1) (fun i hi =>
      (hs5Pres i (by omega)).trans ((hs4Pres i (by omega)).trans
        ((hs3Pres i (by omega)).trans (hs2Pres i (by omega) (by omega))))), hs1Msg]
  have hs5GOut : (s5.drop 2624).take 64 = gOut := by
    rw [slice_eq_of_getElem?_eq (ys := s3) (fun i hi =>
      (hs5Pres i (by omega)).trans (hs4Pres i (by omega))), hs3GOut]
  have hs5AllPres : ∀ i, ¬(80 ≤ i ∧ i < 128) → ¬(2578 ≤ i ∧ i < 2704) → ¬(4288 ≤ i ∧ i < 4352) →
      ¬(14560 ≤ i ∧ i < 16160) → ¬(30576 ≤ i ∧ i < 30608) → s5[i]? = stack[i]? :=
    fun i h1 h2 h3 h4 h5 =>
      (hs5Pres i (by omega)).trans ((hs4Pres i (by omega)).trans ((hs3Pres i (by omega)).trans
        ((hs2Pres i h3 (by omega)).trans (hs1Pres i h1 (by omega) h3 h5))))
  exact hCont s5 hs5Len hs5Spill hs5Msg hs5GOut hs5Z0 hs5AllPres

private theorem b77_to_b78_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp} {skPtr ctPtr : BitVec 64} {dqSk : Dfrac}
    {skBs m' stackIn : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hLen : stackIn.length = 34800) (hSkLen : skBs.length = 3168) (hMLen : m'.length = 32)
    (hHpkPtr : (stackIn.drop 2128).take 8 = leBytes64 (skPtr + 3104#64))
    (hMPrime : (stackIn.drop 28496).take 32 = m')
    (hCont : ∀ s77 : List (BitVec 8),
      s77.length = 34800 →
      (s77.drop 0).take 80 =
        ([1, 0, 3, 2, 4, 5, 7, 6, 8, 9, 11, 10, 12, 13, 14, 15, 17, 16, 18, 19].map
          (fun j => leBytes32 ((m'.getD j 0#8).zeroExtend 32))).flatten →
      (s77.drop 2560).take 18 =
        ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17].map
          (fun j => m'.getD j 0#8)) →
      (∀ i, ¬(0 ≤ i ∧ i < 80) → ¬(2560 ≤ i ∧ i < 2578) → s77[i]? = stackIn[i]?) →
      (ptsTo (ab 0) .full s77 ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost 78
          ((b78LogArgs ctPtr skBs m').map (LogVal.eval (fun i => if i == 0 then ab 0 else skPtr))) regs) :
    (ptsTo (ab 0) .full stackIn ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
        (keptAllocaPlan 34800) post tailPost 77 (kyberDecB77Args (ab 0) skPtr ctPtr) regs := by
  have hBlk : mlkemV5KyberDec_l1.blocks[77]? = some (mlkemV5KyberDec_l1.blocks[77]'(by decide)) := rfl
  let blk := mlkemV5KyberDec_l1.blocks[77]'(by decide)
  let bases : Nat → BitVec 64 := fun i => if i == 0 then ab 0 else skPtr
  let b77Log : List LogVal :=
    [.ptr 0 0 28760, .val (.int .w64 ctPtr), .ptr 0 0 28496, .ptr 0 0 34864, .ptr 1 0 384]
  refine enter_kdec_block hBlk ?_
  have hInit : (kyberDecB77Args (ab 0) skPtr ctPtr).reverse = b77Log.reverse.map (LogVal.eval bases) := rfl
  rw [hInit]
  let ops1 := blk.ops.take 118
  let ops2 := blk.ops.drop 118
  have hOpsSplit : blk.ops = ops1 ++ ops2 := (List.take_append_drop 118 blk.ops).symm
  have hCheck77 :
      checkStep2
        (rdB77 m') (rdB77 m') skBs ops1 ops2 b77Log.reverse id
        [(0, 80), (2560, 2578)] [(0, 80), (2560, 2578)]
        (fun _ wl1 se2 wl2 =>
          let wl := wl2 ++ wl1
          (findContigWrites 0 (List.replicate 20 .w32) wl).bind fun w0 =>
          (findContigWrites 2560 (List.replicate 18 .w8) wl).bind fun w1 =>
          (extractIdxArgs [163, 161, 153, 11, 22, 192, 138, 202, 201, 200, 199, 177, 174, 130, 198, 28, 5] se2).map
            fun a => (w0, w1, a)) =
      some
        (([1, 0, 3, 2, 4, 5, 7, 6, 8, 9, 11, 10, 12, 13, 14, 15, 17, 16, 18, 19].map fun j =>
            (.w32, .val (.int .w32 (((m'.getD j 0#8).zeroExtend 64).truncate 32)))),
         ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17].map fun j =>
            (.w8, .val (.int .w8 (((m'.getD j 0#8).zeroExtend 64).truncate 8)))),
         b78LogArgs ctPtr skBs m') := rfl
  obtain ⟨se1, wl1, gd1, se2, wl2, gd2, hStep1, hWf1, hGd1, hIn1,
          hStep2, hWf2, hGd2, hIn2, hExt77⟩ := checkStep2_sound hCheck77
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hExt77
  rcases hExt77 with ⟨_, hF77a, _, hF77b, _, hIdx77, rfl, rfl, rfl⟩
  rcases extractIdxArgs_sound hIdx77 with ⟨hBnd77, hBrArgs77⟩
  rw [hOpsSplit, List.map_append]
  refine arm64WpFuncM_of_stepLogOpsFast (rd0 := rdB77 m') (skBs := skBs)
    (ops := ops1) (senv := b77Log.reverse)
    hLen hSkLen (rdB77_sound hMLen hHpkPtr hMPrime) hStep1 hWf1 hGd1 ?_
  let sMid := applyLog stackIn bases wl1
  have hsMidLen : sMid.length = 34800 := by
    rw [applyLog_length (by rw [hLen]; exact hWf1), hLen]
  have hsMidPres : ∀ i, ¬(0 ≤ i ∧ i < 80) → ¬(2560 ≤ i ∧ i < 2578) → sMid[i]? = stackIn[i]? :=
    fun i h1 h2 => applyLog_preserved_ranges (by rw [hLen]; exact hWf1) hIn1
      (fun r hr => by
        rcases List.mem_cons.mp hr with rfl | hr; · exact h1
        rcases List.mem_singleton.mp hr with rfl; exact h2)
  have hsMidHpkPtr : (sMid.drop 2128).take 8 = leBytes64 (skPtr + 3104#64) := by
    rw [slice_eq_of_getElem?_eq (ys := stackIn) (fun i hi => hsMidPres i (by omega) (by omega)), hHpkPtr]
  have hsMidMPrime : (sMid.drop 28496).take 32 = m' := by
    rw [slice_eq_of_getElem?_eq (ys := stackIn) (fun i hi => hsMidPres i (by omega) (by omega)), hMPrime]
  rw [show ops2.map PromotedOp.orig = ops2.map PromotedOp.orig ++ [] from (List.append_nil _).symm]
  refine arm64WpFuncM_of_stepLogOpsFast (rd0 := rdB77 m') (skBs := skBs)
    (ops := ops2) (senv := se1)
    hsMidLen hSkLen (rdB77_sound hMLen hsMidHpkPtr hsMidMPrime) hStep2 hWf2 hGd2 ?_
  let s77 := applyLog sMid bases wl2
  have hs77Eq : s77 = applyLog stackIn bases (wl2 ++ wl1) := applyLog_append stackIn bases wl1 wl2
  have hWfAll : LogWf stackIn.length (wl2 ++ wl1) := by
    rw [hLen]; exact logWf_append hWf1 hWf2
  have hs77Len : s77.length = 34800 := by
    rw [applyLog_length (by rw [hsMidLen]; exact hWf2), hsMidLen]
  have hs77Pres : ∀ i, ¬(0 ≤ i ∧ i < 80) → ¬(2560 ≤ i ∧ i < 2578) → s77[i]? = stackIn[i]? :=
    fun i h1 h2 => by
      have h2' := applyLog_preserved_ranges (base := sMid) (bases := bases)
        (by rw [hsMidLen]; exact hWf2) hIn2 (idx := i)
        (fun r hr => by
          rcases List.mem_cons.mp hr with rfl | hr; · exact h1
          rcases List.mem_singleton.mp hr with rfl; exact h2)
      exact h2'.trans (hsMidPres i h1 h2)
  have hs77Spill0 : (s77.drop 0).take 80 =
      ([1, 0, 3, 2, 4, 5, 7, 6, 8, 9, 11, 10, 12, 13, 14, 15, 17, 16, 18, 19].map
        (fun j => leBytes32 ((m'.getD j 0#8).zeroExtend 32))).flatten := by
    have hF := applyLog_findContigWrites (base := stackIn) (bases := bases)
      (pos := 0) (ws := List.replicate 20 .w32) hWfAll hF77a
    rw [show sumMemWBytes (List.replicate 20 .w32) = 80 from rfl] at hF
    rw [hs77Eq, hF]; simp only [List.map_map, Function.comp_def, LogVal.eval, Val.encodeLE,
      Val.asInt, ↓reduceDIte, bv8_zext64_trunc32]
  have hs77M0 : (s77.drop 2560).take 18 =
      ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17].map
        (fun j => m'.getD j 0#8)) := by
    have hF := applyLog_findContigWrites (base := stackIn) (bases := bases)
      (pos := 2560) (ws := List.replicate 18 .w8) hWfAll hF77b
    rw [show sumMemWBytes (List.replicate 18 .w8) = 18 from rfl] at hF
    rw [hs77Eq, hF]; simp only [List.map_map, Function.comp_def, LogVal.eval, Val.encodeLE,
      Val.asInt, ↓reduceDIte, bv8_zext64_trunc8]
    exact flatten_map_singleton _ _
  have hTerm77 : blk.term =
      .br 78 [163, 161, 153, 11, 22, 192, 138, 202, 201, 200, 199, 177, 174, 130, 198, 28, 5] := rfl
  dsimp only [evalPromotedOps, evalPromotedTerm]
  rw [hTerm77]; dsimp only
  rw [arm64WpFuncM_ret, envGetList_map_logVal _ _ _ hBnd77, hBrArgs77]
  exact hCont s77 hs77Len hs77Spill0 hs77M0 hs77Pres

/-- **Wave 4C Phase 4 (`b77..b87 → b88`)**: proves `G(m' ‖ H(pk))` (`keccak2_72_06`),
    `J(z ‖ ct)` (`keccak2_136_1f`), and 4-poly `deserialize_12(pk_t[0..3])` of
    `kyber_decapsulate` (`mlkemV5KyberDec_l1`) under `keptAllocaPlan 34800`. -/
public theorem kyberDecV5_hashDeser_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {skPtr ctPtr : BitVec 64} {dqSk dqCt : Dfrac}
    {skBs ctBs m' stackIn : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hCalls : KyberDecHashDeserCallsOk envCtx dqCt)
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hCt : ctPtr.toNat + 1568 ≤ 2 ^ 64)
    (hLen : stackIn.length = 34800)
    (hSkLen : skBs.length = 3168)
    (hCtLen : ctBs.length = 1568)
    (hMLen : m'.length = 32)
    (hHpkPtr : (stackIn.drop 2128).take 8 = leBytes64 (skPtr + 3104#64))
    (hZPtr : (stackIn.drop 2160).take 8 = leBytes64 (skPtr + 3136#64))
    (hRo2110 : (stackIn.drop 2208).take 16 = cst16_off2110Atom.bytes)
    (hMPrime : (stackIn.drop 28496).take 32 = m')
    (hCont : ∀ stackOut : List (BitVec 8),
      KyberDecHashDeserStack skBs ctBs m' stackIn stackOut →
      (ptsTo (ab 0) .full stackOut ∗ ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost 88 (kyberDecB88Args (ab 0)) regs) :
    (ptsTo (ab 0) .full stackIn ∗ ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
        (keptAllocaPlan 34800) post tailPost 77 (kyberDecB77Args (ab 0) skPtr ctPtr) regs := by
  refine b77_to_b78_ok (F := ptsTo ctPtr dqCt ctBs ∗ F) hLen hSkLen hMLen hHpkPtr hMPrime ?_
  intro s77 hs77Len hs77Spill0 hs77M0 hs77Pres
  have hs77HpkPtr : (s77.drop 2128).take 8 = leBytes64 (skPtr + 3104#64) := by
    rw [slice_eq_of_getElem?_eq (ys := stackIn) (fun i hi => hs77Pres i (by omega) (by omega)), hHpkPtr]
  have hs77ZPtr : (s77.drop 2160).take 8 = leBytes64 (skPtr + 3136#64) := by
    rw [slice_eq_of_getElem?_eq (ys := stackIn) (fun i hi => hs77Pres i (by omega) (by omega)), hZPtr]
  have hs77Ro : (s77.drop 2208).take 16 = cst16_off2110Atom.bytes := by
    rw [slice_eq_of_getElem?_eq (ys := stackIn) (fun i hi => hs77Pres i (by omega) (by omega)), hRo2110]
  have hs77MPrime : (s77.drop 28496).take 32 = m' := by
    rw [slice_eq_of_getElem?_eq (ys := stackIn) (fun i hi => hs77Pres i (by omega) (by omega)), hMPrime]
  refine b78_to_b79_ok (F := ptsTo ctPtr dqCt ctBs ∗ F)
    hCalls.memset_ok hCalls.keccak72_ok hAb hs77Len hSkLen hMLen
    hs77HpkPtr hs77ZPtr hs77MPrime hs77Spill0 hs77M0 ?_
  intro s78 hs78Len hs78Spill hs78Msg hs78GOut hs78Z0 hs78Pres
  have hs78Ro : (s78.drop 2208).take 16 = cst16_off2110Atom.bytes := by
    rw [slice_eq_of_getElem?_eq (ys := s77) (fun i hi =>
      hs78Pres i (by omega) (by omega) (by omega) (by omega) (by omega)), hs77Ro]
  refine b79_to_b80_ok hCalls hAb hCt hs78Len hSkLen hCtLen hs78Z0 hs78Ro ?_
  intro s79 hs79Len hs79Zct hs79KRej hs79AT hs79T3Z hs79Tail hs79Pres
  have hs79Ro : (s79.drop 2208).take 16 = cst16_off2110Atom.bytes := by
    rw [slice_eq_of_getElem?_eq (ys := s78) (fun i hi =>
      hs79Pres i (by omega) (by omega) (by omega)), hs78Ro]
  refine b80_to_b82_ok (F := ptsTo ctPtr dqCt ctBs ∗ F) hs79Len hSkLen ?_
  intro s81 hs81Len hs81T0 hs81Pres
  have hs81Ro : (s81.drop 2208).take 16 = cst16_off2110Atom.bytes := by
    rw [slice_eq_of_getElem?_eq (ys := s79) (fun i hi => hs81Pres i (by omega)), hs79Ro]
  have hT0Len : (poly16ToBytes ((byteDecodeMod 12 ((skBs.drop 1536).take 384)).map (BitVec.ofNat 16 ·))).length = 512 :=
    poly16ToBytes_length _
  refine b82_to_b84_ok (F := ptsTo ctPtr dqCt ctBs ∗ F)
    hCalls.memcpy_full_ok hAb hs81Len hSkLen hT0Len hs81T0 hs81Ro ?_
  intro s83 hs83Len hs83T0 hs83T1 hs83Pres
  have hs83Ro : (s83.drop 2208).take 16 = cst16_off2110Atom.bytes := by
    rw [slice_eq_of_getElem?_eq (ys := s81) (fun i hi => hs83Pres i (by omega) (by omega)), hs81Ro]
  have hT1Len : (poly16ToBytes ((byteDecodeMod 12 ((skBs.drop 1920).take 384)).map (BitVec.ofNat 16 ·))).length = 512 :=
    poly16ToBytes_length _
  refine b84_to_b86_ok (F := ptsTo ctPtr dqCt ctBs ∗ F)
    hCalls.memcpy_full_ok hAb hs83Len hSkLen hT1Len hs83T1 hs83Ro ?_
  intro s85 hs85Len hs85T1 hs85T2 hs85Pres
  have hs85Ro : (s85.drop 2208).take 16 = cst16_off2110Atom.bytes := by
    rw [slice_eq_of_getElem?_eq (ys := s83) (fun i hi => hs85Pres i (by omega) (by omega)), hs83Ro]
  have hT2Len : (poly16ToBytes ((byteDecodeMod 12 ((skBs.drop 2304).take 384)).map (BitVec.ofNat 16 ·))).length = 512 :=
    poly16ToBytes_length _
  refine b86_to_b88_ok (F := ptsTo ctPtr dqCt ctBs ∗ F)
    hCalls.memcpy_full_ok hAb hs85Len hSkLen hT2Len hs85T2 hs85Ro ?_
  intro stackOut hOutLen hOutT2 hOutT3 hOutPres
  refine hCont stackOut ?_
  have hStepPres80to88 : ∀ i, ¬(4288 ≤ i ∧ i < 4800) → ¬(22752 ≤ i ∧ i < 24288) →
      stackOut[i]? = s79[i]? := fun i h1 h2 =>
    (hOutPres i h1 (by omega)).trans ((hs85Pres i h1 (by omega)).trans
      ((hs83Pres i h1 (by omega)).trans (hs81Pres i h1)))
  have hOutGOut : (stackOut.drop 2624).take 64 = sha3_512List (m' ++ (skBs.drop 3104).take 32) := by
    rw [slice_eq_of_getElem?_eq (ys := s78) (fun i hi =>
      (hStepPres80to88 i (by omega) (by omega)).trans
        (hs79Pres i (by omega) (by omega) (by omega))), hs78GOut]
  refine
    { len := hOutLen
      mSpill_eq := by
        rw [slice_eq_of_getElem?_eq (ys := s78) (fun i hi =>
          (hStepPres80to88 i (by omega) (by omega)).trans
            (hs79Pres i (by omega) (by omega) (by omega))), hs78Spill]
      gIn_eq := by
        rw [slice_eq_of_getElem?_eq (ys := s78) (fun i hi =>
          (hStepPres80to88 i (by omega) (by omega)).trans
            (hs79Pres i (by omega) (by omega) (by omega))), hs78Msg]
      kGood_eq := by
        rw [← slice_sub_eq (bs := stackOut) (a := 2624) (b := 0) (l1 := 64) (l2 := 32) (by omega),
            hOutGOut, List.drop_zero]
      coins_eq := by
        have hSub := slice_sub_eq (bs := stackOut) (a := 2624) (b := 32) (l1 := 64) (l2 := 32) (by omega)
        rw [show 2624 + 32 = 2656 from rfl] at hSub
        rw [← hSub, hOutGOut, List.take_of_length_le (by
          rw [List.length_drop, sha3_512List_length])]
      jIn_eq := by
        rw [slice_eq_of_getElem?_eq (ys := s79) (fun i hi =>
          hStepPres80to88 i (by omega) (by omega)), hs79Zct]
      t3_scratch_eq := hOutT3
      aZero_eq := by
        rw [slice_eq_of_getElem?_eq (ys := s79) (fun i hi =>
          hStepPres80to88 i (by omega) (by omega)), hs79AT]
      t0_eq := by
        rw [slice_eq_of_getElem?_eq (ys := s83) (fun i hi =>
          (hOutPres i (by omega) (by omega)).trans (hs85Pres i (by omega) (by omega))), hs83T0]
      t1_eq := by
        rw [slice_eq_of_getElem?_eq (ys := s85) (fun i hi =>
          hOutPres i (by omega) (by omega)), hs85T1]
      t2_eq := hOutT2
      t3_dstZero_eq := by
        rw [slice_eq_of_getElem?_eq (ys := s79) (fun i hi =>
          hStepPres80to88 i (by omega) (by omega)), hs79T3Z]
      tailZero32_eq := by
        rw [slice_eq_of_getElem?_eq (ys := s79) (fun i hi =>
          hStepPres80to88 i (by omega) (by omega)), hs79Tail]
      kRej_eq := by
        rw [slice_eq_of_getElem?_eq (ys := s79) (fun i hi =>
          hStepPres80to88 i (by omega) (by omega)), hs79KRej]
      preserved := fun i _ hi => by
        dsimp only [kyberDecHashDeserWritten] at hi
        push Not at hi
        exact (hStepPres80to88 i (by omega) (by omega)).trans
          ((hs79Pres i (by omega) (by omega) (by omega)).trans
            ((hs78Pres i (by omega) (by omega) (by omega) (by omega) (by omega)).trans
              (hs77Pres i (by omega) (by omega)))) }

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecV5HashDeser
