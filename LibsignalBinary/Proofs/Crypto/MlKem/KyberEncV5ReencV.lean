/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import GeneratedLean.VDec.MlKemV5KyberEncDecompShards.Meta -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Hash.Keccak
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncV5Prologue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.GenKpV5DotSer -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import

import ProofLib.Arm64.Sep.Tactics
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeLow
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeMid
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsPure
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot0
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Simd
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024SerBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencVPure
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV2a
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2NttMulPure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure

/-!
# ProofLib V5 Verification of `kyber_encapsulate` Phases 6+7 (`b256..b304 → ret`)

Verifies `mlkemV5KyberEnc_l1` under `keptAllocaPlan 32992` from block `256` through function
return (`b304`):
1. `b256..b261 → b262`: `memcpy` of `r_hat[0..3]` (`24768..26816` → `12880..14928`),
   gathering `e2` (`1488..2000` → `31456..31968`), decompressing spilled `m = H(rand)`
   (`16..144` → `24768..25280`), and zeroing the dot-product accumulator (`26816..27328`).
2. `b262..b269 → b270`: rank-4 NTT dot product `dot = t_hat · r_hat`
   (`10800..12848` × `12880..14928` → `26816..27328`).
3. `b270..b273 → b274`: NEON InvNTT layers 1 and 2 on `26816..27328`.
4. `b274..b298 → b299`: unrolled NEON InvNTT layers 3–7 (`26816..27328`) + `memcpy` to
   `30944..31456`.
5. `b299 → b300`: `v = Barrett(InvNTT(t_hat · r_hat) + e2 + decompress_1(m))` in `30944..31456`.
6. `b300..b302 → b303`: Compress5 + Serialize5 `ct2` (`160` B) into `24560..24720` (`ct + 1408`).
7. `b303..b304 (ret)`: `memcpy` `ct` (`23152..24720` → `28896..30464` → `sretPtr..sretPtr+1568`),
   `H(ct) = SHA3-256(ct)` (`sym 0`), `ss = SHAKE-256(K_bar ‖ H(ct), 32)` (`sym 11`), writes
   `ss` to `sretPtr + 1568..1600`, reclaims `ptsTo (ab 0) .full _` to
   `|==> planKeptRes (keptAllocaPlan 32992) ab`, and returns (`Term.ret [r0]`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberEncV5ReencV

open _root_.Arm64 (USER_VA_LIMIT)
open _root_.Arm64.Process (ProcessOutcome)
open _root_.AsmCore (leBytes32 leBytes64 leBytes128 word16OfBytesLE word32OfBytesLE word64OfBytesLE word128OfBytesLE)
open AtomSep (
  Dfrac SepProp Entails emp ptsTo ptsToUninit sepExists sepExists_elim sepExists_intro
  pure_sepConj_elim_left pure_sepConj_intro_left pure_sepConj_intro_right sepConj_pure_swap
  sepConj_mono sepConj_mono_left sepConj_mono_right bupd_mono bupd_intro bupd_frame_r
  ptsTo_split_at ptsTo_append
)
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open GeneratedLean.VDec.MlKemV5KyberEncDecomp (mlkemV5KyberEnc_l1)
open LibsignalBinary.Generated.Crypto (
  cst16_off2720Atom cst16_off2730Atom cst16_off2740Atom cst8_off150Atom
  libcrux_ml_kem_cst16_off3f0Atom libcrux_ml_kem_cst16_off400Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (
  SymVal lookupNat disjointRange isDfracFull symEnvGet extractVals
  stepMlKemPure stepMlKemOp stepMlKemOps evalMlKemRaw evalMlKemRaw_sound
  symBufsMatch_nil bufFuncMReaches_of_stepMlKemOps
  keptAllocaPlan bufReaches_keptAllocaPlan evalPromotedOps_append_bind
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (memcpyFullV4Spec)
open LibsignalBinary.Proofs.Crypto.MlKem.GenKpV5DotSer (memcpyUninitV4Spec)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncV5Prologue (
  KyberEncKeccak136_06Ok kyberEncMWordOffs kyberEncV5_keptPlan_valid
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (
  zetaAtom zetaAtom_bytes_len zetaAtom_word16 zetaAtom_word16_ne_0x8000
  cst16_off2720_word128 cst16_off2730_word128
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (zetaTableAt)
open CryptoGames.SHA3 (sha3_256List shake256List)
open CryptoGames.MLKEM (
  Poly Poly16 zeroPoly polyAdd vecDotNtt polyInvNtt compressAndEncode decodeAndDecompress
  neonPolyNttMul16 neonInvNttMontgomery16 neonMontgomeryMul16 neonBarrettReduce16 bytesToPoly16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  sha3_256List_length shake256List_length
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  PolyVec128 dup8x16 dup4hLow lane8 lane16 lane32 pack4x32 pack16x8 ext_lane16 ext_lane32
  lane32_pack4x32 lane16_dup8x16 lane16_dup4hLow_lt4
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdSshl8h simdSshlElem16 lane16_simdSshl8h simdAdd8h lane16_simdAdd8h simdCmeqZero8h
  simdCmltZero8h simdSub8h simdMul8h simdSqdmulh8h simdSqdmulh4s simdSshr8h simdTbl16b simdMla8h
  simdTrn1_8h lane16_simdTrn1_8h simdExt16b
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  simdZip1_2d simdZip2_2d dup4x32 simdAdd4s simdShl4s simdUshr4s simdIns16 simdUshl4h
  lane32_dup4x32 lane32_simdAdd4s lane32_simdShl4s lane32_simdUshr4s
  lane16_simdIns16 lane16_simdUshl4h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (
  neonBarrettReducePoly16_spec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents PolyRepresentsMontInv polyAdd16 polyAdd16_spec neonVecDotNtt4_spec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (
  vecDotNtt_canonical neonPolyInvNttFromMontInv16 neonPolyInvNttFromMontInv16_spec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress (
  neonDecompress1_8h neonCompress8h decodeAndDecompress_poly16_spec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (
  byteEncodeChunkVec byteEncodeChunkVec_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs (
  poly16ToBytes bytesToPoly16_poly16ToBytes
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024SerBase (
  chunkPrefixBytes chunkPrefixBytes_zero chunkPrefixBytes_succ chunkPrefixBytes_length
  compressChunkVec_flatten_eq_compressAndEncode polyBounded16_imp_compress_bounds
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure (hwBarrettMla8h)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencVPure (
  hwDecompress1ByteVec hwDecompress1ByteVec_eq_polyVec128
  hwMont1441_8h reencVPoly16 hwReencVAddVecL_eq hwReencVAddVecR_eq
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeMid (
  neonSerialize5Half neonSerialize5Bytes neonSerialize5Bytes_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2NttMulPure (
  nttMulChunkVecs nttMulChunkVecs_eq_polyVec128
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure (
  Vec32 hwBarrett8h hwMontMulVec8h hwMontMulTwisted8h
  hwZetaTblLayer2 hwInvNttLayer2Pair hwZetaTblLayer4 hwInvNttLayer4Pair
  hwStage3 hwStage4 hwStage5 hwStage6 hwStage7 hwStage8Barrett
  hwInvNttTailVecs hwInvNttFull_polyVec128
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV2a (
  decodeAndDecompress1_bounded1665 sshl_cst2740_eq hd1_eq
)

public section

/-- External `keccak2<136, 0x1f>` (`SHAKE-256`, 32-byte output) single-buffer contract at
    `(sym := 11, ccId := 2)` for `ss = KDF(K_bar ‖ H(ct))` overwriting initialized 32-byte
    output slices. -/
@[expose] def KyberEncKeccak136_1f32Ok (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (msgPtr : BitVec 64) (msg oldOut0 oldOut1 : List (BitVec 8)),
    msg.length = 64 → oldOut0.length = 32 → oldOut1.length = 32 →
    msgPtr.toNat + 64 ≤ 2 ^ 64 →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 11 2 spec ∧
      (∀ descPtr out0Ptr out1Ptr : BitVec 64,
        descPtr.toNat + 32 ≤ 2 ^ 64 →
        out0Ptr.toNat + 32 ≤ 2 ^ 64 →
        out1Ptr.toNat + 32 ≤ 2 ^ 64 →
        (ptsTo descPtr .full (leBytes64 msgPtr ++ leBytes64 64#64 ++
            leBytes64 msgPtr ++ leBytes64 64#64) ∗
          ptsTo msgPtr .full msg ∗
          ptsTo out0Ptr .full oldOut0 ∗
          ptsTo out1Ptr .full oldOut1) ⊢
          spec.pre [.int .w64 descPtr, .int .w64 out0Ptr, .int .w64 32#64,
            .int .w64 out1Ptr, .int .w64 32#64]) ∧
      (∀ descPtr out0Ptr out1Ptr : BitVec 64, ∀ rets : List Val,
        spec.post [.int .w64 descPtr, .int .w64 out0Ptr, .int .w64 32#64,
            .int .w64 out1Ptr, .int .w64 32#64] rets ⊢
          ptsTo descPtr .full (leBytes64 msgPtr ++ leBytes64 64#64 ++
            leBytes64 msgPtr ++ leBytes64 64#64) ∗
          ptsTo msgPtr .full msg ∗
          ptsTo out0Ptr .full (shake256List 32 msg) ∗
          ptsTo out1Ptr .full (shake256List 32 msg) ∗
          ⌜∃ r0 : BitVec 64, rets = [.int .w64 r0]⌝)

/-- External call contracts needed by Phases 6+7 (`b256..b304 → ret`):
    `sym 4` = `memcpy` (full & uninit, `ccId 1`),
    `sym 0` = `keccak2<136, 0x06>` (`ccId 1`), and
    `sym 11` = `keccak2<136, 0x1f>` 32-byte KDF (`ccId 2`). -/
structure KyberEncReencVCallsOk (envCtx : Arm64EnvCtx) : Prop where
  memcpy_full_ok : ∀ dstBs srcBs : List (BitVec 8),
    envCtx.calls 4 1 (memcpyFullV4Spec 1 .full dstBs srcBs)
  memcpy_uninit_ok : ∀ srcBs : List (BitVec 8),
    envCtx.calls 4 1 (memcpyUninitV4Spec 1 .full srcBs)
  keccak136_06_ok : KyberEncKeccak136_06Ok envCtx
  keccak136_1f_32_ok : KyberEncKeccak136_1f32Ok envCtx

/-- Read-only constant memory required during Phases 6+7 (`b256..b304`):
    `zetaAtom` (`256` B, referenced at `+134`/`+248`/`+124` via `sym 37`/`44`/`45`),
    `cst16_off2740Atom` (`16` B, `sym 43`, `decompress_1` shift mask), and
    `cst8_off150Atom` (`8` B, `sym 46`, `serialize_5` shuffle constant). -/
@[expose] def kyberEncReencVRoSep (envCtx : Arm64EnvCtx) (zetasPtr : BitVec 64)
    (dqZ dq43 dq46 : Dfrac) : SepProp :=
  ptsTo zetasPtr dqZ zetaAtom.bytes ∗
  ptsTo (envCtx.symAddr 43) dq43 cst16_off2740Atom.bytes ∗
  ptsTo (envCtx.symAddr 46) dq46 cst8_off150Atom.bytes

end

/-! ## 2. Private Slice Helpers & Region-Preserving Symbolic Buffer Engine (`ExtBuf`) -/

private theorem sep_pure_intro {φ : Prop} {P Q : SepProp} (hφ : φ) (hPQ : P ⊢ Q) :
    P ⊢ (⌜φ⌝ ∗ Q) := by
  rw [← sepConj_pure_swap]
  exact pure_sepConj_intro_right hφ hPQ

private def kyberBlk (b : BlockId) : V4Block :=
  mlkemV5KyberEnc_l1.blocks.getD b { params := [], ops := [], term := .unreachable }

private theorem kyberBlocks_length : mlkemV5KyberEnc_l1.blocks.length = 310 := by
  decide +kernel

private theorem kyberBlk_lookup {b : BlockId} (h : b < 310) :
    mlkemV5KyberEnc_l1.blocks[b]? = some (kyberBlk b) := by
  have hLt : b < mlkemV5KyberEnc_l1.blocks.length := by rw [kyberBlocks_length]; exact h
  simp only [kyberBlk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLt, Option.getD_some]

private def updateSlice (bs : List (BitVec 8)) (off : Nat) (patch : List (BitVec 8)) :
    List (BitVec 8) :=
  bs.take off ++ patch ++ bs.drop (off + patch.length)

private theorem updateSlice_length {bs patch : List (BitVec 8)} {off : Nat}
    (h : off + patch.length ≤ bs.length) :
    (updateSlice bs off patch).length = bs.length := by
  simp only [updateSlice, List.length_append, List.length_take, List.length_drop]
  omega

private theorem updateSlice_slice_eq {bs patch : List (BitVec 8)} {off n : Nat}
    (hn : patch.length = n) (h : off + n ≤ bs.length) :
    ((updateSlice bs off patch).drop off).take n = patch := by
  unfold updateSlice
  have hlen : (bs.take off).length = off := by rw [List.length_take]; omega
  rw [List.append_assoc, List.drop_append, hlen, Nat.sub_self, List.drop_zero,
      List.drop_eq_nil_of_le (by omega), List.nil_append,
      List.take_append, List.take_of_length_le (by omega),
      show n - patch.length = 0 by omega, List.take_zero, List.append_nil]

private theorem updateSlice_getElem?_outside {bs patch : List (BitVec 8)} {off i : Nat}
    (h : off + patch.length ≤ bs.length)
    (hout : i < off ∨ off + patch.length ≤ i) :
    (updateSlice bs off patch)[i]? = bs[i]? := by
  unfold updateSlice
  have ht : (bs.take off).length = off := by rw [List.length_take]; omega
  rcases hout with hlt | hge
  · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt hlt]
  · rw [List.getElem?_append_right (by rw [List.length_append, ht]; omega),
        List.length_append, ht, List.getElem?_drop]
    congr 1; omega

private theorem updateSlice_getElem?_inside {bs patch : List (BitVec 8)} {off i : Nat}
    (h : off + patch.length ≤ bs.length)
    (hin : off ≤ i ∧ i < off + patch.length) :
    (updateSlice bs off patch)[i]? = patch[i - off]? := by
  unfold updateSlice
  have ht : (bs.take off).length = off := by rw [List.length_take]; omega
  rw [List.append_assoc, List.getElem?_append_right (by omega), ht,
      List.getElem?_append_left (by omega)]

private theorem updateSlice_slice_disjoint {bs patch : List (BitVec 8)} {off q n : Nat}
    (h : off + patch.length ≤ bs.length)
    (hdisj : q + n ≤ off ∨ off + patch.length ≤ q) :
    ((updateSlice bs off patch).drop q).take n = (bs.drop q).take n := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < n
  · rw [List.getElem?_take_of_lt hj, List.getElem?_take_of_lt hj,
        List.getElem?_drop, List.getElem?_drop]
    exact updateSlice_getElem?_outside h (by omega)
  · simp [show ¬(j < n) by omega]

private theorem slice_eq_of_getElem? {bs1 bs2 : List (BitVec 8)} {off len : Nat}
    (h : ∀ j < len, bs1[off + j]? = bs2[off + j]?) :
    (bs1.drop off).take len = (bs2.drop off).take len := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < len
  · rw [List.getElem?_take_of_lt hj, List.getElem?_take_of_lt hj,
        List.getElem?_drop, List.getElem?_drop]
    exact h j hj
  · simp [show ¬(j < len) by omega]

private theorem slice_eq_of_chunk16 {bs1 bs2 : List (BitVec 8)} {off len : Nat}
    (hlen : len % 16 = 0)
    (h : ∀ j < len / 16, (bs1.drop (off + 16 * j)).take 16 = (bs2.drop (off + 16 * j)).take 16) :
    (bs1.drop off).take len = (bs2.drop off).take len := by
  apply slice_eq_of_getElem?
  intro k hk
  have hj : k / 16 < len / 16 := by omega
  have hr : k % 16 < 16 := Nat.mod_lt _ (by decide)
  have h16 := congrArg (fun l => l[k % 16]?) (h (k / 16) hj)
  simp only [List.getElem?_take_of_lt hr, List.getElem?_drop] at h16
  have hidx : off + 16 * (k / 16) + k % 16 = off + k := by omega
  rwa [hidx] at h16

private theorem ptsTo_split_slice (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (off len : Nat) (h : off + len ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      ptsTo base dq (bs.take off) ∗
      ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) ∗
      ptsTo (base + BitVec.ofNat 64 (off + len)) dq (bs.drop (off + len)) := by
  have h1 : bs = bs.take off ++ ((bs.drop off).take len ++ bs.drop (off + len)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hlen1 : (bs.take off).length = off := by rw [List.length_take]; omega
  have hlen2 : ((bs.drop off).take len).length = len := by
    rw [List.length_take, List.length_drop]; omega
  have hb1 : (bs.take off).length + ((bs.drop off).take len ++ bs.drop (off + len)).length ≤ 2 ^ 64 := by
    have : bs.length = (bs.take off).length + ((bs.drop off).take len ++ bs.drop (off + len)).length := by
      conv_lhs => rw [h1]
      exact List.length_append
    omega
  have hb2 : ((bs.drop off).take len).length + (bs.drop (off + len)).length ≤ 2 ^ 64 := by
    rw [List.length_drop]; omega
  conv_lhs => rw [h1]
  rw [ptsTo_append hb1, hlen1, ptsTo_append hb2, hlen2,
      BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem ptsTo_merge_updateSlice (base : BitVec 64) (bs patch : List (BitVec 8))
    (off : Nat) (h : off + patch.length ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    (ptsTo base .full (bs.take off) ∗
     ptsTo (base + BitVec.ofNat 64 off) .full patch ∗
     ptsTo (base + BitVec.ofNat 64 (off + patch.length)) .full (bs.drop (off + patch.length))) =
      ptsTo base .full (updateSlice bs off patch) := by
  have hlen := updateSlice_length h
  have hsplit := ptsTo_split_slice base .full (updateSlice bs off patch) off patch.length
    (by omega) (by omega)
  have htk : (updateSlice bs off patch).take off = bs.take off := by
    unfold updateSlice
    have ht : (bs.take off).length = off := by rw [List.length_take]; omega
    rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega),
        ht, Nat.sub_self, List.take_zero, List.append_nil]
  have hmid : ((updateSlice bs off patch).drop off).take patch.length = patch :=
    updateSlice_slice_eq rfl h
  have hdrp : (updateSlice bs off patch).drop (off + patch.length) =
      bs.drop (off + patch.length) := by
    unfold updateSlice
    have ht : (bs.take off ++ patch).length = off + patch.length := by
      rw [List.length_append, List.length_take]; omega
    rw [List.drop_append, ht, Nat.sub_self, List.drop_zero,
        List.drop_eq_nil_of_le (by omega), List.nil_append]
  rw [hsplit, htk, hmid, hdrp]

private theorem ptsTo_split_disjoint2 (base : BitVec 64) (bs : List (BitVec 8))
    (o1 l1 o2 l2 : Nat) (h1 : o1 + l1 ≤ o2) (h2 : o2 + l2 ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo base .full bs =
      ptsTo base .full (bs.take o1) ∗
      ptsTo (base + BitVec.ofNat 64 o1) .full ((bs.drop o1).take l1) ∗
      ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
      ptsTo (base + BitVec.ofNat 64 o2) .full ((bs.drop o2).take l2) ∗
      ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full (bs.drop (o2 + l2)) := by
  have hA := ptsTo_split_slice base .full bs o1 l1 (by omega) hbnd
  have hTailLen : (bs.drop (o1 + l1)).length = bs.length - (o1 + l1) := List.length_drop
  have hB := ptsTo_split_slice (base + BitVec.ofNat 64 (o1 + l1)) .full (bs.drop (o1 + l1))
    (o2 - (o1 + l1)) l2 (by omega) (by omega)
  have hAdd1 : base + BitVec.ofNat 64 (o1 + l1) + BitVec.ofNat 64 (o2 - (o1 + l1)) =
      base + BitVec.ofNat 64 o2 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le h1]
  have hAdd2 : base + BitVec.ofNat 64 (o1 + l1) + BitVec.ofNat 64 (o2 - (o1 + l1) + l2) =
      base + BitVec.ofNat 64 (o2 + l2) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 1; congr 1; omega
  have hDrop1 : (bs.drop (o1 + l1)).drop (o2 - (o1 + l1)) = bs.drop o2 := by
    rw [List.drop_drop, Nat.add_sub_of_le h1]
  have hDrop2 : (bs.drop (o1 + l1)).drop (o2 - (o1 + l1) + l2) = bs.drop (o2 + l2) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hA, hB, hAdd1, hAdd2, hDrop1, hDrop2]

private theorem ptsTo_merge_disjoint2 (base : BitVec 64) (bs p1 p2 : List (BitVec 8))
    (o1 o2 : Nat) (h1 : o1 + p1.length ≤ o2) (h2 : o2 + p2.length ≤ bs.length)
    (hbnd : bs.length ≤ 2 ^ 64) :
    (ptsTo base .full (bs.take o1) ∗
     ptsTo (base + BitVec.ofNat 64 o1) .full p1 ∗
     ptsTo (base + BitVec.ofNat 64 (o1 + p1.length)) .full ((bs.drop (o1 + p1.length)).take (o2 - (o1 + p1.length))) ∗
     ptsTo (base + BitVec.ofNat 64 o2) .full p2 ∗
     ptsTo (base + BitVec.ofNat 64 (o2 + p2.length)) .full (bs.drop (o2 + p2.length))) =
      ptsTo base .full (updateSlice (updateSlice bs o1 p1) o2 p2) := by
  let bs1 := updateSlice bs o1 p1
  have hlen1 : bs1.length = bs.length := updateSlice_length (by omega)
  have hlen2 : (updateSlice bs1 o2 p2).length = bs.length := by
    rw [updateSlice_length (by omega), hlen1]
  have hsp := ptsTo_split_disjoint2 base (updateSlice bs1 o2 p2) o1 p1.length o2 p2.length h1
    (by omega) (by omega)
  have ht0 : (updateSlice bs1 o2 p2).take o1 = bs.take o1 := by
    have := updateSlice_slice_disjoint (bs := bs1) (patch := p2) (off := o2) (q := 0) (n := o1)
      (by omega) (Or.inl (by omega))
    simp only [List.drop_zero] at this
    rw [this]
    have := updateSlice_slice_disjoint (bs := bs) (patch := p1) (off := o1) (q := 0) (n := o1)
      (by omega) (Or.inl (by omega))
    simpa using this
  have hm1 : ((updateSlice bs1 o2 p2).drop o1).take p1.length = p1 := by
    rw [updateSlice_slice_disjoint (by omega) (Or.inl h1)]
    exact updateSlice_slice_eq rfl (by omega)
  have hgap : ((updateSlice bs1 o2 p2).drop (o1 + p1.length)).take (o2 - (o1 + p1.length)) =
      (bs.drop (o1 + p1.length)).take (o2 - (o1 + p1.length)) := by
    rw [updateSlice_slice_disjoint (by omega) (Or.inl (by omega))]
    exact updateSlice_slice_disjoint (by omega) (Or.inr (Nat.le_refl _))
  have hm2 : ((updateSlice bs1 o2 p2).drop o2).take p2.length = p2 :=
    updateSlice_slice_eq rfl (by omega)
  have htail : (updateSlice bs1 o2 p2).drop (o2 + p2.length) = bs.drop (o2 + p2.length) := by
    apply List.ext_getElem?; intro j
    rw [List.getElem?_drop, List.getElem?_drop,
        updateSlice_getElem?_outside (by omega) (Or.inr (by omega)),
        updateSlice_getElem?_outside (by omega) (Or.inr (by omega))]
  rw [hsp, ht0, hm1, hgap, hm2, htail]

/-! ### Extended Symbolic Buffer Engine (`ExtBuf`, `stepExtOpsFast`)

Extends `SymBuf` with:
- `word32`: cached read-only 4-byte aligned `.w32` view (for `b256..b260` `m` spills),
- `cache1`: cached single-byte writes from `.w8` and `.w32` stores (for `b301..b302` `ct2`),
- `dirty`: list of written `(off, len)` ranges preserving ALL untouched bytes of `initBs`
  and `chunk16` / `word32` without requiring 16-byte alignment. -/

private def disjointAll : List (Nat × Nat) → Nat → Nat → Bool
  | [], _, _ => true
  | (a, la) :: rest, b, lb => disjointRange a la b lb && disjointAll rest b lb

private theorem disjointAll_true_iff {ds : List (Nat × Nat)} {b lb : Nat} :
    disjointAll ds b lb = true ↔ ∀ p ∈ ds, p.1 + p.2 ≤ b ∨ b + lb ≤ p.1 := by
  induction ds with
  | nil => simp [disjointAll]
  | cons p rest ih =>
      simp only [disjointAll, Bool.and_eq_true, disjointRange, Bool.or_eq_true,
        Nat.ble_eq, List.mem_cons, forall_eq_or_imp, ih]

private structure ExtBuf where
  base : BitVec 64
  len : Nat
  dq : Dfrac := .full
  constBytes : Option (List (BitVec 8)) := none
  initBs : Option (List (BitVec 8)) := none
  chunk16 : Option (Nat → Option (BitVec 128)) := none
  word32 : Option (Nat → Option (BitVec 32)) := none
  word16 : Option (Nat → Option (BitVec 16)) := none
  cache16 : List (Nat × BitVec 128) := []
  cache8 : List (Nat × BitVec 64) := []
  cache1 : List (Nat × BitVec 8) := []
  dirty : List (Nat × Nat) := []

private instance : Inhabited ExtBuf := ⟨{ base := 0#64, len := 0 }⟩

private def extBases (sbufs : List ExtBuf) (i : Nat) : BitVec 64 :=
  match sbufs[i]? with | some sb => sb.base | none => 0#64

private theorem extBases_agree (sbufs : List ExtBuf) :
    ∀ i sb, sbufs[i]? = some sb → sb.base = extBases sbufs i := fun i sb h => by
  simp [extBases, h]

private def ExtBuf.Matches (sb : ExtBuf) (cell : BufCell) : Prop :=
  ∃ bs : List (BitVec 8),
    cell = .init sb.base sb.dq bs ∧ bs.length = sb.len ∧ sb.len ≤ 2 ^ 64 ∧
    (∀ cb, sb.constBytes = some cb → bs = cb) ∧
    (∀ bs0, sb.initBs = some bs0 →
      ∀ i < sb.len, (∀ p ∈ sb.dirty, ¬(p.1 ≤ i ∧ i < p.1 + p.2)) → bs[i]? = bs0[i]?) ∧
    (∀ off v, lookupNat sb.cache16 off = some v →
      off % 16 = 0 ∧ off + 16 ≤ sb.len ∧ (bs.drop off).take 16 = Val.encodeLE .w128 (.v128 v)) ∧
    (∀ off v, lookupNat sb.cache8 off = some v →
      off % 8 = 0 ∧ off + 8 ≤ sb.len ∧ (bs.drop off).take 8 = Val.encodeLE .w64 (.int .w64 v)) ∧
    (∀ off b, lookupNat sb.cache1 off = some b →
      off < sb.len ∧ bs[off]? = some b) ∧
    (∀ f k v, sb.chunk16 = some f → f k = some v →
      lookupNat sb.cache16 (16 * k) = none →
      (∀ p ∈ sb.dirty, p.1 + p.2 ≤ 16 * k ∨ 16 * k + 16 ≤ p.1) →
      16 * k + 16 ≤ sb.len →
      (bs.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 v)) ∧
    (∀ g off v, sb.word32 = some g → g off = some v →
      (∀ p ∈ sb.dirty, p.1 + p.2 ≤ off ∨ off + 4 ≤ p.1) →
      off + 4 ≤ sb.len →
      (bs.drop off).take 4 = Val.encodeLE .w32 (.int .w32 v)) ∧
    (∀ g off v, sb.word16 = some g → g off = some v →
      (∀ p ∈ sb.dirty, p.1 + p.2 ≤ off ∨ off + 2 ≤ p.1) →
      off + 2 ≤ sb.len →
      (bs.drop off).take 2 = Val.encodeLE .w16 (.int .w16 v))

private def ExtBufsMatch (sbufs : List ExtBuf) (m : BufMem) : Prop :=
  m.length = sbufs.length ∧
  ∀ (i : Nat) (sb : ExtBuf), sbufs[i]? = some sb → ∃ c, m[i]? = some c ∧ sb.Matches c

private theorem extBufsMatch_nil : ExtBufsMatch [] [] := ⟨rfl, fun _ _ h => nomatch h⟩

private theorem extBufsMatch_cons {sb : ExtBuf} {sbufs : List ExtBuf} {c : BufCell} {m : BufMem}
    (hHead : sb.Matches c) (hTail : ExtBufsMatch sbufs m) :
    ExtBufsMatch (sb :: sbufs) (c :: m) :=
  ⟨by simp [hTail.1], fun i sb' h => by cases i with
    | zero => simp at h; subst h; exact ⟨c, rfl, hHead⟩
    | succ n => exact hTail.2 n sb' h⟩

private theorem extBufsMatch_nil_elim {m : BufMem} (h : ExtBufsMatch [] m) : m = [] :=
  List.eq_nil_of_length_eq_zero h.1

private theorem extBufsMatch_cons_elim {sb : ExtBuf} {sbufs : List ExtBuf} {m : BufMem}
    (h : ExtBufsMatch (sb :: sbufs) m) :
    ∃ c rest, m = c :: rest ∧ sb.Matches c ∧ ExtBufsMatch sbufs rest := by
  cases m with
  | nil => cases h.1
  | cons c rest =>
      have ⟨c0, h0, hM0⟩ := h.2 0 sb rfl; cases h0
      exact ⟨c, rest, rfl, hM0, Nat.succ.inj h.1, fun i sb' hi => h.2 (i + 1) sb' hi⟩

private theorem ExtBuf.Matches.init_const {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hB : bs.length ≤ 2 ^ 64) :
    ExtBuf.Matches
      { base := base, len := bs.length, dq := dq, constBytes := some bs, initBs := some bs }
      (.init base dq bs) :=
  ⟨bs, rfl, rfl, hB, (fun _ h => by cases h; rfl), (fun _ h _ _ _ => by cases h; rfl),
   (fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h),
   (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩

private theorem ExtBuf.Matches.init_ro_w16 {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {w16 : Nat → Option (BitVec 16)}
    (hB : bs.length ≤ 2 ^ 64)
    (hW16 : ∀ off v, w16 off = some v → off + 2 ≤ bs.length →
      (bs.drop off).take 2 = Val.encodeLE .w16 (.int .w16 v)) :
    ExtBuf.Matches
      { base := base, len := bs.length, dq := dq, initBs := some bs, word16 := some w16 }
      (.init base dq bs) :=
  ⟨bs, rfl, rfl, hB, (fun _ h => by cases h), (fun _ h _ _ _ => by cases h; rfl),
   (fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h),
   (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h),
   (fun g off v hg hv _ hlt => by cases hg; exact hW16 off v hv hlt)⟩

private theorem ExtBuf.Matches.init_stack {base : BitVec 64} {bs : List (BitVec 8)}
    {ch : Option (Nat → Option (BitVec 128))} {w32 : Option (Nat → Option (BitVec 32))}
    (hB : bs.length ≤ 2 ^ 64)
    (hCh : ∀ f k v, ch = some f → f k = some v → 16 * k + 16 ≤ bs.length →
      (bs.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 v))
    (hW32 : ∀ g off v, w32 = some g → g off = some v → off + 4 ≤ bs.length →
      (bs.drop off).take 4 = Val.encodeLE .w32 (.int .w32 v)) :
    ExtBuf.Matches
      { base := base, len := bs.length, dq := .full, initBs := some bs,
        chunk16 := ch, word32 := w32 }
      (.init base .full bs) :=
  ⟨bs, rfl, rfl, hB, (fun _ h => by cases h), (fun _ h _ _ _ => by cases h; rfl),
   (fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h),
   (fun f k v hf hv _ _ hlt => hCh f k v hf hv hlt),
   (fun g off v hg hv _ hlt => hW32 g off v hg hv hlt),
   (fun _ _ _ h => by cases h)⟩

private def extBufLoad (sb : ExtBuf) (w : MemW) (off : Nat) : Option Val :=
  if Nat.ble (off + w.bytes) sb.len then
    let fromConst := sb.constBytes.map fun cb => Val.decodeLE w ((cb.drop off).take w.bytes)
    match w with
    | .w128 =>
        if Nat.beq (off % 16) 0 then
          match lookupNat sb.cache16 off with
          | some v => some (.v128 v)
          | none =>
              if disjointAll sb.dirty off 16 then
                match sb.chunk16.bind (fun f => f (off / 16)) with
                | some v => some (.v128 v)
                | none => fromConst
              else fromConst
        else fromConst
    | .w64 =>
        if Nat.beq (off % 8) 0 then
          match lookupNat sb.cache8 off with
          | some v => some (.int .w64 v)
          | none => fromConst
        else fromConst
    | .w32 =>
        if disjointAll sb.dirty off 4 then
          match sb.word32.bind (fun g => g off) with
          | some v => some (.int .w32 v)
          | none => fromConst
        else fromConst
    | .w16 =>
        if disjointAll sb.dirty off 2 then
          match sb.word16.bind (fun g => g off) with
          | some v => some (.int .w16 v)
          | none => fromConst
        else fromConst
    | .w8 => fromConst
  else none

private def filterEmpty {α : Type} (p : α → Bool) (xs : List α) : List α :=
  match xs with | [] => [] | _ => xs.filter p

private theorem filterEmpty_eq {α : Type} (p : α → Bool) (xs : List α) :
    filterEmpty p xs = xs.filter p := by
  cases xs <;> rfl

private def extBufStore (sb : ExtBuf) (w : MemW) (off : Nat) (sval : SymVal) : Option ExtBuf :=
  if isDfracFull sb.dq && Nat.ble (off + w.bytes) sb.len then
    let dirty' := (off, w.bytes) :: sb.dirty
    match w, sval with
    | .w128, .val (.v128 v) =>
        if Nat.beq (off % 16) 0 then
          some { sb with
            constBytes := none,
            cache16 := (off, v) :: sb.cache16,
            cache8 := filterEmpty (fun p => disjointRange p.1 8 off 16) sb.cache8,
            cache1 := filterEmpty (fun p => disjointRange p.1 1 off 16) sb.cache1,
            dirty := dirty' }
        else
          some { sb with
            constBytes := none,
            cache16 := filterEmpty (fun p => disjointRange p.1 16 off 16) sb.cache16,
            cache8 := filterEmpty (fun p => disjointRange p.1 8 off 16) sb.cache8,
            cache1 := filterEmpty (fun p => disjointRange p.1 1 off 16) sb.cache1,
            dirty := dirty' }
    | .w64, .val (.int .w64 v) =>
        if Nat.beq (off % 8) 0 then
          some { sb with
            constBytes := none,
            cache16 := filterEmpty (fun p => disjointRange p.1 16 off 8) sb.cache16,
            cache8 := (off, v) :: sb.cache8,
            cache1 := filterEmpty (fun p => disjointRange p.1 1 off 8) sb.cache1,
            dirty := dirty' }
        else
          some { sb with
            constBytes := none,
            cache16 := filterEmpty (fun p => disjointRange p.1 16 off 8) sb.cache16,
            cache8 := filterEmpty (fun p => disjointRange p.1 8 off 8) sb.cache8,
            cache1 := filterEmpty (fun p => disjointRange p.1 1 off 8) sb.cache1,
            dirty := dirty' }
    | .w8, .val (.int .w8 b) =>
        some { sb with
          constBytes := none,
          cache16 := filterEmpty (fun p => disjointRange p.1 16 off 1) sb.cache16,
          cache8 := filterEmpty (fun p => disjointRange p.1 8 off 1) sb.cache8,
          cache1 := (off, b) :: sb.cache1, dirty := dirty' }
    | .w32, .val (.int .w32 v) =>
        let bs := Val.encodeLE .w32 (.int .w32 v)
        let b0 := bs.getD 0 0#8
        let b1 := bs.getD 1 0#8
        let b2 := bs.getD 2 0#8
        let b3 := bs.getD 3 0#8
        some { sb with
          constBytes := none,
          cache16 := filterEmpty (fun p => disjointRange p.1 16 off 4) sb.cache16,
          cache8 := filterEmpty (fun p => disjointRange p.1 8 off 4) sb.cache8,
          cache1 := (off, b0) :: (off + 1, b1) :: (off + 2, b2) :: (off + 3, b3) :: sb.cache1,
          dirty := dirty' }
    | _, _ =>
        some { sb with
          constBytes := none,
          cache16 := filterEmpty (fun p => disjointRange p.1 16 off w.bytes) sb.cache16,
          cache8 := filterEmpty (fun p => disjointRange p.1 8 off w.bytes) sb.cache8,
          cache1 := filterEmpty (fun p => disjointRange p.1 1 off w.bytes) sb.cache1,
          dirty := dirty' }
  else none

private def stepExtOp (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (op : Op) (senv : List SymVal) (sbufs : List ExtBuf) : Option (List SymVal × List ExtBuf) :=
  match op with
  | .pure p argVars =>
      (stepMlKemPure symMap allocaMap p (argVars.map (symEnvGet senv))).map fun sv => (sv :: senv, sbufs)
  | .assert condVar =>
      match symEnvGet senv condVar with | .val (.bool true) => some (senv, sbufs) | _ => none
  | .isaRaw id argVars =>
      (extractVals (argVars.map (symEnvGet senv))).bind fun vals =>
        (evalMlKemRaw id vals).map fun outs => (outs.reverse.map .val ++ senv, sbufs)
  | .load w addrVar =>
      match symEnvGet senv addrVar with
      | .ptr i off => (sbufs[i]?).bind fun sb => (extBufLoad sb w off).map fun v => (.val v :: senv, sbufs)
      | _ => none
  | .store w addrVar valVar =>
      match symEnvGet senv addrVar with
      | .ptr i off =>
          let sv := match symEnvGet senv valVar with
            | .ptr j o => match sbufs[j]? with
                | some sbj => .val (.int .w64 (sbj.base + BitVec.ofNat 64 o))
                | none => .ptr j o
            | v => v
          (sbufs[i]?).bind fun sb => (extBufStore sb w off sv).map fun sb' => (senv, sbufs.set i sb')
      | _ => none
  | _ => none

private def stepExtOpsFast (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal) :
    List Op → List SymVal → List ExtBuf → Option (List SymVal × List ExtBuf)
  | [], senv, sbufs => some (senv, sbufs)
  | op :: rest, senv, sbufs =>
      match stepExtOp symMap allocaMap op senv sbufs with
      | none => none
      | some (senv', sbufs') =>
          match op with
          | .store _ _ _ =>
              match sbufs' with
              | ⟨base, len, dq, cb, ib, ch, w32, w16, c16, c8, c1, d⟩ :: btl =>
                  match c8, c1 with
                  | [], [] => stepExtOpsFast symMap allocaMap rest senv'
                      (⟨base, len, dq, cb, ib, ch, w32, w16, c16, [], [], d⟩ :: btl)
                  | _, _ => stepExtOpsFast symMap allocaMap rest senv'
                      (⟨base, len, dq, cb, ib, ch, w32, w16, c16, c8, c1, d⟩ :: btl)
              | [] => stepExtOpsFast symMap allocaMap rest senv' []
          | _ =>
              match senv' with
              | .val v :: tl => stepExtOpsFast symMap allocaMap rest (.val v :: tl) sbufs'
              | .ptr i o :: tl => stepExtOpsFast symMap allocaMap rest (.ptr i o :: tl) sbufs'
              | sv :: tl => stepExtOpsFast symMap allocaMap rest (sv :: tl) sbufs'
              | [] => stepExtOpsFast symMap allocaMap rest [] sbufs'

private theorem stepExtOpsFast_cons (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (op : Op) (rest : List Op) (senv : List SymVal) (sbufs : List ExtBuf) :
    stepExtOpsFast symMap allocaMap (op :: rest) senv sbufs =
      (stepExtOp symMap allocaMap op senv sbufs).bind fun p =>
        stepExtOpsFast symMap allocaMap rest p.1 p.2 := by
  simp only [stepExtOpsFast]
  cases stepExtOp symMap allocaMap op senv sbufs with
  | none => rfl
  | some p =>
      rcases p with ⟨e, b⟩
      cases op with
      | store _ _ _ =>
          cases b with
          | nil => rfl
          | cons b0 btl =>
              rcases b0 with ⟨base, len, dq, cb, ib, ch, w32, w16, c16, c8, c1, d⟩
              cases c8 <;> cases c1 <;> rfl
      | _ =>
          cases e with
          | nil => rfl
          | cons sv tl => cases sv <;> rfl

private theorem lookupNat_filter_key {α : Type} {xs : List (Nat × α)} {p : Nat → Bool}
    {k : Nat} {v : α} (h : lookupNat (xs.filter fun q => p q.1) k = some v) :
    lookupNat xs k = some v ∧ p k = true := by
  induction xs with
  | nil => simp [lookupNat] at h
  | cons hd tl ih =>
      simp only [List.filter_cons] at h
      by_cases hp : p hd.1 = true
      · simp only [hp, ↓reduceIte] at h
        simp only [lookupNat] at h ⊢
        by_cases heq : Nat.beq hd.1 k = true
        · simp only [heq, ↓reduceIte] at h ⊢
          have hk : hd.1 = k := Nat.eq_of_beq_eq_true heq
          exact ⟨h, hk ▸ hp⟩
        · simp only [heq] at h ⊢
          exact ih h
      · simp only [hp] at h
        obtain ⟨hLk, hPk⟩ := ih h
        have hne : Nat.beq hd.1 k ≠ true := fun heq => hp ((Nat.eq_of_beq_eq_true heq) ▸ hPk)
        simp only [lookupNat, hne]
        exact ⟨hLk, hPk⟩

private theorem lookupNat_filter_key_none {α : Type} {xs : List (Nat × α)} {p : Nat → Bool}
    {k : Nat} (hPk : p k = true) (h : lookupNat (xs.filter fun q => p q.1) k = none) :
    lookupNat xs k = none := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      simp only [List.filter_cons] at h
      by_cases hp : p hd.1 = true
      · simp only [hp, ↓reduceIte] at h
        simp only [lookupNat] at h ⊢
        by_cases heq : Nat.beq hd.1 k = true
        · simp only [heq, ↓reduceIte] at h; cases h
        · simp only [heq] at h ⊢; exact ih h
      · simp only [hp] at h
        have hne : Nat.beq hd.1 k ≠ true := fun heq => hp ((Nat.eq_of_beq_eq_true heq) ▸ hPk)
        simp only [lookupNat, hne]
        exact ih h

private theorem sub_add_ofNat_toNat {base : BitVec 64} {off : Nat} (h : off < 2 ^ 64) :
    ((base + BitVec.ofNat 64 off) - base).toNat = off := by
  have h1 : (base + BitVec.ofNat 64 off) - base = BitVec.ofNat 64 off := by bv_solve
  rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem extBufLoad_sound {sb : ExtBuf} {c : BufCell} {w : MemW} {off : Nat} {v : Val}
    (hM : sb.Matches c) (hLd : extBufLoad sb w off = some v) :
    c.read (sb.base + BitVec.ofNat 64 off) w = some v := by
  rcases hM with ⟨bs, hCell, hLen, hBnd, hConst, _, hC16, hC8, _, hCh16, hW32, hW16⟩
  subst hCell
  unfold extBufLoad at hLd
  split at hLd
  · rename_i hLe
    have hRange : off + w.bytes ≤ sb.len := Nat.le_of_ble_eq_true hLe
    have hOffLt : off < 2 ^ 64 := by have := w.bytes_pos; omega
    have hRead : BufCell.read (.init sb.base sb.dq bs) (sb.base + BitVec.ofNat 64 off) w =
        some (Val.decodeLE w ((bs.drop off).take w.bytes)) := by
      simp only [BufCell.read, sub_add_ofNat_toNat hOffLt, hLen, hBnd, hRange, and_self, ↓reduceIte]
    rw [hRead]
    congr 1
    have fromConst_eq : ∀ (hC : (sb.constBytes.map fun cb => Val.decodeLE w ((cb.drop off).take w.bytes)) = some v),
        Val.decodeLE w ((bs.drop off).take w.bytes) = v := by
      intro hC
      cases hcb : sb.constBytes with
      | none => simp [hcb] at hC
      | some cb =>
          simp only [hcb, Option.map_some, Option.some.injEq] at hC
          rw [hConst cb hcb, hC]
    cases w with
    | w128 =>
        dsimp only at hLd
        split at hLd
        · rename_i hMod
          have hMod0 : off % 16 = 0 := Nat.eq_of_beq_eq_true hMod
          cases hLk : lookupNat sb.cache16 off with
          | some x =>
              rw [hLk] at hLd; cases hLd
              have hEq := (hC16 off x hLk).2.2
              rw [hEq]; exact Val.decodeLE_encodeLE .w128 rfl
          | none =>
              rw [hLk] at hLd; dsimp only at hLd
              split at hLd
              · rename_i hDisj
                cases hCh : sb.chunk16.bind (fun f => f (off / 16)) with
                | some x =>
                    rw [hCh] at hLd; cases hLd
                    cases hCf : sb.chunk16 with
                    | none => simp [hCf] at hCh
                    | some f =>
                        simp only [hCf, Option.bind_some] at hCh
                        have hOff16 : 16 * (off / 16) = off := by omega
                        have hLk' : lookupNat sb.cache16 (16 * (off / 16)) = none := by rwa [hOff16]
                        have hDisj' : ∀ p ∈ sb.dirty, p.1 + p.2 ≤ 16 * (off / 16) ∨ 16 * (off / 16) + 16 ≤ p.1 := by
                          rw [hOff16]; exact disjointAll_true_iff.mp hDisj
                        have hEq := hCh16 f (off / 16) x hCf hCh hLk' hDisj' (by simp [MemW.bytes] at hRange; omega)
                        rw [hOff16] at hEq; rw [show MemW.w128.bytes = 16 from rfl, hEq]
                        exact Val.decodeLE_encodeLE .w128 rfl
                | none => rw [hCh] at hLd; exact fromConst_eq hLd
              · exact fromConst_eq hLd
        · exact fromConst_eq hLd
    | w64 =>
        dsimp only at hLd
        split at hLd
        · cases hLk : lookupNat sb.cache8 off with
          | some x =>
              rw [hLk] at hLd; cases hLd
              have hEq := (hC8 off x hLk).2.2
              rw [hEq]; exact Val.decodeLE_encodeLE .w64 rfl
          | none => rw [hLk] at hLd; exact fromConst_eq hLd
        · exact fromConst_eq hLd
    | w32 =>
        dsimp only at hLd
        split at hLd
        · rename_i hDisj
          cases hW : sb.word32.bind (fun g => g off) with
          | some x =>
              rw [hW] at hLd; cases hLd
              cases hWg : sb.word32 with
              | none => simp [hWg] at hW
              | some g =>
                  simp only [hWg, Option.bind_some] at hW
                  have hEq := hW32 g off x hWg hW (disjointAll_true_iff.mp hDisj) hRange
                  rw [hEq]; exact Val.decodeLE_encodeLE .w32 rfl
          | none => rw [hW] at hLd; exact fromConst_eq hLd
        · exact fromConst_eq hLd
    | w16 =>
        dsimp only at hLd
        split at hLd
        · rename_i hDisj
          cases hW : sb.word16.bind (fun g => g off) with
          | some x =>
              rw [hW] at hLd; cases hLd
              cases hWg : sb.word16 with
              | none => simp [hWg] at hW
              | some g =>
                  simp only [hWg, Option.bind_some] at hW
                  have hEq := hW16 g off x hWg hW (disjointAll_true_iff.mp hDisj) hRange
                  rw [hEq]; exact Val.decodeLE_encodeLE .w16 rfl
          | none => rw [hW] at hLd; exact fromConst_eq hLd
        · exact fromConst_eq hLd
    | w8 => exact fromConst_eq hLd
  · cases hLd

private theorem extBufStore_base {sb sb' : ExtBuf} {w : MemW} {off : Nat} {sv : SymVal}
    (h : extBufStore sb w off sv = some sb') : sb'.base = sb.base := by
  unfold extBufStore at h
  split at h
  · split at h <;> first | (split at h <;> cases h <;> rfl) | (cases h; rfl)
  · cases h

private theorem extBufStore_sound {bases : Nat → BitVec 64} {sb sb' : ExtBuf} {c : BufCell}
    {w : MemW} {off : Nat} {sv : SymVal}
    (hM : sb.Matches c) (hSt : extBufStore sb w off sv = some sb') :
    ∃ c', c.write (sb.base + BitVec.ofNat 64 off) w (sv.eval bases) = some [c'] ∧ sb'.Matches c' := by
  rcases hM with ⟨bs, hCell, hLen, hBnd, _, hInit, hC16, hC8, hC1, hCh16, hW32, hW16⟩
  subst hCell
  unfold extBufStore at hSt
  simp only [filterEmpty_eq] at hSt
  split at hSt
  · rename_i hCond
    simp only [Bool.and_eq_true] at hCond
    have hDq : sb.dq = .full := by
      unfold isDfracFull at hCond
      split at hCond
      · assumption
      · cases hCond.1
    have hRange : off + w.bytes ≤ sb.len := Nat.le_of_ble_eq_true hCond.2
    have hOffLt : off < 2 ^ 64 := by have := w.bytes_pos; omega
    let patch := Val.encodeLE w (sv.eval bases)
    have hPatchLen : patch.length = w.bytes := Val.encodeLE_length w (sv.eval bases)
    let bs' := updateSlice bs off patch
    have hWr : BufCell.write (.init sb.base sb.dq bs) (sb.base + BitVec.ofNat 64 off) w (sv.eval bases) =
        some [.init sb.base sb.dq bs'] := by
      rw [hDq]
      simp only [BufCell.write, sub_add_ofNat_toNat hOffLt, hLen, hBnd, hRange, and_self, ↓reduceIte]
      rfl
    refine ⟨.init sb.base sb.dq bs', hWr, ?_⟩
    have hLen' : bs'.length = sb.len := by rw [updateSlice_length (by omega), hLen]
    have hInit' : ∀ bs0, sb.initBs = some bs0 →
        ∀ i < sb.len, (∀ p ∈ ((off, w.bytes) :: sb.dirty), ¬(p.1 ≤ i ∧ i < p.1 + p.2)) →
          bs'[i]? = bs0[i]? := by
      intro bs0 h0 i hi hOut
      have hHead := hOut (off, w.bytes) (List.mem_cons_self ..)
      have hTail : ∀ p ∈ sb.dirty, ¬(p.1 ≤ i ∧ i < p.1 + p.2) :=
        fun p hp => hOut p (List.mem_cons_of_mem _ hp)
      rw [updateSlice_getElem?_outside (by omega) (by omega)]
      exact hInit bs0 h0 i hi hTail
    have hF16 : ∀ q v, lookupNat (sb.cache16.filter (fun p => disjointRange p.1 16 off w.bytes)) q = some v →
        q % 16 = 0 ∧ q + 16 ≤ sb.len ∧ (bs'.drop q).take 16 = Val.encodeLE .w128 (.v128 v) := by
      intro q v hLk
      obtain ⟨hOld, hDisj⟩ := lookupNat_filter_key (p := fun k => disjointRange k 16 off w.bytes) hLk
      obtain ⟨hMod, hQ, hEq⟩ := hC16 q v hOld
      simp only [disjointRange, Bool.or_eq_true, Nat.ble_eq] at hDisj
      refine ⟨hMod, hQ, ?_⟩
      rw [updateSlice_slice_disjoint (by omega) (by omega), hEq]
    have hF8 : ∀ q v, lookupNat (sb.cache8.filter (fun p => disjointRange p.1 8 off w.bytes)) q = some v →
        q % 8 = 0 ∧ q + 8 ≤ sb.len ∧ (bs'.drop q).take 8 = Val.encodeLE .w64 (.int .w64 v) := by
      intro q v hLk
      obtain ⟨hOld, hDisj⟩ := lookupNat_filter_key (p := fun k => disjointRange k 8 off w.bytes) hLk
      obtain ⟨hMod, hQ, hEq⟩ := hC8 q v hOld
      simp only [disjointRange, Bool.or_eq_true, Nat.ble_eq] at hDisj
      refine ⟨hMod, hQ, ?_⟩
      rw [updateSlice_slice_disjoint (by omega) (by omega), hEq]
    have hF1 : ∀ q b, lookupNat (sb.cache1.filter (fun p => disjointRange p.1 1 off w.bytes)) q = some b →
        q < sb.len ∧ bs'[q]? = some b := by
      intro q b hLk
      obtain ⟨hOld, hDisj⟩ := lookupNat_filter_key (p := fun k => disjointRange k 1 off w.bytes) hLk
      obtain ⟨hQ, hEq⟩ := hC1 q b hOld
      simp only [disjointRange, Bool.or_eq_true, Nat.ble_eq] at hDisj
      refine ⟨hQ, ?_⟩
      rw [updateSlice_getElem?_outside (by omega) (by omega), hEq]
    have hW32' : ∀ g q v, sb.word32 = some g → g q = some v →
        (∀ p ∈ ((off, w.bytes) :: sb.dirty), p.1 + p.2 ≤ q ∨ q + 4 ≤ p.1) →
        q + 4 ≤ sb.len → (bs'.drop q).take 4 = Val.encodeLE .w32 (.int .w32 v) := by
      intro g q v hg hv hDisj hQ
      have hHead := hDisj (off, w.bytes) (List.mem_cons_self ..)
      have hTail : ∀ p ∈ sb.dirty, p.1 + p.2 ≤ q ∨ q + 4 ≤ p.1 :=
        fun p hp => hDisj p (List.mem_cons_of_mem _ hp)
      rw [updateSlice_slice_disjoint (by omega) (by omega)]
      exact hW32 g q v hg hv hTail hQ
    have hW16' : ∀ g q v, sb.word16 = some g → g q = some v →
        (∀ p ∈ ((off, w.bytes) :: sb.dirty), p.1 + p.2 ≤ q ∨ q + 2 ≤ p.1) →
        q + 2 ≤ sb.len → (bs'.drop q).take 2 = Val.encodeLE .w16 (.int .w16 v) := by
      intro g q v hg hv hDisj hQ
      have hHead := hDisj (off, w.bytes) (List.mem_cons_self ..)
      have hTail : ∀ p ∈ sb.dirty, p.1 + p.2 ≤ q ∨ q + 2 ≤ p.1 :=
        fun p hp => hDisj p (List.mem_cons_of_mem _ hp)
      rw [updateSlice_slice_disjoint (by omega) (by omega)]
      exact hW16 g q v hg hv hTail hQ
    have hCh16_base : ∀ (c16' : List (Nat × BitVec 128)),
        (∀ k, lookupNat c16' (16 * k) = none →
          (off + w.bytes ≤ 16 * k ∨ 16 * k + 16 ≤ off) → lookupNat sb.cache16 (16 * k) = none) →
        ∀ f k v, sb.chunk16 = some f → f k = some v → lookupNat c16' (16 * k) = none →
          (∀ p ∈ ((off, w.bytes) :: sb.dirty), p.1 + p.2 ≤ 16 * k ∨ 16 * k + 16 ≤ p.1) →
          16 * k + 16 ≤ sb.len → (bs'.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 v) := by
      intro c16' hMiss f k v hf hv hLk hDisj hK
      have hHead := hDisj (off, w.bytes) (List.mem_cons_self ..)
      have hTail : ∀ p ∈ sb.dirty, p.1 + p.2 ≤ 16 * k ∨ 16 * k + 16 ≤ p.1 :=
        fun p hp => hDisj p (List.mem_cons_of_mem _ hp)
      rw [updateSlice_slice_disjoint (by omega) (by omega)]
      exact hCh16 f k v hf hv (hMiss k hLk hHead) hTail hK
    have hMissF16 : ∀ k, lookupNat (sb.cache16.filter (fun p => disjointRange p.1 16 off w.bytes)) (16 * k) = none →
        (off + w.bytes ≤ 16 * k ∨ 16 * k + 16 ≤ off) → lookupNat sb.cache16 (16 * k) = none := by
      intro k hLk hDisj
      exact lookupNat_filter_key_none (p := fun q => disjointRange q 16 off w.bytes)
        (by simp only [disjointRange, Bool.or_eq_true, Nat.ble_eq]; omega) hLk
    split at hSt
    · rename_i v
      split at hSt
      · rename_i hMod
        cases hSt
        have hMod0 : off % 16 = 0 := Nat.eq_of_beq_eq_true hMod
        refine ⟨bs', rfl, hLen', hBnd, (fun _ h => by cases h), hInit', ?_, hF8, hF1, ?_, hW32', hW16'⟩
        · intro q u hLk
          simp only [lookupNat] at hLk
          by_cases hq : Nat.beq off q = true
          · simp only [hq, ↓reduceIte] at hLk; cases hLk
            have hEq : off = q := Nat.eq_of_beq_eq_true hq
            subst hEq
            exact ⟨hMod0, hRange, updateSlice_slice_eq hPatchLen (by simp [MemW.bytes] at hRange; omega)⟩
          · simp only [hq] at hLk
            obtain ⟨hM, hQ, hEq⟩ := hC16 q u hLk
            have hqne : q ≠ off := fun h => hq (by simp [h])
            have hdisj : q + 16 ≤ off ∨ off + 16 ≤ q := by omega
            refine ⟨hM, hQ, ?_⟩
            rw [updateSlice_slice_disjoint (by omega) (by simp only [hPatchLen, MemW.bytes]; exact hdisj), hEq]
        · refine hCh16_base _ (fun k hLk hDisj => ?_)
          have hne : Nat.beq off (16 * k) ≠ true := fun h => by
            have := Nat.eq_of_beq_eq_true h; simp [MemW.bytes] at hDisj; omega
          simp only [lookupNat, hne] at hLk
          exact hLk
      · cases hSt
        exact ⟨bs', rfl, hLen', hBnd, (fun _ h => by cases h), hInit', hF16, hF8, hF1,
               hCh16_base _ hMissF16, hW32', hW16'⟩
    · rename_i v
      split at hSt
      · rename_i hMod
        cases hSt
        have hMod0 : off % 8 = 0 := Nat.eq_of_beq_eq_true hMod
        refine ⟨bs', rfl, hLen', hBnd, (fun _ h => by cases h), hInit', hF16, ?_, hF1,
                hCh16_base _ hMissF16, hW32', hW16'⟩
        intro q u hLk
        simp only [lookupNat] at hLk
        by_cases hq : Nat.beq off q = true
        · simp only [hq, ↓reduceIte] at hLk; cases hLk
          have hEq : off = q := Nat.eq_of_beq_eq_true hq
          subst hEq
          exact ⟨hMod0, hRange, updateSlice_slice_eq hPatchLen (by simp [MemW.bytes] at hRange; omega)⟩
        · simp only [hq] at hLk
          obtain ⟨hM, hQ, hEq⟩ := hC8 q u hLk
          have hqne : q ≠ off := fun h => hq (by simp [h])
          have hdisj : q + 8 ≤ off ∨ off + 8 ≤ q := by omega
          refine ⟨hM, hQ, ?_⟩
          rw [updateSlice_slice_disjoint (by omega) (by simp only [hPatchLen, MemW.bytes]; exact hdisj), hEq]
      · cases hSt
        exact ⟨bs', rfl, hLen', hBnd, (fun _ h => by cases h), hInit', hF16, hF8, hF1,
               hCh16_base _ hMissF16, hW32', hW16'⟩
    · rename_i b
      cases hSt
      refine ⟨bs', rfl, hLen', hBnd, (fun _ h => by cases h), hInit', hF16, hF8, ?_,
              hCh16_base _ hMissF16, hW32', hW16'⟩
      intro q x hLk
      simp only [lookupNat] at hLk
      by_cases hq : Nat.beq off q = true
      · simp only [hq, ↓reduceIte] at hLk; cases hLk
        have hEq : off = q := Nat.eq_of_beq_eq_true hq; subst hEq
        refine ⟨by simp [MemW.bytes] at hRange; dsimp only; omega, ?_⟩
        have hSl := updateSlice_slice_eq (bs := bs) (patch := patch) (off := off) (n := 1)
          hPatchLen (by simp [MemW.bytes] at hRange; omega)
        have hAt0 := congrArg (fun l => l[0]?) hSl
        simp only [List.getElem?_take_of_lt (by decide : 0 < 1), List.getElem?_drop, Nat.add_zero] at hAt0
        have hpEq : patch = [b] := rfl
        rw [hpEq] at hAt0
        exact hAt0
      · simp only [hq] at hLk
        obtain ⟨hQ, hEq⟩ := hC1 q x hLk
        have hqne : q ≠ off := fun h => hq (by simp [h])
        refine ⟨hQ, ?_⟩
        rw [updateSlice_getElem?_outside (by omega) (by simp [hPatchLen, MemW.bytes]; omega), hEq]
    · rename_i v
      cases hSt
      refine ⟨bs', rfl, hLen', hBnd, (fun _ h => by cases h), hInit', hF16, hF8, ?_,
              hCh16_base _ hMissF16, hW32', hW16'⟩
      have hSl := updateSlice_slice_eq (bs := bs) (patch := patch) (off := off) (n := 4)
        hPatchLen (by simp [MemW.bytes] at hRange; omega)
      have hByte : ∀ j < 4, bs'[off + j]? = some (patch.getD j 0#8) := by
        intro j hj
        have hAt := congrArg (fun l => l[j]?) hSl
        simp only [List.getElem?_take_of_lt hj, List.getElem?_drop] at hAt
        rw [hAt]
        have hlt : j < patch.length := by simp [MemW.bytes] at hPatchLen; omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      intro q x hLk
      simp only [lookupNat] at hLk
      by_cases h0 : Nat.beq off q = true
      · simp only [h0, ↓reduceIte] at hLk; cases hLk
        have hEq : off = q := Nat.eq_of_beq_eq_true h0; subst hEq
        exact ⟨by simp [MemW.bytes] at hRange; dsimp only; omega, by simpa [patch, SymVal.eval] using hByte 0 (by decide)⟩
      · simp only [h0] at hLk
        by_cases h1 : Nat.beq (off + 1) q = true
        · simp only [h1, ↓reduceIte] at hLk; cases hLk
          have hEq : off + 1 = q := Nat.eq_of_beq_eq_true h1; subst hEq
          exact ⟨by simp [MemW.bytes] at hRange; dsimp only; omega, by simpa [patch, SymVal.eval] using hByte 1 (by decide)⟩
        · simp only [h1] at hLk
          by_cases h2 : Nat.beq (off + 2) q = true
          · simp only [h2, ↓reduceIte] at hLk; cases hLk
            have hEq : off + 2 = q := Nat.eq_of_beq_eq_true h2; subst hEq
            exact ⟨by simp [MemW.bytes] at hRange; dsimp only; omega, by simpa [patch, SymVal.eval] using hByte 2 (by decide)⟩
          · simp only [h2] at hLk
            by_cases h3 : Nat.beq (off + 3) q = true
            · simp only [h3, ↓reduceIte] at hLk; cases hLk
              have hEq : off + 3 = q := Nat.eq_of_beq_eq_true h3; subst hEq
              exact ⟨by simp [MemW.bytes] at hRange; dsimp only; omega, by simpa [patch, SymVal.eval] using hByte 3 (by decide)⟩
            · simp only [h3] at hLk
              obtain ⟨hQ, hEq⟩ := hC1 q x hLk
              have hne0 : q ≠ off := fun h => h0 (by simp [h])
              have hne1 : q ≠ off + 1 := fun h => h1 (by simp [h])
              have hne2 : q ≠ off + 2 := fun h => h2 (by simp [h])
              have hne3 : q ≠ off + 3 := fun h => h3 (by simp [h])
              refine ⟨hQ, ?_⟩
              rw [updateSlice_getElem?_outside (by omega) (by simp [hPatchLen, MemW.bytes]; omega), hEq]
    · cases hSt
      exact ⟨bs', rfl, hLen', hBnd, (fun _ h => by cases h), hInit', hF16, hF8, hF1,
             hCh16_base _ hMissF16, hW32', hW16'⟩
  · cases hSt

private theorem stepMlKemPure_sound {bases : Nat → BitVec 64} {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {p : CorePureOp} {senv : List SymVal} {argVars : List VarId} {sv : SymVal}
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepMlKemPure symMap allocaMap p (argVars.map (symEnvGet senv)) = some sv) :
    evalCorePureOp symAddr ab tls p (envGetList (senv.map (SymVal.eval bases)) argVars) =
      sv.eval bases := by
  have hOps : stepMlKemOps symMap allocaMap [.pure p argVars] senv [] = some (sv :: senv, []) := by
    simp [stepMlKemOps, stepMlKemOp, hStep]
  have hReach := bufFuncMReaches_of_stepMlKemOps (symAddr := symAddr) (ab := ab) (tls := tls)
    (rest := []) (regs := []) (k := fun e _ => .ret e)
    (Q := fun e _ => e = (sv :: senv).map (SymVal.eval bases))
    (fun _ _ h => by simp at h) hSym hAlloca hOps symBufsMatch_nil (fun _ _ => BufFuncMReaches.ret rfl)
  have hReach' : BufFuncMReachesAux arm64BufRawSem []
      (.ret (evalCorePureOp symAddr ab tls p (envGetList (senv.map (SymVal.eval bases)) argVars) ::
        senv.map (SymVal.eval bases)))
      (fun e _ => e = (sv :: senv).map (SymVal.eval bases)) := hReach
  cases hReach' with
  | ret hEq => exact (List.cons.inj hEq).1

private theorem extractVals_eq {bases : Nat → BitVec 64} {svs : List SymVal} {vals : List Val}
    (h : extractVals svs = some vals) :
    svs.map (SymVal.eval bases) = vals := by
  induction svs generalizing vals with
  | nil => simp [extractVals] at h; subst h; rfl
  | cons sv rest ih =>
      cases sv <;> simp [extractVals] at h
      rcases h with ⟨vs, hvs, rfl⟩
      simp [SymVal.eval, ih hvs]

private theorem envGet_map_ext {bases : Nat → BitVec 64} (senv : List SymVal) (v : VarId) :
    envGet (senv.map (SymVal.eval bases)) v = (symEnvGet senv v).eval bases := by
  simp only [envGet, symEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases senv[v]? <;> rfl

private theorem envGetList_map_ext {bases : Nat → BitVec 64} (senv : List SymVal) (vs : List VarId) :
    envGetList (senv.map (SymVal.eval bases)) vs = (vs.map (symEnvGet senv)).map (SymVal.eval bases) := by
  induction vs with
  | nil => rfl
  | cons v rest ih => simp only [envGetList, List.map_cons, envGet_map_ext, ih]

private theorem symVal_eval_ptr_eq (bases : Nat → BitVec 64) (i off : Nat) :
    (SymVal.ptr i off).eval bases = .int .w64 (bases i + BitVec.ofNat 64 off) := by
  cases off with | zero => simp [SymVal.eval] | succ _ => rfl

private theorem bufFuncMReaches_of_stepExtOpsFast {α : Type}
    {bases : Nat → BitVec 64} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List SymVal} {sbufs sbufs' : List ExtBuf} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop} {m : BufMem}
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepExtOpsFast symMap allocaMap ops senv sbufs = some (senv', sbufs'))
    (hMatch : ExtBufsMatch sbufs m)
    (hCont : ∀ m', ExtBufsMatch sbufs' m' →
      BufFuncMReaches m' (evalPromotedOps symAddr ab tls rest (senv'.map (SymVal.eval bases)) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (ops.map .orig ++ rest) (senv.map (SymVal.eval bases)) regs k) Q arm64BufRawSem := by
  induction ops generalizing senv sbufs m with
  | nil =>
      simp only [stepExtOpsFast, Option.some.injEq, Prod.mk.injEq] at hStep
      rcases hStep with ⟨rfl, rfl⟩
      exact hCont m hMatch
  | cons op tl ih =>
      rw [stepExtOpsFast_cons] at hStep
      cases hOp : stepExtOp symMap allocaMap op senv sbufs with
      | none => rw [hOp] at hStep; cases hStep
      | some p =>
          rcases p with ⟨senv1, sbufs1⟩
          rw [hOp, Option.bind_some] at hStep
          simp only [List.map_cons, List.cons_append, evalPromotedOps]
          cases op with
          | pure pop argVars =>
              dsimp only
              simp only [stepExtOp, Option.map_eq_some_iff, Prod.mk.injEq] at hOp
              rcases hOp with ⟨sv, hP, rfl, rfl⟩
              rw [stepMlKemPure_sound hSym hAlloca hP]
              exact ih hBases hStep hMatch
          | assert condVar =>
              dsimp only
              simp only [stepExtOp] at hOp
              cases hV : symEnvGet senv condVar with
              | val val =>
                  cases val with
                  | bool b =>
                      cases b <;> simp [hV] at hOp
                      rcases hOp with ⟨rfl, rfl⟩
                      have hC : (envGet (senv.map (SymVal.eval bases)) condVar).asBool = true := by
                        rw [envGet_map_ext, hV]; rfl
                      rw [hC]
                      exact BufFuncMReaches.assert rfl (ih hBases hStep hMatch)
                  | _ => simp [hV] at hOp
              | _ => simp [hV] at hOp
          | isaRaw id argVars =>
              dsimp only
              simp only [stepExtOp, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hOp
              rcases hOp with ⟨vals, hEx, outs, hRaw, rfl, rfl⟩
              obtain ⟨eff, timing, retTys, hTab, hDet⟩ := evalMlKemRaw_sound id vals outs hRaw
              rw [envGetList_map_ext, extractVals_eq hEx]
              refine BufFuncMReaches.isaRaw_det (eff := eff) (timing := timing) (retTys := retTys)
                hTab (fun outs' ⟨c, hRel⟩ => hDet c outs' hRel) ?_
              have hEnv : outs.reverse ++ senv.map (SymVal.eval bases) =
                  (outs.reverse.map SymVal.val ++ senv).map (SymVal.eval bases) := by
                rw [List.map_append, List.map_map]; congr 1
                induction outs.reverse with
                | nil => rfl
                | cons x xs ihx => rw [List.map_cons, ← ihx]; rfl
              rw [hEnv]
              exact ih hBases hStep hMatch
          | load w addrVar =>
              dsimp only
              simp only [stepExtOp] at hOp
              cases hA : symEnvGet senv addrVar with
              | ptr i off =>
                  simp only [hA, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hOp
                  rcases hOp with ⟨sb, hSb, v, hLd, rfl, rfl⟩
                  obtain ⟨c, hC, hMc⟩ := hMatch.2 i sb hSb
                  have hAddr : (envGet (senv.map (SymVal.eval bases)) addrVar).as64 =
                      sb.base + BitVec.ofNat 64 off := by
                    rw [envGet_map_ext, hA, symVal_eval_ptr_eq, hBases i sb hSb]
                  rw [hAddr]
                  refine BufFuncMReaches.load_at hC (extBufLoad_sound hMc hLd) ?_
                  exact ih hBases hStep hMatch
              | _ => simp [hA] at hOp
          | store w addrVar valVar =>
              dsimp only
              simp only [stepExtOp] at hOp
              cases hA : symEnvGet senv addrVar with
              | ptr i off =>
                  simp only [hA, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hOp
                  rcases hOp with ⟨sb, hSb, sb', hSt, rfl, rfl⟩
                  obtain ⟨c, hC, hMc⟩ := hMatch.2 i sb hSb
                  have hAddr : (envGet (senv.map (SymVal.eval bases)) addrVar).as64 =
                      sb.base + BitVec.ofNat 64 off := by
                    rw [envGet_map_ext, hA, symVal_eval_ptr_eq, hBases i sb hSb]
                  have hVal : envGet (senv.map (SymVal.eval bases)) valVar =
                      (symEnvGet senv valVar).eval bases := envGet_map_ext senv valVar
                  have hSvEval : (match symEnvGet senv valVar with
                      | .ptr j o => match sbufs[j]? with
                          | some sbj => SymVal.val (.int .w64 (sbj.base + BitVec.ofNat 64 o))
                          | none => .ptr j o
                      | v => v).eval bases = (symEnvGet senv valVar).eval bases := by
                    cases hv : symEnvGet senv valVar with
                    | ptr j o =>
                        dsimp only
                        cases hSbj : sbufs[j]? with
                        | none => rfl
                        | some sbj => dsimp only; rw [symVal_eval_ptr_eq, hBases j sbj hSbj]; rfl
                    | _ => rfl
                  obtain ⟨c', hWr, hMc'⟩ := extBufStore_sound (bases := bases) hMc hSt
                  rw [hAddr, hVal, ← hSvEval]
                  refine BufFuncMReaches.store_at hC hWr ?_
                  have hBases' : ∀ j sbj, (sbufs.set i sb')[j]? = some sbj → sbj.base = bases j := by
                    intro j sbj hj
                    by_cases hji : j = i
                    · subst j
                      have hiLt : i < sbufs.length := by
                        by_contra hge
                        have := List.getElem?_eq_none (Nat.le_of_not_lt hge)
                        rw [this] at hSb; cases hSb
                      rw [List.getElem?_set_self hiLt] at hj; cases hj
                      rw [extBufStore_base hSt, hBases i sb hSb]
                    · rw [List.getElem?_set_ne (Ne.symm hji)] at hj
                      exact hBases j sbj hj
                  have hMatch' : ExtBufsMatch (sbufs.set i sb') (BufMem.replaceAt m i [c']) := by
                    have hiLt : i < m.length := by
                      by_contra hge
                      have := List.getElem?_eq_none (Nat.le_of_not_lt hge)
                      rw [this] at hC; cases hC
                    have hRepEq : BufMem.replaceAt m i [c'] = m.set i c' := by
                      simp only [BufMem.replaceAt]
                      apply List.ext_getElem?
                      intro j
                      by_cases hji : j = i
                      · subst j
                        rw [List.getElem?_set_self hiLt, List.append_assoc,
                            List.getElem?_append_right (by rw [List.length_take]; omega),
                            List.length_take, Nat.min_eq_left (Nat.le_of_lt hiLt), Nat.sub_self]
                        rfl
                      · rw [List.getElem?_set_ne (Ne.symm hji)]
                        by_cases hlt : j < i
                        · rw [List.append_assoc,
                              List.getElem?_append_left (by rw [List.length_take]; omega),
                              List.getElem?_take_of_lt hlt]
                        · have hgt : i + 1 ≤ j := by omega
                          rw [List.getElem?_append_right (by simp [List.length_take]; omega),
                              List.length_append, List.length_take,
                              Nat.min_eq_left (Nat.le_of_lt hiLt), List.length_singleton,
                              List.getElem?_drop]
                          congr 1; omega
                    rw [hRepEq]
                    refine ⟨by simp [hMatch.1], fun j sbj hj => ?_⟩
                    have hLenEq : m.length = sbufs.length := hMatch.1
                    by_cases hji : j = i
                    · subst j
                      rw [List.getElem?_set_self (by omega)] at hj; cases hj
                      exact ⟨c', List.getElem?_set_self hiLt, hMc'⟩
                    · rw [List.getElem?_set_ne (Ne.symm hji)] at hj
                      obtain ⟨cj, hCj, hMcj⟩ := hMatch.2 j sbj hj
                      exact ⟨cj, by rw [List.getElem?_set_ne (Ne.symm hji)]; exact hCj, hMcj⟩
                  exact ih hBases' hStep hMatch'
              | _ => simp [hA] at hOp
          | _ => simp [stepExtOp] at hOp

private theorem bufReaches_br_of_stepExtOpsFast
    {fn : V4Fn} {bases : Nat → BitVec 64} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {Stop : StepOutcome → BufMem → Prop} {b nextBlk : BlockId} {blk : V4Block} {nextArgs : List VarId}
    {sargs senv' : List SymVal} {sbufs sbufs' : List ExtBuf} {rs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[b]? = some blk) (hTerm : blk.term = .br nextBlk nextArgs)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepExtOpsFast symMap allocaMap blk.ops sargs.reverse sbufs = some (senv', sbufs'))
    (hMatch : ExtBufsMatch sbufs m)
    (hNext : ∀ m', ExtBufsMatch sbufs' m' →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop nextBlk
        ((nextArgs.map (symEnvGet senv')).map (SymVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b
      (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem := by
  refine BufReaches.step_blk_eq hBlk (promoteBlock_ops_empty Mem2RegPlan.empty b blk rfl rfl) ?_
  rw [← List.append_nil (blk.ops.map PromotedOp.orig), ← List.map_reverse]
  exact bufFuncMReaches_of_stepExtOpsFast hBases hSym hAlloca hStep hMatch fun m' hM' => by
    simp only [evalPromotedOps, hTerm, evalPromotedTerm, envGetList_map_ext]
    exact BufFuncMReaches.ret (hNext m' hM')

private theorem bufReaches_condBr_of_stepExtOpsFast
    {fn : V4Fn} {bases : Nat → BitVec 64} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {Stop : StepOutcome → BufMem → Prop} {b tb eb : BlockId} {blk : V4Block}
    {condVar : VarId} {tArgs eArgs : List VarId} {cond : Bool}
    {sargs senv' : List SymVal} {sbufs sbufs' : List ExtBuf} {rs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[b]? = some blk) (hTerm : blk.term = .condBr condVar tb tArgs eb eArgs)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepExtOpsFast symMap allocaMap blk.ops sargs.reverse sbufs = some (senv', sbufs'))
    (hCond : (symEnvGet senv' condVar).eval bases = .bool cond)
    (hMatch : ExtBufsMatch sbufs m)
    (hNext : ∀ m', ExtBufsMatch sbufs' m' →
      if cond then
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop tb
          ((tArgs.map (symEnvGet senv')).map (SymVal.eval bases)) rs m' arm64BufRawSem
      else
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop eb
          ((eArgs.map (symEnvGet senv')).map (SymVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b
      (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem := by
  refine BufReaches.step_blk_eq hBlk (promoteBlock_ops_empty Mem2RegPlan.empty b blk rfl rfl) ?_
  rw [← List.append_nil (blk.ops.map PromotedOp.orig), ← List.map_reverse]
  exact bufFuncMReaches_of_stepExtOpsFast hBases hSym hAlloca hStep hMatch fun m' hM' => by
    simp only [evalPromotedOps, hTerm, evalPromotedTerm, envGet_map_ext, hCond, Val.asBool,
      envGetList_map_ext]
    have hN := hNext m' hM'
    cases cond <;> (simp only [↓reduceIte, Bool.false_eq_true] at hN; exact BufFuncMReaches.ret hN)

private theorem arm64WpFuncM_of_stepExtOpsFast {α : Type}
    {bases : Nat → BitVec 64} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {Q : α → SepProp} {Qtail : List Val → SepProp} {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List SymVal} {sbufs sbufs' : List ExtBuf} {m : BufMem} {F : SepProp}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepExtOpsFast symMap allocaMap ops senv sbufs = some (senv', sbufs'))
    (hMatch : ExtBufsMatch sbufs m)
    (hCont : ∀ m', ExtBufsMatch sbufs' m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (senv'.map (SymVal.eval bases)) regs k)) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest) (senv.map (SymVal.eval bases)) regs k) := by
  rw [evalPromotedOps_append_bind]; dsimp only [arm64WpFuncM]
  rw [wpFuncM_bind arm64V4Arch envCtx cfg (fun o _ => onExit o)]
  have hReach : BufFuncMReaches m
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ [])
        (senv.map (SymVal.eval bases)) regs (fun e r => .ret (e, r)))
      (fun p m' => p = (senv'.map (SymVal.eval bases), regs) ∧ ExtBufsMatch sbufs' m') arm64BufRawSem :=
    bufFuncMReaches_of_stepExtOpsFast hBases hSym hAlloca hStep hMatch fun m' hM' =>
      BufFuncMReaches.ret ⟨rfl, hM'⟩
  rw [List.append_nil] at hReach
  exact wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o) hReach
    fun _ m' ⟨hp, hM'⟩ => by subst hp; exact hCont m' hM'

/-! ## 3. Pure Mathematical Bridges (Dot4, InvNTT, `+ e2 + dec(m)`, Compress5/Ser5) -/

private def kyberEncDot4Poly (t0 t1 t2 t3 r0 r1 r2 r3 : Poly16) : Poly16 :=
  polyAdd16
    (polyAdd16
      (polyAdd16 (neonPolyNttMul16 t0 r0) (neonPolyNttMul16 t1 r1))
      (neonPolyNttMul16 t2 r2))
    (neonPolyNttMul16 t3 r3)

private theorem hwDecompress1ByteVec_cst2740_eq (b : BitVec 8) :
    neonDecompress1_8h
      (simdSshl8h (dup8x16 (b.zeroExtend 16)) 0xfff9fffafffbfffcfffdfffe00ff0000#128) =
      hwDecompress1ByteVec b := by
  unfold hwDecompress1ByteVec
  rw [sshl_cst2740_eq]

private def ct2Ser5Bytes (v16 : Poly16) : List (BitVec 8) :=
  chunkPrefixBytes (fun c =>
    byteEncodeChunkVec 5
      (neonCompress8h 5 (PolyVec128 v16 ⟨2 * (c % 16), by omega⟩))
      (neonCompress8h 5 (PolyVec128 v16 ⟨2 * (c % 16) + 1, by omega⟩))) 16

private theorem ct2Ser5Bytes_length (v16 : Poly16) : (ct2Ser5Bytes v16).length = 160 := by
  simpa [ct2Ser5Bytes] using
    chunkPrefixBytes_length (stride := 10)
      (fun c => byteEncodeChunkVec 5
        (neonCompress8h 5 (PolyVec128 v16 ⟨2 * (c % 16), by omega⟩))
        (neonCompress8h 5 (PolyVec128 v16 ⟨2 * (c % 16) + 1, by omega⟩)))
      (fun _ => byteEncodeChunkVec_length 5 _ _) 16

private theorem reencVPoly16_eq_barrett_add (dot16 e2 msg16 : Poly16)
    (hInvSz : (neonInvNttMontgomery16 dot16).size = 256) :
    reencVPoly16 (neonInvNttMontgomery16 dot16) e2 msg16 =
      (polyAdd16 (neonPolyInvNttFromMontInv16 dot16) (polyAdd16 e2 msg16)).map
        neonBarrettReduce16 := by
  have hAdd2Sz : (polyAdd16 (neonPolyInvNttFromMontInv16 dot16) (polyAdd16 e2 msg16)).size = 256 := by
    simp [polyAdd16]
  apply Array.ext
  · simp [reencVPoly16, hAdd2Sz]
  · intro i hi1 hi2
    have hi : i < 256 := by simp [reencVPoly16] at hi1; exact hi1
    simp [reencVPoly16, polyAdd16, neonPolyInvNttFromMontInv16, Array.getD, hInvSz]

private theorem getD_ofFn_lt {α : Type} {n : Nat} (f : Fin n → α) (i : Nat) (d : α) (hi : i < n) :
    (Array.ofFn f).getD i d = f ⟨i, hi⟩ := by
  have hsz : (Array.ofFn f).size = n := Array.size_ofFn
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
      Array.getElem_ofFn]

private theorem ct2Ser5Bytes_of_poly {v16 : Poly16} {f : Poly}
    (hf : f.size = 256) (hvBnd : PolyBounded16 1664 v16) (hvRep : PolyRepresents v16 f) :
    ct2Ser5Bytes v16 = compressAndEncode 5 f := by
  have hB2P : bytesToPoly16 (poly16ToBytes v16) = v16 := bytesToPoly16_poly16ToBytes hvBnd.1
  have hMain := compressChunkVec_flatten_eq_compressAndEncode (d := 5) (Or.inr (Or.inl rfl))
    (inBytes := poly16ToBytes v16) (f := f) hf
    (by rw [hB2P]; exact polyBounded16_imp_compress_bounds (by omega : (1664 : Int) < 3329) hvBnd)
    (by rw [hB2P]; exact hvRep)
  unfold ct2Ser5Bytes
  rw [← hMain]
  simp only [hB2P]

private theorem decodeAndDecompress1_represents (m : List (BitVec 8)) :
    PolyRepresents ((decodeAndDecompress 1 m).map fun c => BitVec.ofNat 16 c)
      (decodeAndDecompress 1 m) := by
  have hRawLt : ∀ i < 256, (CryptoGames.MLKEM.byteDecodeRaw 1 m).getD i 0 < 2 ^ 1 := by
    intro i hi
    rw [CryptoGames.MLKEM.byteDecodeRaw, getD_ofFn_lt _ i 0 hi]
    dsimp only
    rw [show List.range 1 = [0] from rfl, List.foldl_cons, List.foldl_nil]
    simp only [Nat.mul_one, Nat.add_zero, Nat.shiftLeft_zero, Nat.zero_or, CryptoGames.MLKEM.bytesToBits]
    by_cases hlt : i < 8 * m.length
    · rw [getD_ofFn_lt _ i 0 hlt]; dsimp only
      have : (((m.toArray.getD (i / 8) 0#8).toNat >>> (i % 8)) &&& 1) ≤ 1 := Nat.and_le_right
      omega
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by simp; omega)]
      decide
  exact (decodeAndDecompress_poly16_spec (d := 1) m (Or.inl rfl) hRawLt).2

private theorem polyAdd_assoc_local (a b c : Poly) :
    polyAdd a (polyAdd b c) = polyAdd (polyAdd a b) c := by
  apply Array.ext
  · simp [polyAdd]
  · intro i hi1 hi2
    have hi : i < 256 := by simp [polyAdd] at hi1; exact hi1
    simp only [polyAdd, Array.getElem_ofFn, getD_ofFn_lt _ i 0 hi]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod (a := _ % _), Nat.mod_mod,
        ← Nat.add_mod, Nat.add_assoc]

private theorem kyberEnc_ct2Bytes_eq_compressAndEncode5_aux
    {dot16 e2 : Poly16} {dotF fe2 : Poly} {m : List (BitVec 8)}
    (hDotBnd : PolyBounded16 8704 dot16)
    (hDotRep : PolyRepresentsMontInv dot16 dotF)
    (hDotCan : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt.PolyCanonical dotF)
    (he2_b : PolyBounded16 2 e2)
    (he2_r : PolyRepresents e2 fe2) :
    ct2Ser5Bytes (reencVPoly16 (neonInvNttMontgomery16 dot16) e2
        ((decodeAndDecompress 1 m).map fun c => BitVec.ofNat 16 c)) =
      compressAndEncode 5 (polyAdd (polyAdd (polyInvNtt dotF) fe2) (decodeAndDecompress 1 m)) := by
  have hInv := neonPolyInvNttFromMontInv16_spec hDotBnd hDotRep hDotCan
  have hInvSz : (neonInvNttMontgomery16 dot16).size = 256 := by
    have := hInv.2.1.1
    simp only [neonPolyInvNttFromMontInv16, Array.size_map] at this
    exact this
  have hEM := polyAdd16_spec he2_b (decodeAndDecompress1_bounded1665 m) (by omega) he2_r
    (decodeAndDecompress1_represents m)
  have hSum := polyAdd16_spec hInv.2.1 hEM.1 (by omega) hInv.2.2 hEM.2
  have hBar := neonBarrettReducePoly16_spec hSum.2
  rw [reencVPoly16_eq_barrett_add dot16 e2 _ hInvSz, ← polyAdd_assoc_local]
  exact ct2Ser5Bytes_of_poly (by simp [polyAdd]) hBar.1 hBar.2

private theorem kyberEnc_ct2Bytes_eq_compressAndEncode5
    {t0 t1 t2 t3 r0 r1 r2 r3 e2 : Poly16}
    {ft0 ft1 ft2 ft3 fr0 fr1 fr2 fr3 fe2 : Poly}
    {m : List (BitVec 8)}
    (ht0_b : PolyBounded16 4095 t0) (ht1_b : PolyBounded16 4095 t1)
    (ht2_b : PolyBounded16 4095 t2) (ht3_b : PolyBounded16 4095 t3)
    (hr0_b : PolyBounded16 4095 r0) (hr1_b : PolyBounded16 4095 r1)
    (hr2_b : PolyBounded16 4095 r2) (hr3_b : PolyBounded16 4095 r3)
    (he2_b : PolyBounded16 2 e2)
    (ht0_r : PolyRepresents t0 ft0) (ht1_r : PolyRepresents t1 ft1)
    (ht2_r : PolyRepresents t2 ft2) (ht3_r : PolyRepresents t3 ft3)
    (hr0_r : PolyRepresents r0 fr0) (hr1_r : PolyRepresents r1 fr1)
    (hr2_r : PolyRepresents r2 fr2) (hr3_r : PolyRepresents r3 fr3)
    (he2_r : PolyRepresents e2 fe2) :
    let dot16 := kyberEncDot4Poly t0 t1 t2 t3 r0 r1 r2 r3
    let msg16 : Poly16 := (decodeAndDecompress 1 m).map fun c => BitVec.ofNat 16 c
    let v16 := reencVPoly16 (neonInvNttMontgomery16 dot16) e2 msg16
    ct2Ser5Bytes v16 =
      compressAndEncode 5
        (polyAdd (polyAdd (polyInvNtt (vecDotNtt 4 #[ft0, ft1, ft2, ft3] #[fr0, fr1, fr2, fr3])) fe2)
          (decodeAndDecompress 1 m)) := by
  have hDot := neonVecDotNtt4_spec (fa := #[ft0, ft1, ft2, ft3]) (fb := #[fr0, fr1, fr2, fr3])
    ht0_b ht1_b ht2_b ht3_b hr0_b hr1_b hr2_b hr3_b
    (by simpa using ht0_r) (by simpa using ht1_r) (by simpa using ht2_r) (by simpa using ht3_r)
    (by simpa using hr0_r) (by simpa using hr1_r) (by simpa using hr2_r) (by simpa using hr3_r)
  exact kyberEnc_ct2Bytes_eq_compressAndEncode5_aux hDot.1 hDot.2 (vecDotNtt_canonical 4 _ _)
    he2_b he2_r

/-! ## 4. Phase 6A (`b256..b261 → b262`): Copy `rHat` & `e2`, Decompress `m`, Zero Dot Accumulator -/

private def mWordLookup (m : List (BitVec 8)) (off : Nat) : Option (BitVec 32) :=
  match lookupNat kyberEncMWordOffs off with
  | some idx => some ((m.getD idx 0#8).zeroExtend 32)
  | none => none

private theorem cst16_off2740_bytes_eq :
    cst16_off2740Atom.bytes =
      Val.encodeLE .w128 (.v128 0xfff9fffafffbfffcfffdfffe00ff0000#128) := by
  decide +kernel

private theorem cst8_off150_bytes_eq :
    cst8_off150Atom.bytes =
      Val.encodeLE .w64 (.int .w64 0x0005000300010004#64) := by
  decide +kernel

private theorem leBytes128_eq_encodeLE (v : BitVec 128) :
    leBytes128 v = Val.encodeLE .w128 (.v128 v) := rfl

private theorem leBytes32_eq_encodeLE (v : BitVec 32) :
    leBytes32 v = Val.encodeLE .w32 (.int .w32 v) := rfl

private theorem poly16ToBytes_chunk16 (p : Poly16) (k : Fin 32) :
    ((poly16ToBytes p).drop (16 * k.val)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 p k)) := by
  have hLen : (poly16ToBytes p).length = 512 :=
    LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs.poly16ToBytes_length p
  have hW : word128OfBytesLE (poly16ToBytes p) (16 * k.val) = PolyVec128 p k := by
    rw [LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs.word128_eq_polyVec128,
        LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs.polyVec128_bytesToPoly16_poly16ToBytes]
  rw [← hW]
  let sl := ((poly16ToBytes p).drop (16 * k.val)).take 16
  have hLen16 : sl.length = 16 := by simp [sl, hLen]; omega
  have hByte : ∀ j < 16, sl.getD j 0#8 = (poly16ToBytes p).getD (16 * k.val + j) 0#8 := by
    intro j hj
    simp only [sl, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, List.getElem?_drop]
  have hEq : word128OfBytesLE (poly16ToBytes p) (16 * k.val) = word128OfBytesLE sl 0 := by
    simp only [word128OfBytesLE, word64OfBytesLE, word32OfBytesLE]
    simp only [Nat.zero_add, Nat.add_assoc]
    repeat rw [hByte _ (by decide)]
    simp only [Nat.add_zero]
  rw [hEq]
  exact (Val.encodeLE_decodeLE .w128 hLen16).symm

private theorem stepExtOpsFast_append
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    (ops1 ops2 : List Op) (senv senv1 senv2 : List SymVal) (sbufs sbufs1 sbufs2 : List ExtBuf)
    (h1 : stepExtOpsFast symMap allocaMap ops1 senv sbufs = some (senv1, sbufs1))
    (h2 : stepExtOpsFast symMap allocaMap ops2 senv1 sbufs1 = some (senv2, sbufs2)) :
    stepExtOpsFast symMap allocaMap (ops1 ++ ops2) senv sbufs = some (senv2, sbufs2) := by
  induction ops1 generalizing senv sbufs with
  | nil =>
      simp only [stepExtOpsFast, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      exact h2
  | cons op tl ih =>
      rw [List.cons_append, stepExtOpsFast_cons]
      rw [stepExtOpsFast_cons] at h1
      cases hOp : stepExtOp symMap allocaMap op senv sbufs with
      | none => rw [hOp] at h1; cases h1
      | some p =>
          rcases p with ⟨e1, b1⟩
          rw [hOp] at h1
          dsimp only [Option.bind] at h1 ⊢
          exact ih e1 b1 h1

private theorem stepExtOpsFast_split {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {ops : List Op} {senv senv1 senv2 : List SymVal} {sbufs sbufs1 sbufs2 : List ExtBuf}
    (n : Nat)
    (h1 : stepExtOpsFast symMap allocaMap (ops.take n) senv sbufs = some (senv1, sbufs1))
    (h2 : stepExtOpsFast symMap allocaMap (ops.drop n) senv1 sbufs1 = some (senv2, sbufs2)) :
    stepExtOpsFast symMap allocaMap ops senv sbufs = some (senv2, sbufs2) := by
  have h := stepExtOpsFast_append (ops.take n) (ops.drop n) senv senv1 senv2 sbufs sbufs1 sbufs2 h1 h2
  rwa [List.take_append_drop] at h

private theorem ExtBuf.Matches.slice_preserved {sb : ExtBuf} {c : BufCell} {bs bs0 : List (BitVec 8)}
    {lo n : Nat}
    (hM : sb.Matches c) (hC : c = .init sb.base sb.dq bs) (hInit : sb.initBs = some bs0)
    (hLen0 : bs0.length = sb.len) (hHi : lo + n ≤ sb.len)
    (hDisj : disjointAll sb.dirty lo n = true) :
    (bs.drop lo).take n = (bs0.drop lo).take n := by
  rcases hM with ⟨bs', hCell, hLen', _, _, hInitM, _⟩
  rw [hC] at hCell; cases hCell
  have hD := disjointAll_true_iff.mp hDisj
  apply List.ext_getElem?
  intro j
  by_cases hj : j < n
  · simp only [List.getElem?_take_of_lt hj, List.getElem?_drop]
    exact hInitM bs0 hInit (lo + j) (by omega) (fun p hp => by
      rcases hD p hp with h1 | h2 <;> omega)
  · have hge : n ≤ j := Nat.le_of_not_lt hj
    rw [List.getElem?_eq_none (by simp [hLen']; omega),
        List.getElem?_eq_none (by simp [hLen0]; omega)]

private theorem ExtBuf.Matches.chunk16_eq {sb : ExtBuf} {c : BufCell} {bs : List (BitVec 8)}
    {off : Nat} {v : BitVec 128}
    (hM : sb.Matches c) (hC : c = .init sb.base sb.dq bs)
    (hLk : lookupNat sb.cache16 off = some v) :
    (bs.drop off).take 16 = Val.encodeLE .w128 (.v128 v) := by
  rcases hM with ⟨bs', hCell, _, _, _, _, hC16, _⟩
  rw [hC] at hCell; cases hCell
  exact (hC16 off v hLk).2.2

private theorem ExtBuf.Matches.byte_eq {sb : ExtBuf} {c : BufCell} {bs : List (BitVec 8)}
    {off : Nat} {b : BitVec 8}
    (hM : sb.Matches c) (hC : c = .init sb.base sb.dq bs)
    (hLk : lookupNat sb.cache1 off = some b) :
    bs[off]? = some b := by
  rcases hM with ⟨bs', hCell, _, _, _, _, _, _, hC1, _⟩
  rw [hC] at hCell; cases hCell
  exact (hC1 off b hLk).2

private theorem ExtBuf.Matches.poly16_eq_of_cache16 {sb : ExtBuf} {c : BufCell} {bs : List (BitVec 8)}
    {lo : Nat} {p : Poly16}
    (hM : sb.Matches c) (hC : c = .init sb.base sb.dq bs)
    (hChunks : ∀ k : Fin 32, ∃ v, lookupNat sb.cache16 (lo + 16 * k.val) = some v ∧ v = PolyVec128 p k) :
    (bs.drop lo).take 512 = poly16ToBytes p := by
  rcases hM with ⟨bs', hCell, hLen', _, _, _, hC16, _⟩
  rw [hC] at hCell; cases hCell
  have hLenP : (poly16ToBytes p).length = 512 :=
    LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs.poly16ToBytes_length p
  have h1 : (bs.drop lo).take 512 = (((bs.drop lo).take 512).drop 0).take 512 := by simp
  have h2 : poly16ToBytes p = ((poly16ToBytes p).drop 0).take 512 := by simp [hLenP]
  rw [h1, h2]
  refine slice_eq_of_chunk16 (by decide : 512 % 16 = 0) fun k hk => ?_
  have hk32 : k < 32 := by omega
  obtain ⟨v, hLk, rfl⟩ := hChunks ⟨k, hk32⟩
  have hEq := (hC16 (lo + 16 * k) (PolyVec128 p ⟨k, hk32⟩) hLk).2.2
  have hDropTake : (((bs.drop lo).take 512).drop (0 + 16 * k)).take 16 = (bs.drop (lo + 16 * k)).take 16 := by
    rw [Nat.zero_add, List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
  rw [hDropTake, Nat.zero_add, hEq, poly16ToBytes_chunk16 p ⟨k, hk32⟩]

private def stepExtBlock (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (b : BlockId) (sargs : List SymVal) (sbufs : List ExtBuf) :
    Option (BlockId × List SymVal × List ExtBuf) :=
  let blk := kyberBlk b
  match stepExtOpsFast symMap allocaMap blk.ops sargs.reverse sbufs with
  | none => none
  | some (senv', sbufs') =>
      match blk.term with
      | .br nextBlk nextArgs => some (nextBlk, nextArgs.map (symEnvGet senv'), sbufs')
      | _ => none

private theorem bufReaches_of_stepExtBlock
    {bases : Nat → BitVec 64} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {Stop : StepOutcome → BufMem → Prop} {b nextBlk : BlockId}
    {sargs nextArgs : List SymVal} {sbufs sbufs' : List ExtBuf} {rs : RegEnv} {m : BufMem}
    (hBlk : mlkemV5KyberEnc_l1.blocks[b]? = some (kyberBlk b))
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepExtBlock symMap allocaMap b sargs sbufs = some (nextBlk, nextArgs, sbufs'))
    (hMatch : ExtBufsMatch sbufs m)
    (hNext : ∀ m', ExtBufsMatch sbufs' m' →
      BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop nextBlk
        (nextArgs.map (SymVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop b
      (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem := by
  unfold stepExtBlock at hStep
  dsimp only at hStep
  cases hOps : stepExtOpsFast symMap allocaMap (kyberBlk b).ops sargs.reverse sbufs with
  | none => rw [hOps] at hStep; cases hStep
  | some p =>
      rcases p with ⟨senv', sbufs1⟩
      rw [hOps] at hStep
      cases hTerm : (kyberBlk b).term with
      | br nb nvs =>
          rw [hTerm] at hStep
          simp only [Option.some.injEq, Prod.mk.injEq] at hStep
          rcases hStep with ⟨rfl, rfl, rfl⟩
          exact bufReaches_br_of_stepExtOpsFast hBlk hTerm hBases hSym hAlloca hOps hMatch hNext
      | _ => rw [hTerm] at hStep; cases hStep

private theorem stepExtOpsFast_bases {bases : Nat → BitVec 64}
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {ops : List Op} {senv senv' : List SymVal} {sbufs sbufs' : List ExtBuf}
    (hB : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hStep : stepExtOpsFast symMap allocaMap ops senv sbufs = some (senv', sbufs')) :
    ∀ i sb, sbufs'[i]? = some sb → sb.base = bases i := by
  induction ops generalizing senv sbufs with
  | nil =>
      simp only [stepExtOpsFast, Option.some.injEq, Prod.mk.injEq] at hStep
      rcases hStep with ⟨_, rfl⟩; exact hB
  | cons op tl ih =>
      rw [stepExtOpsFast_cons] at hStep
      cases hO : stepExtOp symMap allocaMap op senv sbufs with
      | none => rw [hO] at hStep; cases hStep
      | some p =>
          rcases p with ⟨e', bs'⟩
          rw [hO] at hStep; dsimp only [Option.bind] at hStep
          refine ih (sbufs := bs') ?_ hStep
          cases op with
          | store w av vv =>
              simp only [stepExtOp] at hO
              cases hA : symEnvGet senv av with
              | ptr j off =>
                  simp only [hA, Option.bind_eq_some_iff, Option.map_eq_some_iff,
                    Prod.mk.injEq] at hO
                  rcases hO with ⟨sb, hSb, sb', hSb', rfl, rfl⟩
                  intro k sbk hk
                  by_cases hkj : k = j
                  · subst k
                    have hjLt : j < sbufs.length := by
                      by_contra hge
                      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hSb; cases hSb
                    rw [List.getElem?_set_self hjLt] at hk; cases hk
                    rw [extBufStore_base hSb', hB j sb hSb]
                  · rw [List.getElem?_set_ne (Ne.symm hkj)] at hk
                    exact hB k sbk hk
              | _ => simp [hA] at hO
          | pure _ _ =>
              simp only [stepExtOp, Option.map_eq_some_iff, Prod.mk.injEq] at hO
              rcases hO with ⟨_, _, rfl, rfl⟩; exact hB
          | assert _ =>
              simp only [stepExtOp] at hO
              split at hO <;> simp at hO
              rcases hO with ⟨rfl, rfl⟩; exact hB
          | isaRaw _ _ =>
              simp only [stepExtOp, Option.bind_eq_some_iff, Option.map_eq_some_iff,
                Prod.mk.injEq] at hO
              rcases hO with ⟨_, _, _, _, rfl, rfl⟩; exact hB
          | load _ _ =>
              simp only [stepExtOp] at hO
              split at hO
              · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hO
                rcases hO with ⟨_, _, _, _, rfl, rfl⟩; exact hB
              · cases hO
          | _ => simp [stepExtOp] at hO

private theorem stepExtBlock_bases {bases : Nat → BitVec 64}
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {b nb : BlockId} {sargs nargs : List SymVal} {sbufs sbufs' : List ExtBuf}
    (hB : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hStep : stepExtBlock symMap allocaMap b sargs sbufs = some (nb, nargs, sbufs')) :
    ∀ i sb, sbufs'[i]? = some sb → sb.base = bases i := by
  unfold stepExtBlock at hStep; dsimp only at hStep
  cases hO : stepExtOpsFast symMap allocaMap (kyberBlk b).ops sargs.reverse sbufs with
  | none => rw [hO] at hStep; cases hStep
  | some p =>
      rcases p with ⟨e', bs'⟩
      rw [hO] at hStep
      cases hT : (kyberBlk b).term with
      | br _ _ => rw [hT] at hStep; cases hStep; exact stepExtOpsFast_bases hB hO
      | _ => rw [hT] at hStep; cases hStep

private theorem stepExtBlock_nextBlk {symMap : SymId → Option SymVal}
    {allocaMap : AllocaId → Option SymVal} {b nb nextBlk : BlockId} {nextVars : List VarId}
    {sargs nargs : List SymVal} {sbufs sbufs' : List ExtBuf}
    (hTerm : (kyberBlk b).term = .br nextBlk nextVars)
    (hStep : stepExtBlock symMap allocaMap b sargs sbufs = some (nb, nargs, sbufs')) :
    nb = nextBlk := by
  unfold stepExtBlock at hStep; dsimp only at hStep
  cases hO : stepExtOpsFast symMap allocaMap (kyberBlk b).ops sargs.reverse sbufs with
  | none => rw [hO] at hStep; cases hStep
  | some p => rw [hO, hTerm] at hStep; cases hStep; rfl

private theorem ofFn_eq_elem {α : Type} {n : Nat} {f g : Fin n → α}
    (h : List.ofFn f = List.ofFn g) (k : Fin n) : f k = g k := by
  have hAt := congrArg (fun l => l[k.val]?) h
  simp only [List.getElem?_ofFn, k.isLt, ↓reduceDIte] at hAt
  exact Option.some.inj hAt

private theorem ofFn_eq_replicate {α : Type} {n : Nat} {f : Fin n → α} {x : α}
    (h : List.ofFn f = List.replicate n x) (k : Fin n) : f k = x := by
  have hAt := congrArg (fun l => l[k.val]?) h
  simp only [List.getElem?_ofFn, k.isLt, ↓reduceDIte, List.getElem?_replicate, ↓reduceIte] at hAt
  exact Option.some.inj hAt

private theorem add_toNat_le_of_base_le {base : BitVec 64} {off len lim : Nat}
    (hBase : base.toNat + lim ≤ 2 ^ 64) (hRange : off + len ≤ lim) (hPos : 0 < len) :
    (base + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have hBaseLt : base.toNat < 2 ^ 64 := base.isLt
  have hOffLt : off < 2 ^ 64 := by omega
  have hSumLt : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOffLt, Nat.mod_eq_of_lt hSumLt]
  omega

private def prepSymMap : SymId → Option SymVal
  | 43 => some (.ptr 1 0)
  | 37 => some (.ptr 2 134)
  | _ => none

private def prepAllocaMap : AllocaId → Option SymVal
  | 0 => some (.ptr 0 0)
  | _ => none

private def prepE2Chunk16 (e2 : Poly16) (k : Nat) : Option (BitVec 128) :=
  if h : 93 ≤ k ∧ k < 125 then some (PolyVec128 e2 ⟨k - 93, by omega⟩) else none

private def prepInitBufs (ab0 ro43Ptr zetasPtr : BitVec 64) (dq43 dqZeta : Dfrac)
    (stackA : List (BitVec 8)) (e2 : Poly16) (m : List (BitVec 8)) : List ExtBuf :=
  [ { base := ab0, len := 32992, dq := .full, initBs := some stackA,
      chunk16 := some (prepE2Chunk16 e2), word32 := some (mWordLookup m) },
    { base := ro43Ptr, len := 16, dq := dq43,
      constBytes := some (Val.encodeLE .w128 (.v128 0xfff9fffafffbfffcfffdfffe00ff0000#128)),
      initBs := some (Val.encodeLE .w128 (.v128 0xfff9fffafffbfffcfffdfffe00ff0000#128)) },
    { base := zetasPtr, len := 256, dq := dqZeta,
      constBytes := some zetaAtom.bytes, initBs := some zetaAtom.bytes } ]

private def prepSenv256 : List SymVal :=
  [.ptr 0 12880, .ptr 0 12880, .val (.int .w64 592#64), .ptr 0 12288,
   .ptr 0 24768, .val (.int .w64 192#64), .ptr 0 12880, .val (.int .w64 592#64),
   .val (.int .w64 2048#64), .val (.int .w32 2048#32), .ptr 0 24576, .ptr 0 12288,
   .ptr 0 33056, .ptr 0 10800]

private theorem b256_pre_eq (ab0 ro43Ptr zetasPtr : BitVec 64) (dq43 dqZeta : Dfrac)
    (stack0 : List (BitVec 8)) (e2 : Poly16) (m : List (BitVec 8)) :
    stepExtOpsFast prepSymMap prepAllocaMap ((kyberBlk 256).ops.take 11)
      [.ptr 0 33056, .ptr 0 10800] (prepInitBufs ab0 ro43Ptr zetasPtr dq43 dqZeta stack0 e2 m) =
      some (prepSenv256.tail, prepInitBufs ab0 ro43Ptr zetasPtr dq43 dqZeta stack0 e2 m) := by
  rfl

private def prepPost256 (ab0 ro43Ptr zetasPtr : BitVec 64) (dq43 dqZeta : Dfrac)
    (stackA : List (BitVec 8)) (e2 : Poly16) (m : List (BitVec 8)) :=
  stepExtOpsFast prepSymMap prepAllocaMap ((kyberBlk 256).ops.drop 12)
    prepSenv256 (prepInitBufs ab0 ro43Ptr zetasPtr dq43 dqZeta stackA e2 m)

private def prepChain257_261 (ab0 ro43Ptr zetasPtr : BitVec 64) (dq43 dqZeta : Dfrac)
    (stackA : List (BitVec 8)) (e2 : Poly16) (m : List (BitVec 8)) :=
  (prepPost256 ab0 ro43Ptr zetasPtr dq43 dqZeta stackA e2 m).bind fun (senv256, bufs256) =>
    let args257 := [82, 1, 0, 77, 113, 101, 112, 52, 58, 17, 20, 11, 29, 12, 8, 10, 7, 95].map (symEnvGet senv256)
    (stepExtBlock prepSymMap prepAllocaMap 257 args257 bufs256).bind fun (_, args258, bufs258) =>
    (stepExtBlock prepSymMap prepAllocaMap 258 args258 bufs258).bind fun (_, args259, bufs259) =>
    (stepExtBlock prepSymMap prepAllocaMap 259 args259 bufs259).bind fun (_, args260, bufs260) =>
    (stepExtBlock prepSymMap prepAllocaMap 260 args260 bufs260).bind fun (_, args261, bufs261) =>
    stepExtBlock prepSymMap prepAllocaMap 261 args261 bufs261

private def prepArgs262 : List SymVal :=
  [ .val (.int .w64 0#64), .ptr 2 134, .val (.int .w64 62209#64), .val (.int .w64 3329#64),
    .ptr 0 10800, .ptr 0 12880, .ptr 0 33056,
    .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128),
    .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128),
    .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128),
    .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128),
    .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128),
    .ptr 0 28896 ]

private def hwDecompress1Raw (b : BitVec 8) : BitVec 128 :=
  dup8x16 1665#16 &&& ~~~simdCmeqZero8h
    (simdSshl8h (dup8x16 (((b.zeroExtend 32).zeroExtend 64).truncate 16))
      0xfff9fffafffbfffcfffdfffe00ff0000#128 &&&
     5192376087906286159508272029171713#128)

private theorem hwDecompress1Raw_eq (b : BitVec 8) :
    hwDecompress1Raw b = hwDecompress1ByteVec b := by
  have hZ : (((b.zeroExtend 32).zeroExtend 64).truncate 16) = b.zeroExtend 16 := by bv_solve
  unfold hwDecompress1Raw
  rw [hZ, sshl_cst2740_eq]
  exact hd1_eq b

private def extractPrepSummary (res : Option (BlockId × List SymVal × List ExtBuf)) :=
  match res with
  | some (blk, args, [sb0, sb1, sb2]) =>
      some (blk, args, sb0.base, sb0.len, sb0.dq, sb0.initBs, sb1, sb2,
        disjointAll sb0.dirty 8 8,
        disjointAll sb0.dirty 2000 16,
        disjointAll sb0.dirty 2032 16,
        disjointAll sb0.dirty 2544 32,
        disjointAll sb0.dirty 10800 2048,
        disjointAll sb0.dirty 12880 2048,
        disjointAll sb0.dirty 23152 1408,
        List.ofFn (fun k : Fin 32 => lookupNat sb0.cache16 (31456 + 16 * k.val)),
        List.ofFn (fun k : Fin 32 => lookupNat sb0.cache16 (26816 + 16 * k.val)),
        List.ofFn (fun k : Fin 13 => lookupNat sb0.cache16 (2272 + 16 * k.val)),
        List.ofFn (fun k : Fin 32 => lookupNat sb0.cache16 (24768 + 16 * k.val)))
  | _ => none

set_option maxRecDepth 2048 in
private theorem extractPrepSummary_eq (ab0 ro43Ptr zetasPtr : BitVec 64) (dq43 dqZeta : Dfrac)
    (stackA : List (BitVec 8)) (e2 : Poly16) (m : List (BitVec 8)) :
    extractPrepSummary (prepChain257_261 ab0 ro43Ptr zetasPtr dq43 dqZeta stackA e2 m) =
      some (262, prepArgs262, ab0, 32992, .full, some stackA,
        { base := ro43Ptr, len := 16, dq := dq43,
          constBytes := some (Val.encodeLE .w128 (.v128 0xfff9fffafffbfffcfffdfffe00ff0000#128)),
          initBs := some (Val.encodeLE .w128 (.v128 0xfff9fffafffbfffcfffdfffe00ff0000#128)) },
        { base := zetasPtr, len := 256, dq := dqZeta,
          constBytes := some zetaAtom.bytes, initBs := some zetaAtom.bytes },
        true, true, true, true, true, true, true,
        List.ofFn (fun k : Fin 32 => some (PolyVec128 e2 k)),
        List.replicate 32 (some 0#128),
        List.replicate 13 (some 0#128),
        List.ofFn (fun k : Fin 32 => some (hwDecompress1Raw (m.getD k.val 0#8)))) := by
  rfl

private theorem interpBufMem_arm64_cons (c : BufCell) (m : BufMem) :
    interpBufMem arm64V4Arch.logic (c :: m) =
      interpBufCell arm64V4Arch.logic c ∗ interpBufMem arm64V4Arch.logic m := rfl

private theorem interpBufMem_arm64_nil : interpBufMem arm64V4Arch.logic [] = emp := rfl

private theorem interpBufCell_arm64_init (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    interpBufCell arm64V4Arch.logic (.init base dq bs) = ptsTo base dq bs := rfl

private theorem b256_ops_split :
    (kyberBlk 256).ops =
      (kyberBlk 256).ops.take 11 ++ (Op.call 4 1 [5, 3, 7] :: (kyberBlk 256).ops.drop 12) := rfl

private theorem b256_term_eq :
    (kyberBlk 256).term =
      .br 257 [82, 1, 0, 77, 113, 101, 112, 52, 58, 17, 20, 11, 29, 12, 8, 10, 7, 95] := rfl

private theorem step_b256_to_b262
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {ro43Ptr zetasPtr : BitVec 64} {dq43 dqZeta : Dfrac}
    {stack0 : List (BitVec 8)} {e2 : Poly16} {m : List (BitVec 8)}
    {rs : RegEnv} {F : SepProp}
    (hCalls : KyberEncReencVCallsOk envCtx)
    (hRo43 : envCtx.symAddr 43 = ro43Ptr)
    (hSym37 : envCtx.symAddr 37 = zetasPtr + 134#64)
    (hAb : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hLen : stack0.length = 32992)
    (hmLen : m.length = 32)
    (hE2 : (stack0.drop 1488).take 512 = poly16ToBytes e2)
    (hM : ∀ p ∈ kyberEncMWordOffs,
      (stack0.drop p.1).take 4 = leBytes32 ((m.getD p.2 0#8).zeroExtend 32))
    (hCont : ∀ stack1 : List (BitVec 8),
      stack1.length = 32992 →
      (stack1.drop 8).take 8 = (stack0.drop 8).take 8 →
      (stack1.drop 2000).take 16 = (stack0.drop 2000).take 16 →
      (stack1.drop 2032).take 16 = (stack0.drop 2032).take 16 →
      (stack1.drop 2544).take 32 = (stack0.drop 2544).take 32 →
      (stack1.drop 10800).take 2048 = (stack0.drop 10800).take 2048 →
      (stack1.drop 12880).take 2048 = (stack0.drop 24768).take 2048 →
      (stack1.drop 23152).take 1408 = (stack0.drop 23152).take 1408 →
      (stack1.drop 31456).take 512 = poly16ToBytes e2 →
      (stack1.drop 24768).take 512 =
        poly16ToBytes ((decodeAndDecompress 1 m).map fun c => BitVec.ofNat 16 c) →
      (∀ k : Fin 32, (stack1.drop (26816 + 16 * k.val)).take 16 = leBytes128 0#128) →
      (∀ k : Fin 13, (stack1.drop (2272 + 16 * k.val)).take 16 = leBytes128 0#128) →
      (ptsTo (ab 0) .full stack1 ∗ ptsTo ro43Ptr dq43 cst16_off2740Atom.bytes ∗
        ptsTo zetasPtr dqZeta zetaAtom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 262
          (prepArgs262.map (SymVal.eval (extBases (prepInitBufs (ab 0) ro43Ptr zetasPtr dq43 dqZeta stack0 e2 m))))
          rs) :
    (ptsTo (ab 0) .full stack0 ∗ ptsTo ro43Ptr dq43 cst16_off2740Atom.bytes ∗
      ptsTo zetasPtr dqZeta zetaAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 256
        [.int .w64 (ab 0 + 10800#64), .int .w64 (ab 0 + 33056#64)] rs := by
  let sbufs0 := prepInitBufs (ab 0) ro43Ptr zetasPtr dq43 dqZeta stack0 e2 m
  let bases := extBases sbufs0
  have hBases0 : ∀ i sb, sbufs0[i]? = some sb → sb.base = bases i := extBases_agree sbufs0
  have hSym : ∀ s sv, prepSymMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s) := by
    intro s sv hs
    unfold prepSymMap at hs
    split at hs <;> cases hs
    · simp [SymVal.eval, bases, sbufs0, extBases, prepInitBufs, hRo43]
    · simp [SymVal.eval, bases, sbufs0, extBases, prepInitBufs, hSym37]
  have hAlloca : ∀ slot sv, prepAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv hs
    unfold prepAllocaMap at hs
    split at hs <;> cases hs
    simp [SymVal.eval, bases, sbufs0, extBases, prepInitBufs]
  have hMatchBuf0 : ∀ (bs : List (BitVec 8)), bs.length = 32992 →
      (bs.drop 1488).take 512 = poly16ToBytes e2 →
      (∀ p ∈ kyberEncMWordOffs, (bs.drop p.1).take 4 = leBytes32 ((m.getD p.2 0#8).zeroExtend 32)) →
      ExtBufsMatch (prepInitBufs (ab 0) ro43Ptr zetasPtr dq43 dqZeta bs e2 m)
        [.init (ab 0) .full bs, .init ro43Ptr dq43 cst16_off2740Atom.bytes,
         .init zetasPtr dqZeta zetaAtom.bytes] := by
    intro bs hBsLen hBsE2 hBsM
    refine extBufsMatch_cons ?_ (extBufsMatch_cons ?_ (extBufsMatch_cons ?_ extBufsMatch_nil))
    · rw [← hBsLen]
      refine ExtBuf.Matches.init_stack (by omega) ?_ ?_
      · intro f k v hf hv _
        cases hf
        unfold prepE2Chunk16 at hv
        split at hv
        · rename_i hk; cases hv
          have hDrop : (bs.drop (16 * k)).take 16 = (((bs.drop 1488).take 512).drop (16 * (k - 93))).take 16 := by
            rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop,
              show 1488 + 16 * (k - 93) = 16 * k by omega]
          rw [hDrop, hBsE2, poly16ToBytes_chunk16 e2 ⟨k - 93, by omega⟩]
        · cases hv
      · intro g off v hg hv _
        cases hg
        unfold mWordLookup at hv
        cases hLk : lookupNat kyberEncMWordOffs off with
        | none => simp [hLk] at hv
        | some idx =>
            simp only [hLk, Option.some.injEq] at hv; subst hv
            have hMem : (off, idx) ∈ kyberEncMWordOffs := by
              have hAux : ∀ (xs : List (Nat × Nat)) (k v : Nat), lookupNat xs k = some v → (k, v) ∈ xs := by
                intro xs; induction xs with
                | nil => intro _ _ h; cases h
                | cons hd tl ih =>
                    intro k v h; simp only [lookupNat] at h
                    by_cases he : Nat.beq hd.1 k = true
                    · simp only [he, ↓reduceIte] at h; cases h
                      have hk : hd.1 = k := Nat.eq_of_beq_eq_true he
                      rcases hd with ⟨a, b⟩; dsimp only at hk; subst hk; exact List.mem_cons_self ..
                    · simp only [he] at h; exact List.mem_cons_of_mem _ (ih k v h)
              exact hAux kyberEncMWordOffs off idx hLk
            exact hBsM (off, idx) hMem
    · rw [cst16_off2740_bytes_eq]
      exact ExtBuf.Matches.init_const (by decide)
    · rw [← zetaAtom_bytes_len]
      exact ExtBuf.Matches.init_const (by rw [zetaAtom_bytes_len]; decide)
  refine Entails.trans ?_
    (wpPromotedBlock_step_blk_eq arm64V4Arch envCtx cfg ab (fun o _ => onExit o)
      (arm64WpSyscall_frame_l .erased cfg _) mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
      kyberEncV5_keptPlan_valid post tailPost 256 (blk := kyberBlk 256) (kyberBlk_lookup (by decide))
      (promoteBlock_ops_empty (keptAllocaPlan 32992) 256 (kyberBlk 256) rfl rfl)
      [.int .w64 (ab 0 + 10800#64), .int .w64 (ab 0 + 33056#64)] rs)
  change _ ⊢ arm64WpFuncM envCtx cfg onExit _ _ _
  rw [b256_ops_split, List.map_append, List.map_cons]
  have hArgs256 : [.int .w64 (ab 0 + 10800#64), .int .w64 (ab 0 + 33056#64)].reverse =
      ([.ptr 0 33056, .ptr 0 10800] : List SymVal).map (SymVal.eval bases) := by
    simp [SymVal.eval, bases, sbufs0, extBases, prepInitBufs]
  rw [hArgs256]
  have hBufMem0 : (ptsTo (ab 0) .full stack0 ∗ ptsTo ro43Ptr dq43 cst16_off2740Atom.bytes ∗
      ptsTo zetasPtr dqZeta zetaAtom.bytes ∗ F) ⊢
      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack0, .init ro43Ptr dq43 cst16_off2740Atom.bytes,
        .init zetasPtr dqZeta zetaAtom.bytes] ∗ F) := by
    simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]; sep_perm
  refine Entails.trans hBufMem0 ?_
  refine arm64WpFuncM_of_stepExtOpsFast hBases0 hSym hAlloca
    (b256_pre_eq (ab 0) ro43Ptr zetasPtr dq43 dqZeta stack0 e2 m)
    (hMatchBuf0 stack0 hLen hE2 hM) fun m1 hM1 => ?_
  rcases extBufsMatch_cons_elim hM1 with ⟨c0, m1', rfl, hMc0, hM1'⟩
  rcases extBufsMatch_cons_elim hM1' with ⟨c1, m1'', rfl, hMc1, hM1''⟩
  rcases extBufsMatch_cons_elim hM1'' with ⟨c2, m1''', rfl, hMc2, hM1'''⟩
  have hNil := extBufsMatch_nil_elim hM1'''; subst hNil
  rcases hMc0 with ⟨bs0', hC0, hLen0', _, _, hInit0', _⟩
  rcases hMc1 with ⟨bs1', hC1, _, _, hConst1', _⟩
  rcases hMc2 with ⟨bs2', hC2, _, _, hConst2', _⟩
  subst hC0; subst hC1; subst hC2
  have hbs0_eq : bs0' = stack0 := by
    dsimp only at hLen0'
    apply List.ext_getElem?
    intro i
    by_cases hi : i < 32992
    · exact hInit0' stack0 rfl i hi (fun _ hp => nomatch hp)
    · rw [List.getElem?_eq_none (by rw [hLen0']; omega), List.getElem?_eq_none (by rw [hLen]; omega)]
  have hbs1_eq : bs1' = cst16_off2740Atom.bytes := by
    rw [cst16_off2740_bytes_eq]; exact hConst1' _ rfl
  have hbs2_eq : bs2' = zetaAtom.bytes := hConst2' _ rfl
  subst bs0'; subst bs1'; subst bs2'
  dsimp only [evalPromotedOps]
  have hCallArgs : envGetList (prepSenv256.tail.map (SymVal.eval bases)) [5, 3, 7] =
      [.int .w64 (ab 0 + 12880#64), .int .w64 (ab 0 + 24768#64), .int .w64 2048#64] := by
    simp [envGetList, envGet, prepSenv256, SymVal.eval, bases, sbufs0, extBases, prepInitBufs]
  rw [hCallArgs]
  let dstBs := (stack0.drop 12880).take 2048
  let srcBs := (stack0.drop 24768).take 2048
  have hDstLen : dstBs.length = 2048 := by simp [dstBs, hLen]
  have hSrcLen : srcBs.length = 2048 := by simp [srcBs, hLen]
  let restStack :=
    ptsTo (ab 0) .full (stack0.take 12880) ∗
    ptsTo (ab 0 + 14928#64) .full ((stack0.drop 14928).take 9840) ∗
    ptsTo (ab 0 + 26816#64) .full (stack0.drop 26816)
  refine arm64WpFuncM_call (memcpyFullV4Spec 1 .full dstBs srcBs)
    (hCalls.memcpy_full_ok dstBs srcBs)
    (F := restStack ∗ ptsTo ro43Ptr dq43 cst16_off2740Atom.bytes ∗
      ptsTo zetasPtr dqZeta zetaAtom.bytes ∗ F) ?_ ?_
  · simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init,
      memcpyFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
    have h2048 : (2048#64).toNat = 2048 := rfl
    rw [h2048]
    have hSplit := ptsTo_split_disjoint2 (ab 0) stack0 12880 2048 24768 2048 (by omega) (by omega) (by omega)
    change ptsTo (ab 0) .full stack0 =
      ptsTo (ab 0) .full (stack0.take 12880) ∗
      ptsTo (ab 0 + 12880#64) .full dstBs ∗
      ptsTo (ab 0 + 14928#64) .full ((stack0.drop 14928).take 9840) ∗
      ptsTo (ab 0 + 24768#64) .full srcBs ∗
      ptsTo (ab 0 + 26816#64) .full (stack0.drop 26816) at hSplit
    rw [hSplit]
    dsimp only [restStack]
    refine Entails.trans (sep_pure_intro
      (φ := dstBs.length = 2048 ∧ srcBs.length = 2048 ∧
        (ab 0 + 12880#64).toNat + 2048 ≤ 2 ^ 64 ∧ (ab 0 + 24768#64).toNat + 2048 ≤ 2 ^ 64)
      ⟨hDstLen, hSrcLen,
       add_toNat_le_of_base_le hAb (by omega) (by omega),
       add_toNat_le_of_base_le hAb (by omega) (by omega)⟩
      (Entails.refl _)) (by sep_perm)
  · intro rets
    simp only [memcpyFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
    refine Entails.trans (Q := ⌜rets = [.int .w64 (ab 0 + 12880#64)]⌝ ∗
        (restStack ∗ ptsTo ro43Ptr dq43 cst16_off2740Atom.bytes ∗
          ptsTo zetasPtr dqZeta zetaAtom.bytes ∗ F ∗
          (ptsTo (ab 0 + 12880#64) .full srcBs ∗ ptsTo (ab 0 + 24768#64) .full srcBs)))
      (by sep_perm) (pure_sepConj_elim_left fun hRets => ?_)
    subst hRets
    let stackA := updateSlice stack0 12880 srcBs
    have hLenA : stackA.length = 32992 := by
      rw [updateSlice_length (by omega), hLen]
    have hMerge : (restStack ∗ ptsTo (ab 0 + 12880#64) .full srcBs ∗ ptsTo (ab 0 + 24768#64) .full srcBs) =
        ptsTo (ab 0) .full stackA := by
      have hM := ptsTo_merge_disjoint2 (ab 0) stack0 srcBs srcBs 12880 24768 (by omega) (by omega) (by omega)
      simp only [hSrcLen] at hM
      change (ptsTo (ab 0) .full (stack0.take 12880) ∗
        ptsTo (ab 0 + 12880#64) .full srcBs ∗
        ptsTo (ab 0 + 14928#64) .full ((stack0.drop 14928).take 9840) ∗
        ptsTo (ab 0 + 24768#64) .full srcBs ∗
        ptsTo (ab 0 + 26816#64) .full (stack0.drop 26816)) = _ at hM
      have hNoOp : updateSlice (updateSlice stack0 12880 srcBs) 24768 srcBs = stackA := by
        apply List.ext_getElem?
        intro i
        by_cases hi : 24768 ≤ i ∧ i < 24768 + 2048
        · have hSl := updateSlice_slice_eq (bs := stackA) (patch := srcBs) (off := 24768) (n := 2048)
            hSrcLen (by omega)
          have hAt := congrArg (fun l => l[i - 24768]?) hSl
          simp only [List.getElem?_take_of_lt (by omega : i - 24768 < 2048), List.getElem?_drop,
            show 24768 + (i - 24768) = i by omega] at hAt
          rw [hAt, updateSlice_getElem?_outside (by omega) (by omega)]
          simp only [srcBs, List.getElem?_take_of_lt (by omega : i - 24768 < 2048), List.getElem?_drop,
            show 24768 + (i - 24768) = i by omega]
        · rw [updateSlice_getElem?_outside (by rw [hLenA, hSrcLen]; omega) (by rw [hSrcLen]; omega)]
      dsimp only [restStack]
      rw [← hNoOp, ← hM]; sep_perm
    have hE2A : (stackA.drop 1488).take 512 = poly16ToBytes e2 := by
      rw [updateSlice_slice_disjoint (by omega) (by omega), hE2]
    have hMA : ∀ p ∈ kyberEncMWordOffs,
        (stackA.drop p.1).take 4 = leBytes32 ((m.getD p.2 0#8).zeroExtend 32) := by
      intro p hp
      have hpLe : p.1 + 4 ≤ 12880 := by
        rcases p with ⟨off, idx⟩
        have hAll : ∀ q ∈ kyberEncMWordOffs, q.1 + 4 ≤ 12880 := by decide
        exact hAll (off, idx) hp
      rw [updateSlice_slice_disjoint (by omega) (by omega)]
      exact hM p hp
    have hSum := extractPrepSummary_eq (ab 0) ro43Ptr zetasPtr dq43 dqZeta stackA e2 m
    unfold prepChain257_261 at hSum
    cases hP256 : prepPost256 (ab 0) ro43Ptr zetasPtr dq43 dqZeta stackA e2 m with
    | none => simp [hP256, extractPrepSummary] at hSum
    | some p256 =>
        rcases p256 with ⟨senv256, bufs256⟩
        simp only [hP256, Option.bind_some] at hSum
        let args257 := [82, 1, 0, 77, 113, 101, 112, 52, 58, 17, 20, 11, 29, 12, 8, 10, 7, 95].map (symEnvGet senv256)
        change extractPrepSummary ((stepExtBlock prepSymMap prepAllocaMap 257 args257 bufs256).bind _) = _ at hSum
        cases h257 : stepExtBlock prepSymMap prepAllocaMap 257 args257 bufs256 with
        | none => simp [h257, extractPrepSummary] at hSum
        | some p257 =>
            rcases p257 with ⟨nb257, args258, bufs258⟩
            simp only [h257, Option.bind_some] at hSum
            cases h258 : stepExtBlock prepSymMap prepAllocaMap 258 args258 bufs258 with
            | none => simp [h258, extractPrepSummary] at hSum
            | some p258 =>
                rcases p258 with ⟨nb258, args259, bufs259⟩
                simp only [h258, Option.bind_some] at hSum
                cases h259 : stepExtBlock prepSymMap prepAllocaMap 259 args259 bufs259 with
                | none => simp [h259, extractPrepSummary] at hSum
                | some p259 =>
                    rcases p259 with ⟨nb259, args260, bufs260⟩
                    simp only [h259, Option.bind_some] at hSum
                    cases h260 : stepExtBlock prepSymMap prepAllocaMap 260 args260 bufs260 with
                    | none => simp [h260, extractPrepSummary] at hSum
                    | some p260 =>
                        rcases p260 with ⟨nb260, args261, bufs261⟩
                        simp only [h260, Option.bind_some] at hSum
                        cases h261 : stepExtBlock prepSymMap prepAllocaMap 261 args261 bufs261 with
                        | none => simp [h261, extractPrepSummary] at hSum
                        | some p261 =>
                            rcases p261 with ⟨nb261, args262, bufs262⟩
                            simp only [h261] at hSum
                            cases bufs262 with
                            | nil => simp [extractPrepSummary] at hSum
                            | cons sb0 rest1 =>
                                cases rest1 with
                                | nil => simp [extractPrepSummary] at hSum
                                | cons sb1 rest2 =>
                                    cases rest2 with
                                    | nil => simp [extractPrepSummary] at hSum
                                    | cons sb2 rest3 =>
                                        cases rest3 with
                                        | cons _ _ => simp [extractPrepSummary] at hSum
                                        | nil =>
                                            simp only [extractPrepSummary, Option.some.injEq, Prod.mk.injEq] at hSum
                                            rcases hSum with ⟨hNb261, hArgs262, hSb0Base, hSb0Len, hSb0Dq, hSb0Init,
                                              hSb1Eq, hSb2Eq, hD8, hD2000, hD2032, hD2544, hD10800, hD12880, hD23152,
                                              hE2List, hDotList, hSpillList, hMsgList⟩
                                            subst hNb261; subst hArgs262
                                            have hEnv256 : ([.int .w64 (ab 0 + 12880#64)].reverse ++
                                                prepSenv256.tail.map (SymVal.eval bases)) =
                                                prepSenv256.map (SymVal.eval bases) := by
                                              simp [prepSenv256, SymVal.eval, bases, sbufs0, extBases, prepInitBufs]
                                            rw [hEnv256]
                                            have hBufMemA : (restStack ∗ ptsTo ro43Ptr dq43 cst16_off2740Atom.bytes ∗
                                                ptsTo zetasPtr dqZeta zetaAtom.bytes ∗ F ∗
                                                (ptsTo (ab 0 + 12880#64) .full srcBs ∗ ptsTo (ab 0 + 24768#64) .full srcBs)) ⊢
                                                (interpBufMem arm64V4Arch.logic
                                                  [.init (ab 0) .full stackA, .init ro43Ptr dq43 cst16_off2740Atom.bytes,
                                                   .init zetasPtr dqZeta zetaAtom.bytes] ∗ F) := by
                                              simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil,
                                                interpBufCell_arm64_init]
                                              rw [← hMerge]; sep_perm
                                            refine Entails.trans hBufMemA ?_
                                            have hBasesA : ∀ i sb, (prepInitBufs (ab 0) ro43Ptr zetasPtr dq43 dqZeta stackA e2 m)[i]? = some sb →
                                                sb.base = bases i := by
                                              intro i sb h
                                              cases i with
                                              | zero => simp [prepInitBufs] at h; subst h; rfl
                                              | succ i' => cases i' with
                                                | zero => simp [prepInitBufs] at h; subst h; rfl
                                                | succ i'' => cases i'' with
                                                  | zero => simp [prepInitBufs] at h; subst h; rfl
                                                  | succ _ => simp [prepInitBufs] at h
                                            rw [← List.append_nil (((kyberBlk 256).ops.drop 12).map PromotedOp.orig)]
                                            refine arm64WpFuncM_of_stepExtOpsFast hBasesA hSym hAlloca hP256
                                              (hMatchBuf0 stackA hLenA hE2A hMA) fun m257 hM257 => ?_
                                            simp only [evalPromotedOps, b256_term_eq, evalPromotedTerm,
                                              envGetList_map_ext, arm64WpFuncM_ret]
                                            have hNb257 : nb257 = 258 := stepExtBlock_nextBlk rfl h257
                                            have hNb258 : nb258 = 259 := stepExtBlock_nextBlk rfl h258
                                            have hNb259 : nb259 = 260 := stepExtBlock_nextBlk rfl h259
                                            have hNb260 : nb260 = 261 := stepExtBlock_nextBlk rfl h260
                                            subst hNb257; subst hNb258; subst hNb259; subst hNb260
                                            have hBases256 := stepExtOpsFast_bases hBasesA hP256
                                            have hBases258 := stepExtBlock_bases hBases256 h257
                                            have hBases259 := stepExtBlock_bases hBases258 h258
                                            have hBases260 := stepExtBlock_bases hBases259 h259
                                            have hBases261 := stepExtBlock_bases hBases260 h260
                                            have hReach257 : BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty)
                                                envCtx.symAddr ab cfg.tlsBase
                                                (fun out m' => out = .jump 262 (prepArgs262.map (SymVal.eval bases)) rs ∧
                                                  ExtBufsMatch [sb0, sb1, sb2] m')
                                                257 (args257.map (SymVal.eval bases)) rs m257 arm64BufRawSem :=
                                              bufReaches_of_stepExtBlock (kyberBlk_lookup (by decide)) hBases256 hSym hAlloca h257 hM257 fun m258 hM258 =>
                                              bufReaches_of_stepExtBlock (kyberBlk_lookup (by decide)) hBases258 hSym hAlloca h258 hM258 fun m259 hM259 =>
                                              bufReaches_of_stepExtBlock (kyberBlk_lookup (by decide)) hBases259 hSym hAlloca h259 hM259 fun m260 hM260 =>
                                              bufReaches_of_stepExtBlock (kyberBlk_lookup (by decide)) hBases260 hSym hAlloca h260 hM260 fun m261 hM261 =>
                                              bufReaches_of_stepExtBlock (kyberBlk_lookup (by decide)) hBases261 hSym hAlloca h261 hM261 fun m262 hM262 =>
                                                BufReaches.done _ _ _ _ ⟨rfl, hM262⟩
                                            refine arm64WpPromotedBlock_of_bufReaches kyberEncV5_keptPlan_valid
                                              (bufReaches_keptAllocaPlan hReach257) ?_ (fun _ _ _ h => by cases h.1)
                                            intro nb nvs nrs m262 ⟨hJump, hM262⟩
                                            cases hJump
                                            rcases extBufsMatch_cons_elim hM262 with ⟨c0', m262', rfl, hMc0', hM262'⟩
                                            rcases extBufsMatch_cons_elim hM262' with ⟨c1', m262'', rfl, hMc1', hM262''⟩
                                            rcases extBufsMatch_cons_elim hM262'' with ⟨c2', m262''', rfl, hMc2', hM262'''⟩
                                            have hNil2 := extBufsMatch_nil_elim hM262'''; subst hNil2
                                            rw [hSb1Eq] at hMc1'; rw [hSb2Eq] at hMc2'
                                            have hM0Copy := hMc0'
                                            rcases hMc0' with ⟨stack1, hC0', hLen1, _⟩
                                            rcases hMc1' with ⟨roBs1, hC1', _, _, hRoConst, _⟩
                                            rcases hMc2' with ⟨zBs1, hC2', _, _, hZConst, _⟩
                                            subst hC0'; subst hC1'; subst hC2'
                                            rw [hSb0Len] at hLen1
                                            have hRoEq : roBs1 = cst16_off2740Atom.bytes := by
                                              rw [cst16_off2740_bytes_eq]; exact hRoConst _ rfl
                                            have hZEq : zBs1 = zetaAtom.bytes := hZConst _ rfl
                                            subst roBs1; subst zBs1
                                            have hPres : ∀ lo n, lo + n ≤ 32992 → disjointAll sb0.dirty lo n = true →
                                                (stack1.drop lo).take n = (stackA.drop lo).take n := fun lo n hHi hDisj =>
                                              hM0Copy.slice_preserved rfl hSb0Init (by rw [hSb0Len]; exact hLenA) (by omega) hDisj
                                            have hA_disj : ∀ lo n, (lo + n ≤ 12880 ∨ 14928 ≤ lo) →
                                                (stackA.drop lo).take n = (stack0.drop lo).take n := fun lo n hd =>
                                              updateSlice_slice_disjoint (by omega) (by rw [hSrcLen]; omega)
                                            have h12880 : (stack1.drop 12880).take 2048 = (stack0.drop 24768).take 2048 := by
                                              rw [hPres 12880 2048 (by omega) hD12880]
                                              exact updateSlice_slice_eq hSrcLen (by omega)
                                            have hE2Out : (stack1.drop 31456).take 512 = poly16ToBytes e2 :=
                                              hM0Copy.poly16_eq_of_cache16 rfl fun k =>
                                                ⟨PolyVec128 e2 k, ofFn_eq_elem hE2List k, rfl⟩
                                            have hMsgOut : (stack1.drop 24768).take 512 =
                                                poly16ToBytes ((decodeAndDecompress 1 m).map fun c => BitVec.ofNat 16 c) :=
                                              hM0Copy.poly16_eq_of_cache16 rfl fun k =>
                                                ⟨hwDecompress1Raw (m.getD k.val 0#8),
                                                 ofFn_eq_elem hMsgList k,
                                                 by rw [hwDecompress1Raw_eq, hwDecompress1ByteVec_eq_polyVec128 hmLen]⟩
                                            have hDotOut : ∀ k : Fin 32, (stack1.drop (26816 + 16 * k.val)).take 16 = leBytes128 0#128 :=
                                              fun k => hM0Copy.chunk16_eq rfl (ofFn_eq_replicate hDotList k)
                                            have hSpillOut : ∀ k : Fin 13, (stack1.drop (2272 + 16 * k.val)).take 16 = leBytes128 0#128 :=
                                              fun k => hM0Copy.chunk16_eq rfl (ofFn_eq_replicate hSpillList k)
                                            refine Entails.trans ?_
                                              (hCont stack1 hLen1
                                                (by rw [hPres 8 8 (by omega) hD8, hA_disj 8 8 (by omega)])
                                                (by rw [hPres 2000 16 (by omega) hD2000, hA_disj 2000 16 (by omega)])
                                                (by rw [hPres 2032 16 (by omega) hD2032, hA_disj 2032 16 (by omega)])
                                                (by rw [hPres 2544 32 (by omega) hD2544, hA_disj 2544 32 (by omega)])
                                                (by rw [hPres 10800 2048 (by omega) hD10800, hA_disj 10800 2048 (by omega)])
                                                h12880
                                                (by rw [hPres 23152 1408 (by omega) hD23152, hA_disj 23152 1408 (by omega)])
                                                hE2Out hMsgOut hDotOut hSpillOut)
                                            rw [hSb0Base, hSb0Dq]
                                            simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil,
                                              interpBufCell_arm64_init]; sep_perm

/-! ## 5. Phase 6B (`b262..b269 → b270`): Rank-4 NTT Dot Product (`tHat · rHat`) -/

private def dotAccRegList (acc : Fin 32 → BitVec 128) : List SymVal :=
  [ .val (.v128 (acc ⟨31, by decide⟩)),
    .val (.v128 (acc ⟨23, by decide⟩)),
    .val (.v128 (acc ⟨24, by decide⟩)),
    .val (.v128 (acc ⟨26, by decide⟩)),
    .val (.v128 (acc ⟨27, by decide⟩)),
    .val (.v128 (acc ⟨28, by decide⟩)),
    .val (.v128 (acc ⟨29, by decide⟩)),
    .val (.v128 (acc ⟨30, by decide⟩)),
    .val (.v128 (acc ⟨13, by decide⟩)),
    .val (.v128 (acc ⟨14, by decide⟩)),
    .val (.v128 (acc ⟨15, by decide⟩)),
    .val (.v128 (acc ⟨16, by decide⟩)),
    .val (.v128 (acc ⟨17, by decide⟩)),
    .val (.v128 (acc ⟨18, by decide⟩)),
    .val (.v128 (acc ⟨19, by decide⟩)),
    .val (.v128 (acc ⟨20, by decide⟩)),
    .val (.v128 (acc ⟨21, by decide⟩)),
    .val (.v128 (acc ⟨22, by decide⟩)),
    .val (.v128 (acc ⟨25, by decide⟩)) ]

private def dotArgs262 (idx sym37Ptr tPtr rPtr x29Ptr outPtr : BitVec 64)
    (acc : Fin 32 → BitVec 128) : List SymVal :=
  [ .val (.int .w64 idx), .val (.int .w64 sym37Ptr),
    .val (.int .w64 62209#64), .val (.int .w64 3329#64),
    .val (.int .w64 tPtr), .val (.int .w64 rPtr), .val (.int .w64 x29Ptr),
    .val (.v128 0#128) ] ++ dotAccRegList acc ++ [ .val (.int .w64 outPtr) ]

private def dotArgs263 (idx1 sym37Ptr tPtr rPtr x29Ptr outPtr off : BitVec 64)
    (acc : Fin 32 → BitVec 128) (zPtrSv : SymVal) : List SymVal :=
  dotArgs262 idx1 sym37Ptr tPtr rPtr x29Ptr outPtr acc ++
    [ .val (.int .w64 off), zPtrSv ]

private def dotB262Buf (ab0 : BitVec 64) (stack : List (BitVec 8)) : List ExtBuf :=
  [ { base := ab0, len := 32992, dq := .full, initBs := some stack } ]

private def extractB262Summary (res : Option (BlockId × List SymVal × List ExtBuf)) :=
  match res with
  | some (blk, args, [sb0]) =>
      some (blk, args, sb0.base, sb0.len, sb0.dq, sb0.initBs,
        disjointAll sb0.dirty 0 28896,
        disjointAll sb0.dirty 29408 3584)
  | _ => none

private theorem extractB262Summary_eq (ab0 idx sym37Ptr tPtr rPtr x29Ptr outPtr : BitVec 64)
    (stack : List (BitVec 8)) (acc : Fin 32 → BitVec 128) :
    extractB262Summary
      (stepExtBlock (fun _ => none) prepAllocaMap 262
        (dotArgs262 idx sym37Ptr tPtr rPtr x29Ptr outPtr acc) (dotB262Buf ab0 stack)) =
      some (263,
        dotArgs263 (idx + 1#64) sym37Ptr tPtr rPtr x29Ptr outPtr 0#64 acc (.val (.int .w64 (0#64 ||| sym37Ptr))),
        ab0, 32992, .full, some stack, true, true) := by
  rfl

-- Inner loop b263..b267 single iteration on 4 tiny buffers [t32, r32, out32, z8]
private def dotInnerBufs (tB rB oB zB : BitVec 64) (dqZ : Dfrac)
    (tBs rBs oOld zBs : List (BitVec 8))
    (lhs0 lhs1 rhs0 rhs1 : BitVec 128) (z0 z1 z2 z3 : BitVec 16) : List ExtBuf :=
  [ { base := tB, len := 32, dq := .full, initBs := some tBs,
      chunk16 := some fun k => match k with | 0 => some lhs0 | 1 => some lhs1 | _ => none },
    { base := rB, len := 32, dq := .full, initBs := some rBs,
      chunk16 := some fun k => match k with | 0 => some rhs0 | 1 => some rhs1 | _ => none },
    { base := oB, len := 32, dq := .full, initBs := some oOld },
    { base := zB, len := 8, dq := dqZ, initBs := some zBs,
      word16 := some fun o => match o with
        | 0 => some z0 | 2 => some z1 | 4 => some z2 | 6 => some z3 | _ => none } ]

private def dotInnerStep263_266 (idx1 sym37Ptr tPtr rPtr x29Ptr outPtr off : BitVec 64)
    (acc : Fin 32 → BitVec 128) (bufs : List ExtBuf) :=
  let a263 := dotArgs263 idx1 sym37Ptr tPtr rPtr x29Ptr outPtr off acc (.ptr 3 6)
  (stepExtOpsFast (fun _ => none) (fun _ => none) (kyberBlk 263).ops a263.reverse bufs).bind fun (e263, b263) =>
  let c263 := symEnvGet e263 2
  let a264 := [41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 8].map (symEnvGet e263)
  (stepExtOpsFast (fun _ => none) (fun _ => none) (kyberBlk 264).ops a264.reverse b263).bind fun (e264, b264) =>
  let c264 := symEnvGet e264 2
  let a265 := [42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 8].map (symEnvGet e264)
  (stepExtOpsFast (fun _ => none) (fun _ => none) (kyberBlk 265).ops a265.reverse b264).bind fun (e265, b265) =>
  let c265 := symEnvGet e265 2
  let a266 := [43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 8].map (symEnvGet e265)
  (stepExtOpsFast (fun _ => none) (fun _ => none) (kyberBlk 266).ops a266.reverse b265).bind fun (e266, b266) =>
  let c266 := symEnvGet e266 2
  let a267 := [44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 10, 14, 8, 13, 12].map (symEnvGet e266)
  some (c263, c264, c265, c266, a267, b266)

private def dotInnerStep267 (a267 : List SymVal) (bufs : List ExtBuf) :=
  let senv2 := .ptr 1 0 :: .ptr 0 0 :: a267.reverse
  (stepExtOpsFast (fun _ => none) (fun _ => none) (((kyberBlk 267).ops.drop 2).take 44) senv2 bufs).bind fun (e46, b46) =>
  let senv47 := .ptr 2 0 :: e46
  (stepExtOpsFast (fun _ => none) (fun _ => none) ((kyberBlk 267).ops.drop 47) senv47 b46).bind fun (e91, b91) =>
  match b91 with
  | [sb0, sb1, sb2, sb3] =>
      some (symEnvGet e46 52, symEnvGet e46 51,
        symEnvGet e91 0,
        [122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 40, 93].map (symEnvGet e91),
        [122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95].map (symEnvGet e91),
        sb0, sb1, sb3,
        sb2.base, sb2.len, sb2.dq,
        lookupNat sb2.cache16 0, lookupNat sb2.cache16 16)
  | _ => none

private theorem dotInnerStep263_266_eq (tB rB oB zB idx1 sym37Ptr tPtr rPtr x29Ptr outPtr off : BitVec 64)
    (dqZ : Dfrac) (tBs rBs oOld zBs : List (BitVec 8)) (acc : Fin 32 → BitVec 128)
    (lhs0 lhs1 rhs0 rhs1 : BitVec 128) (z0 z1 z2 z3 : BitVec 16) :
    let bufs := dotInnerBufs tB rB oB zB dqZ tBs rBs oOld zBs lhs0 lhs1 rhs0 rhs1 z0 z1 z2 z3
    dotInnerStep263_266 idx1 sym37Ptr tPtr rPtr x29Ptr outPtr off acc bufs =
      some (.val (.bool (((z0.zeroExtend 64).truncate 32 - 32768#32) == 0#32)),
            .val (.bool (((z2.zeroExtend 64).truncate 32 - 32768#32) == 0#32)),
            .val (.bool (((z1.zeroExtend 64).truncate 32 - 32768#32) == 0#32)),
            .val (.bool (((z3.zeroExtend 64).truncate 32 - 32768#32) == 0#32)),
            dotArgs263 idx1 sym37Ptr tPtr rPtr x29Ptr outPtr off acc (.ptr 3 14) ++
              [.val (.int .w64 (z0.zeroExtend 64)), .val (.int .w64 (z3.zeroExtend 64)),
               .val (.int .w64 (z2.zeroExtend 64)), .val (.int .w64 (z1.zeroExtend 64))],
            bufs) := by
  rfl

private def nttMulChunkVecsZ (lhs0 lhs1 rhs0 rhs1 v20 v21 : BitVec 128) : BitVec 128 × BitVec 128 :=
  let v17 := dup8x16 62209#16
  let v18 := dup8x16 3329#16
  let v6 := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn2_8h lhs0 lhs1
  let v2 := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn1_8h lhs0 lhs1
  let v7 := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn2_8h rhs0 rhs1
  let v4 := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn1_8h rhs0 rhs1
  let v16a := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h v6 v7
  let v19a := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h v6 v7
  let v3a := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSmull4s false v4 v6
  let v6a := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSmull4s true v4 v6
  let v16b := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h v16a v17
  let v19b := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h v19a 1
  let v3b := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSmlal4s false v3a v7 v2
  let v6b := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSmlal4s true v6a v7 v2
  let v16c := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h v19b
    (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h v16b v18) 1)
  let v5a := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdExt16b v16c v16c 8
  let v16d := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSmlal4s false
    (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSmull4s false v16c v20) v4 v2
  let v5b := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSmlal4s true
    (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSmull4s false v5a v21) v4 v2
  let oddLo := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn1_8h v3b v6b
  let oddHi := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn2_8h v3b v6b
  let evLo := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn1_8h v16d v5b
  let evHi := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn2_8h v16d v5b
  let oddRed := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h oddHi
    (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h oddLo v17) v18) 1)
  let evRed := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h evHi
    (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h evLo v17) v18) 1)
  Encaps2NttMulPure.unshufflePair evRed oddRed

private def rawZetaPairVec (za zb : BitVec 16) : BitVec 128 :=
  LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns16
    (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns16
      (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns16
        (((za.zeroExtend 64).truncate 32).zeroExtend 128)
        1 ((zb.zeroExtend 64).truncate 16))
      2 (((0#32 - (za.zeroExtend 64).truncate 32).zeroExtend 64).truncate 16))
    3 (((0#32 - (zb.zeroExtend 64).truncate 32).zeroExtend 64).truncate 16)

private theorem nttMulChunkVecsZ_raw_eq (lhs0 lhs1 rhs0 rhs1 : BitVec 128) (z0 z1 z2 z3 : BitVec 16) :
    nttMulChunkVecsZ lhs0 lhs1 rhs0 rhs1 (rawZetaPairVec z0 z2) (rawZetaPairVec z1 z3) =
      nttMulChunkVecs lhs0 lhs1 rhs0 rhs1 z0 z1 z2 z3 := by
  have hz32 : ∀ z : BitVec 16, (z.zeroExtend 64).truncate 32 = z.zeroExtend 32 := fun _ => by bv_solve
  have hz16 : ∀ z : BitVec 16, (z.zeroExtend 64).truncate 16 = z := fun _ => by bv_solve
  have hneg : ∀ z : BitVec 16, ((0#32 - z.zeroExtend 32).zeroExtend 64).truncate 16 = -z :=
    fun _ => by bv_solve
  unfold rawZetaPairVec
  simp only [hz32, hz16, hneg]
  rfl

private theorem dotInnerStep267_eq (tB rB oB zB idx1 sym37Ptr tPtr rPtr x29Ptr outPtr off : BitVec 64)
    (dqZ : Dfrac) (tBs rBs oOld zBs : List (BitVec 8)) (acc : Fin 32 → BitVec 128)
    (lhs0 lhs1 rhs0 rhs1 : BitVec 128) (z0 z1 z2 z3 : BitVec 16) :
    let bufs := dotInnerBufs tB rB oB zB dqZ tBs rBs oOld zBs lhs0 lhs1 rhs0 rhs1 z0 z1 z2 z3
    let a267 := dotArgs263 idx1 sym37Ptr tPtr rPtr x29Ptr outPtr off acc (.ptr 3 14) ++
      [.val (.int .w64 (z0.zeroExtend 64)), .val (.int .w64 (z3.zeroExtend 64)),
       .val (.int .w64 (z2.zeroExtend 64)), .val (.int .w64 (z1.zeroExtend 64))]
    let res := nttMulChunkVecsZ lhs0 lhs1 rhs0 rhs1 (rawZetaPairVec z0 z2) (rawZetaPairVec z1 z3)
    dotInnerStep267 a267 bufs =
      some (.val (.int .w64 outPtr), .val (.int .w64 off),
            .val (.bool (!((off + 32#64 - 512#64) == 0#64))),
            dotArgs263 idx1 sym37Ptr tPtr rPtr x29Ptr outPtr (off + 32#64) acc (.ptr 3 14),
            dotArgs262 idx1 sym37Ptr tPtr rPtr x29Ptr outPtr acc,
            bufs[0]!, bufs[1]!, bufs[3]!,
            oB, 32, .full, some res.1, some res.2) := by
  rfl

-- Check b268..b269 single-eval summary
private def dotB268Chunk16 (acc prod : Fin 32 → BitVec 128) (k : Nat) : Option (BitVec 128) :=
  if h1 : 142 ≤ k ∧ k < 155 then some (acc ⟨12 - (k - 142), by omega⟩)
  else if h2 : 1806 ≤ k ∧ k < 1838 then some (prod ⟨k - 1806, by omega⟩)
  else none

private def dotB268Buf (ab0 : BitVec 64) (stack : List (BitVec 8))
    (acc prod : Fin 32 → BitVec 128) : List ExtBuf :=
  [ { base := ab0, len := 32992, dq := .full, initBs := some stack,
      chunk16 := some (dotB268Chunk16 acc prod) } ]

private def dotStep268_269 (ab0 idx1 sym37Ptr tPtr rPtr x29Ptr outPtr : BitVec 64)
    (stack : List (BitVec 8)) (acc prod : Fin 32 → BitVec 128) :=
  (stepExtBlock (fun _ => none) prepAllocaMap 268
    (dotArgs262 idx1 sym37Ptr tPtr rPtr x29Ptr outPtr acc) (dotB268Buf ab0 stack acc prod)).bind
    fun (_, args269, bufs269) =>
  (stepExtOpsFast (fun _ => none) prepAllocaMap (kyberBlk 269).ops args269.reverse bufs269).bind
    fun (e269, bufs270) =>
  match bufs270 with
  | [sb0] =>
      some (symEnvGet e269 0,
        [112, 111, 110, 109, 108, 107, 106, 105, 10, 42, 30, 22, 26, 14, 18, 8, 93, 70, 74, 62, 66, 54, 58, 46, 50, 38, 34, 79].map (symEnvGet e269),
        [106].map (symEnvGet e269),
        sb0.base, sb0.len, sb0.dq, sb0.initBs,
        disjointAll sb0.dirty 8 8,
        disjointAll sb0.dirty 2000 16,
        disjointAll sb0.dirty 2032 16,
        disjointAll sb0.dirty 2544 32,
        disjointAll sb0.dirty 10800 2048,
        disjointAll sb0.dirty 12880 2048,
        disjointAll sb0.dirty 23152 1408,
        disjointAll sb0.dirty 24768 512,
        disjointAll sb0.dirty 31456 512,
        List.ofFn (fun k : Fin 32 => lookupNat sb0.cache16 (26816 + 16 * k.val)),
        List.ofFn (fun k : Fin 13 => lookupNat sb0.cache16 (2272 + 16 * k.val)))
  | _ => none

set_option maxRecDepth 2048 in
private theorem dotStep268_269_eq (ab0 idx1 sym37Ptr tPtr rPtr x29Ptr outPtr : BitVec 64)
    (stack : List (BitVec 8)) (acc prod : Fin 32 → BitVec 128) :
    let acc' : Fin 32 → BitVec 128 := fun k => simdAdd8h (prod k) (acc k)
    dotStep268_269 ab0 idx1 sym37Ptr tPtr rPtr x29Ptr outPtr stack acc prod =
      some (.val (.bool (!(idx1 - 4#64 == 0#64))),
        dotArgs262 idx1 sym37Ptr (tPtr + 512#64) (rPtr + 512#64) x29Ptr outPtr acc',
        [.val (.int .w64 x29Ptr)],
        ab0, 32992, .full, some stack,
        true, true, true, true, true, true, true, true, true,
        List.ofFn (fun k : Fin 32 => some (acc' k)),
        List.ofFn (fun k : Fin 13 => some (acc' ⟨12 - k.val, by omega⟩))) := by
  rfl

private theorem zeta_ne_0x8000_check {z : BitVec 16} (hz : z ≠ 0x8000#16) :
    (((z.zeroExtend 64).truncate 32 - 32768#32) == 0#32) = false := by
  cases h : (((z.zeroExtend 64).truncate 32 - 32768#32) == 0#32) with
  | false => rfl
  | true =>
      exfalso; apply hz
      have hEq : (z.zeroExtend 64).truncate 32 - 32768#32 = 0#32 := eq_of_beq h
      bv_solve

private theorem zetaAtom_slice2 {k : Nat} (hk : k < 128) :
    (zetaAtom.bytes.drop (2 * k)).take 2 = Val.encodeLE .w16 (.int .w16 (zetaTableAt k)) := by
  rw [← zetaAtom_word16 hk]
  let sl := (zetaAtom.bytes.drop (2 * k)).take 2
  have hLen : sl.length = 2 := by simp [sl, zetaAtom_bytes_len]; omega
  have hB : ∀ j < 2, sl.getD j 0#8 = zetaAtom.bytes.getD (2 * k + j) 0#8 := by
    intro j hj; simp only [sl, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, List.getElem?_drop]
  have hW : word16OfBytesLE zetaAtom.bytes (2 * k) = word16OfBytesLE sl 0 := by
    simp only [word16OfBytesLE, Nat.zero_add]
    rw [hB 1 (by decide), hB 0 (by decide)]
    simp only [Nat.add_zero]
  rw [hW]
  exact (Val.encodeLE_decodeLE .w16 hLen).symm

private theorem dotInner_cond_eq {c : Nat} (hc : c < 16) :
    (!((BitVec.ofNat 64 (32 * c) + 32#64 - 512#64) == 0#64)) = decide (c + 1 < 16) := by
  have hAdd : BitVec.ofNat 64 (32 * c) + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) := by
    rw [← BitVec.ofNat_add]; congr 1
  rw [hAdd]
  by_cases hlt : c + 1 < 16
  · simp only [hlt, decide_true]
    cases h : (BitVec.ofNat 64 (32 * (c + 1)) - 512#64 == 0#64) with
    | false => rfl
    | true =>
        exfalso
        have hSub : BitVec.ofNat 64 (32 * (c + 1)) = 512#64 := by
          have := eq_of_beq h; bv_solve
        have hN := congrArg BitVec.toNat hSub
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 * (c + 1) < 2 ^ 64),
          Nat.mod_eq_of_lt (by decide : 512 < 2 ^ 64)] at hN
        omega
  · have heq : c + 1 = 16 := by omega
    simp only [heq]
    decide

private theorem b267_ops_split :
    (kyberBlk 267).ops =
      [Op.pure (.bin .add .w64) [29, 5], Op.pure (.bin .add .w64) [29, 6]] ++
      ((((kyberBlk 267).ops.drop 2).take 44) ++
        ([Op.pure (.bin .add .w64) [52, 51]] ++ (kyberBlk 267).ops.drop 47)) := rfl

private theorem step_b263_b267_iter
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {idx1 sym37Ptr tPtr rPtr x29Ptr outPtr zetasPtr : BitVec 64} {dqZ : Dfrac}
    {acc : Fin 32 → BitVec 128} {tPoly rPoly : Poly16} {oOld : List (BitVec 8)}
    {c : Nat} (hc : c < 16) (hoLen : oOld.length = 32) {rs : RegEnv}
    {Stop : StepOutcome → BufMem → Prop}
    (hCont : ∀ oNew : List (BitVec 8),
      oNew = leBytes128 (PolyVec128 (neonPolyNttMul16 tPoly rPoly) ⟨2 * c, by omega⟩) ++
             leBytes128 (PolyVec128 (neonPolyNttMul16 tPoly rPoly) ⟨2 * c + 1, by omega⟩) →
      let mNext : BufMem :=
        [.init (tPtr + BitVec.ofNat 64 (32 * c)) .full (((poly16ToBytes tPoly).drop (32 * c)).take 32),
         .init (rPtr + BitVec.ofNat 64 (32 * c)) .full (((poly16ToBytes rPoly).drop (32 * c)).take 32),
         .init (outPtr + BitVec.ofNat 64 (32 * c)) .full oNew,
         .init (zetasPtr + BitVec.ofNat 64 (128 + 8 * c)) dqZ ((zetaAtom.bytes.drop (128 + 8 * c)).take 8)]
      if c + 1 < 16 then
        BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 263
          ((dotArgs263 idx1 sym37Ptr tPtr rPtr x29Ptr outPtr (BitVec.ofNat 64 (32 * (c + 1))) acc
            (.val (.int .w64 (zetasPtr + BitVec.ofNat 64 (134 + 8 * (c + 1)))))).map
              (SymVal.eval fun _ => 0#64)) rs mNext arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 268
          ((dotArgs262 idx1 sym37Ptr tPtr rPtr x29Ptr outPtr acc).map
            (SymVal.eval fun _ => 0#64)) rs mNext arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 263
      ((dotArgs263 idx1 sym37Ptr tPtr rPtr x29Ptr outPtr (BitVec.ofNat 64 (32 * c)) acc
        (.val (.int .w64 (zetasPtr + BitVec.ofNat 64 (134 + 8 * c))))).map
          (SymVal.eval fun _ => 0#64)) rs
      [.init (tPtr + BitVec.ofNat 64 (32 * c)) .full (((poly16ToBytes tPoly).drop (32 * c)).take 32),
       .init (rPtr + BitVec.ofNat 64 (32 * c)) .full (((poly16ToBytes rPoly).drop (32 * c)).take 32),
       .init (outPtr + BitVec.ofNat 64 (32 * c)) .full oOld,
       .init (zetasPtr + BitVec.ofNat 64 (128 + 8 * c)) dqZ ((zetaAtom.bytes.drop (128 + 8 * c)).take 8)]
      arm64BufRawSem := by
  let tB := tPtr + BitVec.ofNat 64 (32 * c)
  let rB := rPtr + BitVec.ofNat 64 (32 * c)
  let oB := outPtr + BitVec.ofNat 64 (32 * c)
  let zB := zetasPtr + BitVec.ofNat 64 (128 + 8 * c)
  let lhs0 := PolyVec128 tPoly ⟨2 * c, by omega⟩
  let lhs1 := PolyVec128 tPoly ⟨2 * c + 1, by omega⟩
  let rhs0 := PolyVec128 rPoly ⟨2 * c, by omega⟩
  let rhs1 := PolyVec128 rPoly ⟨2 * c + 1, by omega⟩
  let z0 := zetaTableAt (64 + 4 * c)
  let z1 := zetaTableAt (64 + 4 * c + 1)
  let z2 := zetaTableAt (64 + 4 * c + 2)
  let z3 := zetaTableAt (64 + 4 * c + 3)
  let off := BitVec.ofNat 64 (32 * c)
  let tBs := ((poly16ToBytes tPoly).drop (32 * c)).take 32
  let rBs := ((poly16ToBytes rPoly).drop (32 * c)).take 32
  let zBs := (zetaAtom.bytes.drop (128 + 8 * c)).take 8
  let sbufs0 := dotInnerBufs tB rB oB zB dqZ tBs rBs oOld zBs lhs0 lhs1 rhs0 rhs1 z0 z1 z2 z3
  let bases := extBases sbufs0
  have hBases0 : ∀ i sb, sbufs0[i]? = some sb → sb.base = bases i := extBases_agree sbufs0
  have hSym : ∀ (s : SymId) (sv : SymVal), (fun _ : SymId => (none : Option SymVal)) s = some sv →
      SymVal.eval bases sv = .int .w64 (symAddr s) := fun _ _ h => by cases h
  have hAlloca : ∀ (slot : AllocaId) (sv : SymVal), (fun _ : AllocaId => (none : Option SymVal)) slot = some sv →
      SymVal.eval bases sv = .int .w64 (ab slot) := fun _ _ h => by cases h
  have hZ6 : zB + 6#64 = zetasPtr + BitVec.ofNat 64 (134 + 8 * c) := by
    simp only [zB, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hZ14 : zB + 14#64 = zetasPtr + BitVec.ofNat 64 (134 + 8 * (c + 1)) := by
    simp only [zB, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hArgs263Eq :
      ((dotArgs263 idx1 sym37Ptr tPtr rPtr x29Ptr outPtr off acc
        (.val (.int .w64 (zetasPtr + BitVec.ofNat 64 (134 + 8 * c))))).map
          (SymVal.eval fun _ => 0#64)) =
      ((dotArgs263 idx1 sym37Ptr tPtr rPtr x29Ptr outPtr off acc (.ptr 3 6)).map
        (SymVal.eval bases)) := by
    simp only [dotArgs263, dotArgs262, dotAccRegList, List.map_append, List.map_cons, List.map_nil,
      SymVal.eval, bases, sbufs0, extBases, dotInnerBufs,
      List.getElem?_cons_succ, List.getElem?_cons_zero, hZ6]
  rw [hArgs263Eq]
  have hMatchPoly32 : ∀ (p : Poly16) (base : BitVec 64),
      ExtBuf.Matches
        { base := base, len := 32, dq := .full,
          initBs := some (((poly16ToBytes p).drop (32 * c)).take 32),
          chunk16 := some fun k => match k with
            | 0 => some (PolyVec128 p ⟨2 * c, by omega⟩)
            | 1 => some (PolyVec128 p ⟨2 * c + 1, by omega⟩)
            | _ => none }
        (.init base .full (((poly16ToBytes p).drop (32 * c)).take 32)) := by
    intro p base
    have hLenP : (poly16ToBytes p).length = 512 :=
      LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs.poly16ToBytes_length p
    have hLen32 : (((poly16ToBytes p).drop (32 * c)).take 32).length = 32 := by simp [hLenP]; omega
    have hM := ExtBuf.Matches.init_stack (base := base) (bs := ((poly16ToBytes p).drop (32 * c)).take 32)
      (ch := some fun k => match k with
        | 0 => some (PolyVec128 p ⟨2 * c, by omega⟩)
        | 1 => some (PolyVec128 p ⟨2 * c + 1, by omega⟩)
        | _ => none)
      (w32 := none) (by omega) ?_ (fun _ _ _ h => by cases h)
    · rwa [hLen32] at hM
    · intro f k v hf hv _
      cases hf
      have hDrop : ∀ j, j < 2 →
          ((((poly16ToBytes p).drop (32 * c)).take 32).drop (16 * j)).take 16 =
            ((poly16ToBytes p).drop (16 * (2 * c + j))).take 16 := by
        intro j hj
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop,
          show 32 * c + 16 * j = 16 * (2 * c + j) by omega]
      cases k with
      | zero =>
          simp at hv; subst hv
          rw [hDrop 0 (by decide), Nat.add_zero]
          exact poly16ToBytes_chunk16 p ⟨2 * c, by omega⟩
      | succ k' => cases k' with
        | zero =>
            simp at hv; subst hv
            rw [hDrop 1 (by decide)]
            exact poly16ToBytes_chunk16 p ⟨2 * c + 1, by omega⟩
        | succ _ => cases hv
  have hMatchZ8 : ExtBuf.Matches
      { base := zB, len := 8, dq := dqZ, initBs := some zBs,
        word16 := some fun o => match o with
          | 0 => some z0 | 2 => some z1 | 4 => some z2 | 6 => some z3 | _ => none }
      (.init zB dqZ zBs) := by
    have hLen8 : zBs.length = 8 := by simp [zBs, zetaAtom_bytes_len]; omega
    have hM := ExtBuf.Matches.init_ro_w16 (base := zB) (dq := dqZ) (bs := zBs)
      (w16 := fun o => match o with
        | 0 => some z0 | 2 => some z1 | 4 => some z2 | 6 => some z3 | _ => none)
      (by omega) ?_
    · rwa [hLen8] at hM
    · intro o v hv _
      have hSl : ∀ j < 4,
          (zBs.drop (2 * j)).take 2 =
            (zetaAtom.bytes.drop (2 * (64 + 4 * c + j))).take 2 := by
        intro j hj
        simp only [zBs]
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop,
          show 128 + 8 * c + 2 * j = 2 * (64 + 4 * c + j) by omega]
      by_cases h0 : o = 0
      · subst h0; have hv' : v = z0 := (Option.some.inj hv).symm; rw [hv']
        rw [hSl 0 (by decide), Nat.add_zero]; exact zetaAtom_slice2 (by omega)
      by_cases h2 : o = 2
      · subst h2; have hv' : v = z1 := (Option.some.inj hv).symm; rw [hv']
        rw [hSl 1 (by decide)]; exact zetaAtom_slice2 (by omega)
      by_cases h4 : o = 4
      · subst h4; have hv' : v = z2 := (Option.some.inj hv).symm; rw [hv']
        rw [hSl 2 (by decide)]; exact zetaAtom_slice2 (by omega)
      by_cases h6 : o = 6
      · subst h6; have hv' : v = z3 := (Option.some.inj hv).symm; rw [hv']
        rw [hSl 3 (by decide)]; exact zetaAtom_slice2 (by omega)
      exfalso
      have hNone : (match o with | 0 => some z0 | 2 => some z1 | 4 => some z2 | 6 => some z3 | _ => none) = none := by
        rcases o with _ | _ | _ | _ | _ | _ | _ | _ <;> simp_all
      rw [hNone] at hv; cases hv
  have hMatchO : ExtBuf.Matches { base := oB, len := 32, dq := .full, initBs := some oOld } (.init oB .full oOld) := by
    have hM := ExtBuf.Matches.init_stack (base := oB) (bs := oOld) (ch := none) (w32 := none)
      (by omega) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    rwa [hoLen] at hM
  have hMatch0 : ExtBufsMatch sbufs0
      [.init tB .full tBs, .init rB .full rBs, .init oB .full oOld, .init zB dqZ zBs] :=
    extBufsMatch_cons (hMatchPoly32 tPoly tB)
      (extBufsMatch_cons (hMatchPoly32 rPoly rB)
        (extBufsMatch_cons hMatchO
          (extBufsMatch_cons hMatchZ8 extBufsMatch_nil)))
  have h263_6 := dotInnerStep263_266_eq tB rB oB zB idx1 sym37Ptr tPtr rPtr x29Ptr outPtr off dqZ
    tBs rBs oOld zBs acc lhs0 lhs1 rhs0 rhs1 z0 z1 z2 z3
  dsimp only [dotInnerStep263_266] at h263_6
  change (stepExtOpsFast (fun _ => none) (fun _ => none) (kyberBlk 263).ops
      (dotArgs263 idx1 sym37Ptr tPtr rPtr x29Ptr outPtr off acc (.ptr 3 6)).reverse sbufs0).bind _ = _ at h263_6
  cases h263 : stepExtOpsFast (fun _ => none) (fun _ => none) (kyberBlk 263).ops
      (dotArgs263 idx1 sym37Ptr tPtr rPtr x29Ptr outPtr off acc (.ptr 3 6)).reverse sbufs0 with
  | none => simp [h263] at h263_6
  | some p263 =>
      rcases p263 with ⟨e263, b263⟩
      simp only [h263, Option.bind_some] at h263_6
      cases h264 : stepExtOpsFast (fun _ => none) (fun _ => none) (kyberBlk 264).ops
          ([41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 8].map (symEnvGet e263)).reverse b263 with
      | none => rw [h264] at h263_6; cases h263_6
      | some p264 =>
          rcases p264 with ⟨e264, b264⟩
          rw [h264] at h263_6; simp only [Option.bind_some] at h263_6
          cases h265 : stepExtOpsFast (fun _ => none) (fun _ => none) (kyberBlk 265).ops
              ([42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 8].map (symEnvGet e264)).reverse b264 with
          | none => rw [h265] at h263_6; cases h263_6
          | some p265 =>
              rcases p265 with ⟨e265, b265⟩
              rw [h265] at h263_6; simp only [Option.bind_some] at h263_6
              cases h266 : stepExtOpsFast (fun _ => none) (fun _ => none) (kyberBlk 266).ops
                  ([43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 8].map (symEnvGet e265)).reverse b265 with
              | none => rw [h266] at h263_6; cases h263_6
              | some p266 =>
                  rcases p266 with ⟨e266, b266⟩
                  rw [h266] at h263_6; simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h263_6
                  rcases h263_6 with ⟨hC263, hC264, hC265, hC266, hA267, hB266⟩
                  subst hB266
                  have hBases263 := stepExtOpsFast_bases hBases0 h263
                  have hBases264 := stepExtOpsFast_bases hBases263 h264
                  have hBases265 := stepExtOpsFast_bases hBases264 h265
                  have hZ0Ne : z0 ≠ 0x8000#16 := by
                    simpa [z0, zetaAtom_word16 (by omega : 64 + 4 * c < 128)] using
                      zetaAtom_word16_ne_0x8000 (by omega : 64 + 4 * c < 128)
                  have hZ1Ne : z1 ≠ 0x8000#16 := by
                    simpa [z1, zetaAtom_word16 (by omega : 64 + 4 * c + 1 < 128)] using
                      zetaAtom_word16_ne_0x8000 (by omega : 64 + 4 * c + 1 < 128)
                  have hZ2Ne : z2 ≠ 0x8000#16 := by
                    simpa [z2, zetaAtom_word16 (by omega : 64 + 4 * c + 2 < 128)] using
                      zetaAtom_word16_ne_0x8000 (by omega : 64 + 4 * c + 2 < 128)
                  have hZ3Ne : z3 ≠ 0x8000#16 := by
                    simpa [z3, zetaAtom_word16 (by omega : 64 + 4 * c + 3 < 128)] using
                      zetaAtom_word16_ne_0x8000 (by omega : 64 + 4 * c + 3 < 128)
                  refine bufReaches_condBr_of_stepExtOpsFast (cond := false) (kyberBlk_lookup (by decide)) rfl
                    hBases0 hSym hAlloca h263
                    (by rw [hC263, SymVal.eval, zeta_ne_0x8000_check hZ0Ne]) hMatch0 fun m264 hM264 => ?_
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  refine bufReaches_condBr_of_stepExtOpsFast (cond := false) (kyberBlk_lookup (by decide)) rfl
                    hBases263 hSym hAlloca h264
                    (by rw [hC264, SymVal.eval, zeta_ne_0x8000_check hZ2Ne]) hM264 fun m265 hM265 => ?_
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  refine bufReaches_condBr_of_stepExtOpsFast (cond := false) (kyberBlk_lookup (by decide)) rfl
                    hBases264 hSym hAlloca h265
                    (by rw [hC265, SymVal.eval, zeta_ne_0x8000_check hZ1Ne]) hM265 fun m266 hM266 => ?_
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  refine bufReaches_condBr_of_stepExtOpsFast (cond := false) (kyberBlk_lookup (by decide)) rfl
                    hBases265 hSym hAlloca h266
                    (by rw [hC266, SymVal.eval, zeta_ne_0x8000_check hZ3Ne]) hM266 fun m267 hM267 => ?_
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [hA267]
                  -- Now step b267 using dotInnerStep267_eq
                  let a267 := dotArgs263 idx1 sym37Ptr tPtr rPtr x29Ptr outPtr off acc (.ptr 3 14) ++
                    [.val (.int .w64 (z0.zeroExtend 64)), .val (.int .w64 (z3.zeroExtend 64)),
                     .val (.int .w64 (z2.zeroExtend 64)), .val (.int .w64 (z1.zeroExtend 64))]
                  have h267 := dotInnerStep267_eq tB rB oB zB idx1 sym37Ptr tPtr rPtr x29Ptr outPtr off dqZ
                    tBs rBs oOld zBs acc lhs0 lhs1 rhs0 rhs1 z0 z1 z2 z3
                  unfold dotInnerStep267 at h267
                  dsimp only at h267
                  cases hMid1 : stepExtOpsFast (fun _ => none) (fun _ => none) (((kyberBlk 267).ops.drop 2).take 44)
                      (.ptr 1 0 :: .ptr 0 0 :: a267.reverse) sbufs0 with
                  | none => rw [hMid1] at h267; cases h267
                  | some p46 =>
                      rcases p46 with ⟨e46, b46⟩
                      rw [hMid1] at h267; simp only [Option.bind_some] at h267
                      cases hMid2 : stepExtOpsFast (fun _ => none) (fun _ => none) ((kyberBlk 267).ops.drop 47)
                          (.ptr 2 0 :: e46) b46 with
                      | none => rw [hMid2] at h267; cases h267
                      | some p91 =>
                          rcases p91 with ⟨e91, b91⟩
                          rw [hMid2] at h267; simp only [Option.bind_some] at h267
                          cases b91 with
                          | nil => simp at h267
                          | cons sb0' r1 => cases r1 with
                            | nil => simp at h267
                            | cons sb1' r2 => cases r2 with
                              | nil => simp at h267
                              | cons sb2' r3 => cases r3 with
                                | nil => simp at h267
                                | cons sb3' r4 => cases r4 with
                                  | cons _ _ => simp at h267
                                  | nil =>
                                      simp only [Option.some.injEq, Prod.mk.injEq] at h267
                                      rcases h267 with ⟨hE52, hE51, hCond267, hLoopArgs, hExitArgs,
                                        hSb0Eq, hSb1Eq, hSb3Eq, hSb2Base, hSb2Len, hSb2Dq, hOut0, hOut1⟩
                                      refine BufReaches.step_blk_eq (kyberBlk_lookup (by decide))
                                        (promoteBlock_ops_empty Mem2RegPlan.empty 267 (kyberBlk 267) rfl rfl) ?_
                                      rw [b267_ops_split, List.map_append, List.map_append, List.map_append,
                                          ← List.map_reverse]
                                      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
                                        evalPromotedOps]
                                      have hG : ∀ e k, envGet (e.map (SymVal.eval bases)) k = (symEnvGet e k).eval bases := fun e k => by
                                        simp only [envGet, symEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]
                                        cases e[k]? <;> rfl
                                      have hOp0 : evalCorePureOp symAddr ab tls (.bin .add .w64)
                                          [envGet (a267.reverse.map (SymVal.eval bases)) 29,
                                           envGet (a267.reverse.map (SymVal.eval bases)) 5] =
                                          (SymVal.ptr 0 0).eval bases := by
                                        rw [hG, hG]; rfl
                                      rw [hOp0]
                                      have hOp1 : evalCorePureOp symAddr ab tls (.bin .add .w64)
                                          [envGet ((SymVal.ptr 0 0).eval bases :: a267.reverse.map (SymVal.eval bases)) 29,
                                           envGet ((SymVal.ptr 0 0).eval bases :: a267.reverse.map (SymVal.eval bases)) 6] =
                                          (SymVal.ptr 1 0).eval bases := by
                                        have h1 : (SymVal.ptr 0 0).eval bases :: a267.reverse.map (SymVal.eval bases) =
                                            (.ptr 0 0 :: a267.reverse).map (SymVal.eval bases) := rfl
                                        rw [h1, hG, hG]; rfl
                                      rw [hOp1]
                                      change BufFuncMReaches m267
                                        (evalPromotedOps symAddr ab tls
                                          ((((kyberBlk 267).ops.drop 2).take 44).map .orig ++
                                            ([.orig (.pure (.bin .add .w64) [52, 51])] ++ ((kyberBlk 267).ops.drop 47).map .orig))
                                          ((.ptr 1 0 :: .ptr 0 0 :: a267.reverse).map (SymVal.eval bases)) rs _) _ arm64BufRawSem
                                      refine bufFuncMReaches_of_stepExtOpsFast hBases0 hSym hAlloca hMid1 hM267 fun m46 hM46 => ?_
                                      have hBases46 := stepExtOpsFast_bases hBases0 hMid1
                                      simp only [List.cons_append, List.nil_append, evalPromotedOps]
                                      have hOp46 : evalCorePureOp symAddr ab tls (.bin .add .w64)
                                          [envGet (e46.map (SymVal.eval bases)) 52,
                                           envGet (e46.map (SymVal.eval bases)) 51] =
                                          (SymVal.ptr 2 0).eval bases := by
                                        rw [hG, hG, hE52, hE51]; rfl
                                      simp only [envGetList, List.map_cons, List.map_nil]
                                      rw [hOp46]
                                      change BufFuncMReaches m46
                                        (evalPromotedOps symAddr ab tls
                                          (((kyberBlk 267).ops.drop 47).map .orig ++ [])
                                          ((.ptr 2 0 :: e46).map (SymVal.eval bases)) rs _) _ arm64BufRawSem
                                      refine bufFuncMReaches_of_stepExtOpsFast hBases46 hSym hAlloca hMid2 hM46 fun m91 hM91 => ?_
                                      rcases extBufsMatch_cons_elim hM91 with ⟨ct, m91_1, rfl, hMct, hM91_1⟩
                                      rcases extBufsMatch_cons_elim hM91_1 with ⟨cr, m91_2, rfl, hMcr, hM91_2⟩
                                      rcases extBufsMatch_cons_elim hM91_2 with ⟨co, m91_3, rfl, hMco, hM91_3⟩
                                      rcases extBufsMatch_cons_elim hM91_3 with ⟨cz, m91_4, rfl, hMcz, hM91_4⟩
                                      have hNil := extBufsMatch_nil_elim hM91_4; subst hNil
                                      have hUnch : ∀ {sb : ExtBuf} {cell : BufCell} {bs0 : List (BitVec 8)},
                                          sb.Matches cell → sb.dirty = [] → sb.initBs = some bs0 →
                                          bs0.length = sb.len → cell = .init sb.base sb.dq bs0 := by
                                        intro sb cell bs0 hM hD hI hL
                                        rcases hM with ⟨bs, hCell, hLen, _, _, hInit, _⟩
                                        subst hCell; congr 1
                                        apply List.ext_getElem?; intro i
                                        by_cases hi : i < sb.len
                                        · exact hInit bs0 hI i hi (fun _ hp => by rw [hD] at hp; cases hp)
                                        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
                                      have hLenT : tBs.length = 32 := by
                                        simp [tBs, LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs.poly16ToBytes_length]; omega
                                      have hLenR : rBs.length = 32 := by
                                        simp [rBs, LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs.poly16ToBytes_length]; omega
                                      have hLenZ : zBs.length = 8 := by simp [zBs, zetaAtom_bytes_len]; omega
                                      rw [hSb0Eq] at hMct; rw [hSb1Eq] at hMcr; rw [hSb3Eq] at hMcz
                                      have hCtEq : ct = .init tB .full tBs := hUnch hMct rfl rfl hLenT
                                      have hCrEq : cr = .init rB .full rBs := hUnch hMcr rfl rfl hLenR
                                      have hCzEq : cz = .init zB dqZ zBs := hUnch hMcz rfl rfl hLenZ
                                      subst hCtEq; subst hCrEq; subst hCzEq
                                      have hMcoCopy := hMco
                                      rcases hMco with ⟨oNew, hCo, hONewLen, _⟩
                                      subst hCo; rw [hSb2Len] at hONewLen
                                      have hP01 := nttMulChunkVecsZ_raw_eq lhs0 lhs1 rhs0 rhs1 z0 z1 z2 z3
                                      rw [nttMulChunkVecs_eq_polyVec128 tPoly rPoly c hc] at hP01
                                      have hCh0 := hMcoCopy.chunk16_eq rfl hOut0
                                      have hCh1 := hMcoCopy.chunk16_eq rfl hOut1
                                      rw [hP01] at hCh0 hCh1
                                      have hONewEq : oNew =
                                          leBytes128 (PolyVec128 (neonPolyNttMul16 tPoly rPoly) ⟨2 * c, by omega⟩) ++
                                          leBytes128 (PolyVec128 (neonPolyNttMul16 tPoly rPoly) ⟨2 * c + 1, by omega⟩) := by
                                        rw [← List.take_append_drop 16 oNew]
                                        have hT0 : oNew.take 16 = (oNew.drop 0).take 16 := rfl
                                        have hD16 : oNew.drop 16 = (oNew.drop 16).take 16 := by
                                          rw [List.take_of_length_le (by simp [hONewLen])]
                                        rw [hT0, hCh0, hD16, hCh1]; rfl
                                      have hTerm267 : (kyberBlk 267).term =
                                          .condBr 0 263 [122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 40, 93]
                                            268 [122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95] := rfl
                                      simp only [evalPromotedOps, hTerm267, evalPromotedTerm, envGet_map_ext,
                                        hCond267, SymVal.eval, Val.asBool, envGetList_map_ext, hLoopArgs, hExitArgs]
                                      rw [show (!(off + 32#64 - 512#64 == 0#64)) = decide (c + 1 < 16) from dotInner_cond_eq hc]
                                      rw [hSb2Base, hSb2Dq]
                                      have hOffAdd : off + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) := by
                                        simp only [off, ← BitVec.ofNat_add]; congr 1
                                      have hNextLoop :
                                          (dotArgs263 idx1 sym37Ptr tPtr rPtr x29Ptr outPtr (off + 32#64) acc (.ptr 3 14)).map
                                            (SymVal.eval bases) =
                                          (dotArgs263 idx1 sym37Ptr tPtr rPtr x29Ptr outPtr (BitVec.ofNat 64 (32 * (c + 1))) acc
                                            (.val (.int .w64 (zetasPtr + BitVec.ofNat 64 (134 + 8 * (c + 1)))))).map
                                              (SymVal.eval fun _ => 0#64) := by
                                        simp only [dotArgs263, dotArgs262, dotAccRegList, List.map_append, List.map_cons,
                                          List.map_nil, SymVal.eval, bases, sbufs0, extBases, dotInnerBufs,
                                          List.getElem?_cons_succ, List.getElem?_cons_zero, hOffAdd, hZ14]
                                      have hNextExit :
                                          (dotArgs262 idx1 sym37Ptr tPtr rPtr x29Ptr outPtr acc).map (SymVal.eval bases) =
                                          (dotArgs262 idx1 sym37Ptr tPtr rPtr x29Ptr outPtr acc).map (SymVal.eval fun _ => 0#64) := by
                                        simp only [dotArgs262, dotAccRegList, List.map_append, List.map_cons, List.map_nil, SymVal.eval]
                                      have hC := hCont oNew hONewEq
                                      by_cases hlt : c + 1 < 16
                                      · simp only [hlt, decide_true, ↓reduceIte] at hC ⊢
                                        rw [hNextLoop]; exact BufFuncMReaches.ret hC
                                      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hC ⊢
                                        rw [hNextExit]; exact BufFuncMReaches.ret hC

private theorem step_b263_to_b268
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {idx1 sym37Ptr tPtr rPtr x29Ptr outPtr zetasPtr : BitVec 64} {dqZ : Dfrac}
    {acc : Fin 32 → BitVec 128} {tPoly rPoly : Poly16} {outBs0 : List (BitVec 8)}
    {rs : RegEnv} {F : SepProp}
    (hOutLen : outBs0.length = 512)
    (hCont :
      (ptsTo tPtr .full (poly16ToBytes tPoly) ∗
       ptsTo rPtr .full (poly16ToBytes rPoly) ∗
       ptsTo outPtr .full (poly16ToBytes (neonPolyNttMul16 tPoly rPoly)) ∗
       ptsTo zetasPtr dqZ zetaAtom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 268
          ((dotArgs262 idx1 sym37Ptr tPtr rPtr x29Ptr outPtr acc).map (SymVal.eval fun _ => 0#64)) rs) :
    (ptsTo tPtr .full (poly16ToBytes tPoly) ∗
     ptsTo rPtr .full (poly16ToBytes rPoly) ∗
     ptsTo outPtr .full outBs0 ∗
     ptsTo zetasPtr dqZ zetaAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 263
        ((dotArgs263 idx1 sym37Ptr tPtr rPtr x29Ptr outPtr 0#64 acc
          (.val (.int .w64 (zetasPtr + 134#64)))).map (SymVal.eval fun _ => 0#64)) rs := by
  let prod := neonPolyNttMul16 tPoly rPoly
  let Inv : Nat → List Val → RegEnv → SepProp := fun n args regs =>
    ∃ₛ c : Fin 16, ∃ₛ outBs : List (BitVec 8),
      ⌜n = 16 - c.val ∧ regs = rs ∧ outBs.length = 512 ∧
        args = (dotArgs263 idx1 sym37Ptr tPtr rPtr x29Ptr outPtr (BitVec.ofNat 64 (32 * c.val)) acc
          (.val (.int .w64 (zetasPtr + BitVec.ofNat 64 (134 + 8 * c.val))))).map (SymVal.eval fun _ => 0#64) ∧
        (∀ (k : Nat) (hk : k < 2 * c.val), (outBs.drop (16 * k)).take 16 = leBytes128 (PolyVec128 prod ⟨k, by have := c.isLt; omega⟩))⌝ ∗
      ptsTo tPtr .full (poly16ToBytes tPoly) ∗
      ptsTo rPtr .full (poly16ToBytes rPoly) ∗
      ptsTo outPtr .full outBs ∗
      ptsTo zetasPtr dqZ zetaAtom.bytes ∗ F
  have hLoop : ∀ n args regs, Inv n args regs ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 263 args regs := by
    refine arm64WpPromotedBlock_loop_nat 263 Inv ?_
    intro n args regs ih
    refine sepExists_elim fun ⟨c, hc⟩ => sepExists_elim fun outBs =>
      pure_sepConj_elim_left fun ⟨hn, hRegs, hOLen, hArgs, hPref⟩ => ?_
    dsimp only at hn hArgs hPref
    subst regs; subst hArgs
    have hTLen : (poly16ToBytes tPoly).length = 512 :=
      LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs.poly16ToBytes_length tPoly
    have hRLen : (poly16ToBytes rPoly).length = 512 :=
      LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs.poly16ToBytes_length rPoly
    have hSplitT := ptsTo_split_slice tPtr .full (poly16ToBytes tPoly) (32 * c) 32 (by omega) (by omega)
    have hSplitR := ptsTo_split_slice rPtr .full (poly16ToBytes rPoly) (32 * c) 32 (by omega) (by omega)
    have hSplitO := ptsTo_split_slice outPtr .full outBs (32 * c) 32 (by omega) (by omega)
    have hSplitZ := ptsTo_split_slice zetasPtr dqZ zetaAtom.bytes (128 + 8 * c) 8
      (by rw [zetaAtom_bytes_len]; omega) (by rw [zetaAtom_bytes_len]; decide)
    let restF :=
      ptsTo tPtr .full ((poly16ToBytes tPoly).take (32 * c)) ∗
      ptsTo (tPtr + BitVec.ofNat 64 (32 * c + 32)) .full ((poly16ToBytes tPoly).drop (32 * c + 32)) ∗
      ptsTo rPtr .full ((poly16ToBytes rPoly).take (32 * c)) ∗
      ptsTo (rPtr + BitVec.ofNat 64 (32 * c + 32)) .full ((poly16ToBytes rPoly).drop (32 * c + 32)) ∗
      ptsTo outPtr .full (outBs.take (32 * c)) ∗
      ptsTo (outPtr + BitVec.ofNat 64 (32 * c + 32)) .full (outBs.drop (32 * c + 32)) ∗
      ptsTo zetasPtr dqZ (zetaAtom.bytes.take (128 + 8 * c)) ∗
      ptsTo (zetasPtr + BitVec.ofNat 64 (128 + 8 * c + 8)) dqZ (zetaAtom.bytes.drop (128 + 8 * c + 8)) ∗ F
    let oOld := (outBs.drop (32 * c)).take 32
    have hoOldLen : oOld.length = 32 := by simp [oOld, hOLen]; omega
    let Stop : StepOutcome → BufMem → Prop := fun out m' =>
      ∃ oNew, oNew = leBytes128 (PolyVec128 prod ⟨2 * c, by omega⟩) ++
                     leBytes128 (PolyVec128 prod ⟨2 * c + 1, by omega⟩) ∧
        m' = [.init (tPtr + BitVec.ofNat 64 (32 * c)) .full (((poly16ToBytes tPoly).drop (32 * c)).take 32),
              .init (rPtr + BitVec.ofNat 64 (32 * c)) .full (((poly16ToBytes rPoly).drop (32 * c)).take 32),
              .init (outPtr + BitVec.ofNat 64 (32 * c)) .full oNew,
              .init (zetasPtr + BitVec.ofNat 64 (128 + 8 * c)) dqZ ((zetaAtom.bytes.drop (128 + 8 * c)).take 8)] ∧
        (if c + 1 < 16 then
           out = .jump 263 ((dotArgs263 idx1 sym37Ptr tPtr rPtr x29Ptr outPtr (BitVec.ofNat 64 (32 * (c + 1))) acc
             (.val (.int .w64 (zetasPtr + BitVec.ofNat 64 (134 + 8 * (c + 1)))))).map (SymVal.eval fun _ => 0#64)) rs
         else
           out = .jump 268 ((dotArgs262 idx1 sym37Ptr tPtr rPtr x29Ptr outPtr acc).map (SymVal.eval fun _ => 0#64)) rs)
    have hReach : BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 263
        ((dotArgs263 idx1 sym37Ptr tPtr rPtr x29Ptr outPtr (BitVec.ofNat 64 (32 * c)) acc
          (.val (.int .w64 (zetasPtr + BitVec.ofNat 64 (134 + 8 * c))))).map (SymVal.eval fun _ => 0#64)) rs
        [.init (tPtr + BitVec.ofNat 64 (32 * c)) .full (((poly16ToBytes tPoly).drop (32 * c)).take 32),
         .init (rPtr + BitVec.ofNat 64 (32 * c)) .full (((poly16ToBytes rPoly).drop (32 * c)).take 32),
         .init (outPtr + BitVec.ofNat 64 (32 * c)) .full oOld,
         .init (zetasPtr + BitVec.ofNat 64 (128 + 8 * c)) dqZ ((zetaAtom.bytes.drop (128 + 8 * c)).take 8)]
        arm64BufRawSem :=
      step_b263_b267_iter hc hoOldLen fun oNew hONew => by
        by_cases hlt : c + 1 < 16
        · simp only [hlt, ↓reduceIte]; exact BufReaches.done _ _ _ _ ⟨oNew, hONew, rfl, by simp [hlt]⟩
        · simp only [hlt, ↓reduceIte]; exact BufReaches.done _ _ _ _ ⟨oNew, hONew, rfl, by simp [hlt]⟩
    refine Entails.trans (Q := interpBufMem arm64V4Arch.logic
        [.init (tPtr + BitVec.ofNat 64 (32 * c)) .full (((poly16ToBytes tPoly).drop (32 * c)).take 32),
         .init (rPtr + BitVec.ofNat 64 (32 * c)) .full (((poly16ToBytes rPoly).drop (32 * c)).take 32),
         .init (outPtr + BitVec.ofNat 64 (32 * c)) .full oOld,
         .init (zetasPtr + BitVec.ofNat 64 (128 + 8 * c)) dqZ ((zetaAtom.bytes.drop (128 + 8 * c)).take 8)] ∗ restF)
      ?_ (arm64WpPromotedBlock_of_bufReaches kyberEncV5_keptPlan_valid (bufReaches_keptAllocaPlan hReach) ?_
        (fun _ _ _ ⟨_, _, _, hOut⟩ => by by_cases hlt : c + 1 < 16 <;> simp [hlt] at hOut))
    · rw [hSplitT, hSplitR, hSplitO, hSplitZ]
      simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]
      dsimp only [restF, oOld]; sep_perm
    · intro nb nvs nrs m' ⟨oNew, hONew, hM', hOut⟩
      subst hM'
      have hONewLen : oNew.length = 32 := by rw [hONew]; rfl
      let outBs' := updateSlice outBs (32 * c) oNew
      have hOLen' : outBs'.length = 512 := by rw [updateSlice_length (by omega), hOLen]
      have hMergeO := ptsTo_merge_updateSlice outPtr outBs oNew (32 * c) (by omega) (by omega)
      rw [hONewLen] at hMergeO
      have hPref' : ∀ (k : Nat) (hk : k < 2 * (c + 1)),
          (outBs'.drop (16 * k)).take 16 = leBytes128 (PolyVec128 prod ⟨k, by omega⟩) := by
        intro k hk
        by_cases hkl : k < 2 * c
        · rw [updateSlice_slice_disjoint (by omega) (by omega)]
          exact hPref k hkl
        · have hSl := updateSlice_slice_eq (bs := outBs) (patch := oNew) (off := 32 * c) (n := 32) hONewLen (by omega)
          have hDrop : (outBs'.drop (16 * k)).take 16 = (oNew.drop (16 * (k - 2 * c))).take 16 := by
            rw [← hSl, List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop,
              show 32 * c + 16 * (k - 2 * c) = 16 * k by omega]
          rw [hDrop, hONew]
          have hL16 : ∀ v, (leBytes128 v).length = 16 := fun _ => rfl
          have hcase : k = 2 * c ∨ k = 2 * c + 1 := by omega
          rcases hcase with rfl | rfl
          · rw [Nat.sub_self, Nat.mul_zero, List.drop_zero,
              List.take_append_of_le_length (Nat.le_of_eq (hL16 _).symm),
              List.take_of_length_le (Nat.le_of_eq (hL16 _))]
          · rw [show 2 * c + 1 - 2 * c = 1 by omega, Nat.mul_one,
              List.drop_append, hL16, Nat.sub_self, List.drop_zero,
              List.drop_of_length_le (Nat.le_of_eq (hL16 _)), List.nil_append,
              List.take_of_length_le (Nat.le_of_eq (hL16 _))]
      have hReassemble : (interpBufMem arm64V4Arch.logic
          [.init (tPtr + BitVec.ofNat 64 (32 * c)) .full (((poly16ToBytes tPoly).drop (32 * c)).take 32),
           .init (rPtr + BitVec.ofNat 64 (32 * c)) .full (((poly16ToBytes rPoly).drop (32 * c)).take 32),
           .init (outPtr + BitVec.ofNat 64 (32 * c)) .full oNew,
           .init (zetasPtr + BitVec.ofNat 64 (128 + 8 * c)) dqZ ((zetaAtom.bytes.drop (128 + 8 * c)).take 8)] ∗ restF) ⊢
          (ptsTo tPtr .full (poly16ToBytes tPoly) ∗ ptsTo rPtr .full (poly16ToBytes rPoly) ∗
           ptsTo outPtr .full outBs' ∗ ptsTo zetasPtr dqZ zetaAtom.bytes ∗ F) := by
        simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]
        rw [hSplitT, hSplitR, hSplitZ, ← hMergeO]
        dsimp only [restF]; sep_perm
      by_cases hlt : c + 1 < 16
      · simp only [hlt, ↓reduceIte] at hOut; cases hOut
        refine Entails.trans hReassemble (Entails.trans ?_ (ih (16 - (c + 1)) (by omega) _ rs))
        refine Entails.trans ?_ (sepExists_intro _ ⟨c + 1, hlt⟩)
        refine Entails.trans ?_ (sepExists_intro _ outBs')
        exact pure_sepConj_intro_left ⟨rfl, rfl, hOLen', rfl, hPref'⟩ (Entails.refl _)
      · simp only [hlt, ↓reduceIte] at hOut; cases hOut
        have hc15 : c = 15 := by omega
        have hOutEq : outBs' = poly16ToBytes prod := by
          have hLenP : (poly16ToBytes prod).length = 512 :=
            LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs.poly16ToBytes_length prod
          have h1 : outBs' = (outBs'.drop 0).take 512 := by simp [hOLen']
          have h2 : poly16ToBytes prod = ((poly16ToBytes prod).drop 0).take 512 := by simp [hLenP]
          rw [h1, h2]
          refine slice_eq_of_chunk16 (by decide : 512 % 16 = 0) fun k hk => ?_
          rw [Nat.zero_add, hPref' k (by omega), poly16ToBytes_chunk16 prod ⟨k, by omega⟩]; rfl
        rw [hOutEq] at hReassemble
        exact Entails.trans hReassemble hCont
  refine Entails.trans ?_ (hLoop 16 _ rs)
  refine Entails.trans ?_ (sepExists_intro _ ⟨0, by decide⟩)
  refine Entails.trans ?_ (sepExists_intro _ outBs0)
  exact pure_sepConj_intro_left ⟨rfl, rfl, hOutLen, by simp, fun k hk => by simp at hk⟩ (Entails.refl _)

private theorem simdAdd8h_zero_right (v : BitVec 128) : simdAdd8h v 0#128 = v := by
  apply ext_lane16; intro i
  rw [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.lane16_simdAdd8h]
  have h0 : lane16 0#128 i = 0#16 := by fin_cases i <;> rfl
  rw [h0]; bv_solve

private theorem simdAdd8h_polyVec128_comm (p q : Poly16) (k : Fin 32) :
    simdAdd8h (PolyVec128 q k) (PolyVec128 p k) = PolyVec128 (polyAdd16 p q) k := by
  apply ext_lane16; intro i
  rw [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.lane16_simdAdd8h,
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane16_polyVec128,
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane16_polyVec128,
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane16_polyVec128]
  have hAdd : (polyAdd16 p q).getD (8 * k.val + i.val) 0#16 =
      p.getD (8 * k.val + i.val) 0#16 + q.getD (8 * k.val + i.val) 0#16 := by
    simp [polyAdd16, Array.getD, show 8 * k.val + i.val < 256 by omega]
  rw [hAdd, BitVec.add_comm]

private theorem step_dot_outer_iter
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetasPtr : BitVec 64} {dqZ : Dfrac}
    {stack : List (BitVec 8)} {tPoly rPoly : Poly16} {acc : Fin 32 → BitVec 128}
    {i : Nat} (hi : i < 4) {rs : RegEnv} {F : SepProp}
    (hLen : stack.length = 32992)
    (hT : (stack.drop (10800 + 512 * i)).take 512 = poly16ToBytes tPoly)
    (hR : (stack.drop (12880 + 512 * i)).take 512 = poly16ToBytes rPoly)
    (hSpill : ∀ k : Fin 13, (stack.drop (2272 + 16 * k.val)).take 16 = leBytes128 (acc ⟨12 - k.val, by omega⟩))
    (hCont : ∀ stack' : List (BitVec 8),
      let acc' : Fin 32 → BitVec 128 := fun k => simdAdd8h (PolyVec128 (neonPolyNttMul16 tPoly rPoly) k) (acc k)
      stack'.length = 32992 →
      (stack'.drop 8).take 8 = (stack.drop 8).take 8 →
      (stack'.drop 2000).take 16 = (stack.drop 2000).take 16 →
      (stack'.drop 2032).take 16 = (stack.drop 2032).take 16 →
      (stack'.drop 2544).take 32 = (stack.drop 2544).take 32 →
      (stack'.drop 10800).take 2048 = (stack.drop 10800).take 2048 →
      (stack'.drop 12880).take 2048 = (stack.drop 12880).take 2048 →
      (stack'.drop 23152).take 1408 = (stack.drop 23152).take 1408 →
      (stack'.drop 24768).take 512 = (stack.drop 24768).take 512 →
      (stack'.drop 31456).take 512 = (stack.drop 31456).take 512 →
      (∀ k : Fin 32, (stack'.drop (26816 + 16 * k.val)).take 16 = leBytes128 (acc' k)) →
      (∀ k : Fin 13, (stack'.drop (2272 + 16 * k.val)).take 16 = leBytes128 (acc' ⟨12 - k.val, by omega⟩)) →
      (ptsTo (ab 0) .full stack' ∗ ptsTo zetasPtr dqZ zetaAtom.bytes ∗ F) ⊢
        if i + 1 < 4 then
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
            post tailPost 262
            ((dotArgs262 (BitVec.ofNat 64 (i + 1)) (zetasPtr + 134#64)
              (ab 0 + BitVec.ofNat 64 (10800 + 512 * (i + 1)))
              (ab 0 + BitVec.ofNat 64 (12880 + 512 * (i + 1)))
              (ab 0 + 33056#64) (ab 0 + 28896#64) acc').map (SymVal.eval fun _ => 0#64)) rs
        else
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
            post tailPost 270 [.int .w64 (ab 0 + 33056#64)] rs) :
    (ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr dqZ zetaAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 262
        ((dotArgs262 (BitVec.ofNat 64 i) (zetasPtr + 134#64)
          (ab 0 + BitVec.ofNat 64 (10800 + 512 * i))
          (ab 0 + BitVec.ofNat 64 (12880 + 512 * i))
          (ab 0 + 33056#64) (ab 0 + 28896#64) acc).map (SymVal.eval fun _ => 0#64)) rs := by
  let idx := BitVec.ofNat 64 i
  let idx1 := BitVec.ofNat 64 (i + 1)
  let sym37Ptr := zetasPtr + 134#64
  let tPtr := ab 0 + BitVec.ofNat 64 (10800 + 512 * i)
  let rPtr := ab 0 + BitVec.ofNat 64 (12880 + 512 * i)
  let x29Ptr := ab 0 + 33056#64
  let outPtr := ab 0 + 28896#64
  have hIdxAdd : idx + 1#64 = idx1 := by simp only [idx, idx1, ← BitVec.ofNat_add]
  have hOrZero : (0#64 : BitVec 64) ||| sym37Ptr = sym37Ptr := by bv_solve
  -- Step 1: b262 -> b263 via extractB262Summary_eq
  have h262Sum := extractB262Summary_eq (ab 0) idx sym37Ptr tPtr rPtr x29Ptr outPtr stack acc
  cases h262 : stepExtBlock (fun _ => none) prepAllocaMap 262
      (dotArgs262 idx sym37Ptr tPtr rPtr x29Ptr outPtr acc) (dotB262Buf (ab 0) stack) with
  | none => simp [h262, extractB262Summary] at h262Sum
  | some p262 =>
      rcases p262 with ⟨nb262, a263, bufs263⟩
      simp only [h262] at h262Sum
      cases bufs263 with
      | nil => simp [extractB262Summary] at h262Sum
      | cons sb262 rest => cases rest with
        | cons _ _ => simp [extractB262Summary] at h262Sum
        | nil =>
            simp only [extractB262Summary, Option.some.injEq, Prod.mk.injEq] at h262Sum
            rcases h262Sum with ⟨hNb262, hA263, hSbBase, hSbLen, hSbDq, hSbInit, hDLo, hDHi⟩
            subst hNb262; subst hA263
            let bases262 := extBases (dotB262Buf (ab 0) stack)
            have hArgs262Eq : (dotArgs262 idx sym37Ptr tPtr rPtr x29Ptr outPtr acc).map (SymVal.eval fun _ => 0#64) =
                (dotArgs262 idx sym37Ptr tPtr rPtr x29Ptr outPtr acc).map (SymVal.eval bases262) := by
              simp only [dotArgs262, dotAccRegList, List.map_append, List.map_cons, List.map_nil, SymVal.eval]
            rw [hArgs262Eq]
            have hMatchStack : ExtBuf.Matches { base := ab 0, len := 32992, dq := .full, initBs := stack } (.init (ab 0) .full stack) := by
              rw [← hLen]
              exact ExtBuf.Matches.init_stack (by omega)
                (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
            have hMatch262 : ExtBufsMatch (dotB262Buf (ab 0) stack) [.init (ab 0) .full stack] :=
              extBufsMatch_cons hMatchStack extBufsMatch_nil
            have hReach262 : BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
                (fun out m' => out = .jump 263
                  ((dotArgs263 idx1 sym37Ptr tPtr rPtr x29Ptr outPtr 0#64 acc (.val (.int .w64 sym37Ptr))).map
                    (SymVal.eval fun _ => 0#64)) rs ∧ ExtBufsMatch [sb262] m')
                262 _ rs [.init (ab 0) .full stack] arm64BufRawSem :=
              bufReaches_of_stepExtBlock (kyberBlk_lookup (by decide)) (extBases_agree _)
                (fun _ _ h => by cases h)
                (fun slot sv hs => by unfold prepAllocaMap at hs; cases slot with | zero => cases hs; rfl | succ _ => cases hs)
                h262 hMatch262 fun m263 hM263 => by
                  have hEq263 :
                      (dotArgs263 (idx + 1#64) sym37Ptr tPtr rPtr x29Ptr outPtr 0#64 acc
                        (.val (.int .w64 (0#64 ||| sym37Ptr)))).map (SymVal.eval bases262) =
                      (dotArgs263 idx1 sym37Ptr tPtr rPtr x29Ptr outPtr 0#64 acc
                        (.val (.int .w64 sym37Ptr))).map (SymVal.eval fun _ => 0#64) := by
                    simp only [dotArgs263, dotArgs262, dotAccRegList, List.map_append, List.map_cons, List.map_nil,
                      SymVal.eval, hIdxAdd, hOrZero]
                  rw [hEq263]
                  exact BufReaches.done _ _ _ _ ⟨rfl, hM263⟩
            refine Entails.trans (Q := interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack] ∗
                (ptsTo zetasPtr dqZ zetaAtom.bytes ∗ F))
              (by simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]; sep_perm)
              (arm64WpPromotedBlock_of_bufReaches kyberEncV5_keptPlan_valid (bufReaches_keptAllocaPlan hReach262) ?_
                (fun _ _ _ h => by cases h.1))
            intro nb nvs nrs m263 ⟨hJump, hM263⟩
            cases hJump
            rcases extBufsMatch_cons_elim hM263 with ⟨c263, m263', rfl, hMc263, hM263'⟩
            have hNil := extBufsMatch_nil_elim hM263'; subst hNil
            have hMc263Copy := hMc263
            rcases hMc263 with ⟨stackA, hC263, hLenA, _⟩
            subst hC263; rw [hSbLen] at hLenA
            have hPresA_lo : (stackA.drop 0).take 28896 = (stack.drop 0).take 28896 :=
              hMc263Copy.slice_preserved rfl hSbInit (by rw [hSbLen]; exact hLen) (by omega) hDLo
            have hPresA_hi : (stackA.drop 29408).take 3584 = (stack.drop 29408).take 3584 :=
              hMc263Copy.slice_preserved rfl hSbInit (by rw [hSbLen]; exact hLen) (by omega) hDHi
            have hPresA_sub : ∀ lo n, (lo + n ≤ 28896 ∨ (29408 ≤ lo ∧ lo + n ≤ 32992)) →
                (stackA.drop lo).take n = (stack.drop lo).take n := by
              intro lo n hRange
              rcases hRange with h1 | ⟨h2, h3⟩
              · have hD : (stackA.drop lo).take n = (((stackA.drop 0).take 28896).drop lo).take n := by
                  rw [List.drop_zero, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
                have hD0 : (stack.drop lo).take n = (((stack.drop 0).take 28896).drop lo).take n := by
                  rw [List.drop_zero, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
                rw [hD, hPresA_lo, ← hD0]
              · have hD : (stackA.drop lo).take n = (((stackA.drop 29408).take 3584).drop (lo - 29408)).take n := by
                  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop,
                    show 29408 + (lo - 29408) = lo by omega]
                have hD0 : (stack.drop lo).take n = (((stack.drop 29408).take 3584).drop (lo - 29408)).take n := by
                  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop,
                    show 29408 + (lo - 29408) = lo by omega]
                rw [hD, hPresA_hi, ← hD0]
            -- Step 2: Split stackA at tOff, rOff, 28896 and run step_b263_to_b268!
            let tOff := 10800 + 512 * i
            let rOff := 12880 + 512 * i
            have hTA : (stackA.drop tOff).take 512 = poly16ToBytes tPoly := by
              rw [hPresA_sub tOff 512 (Or.inl (by omega)), hT]
            have hRA : (stackA.drop rOff).take 512 = poly16ToBytes rPoly := by
              rw [hPresA_sub rOff 512 (Or.inl (by omega)), hR]
            let prod := neonPolyNttMul16 tPoly rPoly
            have hSplit12 := ptsTo_split_disjoint2 (ab 0) stackA tOff 512 rOff 512 (by omega) (by omega) (by omega)
            have hSplit3 := ptsTo_split_slice (ab 0 + BitVec.ofNat 64 (rOff + 512)) .full
              (stackA.drop (rOff + 512)) (28896 - (rOff + 512)) 512 (by simp [hLenA]; omega) (by simp [hLenA]; omega)
            have hAddOut : ab 0 + BitVec.ofNat 64 (rOff + 512) + BitVec.ofNat 64 (28896 - (rOff + 512)) = outPtr := by
              dsimp only [outPtr]
              rw [BitVec.add_assoc, ← BitVec.ofNat_add, show rOff + 512 + (28896 - (rOff + 512)) = 28896 by omega]
            have hDropOut : ((stackA.drop (rOff + 512)).drop (28896 - (rOff + 512))).take 512 =
                (stackA.drop 28896).take 512 := by
              rw [List.drop_drop, show rOff + 512 + (28896 - (rOff + 512)) = 28896 by omega]
            have hOutALen : ((stackA.drop 28896).take 512).length = 512 := by simp [hLenA]
            let midFrame :=
              ptsTo (ab 0) .full (stackA.take tOff) ∗
              ptsTo (ab 0 + BitVec.ofNat 64 (tOff + 512)) .full ((stackA.drop (tOff + 512)).take (rOff - (tOff + 512))) ∗
              ptsTo (ab 0 + BitVec.ofNat 64 (rOff + 512)) .full ((stackA.drop (rOff + 512)).take (28896 - (rOff + 512))) ∗
              ptsTo (ab 0 + BitVec.ofNat 64 (rOff + 512) + BitVec.ofNat 64 (28896 - (rOff + 512) + 512)) .full
                ((stackA.drop (rOff + 512)).drop (28896 - (rOff + 512) + 512)) ∗ F
            refine Entails.trans (Q := ptsTo tPtr .full (poly16ToBytes tPoly) ∗
                ptsTo rPtr .full (poly16ToBytes rPoly) ∗
                ptsTo outPtr .full ((stackA.drop 28896).take 512) ∗
                ptsTo zetasPtr dqZ zetaAtom.bytes ∗ midFrame) ?_
              (step_b263_to_b268 (F := midFrame) hOutALen ?_)
            · rw [hSbBase, hSbDq]
              simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]
              rw [hSplit12, hSplit3, hAddOut, hDropOut, hTA, hRA]
              dsimp only [midFrame, tPtr, rPtr, tOff, rOff]; sep_perm
            -- Step 3: Merge prod into stackB = updateSlice stackA 28896 (poly16ToBytes prod), step b268..b269!
            let stackB := updateSlice stackA 28896 (poly16ToBytes prod)
            have hProdLen : (poly16ToBytes prod).length = 512 :=
              LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs.poly16ToBytes_length prod
            have hLenB : stackB.length = 32992 := by rw [updateSlice_length (by omega), hLenA]
            have hMergeB : (ptsTo tPtr .full (poly16ToBytes tPoly) ∗
                ptsTo rPtr .full (poly16ToBytes rPoly) ∗
                ptsTo outPtr .full (poly16ToBytes prod) ∗
                ptsTo zetasPtr dqZ zetaAtom.bytes ∗ midFrame) ⊢
                (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stackB] ∗
                  (ptsTo zetasPtr dqZ zetaAtom.bytes ∗ F)) := by
              have hMergeTail := ptsTo_merge_updateSlice (ab 0 + BitVec.ofNat 64 (rOff + 512))
                (stackA.drop (rOff + 512)) (poly16ToBytes prod) (28896 - (rOff + 512))
                (by simp [hLenA, hProdLen]; omega) (by simp [hLenA]; omega)
              rw [hProdLen, hAddOut] at hMergeTail
              have hSplitB := ptsTo_split_disjoint2 (ab 0) stackB tOff 512 rOff 512 (by omega) (by omega) (by omega)
              have hB_take : stackB.take tOff = stackA.take tOff := by
                show (stackB.drop 0).take tOff = (stackA.drop 0).take tOff
                exact updateSlice_slice_disjoint (by omega) (by rw [hProdLen]; omega)
              have hB_t : (stackB.drop tOff).take 512 = poly16ToBytes tPoly := by
                rw [updateSlice_slice_disjoint (by omega) (by omega), hTA]
              have hB_mid : (stackB.drop (tOff + 512)).take (rOff - (tOff + 512)) =
                  (stackA.drop (tOff + 512)).take (rOff - (tOff + 512)) := by
                rw [updateSlice_slice_disjoint (by omega) (by omega)]
              have hB_r : (stackB.drop rOff).take 512 = poly16ToBytes rPoly := by
                rw [updateSlice_slice_disjoint (by omega) (by omega), hRA]
              have hB_tail : stackB.drop (rOff + 512) =
                  updateSlice (stackA.drop (rOff + 512)) (28896 - (rOff + 512)) (poly16ToBytes prod) := by
                apply List.ext_getElem?; intro j
                rw [List.getElem?_drop]
                by_cases hj : 28896 - (rOff + 512) ≤ j ∧ j < 28896 - (rOff + 512) + 512
                · have h1 := updateSlice_slice_eq (bs := stackA) (patch := poly16ToBytes prod)
                    (off := 28896) (n := 512) hProdLen (by omega)
                  have h2 := updateSlice_slice_eq (bs := stackA.drop (rOff + 512)) (patch := poly16ToBytes prod)
                    (off := 28896 - (rOff + 512)) (n := 512) hProdLen (by simp [hLenA]; omega)
                  have hA1 := congrArg (fun l => l[j - (28896 - (rOff + 512))]?) h1
                  have hA2 := congrArg (fun l => l[j - (28896 - (rOff + 512))]?) h2
                  simp only [List.getElem?_take_of_lt (by omega : j - (28896 - (rOff + 512)) < 512),
                    List.getElem?_drop] at hA1 hA2
                  rw [show 28896 - (rOff + 512) + (j - (28896 - (rOff + 512))) = j by omega] at hA2
                  rw [show rOff + 512 + j = 28896 + (j - (28896 - (rOff + 512))) by omega, hA1, ← hA2]
                · rw [updateSlice_getElem?_outside (by omega) (by rw [hProdLen]; omega),
                      updateSlice_getElem?_outside (by simp [hLenA, hProdLen]; omega) (by rw [hProdLen]; omega),
                      List.getElem?_drop]
              rw [hB_take, hB_t, hB_mid, hB_r, hB_tail] at hSplitB
              simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]
              rw [hSplitB, ← hMergeTail]
              dsimp only [midFrame, tPtr, rPtr, tOff, rOff]; sep_perm
            refine Entails.trans hMergeB ?_
            have h268Sum := dotStep268_269_eq (ab 0) idx1 sym37Ptr tPtr rPtr x29Ptr outPtr stackB acc (PolyVec128 prod)
            unfold dotStep268_269 at h268Sum
            cases h268 : stepExtBlock (fun _ => none) prepAllocaMap 268
                (dotArgs262 idx1 sym37Ptr tPtr rPtr x29Ptr outPtr acc)
                (dotB268Buf (ab 0) stackB acc (PolyVec128 prod)) with
            | none => simp [h268] at h268Sum
            | some p268 =>
                rcases p268 with ⟨nb268, a269, bufs269⟩
                simp only [h268, Option.bind_some] at h268Sum
                cases h269 : stepExtOpsFast (fun _ => none) prepAllocaMap (kyberBlk 269).ops a269.reverse bufs269 with
                | none => simp [h269] at h268Sum
                | some p269 =>
                    rcases p269 with ⟨e269, bufs270⟩
                    simp only [h269, Option.bind_some] at h268Sum
                    cases bufs270 with
                    | nil => simp at h268Sum
                    | cons sb270 rest => cases rest with
                      | cons _ _ => simp at h268Sum
                      | nil =>
                          simp only [Option.some.injEq, Prod.mk.injEq] at h268Sum
                          rcases h268Sum with ⟨hCond269, hNext262, hExit270, hSbBase', hSbLen', hSbDq', hSbInit',
                            hD8, hD2000, hD2032, hD2544, hD10800, hD12880, hD23152, hD24768, hD31456,
                            hDotList, hSpillList⟩
                          have hNb268 : nb268 = 269 := stepExtBlock_nextBlk rfl h268
                          subst hNb268
                          let sbufs268 := dotB268Buf (ab 0) stackB acc (PolyVec128 prod)
                          let bases268 := extBases sbufs268
                          have hMatch268 : ExtBufsMatch sbufs268 [.init (ab 0) .full stackB] := by
                            refine extBufsMatch_cons ?_ extBufsMatch_nil
                            have hM := ExtBuf.Matches.init_stack (base := ab 0) (bs := stackB)
                              (ch := some (dotB268Chunk16 acc (PolyVec128 prod))) (w32 := none)
                              (by omega) ?_ (fun _ _ _ h => by cases h)
                            · rwa [hLenB] at hM
                            · intro f k v hf hv _
                              cases hf
                              unfold dotB268Chunk16 at hv
                              split at hv
                              · rename_i hk; cases hv
                                have hDrop : (stackB.drop (16 * k)).take 16 = (stack.drop (2272 + 16 * (k - 142))).take 16 := by
                                  rw [updateSlice_slice_disjoint (by omega) (by rw [hProdLen]; omega),
                                      hPresA_sub (16 * k) 16 (Or.inl (by omega)),
                                      show 16 * k = 2272 + 16 * (k - 142) by omega]
                                rw [hDrop, hSpill ⟨k - 142, by omega⟩]; rfl
                              · split at hv
                                · rename_i hk; cases hv
                                  have hSl := updateSlice_slice_eq (bs := stackA) (patch := poly16ToBytes prod)
                                    (off := 28896) (n := 512) hProdLen (by omega)
                                  have hDrop : (stackB.drop (16 * k)).take 16 =
                                      ((poly16ToBytes prod).drop (16 * (k - 1806))).take 16 := by
                                    rw [← hSl, List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop,
                                      show 28896 + 16 * (k - 1806) = 16 * k by omega]
                                  rw [hDrop, poly16ToBytes_chunk16 prod ⟨k - 1806, by omega⟩]
                                · cases hv
                          have hArgs268Eq : (dotArgs262 idx1 sym37Ptr tPtr rPtr x29Ptr outPtr acc).map (SymVal.eval fun _ => 0#64) =
                              (dotArgs262 idx1 sym37Ptr tPtr rPtr x29Ptr outPtr acc).map (SymVal.eval bases268) := by
                            simp only [dotArgs262, dotAccRegList, List.map_append, List.map_cons, List.map_nil, SymVal.eval]
                          rw [hArgs268Eq]
                          have hCondVal : (!(idx1 - 4#64 == 0#64)) = decide (i + 1 < 4) := by
                            dsimp only [idx1]
                            have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
                            rcases hi4 with rfl | rfl | rfl | rfl <;> rfl
                          have hBases269 := stepExtBlock_bases (extBases_agree sbufs268) h268
                          let acc' : Fin 32 → BitVec 128 := fun k => simdAdd8h (PolyVec128 prod k) (acc k)
                          have hReach268 : BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
                              (fun out m' =>
                                (if i + 1 < 4 then
                                   out = .jump 262
                                     ((dotArgs262 (BitVec.ofNat 64 (i + 1)) sym37Ptr
                                       (ab 0 + BitVec.ofNat 64 (10800 + 512 * (i + 1)))
                                       (ab 0 + BitVec.ofNat 64 (12880 + 512 * (i + 1)))
                                       x29Ptr outPtr acc').map (SymVal.eval fun _ => 0#64)) rs
                                 else
                                   out = .jump 270 [.int .w64 x29Ptr] rs) ∧
                                ExtBufsMatch [sb270] m')
                              268 ((dotArgs262 idx1 sym37Ptr tPtr rPtr x29Ptr outPtr acc).map (SymVal.eval bases268))
                              rs [.init (ab 0) .full stackB] arm64BufRawSem := by
                            refine bufReaches_of_stepExtBlock (kyberBlk_lookup (by decide)) (extBases_agree sbufs268)
                              (fun _ _ h => by cases h)
                              (fun slot sv hs => by unfold prepAllocaMap at hs; cases slot with | zero => cases hs; rfl | succ _ => cases hs)
                              h268 hMatch268 fun m269 hM269 => ?_
                            refine bufReaches_condBr_of_stepExtOpsFast (kyberBlk_lookup (by decide)) rfl
                              hBases269 (fun _ _ h => by cases h)
                              (fun slot sv hs => by unfold prepAllocaMap at hs; cases slot with | zero => cases hs; rfl | succ _ => cases hs)
                              h269 (by rw [hCond269, SymVal.eval, hCondVal]) hM269 fun m270 hM270 => ?_
                            have hTAdd : tPtr + 512#64 = ab 0 + BitVec.ofNat 64 (10800 + 512 * (i + 1)) := by
                              dsimp only [tPtr]
                              rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 10800 + 512 * i + 512 = 10800 + 512 * (i + 1) by omega]
                            have hRAdd : rPtr + 512#64 = ab 0 + BitVec.ofNat 64 (12880 + 512 * (i + 1)) := by
                              dsimp only [rPtr]
                              rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 12880 + 512 * i + 512 = 12880 + 512 * (i + 1) by omega]
                            by_cases hlt : i + 1 < 4
                            · simp only [hlt, decide_true, ↓reduceIte]
                              rw [hNext262]
                              have hEqN : (dotArgs262 idx1 sym37Ptr (tPtr + 512#64) (rPtr + 512#64) x29Ptr outPtr acc').map
                                  (SymVal.eval bases268) =
                                  (dotArgs262 (BitVec.ofNat 64 (i + 1)) sym37Ptr
                                    (ab 0 + BitVec.ofNat 64 (10800 + 512 * (i + 1)))
                                    (ab 0 + BitVec.ofNat 64 (12880 + 512 * (i + 1)))
                                    x29Ptr outPtr acc').map (SymVal.eval fun _ => 0#64) := by
                                simp only [dotArgs262, dotAccRegList, List.map_append, List.map_cons, List.map_nil,
                                  SymVal.eval, idx1, hTAdd, hRAdd]
                              rw [hEqN]
                              exact BufReaches.done _ _ _ _ ⟨rfl, hM270⟩
                            · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
                              rw [hExit270]
                              simp only [List.map_cons, List.map_nil, SymVal.eval]
                              exact BufReaches.done _ _ _ _ ⟨rfl, hM270⟩
                          refine arm64WpPromotedBlock_of_bufReaches kyberEncV5_keptPlan_valid
                            (bufReaches_keptAllocaPlan hReach268) ?_
                            (fun _ _ _ ⟨hOut, _⟩ => by by_cases hlt : i + 1 < 4 <;> simp [hlt] at hOut)
                          intro nb nvs nrs m270 ⟨hOut, hM270⟩
                          rcases extBufsMatch_cons_elim hM270 with ⟨c270, m270', rfl, hMc270, hM270'⟩
                          have hNil := extBufsMatch_nil_elim hM270'; subst hNil
                          have hMcCopy := hMc270
                          rcases hMc270 with ⟨stack', hC270, hLen', _⟩
                          subst hC270; rw [hSbLen'] at hLen'
                          have hPres : ∀ lo n, (lo + n ≤ 28896 ∨ (29408 ≤ lo ∧ lo + n ≤ 32992)) →
                              disjointAll sb270.dirty lo n = true →
                              (stack'.drop lo).take n = (stack.drop lo).take n := fun lo n hR hD => by
                            have h1 := hMcCopy.slice_preserved rfl hSbInit' (by rw [hSbLen']; exact hLenB) (by omega) hD
                            have h2 : (stackB.drop lo).take n = (stackA.drop lo).take n :=
                              updateSlice_slice_disjoint (by omega) (by rw [hProdLen]; rcases hR with h1 | ⟨h2, _⟩ <;> omega)
                            rw [h1, h2, hPresA_sub lo n hR]
                          have hDotOut : ∀ k : Fin 32, (stack'.drop (26816 + 16 * k.val)).take 16 = leBytes128 (acc' k) :=
                            fun k => hMcCopy.chunk16_eq rfl (ofFn_eq_elem hDotList k)
                          have hSpillOut : ∀ k : Fin 13, (stack'.drop (2272 + 16 * k.val)).take 16 =
                              leBytes128 (acc' ⟨12 - k.val, by omega⟩) :=
                            fun k => hMcCopy.chunk16_eq rfl (ofFn_eq_elem hSpillList k)
                          have hPost := hCont stack' hLen'
                            (hPres 8 8 (Or.inl (by omega)) hD8)
                            (hPres 2000 16 (Or.inl (by omega)) hD2000)
                            (hPres 2032 16 (Or.inl (by omega)) hD2032)
                            (hPres 2544 32 (Or.inl (by omega)) hD2544)
                            (hPres 10800 2048 (Or.inl (by omega)) hD10800)
                            (hPres 12880 2048 (Or.inl (by omega)) hD12880)
                            (hPres 23152 1408 (Or.inl (by omega)) hD23152)
                            (hPres 24768 512 (Or.inl (by omega)) hD24768)
                            (hPres 31456 512 (Or.inr ⟨by omega, by omega⟩) hD31456)
                            hDotOut hSpillOut
                          have hEnt : (interpBufMem arm64V4Arch.logic [.init sb270.base sb270.dq stack'] ∗
                              (ptsTo zetasPtr dqZ zetaAtom.bytes ∗ F)) ⊢
                              (ptsTo (ab 0) .full stack' ∗ ptsTo zetasPtr dqZ zetaAtom.bytes ∗ F) := by
                            rw [hSbBase', hSbDq']
                            simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]
                            sep_perm
                          by_cases hlt : i + 1 < 4
                          · simp only [hlt, ↓reduceIte] at hOut hPost; cases hOut
                            exact Entails.trans hEnt hPost
                          · simp only [hlt, ↓reduceIte] at hOut hPost; cases hOut
                            exact Entails.trans hEnt hPost

private theorem step_b262_to_b270
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {ro43Ptr zetasPtr : BitVec 64} {dq43 dqZ : Dfrac}
    {stack1 : List (BitVec 8)} {e2 : Poly16} {m : List (BitVec 8)}
    {t0 t1 t2 t3 r0 r1 r2 r3 : Poly16} {rs : RegEnv} {F : SepProp}
    (hLen : stack1.length = 32992)
    (hT0 : (stack1.drop 10800).take 512 = poly16ToBytes t0)
    (hT1 : (stack1.drop 11312).take 512 = poly16ToBytes t1)
    (hT2 : (stack1.drop 11824).take 512 = poly16ToBytes t2)
    (hT3 : (stack1.drop 12336).take 512 = poly16ToBytes t3)
    (hR0 : (stack1.drop 12880).take 512 = poly16ToBytes r0)
    (hR1 : (stack1.drop 13392).take 512 = poly16ToBytes r1)
    (hR2 : (stack1.drop 13904).take 512 = poly16ToBytes r2)
    (hR3 : (stack1.drop 14416).take 512 = poly16ToBytes r3)
    (hSpill : ∀ k : Fin 13, (stack1.drop (2272 + 16 * k.val)).take 16 = leBytes128 0#128)
    (hCont : ∀ stack2 : List (BitVec 8),
      stack2.length = 32992 →
      (stack2.drop 8).take 8 = (stack1.drop 8).take 8 →
      (stack2.drop 2000).take 16 = (stack1.drop 2000).take 16 →
      (stack2.drop 2032).take 16 = (stack1.drop 2032).take 16 →
      (stack2.drop 2544).take 32 = (stack1.drop 2544).take 32 →
      (stack2.drop 23152).take 1408 = (stack1.drop 23152).take 1408 →
      (stack2.drop 24768).take 512 = (stack1.drop 24768).take 512 →
      (stack2.drop 31456).take 512 = (stack1.drop 31456).take 512 →
      (stack2.drop 26816).take 512 = poly16ToBytes (kyberEncDot4Poly t0 t1 t2 t3 r0 r1 r2 r3) →
      (ptsTo (ab 0) .full stack2 ∗ ptsTo zetasPtr dqZ zetaAtom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 270 [.int .w64 (ab 0 + 33056#64)] rs) :
    (ptsTo (ab 0) .full stack1 ∗ ptsTo zetasPtr dqZ zetaAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 262
        (prepArgs262.map (SymVal.eval (extBases (prepInitBufs (ab 0) ro43Ptr zetasPtr dq43 dqZ stack1 e2 m)))) rs := by
  have hSub512 : ∀ {bs1 bs2 : List (BitVec 8)} {base off : Nat},
      (bs1.drop base).take 2048 = (bs2.drop base).take 2048 → off + 512 ≤ 2048 →
      (bs1.drop (base + off)).take 512 = (bs2.drop (base + off)).take 512 := by
    intro bs1 bs2 base off hEq hLe
    have h1 : (bs1.drop (base + off)).take 512 = (((bs1.drop base).take 2048).drop off).take 512 := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
    have h2 : (bs2.drop (base + off)).take 512 = (((bs2.drop base).take 2048).drop off).take 512 := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
    rw [h1, hEq, ← h2]
  have hPrepArgs :
      prepArgs262.map (SymVal.eval (extBases (prepInitBufs (ab 0) ro43Ptr zetasPtr dq43 dqZ stack1 e2 m))) =
      (dotArgs262 (BitVec.ofNat 64 0) (zetasPtr + 134#64)
        (ab 0 + BitVec.ofNat 64 (10800 + 512 * 0)) (ab 0 + BitVec.ofNat 64 (12880 + 512 * 0))
        (ab 0 + 33056#64) (ab 0 + 28896#64) (fun _ => 0#128)).map (SymVal.eval fun _ => 0#64) := by
    simp [prepArgs262, dotArgs262, dotAccRegList, SymVal.eval, extBases, prepInitBufs]
  rw [hPrepArgs]
  -- Iteration i = 0
  refine step_dot_outer_iter (i := 0) (by decide) hLen hT0 hR0 hSpill ?_
  intro s1 acc1 hLen1 h8_1 h2000_1 h2032_1 h2544_1 hT_1 hR_1 h23152_1 h24768_1 h31456_1 _ hSp1
  simp only [show (0 : Nat) + 1 < 4 by decide, ↓reduceIte]
  let p0 := neonPolyNttMul16 t0 r0
  have hAcc1 : acc1 = PolyVec128 p0 := funext fun k => simdAdd8h_zero_right _
  have hSp1' : ∀ k : Fin 13, (s1.drop (2272 + 16 * k.val)).take 16 = leBytes128 (PolyVec128 p0 ⟨12 - k.val, by omega⟩) :=
    fun k => (hSp1 k).trans (congrArg leBytes128 (simdAdd8h_zero_right _))
  rw [hAcc1]
  -- Iteration i = 1
  refine step_dot_outer_iter (i := 1) (by decide) hLen1
    (by exact (hSub512 (off := 512) hT_1 (by omega)).trans hT1)
    (by exact (hSub512 (off := 512) hR_1 (by omega)).trans hR1) hSp1' ?_
  intro s2 acc2 hLen2 h8_2 h2000_2 h2032_2 h2544_2 hT_2 hR_2 h23152_2 h24768_2 h31456_2 _ hSp2
  simp only [show (1 : Nat) + 1 < 4 by decide, ↓reduceIte]
  let p01 := polyAdd16 p0 (neonPolyNttMul16 t1 r1)
  have hAcc2 : acc2 = PolyVec128 p01 := funext fun k => simdAdd8h_polyVec128_comm p0 (neonPolyNttMul16 t1 r1) k
  have hSp2' : ∀ k : Fin 13, (s2.drop (2272 + 16 * k.val)).take 16 = leBytes128 (PolyVec128 p01 ⟨12 - k.val, by omega⟩) :=
    fun k => (hSp2 k).trans (congrArg leBytes128 (simdAdd8h_polyVec128_comm p0 (neonPolyNttMul16 t1 r1) _))
  rw [hAcc2]
  -- Iteration i = 2
  refine step_dot_outer_iter (i := 2) (by decide) hLen2
    (by exact ((hSub512 (off := 1024) hT_2 (by omega)).trans (hSub512 (off := 1024) hT_1 (by omega))).trans hT2)
    (by exact ((hSub512 (off := 1024) hR_2 (by omega)).trans (hSub512 (off := 1024) hR_1 (by omega))).trans hR2) hSp2' ?_
  intro s3 acc3 hLen3 h8_3 h2000_3 h2032_3 h2544_3 hT_3 hR_3 h23152_3 h24768_3 h31456_3 _ hSp3
  simp only [show (2 : Nat) + 1 < 4 by decide, ↓reduceIte]
  let p012 := polyAdd16 p01 (neonPolyNttMul16 t2 r2)
  have hAcc3 : acc3 = PolyVec128 p012 := funext fun k => simdAdd8h_polyVec128_comm p01 (neonPolyNttMul16 t2 r2) k
  have hSp3' : ∀ k : Fin 13, (s3.drop (2272 + 16 * k.val)).take 16 = leBytes128 (PolyVec128 p012 ⟨12 - k.val, by omega⟩) :=
    fun k => (hSp3 k).trans (congrArg leBytes128 (simdAdd8h_polyVec128_comm p01 (neonPolyNttMul16 t2 r2) _))
  rw [hAcc3]
  -- Iteration i = 3
  refine step_dot_outer_iter (i := 3) (by decide) hLen3
    (by exact (((hSub512 (off := 1536) hT_3 (by omega)).trans (hSub512 (off := 1536) hT_2 (by omega))).trans (hSub512 (off := 1536) hT_1 (by omega))).trans hT3)
    (by exact (((hSub512 (off := 1536) hR_3 (by omega)).trans (hSub512 (off := 1536) hR_2 (by omega))).trans (hSub512 (off := 1536) hR_1 (by omega))).trans hR3) hSp3' ?_
  intro s4 acc4 hLen4 h8_4 h2000_4 h2032_4 h2544_4 _ _ h23152_4 h24768_4 h31456_4 hDot4 _
  simp only [show ¬((3 : Nat) + 1 < 4) by decide, ↓reduceIte]
  let dot16 := kyberEncDot4Poly t0 t1 t2 t3 r0 r1 r2 r3
  have hDot4' : ∀ k : Fin 32, (s4.drop (26816 + 16 * k.val)).take 16 = leBytes128 (PolyVec128 dot16 k) :=
    fun k => (hDot4 k).trans (congrArg leBytes128 (simdAdd8h_polyVec128_comm p012 (neonPolyNttMul16 t3 r3) k))
  have hDotSlice : (s4.drop 26816).take 512 = poly16ToBytes dot16 := by
    have hLenP : (poly16ToBytes dot16).length = 512 :=
      LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs.poly16ToBytes_length dot16
    have h1 : (s4.drop 26816).take 512 = (((s4.drop 26816).take 512).drop 0).take 512 := by simp
    have h2 : poly16ToBytes dot16 = ((poly16ToBytes dot16).drop 0).take 512 := by simp [hLenP]
    rw [h1, h2]
    refine slice_eq_of_chunk16 (by decide : 512 % 16 = 0) fun k hk => ?_
    have hD : (((s4.drop 26816).take 512).drop (0 + 16 * k)).take 16 = (s4.drop (26816 + 16 * k)).take 16 := by
      rw [Nat.zero_add, List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
    rw [hD, Nat.zero_add, hDot4' ⟨k, by omega⟩, poly16ToBytes_chunk16 dot16 ⟨k, by omega⟩]; rfl
  exact hCont s4 hLen4
    (by rw [h8_4, h8_3, h8_2, h8_1])
    (by rw [h2000_4, h2000_3, h2000_2, h2000_1])
    (by rw [h2032_4, h2032_3, h2032_2, h2032_1])
    (by rw [h2544_4, h2544_3, h2544_2, h2544_1])
    (by rw [h23152_4, h23152_3, h23152_2, h23152_1])
    (by rw [h24768_4, h24768_3, h24768_2, h24768_1])
    (by rw [h31456_4, h31456_3, h31456_2, h31456_1])
    hDotSlice

/-! ## 6. Phase 6C: 7-Layer NEON InvNTT + `memcpy` (`b270..b298 → b299`) -/

private theorem ExtBuf.Matches.init_ro_w64 {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {v : BitVec 64} (hLen : bs.length = 8)
    (hV : bs = Val.encodeLE .w64 (.int .w64 v)) :
    ExtBuf.Matches
      { base := base, len := 8, dq := dq, initBs := some bs, cache8 := [(0, v)] }
      (.init base dq bs) := by
  refine ⟨bs, rfl, hLen, show 8 ≤ 2 ^ 64 by decide,
    (fun _ h => by cases h), (fun _ h _ _ _ => by cases h; rfl),
    (fun _ _ h => by cases h), ?_, (fun _ _ h => by cases h),
    (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  intro off v' hv
  cases off with
  | zero =>
      simp only [lookupNat, Nat.beq_refl, ↓reduceIte, Option.some.injEq] at hv
      subst hv
      dsimp only
      exact ⟨by decide, by decide, by rw [List.drop_zero, List.take_of_length_le (by omega), hV]⟩
  | succ _ => simp [lookupNat] at hv

private theorem ExtBuf.Matches.init_ro_w32 {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {v : BitVec 32} (hLen : bs.length = 4)
    (hV : bs = Val.encodeLE .w32 (.int .w32 v)) :
    ExtBuf.Matches
      { base := base, len := 4, dq := dq, initBs := some bs,
        word32 := some fun o => if o == 0 then some v else none }
      (.init base dq bs) := by
  refine ⟨bs, rfl, hLen, show 4 ≤ 2 ^ 64 by decide,
    (fun _ h => by cases h), (fun _ h _ _ _ => by cases h; rfl),
    (fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h),
    (fun _ _ _ h => by cases h), ?_, (fun _ _ _ h => by cases h)⟩
  intro g off v' hg hv _ _
  cases hg
  cases off with
  | zero =>
      simp at hv; subst hv
      rw [List.drop_zero, List.take_of_length_le (by omega), hV]
  | succ _ => simp at hv

private theorem zetaAtom_slice8_all :
    ((List.range 16).all fun c =>
      (zetaAtom.bytes.drop (248 - 8 * c)).take 8 ==
        Val.encodeLE .w64 (.int .w64
          (word64OfBytesLE (AtomSep.Pure.readSlice zetaAtom.bytes (248 - 8 * c) 8) 0))) = true := by
  decide +kernel

private theorem zetaAtom_slice8 {c : Nat} (hc : c < 16) :
    (zetaAtom.bytes.drop (248 - 8 * c)).take 8 =
      Val.encodeLE .w64 (.int .w64
        (word64OfBytesLE (AtomSep.Pure.readSlice zetaAtom.bytes (248 - 8 * c) 8) 0)) :=
  beq_iff_eq.mp (List.all_eq_true.mp zetaAtom_slice8_all c (List.mem_range.mpr hc))

private theorem zetaAtom_slice4_all :
    ((List.range 16).all fun c =>
      (zetaAtom.bytes.drop (124 - 4 * c)).take 4 ==
        Val.encodeLE .w32 (.int .w32
          (word32OfBytesLE (AtomSep.Pure.readSlice zetaAtom.bytes (124 - 4 * c) 4) 0))) = true := by
  decide +kernel

private theorem zetaAtom_slice4 {c : Nat} (hc : c < 16) :
    (zetaAtom.bytes.drop (124 - 4 * c)).take 4 =
      Val.encodeLE .w32 (.int .w32
        (word32OfBytesLE (AtomSep.Pure.readSlice zetaAtom.bytes (124 - 4 * c) 4) 0)) :=
  beq_iff_eq.mp (List.all_eq_true.mp zetaAtom_slice4_all c (List.mem_range.mpr hc))

private theorem cst16_off2720_eq_off3f0 :
    word128OfBytesLE cst16_off2720Atom.bytes 0 =
      word128OfBytesLE libcrux_ml_kem_cst16_off3f0Atom.bytes 0 := by
  decide +kernel

private theorem cst16_off2730_eq_off400 :
    word128OfBytesLE cst16_off2730Atom.bytes 0 =
      word128OfBytesLE libcrux_ml_kem_cst16_off400Atom.bytes 0 := by
  decide +kernel

private theorem dup8x16_1024_eq :
    dup8x16 1024#16 = 5316993114016037027336470557871834112#128 := by decide +kernel

private theorem dup8x16_f2ff_eq :
    dup8x16 0xf2ff#16 = 323002139300386343124531078118684750591#128 := by decide +kernel

-- Part 6.1: b270..b271 -> b272 (InvNTT Layer 2 loop)

private def invL2SymMap : SymId → Option SymVal
  | 44 => some (.ptr 1 0)
  | _ => none

private def invL2Args271 (off : BitVec 64) (zPtrSv : SymVal) (polyPtr x29Ptr : BitVec 64)
    (c2720 : BitVec 128) : List SymVal :=
  [ .val (.int .w64 off), zPtrSv, .val (.int .w64 polyPtr),
    .val (.int .w64 20159#64), .val (.int .w64 x29Ptr),
    .val (.v128 5316993114016037027336470557871834112#128),
    .val (.v128 323002139300386343124531078118684750591#128),
    .val (.v128 c2720), .val (.int .w64 62209#64), .val (.int .w64 3329#64) ]

private def invL2B270Buf (ab0 : BitVec 64) (stack : List (BitVec 8)) (c2720 : BitVec 128) : List ExtBuf :=
  [ { base := ab0, len := 32992, dq := .full, initBs := some stack,
      chunk16 := some fun k => if k == 125 then some c2720 else none } ]

private theorem invL2Step270_eq (ab0 x29Ptr : BitVec 64)
    (stack : List (BitVec 8)) (c2720 : BitVec 128) :
    stepExtBlock invL2SymMap prepAllocaMap 270
        [.val (.int .w64 x29Ptr)] (invL2B270Buf ab0 stack c2720) =
      some (271,
        [ .val (.int .w64 0#64), .ptr 1 0, .ptr 0 26816,
          .val (.int .w64 20159#64), .val (.int .w64 x29Ptr),
          .val (.v128 5316993114016037027336470557871834112#128),
          .val (.v128 323002139300386343124531078118684750591#128),
          .val (.v128 c2720), .val (.int .w64 62209#64), .val (.int .w64 3329#64) ],
        invL2B270Buf ab0 stack c2720) := by
  rfl

private def invL2IterBufs (pB zB : BitVec 64) (dqZ : Dfrac)
    (pBs zBs : List (BitVec 8)) (vLo vHi : BitVec 128) (z64 : BitVec 64) : List ExtBuf :=
  [ { base := pB, len := 32, dq := .full, initBs := some pBs,
      chunk16 := some fun k => match k with | 0 => some vLo | 1 => some vHi | _ => none },
    { base := zB, len := 8, dq := dqZ, initBs := some zBs, cache8 := [(0, z64)] } ]

private def invL2Step271 (off polyPtr x29Ptr : BitVec 64) (c2720 : BitVec 128) (bufs : List ExtBuf) :=
  let a271 := invL2Args271 off (.ptr 1 0) polyPtr x29Ptr c2720
  let senv1 := .ptr 0 0 :: a271.reverse
  (stepExtOpsFast (fun _ => none) (fun _ => none) ((kyberBlk 271).ops.drop 1) senv1 bufs).bind fun (e, b) =>
  match b with
  | [sb0, sb1] =>
      some (symEnvGet e 0,
        [29, 39, 49, 48, 47, 46, 45, 44, 43, 42].map (symEnvGet e),
        symEnvGet e 47,
        sb1, sb0.base, sb0.len, sb0.dq,
        lookupNat sb0.cache16 0, lookupNat sb0.cache16 16)
  | _ => none

private theorem invL2Step271_eq (pB zB off polyPtr x29Ptr : BitVec 64) (dqZ : Dfrac)
    (pBs zBs : List (BitVec 8)) (vLo vHi c2720 : BitVec 128) (z64 : BitVec 64) :
    invL2Step271 off polyPtr x29Ptr c2720 (invL2IterBufs pB zB dqZ pBs zBs vLo vHi z64) =
      let zTbl := simdTbl16b (z64.zeroExtend 128) c2720
      let pair := hwInvNttLayer2Pair vLo vHi zTbl
      some (.val (.bool (!(off + 32#64 - 512#64 == 0#64))),
        invL2Args271 (off + 32#64) (.ptr 1 18446744073709551608) polyPtr x29Ptr c2720,
        .val (.int .w64 x29Ptr),
        (invL2IterBufs pB zB dqZ pBs zBs vLo vHi z64)[1]!,
        pB, 32, .full, some pair.1, some pair.2) := by
  rfl

private theorem b271_ops_split :
    (kyberBlk 271).ops = [Op.pure (.bin .add .w64) [7, 9]] ++ (kyberBlk 271).ops.drop 1 := rfl

private theorem step_b270_to_b272
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetasPtr : BitVec 64} {dqZ : Dfrac}
    {stack : List (BitVec 8)} {inVecs : Fin 32 → BitVec 128} {rs : RegEnv} {F : SepProp}
    (hSym44 : envCtx.symAddr 44 = zetasPtr + 248#64)
    (hLen : stack.length = 32992)
    (h2000 : (stack.drop 2000).take 16 = cst16_off2720Atom.bytes)
    (hPoly : ∀ k : Fin 32, (stack.drop (26816 + 16 * k.val)).take 16 = leBytes128 (inVecs k))
    (hCont : ∀ (stack1 : List (BitVec 8)) (v1 : Fin 32 → BitVec 128),
      stack1.length = 32992 →
      (∀ (c : Nat) (hc : c < 16),
        (v1 ⟨2 * c, by omega⟩, v1 ⟨2 * c + 1, by omega⟩) =
          hwInvNttLayer2Pair (inVecs ⟨2 * c, by omega⟩) (inVecs ⟨2 * c + 1, by omega⟩) (hwZetaTblLayer2 c)) →
      (∀ k : Fin 32, (stack1.drop (26816 + 16 * k.val)).take 16 = leBytes128 (v1 k)) →
      (∀ lo n, (lo + n ≤ 26816 ∨ (27328 ≤ lo ∧ lo + n ≤ 32992)) →
        (stack1.drop lo).take n = (stack.drop lo).take n) →
      (ptsTo (ab 0) .full stack1 ∗ ptsTo zetasPtr dqZ zetaAtom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 272 [.int .w64 (ab 0 + 33056#64)] rs) :
    (ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr dqZ zetaAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 270 [.int .w64 (ab 0 + 33056#64)] rs := by
  let c2720 := word128OfBytesLE cst16_off2720Atom.bytes 0
  let sbufs270 := invL2B270Buf (ab 0) stack c2720
  have hC2720Enc : cst16_off2720Atom.bytes = Val.encodeLE .w128 (.v128 c2720) := by
    have hL : cst16_off2720Atom.bytes.length = 16 := by decide +kernel
    have hD : Val.decodeLE .w128 cst16_off2720Atom.bytes = .v128 c2720 := by decide +kernel
    rw [← hD]; exact (Val.encodeLE_decodeLE .w128 hL).symm
  have hMatch270 : ExtBufsMatch sbufs270 [.init (ab 0) .full stack] := by
    refine extBufsMatch_cons ?_ extBufsMatch_nil
    have hM := ExtBuf.Matches.init_stack (base := ab 0) (bs := stack)
      (ch := some fun k => if k == 125 then some c2720 else none) (w32 := none)
      (by omega) ?_ (fun _ _ _ h => by cases h)
    · rwa [hLen] at hM
    · intro f k v hf hv _
      cases hf
      cases hk : (k == 125) with
      | false => simp [hk] at hv
      | true =>
          have hk' : k = 125 := beq_iff_eq.mp hk
          subst hk'; simp at hv; subst hv
          simpa using h2000.trans hC2720Enc
  have hReach270 : BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
      (fun out m' => out = .jump 271
        ((invL2Args271 0#64 (.val (.int .w64 (zetasPtr + 248#64))) (ab 0 + 26816#64) (ab 0 + 33056#64) c2720).map
          (SymVal.eval fun _ => 0#64)) rs ∧ m' = [.init (ab 0) .full stack])
      270 [.int .w64 (ab 0 + 33056#64)] rs [.init (ab 0) .full stack] arm64BufRawSem := by
    let bases270 : Nat → BitVec 64 := fun i => if i == 0 then ab 0 else zetasPtr + 248#64
    refine bufReaches_of_stepExtBlock (bases := bases270) (kyberBlk_lookup (by decide))
      (fun i sb hi => by
        cases i with
        | zero => simp [invL2B270Buf] at hi; subst hi; rfl
        | succ _ => simp [invL2B270Buf] at hi)
      (fun s sv hs => by
        unfold invL2SymMap at hs
        split at hs <;> cases hs
        simp [SymVal.eval, bases270, hSym44])
      (fun slot sv hs => by unfold prepAllocaMap at hs; cases slot with | zero => cases hs; rfl | succ _ => cases hs)
      (invL2Step270_eq (ab 0) (ab 0 + 33056#64) stack c2720) hMatch270 fun m' hM' => ?_
    rcases extBufsMatch_cons_elim hM' with ⟨c0, m1, rfl, hMc0, hM1⟩
    have hNil := extBufsMatch_nil_elim hM1; subst hNil
    have hEqC0 : c0 = .init (ab 0) .full stack := by
      rcases hMc0 with ⟨bs', rfl, hBL, _, _, hI, _, _, _, _, _, _⟩
      dsimp only [invL2B270Buf] at hBL
      congr 1; apply List.ext_getElem?; intro idx
      by_cases hi : idx < 32992
      · exact hI stack rfl idx hi (fun _ hp => by cases hp)
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    subst hEqC0
    have hArgs271 :
        [ .val (.int .w64 0#64), .ptr 1 0, .ptr 0 26816,
          .val (.int .w64 20159#64), .val (.int .w64 (ab 0 + 33056#64)),
          .val (.v128 5316993114016037027336470557871834112#128),
          .val (.v128 323002139300386343124531078118684750591#128),
          .val (.v128 c2720), .val (.int .w64 62209#64), .val (.int .w64 3329#64) ].map
          (SymVal.eval bases270) =
        (invL2Args271 0#64 (.val (.int .w64 (zetasPtr + 248#64))) (ab 0 + 26816#64) (ab 0 + 33056#64) c2720).map
          (SymVal.eval fun _ => 0#64) := by
      simp only [invL2Args271, List.map_cons, List.map_nil, SymVal.eval, bases270]; rfl
    rw [hArgs271]
    exact BufReaches.done _ _ _ _ ⟨rfl, rfl⟩
  refine Entails.trans (Q := interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack] ∗
      (ptsTo zetasPtr dqZ zetaAtom.bytes ∗ F))
    (by simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]; sep_perm)
    (arm64WpPromotedBlock_of_bufReaches kyberEncV5_keptPlan_valid (bufReaches_keptAllocaPlan hReach270) ?_
      (fun _ _ _ h => by cases h.1))
  intro nb nvs nrs m' ⟨hJump, hM'⟩
  cases hJump; subst hM'
  -- Split 26816..27328 out of stack and run 16-iter loop on b271
  let v1 : Fin 32 → BitVec 128 := fun k =>
    let pair := hwInvNttLayer2Pair (inVecs ⟨2 * (k.val / 2), by omega⟩) (inVecs ⟨2 * (k.val / 2) + 1, by omega⟩)
      (hwZetaTblLayer2 (k.val / 2))
    if k.val % 2 = 0 then pair.1 else pair.2
  have hv1Spec : ∀ (c : Nat) (hc : c < 16),
      (v1 ⟨2 * c, by omega⟩, v1 ⟨2 * c + 1, by omega⟩) =
        hwInvNttLayer2Pair (inVecs ⟨2 * c, by omega⟩) (inVecs ⟨2 * c + 1, by omega⟩) (hwZetaTblLayer2 c) := by
    intro c hc
    have h1 : (2 * c) / 2 = c := by omega
    have h2 : (2 * c + 1) / 2 = c := by omega
    have h3 : (2 * c) % 2 = 0 := by omega
    have h4 : (2 * c + 1) % 2 = 1 := by omega
    simp [v1, h1, h2, h3, h4]
  let polyBs0 := (stack.drop 26816).take 512
  have hPoly0Len : polyBs0.length = 512 := by simp [polyBs0, hLen]
  have hSplitS := ptsTo_split_slice (ab 0) .full stack 26816 512 (by omega) (by omega)
  let outerF := ptsTo (ab 0) .full (stack.take 26816) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (26816 + 512)) .full (stack.drop (26816 + 512)) ∗ F
  let Inv : Nat → List Val → RegEnv → SepProp := fun n args regs =>
    ∃ₛ c : Fin 16, ∃ₛ pBs : List (BitVec 8),
      ⌜n = 16 - c.val ∧ regs = rs ∧ pBs.length = 512 ∧
        args = (invL2Args271 (BitVec.ofNat 64 (32 * c.val))
          (.val (.int .w64 (zetasPtr + BitVec.ofNat 64 (248 - 8 * c.val))))
          (ab 0 + 26816#64) (ab 0 + 33056#64) c2720).map (SymVal.eval fun _ => 0#64) ∧
        (∀ (k : Nat) (hk : k < 32), (pBs.drop (16 * k)).take 16 =
          leBytes128 (if k < 2 * c.val then v1 ⟨k, hk⟩ else inVecs ⟨k, hk⟩))⌝ ∗
      ptsTo (ab 0 + 26816#64) .full pBs ∗
      ptsTo zetasPtr dqZ zetaAtom.bytes ∗ outerF
  have hLoop : ∀ n args regs, Inv n args regs ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 271 args regs := by
    refine arm64WpPromotedBlock_loop_nat 271 Inv ?_
    intro n args regs ih
    refine sepExists_elim fun ⟨c, hc⟩ => sepExists_elim fun pBs =>
      pure_sepConj_elim_left fun ⟨hn, hRegs, hPLen, hArgs, hInvP⟩ => ?_
    dsimp only at hn hArgs hInvP; subst regs; subst hArgs
    let pB := ab 0 + 26816#64 + BitVec.ofNat 64 (32 * c)
    let zB := zetasPtr + BitVec.ofNat 64 (248 - 8 * c)
    let pSl := (pBs.drop (32 * c)).take 32
    let zSl := (zetaAtom.bytes.drop (248 - 8 * c)).take 8
    let vLo := inVecs ⟨2 * c, by omega⟩
    let vHi := inVecs ⟨2 * c + 1, by omega⟩
    let z64 := word64OfBytesLE (AtomSep.Pure.readSlice zetaAtom.bytes (248 - 8 * c) 8) 0
    have hPSlLen : pSl.length = 32 := by simp [pSl, hPLen]; omega
    have hZSlLen : zSl.length = 8 := by simp [zSl, zetaAtom_bytes_len]; omega
    let sbufs := invL2IterBufs pB zB dqZ pSl zSl vLo vHi z64
    let bases := extBases sbufs
    have hMatchP : ExtBuf.Matches sbufs[0]! (.init pB .full pSl) := by
      have hM := ExtBuf.Matches.init_stack (base := pB) (bs := pSl)
        (ch := some fun k => match k with | 0 => some vLo | 1 => some vHi | _ => none) (w32 := none)
        (by omega) ?_ (fun _ _ _ h => by cases h)
      · rwa [hPSlLen] at hM
      · intro f k v hf hv _
        cases hf
        have hDrop : ∀ j < 2, (pSl.drop (16 * j)).take 16 = (pBs.drop (16 * (2 * c + j))).take 16 := by
          intro j hj
          simp only [pSl]
          rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop,
            show 32 * c + 16 * j = 16 * (2 * c + j) by omega]
        cases k with
        | zero =>
            simp at hv; subst hv
            rw [hDrop 0 (by decide), Nat.add_zero, hInvP (2 * c) (by omega)]
            simp only [show ¬(2 * c < 2 * c) by omega, ↓reduceIte]; rfl
        | succ k' => cases k' with
          | zero =>
              simp at hv; subst hv
              rw [hDrop 1 (by decide), hInvP (2 * c + 1) (by omega)]
              simp only [show ¬(2 * c + 1 < 2 * c) by omega, ↓reduceIte]; rfl
          | succ _ => cases hv
    have hMatchZ : ExtBuf.Matches sbufs[1]! (.init zB dqZ zSl) :=
      ExtBuf.Matches.init_ro_w64 hZSlLen (zetaAtom_slice8 hc)
    have hMatch : ExtBufsMatch sbufs [.init pB .full pSl, .init zB dqZ zSl] :=
      extBufsMatch_cons hMatchP (extBufsMatch_cons hMatchZ extBufsMatch_nil)
    have hStep := invL2Step271_eq pB zB (BitVec.ofNat 64 (32 * c)) (ab 0 + 26816#64) (ab 0 + 33056#64)
      dqZ pSl zSl vLo vHi c2720 z64
    dsimp only [invL2Step271] at hStep
    cases hRun : stepExtOpsFast (fun _ => none) (fun _ => none) ((kyberBlk 271).ops.drop 1)
        (.ptr 0 0 :: (invL2Args271 (BitVec.ofNat 64 (32 * c)) (.ptr 1 0) (ab 0 + 26816#64) (ab 0 + 33056#64) c2720).reverse) sbufs with
    | none => rw [hRun] at hStep; cases hStep
    | some pRun =>
        rcases pRun with ⟨e271, b271⟩
        rw [hRun] at hStep; simp only [Option.bind_some] at hStep
        cases b271 with
        | nil => cases hStep
        | cons sb0' r1 => cases r1 with
          | nil => cases hStep
          | cons sb1' r2 => cases r2 with
            | cons _ _ => cases hStep
            | nil =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hStep
                rcases hStep with ⟨hCond, hLoopA, hExitA, hSb1Eq, hSb0B, hSb0L, hSb0Dq, hO0, hO1⟩
                have hZTbl : simdTbl16b (z64.zeroExtend 128) c2720 = hwZetaTblLayer2 c := by
                  simp only [hwZetaTblLayer2, z64, c2720, cst16_off2720_eq_off3f0]
                rw [hZTbl] at hO0 hO1
                let pair := hwInvNttLayer2Pair vLo vHi (hwZetaTblLayer2 c)
                let pNew := leBytes128 pair.1 ++ leBytes128 pair.2
                have hPNewLen : pNew.length = 32 := rfl
                let Stop : StepOutcome → BufMem → Prop := fun out m' =>
                  m' = [.init pB .full pNew, .init zB dqZ zSl] ∧
                  (if c + 1 < 16 then
                     out = .jump 271
                       ((invL2Args271 (BitVec.ofNat 64 (32 * (c + 1)))
                         (.val (.int .w64 (zetasPtr + BitVec.ofNat 64 (248 - 8 * (c + 1)))))
                         (ab 0 + 26816#64) (ab 0 + 33056#64) c2720).map (SymVal.eval fun _ => 0#64)) rs
                   else out = .jump 272 [.int .w64 (ab 0 + 33056#64)] rs)
                have hReach : BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop
                    271 ((invL2Args271 (BitVec.ofNat 64 (32 * c)) (.val (.int .w64 zB)) (ab 0 + 26816#64) (ab 0 + 33056#64) c2720).map
                      (SymVal.eval fun _ => 0#64)) rs [.init pB .full pSl, .init zB dqZ zSl] arm64BufRawSem := by
                  have hArgsIn :
                      (invL2Args271 (BitVec.ofNat 64 (32 * c)) (.val (.int .w64 zB)) (ab 0 + 26816#64) (ab 0 + 33056#64) c2720).map
                        (SymVal.eval fun _ => 0#64) =
                      (invL2Args271 (BitVec.ofNat 64 (32 * c)) (.ptr 1 0) (ab 0 + 26816#64) (ab 0 + 33056#64) c2720).map
                        (SymVal.eval bases) := by
                    simp only [invL2Args271, List.map_cons, List.map_nil, SymVal.eval, bases, sbufs, extBases,
                      invL2IterBufs, List.getElem?_cons_succ, List.getElem?_cons_zero]
                  rw [hArgsIn]
                  refine BufReaches.step_blk_eq (kyberBlk_lookup (by decide))
                    (promoteBlock_ops_empty Mem2RegPlan.empty 271 (kyberBlk 271) rfl rfl) ?_
                  rw [b271_ops_split, ← List.map_reverse]
                  have hG : ∀ e k, envGet (e.map (SymVal.eval bases)) k = (symEnvGet e k).eval bases := fun e k => by
                    simp only [envGet, symEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]
                    cases e[k]? <;> rfl
                  have hStep0 :
                      evalPromotedOps envCtx.symAddr ab cfg.tlsBase
                        (([Op.pure (.bin .add .w64) [7, 9]] ++ (kyberBlk 271).ops.drop 1).map .orig)
                        ((invL2Args271 (BitVec.ofNat 64 (32 * c)) (.ptr 1 0) (ab 0 + 26816#64)
                          (ab 0 + 33056#64) c2720).reverse.map (SymVal.eval bases)) rs
                        (fun env' regs' => evalPromotedTerm (kyberBlk 271).term env' regs') =
                      evalPromotedOps envCtx.symAddr ab cfg.tlsBase
                        (((kyberBlk 271).ops.drop 1).map .orig ++ [])
                        ((.ptr 0 0 :: (invL2Args271 (BitVec.ofNat 64 (32 * c)) (.ptr 1 0) (ab 0 + 26816#64)
                          (ab 0 + 33056#64) c2720).reverse).map (SymVal.eval bases)) rs
                        (fun env' regs' => evalPromotedTerm (kyberBlk 271).term env' regs') := by
                    rw [List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]
                    simp only [evalPromotedOps]
                    congr 1
                  rw [hStep0]
                  refine bufFuncMReaches_of_stepExtOpsFast (extBases_agree sbufs)
                    (fun _ _ h => by cases h) (fun _ _ h => by cases h) hRun hMatch fun m' hM' => ?_
                  rcases extBufsMatch_cons_elim hM' with ⟨c0', m1', rfl, hMc0', hM1'⟩
                  rcases extBufsMatch_cons_elim hM1' with ⟨c1', m2', rfl, hMc1', hM2'⟩
                  have hNil := extBufsMatch_nil_elim hM2'; subst hNil
                  have hC1Eq : c1' = .init zB dqZ zSl := by
                    rw [hSb1Eq] at hMc1'
                    rcases hMc1' with ⟨bs', rfl, hBL, _, _, hI, _, _, _, _, _, _⟩
                    change bs'.length = 8 at hBL
                    congr 1; apply List.ext_getElem?; intro idx
                    by_cases hi : idx < 8
                    · exact hI zSl rfl idx hi (fun _ hp => by cases hp)
                    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
                  subst hC1Eq
                  have hC0Eq : c0' = .init pB .full pNew := by
                    have hCopy := hMc0'
                    rcases hMc0' with ⟨bs', rfl, hBL, _⟩
                    rw [hSb0B, hSb0Dq]; rw [hSb0L] at hBL
                    congr 1
                    have hT0 := hCopy.chunk16_eq rfl hO0
                    have hT1 := hCopy.chunk16_eq rfl hO1
                    have h16 : (bs'.drop 16).take 16 = bs'.drop 16 :=
                      List.take_of_length_le (by rw [List.length_drop, hBL])
                    have hSp : bs' = (bs'.drop 0).take 16 ++ (bs'.drop 16).take 16 := by
                      rw [List.drop_zero, h16, List.take_append_drop]
                    rw [hSp, hT0, hT1]; rfl
                  subst hC0Eq
                  have hTerm271 : (kyberBlk 271).term =
                      .condBr 0 271 [29, 39, 49, 48, 47, 46, 45, 44, 43, 42] 272 [47] := rfl
                  simp only [evalPromotedOps, hTerm271, evalPromotedTerm, envGet_map_ext,
                    hCond, SymVal.eval, Val.asBool, envGetList_map_ext]
                  simp only [hLoopA, List.map_cons, List.map_nil, hExitA, SymVal.eval]
                  rw [dotInner_cond_eq hc]
                  by_cases hlt : c + 1 < 16
                  · simp only [hlt, decide_true, ↓reduceIte]
                    have hOffAdd : BitVec.ofNat 64 (32 * c) + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) := by
                      rw [← BitVec.ofNat_add]; apply congrArg (BitVec.ofNat 64); omega
                    have hZSub : zB + 18446744073709551608#64 = zetasPtr + BitVec.ofNat 64 (248 - 8 * (c + 1)) := by
                      dsimp only [zB]
                      rw [BitVec.add_assoc]
                      apply congrArg (zetasPtr + ·)
                      have h1 : BitVec.ofNat 64 (248 - 8 * c) = BitVec.ofNat 64 (248 - 8 * (c + 1)) + 8#64 := by
                        rw [← BitVec.ofNat_add]; apply congrArg (BitVec.ofNat 64); omega
                      rw [h1, BitVec.add_assoc]
                      have h2 : (8#64 : BitVec 64) + 18446744073709551608#64 = 0#64 := by decide
                      rw [h2, BitVec.add_zero]
                    have hEqL :
                        (invL2Args271 (BitVec.ofNat 64 (32 * c) + 32#64) (.ptr 1 18446744073709551608)
                          (ab 0 + 26816#64) (ab 0 + 33056#64) c2720).map (SymVal.eval bases) =
                        (invL2Args271 (BitVec.ofNat 64 (32 * (c + 1)))
                          (.val (.int .w64 (zetasPtr + BitVec.ofNat 64 (248 - 8 * (c + 1)))))
                          (ab 0 + 26816#64) (ab 0 + 33056#64) c2720).map (SymVal.eval fun _ => 0#64) := by
                      simp only [invL2Args271, List.map_cons, List.map_nil, SymVal.eval, bases, sbufs, extBases,
                        invL2IterBufs, List.getElem?_cons_succ, List.getElem?_cons_zero, hOffAdd, hZSub]
                    rw [hEqL]
                    exact BufFuncMReaches.ret (BufReaches.done _ _ _ _ ⟨rfl, by simp [hlt]⟩)
                  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
                    exact BufFuncMReaches.ret (BufReaches.done _ _ _ _ ⟨rfl, by simp [hlt]⟩)
                have hSplitP := ptsTo_split_slice (ab 0 + 26816#64) .full pBs (32 * c) 32 (by omega) (by omega)
                have hSplitZ := ptsTo_split_slice zetasPtr dqZ zetaAtom.bytes (248 - 8 * c) 8
                  (by rw [zetaAtom_bytes_len]; omega) (by rw [zetaAtom_bytes_len]; decide)
                let iterF :=
                  ptsTo (ab 0 + 26816#64) .full (pBs.take (32 * c)) ∗
                  ptsTo (ab 0 + 26816#64 + BitVec.ofNat 64 (32 * c + 32)) .full (pBs.drop (32 * c + 32)) ∗
                  ptsTo zetasPtr dqZ (zetaAtom.bytes.take (248 - 8 * c)) ∗
                  ptsTo (zetasPtr + BitVec.ofNat 64 (248 - 8 * c + 8)) dqZ (zetaAtom.bytes.drop (248 - 8 * c + 8)) ∗ outerF
                refine Entails.trans (Q := interpBufMem arm64V4Arch.logic [.init pB .full pSl, .init zB dqZ zSl] ∗ iterF)
                  ?_ (arm64WpPromotedBlock_of_bufReaches kyberEncV5_keptPlan_valid (bufReaches_keptAllocaPlan hReach) ?_
                    (fun _ _ _ ⟨_, hOut⟩ => by by_cases hlt : c + 1 < 16 <;> simp [hlt] at hOut))
                · rw [hSplitP, hSplitZ]
                  simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]
                  dsimp only [iterF, pB, zB, pSl, zSl]; sep_perm
                · intro nb' nvs' nrs' m1 ⟨hM1, hOut⟩
                  subst hM1
                  let pBs' := updateSlice pBs (32 * c) pNew
                  have hPLen' : pBs'.length = 512 := by rw [updateSlice_length (by omega), hPLen]
                  have hMergeP := ptsTo_merge_updateSlice (ab 0 + 26816#64) pBs pNew (32 * c) (by omega) (by omega)
                  rw [hPNewLen] at hMergeP
                  have hReass : (interpBufMem arm64V4Arch.logic [.init pB .full pNew, .init zB dqZ zSl] ∗ iterF) ⊢
                      (ptsTo (ab 0 + 26816#64) .full pBs' ∗ ptsTo zetasPtr dqZ zetaAtom.bytes ∗ outerF) := by
                    simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]
                    rw [hSplitZ, ← hMergeP]; dsimp only [iterF, pB, zB, zSl]; sep_perm
                  have hInvP' : ∀ (k : Nat) (hk : k < 32), (pBs'.drop (16 * k)).take 16 =
                      leBytes128 (if k < 2 * (c + 1) then v1 ⟨k, hk⟩ else inVecs ⟨k, hk⟩) := by
                    intro k hk
                    by_cases hIn : k = 2 * c ∨ k = 2 * c + 1
                    · have hSl := updateSlice_slice_eq (bs := pBs) (patch := pNew) (off := 32 * c) (n := 32) hPNewLen (by omega)
                      have hDrop : (pBs'.drop (16 * k)).take 16 = (pNew.drop (16 * (k - 2 * c))).take 16 := by
                        rw [← hSl, List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop,
                          show 32 * c + 16 * (k - 2 * c) = 16 * k by omega]
                      rw [hDrop]; simp only [show k < 2 * (c + 1) by omega, ↓reduceIte]
                      have hL16 : ∀ v, (leBytes128 v).length = 16 := fun _ => rfl
                      have hv1p := hv1Spec c hc
                      rcases hIn with rfl | rfl
                      · have hp1 : v1 ⟨2 * c, hk⟩ = pair.1 := congrArg Prod.fst hv1p
                        rw [hp1, Nat.sub_self, Nat.mul_zero, List.drop_zero]
                        dsimp only [pNew]
                        rw [List.take_append_of_le_length (Nat.le_of_eq (hL16 _).symm),
                            List.take_of_length_le (Nat.le_of_eq (hL16 _))]
                      · have hp2 : v1 ⟨2 * c + 1, hk⟩ = pair.2 := congrArg Prod.snd hv1p
                        rw [hp2, show 2 * c + 1 - 2 * c = 1 by omega, Nat.mul_one]
                        dsimp only [pNew]
                        rw [List.drop_append, hL16, Nat.sub_self, List.drop_zero,
                            List.drop_of_length_le (Nat.le_of_eq (hL16 _)), List.nil_append,
                            List.take_of_length_le (Nat.le_of_eq (hL16 _))]
                    · rw [updateSlice_slice_disjoint (by omega) (by rw [hPNewLen]; omega), hInvP k hk]
                      by_cases hlt2 : k < 2 * c
                      · simp [hlt2, show k < 2 * (c + 1) by omega]
                      · simp [hlt2, show ¬(k < 2 * (c + 1)) by omega]
                  by_cases hlt : c + 1 < 16
                  · simp only [hlt, ↓reduceIte] at hOut; cases hOut
                    refine Entails.trans hReass (Entails.trans ?_ (ih (16 - (c + 1)) (by omega) _ rs))
                    refine Entails.trans ?_ (sepExists_intro _ ⟨c + 1, hlt⟩)
                    refine Entails.trans ?_ (sepExists_intro _ pBs')
                    exact pure_sepConj_intro_left ⟨rfl, rfl, hPLen', rfl, hInvP'⟩ (Entails.refl _)
                  · simp only [hlt, ↓reduceIte] at hOut; cases hOut
                    let stack1 := updateSlice stack 26816 pBs'
                    have hLen1 : stack1.length = 32992 := by rw [updateSlice_length (by omega), hLen]
                    have hMergeS := ptsTo_merge_updateSlice (ab 0) stack pBs' 26816 (by omega) (by omega)
                    rw [hPLen'] at hMergeS
                    have hPoly1 : ∀ k : Fin 32, (stack1.drop (26816 + 16 * k.val)).take 16 = leBytes128 (v1 k) := by
                      intro k
                      have hSl := updateSlice_slice_eq (bs := stack) (patch := pBs') (off := 26816) (n := 512) hPLen' (by omega)
                      have hDrop : (stack1.drop (26816 + 16 * k.val)).take 16 = (pBs'.drop (16 * k.val)).take 16 := by
                        rw [← hSl, List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
                      rw [hDrop, hInvP' k.val k.isLt]
                      simp only [show k.val < 2 * (c + 1) by omega, ↓reduceIte]
                    have hPres1 : ∀ lo n, (lo + n ≤ 26816 ∨ (27328 ≤ lo ∧ lo + n ≤ 32992)) →
                        (stack1.drop lo).take n = (stack.drop lo).take n := fun lo n hR =>
                      updateSlice_slice_disjoint (by omega) (by rw [hPLen']; rcases hR with h1 | ⟨h2, _⟩ <;> omega)
                    have hReassS : (ptsTo (ab 0 + 26816#64) .full pBs' ∗ ptsTo zetasPtr dqZ zetaAtom.bytes ∗ outerF) ⊢
                        (ptsTo (ab 0) .full stack1 ∗ ptsTo zetasPtr dqZ zetaAtom.bytes ∗ F) := by
                      rw [← hMergeS]; dsimp only [outerF]; sep_perm
                    exact Entails.trans hReass (Entails.trans hReassS (hCont stack1 v1 hLen1 hv1Spec hPoly1 hPres1))
  refine Entails.trans ?_ (hLoop 16 _ rs)
  refine Entails.trans ?_ (sepExists_intro _ ⟨0, by decide⟩)
  refine Entails.trans ?_ (sepExists_intro _ polyBs0)
  refine pure_sepConj_intro_left ⟨rfl, rfl, hPoly0Len, by simp, ?_⟩ ?_
  · intro k hk
    simp only [Nat.mul_zero, Nat.not_lt_zero, ↓reduceIte, polyBs0]
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
    exact hPoly ⟨k, hk⟩
  · simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]
    rw [hSplitS]; dsimp only [outerF, polyBs0]; sep_perm

-- Part 6.2: b272..b273 -> b274 (InvNTT Layer 4 loop)

private def invL4SymMap : SymId → Option SymVal
  | 45 => some (.ptr 1 0)
  | _ => none

private def invL4Args273 (off : BitVec 64) (zPtrSv : SymVal) (polyPtr x29Ptr : BitVec 64)
    (c2730 : BitVec 128) : List SymVal :=
  [ .val (.int .w64 off), zPtrSv, .val (.int .w64 polyPtr), .val (.int .w64 x29Ptr),
    .val (.v128 (dup8x16 62209#16)), .val (.v128 (dup8x16 3329#16)), .val (.v128 c2730) ]

private def invL4B272Buf (ab0 : BitVec 64) (stack : List (BitVec 8)) (c2730 : BitVec 128) : List ExtBuf :=
  [ { base := ab0, len := 32992, dq := .full, initBs := some stack,
      chunk16 := some fun k => if k == 127 then some c2730 else none } ]

private theorem invL4Step272_eq (ab0 x29Ptr : BitVec 64)
    (stack : List (BitVec 8)) (c2730 : BitVec 128) :
    stepExtBlock invL4SymMap prepAllocaMap 272
        [.val (.int .w64 x29Ptr)] (invL4B272Buf ab0 stack c2730) =
      some (273,
        [ .val (.int .w64 0#64), .ptr 1 0, .ptr 0 26816, .val (.int .w64 x29Ptr),
          .val (.v128 (dup8x16 62209#16)), .val (.v128 (dup8x16 3329#16)), .val (.v128 c2730) ],
        invL4B272Buf ab0 stack c2730) := by
  rfl

private def hwInvNttLayer4PairRaw (vLo vHi zTbl : BitVec 128) : BitVec 128 × BitVec 128 :=
  let a := simdZip1_2d vLo vHi
  let b := simdZip2_2d vLo vHi
  let a' := simdAdd8h b a
  let b' := hwMontMulVec8h (simdSub8h b a) zTbl
  (bvInsertBits 64 64 (a' ||| a') b', simdZip2_2d a' b')

private theorem bvInsertBits_64_64_eq_simdZip1_2d (a' b' : BitVec 128) :
    bvInsertBits 64 64 (a' ||| a') b' = simdZip1_2d a' b' := by
  have hMask : BitVec.ofNat 128 (2 ^ 64 - 1) = 0x0000000000000000ffffffffffffffff#128 := by decide
  have hSh : (0x0000000000000000ffffffffffffffff#128 : BitVec 128) <<< 64 =
      0xffffffffffffffff0000000000000000#128 := by decide
  have hNot : ~~~(0xffffffffffffffff0000000000000000#128 : BitVec 128) =
      0x0000000000000000ffffffffffffffff#128 := by decide
  dsimp only [bvInsertBits, simdZip1_2d,
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64,
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64]
  rw [hMask, hSh, hNot]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_append, Bool.or_self]
  by_cases h64 : i < 64
  · have hM1 : (0x0000000000000000ffffffffffffffff#128 : BitVec 128).getLsbD i = true := by
      have : ∀ j : Fin 64, (0x0000000000000000ffffffffffffffff#128 : BitVec 128).getLsbD j.val = true := by decide
      exact this ⟨i, h64⟩
    simp [h64, hM1]
  · have hM2 : (0x0000000000000000ffffffffffffffff#128 : BitVec 128).getLsbD (i - 64) = true := by
      have : ∀ j : Fin 64, (0x0000000000000000ffffffffffffffff#128 : BitVec 128).getLsbD j.val = true := by decide
      exact this ⟨i - 64, by omega⟩
    simp [h64, hM2, show i - 64 < 64 by omega, hi]

private theorem hwInvNttLayer4PairRaw_eq (vLo vHi zTbl : BitVec 128) :
    hwInvNttLayer4PairRaw vLo vHi zTbl = hwInvNttLayer4Pair vLo vHi zTbl :=
  Prod.ext (bvInsertBits_64_64_eq_simdZip1_2d _ _) rfl

private def invL4IterBufs (pB zB : BitVec 64) (dqZ : Dfrac)
    (pBs zBs : List (BitVec 8)) (vLo vHi : BitVec 128) (z32 : BitVec 32) : List ExtBuf :=
  [ { base := pB, len := 32, dq := .full, initBs := some pBs,
      chunk16 := some fun k => match k with | 0 => some vLo | 1 => some vHi | _ => none },
    { base := zB, len := 4, dq := dqZ, initBs := some zBs,
      word32 := some fun o => if o == 0 then some z32 else none } ]

private def invL4Step273 (off polyPtr x29Ptr : BitVec 64) (c2730 : BitVec 128) (bufs : List ExtBuf) :=
  let a273 := invL4Args273 off (.ptr 1 0) polyPtr x29Ptr c2730
  let senv1 := .ptr 0 0 :: a273.reverse
  (stepExtOpsFast (fun _ => none) (fun _ => none) ((kyberBlk 273).ops.drop 1) senv1 bufs).bind fun (e, b) =>
  match b with
  | [sb0, sb1] =>
      some (symEnvGet e 0,
        [25, 33, 40, 39, 38, 37, 36].map (symEnvGet e),
        symEnvGet e 39,
        sb1, sb0.base, sb0.len, sb0.dq,
        lookupNat sb0.cache16 0, lookupNat sb0.cache16 16)
  | _ => none

private theorem invL4Step273_eq (pB zB off polyPtr x29Ptr : BitVec 64) (dqZ : Dfrac)
    (pBs zBs : List (BitVec 8)) (vLo vHi c2730 : BitVec 128) (z32 : BitVec 32) :
    invL4Step273 off polyPtr x29Ptr c2730 (invL4IterBufs pB zB dqZ pBs zBs vLo vHi z32) =
      let zTbl := simdTbl16b (z32.zeroExtend 128) c2730
      let pair := hwInvNttLayer4PairRaw vLo vHi zTbl
      some (.val (.bool (!(off + 32#64 - 512#64 == 0#64))),
        invL4Args273 (off + 32#64) (.ptr 1 18446744073709551612) polyPtr x29Ptr c2730,
        .val (.int .w64 x29Ptr),
        (invL4IterBufs pB zB dqZ pBs zBs vLo vHi z32)[1]!,
        pB, 32, .full, some pair.1, some pair.2) := by
  rfl

private theorem b273_ops_split :
    (kyberBlk 273).ops = [Op.pure (.bin .add .w64) [4, 6]] ++ (kyberBlk 273).ops.drop 1 := rfl

private theorem step_b272_to_b274
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetasPtr : BitVec 64} {dqZ : Dfrac}
    {stack : List (BitVec 8)} {v1 : Fin 32 → BitVec 128} {rs : RegEnv} {F : SepProp}
    (hSym45 : envCtx.symAddr 45 = zetasPtr + 124#64)
    (hLen : stack.length = 32992)
    (h2032 : (stack.drop 2032).take 16 = cst16_off2730Atom.bytes)
    (hPoly : ∀ k : Fin 32, (stack.drop (26816 + 16 * k.val)).take 16 = leBytes128 (v1 k))
    (hCont : ∀ (stack2 : List (BitVec 8)) (v2 : Fin 32 → BitVec 128),
      stack2.length = 32992 →
      (∀ (c : Nat) (hc : c < 16),
        (v2 ⟨2 * c, by omega⟩, v2 ⟨2 * c + 1, by omega⟩) =
          hwInvNttLayer4Pair (v1 ⟨2 * c, by omega⟩) (v1 ⟨2 * c + 1, by omega⟩) (hwZetaTblLayer4 c)) →
      (∀ k : Fin 32, (stack2.drop (26816 + 16 * k.val)).take 16 = leBytes128 (v2 k)) →
      (∀ lo n, (lo + n ≤ 26816 ∨ (27328 ≤ lo ∧ lo + n ≤ 32992)) →
        (stack2.drop lo).take n = (stack.drop lo).take n) →
      (ptsTo (ab 0) .full stack2 ∗ ptsTo zetasPtr dqZ zetaAtom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 274 [.int .w64 (ab 0 + 33056#64)] rs) :
    (ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr dqZ zetaAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 272 [.int .w64 (ab 0 + 33056#64)] rs := by
  let c2730 := word128OfBytesLE cst16_off2730Atom.bytes 0
  let sbufs272 := invL4B272Buf (ab 0) stack c2730
  have hC2730Enc : cst16_off2730Atom.bytes = Val.encodeLE .w128 (.v128 c2730) := by
    have hL : cst16_off2730Atom.bytes.length = 16 := by decide +kernel
    have hD : Val.decodeLE .w128 cst16_off2730Atom.bytes = .v128 c2730 := by decide +kernel
    rw [← hD]; exact (Val.encodeLE_decodeLE .w128 hL).symm
  have hMatch272 : ExtBufsMatch sbufs272 [.init (ab 0) .full stack] := by
    refine extBufsMatch_cons ?_ extBufsMatch_nil
    have hM := ExtBuf.Matches.init_stack (base := ab 0) (bs := stack)
      (ch := some fun k => if k == 127 then some c2730 else none) (w32 := none)
      (by omega) ?_ (fun _ _ _ h => by cases h)
    · rwa [hLen] at hM
    · intro f k v hf hv _
      cases hf
      cases hk : (k == 127) with
      | false => simp [hk] at hv
      | true =>
          have hk' : k = 127 := beq_iff_eq.mp hk
          subst hk'; simp at hv; subst hv
          simpa using h2032.trans hC2730Enc
  have hReach272 : BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
      (fun out m' => out = .jump 273
        ((invL4Args273 0#64 (.val (.int .w64 (zetasPtr + 124#64))) (ab 0 + 26816#64) (ab 0 + 33056#64) c2730).map
          (SymVal.eval fun _ => 0#64)) rs ∧ m' = [.init (ab 0) .full stack])
      272 [.int .w64 (ab 0 + 33056#64)] rs [.init (ab 0) .full stack] arm64BufRawSem := by
    let bases272 : Nat → BitVec 64 := fun i => if i == 0 then ab 0 else zetasPtr + 124#64
    refine bufReaches_of_stepExtBlock (bases := bases272) (kyberBlk_lookup (by decide))
      (fun i sb hi => by
        cases i with
        | zero => simp [invL4B272Buf] at hi; subst hi; rfl
        | succ _ => simp [invL4B272Buf] at hi)
      (fun s sv hs => by
        unfold invL4SymMap at hs
        split at hs <;> cases hs
        simp [SymVal.eval, bases272, hSym45])
      (fun slot sv hs => by unfold prepAllocaMap at hs; cases slot with | zero => cases hs; rfl | succ _ => cases hs)
      (invL4Step272_eq (ab 0) (ab 0 + 33056#64) stack c2730) hMatch272 fun m' hM' => ?_
    rcases extBufsMatch_cons_elim hM' with ⟨c0, m1, rfl, hMc0, hM1⟩
    have hNil := extBufsMatch_nil_elim hM1; subst hNil
    have hEqC0 : c0 = .init (ab 0) .full stack := by
      rcases hMc0 with ⟨bs', rfl, hBL, _, _, hI, _, _, _, _, _, _⟩
      dsimp only [invL4B272Buf] at hBL
      congr 1; apply List.ext_getElem?; intro idx
      by_cases hi : idx < 32992
      · exact hI stack rfl idx hi (fun _ hp => by cases hp)
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    subst hEqC0
    have hArgs273 :
        [ .val (.int .w64 0#64), .ptr 1 0, .ptr 0 26816, .val (.int .w64 (ab 0 + 33056#64)),
          .val (.v128 (dup8x16 62209#16)), .val (.v128 (dup8x16 3329#16)), .val (.v128 c2730) ].map
          (SymVal.eval bases272) =
        (invL4Args273 0#64 (.val (.int .w64 (zetasPtr + 124#64))) (ab 0 + 26816#64) (ab 0 + 33056#64) c2730).map
          (SymVal.eval fun _ => 0#64) := by
      simp only [invL4Args273, List.map_cons, List.map_nil, SymVal.eval, bases272]; rfl
    rw [hArgs273]
    exact BufReaches.done _ _ _ _ ⟨rfl, rfl⟩
  refine Entails.trans (Q := interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack] ∗
      (ptsTo zetasPtr dqZ zetaAtom.bytes ∗ F))
    (by simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]; sep_perm)
    (arm64WpPromotedBlock_of_bufReaches kyberEncV5_keptPlan_valid (bufReaches_keptAllocaPlan hReach272) ?_
      (fun _ _ _ h => by cases h.1))
  intro nb nvs nrs m' ⟨hJump, hM'⟩
  cases hJump; subst hM'
  let v2 : Fin 32 → BitVec 128 := fun k =>
    let pair := hwInvNttLayer4Pair (v1 ⟨2 * (k.val / 2), by omega⟩) (v1 ⟨2 * (k.val / 2) + 1, by omega⟩)
      (hwZetaTblLayer4 (k.val / 2))
    if k.val % 2 = 0 then pair.1 else pair.2
  have hv2Spec : ∀ (c : Nat) (hc : c < 16),
      (v2 ⟨2 * c, by omega⟩, v2 ⟨2 * c + 1, by omega⟩) =
        hwInvNttLayer4Pair (v1 ⟨2 * c, by omega⟩) (v1 ⟨2 * c + 1, by omega⟩) (hwZetaTblLayer4 c) := by
    intro c hc
    have h1 : (2 * c) / 2 = c := by omega
    have h2 : (2 * c + 1) / 2 = c := by omega
    have h3 : (2 * c) % 2 = 0 := by omega
    have h4 : (2 * c + 1) % 2 = 1 := by omega
    simp [v2, h1, h2, h3, h4]
  let polyBs0 := (stack.drop 26816).take 512
  have hPoly0Len : polyBs0.length = 512 := by simp [polyBs0, hLen]
  have hSplitS := ptsTo_split_slice (ab 0) .full stack 26816 512 (by omega) (by omega)
  let outerF := ptsTo (ab 0) .full (stack.take 26816) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (26816 + 512)) .full (stack.drop (26816 + 512)) ∗ F
  let Inv : Nat → List Val → RegEnv → SepProp := fun n args regs =>
    ∃ₛ c : Fin 16, ∃ₛ pBs : List (BitVec 8),
      ⌜n = 16 - c.val ∧ regs = rs ∧ pBs.length = 512 ∧
        args = (invL4Args273 (BitVec.ofNat 64 (32 * c.val))
          (.val (.int .w64 (zetasPtr + BitVec.ofNat 64 (124 - 4 * c.val))))
          (ab 0 + 26816#64) (ab 0 + 33056#64) c2730).map (SymVal.eval fun _ => 0#64) ∧
        (∀ (k : Nat) (hk : k < 32), (pBs.drop (16 * k)).take 16 =
          leBytes128 (if k < 2 * c.val then v2 ⟨k, hk⟩ else v1 ⟨k, hk⟩))⌝ ∗
      ptsTo (ab 0 + 26816#64) .full pBs ∗
      ptsTo zetasPtr dqZ zetaAtom.bytes ∗ outerF
  have hLoop : ∀ n args regs, Inv n args regs ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 273 args regs := by
    refine arm64WpPromotedBlock_loop_nat 273 Inv ?_
    intro n args regs ih
    refine sepExists_elim fun ⟨c, hc⟩ => sepExists_elim fun pBs =>
      pure_sepConj_elim_left fun ⟨hn, hRegs, hPLen, hArgs, hInvP⟩ => ?_
    dsimp only at hn hArgs hInvP; subst regs; subst hArgs
    let pB := ab 0 + 26816#64 + BitVec.ofNat 64 (32 * c)
    let zB := zetasPtr + BitVec.ofNat 64 (124 - 4 * c)
    let pSl := (pBs.drop (32 * c)).take 32
    let zSl := (zetaAtom.bytes.drop (124 - 4 * c)).take 4
    let vLo := v1 ⟨2 * c, by omega⟩
    let vHi := v1 ⟨2 * c + 1, by omega⟩
    let z32 := word32OfBytesLE (AtomSep.Pure.readSlice zetaAtom.bytes (124 - 4 * c) 4) 0
    have hPSlLen : pSl.length = 32 := by simp [pSl, hPLen]; omega
    have hZSlLen : zSl.length = 4 := by simp [zSl, zetaAtom_bytes_len]; omega
    let sbufs := invL4IterBufs pB zB dqZ pSl zSl vLo vHi z32
    let bases := extBases sbufs
    have hMatchP : ExtBuf.Matches sbufs[0]! (.init pB .full pSl) := by
      have hM := ExtBuf.Matches.init_stack (base := pB) (bs := pSl)
        (ch := some fun k => match k with | 0 => some vLo | 1 => some vHi | _ => none) (w32 := none)
        (by omega) ?_ (fun _ _ _ h => by cases h)
      · rwa [hPSlLen] at hM
      · intro f k v hf hv _
        cases hf
        have hDrop : ∀ j < 2, (pSl.drop (16 * j)).take 16 = (pBs.drop (16 * (2 * c + j))).take 16 := by
          intro j hj
          simp only [pSl]
          rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop,
            show 32 * c + 16 * j = 16 * (2 * c + j) by omega]
        cases k with
        | zero =>
            simp at hv; subst hv
            rw [hDrop 0 (by decide), Nat.add_zero, hInvP (2 * c) (by omega)]
            simp only [show ¬(2 * c < 2 * c) by omega, ↓reduceIte]; rfl
        | succ k' => cases k' with
          | zero =>
              simp at hv; subst hv
              rw [hDrop 1 (by decide), hInvP (2 * c + 1) (by omega)]
              simp only [show ¬(2 * c + 1 < 2 * c) by omega, ↓reduceIte]; rfl
          | succ _ => cases hv
    have hMatchZ : ExtBuf.Matches sbufs[1]! (.init zB dqZ zSl) :=
      ExtBuf.Matches.init_ro_w32 hZSlLen (zetaAtom_slice4 hc)
    have hMatch : ExtBufsMatch sbufs [.init pB .full pSl, .init zB dqZ zSl] :=
      extBufsMatch_cons hMatchP (extBufsMatch_cons hMatchZ extBufsMatch_nil)
    have hStep := invL4Step273_eq pB zB (BitVec.ofNat 64 (32 * c)) (ab 0 + 26816#64) (ab 0 + 33056#64)
      dqZ pSl zSl vLo vHi c2730 z32
    dsimp only [invL4Step273] at hStep
    cases hRun : stepExtOpsFast (fun _ => none) (fun _ => none) ((kyberBlk 273).ops.drop 1)
        (.ptr 0 0 :: (invL4Args273 (BitVec.ofNat 64 (32 * c)) (.ptr 1 0) (ab 0 + 26816#64) (ab 0 + 33056#64) c2730).reverse) sbufs with
    | none => rw [hRun] at hStep; cases hStep
    | some pRun =>
        rcases pRun with ⟨e273, b273⟩
        rw [hRun] at hStep; simp only [Option.bind_some] at hStep
        cases b273 with
        | nil => cases hStep
        | cons sb0' r1 => cases r1 with
          | nil => cases hStep
          | cons sb1' r2 => cases r2 with
            | cons _ _ => cases hStep
            | nil =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hStep
                rcases hStep with ⟨hCond, hLoopA, hExitA, hSb1Eq, hSb0B, hSb0L, hSb0Dq, hO0, hO1⟩
                have hZTbl : simdTbl16b (z32.zeroExtend 128) c2730 = hwZetaTblLayer4 c := by
                  simp only [hwZetaTblLayer4, z32, c2730, cst16_off2730_eq_off400]
                rw [hZTbl, hwInvNttLayer4PairRaw_eq] at hO0 hO1
                let pair := hwInvNttLayer4Pair vLo vHi (hwZetaTblLayer4 c)
                let pNew := leBytes128 pair.1 ++ leBytes128 pair.2
                have hPNewLen : pNew.length = 32 := rfl
                let Stop : StepOutcome → BufMem → Prop := fun out m' =>
                  m' = [.init pB .full pNew, .init zB dqZ zSl] ∧
                  (if c + 1 < 16 then
                     out = .jump 273
                       ((invL4Args273 (BitVec.ofNat 64 (32 * (c + 1)))
                         (.val (.int .w64 (zetasPtr + BitVec.ofNat 64 (124 - 4 * (c + 1)))))
                         (ab 0 + 26816#64) (ab 0 + 33056#64) c2730).map (SymVal.eval fun _ => 0#64)) rs
                   else out = .jump 274 [.int .w64 (ab 0 + 33056#64)] rs)
                have hReach : BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop
                    273 ((invL4Args273 (BitVec.ofNat 64 (32 * c)) (.val (.int .w64 zB)) (ab 0 + 26816#64) (ab 0 + 33056#64) c2730).map
                      (SymVal.eval fun _ => 0#64)) rs [.init pB .full pSl, .init zB dqZ zSl] arm64BufRawSem := by
                  have hArgsIn :
                      (invL4Args273 (BitVec.ofNat 64 (32 * c)) (.val (.int .w64 zB)) (ab 0 + 26816#64) (ab 0 + 33056#64) c2730).map
                        (SymVal.eval fun _ => 0#64) =
                      (invL4Args273 (BitVec.ofNat 64 (32 * c)) (.ptr 1 0) (ab 0 + 26816#64) (ab 0 + 33056#64) c2730).map
                        (SymVal.eval bases) := by
                    simp only [invL4Args273, List.map_cons, List.map_nil, SymVal.eval, bases, sbufs, extBases,
                      invL4IterBufs, List.getElem?_cons_succ, List.getElem?_cons_zero]
                  rw [hArgsIn]
                  refine BufReaches.step_blk_eq (kyberBlk_lookup (by decide))
                    (promoteBlock_ops_empty Mem2RegPlan.empty 273 (kyberBlk 273) rfl rfl) ?_
                  rw [b273_ops_split, ← List.map_reverse]
                  have hG : ∀ e k, envGet (e.map (SymVal.eval bases)) k = (symEnvGet e k).eval bases := fun e k => by
                    simp only [envGet, symEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]
                    cases e[k]? <;> rfl
                  have hStep0 :
                      evalPromotedOps envCtx.symAddr ab cfg.tlsBase
                        (([Op.pure (.bin .add .w64) [4, 6]] ++ (kyberBlk 273).ops.drop 1).map .orig)
                        ((invL4Args273 (BitVec.ofNat 64 (32 * c)) (.ptr 1 0) (ab 0 + 26816#64)
                          (ab 0 + 33056#64) c2730).reverse.map (SymVal.eval bases)) rs
                        (fun env' regs' => evalPromotedTerm (kyberBlk 273).term env' regs') =
                      evalPromotedOps envCtx.symAddr ab cfg.tlsBase
                        (((kyberBlk 273).ops.drop 1).map .orig ++ [])
                        ((.ptr 0 0 :: (invL4Args273 (BitVec.ofNat 64 (32 * c)) (.ptr 1 0) (ab 0 + 26816#64)
                          (ab 0 + 33056#64) c2730).reverse).map (SymVal.eval bases)) rs
                        (fun env' regs' => evalPromotedTerm (kyberBlk 273).term env' regs') := by
                    rw [List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]
                    simp only [evalPromotedOps]
                    congr 1
                  rw [hStep0]
                  refine bufFuncMReaches_of_stepExtOpsFast (extBases_agree sbufs)
                    (fun _ _ h => by cases h) (fun _ _ h => by cases h) hRun hMatch fun m' hM' => ?_
                  rcases extBufsMatch_cons_elim hM' with ⟨c0', m1', rfl, hMc0', hM1'⟩
                  rcases extBufsMatch_cons_elim hM1' with ⟨c1', m2', rfl, hMc1', hM2'⟩
                  have hNil := extBufsMatch_nil_elim hM2'; subst hNil
                  have hC1Eq : c1' = .init zB dqZ zSl := by
                    rw [hSb1Eq] at hMc1'
                    rcases hMc1' with ⟨bs', rfl, hBL, _, _, hI, _, _, _, _, _, _⟩
                    change bs'.length = 4 at hBL
                    congr 1; apply List.ext_getElem?; intro idx
                    by_cases hi : idx < 4
                    · exact hI zSl rfl idx hi (fun _ hp => by cases hp)
                    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
                  subst hC1Eq
                  have hC0Eq : c0' = .init pB .full pNew := by
                    have hCopy := hMc0'
                    rcases hMc0' with ⟨bs', rfl, hBL, _⟩
                    rw [hSb0B, hSb0Dq]; rw [hSb0L] at hBL
                    congr 1
                    have hT0 := hCopy.chunk16_eq rfl hO0
                    have hT1 := hCopy.chunk16_eq rfl hO1
                    have h16 : (bs'.drop 16).take 16 = bs'.drop 16 :=
                      List.take_of_length_le (by rw [List.length_drop, hBL])
                    have hSp : bs' = (bs'.drop 0).take 16 ++ (bs'.drop 16).take 16 := by
                      rw [List.drop_zero, h16, List.take_append_drop]
                    rw [hSp, hT0, hT1]; rfl
                  subst hC0Eq
                  have hTerm273 : (kyberBlk 273).term =
                      .condBr 0 273 [25, 33, 40, 39, 38, 37, 36] 274 [39] := rfl
                  simp only [evalPromotedOps, hTerm273, evalPromotedTerm, envGet_map_ext,
                    hCond, SymVal.eval, Val.asBool, envGetList_map_ext]
                  simp only [hLoopA, List.map_cons, List.map_nil, hExitA, SymVal.eval]
                  rw [dotInner_cond_eq hc]
                  by_cases hlt : c + 1 < 16
                  · simp only [hlt, decide_true, ↓reduceIte]
                    have hOffAdd : BitVec.ofNat 64 (32 * c) + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) := by
                      rw [← BitVec.ofNat_add]; apply congrArg (BitVec.ofNat 64); omega
                    have hZSub : zB + 18446744073709551612#64 = zetasPtr + BitVec.ofNat 64 (124 - 4 * (c + 1)) := by
                      dsimp only [zB]
                      rw [BitVec.add_assoc]
                      apply congrArg (zetasPtr + ·)
                      have h1 : BitVec.ofNat 64 (124 - 4 * c) = BitVec.ofNat 64 (124 - 4 * (c + 1)) + 4#64 := by
                        rw [← BitVec.ofNat_add]; apply congrArg (BitVec.ofNat 64); omega
                      rw [h1, BitVec.add_assoc]
                      have h2 : (4#64 : BitVec 64) + 18446744073709551612#64 = 0#64 := by decide
                      rw [h2, BitVec.add_zero]
                    have hEqL :
                        (invL4Args273 (BitVec.ofNat 64 (32 * c) + 32#64) (.ptr 1 18446744073709551612)
                          (ab 0 + 26816#64) (ab 0 + 33056#64) c2730).map (SymVal.eval bases) =
                        (invL4Args273 (BitVec.ofNat 64 (32 * (c + 1)))
                          (.val (.int .w64 (zetasPtr + BitVec.ofNat 64 (124 - 4 * (c + 1)))))
                          (ab 0 + 26816#64) (ab 0 + 33056#64) c2730).map (SymVal.eval fun _ => 0#64) := by
                      simp only [invL4Args273, List.map_cons, List.map_nil, SymVal.eval, bases, sbufs, extBases,
                        invL4IterBufs, List.getElem?_cons_succ, List.getElem?_cons_zero, hOffAdd, hZSub]
                    rw [hEqL]
                    exact BufFuncMReaches.ret (BufReaches.done _ _ _ _ ⟨rfl, by simp [hlt]⟩)
                  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
                    exact BufFuncMReaches.ret (BufReaches.done _ _ _ _ ⟨rfl, by simp [hlt]⟩)
                have hSplitP := ptsTo_split_slice (ab 0 + 26816#64) .full pBs (32 * c) 32 (by omega) (by omega)
                have hSplitZ := ptsTo_split_slice zetasPtr dqZ zetaAtom.bytes (124 - 4 * c) 4
                  (by rw [zetaAtom_bytes_len]; omega) (by rw [zetaAtom_bytes_len]; decide)
                let iterF :=
                  ptsTo (ab 0 + 26816#64) .full (pBs.take (32 * c)) ∗
                  ptsTo (ab 0 + 26816#64 + BitVec.ofNat 64 (32 * c + 32)) .full (pBs.drop (32 * c + 32)) ∗
                  ptsTo zetasPtr dqZ (zetaAtom.bytes.take (124 - 4 * c)) ∗
                  ptsTo (zetasPtr + BitVec.ofNat 64 (124 - 4 * c + 4)) dqZ (zetaAtom.bytes.drop (124 - 4 * c + 4)) ∗ outerF
                refine Entails.trans (Q := interpBufMem arm64V4Arch.logic [.init pB .full pSl, .init zB dqZ zSl] ∗ iterF)
                  ?_ (arm64WpPromotedBlock_of_bufReaches kyberEncV5_keptPlan_valid (bufReaches_keptAllocaPlan hReach) ?_
                    (fun _ _ _ ⟨_, hOut⟩ => by by_cases hlt : c + 1 < 16 <;> simp [hlt] at hOut))
                · rw [hSplitP, hSplitZ]
                  simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]
                  dsimp only [iterF, pB, zB, pSl, zSl]; sep_perm
                · intro nb' nvs' nrs' m1 ⟨hM1, hOut⟩
                  subst hM1
                  let pBs' := updateSlice pBs (32 * c) pNew
                  have hPLen' : pBs'.length = 512 := by rw [updateSlice_length (by omega), hPLen]
                  have hMergeP := ptsTo_merge_updateSlice (ab 0 + 26816#64) pBs pNew (32 * c) (by omega) (by omega)
                  rw [hPNewLen] at hMergeP
                  have hReass : (interpBufMem arm64V4Arch.logic [.init pB .full pNew, .init zB dqZ zSl] ∗ iterF) ⊢
                      (ptsTo (ab 0 + 26816#64) .full pBs' ∗ ptsTo zetasPtr dqZ zetaAtom.bytes ∗ outerF) := by
                    simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]
                    rw [hSplitZ, ← hMergeP]; dsimp only [iterF, pB, zB, zSl]; sep_perm
                  have hInvP' : ∀ (k : Nat) (hk : k < 32), (pBs'.drop (16 * k)).take 16 =
                      leBytes128 (if k < 2 * (c + 1) then v2 ⟨k, hk⟩ else v1 ⟨k, hk⟩) := by
                    intro k hk
                    by_cases hIn : k = 2 * c ∨ k = 2 * c + 1
                    · have hSl := updateSlice_slice_eq (bs := pBs) (patch := pNew) (off := 32 * c) (n := 32) hPNewLen (by omega)
                      have hDrop : (pBs'.drop (16 * k)).take 16 = (pNew.drop (16 * (k - 2 * c))).take 16 := by
                        rw [← hSl, List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop,
                          show 32 * c + 16 * (k - 2 * c) = 16 * k by omega]
                      rw [hDrop]; simp only [show k < 2 * (c + 1) by omega, ↓reduceIte]
                      have hL16 : ∀ v, (leBytes128 v).length = 16 := fun _ => rfl
                      have hv2p := hv2Spec c hc
                      rcases hIn with rfl | rfl
                      · have hp1 : v2 ⟨2 * c, hk⟩ = pair.1 := congrArg Prod.fst hv2p
                        rw [hp1, Nat.sub_self, Nat.mul_zero, List.drop_zero]
                        dsimp only [pNew]
                        rw [List.take_append_of_le_length (Nat.le_of_eq (hL16 _).symm),
                            List.take_of_length_le (Nat.le_of_eq (hL16 _))]
                      · have hp2 : v2 ⟨2 * c + 1, hk⟩ = pair.2 := congrArg Prod.snd hv2p
                        rw [hp2, show 2 * c + 1 - 2 * c = 1 by omega, Nat.mul_one]
                        dsimp only [pNew]
                        rw [List.drop_append, hL16, Nat.sub_self, List.drop_zero,
                            List.drop_of_length_le (Nat.le_of_eq (hL16 _)), List.nil_append,
                            List.take_of_length_le (Nat.le_of_eq (hL16 _))]
                    · rw [updateSlice_slice_disjoint (by omega) (by rw [hPNewLen]; omega), hInvP k hk]
                      by_cases hlt2 : k < 2 * c
                      · simp [hlt2, show k < 2 * (c + 1) by omega]
                      · simp [hlt2, show ¬(k < 2 * (c + 1)) by omega]
                  by_cases hlt : c + 1 < 16
                  · simp only [hlt, ↓reduceIte] at hOut; cases hOut
                    refine Entails.trans hReass (Entails.trans ?_ (ih (16 - (c + 1)) (by omega) _ rs))
                    refine Entails.trans ?_ (sepExists_intro _ ⟨c + 1, hlt⟩)
                    refine Entails.trans ?_ (sepExists_intro _ pBs')
                    exact pure_sepConj_intro_left ⟨rfl, rfl, hPLen', rfl, hInvP'⟩ (Entails.refl _)
                  · simp only [hlt, ↓reduceIte] at hOut; cases hOut
                    let stack2 := updateSlice stack 26816 pBs'
                    have hLen2 : stack2.length = 32992 := by rw [updateSlice_length (by omega), hLen]
                    have hMergeS := ptsTo_merge_updateSlice (ab 0) stack pBs' 26816 (by omega) (by omega)
                    rw [hPLen'] at hMergeS
                    have hPoly2 : ∀ k : Fin 32, (stack2.drop (26816 + 16 * k.val)).take 16 = leBytes128 (v2 k) := by
                      intro k
                      have hSl := updateSlice_slice_eq (bs := stack) (patch := pBs') (off := 26816) (n := 512) hPLen' (by omega)
                      have hDrop : (stack2.drop (26816 + 16 * k.val)).take 16 = (pBs'.drop (16 * k.val)).take 16 := by
                        rw [← hSl, List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
                      rw [hDrop, hInvP' k.val k.isLt]
                      simp only [show k.val < 2 * (c + 1) by omega, ↓reduceIte]
                    have hPres2 : ∀ lo n, (lo + n ≤ 26816 ∨ (27328 ≤ lo ∧ lo + n ≤ 32992)) →
                        (stack2.drop lo).take n = (stack.drop lo).take n := fun lo n hR =>
                      updateSlice_slice_disjoint (by omega) (by rw [hPLen']; rcases hR with h1 | ⟨h2, _⟩ <;> omega)
                    have hReassS : (ptsTo (ab 0 + 26816#64) .full pBs' ∗ ptsTo zetasPtr dqZ zetaAtom.bytes ∗ outerF) ⊢
                        (ptsTo (ab 0) .full stack2 ∗ ptsTo zetasPtr dqZ zetaAtom.bytes ∗ F) := by
                      rw [← hMergeS]; dsimp only [outerF]; sep_perm
                    exact Entails.trans hReass (Entails.trans hReassS (hCont stack2 v2 hLen2 hv2Spec hPoly2 hPres2))
  refine Entails.trans ?_ (hLoop 16 _ rs)
  refine Entails.trans ?_ (sepExists_intro _ ⟨0, by decide⟩)
  refine Entails.trans ?_ (sepExists_intro _ polyBs0)
  refine pure_sepConj_intro_left ⟨rfl, rfl, hPoly0Len, by simp, ?_⟩ ?_
  · intro k hk
    simp only [Nat.mul_zero, Nat.not_lt_zero, ↓reduceIte, polyBs0]
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
    exact hPoly ⟨k, hk⟩
  · simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]
    rw [hSplitS]; dsimp only [outerF, polyBs0]; sep_perm

-- Part 6.3: Unrolled InvNTT Layers 3-7 + Barrett (b274..b298@34) in 5 1-stage chunks + memcpy + b298.drop 35 -> b299

private def mixS4 (s3 s4 : Vec32) : Vec32 :=
  let s4' := hwStage4 s3
  { s4 with v23 := s4'.v23, v24 := s4'.v24, v25 := s4'.v25, v26 := s4'.v26,
            v27 := s4'.v27, v28 := s4'.v28, v29 := s4'.v29, v30 := s4'.v30, v31 := s4'.v31 }

private def mixS5 (s4 s5 : Vec32) : Vec32 :=
  let s5' := hwStage5 s4
  { s5 with v26 := s5'.v26, v27 := s5'.v27, v30 := s5'.v30, v31 := s5'.v31 }

private def mixS6 (s5 s6 : Vec32) : Vec32 :=
  let s6' := hwStage6 s5
  { s6 with v22 := s6'.v22, v23 := s6'.v23, v28 := s6'.v28, v29 := s6'.v29, v30 := s6'.v30, v31 := s6'.v31 }

private def mixS7 (s6 s7 : Vec32) : Vec32 :=
  let s7' := hwStage7 s6
  { s7 with v13 := s7'.v13, v14 := s7'.v14, v15 := s7'.v15, v28 := s7'.v28, v29 := s7'.v29, v30 := s7'.v30, v31 := s7'.v31 }

private def invArgs282 (x29Ptr : BitVec 64) (s3 s4 : Vec32) : List SymVal :=
  [ .ptr 0 28672, .val (.int .w64 x29Ptr),
    .val (.v128 (simdAdd8h s3.v26 s3.v24)),
    .val (.v128 s4.v19),
    .val (.v128 (simdAdd8h s3.v27 s3.v25)),
    .val (.v128 s4.v18),
    .val (.v128 s4.v22),
    .val (.v128 (dup8x16 3329#16)),
    .val (.v128 (dup8x16 20159#16)),
    .val (.v128 (simdSshr8h (simdSqdmulh8h (simdSub8h s3.v23 s3.v21) (dup8x16 1577#16)) 1)),
    .val (.v128 (simdSub8h s3.v26 s3.v24)),
    .val (.v128 (simdSqdmulh8h (simdMul8h (simdSub8h s3.v23 s3.v21) (dup8x16 61737#16)) (dup8x16 3329#16))),
    .val (.v128 (simdAdd8h (simdSqdmulh8h (simdAdd8h s3.v26 s3.v24) (dup8x16 20159#16)) 5316993114016037027336470557871834112#128)),
    .val (.v128 (simdMul8h (simdSub8h s3.v27 s3.v25) (dup8x16 27758#16))),
    .val (.v128 (dup8x16 48842#16)),
    .val (.v128 (simdAdd8h s4.v4 s4.v0)),
    .val (.v128 s4.v5),
    .val (.v128 (simdSqdmulh8h (simdAdd8h s3.v27 s3.v25) (dup8x16 20159#16))),
    .val (.v128 (dup8x16 622#16)),
    .val (.v128 s4.v1),
    .val (.v128 (simdMul8h (simdSub8h s3.v26 s3.v24) (dup8x16 27758#16))),
    .val (.v128 (simdSub8h s4.v4 s4.v0)),
    .val (.v128 s4.v20),
    .val (.v128 s4.v17),
    .val (.v128 s4.v21),
    .val (.v128 (simdSub8h s3.v27 s3.v25)),
    .val (.v128 5316993114016037027336470557871834112#128) ]

private def invArgs287 (x29Ptr : BitVec 64) (s4 s5 : Vec32) : List SymVal :=
  [ .ptr 0 30944, .ptr 0 26816, .val (.int .w64 512#64), .val (.int .w64 787#64),
    .ptr 0 30944, .val (.int .w64 x29Ptr),
    .val (.v128 (simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h s4.v30 s4.v26) (dup8x16 20159#16)) 5316993114016037027336470557871834112#128) 11)),
    .val (.v128 (simdAdd8h s4.v30 s4.v26)),
    .val (.v128 (simdMul8h (simdSub8h s4.v31 s4.v27) (dup8x16 13525#16))),
    .val (.v128 (simdSqdmulh8h (simdSub8h s4.v30 s4.v26) (dup8x16 1493#16))),
    .val (.v128 (simdAdd8h s5.v8 s5.v0)),
    .val (.v128 323002139300386343124531078118684750591#128),
    .val (.v128 (dup8x16 3329#16)),
    .val (.v128 (simdSqdmulh8h (simdSub8h s4.v31 s4.v27) (dup8x16 1493#16))),
    .val (.v128 (simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h s4.v31 s4.v27) (dup8x16 20159#16)) 5316993114016037027336470557871834112#128) 11)),
    .val (.v128 (simdMul8h (simdSub8h s4.v30 s4.v26) (dup8x16 13525#16))),
    .val (.v128 s5.v0), .val (.v128 s5.v1), .val (.v128 s5.v9), .val (.v128 s5.v8),
    .val (.v128 s5.v10), .val (.v128 s5.v3),
    .val (.v128 5316993114016037027336470557871834112#128),
    .val (.v128 (dup8x16 20159#16)),
    .val (.v128 (simdAdd8h s4.v31 s4.v27)),
    .val (.v128 (simdSqdmulh8h (simdAdd8h s5.v8 s5.v0) (dup8x16 20159#16))),
    .val (.v128 (simdAdd8h s5.v9 s5.v1)) ]

private def invArgs291 (x29Ptr : BitVec 64) (s5 s6 : Vec32) : List SymVal :=
  [ .ptr 0 30944, .ptr 0 26816, .val (.int .w64 512#64), .val (.int .w64 31498#64),
    .ptr 0 30944, .val (.int .w64 x29Ptr),
    .val (.v128 (dup8x16 65177#16)), .val (.v128 (dup8x16 14745#16)),
    .val (.v128 (simdAdd8h s5.v30 s5.v22)),
    .val (.v128 (simdAdd8h (simdSqdmulh8h (simdAdd8h s5.v31 s5.v23) (dup8x16 20159#16)) 5316993114016037027336470557871834112#128)),
    .val (.v128 (simdMul8h (simdSub8h s5.v30 s5.v22) (dup8x16 14745#16))),
    .val (.v128 (dup8x16 3329#16)),
    .val (.v128 (simdSshr8h (simdSqdmulh8h (simdSub8h s5.v28 s5.v20) (dup8x16 65177#16)) 1)),
    .val (.v128 (simdSshr8h (simdSqdmulh8h (simdSub8h s5.v29 s5.v21) (dup8x16 65177#16)) 1)),
    .val (.v128 (simdSub8h s5.v30 s5.v22)),
    .val (.v128 (simdSshr8h (simdSqdmulh8h (simdMul8h (simdSub8h s5.v29 s5.v21) (dup8x16 14745#16)) (dup8x16 3329#16)) 1)),
    .val (.v128 s6.v16), .val (.v128 s6.v3), .val (.v128 s6.v19), .val (.v128 s6.v18),
    .val (.v128 5316993114016037027336470557871834112#128),
    .val (.v128 323002139300386343124531078118684750591#128),
    .val (.v128 (dup8x16 20159#16)),
    .val (.v128 (simdAdd8h s5.v31 s5.v23)),
    .val (.v128 (simdSub8h s5.v31 s5.v23)),
    .val (.v128 (simdSshr8h (simdSqdmulh8h (simdMul8h (simdSub8h s5.v28 s5.v20) (dup8x16 14745#16)) (dup8x16 3329#16)) 1)),
    .val (.v128 (simdAdd8h (simdSqdmulh8h (simdAdd8h s5.v30 s5.v22) (dup8x16 20159#16)) 5316993114016037027336470557871834112#128)) ]

private def invArgs295 (x29Ptr : BitVec 64) (s6 s7 : Vec32) : List SymVal :=
  [ .ptr 0 30944, .ptr 0 26816, .val (.int .w64 512#64), .ptr 0 30944, .val (.int .w64 x29Ptr),
    .val (.v128 (dup8x16 64778#16)),
    .val (.v128 (simdMul8h (simdSub8h s6.v31 s6.v15) (dup8x16 31498#16))),
    .val (.v128 (simdAdd8h (simdSqdmulh8h (simdAdd8h s6.v31 s6.v15) (dup8x16 20159#16)) 5316993114016037027336470557871834112#128)),
    .val (.v128 (simdAdd8h s6.v30 s6.v14)),
    .val (.v128 s7.v13),
    .val (.v128 (simdAdd8h s6.v31 s6.v15)),
    .val (.v128 (dup8x16 3329#16)),
    .val (.v128 (simdSshr8h (simdSqdmulh8h (simdSub8h s6.v28 s6.v12) (dup8x16 64778#16)) 1)),
    .val (.v128 (simdSshr8h (simdSqdmulh8h (simdMul8h (simdSub8h s6.v28 s6.v12) (dup8x16 31498#16)) (dup8x16 3329#16)) 1)),
    .val (.v128 (simdSub8h s6.v30 s6.v14)),
    .val (.v128 (simdSshr8h (simdSqdmulh8h (simdSub8h s6.v29 s6.v13) (dup8x16 64778#16)) 1)),
    .val (.v128 (simdSqdmulh8h (simdSub8h s6.v31 s6.v15) (dup8x16 64778#16))),
    .val (.v128 5316993114016037027336470557871834112#128),
    .val (.v128 323002139300386343124531078118684750591#128),
    .val (.v128 (dup8x16 20159#16)),
    .val (.v128 (simdMul8h (simdSub8h s6.v30 s6.v14) (dup8x16 31498#16))),
    .val (.v128 (simdSqdmulh8h (simdMul8h (simdSub8h s6.v29 s6.v13) (dup8x16 31498#16)) (dup8x16 3329#16))),
    .val (.v128 (simdAdd8h (simdSqdmulh8h (simdAdd8h s6.v30 s6.v14) (dup8x16 20159#16)) 5316993114016037027336470557871834112#128)) ]

private def invArgs299 (x29Ptr : BitVec 64) : List SymVal :=
  [ .ptr 0 30960, .ptr 0 24784, .ptr 0 31472, .val (.int .w64 16#64), .val (.int .w64 x29Ptr),
    .val (.v128 (dup8x16 20159#16)),
    .val (.v128 323002139300386343124531078118684750591#128),
    .val (.v128 (dup8x16 3329#16)),
    .val (.v128 5316993114016037027336470557871834112#128),
    .val (.int .w64 1441#64), .val (.int .w64 55457#64) ]

private def hwBarrett8hLit (v : BitVec 128) : BitVec 128 :=
  simdMla8h v
    (simdSshr8h (simdAdd8h (simdSqdmulh8h v (dup8x16 20159#16))
      5316993114016037027336470557871834112#128) 11)
    323002139300386343124531078118684750591#128

private theorem hwBarrett8hLit_eq (v : BitVec 128) : hwBarrett8hLit v = hwBarrett8h v := by
  simp only [hwBarrett8hLit, hwBarrett8h, dup8x16_1024_eq, dup8x16_f2ff_eq]

private def hwStage6Lit (s : Vec32) : Vec32 :=
  Vec32.mk
    (hwBarrett8hLit (simdAdd8h s.v8 s.v0)) (hwBarrett8hLit (simdAdd8h s.v9 s.v1))
    (hwBarrett8hLit (simdAdd8h s.v10 s.v2)) (hwBarrett8hLit (simdAdd8h s.v11 s.v3))
    (hwBarrett8hLit (simdAdd8h s.v12 s.v4)) (hwBarrett8hLit (simdAdd8h s.v13 s.v5))
    (hwBarrett8hLit (simdAdd8h s.v14 s.v6)) (hwBarrett8hLit (simdAdd8h s.v15 s.v7))
    (hwMontMulTwisted8h (simdSub8h s.v8 s.v0) 3) (hwMontMulTwisted8h (simdSub8h s.v9 s.v1) 3)
    (hwMontMulTwisted8h (simdSub8h s.v10 s.v2) 3) (hwMontMulTwisted8h (simdSub8h s.v11 s.v3) 3)
    (hwMontMulTwisted8h (simdSub8h s.v12 s.v4) 3) (hwMontMulTwisted8h (simdSub8h s.v13 s.v5) 3)
    (hwMontMulTwisted8h (simdSub8h s.v14 s.v6) 3) (hwMontMulTwisted8h (simdSub8h s.v15 s.v7) 3)
    (hwBarrett8hLit (simdAdd8h s.v24 s.v16)) (hwBarrett8hLit (simdAdd8h s.v25 s.v17))
    (hwBarrett8hLit (simdAdd8h s.v26 s.v18)) (hwBarrett8hLit (simdAdd8h s.v27 s.v19))
    (hwBarrett8hLit (simdAdd8h s.v28 s.v20)) (hwBarrett8hLit (simdAdd8h s.v29 s.v21))
    (hwBarrett8hLit (simdAdd8h s.v30 s.v22)) (hwBarrett8hLit (simdAdd8h s.v31 s.v23))
    (hwMontMulTwisted8h (simdSub8h s.v24 s.v16) 2) (hwMontMulTwisted8h (simdSub8h s.v25 s.v17) 2)
    (hwMontMulTwisted8h (simdSub8h s.v26 s.v18) 2) (hwMontMulTwisted8h (simdSub8h s.v27 s.v19) 2)
    (hwMontMulTwisted8h (simdSub8h s.v28 s.v20) 2) (hwMontMulTwisted8h (simdSub8h s.v29 s.v21) 2)
    (hwMontMulTwisted8h (simdSub8h s.v30 s.v22) 2) (hwMontMulTwisted8h (simdSub8h s.v31 s.v23) 2)

private def mixS5Lit (s4 s5 : Vec32) : Vec32 :=
  { s5 with
    v26 := hwBarrett8hLit (simdAdd8h s4.v30 s4.v26),
    v27 := hwBarrett8hLit (simdAdd8h s4.v31 s4.v27),
    v30 := hwMontMulTwisted8h (simdSub8h s4.v30 s4.v26) 4,
    v31 := hwMontMulTwisted8h (simdSub8h s4.v31 s4.v27) 4 }

private theorem mixS5Lit_eq (s4 s5 : Vec32) : mixS5Lit s4 s5 = mixS5 s4 s5 := by
  simp only [mixS5Lit, mixS5, hwStage5, hwBarrett8hLit_eq]

private theorem hwStage6Lit_eq (s : Vec32) : hwStage6Lit s = hwStage6 s := by
  simp only [hwStage6Lit, hwStage6, hwBarrett8hLit_eq]

private def mixS6Lit (s5 s6 : Vec32) : Vec32 :=
  let s6' := hwStage6Lit s5
  { s6 with v22 := s6'.v22, v23 := s6'.v23, v28 := s6'.v28, v29 := s6'.v29, v30 := s6'.v30, v31 := s6'.v31 }

private theorem mixS6Lit_eq (s5 s6 : Vec32) : mixS6Lit s5 s6 = mixS6 s5 s6 := by
  simp only [mixS6Lit, mixS6, hwStage6Lit_eq]

private def hwStage7Lit (s : Vec32) : Vec32 :=
  Vec32.mk
    (hwBarrett8hLit (simdAdd8h s.v16 s.v0)) (hwBarrett8hLit (simdAdd8h s.v17 s.v1))
    (hwBarrett8hLit (simdAdd8h s.v18 s.v2)) (hwBarrett8hLit (simdAdd8h s.v19 s.v3))
    (hwBarrett8hLit (simdAdd8h s.v20 s.v4)) (hwBarrett8hLit (simdAdd8h s.v21 s.v5))
    (hwBarrett8hLit (simdAdd8h s.v22 s.v6)) (hwBarrett8hLit (simdAdd8h s.v23 s.v7))
    (hwBarrett8hLit (simdAdd8h s.v24 s.v8)) (hwBarrett8hLit (simdAdd8h s.v25 s.v9))
    (hwBarrett8hLit (simdAdd8h s.v26 s.v10)) (hwBarrett8hLit (simdAdd8h s.v27 s.v11))
    (hwBarrett8hLit (simdAdd8h s.v28 s.v12)) (hwBarrett8hLit (simdAdd8h s.v29 s.v13))
    (hwBarrett8hLit (simdAdd8h s.v30 s.v14)) (hwBarrett8hLit (simdAdd8h s.v31 s.v15))
    (hwMontMulTwisted8h (simdSub8h s.v16 s.v0) 1) (hwMontMulTwisted8h (simdSub8h s.v17 s.v1) 1)
    (hwMontMulTwisted8h (simdSub8h s.v18 s.v2) 1) (hwMontMulTwisted8h (simdSub8h s.v19 s.v3) 1)
    (hwMontMulTwisted8h (simdSub8h s.v20 s.v4) 1) (hwMontMulTwisted8h (simdSub8h s.v21 s.v5) 1)
    (hwMontMulTwisted8h (simdSub8h s.v22 s.v6) 1) (hwMontMulTwisted8h (simdSub8h s.v23 s.v7) 1)
    (hwMontMulTwisted8h (simdSub8h s.v24 s.v8) 1) (hwMontMulTwisted8h (simdSub8h s.v25 s.v9) 1)
    (hwMontMulTwisted8h (simdSub8h s.v26 s.v10) 1) (hwMontMulTwisted8h (simdSub8h s.v27 s.v11) 1)
    (hwMontMulTwisted8h (simdSub8h s.v28 s.v12) 1) (hwMontMulTwisted8h (simdSub8h s.v29 s.v13) 1)
    (hwMontMulTwisted8h (simdSub8h s.v30 s.v14) 1) (hwMontMulTwisted8h (simdSub8h s.v31 s.v15) 1)

private theorem hwStage7Lit_eq (s : Vec32) : hwStage7Lit s = hwStage7 s := by
  simp only [hwStage7Lit, hwStage7, hwBarrett8hLit_eq]

private def mixS7Lit (s6 s7 : Vec32) : Vec32 :=
  let s7' := hwStage7Lit s6
  { s7 with v14 := s7'.v14, v15 := s7'.v15, v28 := s7'.v28, v29 := s7'.v29, v30 := s7'.v30, v31 := s7'.v31 }

private theorem mixS7Lit_self (s6 : Vec32) : mixS7Lit s6 (hwStage7 s6) = hwStage7 s6 := by
  simp only [mixS7Lit, hwStage7Lit_eq]

private def hwStage8Lit (s : Vec32) : Vec32 :=
  Vec32.mk
    (hwBarrett8hLit s.v0) (hwBarrett8hLit s.v1) (hwBarrett8hLit s.v2) (hwBarrett8hLit s.v3)
    (hwBarrett8hLit s.v4) (hwBarrett8hLit s.v5) (hwBarrett8hLit s.v6) (hwBarrett8hLit s.v7)
    (hwBarrett8hLit s.v8) (hwBarrett8hLit s.v9) (hwBarrett8hLit s.v10) (hwBarrett8hLit s.v11)
    (hwBarrett8hLit s.v12) (hwBarrett8hLit s.v13) (hwBarrett8hLit s.v14) (hwBarrett8hLit s.v15)
    (hwBarrett8hLit s.v16) (hwBarrett8hLit s.v17) (hwBarrett8hLit s.v18) (hwBarrett8hLit s.v19)
    (hwBarrett8hLit s.v20) (hwBarrett8hLit s.v21) (hwBarrett8hLit s.v22) (hwBarrett8hLit s.v23)
    (hwBarrett8hLit s.v24) (hwBarrett8hLit s.v25) (hwBarrett8hLit s.v26) (hwBarrett8hLit s.v27)
    (hwBarrett8hLit s.v28) (hwBarrett8hLit s.v29) (hwBarrett8hLit s.v30) (hwBarrett8hLit s.v31)

private theorem hwStage8Lit_eq (s : Vec32) : hwStage8Lit s = hwStage8Barrett s := by
  simp only [hwStage8Lit, hwStage8Barrett, hwBarrett8hLit_eq]

private def stepExtBlocksChain : List BlockId → List SymVal → List ExtBuf → Option (BlockId × List SymVal × List ExtBuf)
  | [], _, _ => none
  | [b], args, bufs => stepExtBlock (fun _ => none) prepAllocaMap b args bufs
  | b :: b1 :: bs, args, bufs =>
      (stepExtBlock (fun _ => none) prepAllocaMap b args bufs).bind fun (nb, args', bufs') =>
        if Nat.beq nb b1 then stepExtBlocksChain (b1 :: bs) args' bufs' else none

private theorem bufReaches_of_stepExtBlocksChain
    {bases : Nat → BitVec 64} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {b0 : BlockId} {rest : List BlockId} {nb : BlockId}
    {sargs nextArgs : List SymVal} {sbufs sbufs' : List ExtBuf} {rs : RegEnv} {m : BufMem}
    (hValid : ∀ b ∈ b0 :: rest, b < 310)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hAlloca : ∀ slot sv, prepAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hChain : stepExtBlocksChain (b0 :: rest) sargs sbufs = some (nb, nextArgs, sbufs'))
    (hMatch : ExtBufsMatch sbufs m)
    (hNext : ∀ m', ExtBufsMatch sbufs' m' →
      BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop nb
        (nextArgs.map (SymVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop b0
      (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem := by
  induction rest generalizing b0 sargs sbufs m with
  | nil =>
      simp only [stepExtBlocksChain] at hChain
      exact bufReaches_of_stepExtBlock (kyberBlk_lookup (hValid b0 (List.mem_cons_self ..)))
        hBases (fun _ _ h => by cases h) hAlloca hChain hMatch hNext
  | cons b1 tl ih =>
      simp only [stepExtBlocksChain] at hChain
      cases hStep : stepExtBlock (fun _ => none) prepAllocaMap b0 sargs sbufs with
      | none => rw [hStep] at hChain; cases hChain
      | some p =>
          rcases p with ⟨nb0, args1, bufs1⟩
          rw [hStep, Option.bind_some] at hChain
          cases hEq : Nat.beq nb0 b1 with
          | false => simp [hEq] at hChain
          | true =>
              simp only [hEq, ↓reduceIte] at hChain
              have hNb : nb0 = b1 := Nat.eq_of_beq_eq_true hEq
              subst hNb
              refine bufReaches_of_stepExtBlock (kyberBlk_lookup (hValid b0 (List.mem_cons_self ..)))
                hBases (fun _ _ h => by cases h) hAlloca hStep hMatch fun m1 hM1 => ?_
              exact ih (fun b hb => hValid b (List.mem_cons_of_mem _ hb))
                (stepExtBlock_bases hBases hStep) hChain hM1

private def invTailChunk1 (ab0 x29Ptr : BitVec 64) (stack : List (BitVec 8)) (s2 : Vec32) :=
  let buf : ExtBuf :=
    { base := ab0, len := 32992, dq := .full, initBs := some stack,
      chunk16 := some (fun k => if hk : 1676 ≤ k ∧ k < 1708 then some (s2.get ⟨k - 1676, by omega⟩) else none) }
  (stepExtBlocksChain [274, 275, 276, 277, 278, 279, 280, 281] [.val (.int .w64 x29Ptr)] [buf]).bind fun (nb, a, bs) =>
  match bs with
  | [sb0] =>
      some (nb, a, sb0.base, sb0.len, sb0.dq, sb0.initBs,
        disjointAll sb0.dirty 0 2368, disjointAll sb0.dirty 2480 24336, disjointAll sb0.dirty 27328 5664,
        lookupNat sb0.cache16 2384, lookupNat sb0.cache16 2400, lookupNat sb0.cache16 2416,
        lookupNat sb0.cache16 2432, lookupNat sb0.cache16 2464,
        List.ofFn (fun k : Fin 32 => lookupNat sb0.cache16 (26816 + 16 * k.val)))
  | _ => none

set_option maxRecDepth 2048 in
private theorem invTailChunk1_eq (ab0 x29Ptr : BitVec 64) (stack : List (BitVec 8)) (s2 : Vec32) :
    invTailChunk1 ab0 x29Ptr stack s2 =
      let s3 := hwStage3 s2
      let s4 := hwStage4 s3
      some (282, invArgs282 x29Ptr s3 s4, ab0, 32992, .full, some stack, true, true, true,
        some s3.v27, some s3.v26, some s4.v16, some s3.v31, some s3.v14,
        List.ofFn (fun k : Fin 32 => some (if k.val < 16 then s4.get k else s3.get k))) := by
  rfl

private def invTailChunk2 (ab0 x29Ptr : BitVec 64) (stack : List (BitVec 8)) (s3 s4 : Vec32) :=
  let buf : ExtBuf :=
    { base := ab0, len := 32992, dq := .full, initBs := some stack,
      chunk16 := some (fun k =>
        if k == 149 then some s3.v27
        else if k == 150 then some s3.v26
        else if k == 151 then some s4.v16
        else if k == 152 then some s3.v31
        else if k == 154 then some s3.v14
        else if hk : 1676 ≤ k ∧ k < 1708 then
          let idx : Fin 32 := ⟨k - 1676, by omega⟩
          some (if idx.val < 16 then s4.get idx else s3.get idx)
        else none) }
  (stepExtBlocksChain [282, 283, 284, 285, 286] (invArgs282 x29Ptr s3 s4) [buf]).bind fun (nb, a, bs) =>
  match bs with
  | [sb0] =>
      some (nb, a, sb0.base, sb0.len, sb0.dq, sb0.initBs,
        disjointAll sb0.dirty 0 2368, disjointAll sb0.dirty 2480 24336, disjointAll sb0.dirty 27328 5664,
        lookupNat sb0.cache16 2368, lookupNat sb0.cache16 2448,
        List.ofFn (fun k : Fin 32 =>
          if k.val == 26 || k.val == 27 || k.val == 30 || k.val == 31 then none
          else lookupNat sb0.cache16 (26816 + 16 * k.val)))
  | _ => none

set_option maxRecDepth 2048 in
private theorem invTailChunk2_eq (ab0 x29Ptr : BitVec 64) (stack : List (BitVec 8)) (s3 s4 : Vec32) :
    invTailChunk2 ab0 x29Ptr stack s3 s4 =
      let s4m := mixS4 s3 s4
      let s5 := hwStage5 s4m
      some (287, invArgs287 x29Ptr s4m s5, ab0, 32992, .full, some stack, true, true, true,
        some (dup8x16 20159#16), some (dup8x16 3329#16),
        List.ofFn (fun k : Fin 32 =>
          if k.val == 26 || k.val == 27 || k.val == 30 || k.val == 31 then none
          else some (s5.get k))) := by
  rfl

private def invTailChunk3 (ab0 x29Ptr : BitVec 64) (stack : List (BitVec 8)) (s4 s5 : Vec32) :=
  let buf : ExtBuf :=
    { base := ab0, len := 32992, dq := .full, initBs := some stack,
      chunk16 := some (fun k =>
        if hk : 1676 ≤ k ∧ k < 1708 then
          let idx : Fin 32 := ⟨k - 1676, by omega⟩
          if idx.val == 26 || idx.val == 27 || idx.val == 30 || idx.val == 31 then none
          else some (s5.get idx)
        else none) }
  (stepExtBlocksChain [287, 288, 289, 290] (invArgs287 x29Ptr s4 s5) [buf]).bind fun (nb, a, bs) =>
  match bs with
  | [sb0] =>
      let c := sb0.cache16
      some (nb, a, sb0.base, sb0.len, sb0.dq, sb0.initBs,
        disjointAll sb0.dirty 0 26816, disjointAll sb0.dirty 27328 5664,
        disjointAll sb0.dirty 27168 32, disjointAll sb0.dirty 27264 32,
        [lookupNat c 26816, lookupNat c 26832, lookupNat c 26848, lookupNat c 26864,
         lookupNat c 26880, lookupNat c 26896, lookupNat c 26912, lookupNat c 26928,
         lookupNat c 26944, lookupNat c 26960, lookupNat c 26976, lookupNat c 26992,
         lookupNat c 27008, lookupNat c 27024, lookupNat c 27040, lookupNat c 27056,
         lookupNat c 27072, lookupNat c 27088, lookupNat c 27104, lookupNat c 27120,
         lookupNat c 27136, lookupNat c 27152, none, none,
         lookupNat c 27200, lookupNat c 27216, lookupNat c 27232, lookupNat c 27248,
         none, none, lookupNat c 27296, lookupNat c 27312])
  | _ => none

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
private theorem invTailChunk3_eq (ab0 x29Ptr : BitVec 64) (stack : List (BitVec 8)) (s4 s5 : Vec32) :
    invTailChunk3 ab0 x29Ptr stack s4 s5 =
      let s5m := mixS5Lit s4 s5
      let s6 := hwStage6Lit s5m
      some (291, invArgs291 x29Ptr s5m s6, ab0, 32992, .full, some stack, true, true, true, true,
        [some s6.v0, some s6.v1, some s6.v2, some s6.v3,
         some s6.v4, some s6.v5, some s6.v6, some s6.v7,
         some s6.v8, some s6.v9, some s6.v10, some s6.v11,
         some s6.v12, some s6.v13, some s6.v14, some s6.v15,
         some s6.v16, some s6.v17, some s6.v18, some s6.v19,
         some s6.v20, some s6.v21, none, none,
         some s6.v24, some s6.v25, some s6.v26, some s6.v27,
         none, none, some s5m.v30, some s5m.v31]) := by
  rfl

private def invTailChunk4 (ab0 x29Ptr : BitVec 64) (stack : List (BitVec 8)) (s5 s6 : Vec32) :=
  let buf : ExtBuf :=
    { base := ab0, len := 32992, dq := .full, initBs := some stack,
      chunk16 := some (fun k =>
        if hk : 1676 ≤ k ∧ k < 1708 then
          let idx : Fin 32 := ⟨k - 1676, by omega⟩
          some (if idx.val == 22 || idx.val == 23 || idx.val == 28 || idx.val == 29 || idx.val == 30 || idx.val == 31
                then s5.get idx else s6.get idx)
        else none) }
  (stepExtBlocksChain [291, 292, 293, 294] (invArgs291 x29Ptr s5 s6) [buf]).bind fun (nb, a, bs) =>
  match bs with
  | [sb0] =>
      let c := sb0.cache16
      some (nb, a, sb0.base, sb0.len, sb0.dq, sb0.initBs,
        disjointAll sb0.dirty 0 26816, disjointAll sb0.dirty 27328 5664,
        [lookupNat c 26816, lookupNat c 26832, lookupNat c 26848, lookupNat c 26864,
         lookupNat c 26880, lookupNat c 26896, lookupNat c 26912, lookupNat c 26928,
         lookupNat c 26944, lookupNat c 26960, lookupNat c 26976, lookupNat c 26992,
         lookupNat c 27008, none, none, none,
         lookupNat c 27072, lookupNat c 27088, lookupNat c 27104, lookupNat c 27120,
         lookupNat c 27136, lookupNat c 27152, lookupNat c 27168, lookupNat c 27184,
         lookupNat c 27200, lookupNat c 27216, lookupNat c 27232, lookupNat c 27248,
         none, none, none, none])
  | _ => none

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
private theorem invTailChunk4_eq (ab0 x29Ptr : BitVec 64) (stack : List (BitVec 8)) (s5 s6 : Vec32) :
    invTailChunk4 ab0 x29Ptr stack s5 s6 =
      let s6m := mixS6Lit s5 s6
      let s7 := hwStage7Lit s6m
      some (295, invArgs295 x29Ptr s6m s7, ab0, 32992, .full, some stack, true, true,
        [some s7.v0, some s7.v1, some s7.v2, some s7.v3,
         some s7.v4, some s7.v5, some s7.v6, some s7.v7,
         some s7.v8, some s7.v9, some s7.v10, some s7.v11,
         some s7.v12, none, none, none,
         some s7.v16, some s7.v17, some s7.v18, some s7.v19,
         some s7.v20, some s7.v21, some s7.v22, some s7.v23,
         some s7.v24, some s7.v25, some s7.v26, some s7.v27,
         none, none, none, none]) := by
  rfl

private def invTailChunk5 (ab0 x29Ptr : BitVec 64) (stack : List (BitVec 8)) (s6 s7 : Vec32) :=
  let buf : ExtBuf :=
    { base := ab0, len := 32992, dq := .full, initBs := some stack,
      chunk16 := some (fun k =>
        if hk : 1676 ≤ k ∧ k < 1708 then
          let idx : Fin 32 := ⟨k - 1676, by omega⟩
          if idx.val == 13 || idx.val == 14 || idx.val == 15 || idx.val == 28 || idx.val == 29 || idx.val == 30 || idx.val == 31
          then none else some (s7.get idx)
        else none) }
  (stepExtBlocksChain [295, 296, 297] (invArgs295 x29Ptr s6 s7) [buf]).bind fun (nb, a298, bs298) =>
  (stepExtOpsFast (fun _ => none) prepAllocaMap ((kyberBlk 298).ops.take 34) a298.reverse bs298).bind fun (e34, bs34) =>
  match bs34 with
  | [sb0] =>
      some (nb, Nat.ble 45 e34.length,
        [47, 46, 45].map (symEnvGet e34),
        symEnvGet e34 43, symEnvGet e34 44,
        sb0.base, sb0.len, sb0.dq, sb0.initBs,
        disjointAll sb0.dirty 0 26816, disjointAll sb0.dirty 27328 5664,
        List.ofFn (fun k : Fin 32 => lookupNat sb0.cache16 (26816 + 16 * k.val)))
  | _ => none

set_option maxRecDepth 2048 in
private theorem invTailChunk5_eq (ab0 x29Ptr : BitVec 64) (stack : List (BitVec 8)) (s6 s7 : Vec32) :
    invTailChunk5 ab0 x29Ptr stack s6 s7 =
      let s7m := mixS7Lit s6 s7
      let s8 := hwStage8Lit s7m
      some (298, true,
        [.ptr 0 30944, .ptr 0 26816, .val (.int .w64 512#64)],
        .val (.int .w64 x29Ptr), .ptr 0 30944,
        ab0, 32992, .full, some stack, true, true,
        List.ofFn (fun k : Fin 32 => some (s8.get k))) := by
  rfl

private def invTailPost298 (ab0 x29Ptr : BitVec 64) (pre : Fin 44 → Val) (tail : List Val) (stack : List (BitVec 8)) :=
  let buf : ExtBuf :=
    { base := ab0, len := 32992, dq := .full, initBs := some stack,
      chunk16 := some (fun k =>
        if k == 148 then some (dup8x16 20159#16)
        else if k == 153 then some (dup8x16 3329#16)
        else none) }
  let senv35 : List SymVal :=
    List.ofFn (fun i : Fin 44 => .val (pre i)) ++ [.val (.int .w64 x29Ptr), .ptr 0 30944] ++ tail.map .val
  (stepExtOpsFast (fun _ => none) prepAllocaMap ((kyberBlk 298).ops.drop 35) senv35 [buf]).bind fun (eEnd, bsEnd) =>
  match bsEnd with
  | [sb0] =>
      some ([10, 8, 6, 4, 68, 18, 22, 16, 23, 2, 0].map (symEnvGet eEnd),
        sb0.base, sb0.len, sb0.dq, sb0.initBs, sb0.dirty)
  | _ => none

private theorem invTailPost298_eq (ab0 x29Ptr : BitVec 64) (pre : Fin 44 → Val) (tail : List Val) (stack : List (BitVec 8)) :
    invTailPost298 ab0 x29Ptr pre tail stack =
      some (invArgs299 x29Ptr, ab0, 32992, .full, some stack, []) := by
  rfl

private theorem b298_ops_split :
    (kyberBlk 298).ops =
      (kyberBlk 298).ops.take 34 ++ [Op.call 4 1 [47, 46, 45]] ++ (kyberBlk 298).ops.drop 35 := rfl

private theorem b298_term_eq :
    (kyberBlk 298).term = .br 299 [10, 8, 6, 4, 68, 18, 22, 16, 23, 2, 0] := rfl

private theorem list_eq_ofFn_44_mid {bases : Nat → BitVec 64} (xs : List Val) (v44 v45 : Val)
    (hLen : 46 ≤ xs.length) (h44 : xs[44]? = some v44) (h45 : xs[45]? = some v45) :
    (List.ofFn (fun i : Fin 44 => SymVal.val (xs[i.val]'(by omega))) ++ [SymVal.val v44, SymVal.val v45] ++
      (xs.drop 46).map SymVal.val).map (SymVal.eval bases) = xs := by
  apply List.ext_getElem?
  intro idx
  rw [List.getElem?_map, List.append_assoc]
  by_cases h1 : idx < 44
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_ofFn]
    simp [h1, List.getElem?_eq_getElem (by omega : idx < xs.length), SymVal.eval]
  · rw [List.getElem?_append_right (by simp; omega), List.length_ofFn]
    by_cases h2 : idx = 44
    · subst h2; simp [h44, SymVal.eval]
    · by_cases h3 : idx = 45
      · subst h3; simp [h45, SymVal.eval]
      · have hge : 46 ≤ idx := by omega
        rw [List.getElem?_append_right (by simp; omega)]
        simp only [List.length_cons, List.length_nil]
        rw [List.getElem?_map, List.getElem?_drop]
        have hIdx : 46 + (idx - 44 - 2) = idx := by omega
        rw [hIdx]
        cases xs[idx]? <;> rfl

private theorem mixS4_self (s : Vec32) : mixS4 s (hwStage4 s) = hwStage4 s := rfl
private theorem mixS5_self (s : Vec32) : mixS5 s (hwStage5 s) = hwStage5 s := rfl
private theorem mixS6_self (s : Vec32) : mixS6 s (hwStage6 s) = hwStage6 s := rfl

private theorem lkpOfFn32 {α : Type} {f g : Fin 32 → α} (h : List.ofFn f = List.ofFn g) (k : Fin 32) :
    f k = g k := by
  have hk := congrArg (fun l => l[k.val]?) h
  rw [List.getElem?_ofFn, List.getElem?_ofFn] at hk
  simp only [k.isLt, ↓reduceDIte, Option.some.injEq] at hk
  exact hk

private theorem stepExtBlocksChain_bases {bases : Nat → BitVec 64}
    {bs : List BlockId} {nb : BlockId} {sargs nextArgs : List SymVal} {sbufs sbufs' : List ExtBuf}
    (hChain : stepExtBlocksChain bs sargs sbufs = some (nb, nextArgs, sbufs'))
    (hB : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i) :
    ∀ i sb, sbufs'[i]? = some sb → sb.base = bases i := by
  induction bs generalizing sargs sbufs with
  | nil => cases hChain
  | cons b tl ih =>
      cases tl with
      | nil => exact stepExtBlock_bases hB hChain
      | cons b1 tl' =>
          simp only [stepExtBlocksChain] at hChain
          cases hS : stepExtBlock (fun _ => none) prepAllocaMap b sargs sbufs with
          | none => rw [hS] at hChain; cases hChain
          | some p =>
              rcases p with ⟨nb0, a0, sb1⟩
              rw [hS, Option.bind_some] at hChain
              split at hChain
              · exact ih hChain (stepExtBlock_bases hB hS)
              · cases hChain

private theorem step_b274_to_b282
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {stack : List (BitVec 8)} {s2 : Vec32} {rs : RegEnv} {F : SepProp}
    (hLen : stack.length = 32992)
    (hPoly : ∀ k : Fin 32, (stack.drop (26816 + 16 * k.val)).take 16 = leBytes128 (s2.get k))
    (hCont : ∀ (stack1 : List (BitVec 8)) (s3 s4 : Vec32),
      s3 = hwStage3 s2 → s4 = hwStage4 s3 →
      stack1.length = 32992 →
      (stack1.drop 2384).take 16 = Val.encodeLE .w128 (.v128 s3.v27) →
      (stack1.drop 2400).take 16 = Val.encodeLE .w128 (.v128 s3.v26) →
      (stack1.drop 2416).take 16 = Val.encodeLE .w128 (.v128 s4.v16) →
      (stack1.drop 2432).take 16 = Val.encodeLE .w128 (.v128 s3.v31) →
      (stack1.drop 2464).take 16 = Val.encodeLE .w128 (.v128 s3.v14) →
      (∀ k : Fin 32, (stack1.drop (26816 + 16 * k.val)).take 16 =
        Val.encodeLE .w128 (.v128 (if k.val < 16 then s4.get k else s3.get k))) →
      (∀ lo n, (lo + n ≤ 2368 ∨ (2480 ≤ lo ∧ lo + n ≤ 26816) ∨ (27328 ≤ lo ∧ lo + n ≤ 32992)) →
        (stack1.drop lo).take n = (stack.drop lo).take n) →
      (ptsTo (ab 0) .full stack1 ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 282 ((invArgs282 (ab 0 + 33056#64) s3 s4).map (SymVal.eval fun _ => ab 0)) rs) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 274 [.int .w64 (ab 0 + 33056#64)] rs := by
  let bases0 : Nat → BitVec 64 := fun _ => ab 0
  have hAlloca0 : ∀ slot sv, prepAllocaMap slot = some sv → sv.eval bases0 = .int .w64 (ab slot) := fun slot sv hs => by
    unfold prepAllocaMap at hs; cases slot with | zero => cases hs; rfl | succ _ => cases hs
  let buf1 : ExtBuf :=
    { base := ab 0, len := 32992, dq := .full, initBs := some stack,
      chunk16 := some (fun k => if hk : 1676 ≤ k ∧ k < 1708 then some (s2.get ⟨k - 1676, by omega⟩) else none) }
  have hMatch1 : ExtBufsMatch [buf1] [.init (ab 0) .full stack] := by
    refine extBufsMatch_cons ?_ extBufsMatch_nil
    have hM := ExtBuf.Matches.init_stack (base := ab 0) (bs := stack) (ch := buf1.chunk16) (w32 := none)
      (by omega) ?_ (fun _ _ _ h => by cases h)
    · rwa [hLen] at hM
    · intro f k v hf hv _
      cases hf
      dsimp only at hv
      split at hv
      · rename_i hk
        have hv' := (Option.some.inj hv).symm; rw [hv']
        have hEq := hPoly ⟨k - 1676, by omega⟩
        rw [show 26816 + 16 * (k - 1676) = 16 * k by omega] at hEq
        exact hEq
      · cases hv
  have hC1 := invTailChunk1_eq (ab 0) (ab 0 + 33056#64) stack s2
  dsimp only [invTailChunk1] at hC1
  cases hCh1 : stepExtBlocksChain [274, 275, 276, 277, 278, 279, 280, 281] [.val (.int .w64 (ab 0 + 33056#64))] [buf1] with
  | none => rw [hCh1] at hC1; cases hC1
  | some p1 =>
      rcases p1 with ⟨nb1, a1, bs1⟩
      rw [hCh1, Option.bind_some] at hC1
      cases bs1 with
      | nil => cases hC1
      | cons sb1 r1 => cases r1 with
        | cons _ _ => cases hC1
        | nil =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hC1
            rcases hC1 with ⟨rfl, rfl, hSb1B, hSb1L, hSb1Dq, hSb1I, hD1a, hD1b, hD1c,
              hSp2384, hSp2400, hSp2416, hSp2432, hSp2464, hVecs1⟩
            have hReach1 : BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
                (fun out m' => out = .jump 282 ((invArgs282 (ab 0 + 33056#64) (hwStage3 s2) (hwStage4 (hwStage3 s2))).map (SymVal.eval bases0)) rs ∧
                  ExtBufsMatch [sb1] m')
                274 [.int .w64 (ab 0 + 33056#64)] rs [.init (ab 0) .full stack] arm64BufRawSem :=
              bufReaches_of_stepExtBlocksChain (bases := bases0) (by decide)
                (fun i sb hi => by cases i with | zero => simp [buf1] at hi; subst hi; rfl | succ _ => simp at hi)
                hAlloca0 hCh1 hMatch1 (fun m' hM' => BufReaches.done _ _ _ _ ⟨rfl, hM'⟩)
            refine Entails.trans (Q := interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack] ∗ F)
              (by simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]; sep_perm)
              (arm64WpPromotedBlock_of_bufReaches kyberEncV5_keptPlan_valid (bufReaches_keptAllocaPlan hReach1) ?_
                (fun _ _ _ h => by cases h.1))
            intro _ _ _ m1 ⟨hJ1, hM1⟩; cases hJ1
            rcases extBufsMatch_cons_elim hM1 with ⟨c1, mr1, rfl, hMc1, hMr1⟩
            have hNil1 := extBufsMatch_nil_elim hMr1; subst hNil1
            have hMc1Copy := hMc1
            rcases hMc1 with ⟨stack1, rfl, hLen1, _⟩
            rw [hSb1B, hSb1Dq]; rw [hSb1L] at hLen1
            simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]
            refine Entails.trans (by sep_perm) (hCont stack1 (hwStage3 s2) (hwStage4 (hwStage3 s2)) rfl rfl hLen1
              (hMc1Copy.chunk16_eq rfl hSp2384) (hMc1Copy.chunk16_eq rfl hSp2400)
              (hMc1Copy.chunk16_eq rfl hSp2416) (hMc1Copy.chunk16_eq rfl hSp2432)
              (hMc1Copy.chunk16_eq rfl hSp2464)
              (fun k => hMc1Copy.chunk16_eq rfl (lkpOfFn32 hVecs1 k))
              (fun lo n hR => by
                have hD : disjointAll sb1.dirty lo n = true := by
                  rcases hR with h1 | ⟨h2, h3⟩ | ⟨h2, h3⟩
                  · exact disjointAll_true_iff.mpr fun p hp => by have := disjointAll_true_iff.mp hD1a p hp; omega
                  · exact disjointAll_true_iff.mpr fun p hp => by have := disjointAll_true_iff.mp hD1b p hp; omega
                  · exact disjointAll_true_iff.mpr fun p hp => by have := disjointAll_true_iff.mp hD1c p hp; omega
                exact ExtBuf.Matches.slice_preserved hMc1Copy rfl hSb1I (by omega) (by omega) hD))

private theorem step_b282_to_b287
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {stack1 : List (BitVec 8)} {s3 s4 : Vec32} {rs : RegEnv} {F : SepProp}
    (hS4 : s4 = hwStage4 s3)
    (hLen1 : stack1.length = 32992)
    (h2384 : (stack1.drop 2384).take 16 = Val.encodeLE .w128 (.v128 s3.v27))
    (h2400 : (stack1.drop 2400).take 16 = Val.encodeLE .w128 (.v128 s3.v26))
    (h2416 : (stack1.drop 2416).take 16 = Val.encodeLE .w128 (.v128 s4.v16))
    (h2432 : (stack1.drop 2432).take 16 = Val.encodeLE .w128 (.v128 s3.v31))
    (h2464 : (stack1.drop 2464).take 16 = Val.encodeLE .w128 (.v128 s3.v14))
    (hVecs : ∀ k : Fin 32, (stack1.drop (26816 + 16 * k.val)).take 16 =
      Val.encodeLE .w128 (.v128 (if k.val < 16 then s4.get k else s3.get k)))
    (hCont : ∀ (stack2 : List (BitVec 8)) (s5 : Vec32),
      s5 = hwStage5 s4 →
      stack2.length = 32992 →
      (stack2.drop 2368).take 16 = Val.encodeLE .w128 (.v128 (dup8x16 20159#16)) →
      (stack2.drop 2448).take 16 = Val.encodeLE .w128 (.v128 (dup8x16 3329#16)) →
      (∀ k : Fin 32, (k.val == 26 || k.val == 27 || k.val == 30 || k.val == 31) = false →
        (stack2.drop (26816 + 16 * k.val)).take 16 = Val.encodeLE .w128 (.v128 (s5.get k))) →
      (∀ lo n, (lo + n ≤ 2368 ∨ (2480 ≤ lo ∧ lo + n ≤ 26816) ∨ (27328 ≤ lo ∧ lo + n ≤ 32992)) →
        (stack2.drop lo).take n = (stack1.drop lo).take n) →
      (ptsTo (ab 0) .full stack2 ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 287 ((invArgs287 (ab 0 + 33056#64) s4 s5).map (SymVal.eval fun _ => ab 0)) rs) :
    (ptsTo (ab 0) .full stack1 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 282 ((invArgs282 (ab 0 + 33056#64) s3 s4).map (SymVal.eval fun _ => ab 0)) rs := by
  let bases0 : Nat → BitVec 64 := fun _ => ab 0
  have hAlloca0 : ∀ slot sv, prepAllocaMap slot = some sv → sv.eval bases0 = .int .w64 (ab slot) := fun slot sv hs => by
    unfold prepAllocaMap at hs; cases slot with | zero => cases hs; rfl | succ _ => cases hs
  let buf2 : ExtBuf :=
    { base := ab 0, len := 32992, dq := .full, initBs := some stack1,
      chunk16 := some (fun k =>
        if k == 149 then some s3.v27
        else if k == 150 then some s3.v26
        else if k == 151 then some s4.v16
        else if k == 152 then some s3.v31
        else if k == 154 then some s3.v14
        else if hk : 1676 ≤ k ∧ k < 1708 then
          let idx : Fin 32 := ⟨k - 1676, by omega⟩
          some (if idx.val < 16 then s4.get idx else s3.get idx)
        else none) }
  have hMatch2 : ExtBufsMatch [buf2] [.init (ab 0) .full stack1] := by
    refine extBufsMatch_cons ?_ extBufsMatch_nil
    have hM := ExtBuf.Matches.init_stack (base := ab 0) (bs := stack1) (ch := buf2.chunk16) (w32 := none)
      (by omega) ?_ (fun _ _ _ h => by cases h)
    · rwa [hLen1] at hM
    · intro f k v hf hv _
      cases hf
      dsimp only at hv
      by_cases h149 : k = 149
      · subst h149; simp at hv; subst hv; exact h2384
      · by_cases h150 : k = 150
        · subst h150; simp at hv; subst hv; exact h2400
        · by_cases h151 : k = 151
          · subst h151; simp at hv; subst hv; exact h2416
          · by_cases h152 : k = 152
            · subst h152; simp at hv; subst hv; exact h2432
            · by_cases h154 : k = 154
              · subst h154; simp at hv; subst hv; exact h2464
              · simp only [beq_iff_eq, h149, h150, h151, h152, h154, ↓reduceIte] at hv
                split at hv
                · rename_i hk
                  have hv' := (Option.some.inj hv).symm; rw [hv']
                  have hEq := hVecs ⟨k - 1676, by omega⟩
                  rw [show 26816 + 16 * (k - 1676) = 16 * k by omega] at hEq
                  exact hEq
                · cases hv
  have hC2 := invTailChunk2_eq (ab 0) (ab 0 + 33056#64) stack1 s3 s4
  dsimp only [invTailChunk2] at hC2
  cases hCh2 : stepExtBlocksChain [282, 283, 284, 285, 286] (invArgs282 (ab 0 + 33056#64) s3 s4) [buf2] with
  | none => rw [hCh2] at hC2; cases hC2
  | some p2 =>
      rcases p2 with ⟨nb2, a2, bs2⟩
      rw [hCh2, Option.bind_some] at hC2
      cases bs2 with
      | nil => cases hC2
      | cons sb2 r2 => cases r2 with
        | cons _ _ => cases hC2
        | nil =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hC2
            rcases hC2 with ⟨rfl, hA2, hSb2B, hSb2L, hSb2Dq, hSb2I, hD2a, hD2b, hD2c, hSp2368, hSp2448, hVecs2⟩
            have hMix4 : mixS4 s3 s4 = s4 := by rw [hS4]; exact mixS4_self s3
            rw [hMix4] at hA2 hVecs2
            subst hA2
            have hReach2 : BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
                (fun out m' => out = .jump 287 ((invArgs287 (ab 0 + 33056#64) s4 (hwStage5 s4)).map (SymVal.eval bases0)) rs ∧
                  ExtBufsMatch [sb2] m')
                282 ((invArgs282 (ab 0 + 33056#64) s3 s4).map (SymVal.eval bases0)) rs
                [.init (ab 0) .full stack1] arm64BufRawSem :=
              bufReaches_of_stepExtBlocksChain (bases := bases0) (by decide)
                (fun i sb hi => by cases i with | zero => simp [buf2] at hi; subst hi; rfl | succ _ => simp at hi)
                hAlloca0 hCh2 hMatch2 (fun m' hM' => BufReaches.done _ _ _ _ ⟨rfl, hM'⟩)
            refine Entails.trans (Q := interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack1] ∗ F)
              (by simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]; sep_perm)
              (arm64WpPromotedBlock_of_bufReaches kyberEncV5_keptPlan_valid (bufReaches_keptAllocaPlan hReach2) ?_
                (fun _ _ _ h => by cases h.1))
            intro _ _ _ m2 ⟨hJ2, hM2⟩; cases hJ2
            rcases extBufsMatch_cons_elim hM2 with ⟨c2, mr2, rfl, hMc2, hMr2⟩
            have hNil2 := extBufsMatch_nil_elim hMr2; subst hNil2
            have hMc2Copy := hMc2
            rcases hMc2 with ⟨stack2, rfl, hLen2, _⟩
            rw [hSb2B, hSb2Dq]; rw [hSb2L] at hLen2
            simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]
            refine Entails.trans (by sep_perm) (hCont stack2 (hwStage5 s4) rfl hLen2
              (hMc2Copy.chunk16_eq rfl hSp2368) (hMc2Copy.chunk16_eq rfl hSp2448)
              (fun k hk => by
                have hLk := lkpOfFn32 hVecs2 k
                simp only [hk, Bool.false_eq_true, ↓reduceIte] at hLk
                exact hMc2Copy.chunk16_eq rfl hLk)
              (fun lo n hR => by
                have hD : disjointAll sb2.dirty lo n = true := by
                  rcases hR with h1 | ⟨h2, h3⟩ | ⟨h2, h3⟩
                  · exact disjointAll_true_iff.mpr fun p hp => by have := disjointAll_true_iff.mp hD2a p hp; omega
                  · exact disjointAll_true_iff.mpr fun p hp => by have := disjointAll_true_iff.mp hD2b p hp; omega
                  · exact disjointAll_true_iff.mpr fun p hp => by have := disjointAll_true_iff.mp hD2c p hp; omega
                exact ExtBuf.Matches.slice_preserved hMc2Copy rfl hSb2I (by omega) (by omega) hD))

private theorem step_b287_to_b291
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {stack2 : List (BitVec 8)} {s4 s5 : Vec32} {rs : RegEnv} {F : SepProp}
    (hS5 : s5 = hwStage5 s4)
    (hLen2 : stack2.length = 32992)
    (hS5_2 : ∀ k : Fin 32, (k.val == 26 || k.val == 27 || k.val == 30 || k.val == 31) = false →
      (stack2.drop (26816 + 16 * k.val)).take 16 = Val.encodeLE .w128 (.v128 (s5.get k)))
    (hCont : ∀ (stack3 : List (BitVec 8)) (s6 : Vec32),
      s6 = hwStage6 s5 →
      stack3.length = 32992 →
      (∀ k : Fin 32, (stack3.drop (26816 + 16 * k.val)).take 16 =
        Val.encodeLE .w128 (.v128 (if k.val == 22 || k.val == 23 || k.val == 28 || k.val == 29 || k.val == 30 || k.val == 31
          then s5.get k else s6.get k))) →
      (∀ lo n, (lo + n ≤ 26816 ∨ (27328 ≤ lo ∧ lo + n ≤ 32992)) →
        (stack3.drop lo).take n = (stack2.drop lo).take n) →
      (ptsTo (ab 0) .full stack3 ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 291 ((invArgs291 (ab 0 + 33056#64) s5 s6).map (SymVal.eval fun _ => ab 0)) rs) :
    (ptsTo (ab 0) .full stack2 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 287 ((invArgs287 (ab 0 + 33056#64) s4 s5).map (SymVal.eval fun _ => ab 0)) rs := by
  let bases0 : Nat → BitVec 64 := fun _ => ab 0
  have hAlloca0 : ∀ slot sv, prepAllocaMap slot = some sv → sv.eval bases0 = .int .w64 (ab slot) := fun slot sv hs => by
    unfold prepAllocaMap at hs; cases slot with | zero => cases hs; rfl | succ _ => cases hs
  let buf3 : ExtBuf :=
    { base := ab 0, len := 32992, dq := .full, initBs := some stack2,
      chunk16 := some (fun k =>
        if hk : 1676 ≤ k ∧ k < 1708 then
          let idx : Fin 32 := ⟨k - 1676, by omega⟩
          if idx.val == 26 || idx.val == 27 || idx.val == 30 || idx.val == 31 then none
          else some (s5.get idx)
        else none) }
  have hMatch3 : ExtBufsMatch [buf3] [.init (ab 0) .full stack2] := by
    refine extBufsMatch_cons ?_ extBufsMatch_nil
    have hM := ExtBuf.Matches.init_stack (base := ab 0) (bs := stack2) (ch := buf3.chunk16) (w32 := none)
      (by omega) ?_ (fun _ _ _ h => by cases h)
    · rwa [hLen2] at hM
    · intro f k v hf hv _
      cases hf
      dsimp only at hv
      split at hv
      · rename_i hk
        cases hSkip : ((k - 1676) == 26 || (k - 1676) == 27 || (k - 1676) == 30 || (k - 1676) == 31) with
        | true => simp [hSkip] at hv
        | false =>
            simp only [hSkip, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hv
            rw [← hv]
            have hEq := hS5_2 ⟨k - 1676, by omega⟩ hSkip
            rw [show 26816 + 16 * (k - 1676) = 16 * k by omega] at hEq
            exact hEq
      · cases hv
  have hC3 := invTailChunk3_eq (ab 0) (ab 0 + 33056#64) stack2 s4 s5
  dsimp only [invTailChunk3] at hC3
  cases hCh3 : stepExtBlocksChain [287, 288, 289, 290] (invArgs287 (ab 0 + 33056#64) s4 s5) [buf3] with
  | none => rw [hCh3] at hC3; cases hC3
  | some p3 =>
      rcases p3 with ⟨nb3, a3, bs3⟩
      rw [hCh3, Option.bind_some] at hC3
      cases bs3 with
      | nil => cases hC3
      | cons sb3 r3 => cases r3 with
        | cons _ _ => cases hC3
        | nil =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hC3
            rcases hC3 with ⟨rfl, hA3, hSb3B, hSb3L, hSb3Dq, hSb3I, hD3a, hD3b, hD3c, hD3d, hVecs3⟩
            have hMix5 : mixS5Lit s4 s5 = s5 := by rw [mixS5Lit_eq, hS5]; exact mixS5_self s4
            rw [hMix5, hwStage6Lit_eq] at hA3 hVecs3
            subst hA3
            have hReach3 : BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
                (fun out m' => out = .jump 291 ((invArgs291 (ab 0 + 33056#64) s5 (hwStage6 s5)).map (SymVal.eval bases0)) rs ∧
                  ExtBufsMatch [sb3] m')
                287 ((invArgs287 (ab 0 + 33056#64) s4 s5).map (SymVal.eval bases0)) rs
                [.init (ab 0) .full stack2] arm64BufRawSem :=
              bufReaches_of_stepExtBlocksChain (bases := bases0) (by decide)
                (fun i sb hi => by cases i with | zero => simp [buf3] at hi; subst hi; rfl | succ _ => simp at hi)
                hAlloca0 hCh3 hMatch3 (fun m' hM' => BufReaches.done _ _ _ _ ⟨rfl, hM'⟩)
            refine Entails.trans (Q := interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack2] ∗ F)
              (by simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]; sep_perm)
              (arm64WpPromotedBlock_of_bufReaches kyberEncV5_keptPlan_valid (bufReaches_keptAllocaPlan hReach3) ?_
                (fun _ _ _ h => by cases h.1))
            intro _ _ _ m3 ⟨hJ3, hM3⟩; cases hJ3
            rcases extBufsMatch_cons_elim hM3 with ⟨c3, mr3, rfl, hMc3, hMr3⟩
            have hNil3 := extBufsMatch_nil_elim hMr3; subst hNil3
            have hMc3Copy := hMc3
            rcases hMc3 with ⟨stack3, rfl, hLen3, _⟩
            rw [hSb3B, hSb3Dq]; rw [hSb3L] at hLen3
            simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]
            refine Entails.trans (by sep_perm) (hCont stack3 (hwStage6 s5) rfl hLen3 ?_ ?_)
            · intro idx
              by_cases h2223 : idx.val = 22 ∨ idx.val = 23
              · have hD : disjointAll sb3.dirty (26816 + 16 * idx.val) 16 = true :=
                  disjointAll_true_iff.mpr fun p hp => by
                    have := disjointAll_true_iff.mp hD3c p hp; rcases h2223 with h | h <;> omega
                rw [ExtBuf.Matches.slice_preserved hMc3Copy rfl hSb3I (by omega) (by omega) hD]
                have hCond : (idx.val == 22 || idx.val == 23 || idx.val == 28 || idx.val == 29 || idx.val == 30 || idx.val == 31) = true := by
                  rcases h2223 with h | h <;> simp [h]
                simp only [hCond, ↓reduceIte]
                exact hS5_2 idx (by rcases h2223 with h | h <;> simp [h])
              · by_cases h2829 : idx.val = 28 ∨ idx.val = 29
                · have hD : disjointAll sb3.dirty (26816 + 16 * idx.val) 16 = true :=
                    disjointAll_true_iff.mpr fun p hp => by
                      have := disjointAll_true_iff.mp hD3d p hp; rcases h2829 with h | h <;> omega
                  rw [ExtBuf.Matches.slice_preserved hMc3Copy rfl hSb3I (by omega) (by omega) hD]
                  have hCond : (idx.val == 22 || idx.val == 23 || idx.val == 28 || idx.val == 29 || idx.val == 30 || idx.val == 31) = true := by
                    rcases h2829 with h | h <;> simp [h]
                  simp only [hCond, ↓reduceIte]
                  exact hS5_2 idx (by rcases h2829 with h | h <;> simp [h])
                · have hLk : (if idx.val == 22 || idx.val == 23 || idx.val == 28 || idx.val == 29 then none
                      else lookupNat sb3.cache16 (26816 + 16 * idx.val)) =
                      (if idx.val == 22 || idx.val == 23 || idx.val == 28 || idx.val == 29 then none
                      else if idx.val == 30 || idx.val == 31 then some (s5.get idx)
                      else some ((hwStage6 s5).get idx)) := by
                    have hAt := congrArg (fun l => l[idx.val]?) hVecs3
                    fin_cases idx <;> exact Option.some.inj hAt
                  by_cases h3031 : idx.val = 30 ∨ idx.val = 31
                  · rcases h3031 with h30 | h31
                    · simp [h30] at hLk ⊢; exact hMc3Copy.chunk16_eq rfl hLk
                    · simp [h31] at hLk ⊢; exact hMc3Copy.chunk16_eq rfl hLk
                  · have hNe : (idx.val == 22) = false ∧ (idx.val == 23) = false ∧
                        (idx.val == 28) = false ∧ (idx.val == 29) = false ∧
                        (idx.val == 30) = false ∧ (idx.val == 31) = false := by
                      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> omega
                    simp only [hNe.1, hNe.2.1, hNe.2.2.1, hNe.2.2.2.1, hNe.2.2.2.2.1, hNe.2.2.2.2.2,
                      Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hLk ⊢
                    exact hMc3Copy.chunk16_eq rfl hLk
            · intro lo n hR
              have hD : disjointAll sb3.dirty lo n = true := by
                rcases hR with h1 | ⟨h2, h3⟩
                · exact disjointAll_true_iff.mpr fun p hp => by have := disjointAll_true_iff.mp hD3a p hp; omega
                · exact disjointAll_true_iff.mpr fun p hp => by have := disjointAll_true_iff.mp hD3b p hp; omega
              exact ExtBuf.Matches.slice_preserved hMc3Copy rfl hSb3I (by omega) (by omega) hD

private theorem step_b291_to_b295
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {stack3 : List (BitVec 8)} {s5 s6 : Vec32} {rs : RegEnv} {F : SepProp}
    (hS6 : s6 = hwStage6 s5)
    (hLen3 : stack3.length = 32992)
    (hVecs3 : ∀ k : Fin 32, (stack3.drop (26816 + 16 * k.val)).take 16 =
      Val.encodeLE .w128 (.v128 (if k.val == 22 || k.val == 23 || k.val == 28 || k.val == 29 || k.val == 30 || k.val == 31
        then s5.get k else s6.get k)))
    (hCont : ∀ (stack4 : List (BitVec 8)) (s7 : Vec32),
      s7 = hwStage7 s6 →
      stack4.length = 32992 →
      (∀ k : Fin 32, (k.val == 13 || k.val == 14 || k.val == 15 || k.val == 28 || k.val == 29 || k.val == 30 || k.val == 31) = false →
        (stack4.drop (26816 + 16 * k.val)).take 16 = Val.encodeLE .w128 (.v128 (s7.get k))) →
      (∀ lo n, (lo + n ≤ 26816 ∨ (27328 ≤ lo ∧ lo + n ≤ 32992)) →
        (stack4.drop lo).take n = (stack3.drop lo).take n) →
      (ptsTo (ab 0) .full stack4 ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 295 ((invArgs295 (ab 0 + 33056#64) s6 s7).map (SymVal.eval fun _ => ab 0)) rs) :
    (ptsTo (ab 0) .full stack3 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 291 ((invArgs291 (ab 0 + 33056#64) s5 s6).map (SymVal.eval fun _ => ab 0)) rs := by
  let bases0 : Nat → BitVec 64 := fun _ => ab 0
  have hAlloca0 : ∀ slot sv, prepAllocaMap slot = some sv → sv.eval bases0 = .int .w64 (ab slot) := fun slot sv hs => by
    unfold prepAllocaMap at hs; cases slot with | zero => cases hs; rfl | succ _ => cases hs
  let buf4 : ExtBuf :=
    { base := ab 0, len := 32992, dq := .full, initBs := some stack3,
      chunk16 := some (fun k =>
        if hk : 1676 ≤ k ∧ k < 1708 then
          let idx : Fin 32 := ⟨k - 1676, by omega⟩
          some (if idx.val == 22 || idx.val == 23 || idx.val == 28 || idx.val == 29 || idx.val == 30 || idx.val == 31
                then s5.get idx else s6.get idx)
        else none) }
  have hMatch4 : ExtBufsMatch [buf4] [.init (ab 0) .full stack3] := by
    refine extBufsMatch_cons ?_ extBufsMatch_nil
    have hM := ExtBuf.Matches.init_stack (base := ab 0) (bs := stack3) (ch := buf4.chunk16) (w32 := none)
      (by omega) ?_ (fun _ _ _ h => by cases h)
    · rwa [hLen3] at hM
    · intro f k v hf hv _
      cases hf
      dsimp only at hv
      split at hv
      · rename_i hk
        have hv' := (Option.some.inj hv).symm; rw [hv']
        have hEq := hVecs3 ⟨k - 1676, by omega⟩
        rw [show 26816 + 16 * (k - 1676) = 16 * k by omega] at hEq
        exact hEq
      · cases hv
  have hC4 := invTailChunk4_eq (ab 0) (ab 0 + 33056#64) stack3 s5 s6
  dsimp only [invTailChunk4] at hC4
  cases hCh4 : stepExtBlocksChain [291, 292, 293, 294] (invArgs291 (ab 0 + 33056#64) s5 s6) [buf4] with
  | none => rw [hCh4] at hC4; cases hC4
  | some p4 =>
      rcases p4 with ⟨nb4, a4, bs4⟩
      rw [hCh4, Option.bind_some] at hC4
      cases bs4 with
      | nil => cases hC4
      | cons sb4 r4 => cases r4 with
        | cons _ _ => cases hC4
        | nil =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hC4
            rcases hC4 with ⟨rfl, hA4, hSb4B, hSb4L, hSb4Dq, hSb4I, hD4a, hD4b, hVecs4⟩
            have hMix6 : mixS6Lit s5 s6 = s6 := by rw [mixS6Lit_eq, hS6]; exact mixS6_self s5
            rw [hMix6, hwStage7Lit_eq] at hA4 hVecs4
            subst hA4
            have hReach4 : BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
                (fun out m' => out = .jump 295 ((invArgs295 (ab 0 + 33056#64) s6 (hwStage7 s6)).map (SymVal.eval bases0)) rs ∧
                  ExtBufsMatch [sb4] m')
                291 ((invArgs291 (ab 0 + 33056#64) s5 s6).map (SymVal.eval bases0)) rs
                [.init (ab 0) .full stack3] arm64BufRawSem :=
              bufReaches_of_stepExtBlocksChain (bases := bases0) (by decide)
                (fun i sb hi => by cases i with | zero => simp [buf4] at hi; subst hi; rfl | succ _ => simp at hi)
                hAlloca0 hCh4 hMatch4 (fun m' hM' => BufReaches.done _ _ _ _ ⟨rfl, hM'⟩)
            refine Entails.trans (Q := interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack3] ∗ F)
              (by simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]; sep_perm)
              (arm64WpPromotedBlock_of_bufReaches kyberEncV5_keptPlan_valid (bufReaches_keptAllocaPlan hReach4) ?_
                (fun _ _ _ h => by cases h.1))
            intro _ _ _ m4 ⟨hJ4, hM4⟩; cases hJ4
            rcases extBufsMatch_cons_elim hM4 with ⟨c4, mr4, rfl, hMc4, hMr4⟩
            have hNil4 := extBufsMatch_nil_elim hMr4; subst hNil4
            have hMc4Copy := hMc4
            rcases hMc4 with ⟨stack4, rfl, hLen4, _⟩
            rw [hSb4B, hSb4Dq]; rw [hSb4L] at hLen4
            simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]
            refine Entails.trans (by sep_perm) (hCont stack4 (hwStage7 s6) rfl hLen4
              (fun k hk => by
                have hLk : (if k.val == 13 || k.val == 14 || k.val == 15 || k.val == 28 || k.val == 29 || k.val == 30 || k.val == 31
                    then none else lookupNat sb4.cache16 (26816 + 16 * k.val)) =
                    (if k.val == 13 || k.val == 14 || k.val == 15 || k.val == 28 || k.val == 29 || k.val == 30 || k.val == 31
                    then none else some ((hwStage7 s6).get k)) := by
                  have hAt := congrArg (fun l => l[k.val]?) hVecs4
                  fin_cases k <;> exact Option.some.inj hAt
                simp only [hk, Bool.false_eq_true, ↓reduceIte] at hLk
                exact hMc4Copy.chunk16_eq rfl hLk)
              (fun lo n hR => by
                have hD : disjointAll sb4.dirty lo n = true := by
                  rcases hR with h1 | ⟨h2, h3⟩
                  · exact disjointAll_true_iff.mpr fun p hp => by have := disjointAll_true_iff.mp hD4a p hp; omega
                  · exact disjointAll_true_iff.mpr fun p hp => by have := disjointAll_true_iff.mp hD4b p hp; omega
                exact ExtBuf.Matches.slice_preserved hMc4Copy rfl hSb4I (by omega) (by omega) hD))

private theorem step_b295_to_b299
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {stack4 : List (BitVec 8)} {s6 s7 : Vec32} {rs : RegEnv} {F : SepProp}
    (hCalls : KyberEncReencVCallsOk envCtx)
    (hAb : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hS7 : s7 = hwStage7 s6)
    (hLen4 : stack4.length = 32992)
    (h2368 : (stack4.drop 2368).take 16 = Val.encodeLE .w128 (.v128 (dup8x16 20159#16)))
    (h2448 : (stack4.drop 2448).take 16 = Val.encodeLE .w128 (.v128 (dup8x16 3329#16)))
    (hVecs4 : ∀ k : Fin 32, (k.val == 13 || k.val == 14 || k.val == 15 || k.val == 28 || k.val == 29 || k.val == 30 || k.val == 31) = false →
      (stack4.drop (26816 + 16 * k.val)).take 16 = Val.encodeLE .w128 (.v128 (s7.get k)))
    (hCont : ∀ (stackF : List (BitVec 8)),
      stackF.length = 32992 →
      (∀ k : Fin 32, (stackF.drop (30944 + 16 * k.val)).take 16 = leBytes128 ((hwStage8Barrett s7).get k)) →
      (∀ lo n, (lo + n ≤ 26816 ∨ (27328 ≤ lo ∧ lo + n ≤ 30944) ∨ (31456 ≤ lo ∧ lo + n ≤ 32992)) →
        (stackF.drop lo).take n = (stack4.drop lo).take n) →
      (ptsTo (ab 0) .full stackF ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 299 ((invArgs299 (ab 0 + 33056#64)).map (SymVal.eval fun _ => ab 0)) rs) :
    (ptsTo (ab 0) .full stack4 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 295 ((invArgs295 (ab 0 + 33056#64) s6 s7).map (SymVal.eval fun _ => ab 0)) rs := by
  let bases0 : Nat → BitVec 64 := fun _ => ab 0
  have hAlloca0 : ∀ slot sv, prepAllocaMap slot = some sv → sv.eval bases0 = .int .w64 (ab slot) := fun slot sv hs => by
    unfold prepAllocaMap at hs; cases slot with | zero => cases hs; rfl | succ _ => cases hs
  let buf5 : ExtBuf :=
    { base := ab 0, len := 32992, dq := .full, initBs := some stack4,
      chunk16 := some (fun k =>
        if hk : 1676 ≤ k ∧ k < 1708 then
          let idx : Fin 32 := ⟨k - 1676, by omega⟩
          if idx.val == 13 || idx.val == 14 || idx.val == 15 || idx.val == 28 || idx.val == 29 || idx.val == 30 || idx.val == 31
          then none else some (s7.get idx)
        else none) }
  have hMatch5 : ExtBufsMatch [buf5] [.init (ab 0) .full stack4] := by
    refine extBufsMatch_cons ?_ extBufsMatch_nil
    have hM := ExtBuf.Matches.init_stack (base := ab 0) (bs := stack4) (ch := buf5.chunk16) (w32 := none)
      (by omega) ?_ (fun _ _ _ h => by cases h)
    · rwa [hLen4] at hM
    · intro f k v hf hv _
      cases hf
      dsimp only at hv
      split at hv
      · rename_i hk
        let idx : Fin 32 := ⟨k - 1676, by omega⟩
        cases hSkip : (idx.val == 13 || idx.val == 14 || idx.val == 15 || idx.val == 28 || idx.val == 29 || idx.val == 30 || idx.val == 31) with
        | true => simp [idx, hSkip] at hv
        | false =>
            simp only [idx, hSkip, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hv
            rw [← hv]
            have hEq := hVecs4 idx hSkip
            rw [show 26816 + 16 * (k - 1676) = 16 * k by omega] at hEq
            exact hEq
      · cases hv
  have hC5 := invTailChunk5_eq (ab 0) (ab 0 + 33056#64) stack4 s6 s7
  dsimp only [invTailChunk5] at hC5
  cases hCh5 : stepExtBlocksChain [295, 296, 297] (invArgs295 (ab 0 + 33056#64) s6 s7) [buf5] with
  | none => rw [hCh5] at hC5; cases hC5
  | some p5 =>
      rcases p5 with ⟨nb5, a298, bs298⟩
      rw [hCh5, Option.bind_some] at hC5
      cases hRun298 : stepExtOpsFast (fun _ => none) prepAllocaMap ((kyberBlk 298).ops.take 34) a298.reverse bs298 with
      | none => rw [hRun298] at hC5; cases hC5
      | some p298 =>
          rcases p298 with ⟨e34, bs34⟩
          rw [hRun298, Option.bind_some] at hC5
          cases bs34 with
          | nil => cases hC5
          | cons sb5 r5 => cases r5 with
            | cons _ _ => cases hC5
            | nil =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hC5
                rcases hC5 with ⟨rfl, hE34LenB, hCallArgs, hE43, hE44, hSb5B, hSb5L, hSb5Dq, hSb5I, hD5a, hD5b, hVecs5⟩
                have hMix7 : mixS7Lit s6 s7 = s7 := by rw [hS7]; exact mixS7Lit_self s6
                rw [hMix7, hwStage8Lit_eq] at hVecs5
                have hE34Len : 45 ≤ e34.length := Nat.le_of_ble_eq_true hE34LenB
                have hBases5 : ∀ i sb, [buf5][i]? = some sb → sb.base = bases0 i := fun i sb hi => by
                  cases i with | zero => simp [buf5] at hi; subst hi; rfl | succ _ => simp at hi
                have hReach5 : BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
                    (fun out m' => out = .jump 298 (a298.map (SymVal.eval bases0)) rs ∧ ExtBufsMatch bs298 m')
                    295 ((invArgs295 (ab 0 + 33056#64) s6 s7).map (SymVal.eval bases0)) rs
                    [.init (ab 0) .full stack4] arm64BufRawSem :=
                  bufReaches_of_stepExtBlocksChain (bases := bases0) (by decide)
                    hBases5 hAlloca0 hCh5 hMatch5 (fun m' hM' => BufReaches.done _ _ _ _ ⟨rfl, hM'⟩)
                refine Entails.trans (Q := interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack4] ∗ F)
                  (by simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]; sep_perm)
                  (arm64WpPromotedBlock_of_bufReaches kyberEncV5_keptPlan_valid (bufReaches_keptAllocaPlan hReach5) ?_
                    (fun _ _ _ h => by cases h.1))
                intro _ _ _ m298 ⟨hJ5, hM298⟩; cases hJ5
                have hBases298 := stepExtBlocksChain_bases hCh5 hBases5
                refine Entails.trans ?_ (wpPromotedBlock_step_blk_eq arm64V4Arch envCtx cfg ab (fun o _ => onExit o)
                  (arm64WpSyscall_frame_l .erased cfg _) mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
                  kyberEncV5_keptPlan_valid post tailPost 298 (blk := kyberBlk 298)
                  (kyberBlk_lookup (by decide))
                  (promoteBlock_ops_empty (keptAllocaPlan 32992) 298 (kyberBlk 298) rfl rfl) _ rs)
                rw [b298_ops_split, List.append_assoc, List.map_append, ← List.map_reverse]
                refine arm64WpFuncM_of_stepExtOpsFast hBases298 (fun _ _ h => by cases h) hAlloca0
                  hRun298 hM298 fun m5 hM5 => ?_
                rcases extBufsMatch_cons_elim hM5 with ⟨c5, mr5, rfl, hMc5, hMr5⟩
                have hNil5 := extBufsMatch_nil_elim hMr5; subst hNil5
                have hMc5Copy := hMc5
                rcases hMc5 with ⟨stack5, rfl, hLen5, _⟩
                rw [hSb5B, hSb5Dq]; rw [hSb5L] at hLen5
                have hPres5_4 : ∀ lo n, (lo + n ≤ 26816 ∨ (27328 ≤ lo ∧ lo + n ≤ 32992)) →
                    (stack5.drop lo).take n = (stack4.drop lo).take n := fun lo n hR => by
                  have hD : disjointAll sb5.dirty lo n = true := by
                    rcases hR with h1 | ⟨h2, h3⟩
                    · exact disjointAll_true_iff.mpr fun p hp => by have := disjointAll_true_iff.mp hD5a p hp; omega
                    · exact disjointAll_true_iff.mpr fun p hp => by have := disjointAll_true_iff.mp hD5b p hp; omega
                  exact ExtBuf.Matches.slice_preserved hMc5Copy rfl hSb5I (by omega) (by omega) hD
                have h2368_5 : (stack5.drop 2368).take 16 = Val.encodeLE .w128 (.v128 (dup8x16 20159#16)) := by
                  rw [hPres5_4 2368 16 (by omega)]; exact h2368
                have h2448_5 : (stack5.drop 2448).take 16 = Val.encodeLE .w128 (.v128 (dup8x16 3329#16)) := by
                  rw [hPres5_4 2448 16 (by omega)]; exact h2448
                have hS8_5 : ∀ k : Fin 32, (stack5.drop (26816 + 16 * k.val)).take 16 = leBytes128 ((hwStage8Barrett s7).get k) := fun k =>
                  hMc5Copy.chunk16_eq rfl (lkpOfFn32 hVecs5 k)
                rw [List.cons_append, List.nil_append, List.map_cons]
                dsimp only [evalPromotedOps]
                have hCallEval : envGetList (e34.map (SymVal.eval bases0)) [47, 46, 45] =
                    [.int .w64 (ab 0 + 30944#64), .int .w64 (ab 0 + 26816#64), .int .w64 512#64] := by
                  rw [envGetList_map_ext, hCallArgs]; simp [SymVal.eval, bases0]
                rw [hCallEval]
                let src5 := (stack5.drop 26816).take 512
                let dst5 := (stack5.drop 30944).take 512
                have hSrc5Len : src5.length = 512 := by simp [src5, hLen5]
                have hDst5Len : dst5.length = 512 := by simp [dst5, hLen5]
                have hSp5 := ptsTo_split_disjoint2 (ab 0) stack5 26816 512 30944 512 (by omega) (by omega) (by omega)
                let callF :=
                  ptsTo (ab 0) .full (stack5.take 26816) ∗
                  ptsTo (ab 0 + BitVec.ofNat 64 (26816 + 512)) .full ((stack5.drop (26816 + 512)).take (30944 - (26816 + 512))) ∗
                  ptsTo (ab 0 + BitVec.ofNat 64 (30944 + 512)) .full (stack5.drop (30944 + 512)) ∗ F
                refine arm64WpFuncM_call (memcpyFullV4Spec 1 .full dst5 src5)
                  (hCalls.memcpy_full_ok dst5 src5) (F := callF) ?_ ?_
                · simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init,
                    memcpyFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
                  have h512 : (512#64).toNat = 512 := rfl
                  rw [h512, hSp5]; dsimp only [callF, src5, dst5]
                  refine Entails.trans (sep_pure_intro
                    (φ := dst5.length = 512 ∧ src5.length = 512 ∧
                      (ab 0 + 30944#64).toNat + 512 ≤ 2 ^ 64 ∧ (ab 0 + 26816#64).toNat + 512 ≤ 2 ^ 64)
                    ⟨hDst5Len, hSrc5Len,
                     add_toNat_le_of_base_le hAb (by omega) (by omega),
                     add_toNat_le_of_base_le hAb (by omega) (by omega)⟩
                    (Entails.refl _)) (by sep_perm)
                · intro rvs
                  simp only [memcpyFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
                  refine Entails.trans (Q := ⌜rvs = [.int .w64 (ab 0 + 30944#64)]⌝ ∗
                      ((ptsTo (ab 0 + 30944#64) .full src5 ∗ ptsTo (ab 0 + 26816#64) .full src5) ∗ callF))
                    (by sep_perm) (pure_sepConj_elim_left fun hRvs => ?_)
                  subst hRvs
                  let stackF := updateSlice stack5 30944 src5
                  have hLenF : stackF.length = 32992 := by rw [updateSlice_length (by omega), hLen5]
                  have hMergeF : (ptsTo (ab 0) .full (stack5.take 26816) ∗
                      ptsTo (ab 0 + 26816#64) .full src5 ∗
                      ptsTo (ab 0 + BitVec.ofNat 64 (26816 + 512)) .full ((stack5.drop (26816 + 512)).take (30944 - (26816 + 512))) ∗
                      ptsTo (ab 0 + 30944#64) .full src5 ∗
                      ptsTo (ab 0 + BitVec.ofNat 64 (30944 + 512)) .full (stack5.drop (30944 + 512))) =
                      ptsTo (ab 0) .full stackF := by
                    have hM := ptsTo_merge_disjoint2 (ab 0) stack5 src5 src5 26816 30944 (by omega) (by omega) (by omega)
                    simp only [hSrc5Len] at hM
                    have hUpdId : updateSlice (updateSlice stack5 26816 src5) 30944 src5 = stackF := by
                      congr 1
                      dsimp only [updateSlice]
                      rw [hSrc5Len]; dsimp only [src5]
                      rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
                    rw [hUpdId] at hM; exact hM
                  let e35 := Val.int .w64 (ab 0 + 30944#64) :: e34.map (SymVal.eval bases0)
                  have hE35Len : 46 ≤ e35.length := by simp [e35]; omega
                  have hE35_44 : e35[44]? = some (.int .w64 (ab 0 + 33056#64)) := by
                    simp only [e35, List.getElem?_cons_succ, List.getElem?_map]
                    have hLt : 43 < e34.length := by omega
                    have hEq : e34[43]? = some (symEnvGet e34 43) := by
                      simp [symEnvGet, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLt]
                    rw [hEq, hE43]; rfl
                  have hE35_45 : e35[45]? = some (.int .w64 (ab 0 + 30944#64)) := by
                    simp only [e35, List.getElem?_cons_succ, List.getElem?_map]
                    have hLt : 44 < e34.length := by omega
                    have hEq : e34[44]? = some (symEnvGet e34 44) := by
                      simp [symEnvGet, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLt]
                    rw [hEq, hE44]; rfl
                  let preFn : Fin 44 → Val := fun i => e35[i.val]'(by omega)
                  let tail35 := e35.drop 46
                  have hE35Eq :
                      (List.ofFn (fun i : Fin 44 => SymVal.val (preFn i)) ++
                        [SymVal.val (.int .w64 (ab 0 + 33056#64)), SymVal.ptr 0 30944] ++ tail35.map SymVal.val).map (SymVal.eval bases0) =
                      e35 := by
                    have h1 := list_eq_ofFn_44_mid (bases := bases0) e35 (.int .w64 (ab 0 + 33056#64)) (.int .w64 (ab 0 + 30944#64))
                      hE35Len hE35_44 hE35_45
                    rw [← h1]
                    simp only [List.map_append, List.map_cons, List.map_nil, SymVal.eval, bases0, preFn, tail35]
                  let bufPost : ExtBuf :=
                    { base := ab 0, len := 32992, dq := .full, initBs := some stackF,
                      chunk16 := some (fun k =>
                        if k == 148 then some (dup8x16 20159#16)
                        else if k == 153 then some (dup8x16 3329#16)
                        else none) }
                  have hMatchPost : ExtBufsMatch [bufPost] [.init (ab 0) .full stackF] := by
                    refine extBufsMatch_cons ?_ extBufsMatch_nil
                    have hM := ExtBuf.Matches.init_stack (base := ab 0) (bs := stackF) (ch := bufPost.chunk16) (w32 := none)
                      (by omega) ?_ (fun _ _ _ h => by cases h)
                    · rwa [hLenF] at hM
                    · intro f k v hf hv _
                      cases hf
                      by_cases h148 : k = 148
                      · subst h148; simp at hv; subst hv
                        rw [updateSlice_slice_disjoint (by omega) (by rw [hSrc5Len]; omega)]
                        exact h2368_5
                      · by_cases h153 : k = 153
                        · subst h153; dsimp only at hv; simp at hv; subst hv
                          rw [updateSlice_slice_disjoint (by omega) (by rw [hSrc5Len]; omega)]
                          exact h2448_5
                        · simp [h148, h153] at hv
                  have hPost := invTailPost298_eq (ab 0) (ab 0 + 33056#64) preFn tail35 stackF
                  dsimp only [invTailPost298] at hPost
                  cases hRunPost : stepExtOpsFast (fun _ => none) prepAllocaMap ((kyberBlk 298).ops.drop 35)
                      (List.ofFn (fun i : Fin 44 => SymVal.val (preFn i)) ++
                        [SymVal.val (.int .w64 (ab 0 + 33056#64)), SymVal.ptr 0 30944] ++ tail35.map SymVal.val) [bufPost] with
                  | none => rw [hRunPost] at hPost; cases hPost
                  | some pEnd =>
                      rcases pEnd with ⟨eEnd, bsEnd⟩
                      rw [hRunPost, Option.bind_some] at hPost
                      cases bsEnd with
                      | nil => cases hPost
                      | cons sbE rE => cases rE with
                        | cons _ _ => cases hPost
                        | nil =>
                            simp only [Option.some.injEq, Prod.mk.injEq] at hPost
                            rcases hPost with ⟨hA299, hSbEB, hSbEL, hSbEDq, hSbEI, hSbEDirty⟩
                            have hReassF : ((ptsTo (ab 0 + 30944#64) .full src5 ∗ ptsTo (ab 0 + 26816#64) .full src5) ∗ callF) ⊢
                                (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stackF] ∗ F) := by
                              simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]
                              rw [← hMergeF]; dsimp only [callF]; sep_perm
                            refine Entails.trans hReassF ?_
                            change (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stackF] ∗ F) ⊢
                              arm64WpFuncM envCtx cfg onExit _ _
                                (evalPromotedOps envCtx.symAddr ab cfg.tlsBase
                                  (((kyberBlk 298).ops.drop 35).map .orig ++ []) e35 rs _)
                            rw [← hE35Eq]
                            refine arm64WpFuncM_of_stepExtOpsFast (symMap := fun _ => none)
                              (fun i sb hi => by cases i with | zero => simp [bufPost] at hi; subst hi; rfl | succ _ => simp at hi)
                              (fun _ _ h => by cases h) hAlloca0 hRunPost hMatchPost fun mE hME => ?_
                            rcases extBufsMatch_cons_elim hME with ⟨cE, mrE, rfl, hMcE, hMrE⟩
                            have hNilE := extBufsMatch_nil_elim hMrE; subst hNilE
                            have hCEEq : cE = .init (ab 0) .full stackF := by
                              rcases hMcE with ⟨bs', rfl, hBL, _, _, hI, _, _, _, _, _, _⟩
                              rw [hSbEB, hSbEDq]; rw [hSbEL] at hBL
                              congr 1; apply List.ext_getElem?; intro idx
                              by_cases hi : idx < 32992
                              · exact hI stackF hSbEI idx (by rw [hSbEL]; exact hi) (fun _ hp => by rw [hSbEDirty] at hp; cases hp)
                              · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
                            subst hCEEq
                            simp only [evalPromotedOps, b298_term_eq, evalPromotedTerm, envGetList_map_ext, hA299]
                            rw [arm64WpFuncM_ret]
                            simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]
                            have hPolyF : ∀ k : Fin 32, (stackF.drop (30944 + 16 * k.val)).take 16 = leBytes128 ((hwStage8Barrett s7).get k) := by
                              intro k
                              have hSl := updateSlice_slice_eq (bs := stack5) (patch := src5) (off := 30944) (n := 512) hSrc5Len (by omega)
                              have hD1 : (stackF.drop (30944 + 16 * k.val)).take 16 = (src5.drop (16 * k.val)).take 16 := by
                                rw [← hSl, List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
                              have hD2 : (src5.drop (16 * k.val)).take 16 = (stack5.drop (26816 + 16 * k.val)).take 16 := by
                                dsimp only [src5]
                                rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
                              rw [hD1, hD2, hS8_5 k]
                            have hPresF : ∀ lo n, (lo + n ≤ 26816 ∨ (27328 ≤ lo ∧ lo + n ≤ 30944) ∨ (31456 ≤ lo ∧ lo + n ≤ 32992)) →
                                (stackF.drop lo).take n = (stack4.drop lo).take n := fun lo n hR => by
                              rw [updateSlice_slice_disjoint (by omega) (by rw [hSrc5Len]; rcases hR with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)]
                              exact hPres5_4 lo n (by rcases hR with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [left; right; right] <;> omega)
                            exact Entails.trans (by sep_perm) (hCont stackF hLenF hPolyF hPresF)

private theorem step_b274_to_b299
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {stack : List (BitVec 8)} {v2 : Fin 32 → BitVec 128} {rs : RegEnv} {F : SepProp}
    (hCalls : KyberEncReencVCallsOk envCtx)
    (hAb : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hLen : stack.length = 32992)
    (hPoly : ∀ k : Fin 32, (stack.drop (26816 + 16 * k.val)).take 16 = leBytes128 (v2 k))
    (hCont : ∀ (stackF : List (BitVec 8)),
      stackF.length = 32992 →
      (∀ k : Fin 32, (stackF.drop (30944 + 16 * k.val)).take 16 = leBytes128 (hwInvNttTailVecs v2 k)) →
      (∀ lo n, (lo + n ≤ 2368 ∨ (2480 ≤ lo ∧ lo + n ≤ 26816) ∨ (27328 ≤ lo ∧ lo + n ≤ 30944) ∨
        (31456 ≤ lo ∧ lo + n ≤ 32992)) →
        (stackF.drop lo).take n = (stack.drop lo).take n) →
      (ptsTo (ab 0) .full stackF ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 299 ((invArgs299 (ab 0 + 33056#64)).map (SymVal.eval fun _ => ab 0)) rs) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 274 [.int .w64 (ab 0 + 33056#64)] rs := by
  have hS2Get : ∀ k : Fin 32, (Vec32.ofFn v2).get k = v2 k := fun k => by fin_cases k <;> rfl
  refine step_b274_to_b282 (s2 := Vec32.ofFn v2) hLen (fun k => by rw [hS2Get]; exact hPoly k) ?_
  intro stack1 s3 s4 hs3 hs4 hLen1 h2384 h2400 h2416 h2432 h2464 hV1 hPres1
  refine step_b282_to_b287 hs4 hLen1 h2384 h2400 h2416 h2432 h2464 hV1 ?_
  intro stack2 s5 hs5 hLen2 h2368 h2448 hS5_2 hPres2
  refine step_b287_to_b291 hs5 hLen2 hS5_2 ?_
  intro stack3 s6 hs6 hLen3 hV3 hPres3
  refine step_b291_to_b295 hs6 hLen3 hV3 ?_
  intro stack4 s7 hs7 hLen4 hV4 hPres4
  have h2368_4 : (stack4.drop 2368).take 16 = Val.encodeLE .w128 (.v128 (dup8x16 20159#16)) := by
    rw [hPres4 2368 16 (by omega), hPres3 2368 16 (by omega)]; exact h2368
  have h2448_4 : (stack4.drop 2448).take 16 = Val.encodeLE .w128 (.v128 (dup8x16 3329#16)) := by
    rw [hPres4 2448 16 (by omega), hPres3 2448 16 (by omega)]; exact h2448
  refine step_b295_to_b299 hCalls hAb hs7 hLen4 h2368_4 h2448_4 hV4 ?_
  intro stackF hLenF hPolyF hPresF
  have hTailEq : (hwStage8Barrett s7).get = hwInvNttTailVecs v2 := by
    rw [hs7, hs6, hs5, hs4, hs3]; rfl
  have hPresAll : ∀ lo n, (lo + n ≤ 2368 ∨ (2480 ≤ lo ∧ lo + n ≤ 26816) ∨ (27328 ≤ lo ∧ lo + n ≤ 30944) ∨
      (31456 ≤ lo ∧ lo + n ≤ 32992)) →
      (stackF.drop lo).take n = (stack.drop lo).take n := fun lo n hR => by
    have hR2 : lo + n ≤ 26816 ∨ (27328 ≤ lo ∧ lo + n ≤ 30944) ∨ (31456 ≤ lo ∧ lo + n ≤ 32992) := by
      rcases hR with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [left; left; right; right] <;> omega
    have hR3 : lo + n ≤ 26816 ∨ (27328 ≤ lo ∧ lo + n ≤ 32992) := by
      rcases hR with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [left; left; right; right] <;> omega
    have hR1 : lo + n ≤ 2368 ∨ (2480 ≤ lo ∧ lo + n ≤ 26816) ∨ (27328 ≤ lo ∧ lo + n ≤ 32992) := by
      rcases hR with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [left; right; right; right] <;> omega
    exact (hPresF lo n hR2).trans ((hPres4 lo n hR3).trans ((hPres3 lo n hR3).trans ((hPres2 lo n hR1).trans (hPres1 lo n hR1))))
  exact hCont stackF hLenF (fun k => by rw [← hTailEq]; exact hPolyF k) hPresAll

private theorem step_b270_to_b299
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetasPtr : BitVec 64} {dqZ : Dfrac}
    {stack : List (BitVec 8)} {dot16 : Poly16} {rs : RegEnv} {F : SepProp}
    (hCalls : KyberEncReencVCallsOk envCtx)
    (hSym44 : envCtx.symAddr 44 = zetasPtr + 248#64)
    (hSym45 : envCtx.symAddr 45 = zetasPtr + 124#64)
    (hAb : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hLen : stack.length = 32992)
    (hDotSz : dot16.size = 256)
    (h2000 : (stack.drop 2000).take 16 = cst16_off2720Atom.bytes)
    (h2032 : (stack.drop 2032).take 16 = cst16_off2730Atom.bytes)
    (hPoly : (stack.drop 26816).take 512 = poly16ToBytes dot16)
    (hCont : ∀ (stackF : List (BitVec 8)),
      stackF.length = 32992 →
      (stackF.drop 30944).take 512 = poly16ToBytes (neonInvNttMontgomery16 dot16) →
      (∀ lo n, (lo + n ≤ 2368 ∨ (2480 ≤ lo ∧ lo + n ≤ 26816) ∨ (27328 ≤ lo ∧ lo + n ≤ 30944) ∨
        (31456 ≤ lo ∧ lo + n ≤ 32992)) →
        (stackF.drop lo).take n = (stack.drop lo).take n) →
      (ptsTo (ab 0) .full stackF ∗ ptsTo zetasPtr dqZ zetaAtom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 299 ((invArgs299 (ab 0 + 33056#64)).map (SymVal.eval fun _ => ab 0)) rs) :
    (ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr dqZ zetaAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 270 [.int .w64 (ab 0 + 33056#64)] rs := by
  have hInVecs : ∀ k : Fin 32, (stack.drop (26816 + 16 * k.val)).take 16 = leBytes128 (PolyVec128 dot16 k) := by
    intro k
    have hD : (stack.drop (26816 + 16 * k.val)).take 16 = ((poly16ToBytes dot16).drop (16 * k.val)).take 16 := by
      rw [← hPoly, List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
    rw [hD, leBytes128_eq_encodeLE]; exact poly16ToBytes_chunk16 dot16 k
  refine step_b270_to_b272 hSym44 hLen h2000 hInVecs ?_
  intro stack1 v1 hLen1 hv1 hPoly1 hPres1
  have h2032_1 : (stack1.drop 2032).take 16 = cst16_off2730Atom.bytes := by
    rw [hPres1 2032 16 (by omega)]; exact h2032
  refine step_b272_to_b274 hSym45 hLen1 h2032_1 hPoly1 ?_
  intro stack2 v2 hLen2 hv2 hPoly2 hPres2
  have hEqFull : hwInvNttTailVecs v2 = PolyVec128 (neonInvNttMontgomery16 dot16) :=
    hwInvNttFull_polyVec128 hDotSz hv1 hv2
  refine Entails.trans (Q := ptsTo (ab 0) .full stack2 ∗ (ptsTo zetasPtr dqZ zetaAtom.bytes ∗ F)) (by sep_perm) ?_
  refine step_b274_to_b299 hCalls hAb hLen2 hPoly2 ?_
  intro stackF hLenF hPolyF hPresF
  have hOutBytes : (stackF.drop 30944).take 512 = poly16ToBytes (neonInvNttMontgomery16 dot16) := by
    have hSlLen : ((stackF.drop 30944).take 512).length = 512 := by simp [hLenF]
    have hPbLen : (poly16ToBytes (neonInvNttMontgomery16 dot16)).length = 512 := by
      simp [poly16ToBytes]
    apply List.ext_getElem?
    intro idx
    by_cases hlt : idx < 512
    · let k : Fin 32 := ⟨idx / 16, by omega⟩
      have hChunk : ((stackF.drop 30944).take 512 |>.drop (16 * k.val)).take 16 =
          ((poly16ToBytes (neonInvNttMontgomery16 dot16)).drop (16 * k.val)).take 16 := by
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop,
            hPolyF k, hEqFull, leBytes128_eq_encodeLE, ← poly16ToBytes_chunk16 (neonInvNttMontgomery16 dot16) k]
      have hAt := congrArg (fun l => l[idx % 16]?) hChunk
      simp only [List.getElem?_take_of_lt (show idx % 16 < 16 by omega), List.getElem?_drop,
        show 16 * k.val + idx % 16 = idx by dsimp [k]; omega] at hAt
      exact hAt
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have hPresAll : ∀ lo n, (lo + n ≤ 2368 ∨ (2480 ≤ lo ∧ lo + n ≤ 26816) ∨ (27328 ≤ lo ∧ lo + n ≤ 30944) ∨
      (31456 ≤ lo ∧ lo + n ≤ 32992)) →
      (stackF.drop lo).take n = (stack.drop lo).take n := fun lo n hR => by
    have hR1 : lo + n ≤ 26816 ∨ (27328 ≤ lo ∧ lo + n ≤ 32992) := by
      rcases hR with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [left; left; right; right] <;> omega
    exact (hPresF lo n hR).trans ((hPres2 lo n hR1).trans (hPres1 lo n hR1))
  exact Entails.trans (by sep_perm) (hCont stackF hLenF hOutBytes hPresAll)

/-! ## 7. Phase 6D (`b299..b302 → b303`): `v = Barrett(1441·inv + e2 + m)` + Compress5/Serialize5 -/

private theorem hwBarrett8hLit_eq_mla (v : BitVec 128) : hwBarrett8hLit v = hwBarrettMla8h v := by
  simp only [hwBarrett8hLit, hwBarrettMla8h, dup8x16_1024_eq]
  have h : dup8x16 62207#16 = 323002139300386343124531078118684750591#128 := by decide
  rw [h]

private def reencVAddStep299 (invB msgB e2B cnt x29Ptr : BitVec 64)
    (msgBs e2Bs : List (BitVec 8)) (inv0 inv1 m0 m1 e0 e1 : BitVec 128) :=
  let bufInv : ExtBuf :=
    { base := invB, len := 32, dq := .full,
      chunk16 := some (fun k => if k == 0 then some inv0 else if k == 1 then some inv1 else none) }
  let bufMsg : ExtBuf :=
    { base := msgB, len := 32, dq := .full, initBs := some msgBs,
      chunk16 := some (fun k => if k == 0 then some m0 else if k == 1 then some m1 else none) }
  let bufE2 : ExtBuf :=
    { base := e2B, len := 32, dq := .full, initBs := some e2Bs,
      chunk16 := some (fun k => if k == 0 then some e0 else if k == 1 then some e1 else none) }
  let sargs : List SymVal :=
    [ .ptr 0 16, .ptr 1 16, .ptr 2 16, .val (.int .w64 cnt), .val (.int .w64 x29Ptr),
      .val (.v128 (dup8x16 20159#16)),
      .val (.v128 323002139300386343124531078118684750591#128),
      .val (.v128 (dup8x16 3329#16)),
      .val (.v128 5316993114016037027336470557871834112#128),
      .val (.int .w64 1441#64), .val (.int .w64 55457#64) ]
  (stepExtOpsFast (fun _ => none) (fun _ => none) (kyberBlk 299).ops sargs.reverse [bufInv, bufMsg, bufE2]).bind fun (e, bs) =>
  match bs with
  | [sb0, sb1, sb2] =>
      some (symEnvGet e 0,
        [1, 27, 39, 46, 68, 67, 66, 65, 64, 63, 62].map (symEnvGet e),
        [68].map (symEnvGet e),
        sb0.base, sb0.len, sb0.dq,
        lookupNat sb0.cache16 0, lookupNat sb0.cache16 16,
        sb1.base, sb1.len, sb1.dq, sb1.initBs, sb1.dirty,
        sb2.base, sb2.len, sb2.dq, sb2.initBs, sb2.dirty)
  | _ => none

set_option maxRecDepth 2048 in
private theorem reencVAddStep299_eq (invB msgB e2B cnt x29Ptr : BitVec 64)
    (msgBs e2Bs : List (BitVec 8)) (inv0 inv1 m0 m1 e0 e1 : BitVec 128) :
    reencVAddStep299 invB msgB e2B cnt x29Ptr msgBs e2Bs inv0 inv1 m0 m1 e0 e1 =
      some (.val (.bool (!(cnt - 1#64 == 0#64))),
        [ .ptr 0 48, .ptr 1 48, .ptr 2 48, .val (.int .w64 (cnt - 1#64)), .val (.int .w64 x29Ptr),
          .val (.v128 (dup8x16 20159#16)),
          .val (.v128 323002139300386343124531078118684750591#128),
          .val (.v128 (dup8x16 3329#16)),
          .val (.v128 5316993114016037027336470557871834112#128),
          .val (.int .w64 1441#64), .val (.int .w64 55457#64) ],
        [.val (.int .w64 x29Ptr)],
        invB, 32, .full,
        some (hwBarrett8hLit (simdAdd8h (simdAdd8h e0 m0) (hwMont1441_8h inv0))),
        some (hwBarrett8hLit (simdAdd8h (hwMont1441_8h inv1) (simdAdd8h e1 m1))),
        msgB, 32, .full, some msgBs, [],
        e2B, 32, .full, some e2Bs, []) := by
  rfl

private theorem bv64_add_ofNat_eq (a : BitVec 64) (m n k : Nat) (h : m + n = k) :
    (a + BitVec.ofNat 64 m) + BitVec.ofNat 64 n = a + BitVec.ofNat 64 k := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h]

private theorem reencV299_cond_eq {c : Nat} (hc : c < 16) :
    (!(BitVec.ofNat 64 (16 - c) - 1#64 == 0#64)) = decide (c + 1 < 16) := by
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c <;> try omega
  all_goals decide

private theorem step_b299_to_b300
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {stack : List (BitVec 8)} {inv16 e2_16 msg16 : Poly16} {rs : RegEnv} {F : SepProp}
    (hLen : stack.length = 32992)
    (hInv : (stack.drop 30944).take 512 = poly16ToBytes inv16)
    (hMsg : (stack.drop 24768).take 512 = poly16ToBytes msg16)
    (hE2 : (stack.drop 31456).take 512 = poly16ToBytes e2_16)
    (hCont : ∀ (stack' : List (BitVec 8)),
      stack'.length = 32992 →
      (stack'.drop 30944).take 512 = poly16ToBytes (reencVPoly16 inv16 e2_16 msg16) →
      (∀ lo n, (lo + n ≤ 30944 ∨ (31456 ≤ lo ∧ lo + n ≤ 32992)) →
        (stack'.drop lo).take n = (stack.drop lo).take n) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 300 [.int .w64 (ab 0 + 33056#64)] rs) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 299 ((invArgs299 (ab 0 + 33056#64)).map (SymVal.eval fun _ => ab 0)) rs := by
  let v16 := reencVPoly16 inv16 e2_16 msg16
  let invBs0 := (stack.drop 30944).take 512
  let msgBs0 := (stack.drop 24768).take 512
  let e2Bs0 := (stack.drop 31456).take 512
  have hInvLen0 : invBs0.length = 512 := by simp [invBs0, hLen]
  have hMsgLen0 : msgBs0.length = 512 := by simp [msgBs0, hLen]
  have hE2Len0 : e2Bs0.length = 512 := by simp [e2Bs0, hLen]
  have hInvE2Len : ((stack.drop 30944).take 1024).length = 1024 := by simp [hLen]
  have hSplitS := ptsTo_split_disjoint2 (ab 0) stack 24768 512 30944 1024 (by omega) (by omega) (by omega)
  have hSplitIE : ptsTo (ab 0 + 30944#64) .full ((stack.drop 30944).take 1024) =
      (ptsTo (ab 0 + 30944#64) .full invBs0 ∗ ptsTo (ab 0 + 31456#64) .full e2Bs0) := by
    have hSp := AtomSep.ptsTo_split_at (addr := ab 0 + 30944#64) (dq := .full)
      (bs := (stack.drop 30944).take 1024) (n := 512) (by omega) (by omega)
    rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.drop_drop, BitVec.add_assoc] at hSp
    exact hSp
  let outerF :=
    ptsTo (ab 0) .full (stack.take 24768) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (24768 + 512)) .full ((stack.drop (24768 + 512)).take (30944 - (24768 + 512))) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (30944 + 1024)) .full (stack.drop (30944 + 1024)) ∗ F
  let Inv : Nat → List Val → RegEnv → SepProp := fun rem args regs =>
    sepExists fun c : Fin 16 => sepExists fun curInv : List (BitVec 8) =>
      ⌜rem = 16 - c.val ∧
        regs = rs ∧
        curInv.length = 512 ∧
        args =
          [ .int .w64 (ab 0 + BitVec.ofNat 64 (30960 + 32 * c.val)),
            .int .w64 (ab 0 + BitVec.ofNat 64 (24784 + 32 * c.val)),
            .int .w64 (ab 0 + BitVec.ofNat 64 (31472 + 32 * c.val)),
            .int .w64 (BitVec.ofNat 64 (16 - c.val)),
            .int .w64 (ab 0 + 33056#64),
            .v128 (dup8x16 20159#16),
            .v128 323002139300386343124531078118684750591#128,
            .v128 (dup8x16 3329#16),
            .v128 5316993114016037027336470557871834112#128,
            .int .w64 1441#64, .int .w64 55457#64 ] ∧
        (∀ k : Nat, (hk : k < 32) →
          (curInv.drop (16 * k)).take 16 =
            leBytes128 (if k < 2 * c.val then PolyVec128 v16 ⟨k, hk⟩ else PolyVec128 inv16 ⟨k, hk⟩))⌝ ∗
      interpBufMem arm64V4Arch.logic [.init (ab 0 + 30944#64) .full curInv,
        .init (ab 0 + 24768#64) .full msgBs0, .init (ab 0 + 31456#64) .full e2Bs0] ∗ outerF
  have hLoop : ∀ rem args regs, Inv rem args regs ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 299 args regs := by
    refine arm64WpPromotedBlock_loop_nat 299 Inv fun rem args regs ih => ?_
    refine sepExists_elim fun ⟨c, hc⟩ => sepExists_elim fun curInv =>
      pure_sepConj_elim_left fun ⟨hRem, hRegs, hCurL, hArgs, hCurP⟩ => ?_
    dsimp only at hRem hArgs hCurP
    subst hRem hArgs; subst regs
    let invB := ab 0 + BitVec.ofNat 64 (30944 + 32 * c)
    let msgB := ab 0 + BitVec.ofNat 64 (24768 + 32 * c)
    let e2B := ab 0 + BitVec.ofNat 64 (31456 + 32 * c)
    let invSl := (curInv.drop (32 * c)).take 32
    let msgSl := (msgBs0.drop (32 * c)).take 32
    let e2Sl := (e2Bs0.drop (32 * c)).take 32
    have hInvSlL : invSl.length = 32 := by simp [invSl, hCurL]; omega
    have hMsgSlL : msgSl.length = 32 := by simp [msgSl, hMsgLen0]; omega
    have hE2SlL : e2Sl.length = 32 := by simp [e2Sl, hE2Len0]; omega
    have hSpInv := ptsTo_split_slice (ab 0 + 30944#64) .full curInv (32 * c) 32 (by omega) (by omega)
    have hSpMsg := ptsTo_split_slice (ab 0 + 24768#64) .full msgBs0 (32 * c) 32 (by omega) (by omega)
    have hSpE2 := ptsTo_split_slice (ab 0 + 31456#64) .full e2Bs0 (32 * c) 32 (by omega) (by omega)
    let inv0 := PolyVec128 inv16 ⟨2 * c, by omega⟩
    let inv1 := PolyVec128 inv16 ⟨2 * c + 1, by omega⟩
    let m0 := PolyVec128 msg16 ⟨2 * c, by omega⟩
    let m1 := PolyVec128 msg16 ⟨2 * c + 1, by omega⟩
    let e0 := PolyVec128 e2_16 ⟨2 * c, by omega⟩
    let e1 := PolyVec128 e2_16 ⟨2 * c + 1, by omega⟩
    let bufInv : ExtBuf :=
      { base := invB, len := 32, dq := .full,
        chunk16 := some (fun k => if k == 0 then some inv0 else if k == 1 then some inv1 else none) }
    let bufMsg : ExtBuf :=
      { base := msgB, len := 32, dq := .full, initBs := some msgSl,
        chunk16 := some (fun k => if k == 0 then some m0 else if k == 1 then some m1 else none) }
    let bufE2 : ExtBuf :=
      { base := e2B, len := 32, dq := .full, initBs := some e2Sl,
        chunk16 := some (fun k => if k == 0 then some e0 else if k == 1 then some e1 else none) }
    let bases : Nat → BitVec 64 := fun i => match i with | 0 => invB | 1 => msgB | _ => e2B
    have hBases : ∀ i sb, [bufInv, bufMsg, bufE2][i]? = some sb → sb.base = bases i := fun i sb hi => by
      match i with
      | 0 => simp [bufInv] at hi; subst hi; rfl
      | 1 => simp [bufMsg] at hi; subst hi; rfl
      | 2 => simp [bufE2] at hi; subst hi; rfl
      | _ + 3 => simp at hi
    have hMatch : ExtBufsMatch [bufInv, bufMsg, bufE2]
        [.init invB .full invSl, .init msgB .full msgSl, .init e2B .full e2Sl] := by
      have hMkCh : ∀ (bs : List (BitVec 8)) (u0 u1 : BitVec 128),
          (bs.drop 0).take 16 = Val.encodeLE .w128 (.v128 u0) →
          (bs.drop 16).take 16 = Val.encodeLE .w128 (.v128 u1) →
          ∀ f k v, some (fun k => if k == 0 then some u0 else if k == 1 then some u1 else none) = some f →
            f k = some v → 16 * k + 16 ≤ bs.length → (bs.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 v) := by
        intro bs u0 u1 h0 h1 f k v hf hv _
        cases hf; cases k with
        | zero => simp at hv; subst hv; exact h0
        | succ k' => cases k' with
          | zero => simp at hv; subst hv; exact h1
          | succ _ => simp at hv
      have hInv0 : (invSl.drop 0).take 16 = Val.encodeLE .w128 (.v128 inv0) := by
        rw [List.drop_zero, show invSl.take 16 = (curInv.drop (16 * (2 * c))).take 16 by
          simp only [invSl, List.take_take, Nat.min_eq_left (by decide : 16 ≤ 32)]; congr 2; omega]
        have h := hCurP (2 * c) (by omega); simp only [Nat.lt_irrefl, ↓reduceIte] at h
        rw [h, leBytes128_eq_encodeLE]
      have hInv1 : (invSl.drop 16).take 16 = Val.encodeLE .w128 (.v128 inv1) := by
        rw [show (invSl.drop 16).take 16 = (curInv.drop (16 * (2 * c + 1))).take 16 by
          simp only [invSl, List.drop_take, List.take_take, Nat.min_eq_left (by decide : 16 ≤ 32 - 16), List.drop_drop]
          congr 2; omega]
        have h := hCurP (2 * c + 1) (by omega); simp only [show ¬(2 * c + 1 < 2 * c) by omega, ↓reduceIte] at h
        rw [h, leBytes128_eq_encodeLE]
      have hM0 : (msgSl.drop 0).take 16 = Val.encodeLE .w128 (.v128 m0) := by
        rw [List.drop_zero, show msgSl.take 16 = ((poly16ToBytes msg16).drop (16 * (2 * c))).take 16 by
          simp only [msgSl, msgBs0, hMsg, List.take_take, Nat.min_eq_left (by decide : 16 ≤ 32)]; congr 2; omega]
        exact poly16ToBytes_chunk16 msg16 ⟨2 * c, by omega⟩
      have hM1 : (msgSl.drop 16).take 16 = Val.encodeLE .w128 (.v128 m1) := by
        rw [show (msgSl.drop 16).take 16 = ((poly16ToBytes msg16).drop (16 * (2 * c + 1))).take 16 by
          simp only [msgSl, msgBs0, hMsg, List.drop_take, List.take_take,
            Nat.min_eq_left (by decide : 16 ≤ 32 - 16), List.drop_drop]; congr 2; omega]
        exact poly16ToBytes_chunk16 msg16 ⟨2 * c + 1, by omega⟩
      have hE0 : (e2Sl.drop 0).take 16 = Val.encodeLE .w128 (.v128 e0) := by
        rw [List.drop_zero, show e2Sl.take 16 = ((poly16ToBytes e2_16).drop (16 * (2 * c))).take 16 by
          simp only [e2Sl, e2Bs0, hE2, List.take_take, Nat.min_eq_left (by decide : 16 ≤ 32)]; congr 2; omega]
        exact poly16ToBytes_chunk16 e2_16 ⟨2 * c, by omega⟩
      have hE1 : (e2Sl.drop 16).take 16 = Val.encodeLE .w128 (.v128 e1) := by
        rw [show (e2Sl.drop 16).take 16 = ((poly16ToBytes e2_16).drop (16 * (2 * c + 1))).take 16 by
          simp only [e2Sl, e2Bs0, hE2, List.drop_take, List.take_take,
            Nat.min_eq_left (by decide : 16 ≤ 32 - 16), List.drop_drop]; congr 2; omega]
        exact poly16ToBytes_chunk16 e2_16 ⟨2 * c + 1, by omega⟩
      refine extBufsMatch_cons ?_ (extBufsMatch_cons ?_ (extBufsMatch_cons ?_ extBufsMatch_nil))
      · have hM := ExtBuf.Matches.init_stack (base := invB) (bs := invSl) (ch := bufInv.chunk16) (w32 := none)
          (by omega) (hMkCh invSl inv0 inv1 hInv0 hInv1) (fun _ _ _ h => by cases h)
        rw [hInvSlL] at hM; rcases hM with ⟨bs, h1, h2, h3, h4, _, h6, h7, h8, h9, h10, h11⟩
        exact ⟨bs, h1, h2, h3, h4, (fun _ h => by cases h), h6, h7, h8, h9, h10, h11⟩
      · have hM := ExtBuf.Matches.init_stack (base := msgB) (bs := msgSl) (ch := bufMsg.chunk16) (w32 := none)
          (by omega) (hMkCh msgSl m0 m1 hM0 hM1) (fun _ _ _ h => by cases h)
        rwa [hMsgSlL] at hM
      · have hM := ExtBuf.Matches.init_stack (base := e2B) (bs := e2Sl) (ch := bufE2.chunk16) (w32 := none)
          (by omega) (hMkCh e2Sl e0 e1 hE0 hE1) (fun _ _ _ h => by cases h)
        rwa [hE2SlL] at hM
    let sargs : List SymVal :=
      [ .ptr 0 16, .ptr 1 16, .ptr 2 16, .val (.int .w64 (BitVec.ofNat 64 (16 - c))),
        .val (.int .w64 (ab 0 + 33056#64)),
        .val (.v128 (dup8x16 20159#16)),
        .val (.v128 323002139300386343124531078118684750591#128),
        .val (.v128 (dup8x16 3329#16)),
        .val (.v128 5316993114016037027336470557871834112#128),
        .val (.int .w64 1441#64), .val (.int .w64 55457#64) ]
    have hSargsEq : sargs.map (SymVal.eval bases) =
        [ .int .w64 (ab 0 + BitVec.ofNat 64 (30960 + 32 * c)),
          .int .w64 (ab 0 + BitVec.ofNat 64 (24784 + 32 * c)),
          .int .w64 (ab 0 + BitVec.ofNat 64 (31472 + 32 * c)),
          .int .w64 (BitVec.ofNat 64 (16 - c)),
          .int .w64 (ab 0 + 33056#64),
          .v128 (dup8x16 20159#16),
          .v128 323002139300386343124531078118684750591#128,
          .v128 (dup8x16 3329#16),
          .v128 5316993114016037027336470557871834112#128,
          .int .w64 1441#64, .int .w64 55457#64 ] := by
      have ha1 : invB + 16#64 = ab 0 + BitVec.ofNat 64 (30960 + 32 * c) := by
        dsimp only [invB]; rw [BitVec.add_assoc]; congr 1; rw [← BitVec.ofNat_add]; congr 1; omega
      have ha2 : msgB + 16#64 = ab 0 + BitVec.ofNat 64 (24784 + 32 * c) := by
        dsimp only [msgB]; rw [BitVec.add_assoc]; congr 1; rw [← BitVec.ofNat_add]; congr 1; omega
      have ha3 : e2B + 16#64 = ab 0 + BitVec.ofNat 64 (31472 + 32 * c) := by
        dsimp only [e2B]; rw [BitVec.add_assoc]; congr 1; rw [← BitVec.ofNat_add]; congr 1; omega
      simp [sargs, SymVal.eval, bases, ha1, ha2, ha3]
    have hStep := reencVAddStep299_eq invB msgB e2B (BitVec.ofNat 64 (16 - c)) (ab 0 + 33056#64)
      msgSl e2Sl inv0 inv1 m0 m1 e0 e1
    dsimp only [reencVAddStep299] at hStep
    cases hRun : stepExtOpsFast (fun _ => none) (fun _ => none) (kyberBlk 299).ops sargs.reverse [bufInv, bufMsg, bufE2] with
    | none => rw [hRun] at hStep; cases hStep
    | some p =>
        rcases p with ⟨e', bs'⟩
        rw [hRun, Option.bind_some] at hStep
        cases bs' with
        | nil => cases hStep
        | cons sb0 r1 => cases r1 with
          | nil => cases hStep
          | cons sb1 r2 => cases r2 with
            | nil => cases hStep
            | cons sb2 r3 => cases r3 with
              | cons _ _ => cases hStep
              | nil =>
                  simp only [Option.some.injEq, Prod.mk.injEq] at hStep
                  rcases hStep with ⟨hCond, hBackA, hExitA, hSb0B, hSb0L, hSb0Dq, hO0, hO1,
                    hSb1B, hSb1L, hSb1Dq, hSb1I, hSb1D, hSb2B, hSb2L, hSb2Dq, hSb2I, hSb2D⟩
                  have hV0Eq : hwBarrett8hLit (simdAdd8h (simdAdd8h e0 m0) (hwMont1441_8h inv0)) =
                      PolyVec128 v16 ⟨2 * c, by omega⟩ := by
                    rw [hwBarrett8hLit_eq_mla]; exact hwReencVAddVecL_eq inv16 e2_16 msg16 hc
                  have hV1Eq : hwBarrett8hLit (simdAdd8h (hwMont1441_8h inv1) (simdAdd8h e1 m1)) =
                      PolyVec128 v16 ⟨2 * c + 1, by omega⟩ := by
                    rw [hwBarrett8hLit_eq_mla]; exact hwReencVAddVecR_eq inv16 e2_16 msg16 hc
                  rw [hV0Eq] at hO0; rw [hV1Eq] at hO1
                  let loopF :=
                    ptsTo (ab 0 + 30944#64) .full (curInv.take (32 * c)) ∗
                    ptsTo (ab 0 + 30944#64 + BitVec.ofNat 64 (32 * c + 32)) .full (curInv.drop (32 * c + 32)) ∗
                    ptsTo (ab 0 + 24768#64) .full (msgBs0.take (32 * c)) ∗
                    ptsTo (ab 0 + 24768#64 + BitVec.ofNat 64 (32 * c + 32)) .full (msgBs0.drop (32 * c + 32)) ∗
                    ptsTo (ab 0 + 31456#64) .full (e2Bs0.take (32 * c)) ∗
                    ptsTo (ab 0 + 31456#64 + BitVec.ofNat 64 (32 * c + 32)) .full (e2Bs0.drop (32 * c + 32)) ∗
                    outerF
                  have hInvAddr : (ab 0 + 30944#64) + BitVec.ofNat 64 (32 * c) = invB :=
                    bv64_add_ofNat_eq (ab 0) 30944 (32 * c) (30944 + 32 * c) rfl
                  have hMsgAddr : (ab 0 + 24768#64) + BitVec.ofNat 64 (32 * c) = msgB :=
                    bv64_add_ofNat_eq (ab 0) 24768 (32 * c) (24768 + 32 * c) rfl
                  have hE2Addr : (ab 0 + 31456#64) + BitVec.ofNat 64 (32 * c) = e2B :=
                    bv64_add_ofNat_eq (ab 0) 31456 (32 * c) (31456 + 32 * c) rfl
                  have hSpInv' : ptsTo (ab 0 + 30944#64) .full curInv =
                      (ptsTo (ab 0 + 30944#64) .full (curInv.take (32 * c)) ∗ ptsTo invB .full invSl ∗
                       ptsTo (ab 0 + 30944#64 + BitVec.ofNat 64 (32 * c + 32)) .full (curInv.drop (32 * c + 32))) := by
                    rw [hSpInv, hInvAddr]
                  have hSpMsg' : ptsTo (ab 0 + 24768#64) .full msgBs0 =
                      (ptsTo (ab 0 + 24768#64) .full (msgBs0.take (32 * c)) ∗ ptsTo msgB .full msgSl ∗
                       ptsTo (ab 0 + 24768#64 + BitVec.ofNat 64 (32 * c + 32)) .full (msgBs0.drop (32 * c + 32))) := by
                    rw [hSpMsg, hMsgAddr]
                  have hSpE2' : ptsTo (ab 0 + 31456#64) .full e2Bs0 =
                      (ptsTo (ab 0 + 31456#64) .full (e2Bs0.take (32 * c)) ∗ ptsTo e2B .full e2Sl ∗
                       ptsTo (ab 0 + 31456#64 + BitVec.ofNat 64 (32 * c + 32)) .full (e2Bs0.drop (32 * c + 32))) := by
                    rw [hSpE2, hE2Addr]
                  have hPreReass : (interpBufMem arm64V4Arch.logic [.init (ab 0 + 30944#64) .full curInv,
                        .init (ab 0 + 24768#64) .full msgBs0, .init (ab 0 + 31456#64) .full e2Bs0] ∗ outerF) ⊢
                      (interpBufMem arm64V4Arch.logic [.init invB .full invSl,
                        .init msgB .full msgSl, .init e2B .full e2Sl] ∗ loopF) := by
                    simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]
                    rw [hSpInv', hSpMsg', hSpE2']; dsimp only [loopF]; sep_perm
                  refine Entails.trans hPreReass ?_
                  rw [← hSargsEq]
                  have hReach : BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
                      (fun out m' =>
                        out = (if !(BitVec.ofNat 64 (16 - c) - 1#64 == 0#64)
                          then .jump 299 (([1, 27, 39, 46, 68, 67, 66, 65, 64, 63, 62].map (symEnvGet e')).map (SymVal.eval bases)) rs
                          else .jump 300 (([68].map (symEnvGet e')).map (SymVal.eval bases)) rs) ∧
                        ExtBufsMatch [sb0, sb1, sb2] m')
                      299 (sargs.map (SymVal.eval bases)) rs
                      [.init invB .full invSl, .init msgB .full msgSl, .init e2B .full e2Sl] arm64BufRawSem := by
                    have hTerm299 : (kyberBlk 299).term =
                        .condBr 0 299 [1, 27, 39, 46, 68, 67, 66, 65, 64, 63, 62] 300 [68] := rfl
                    refine bufReaches_condBr_of_stepExtOpsFast (kyberBlk_lookup (by decide)) hTerm299
                      hBases (fun _ _ h => by cases h) (fun _ _ h => by cases h)
                      hRun (by rw [hCond]; rfl) hMatch
                      (fun m' hM' => by split <;> exact BufReaches.done _ _ _ _ ⟨by simp_all, hM'⟩)
                  refine arm64WpPromotedBlock_of_bufReaches kyberEncV5_keptPlan_valid
                    (bufReaches_keptAllocaPlan hReach) ?_ (fun _ _ _ h => by rcases h with ⟨h1, _⟩; split at h1 <;> cases h1)
                  intro _ _ _ m' ⟨hJ, hM'⟩
                  rcases extBufsMatch_cons_elim hM' with ⟨c0', mr1, rfl, hMc0', hMr1⟩
                  rcases extBufsMatch_cons_elim hMr1 with ⟨c1', mr2, rfl, hMc1', hMr2⟩
                  rcases extBufsMatch_cons_elim hMr2 with ⟨c2', mr3, rfl, hMc2', hMr3⟩
                  have hNil := extBufsMatch_nil_elim hMr3; subst hNil
                  have hC1Eq : c1' = .init msgB .full msgSl := by
                    rcases hMc1' with ⟨bs', rfl, hBL, _, _, hI, _, _, _, _, _, _⟩
                    rw [hSb1B, hSb1Dq]; rw [hSb1L] at hBL
                    congr 1; apply List.ext_getElem?; intro idx
                    by_cases hi : idx < 32
                    · exact hI msgSl hSb1I idx (by rw [hSb1L]; exact hi) (fun _ hp => by rw [hSb1D] at hp; cases hp)
                    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
                  have hC2Eq : c2' = .init e2B .full e2Sl := by
                    rcases hMc2' with ⟨bs', rfl, hBL, _, _, hI, _, _, _, _, _, _⟩
                    rw [hSb2B, hSb2Dq]; rw [hSb2L] at hBL
                    congr 1; apply List.ext_getElem?; intro idx
                    by_cases hi : idx < 32
                    · exact hI e2Sl hSb2I idx (by rw [hSb2L]; exact hi) (fun _ hp => by rw [hSb2D] at hp; cases hp)
                    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
                  subst hC1Eq hC2Eq
                  let invNew := leBytes128 (PolyVec128 v16 ⟨2 * c, by omega⟩) ++
                      leBytes128 (PolyVec128 v16 ⟨2 * c + 1, by omega⟩)
                  have hLen128 : ∀ x : BitVec 128, (leBytes128 x).length = 16 := fun _ => by simp [leBytes128]
                  have hInvNewL : invNew.length = 32 := by simp [invNew, hLen128]
                  have hC0Eq : c0' = .init invB .full invNew := by
                    have hCopy := hMc0'
                    rcases hMc0' with ⟨bs', rfl, hBL, _⟩
                    rw [hSb0B, hSb0Dq]; rw [hSb0L] at hBL
                    congr 1
                    have hT0 := hCopy.chunk16_eq rfl hO0
                    have hT1 := hCopy.chunk16_eq rfl hO1
                    have h16 : (bs'.drop 16).take 16 = bs'.drop 16 :=
                      List.take_of_length_le (by rw [List.length_drop, hBL])
                    have hSp : bs' = (bs'.drop 0).take 16 ++ (bs'.drop 16).take 16 := by
                      rw [List.drop_zero, h16, List.take_append_drop]
                    rw [hSp, hT0, hT1]; rfl
                  subst hC0Eq
                  let nextInv := updateSlice curInv (32 * c) invNew
                  have hNextInvL : nextInv.length = 512 := by rw [updateSlice_length (by omega), hCurL]
                  have hMergeInv : ptsTo (ab 0 + 30944#64) .full nextInv =
                      (ptsTo (ab 0 + 30944#64) .full (curInv.take (32 * c)) ∗ ptsTo invB .full invNew ∗
                       ptsTo (ab 0 + 30944#64 + BitVec.ofNat 64 (32 * c + 32)) .full (curInv.drop (32 * c + 32))) := by
                    have hM := ptsTo_merge_updateSlice (ab 0 + 30944#64) curInv invNew (32 * c) (by omega) (by omega)
                    rw [hInvNewL, hInvAddr] at hM; exact hM.symm
                  have hNextInvP : ∀ (k : Nat) (hk : k < 32),
                      (nextInv.drop (16 * k)).take 16 =
                        leBytes128 (if k < 2 * (c + 1) then PolyVec128 v16 ⟨k, hk⟩ else PolyVec128 inv16 ⟨k, hk⟩) := by
                    intro k hk
                    by_cases hEq0 : k = 2 * c
                    · subst hEq0
                      have hSl := updateSlice_slice_eq (bs := curInv) (patch := invNew) (off := 32 * c) (n := 32) hInvNewL (by omega)
                      have hD : (nextInv.drop (16 * (2 * c))).take 16 = invNew.take 16 := by
                        rw [show 16 * (2 * c) = 32 * c by omega, ← hSl, List.take_take, Nat.min_eq_left (by decide)]
                      rw [hD]; simp only [invNew, List.take_left' (hLen128 _),
                        show 2 * c < 2 * (c + 1) by omega, ↓reduceIte]
                    · by_cases hEq1 : k = 2 * c + 1
                      · subst hEq1
                        have hSl := updateSlice_slice_eq (bs := curInv) (patch := invNew) (off := 32 * c) (n := 32) hInvNewL (by omega)
                        have hD : (nextInv.drop (16 * (2 * c + 1))).take 16 = (invNew.drop 16).take 16 := by
                          rw [← hSl, List.drop_take, List.take_take, Nat.min_eq_left (by decide : 16 ≤ 32 - 16), List.drop_drop]
                          congr 2; omega
                        rw [hD]; simp only [invNew, List.drop_left' (hLen128 _),
                          List.take_of_length_le (Nat.le_of_eq (hLen128 _)),
                          show 2 * c + 1 < 2 * (c + 1) by omega, ↓reduceIte]
                      · rw [updateSlice_slice_disjoint (by omega) (by rw [hInvNewL]; omega)]
                        have hOld := hCurP k hk
                        have hIff : (k < 2 * (c + 1)) ↔ (k < 2 * c) := by omega
                        simp only [hIff]; exact hOld
                  have hReassMid : (interpBufMem arm64V4Arch.logic [.init invB .full invNew,
                        .init msgB .full msgSl, .init e2B .full e2Sl] ∗ loopF) ⊢
                      (interpBufMem arm64V4Arch.logic [.init (ab 0 + 30944#64) .full nextInv,
                        .init (ab 0 + 24768#64) .full msgBs0, .init (ab 0 + 31456#64) .full e2Bs0] ∗ outerF) := by
                    simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]
                    rw [hMergeInv, hSpMsg', hSpE2']; dsimp only [loopF]; sep_perm
                  rw [hBackA, hExitA, reencV299_cond_eq hc] at hJ
                  by_cases hlt : c + 1 < 16
                  · simp only [hlt, decide_true, ↓reduceIte] at hJ; cases hJ
                    have hSub1 : BitVec.ofNat 64 (16 - c) - 1#64 = BitVec.ofNat 64 (16 - (c + 1)) := by
                      have h1 : BitVec.ofNat 64 (16 - c) = BitVec.ofNat 64 (16 - (c + 1)) + 1#64 := by
                        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]; congr 1; omega
                      rw [h1]; bv_solve
                    have hAdd48_0 : invB + 48#64 = ab 0 + BitVec.ofNat 64 (30960 + 32 * (c + 1)) :=
                      bv64_add_ofNat_eq (ab 0) (30944 + 32 * c) 48 (30960 + 32 * (c + 1)) (by omega)
                    have hAdd48_1 : msgB + 48#64 = ab 0 + BitVec.ofNat 64 (24784 + 32 * (c + 1)) :=
                      bv64_add_ofNat_eq (ab 0) (24768 + 32 * c) 48 (24784 + 32 * (c + 1)) (by omega)
                    have hAdd48_2 : e2B + 48#64 = ab 0 + BitVec.ofNat 64 (31472 + 32 * (c + 1)) :=
                      bv64_add_ofNat_eq (ab 0) (31456 + 32 * c) 48 (31472 + 32 * (c + 1)) (by omega)
                    refine Entails.trans hReassMid ?_
                    refine Entails.trans ?_ (ih (16 - (c + 1)) (by omega) _ rs)
                    refine Entails.trans ?_ (sepExists_intro _ ⟨c + 1, hlt⟩)
                    refine Entails.trans ?_ (sepExists_intro _ nextInv)
                    refine pure_sepConj_intro_left ⟨rfl, rfl, hNextInvL, ?_, hNextInvP⟩ (Entails.refl _)
                    simp [SymVal.eval, bases, hAdd48_0, hAdd48_1, hAdd48_2, hSub1]
                  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hJ; cases hJ
                    have hc15 : c = 15 := by omega
                    have hNextInvEq : nextInv = poly16ToBytes v16 := by
                      have hPbL : (poly16ToBytes v16).length = 512 := by simp [poly16ToBytes]
                      apply List.ext_getElem?; intro idx
                      by_cases hi : idx < 512
                      · let k : Fin 32 := ⟨idx / 16, by omega⟩
                        have hCh : (nextInv.drop (16 * k.val)).take 16 = ((poly16ToBytes v16).drop (16 * k.val)).take 16 := by
                          rw [hNextInvP k.val k.isLt]
                          simp only [show k.val < 2 * (c + 1) by omega, ↓reduceIte]
                          rw [leBytes128_eq_encodeLE, ← poly16ToBytes_chunk16 v16 k]
                        have hAt := congrArg (fun l => l[idx % 16]?) hCh
                        simp only [List.getElem?_take_of_lt (show idx % 16 < 16 by omega), List.getElem?_drop,
                          show 16 * k.val + idx % 16 = idx by dsimp [k]; omega] at hAt
                        exact hAt
                      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
                    let stack' := updateSlice stack 30944 (poly16ToBytes v16)
                    have hPbL : (poly16ToBytes v16).length = 512 := by simp [poly16ToBytes]
                    have hLen' : stack'.length = 32992 := by rw [updateSlice_length (by omega), hLen]
                    have hVOut : (stack'.drop 30944).take 512 = poly16ToBytes v16 :=
                      updateSlice_slice_eq hPbL (by omega)
                    have hPres' : ∀ lo n, (lo + n ≤ 30944 ∨ (31456 ≤ lo ∧ lo + n ≤ 32992)) →
                        (stack'.drop lo).take n = (stack.drop lo).take n := fun lo n hR =>
                      updateSlice_slice_disjoint (by omega) (by rw [hPbL]; rcases hR with h | ⟨h1, h2⟩ <;> omega)
                    have hMergeS : (ptsTo (ab 0 + 30944#64) .full nextInv ∗ ptsTo (ab 0 + 24768#64) .full msgBs0 ∗
                        ptsTo (ab 0 + 31456#64) .full e2Bs0 ∗ outerF) ⊢ (ptsTo (ab 0) .full stack' ∗ F) := by
                      have hMergeIE : (ptsTo (ab 0 + 30944#64) .full nextInv ∗ ptsTo (ab 0 + 31456#64) .full e2Bs0) =
                          ptsTo (ab 0 + 30944#64) .full (nextInv ++ e2Bs0) := by
                        have hSp := AtomSep.ptsTo_split_at (addr := ab 0 + 30944#64) (dq := .full)
                          (bs := nextInv ++ e2Bs0) (n := 512) (by simp [hNextInvL]) (by simp [hNextInvL, hE2Len0])
                        rw [List.take_left' hNextInvL, List.drop_left' hNextInvL, BitVec.add_assoc] at hSp
                        exact hSp.symm
                      have hM := ptsTo_merge_disjoint2 (ab 0) stack msgBs0 (nextInv ++ e2Bs0) 24768 30944
                        (by omega) (by simp [hNextInvL, hE2Len0]; omega) (by omega)
                      simp only [hMsgLen0, List.length_append, hNextInvL, hE2Len0] at hM
                      have hUpdEq : updateSlice (updateSlice stack 24768 msgBs0) 30944 (nextInv ++ e2Bs0) = stack' := by
                        have h1 : updateSlice stack 24768 msgBs0 = stack := by
                          dsimp only [updateSlice]; rw [hMsgLen0]; dsimp only [msgBs0]
                          rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
                        rw [h1, hNextInvEq]
                        dsimp only [stack', updateSlice, e2Bs0]
                        rw [List.length_append, hPbL, show ((stack.drop 31456).take 512).length = 512 by simp [hLen],
                            List.append_assoc, List.append_assoc, List.append_assoc]
                        congr 2
                        rw [show 30944 + (512 + 512) = 31456 + 512 from rfl, ← List.drop_drop,
                          List.take_append_drop]
                      rw [hUpdEq] at hM
                      refine Entails.trans (Q := (ptsTo (ab 0 + 30944#64) .full nextInv ∗ ptsTo (ab 0 + 31456#64) .full e2Bs0) ∗
                          ptsTo (ab 0 + 24768#64) .full msgBs0 ∗ outerF) (by sep_perm) ?_
                      rw [hMergeIE, ← hM]; dsimp only [outerF]; sep_perm
                    refine Entails.trans hReassMid ?_
                    refine Entails.trans (Q := ptsTo (ab 0) .full stack' ∗ F) ?_ (hCont stack' hLen' hVOut hPres')
                    simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]
                    refine Entails.trans (by sep_perm) hMergeS
  refine Entails.trans ?_ (hLoop 16 _ rs)
  refine Entails.trans ?_ (sepExists_intro _ ⟨0, by decide⟩)
  refine Entails.trans ?_ (sepExists_intro _ invBs0)
  refine pure_sepConj_intro_left ⟨rfl, rfl, hInvLen0, ?_, ?_⟩ ?_
  · simp [invArgs299, SymVal.eval]
  · intro k hk
    simp only [Nat.mul_zero, Nat.not_lt_zero, ↓reduceIte, invBs0, hInv]
    rw [leBytes128_eq_encodeLE]; exact poly16ToBytes_chunk16 inv16 ⟨k, hk⟩
  · simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]
    rw [hSplitS, hSplitIE]; dsimp only [outerF]; sep_perm

private theorem cst8_off150_bytes_len : cst8_off150Atom.bytes.length = 8 := by
  rw [cst8_off150_bytes_eq]; rfl

private theorem cst8_off150_decode64 :
    Val.decodeLE .w64 cst8_off150Atom.bytes = .int .w64 0x0005000300010004#64 := by
  rw [cst8_off150_bytes_eq]; rfl

private def hwCompress5Even (vn : BitVec 128) : BitVec 128 :=
  let u := simdAdd8h (simdCmltZero8h vn &&& dup8x16 3329#16) vn
  simdUshr4s (simdSqdmulh4s (simdAdd4s (simdShl4s u 5 &&& dup4x32 0x001fffe0#32) (dup4x32 1664#32))
    (dup4x32 10321340#32)) 4

private def hwCompress5Odd (vn : BitVec 128) : BitVec 128 :=
  let u := simdAdd8h (simdCmltZero8h vn &&& dup8x16 3329#16) vn
  simdUshr4s (simdSqdmulh4s (simdAdd4s (simdUshr4s u 11 &&& dup4x32 0xffffffe0#32) (dup4x32 1664#32))
    (dup4x32 10321340#32)) 4

private def hwCompress5Vec (vn : BitVec 128) : BitVec 128 :=
  simdTrn1_8h (hwCompress5Even vn) (hwCompress5Odd vn) &&& 160963658725094870944756432904323103#128

private theorem dup8x16_001f_eq : dup8x16 0x001f#16 = 160963658725094870944756432904323103#128 := by
  decide

private theorem hwCompress5Vec_eq_neonCompress8h (vn : BitVec 128) :
    hwCompress5Vec vn = neonCompress8h 5 vn := by
  unfold hwCompress5Vec hwCompress5Even hwCompress5Odd neonCompress8h
  dsimp only
  have hu : simdAdd8h (simdCmltZero8h vn &&& dup8x16 3329#16) vn =
      simdAdd8h vn (simdCmltZero8h vn &&& dup8x16 3329#16) := by
    apply ext_lane16; intro j; rw [lane16_simdAdd8h, lane16_simdAdd8h, BitVec.add_comm]
  rw [hu]
  set u := simdAdd8h vn (simdCmltZero8h vn &&& dup8x16 3329#16)
  have hcMul : dup4x32 10321340#32 = (pack4x32 fun _ => 10321340#32) := rfl
  have hevenIn : simdAdd4s (simdShl4s u 5 &&& dup4x32 0x001fffe0#32) (dup4x32 1664#32) =
      pack4x32 fun k => ((lane32 u k <<< 5) &&& (0x0000ffff#32 <<< 5)) + 1664#32 := by
    apply ext_lane32; intro k
    have hand : ∀ a b : BitVec 128, lane32 (a &&& b) k = lane32 a k &&& lane32 b k := by
      intro a b; apply BitVec.eq_of_getLsbD_eq; intro q hq; simp [lane32, hq]
    rw [lane32_simdAdd4s, hand, lane32_simdShl4s, lane32_dup4x32, lane32_dup4x32, lane32_pack4x32]
    rfl
  have hoddIn : simdAdd4s (simdUshr4s u 11 &&& dup4x32 0xffffffe0#32) (dup4x32 1664#32) =
      pack4x32 fun k => ((lane32 u k >>> 11) &&& (0x0000ffff#32 <<< 5)) + 1664#32 := by
    apply ext_lane32; intro k
    have hand : ∀ a b : BitVec 128, lane32 (a &&& b) k = lane32 a k &&& lane32 b k := by
      intro a b; apply BitVec.eq_of_getLsbD_eq; intro q hq; simp [lane32, hq]
    rw [lane32_simdAdd4s, hand, lane32_simdUshr4s, lane32_dup4x32, lane32_dup4x32, lane32_pack4x32]
    congr 1; bv_solve
  rw [hcMul, hevenIn, hoddIn]
  have hushr : ∀ w : BitVec 128, simdUshr4s w 4 = pack4x32 fun k => lane32 w k >>> 4 := by
    intro w; apply ext_lane32; intro k; rw [lane32_simdUshr4s, lane32_pack4x32]
  rw [hushr, hushr, ← dup8x16_001f_eq]; rfl

private theorem lane16_and_128 (a b : BitVec 128) (j : Fin 8) :
    lane16 (a &&& b) j = lane16 a j &&& lane16 b j := by
  apply BitVec.eq_of_getLsbD_eq; intro q hq; simp [lane16, hq]

private theorem lane16_or_128 (a b : BitVec 128) (j : Fin 8) :
    lane16 (a ||| b) j = lane16 a j ||| lane16 b j := by
  apply BitVec.eq_of_getLsbD_eq; intro q hq; simp [lane16, hq]

private theorem lane16_hwCompress5Vec_mask (vn : BitVec 128) (j : Fin 8) :
    lane16 (hwCompress5Vec vn) j &&& 0x001f#16 = lane16 (hwCompress5Vec vn) j := by
  unfold hwCompress5Vec
  rw [← dup8x16_001f_eq, lane16_and_128, lane16_dup8x16]; bv_solve

private theorem lane16_hwCompress5Even_4 (vn : BitVec 128) :
    lane16 (hwCompress5Even vn) 4 &&& 0x001f#16 = lane16 (hwCompress5Vec vn) 4 := by
  unfold hwCompress5Vec
  rw [← dup8x16_001f_eq, lane16_and_128, lane16_simdTrn1_8h, lane16_dup8x16]; rfl

private theorem lane16_hwCompress5Odd_6 (vn : BitVec 128) :
    lane16 (hwCompress5Odd vn) 6 &&& 0x001f#16 = lane16 (hwCompress5Vec vn) 7 := by
  unfold hwCompress5Vec
  rw [← dup8x16_001f_eq, lane16_and_128, lane16_simdTrn1_8h, lane16_dup8x16]; rfl

private def hwSer5Core (c0 c1 : BitVec 128) (e0_4 o1_6 : BitVec 16) : List (BitVec 8) :=
  let cst8 : BitVec 128 := (0x0005000300010004#64).zeroExtend 128
  let ext0 := simdExt16b c0 c0 8
  let shl4 := simdUshl4h (simdIns16 (simdIns16 ext0 2 (lane16 ext0 3)) 3 (lane16 c1 1)) cst8
  let d0 := (((lane16 c0 3).zeroExtend 64).truncate 32 >>> 1 &&& 15#32).zeroExtend 64
  let d1 := (bvInsertBits 0 1
    (((((lane16 c0 6).zeroExtend 64).truncate 32 <<< 6).zeroExtend 64).truncate 32)
    ((e0_4.zeroExtend 64).truncate 32 >>> 4)).zeroExtend 64
  let d2 := (((lane16 c0 6).zeroExtend 64).truncate 32 >>> 2).zeroExtend 64
  let packed := simdIns16 (simdIns16 (simdIns16 (dup4hLow (lane16 c1 0)) 0 (d0.truncate 16))
    1 (d1.truncate 16)) 2 (d2.truncate 16)
  let orr := ((shl4 ||| packed).truncate 64).zeroExtend 128
  let uzp := pack16x8 fun i =>
    if h : i.val < 4 then lane8 orr ⟨2 * i.val, by omega⟩
    else if h2 : i.val < 8 then lane8 (dup8x16 3329#16) ⟨2 * (i.val - 4), by omega⟩
    else 0#8
  let w32Bs := Val.encodeLE .w32 (.int .w32 (uzp.truncate 32))
  let b0 := ((((((lane16 c0 1).zeroExtend 64).truncate 32 <<< 5).zeroExtend 64).truncate 32 |||
    ((lane16 c0 0).zeroExtend 64).truncate 32).zeroExtend 64).truncate 8
  let b1 := ((((((((((lane16 c0 2).zeroExtend 64).truncate 32 <<< 10).zeroExtend 64).truncate 32 |||
    (((lane16 c0 3).zeroExtend 64).truncate 32 <<< 15)).zeroExtend 64).truncate 32 |||
    (((((lane16 c0 1).zeroExtend 64).truncate 32 <<< 5).zeroExtend 64).truncate 32)).zeroExtend 64).truncate 32 >>> 8).zeroExtend 64).truncate 8
  let b6 := ((((((((((lane16 c1 2).zeroExtend 64).truncate 32 <<< 10).zeroExtend 64).truncate 32 |||
    (((lane16 c1 3).zeroExtend 64).truncate 32 <<< 15)).zeroExtend 64).truncate 32 |||
    (((lane16 shl4 3).zeroExtend 64).truncate 32)).zeroExtend 64).truncate 32 >>> 8).zeroExtend 64).truncate 8
  let b7 := ((((((lane16 c1 4).zeroExtend 64).truncate 32 <<< 4).zeroExtend 64).truncate 32 |||
    (((lane16 c1 3).zeroExtend 64).truncate 32 >>> 1)).zeroExtend 64).truncate 8
  let b8 := ((((((((lane16 c1 6).zeroExtend 64).truncate 32 <<< 6).zeroExtend 64).truncate 32 |||
    (((lane16 c1 4).zeroExtend 64).truncate 32 >>> 4)).zeroExtend 64).truncate 32 |||
    (((lane16 c1 5).zeroExtend 64).truncate 32 <<< 1)).zeroExtend 64).truncate 8
  let b9 := (((((o1_6.zeroExtend 64).truncate 32 <<< 3).zeroExtend 64).truncate 32 |||
    (((lane16 c1 6).zeroExtend 64).truncate 32 >>> 2)).zeroExtend 64).truncate 8
  [b0, b1, w32Bs.getD 0 0#8, w32Bs.getD 1 0#8, w32Bs.getD 2 0#8, w32Bs.getD 3 0#8, b6, b7, b8, b9]

private theorem lane16_ext8_lt4 (v : BitVec 128) (j : Fin 8) (hj : j.val < 4) :
    lane16 (simdExt16b v v 8) j = lane16 v ⟨j.val + 4, by omega⟩ := by
  rcases j with ⟨jv, hjlt⟩
  rcases jv with _ | _ | _ | _ | jv <;> try omega
  all_goals
    apply BitVec.eq_of_getLsbD_eq; intro q hq
    simp only [lane16, simdExt16b, pack16x8, lane8]
    bv_solve

private theorem w32_encodeLE_getD (x : BitVec 32) :
    let bs := Val.encodeLE .w32 (.int .w32 x)
    bs.getD 0 0#8 = x.truncate 8 ∧
    bs.getD 1 0#8 = (x >>> 8).truncate 8 ∧
    bs.getD 2 0#8 = (x >>> 16).truncate 8 ∧
    bs.getD 3 0#8 = (x >>> 24).truncate 8 := by
  dsimp only [Val.encodeLE, Val.asInt, AsmCore.leBytes32, List.getD]
  refine ⟨by bv_solve, by bv_solve, by bv_solve, by bv_solve⟩

private theorem pack16x8_trunc32_bytes (f : Fin 16 → BitVec 8) :
    let x := (pack16x8 f).truncate 32
    x.truncate 8 = f 0 ∧ (x >>> 8).truncate 8 = f 1 ∧
    (x >>> 16).truncate 8 = f 2 ∧ (x >>> 24).truncate 8 = f 3 := by
  dsimp only [pack16x8]
  refine ⟨by bv_solve, by bv_solve, by bv_solve, by bv_solve⟩

private theorem lane8_zext64_even (v : BitVec 128) (k : Fin 16) (k8 : Fin 8)
    (h : k.val = k8.val) (hk : k.val < 4) :
    lane8 ((v.truncate 64).zeroExtend 128) ⟨2 * k.val, by omega⟩ =
      (lane16 v k8).truncate 8 := by
  rcases k with ⟨kv, _⟩; rcases k8 with ⟨k8v, _⟩; dsimp only at h hk; subst h
  rcases kv with _ | _ | _ | _ | kv <;> try omega
  all_goals simp only [lane8, lane16]; bv_solve

private theorem zext64_trunc32_16 (x : BitVec 16) : (x.zeroExtend 64).truncate 32 = x.zeroExtend 32 := by bv_solve
private theorem zext64_trunc32_32 (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := by bv_solve
private theorem zext64_trunc8_32 (x : BitVec 32) : (x.zeroExtend 64).truncate 8 = x.truncate 8 := by bv_solve
private theorem zext64_trunc16_32 (x : BitVec 32) : (x.zeroExtend 64).truncate 16 = x.truncate 16 := by bv_solve

private theorem bvInsertBits_0_1_eq (dst src : BitVec 32) :
    bvInsertBits 0 1 dst src = (dst &&& 0xfffffffe#32) ||| (src &&& 1#32) := by
  unfold bvInsertBits; bv_solve

private theorem hwSer5Core_eq (c0 c1 : BitVec 128) (e0_4 o1_6 : BitVec 16)
    (hc0 : ∀ j : Fin 8, lane16 c0 j &&& 0x001f#16 = lane16 c0 j)
    (hc1 : ∀ j : Fin 8, lane16 c1 j &&& 0x001f#16 = lane16 c1 j)
    (he0 : e0_4 &&& 0x001f#16 = lane16 c0 4)
    (ho1 : o1_6 &&& 0x001f#16 = lane16 c1 7) :
    hwSer5Core c0 c1 e0_4 o1_6 = neonSerialize5Bytes c0 c1 := by
  unfold hwSer5Core neonSerialize5Bytes neonSerialize5Half
  dsimp only
  set cst8 : BitVec 128 := (0x0005000300010004#64).zeroExtend 128
  set ext0 := simdExt16b c0 c0 8
  set shl4 := simdUshl4h (simdIns16 (simdIns16 ext0 2 (lane16 ext0 3)) 3 (lane16 c1 1)) cst8
  have hCst : lane16 cst8 0 = 4#16 ∧ lane16 cst8 1 = 1#16 ∧ lane16 cst8 2 = 3#16 ∧ lane16 cst8 3 = 5#16 := by
    refine ⟨by decide, by decide, by decide, by decide⟩
  have hSh0 : lane16 shl4 0 = lane16 c0 4 <<< 4 := by
    simp only [shl4, lane16_simdUshl4h, show (0 : Fin 8).val < 4 by decide, ↓reduceIte,
      lane16_simdIns16, show (0 : Fin 8).val ≠ 3 by decide, show (0 : Fin 8).val ≠ 2 by decide,
      hCst.1, ext0, lane16_ext8_lt4 c0 0 (by decide)]
    rfl
  have hSh1 : lane16 shl4 1 = lane16 c0 5 <<< 1 := by
    simp only [shl4, lane16_simdUshl4h, show (1 : Fin 8).val < 4 by decide, ↓reduceIte,
      lane16_simdIns16, show (1 : Fin 8).val ≠ 3 by decide, show (1 : Fin 8).val ≠ 2 by decide,
      hCst.2.1, ext0, lane16_ext8_lt4 c0 1 (by decide)]
    rfl
  have hSh2 : lane16 shl4 2 = lane16 c0 7 <<< 3 := by
    simp only [shl4, lane16_simdUshl4h, show (2 : Fin 8).val < 4 by decide, ↓reduceIte,
      lane16_simdIns16, show (2 : Fin 8).val ≠ 3 by decide, hCst.2.2.1, ext0,
      lane16_ext8_lt4 c0 3 (by decide)]
    rfl
  have hSh3 : lane16 shl4 3 = lane16 c1 1 <<< 5 := by
    simp only [shl4, lane16_simdUshl4h, show (3 : Fin 8).val < 4 by decide, ↓reduceIte,
      lane16_simdIns16, hCst.2.2.2]
    rfl
  have hW := w32_encodeLE_getD ((pack16x8 fun i =>
    if h : i.val < 4 then lane8 (((shl4 ||| simdIns16 (simdIns16 (simdIns16 (dup4hLow (lane16 c1 0)) 0
      (((((lane16 c0 3).zeroExtend 64).truncate 32 >>> 1 &&& 15#32).zeroExtend 64).truncate 16)) 1
      (((bvInsertBits 0 1 (((((lane16 c0 6).zeroExtend 64).truncate 32 <<< 6).zeroExtend 64).truncate 32)
        ((e0_4.zeroExtend 64).truncate 32 >>> 4)).zeroExtend 64).truncate 16)) 2
      (((((lane16 c0 6).zeroExtend 64).truncate 32 >>> 2).zeroExtend 64).truncate 16)).truncate 64).zeroExtend 128)
      ⟨2 * i.val, by omega⟩
    else if h2 : i.val < 8 then lane8 (dup8x16 3329#16) ⟨2 * (i.val - 4), by omega⟩
    else 0#8).truncate 32)
  have hP := pack16x8_trunc32_bytes (fun i =>
    if h : i.val < 4 then lane8 (((shl4 ||| simdIns16 (simdIns16 (simdIns16 (dup4hLow (lane16 c1 0)) 0
      (((((lane16 c0 3).zeroExtend 64).truncate 32 >>> 1 &&& 15#32).zeroExtend 64).truncate 16)) 1
      (((bvInsertBits 0 1 (((((lane16 c0 6).zeroExtend 64).truncate 32 <<< 6).zeroExtend 64).truncate 32)
        ((e0_4.zeroExtend 64).truncate 32 >>> 4)).zeroExtend 64).truncate 16)) 2
      (((((lane16 c0 6).zeroExtend 64).truncate 32 >>> 2).zeroExtend 64).truncate 16)).truncate 64).zeroExtend 128)
      ⟨2 * i.val, by omega⟩
    else if h2 : i.val < 8 then lane8 (dup8x16 3329#16) ⟨2 * (i.val - 4), by omega⟩
    else 0#8)
  rw [hW.1, hW.2.1, hW.2.2.1, hW.2.2.2, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2]
  simp only [show (0 : Fin 16).val < 4 by decide, show (1 : Fin 16).val < 4 by decide,
    show (2 : Fin 16).val < 4 by decide, show (3 : Fin 16).val < 4 by decide, ↓reduceDIte]
  rw [lane8_zext64_even _ 0 0 rfl (by decide), lane8_zext64_even _ 1 1 rfl (by decide),
      lane8_zext64_even _ 2 2 rfl (by decide), lane8_zext64_even _ 3 3 rfl (by decide)]
  simp only [lane16_or_128, hSh0, hSh1, hSh2, hSh3, lane16_simdIns16, lane16_dup4hLow_lt4,
    show (0 : Fin 8).val ≠ 2 by decide, show (0 : Fin 8).val ≠ 1 by decide,
    show (1 : Fin 8).val ≠ 2 by decide, show (3 : Fin 8).val ≠ 2 by decide,
    show (3 : Fin 8).val ≠ 1 by decide, show (3 : Fin 8).val ≠ 0 by decide,
    show (3 : Fin 8).val < 4 by decide, ↓reduceIte, List.cons_append, List.nil_append]
  simp only [List.cons.injEq, and_true, bvInsertBits_0_1_eq,
    zext64_trunc32_16, zext64_trunc32_32, zext64_trunc8_32, zext64_trunc16_32]
  rw [← hc0 0, ← hc0 1, ← hc0 2, ← hc0 3, ← he0, ← hc0 5, ← hc0 6, ← hc0 7,
      ← hc1 0, ← hc1 1, ← hc1 2, ← hc1 3, ← hc1 4, ← hc1 5, ← hc1 6, ← ho1]
  generalize lane16 c0 0 = a0; generalize lane16 c0 1 = a1; generalize lane16 c0 2 = a2; generalize lane16 c0 3 = a3
  generalize lane16 c0 5 = a5; generalize lane16 c0 6 = a6; generalize lane16 c0 7 = a7
  generalize lane16 c1 0 = b0; generalize lane16 c1 1 = b1; generalize lane16 c1 2 = b2; generalize lane16 c1 3 = b3
  generalize lane16 c1 4 = b4; generalize lane16 c1 5 = b5; generalize lane16 c1 6 = b6
  clear hc0 hc1 he0 ho1 c0 c1 shl4 ext0 cst8 hCst hSh0 hSh1 hSh2 hSh3 hW hP
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply BitVec.eq_of_getLsbD_eq; intro q hq
    rcases q with _ | _ | _ | _ | _ | _ | _ | _ | q <;> try omega
    all_goals
      simp [BitVec.truncate_eq_setWidth]

private def ser5SymMap46 : SymId → Option SymVal := fun s => if s == 46 then some (.ptr 1 0) else none

private def ser5Args301 (off vPtr ctPtr x29Ptr : BitVec 64) : List SymVal :=
  [ .val (.int .w64 off), .val (.int .w64 vPtr), .val (.int .w64 ctPtr), .val (.int .w64 x29Ptr),
    .val (.v128 (dup8x16 3329#16)),
    .val (.v128 (dup4x32 0x001fffe0#32)),
    .val (.v128 160963658725094870944756432904323103#128),
    .val (.v128 ((0x0005000300010004#64).zeroExtend 128)),
    .val (.v128 (dup4x32 10321340#32)),
    .val (.v128 (dup4x32 1664#32)) ]

private def ser5Step301a (vB off ctPtr x29Ptr : BitVec 64) (vSl : List (BitVec 8)) (v0 v1 : BitVec 128) :=
  let bufV : ExtBuf :=
    { base := vB, len := 32, dq := .full, initBs := some vSl,
      chunk16 := some (fun k => if k == 0 then some v0 else if k == 1 then some v1 else none) }
  let sargs : List SymVal :=
    [ .val (.int .w64 off), .ptr 0 16, .val (.int .w64 ctPtr), .val (.int .w64 x29Ptr),
      .val (.v128 (dup8x16 3329#16)),
      .val (.v128 (dup4x32 0x001fffe0#32)),
      .val (.v128 160963658725094870944756432904323103#128),
      .val (.v128 ((0x0005000300010004#64).zeroExtend 128)),
      .val (.v128 (dup4x32 10321340#32)),
      .val (.v128 (dup4x32 1664#32)) ]
  stepExtOpsFast (fun _ => none) (fun _ => none) ((kyberBlk 301).ops.take 6) sargs.reverse [bufV]

private theorem ser5Step301a_eq (vB off ctPtr x29Ptr : BitVec 64) (vSl : List (BitVec 8)) (v0 v1 : BitVec 128) :
    ser5Step301a vB off ctPtr x29Ptr vSl v0 v1 =
      some ([ .val (.v128 v1), .ptr 0 16, .val (.int .w64 16#64),
              .val (.v128 v0), .ptr 0 0, .val (.int .w64 18446744073709551600#64) ] ++
            ([ .val (.int .w64 off), .ptr 0 16, .val (.int .w64 ctPtr), .val (.int .w64 x29Ptr),
               .val (.v128 (dup8x16 3329#16)),
               .val (.v128 (dup4x32 0x001fffe0#32)),
               .val (.v128 160963658725094870944756432904323103#128),
               .val (.v128 ((0x0005000300010004#64).zeroExtend 128)),
               .val (.v128 (dup4x32 10321340#32)),
               .val (.v128 (dup4x32 1664#32)) ] : List SymVal).reverse,
        [{ base := vB, len := 32, dq := .full, initBs := some vSl,
           chunk16 := some (fun k => if k == 0 then some v0 else if k == 1 then some v1 else none) }]) := by
  rfl

private def ser5Step301b302 (ctWinB off vPtr ctPtr x29Ptr : BitVec 64)
    (ctWin : List (BitVec 8)) (v0 v1 : BitVec 128) :=
  let bufCt : ExtBuf := { base := ctWinB, len := 1418, dq := .full, initBs := some ctWin }
  let senv7 : List SymVal :=
    [ .ptr 0 0, .val (.v128 v1), .val (.int .w64 vPtr), .val (.int .w64 16#64),
      .val (.v128 v0), .val (.int .w64 (vPtr - 16#64)), .val (.int .w64 18446744073709551600#64) ] ++
    (ser5Args301 off vPtr ctPtr x29Ptr).reverse
  (stepExtOpsFast (fun _ => none) (fun _ => none) ((kyberBlk 301).ops.drop 7) senv7 [bufCt]).bind fun (e1, bs1) =>
  let a302 := [110, 59, 60, 108, 106, 124, 66, 123, 122, 121, 120, 67, 119, 0, 10, 118, 101, 117, 44, 1, 5, 9, 62, 21, 69].map (symEnvGet e1)
  (stepExtOpsFast (fun _ => none) (fun _ => none) (kyberBlk 302).ops a302.reverse bs1).bind fun (e2, bs2) =>
  match bs2 with
  | [sb0] =>
      let c := sb0.cache1
      some (symEnvGet e2 0,
        [97, 96, 95, 93, 92, 91, 90, 88, 85, 83].map (symEnvGet e2),
        [93].map (symEnvGet e2),
        sb0.base, sb0.len, sb0.dq, sb0.initBs,
        disjointAll sb0.dirty 0 1408,
        [lookupNat c 1408, lookupNat c 1409, lookupNat c 1410, lookupNat c 1411, lookupNat c 1412,
         lookupNat c 1413, lookupNat c 1414, lookupNat c 1415, lookupNat c 1416, lookupNat c 1417])
  | _ => none

set_option maxRecDepth 4096 in
private theorem ser5Step301b302_eq (ctWinB off vPtr ctPtr x29Ptr : BitVec 64)
    (ctWin : List (BitVec 8)) (v0 v1 : BitVec 128) :
    ser5Step301b302 ctWinB off vPtr ctPtr x29Ptr ctWin v0 v1 =
      some (.val (.bool (!((off + 10#64) - 160#64 == 0#64))),
        ser5Args301 (off + 10#64) (vPtr + 32#64) ctPtr x29Ptr,
        [.val (.int .w64 x29Ptr)],
        ctWinB, 1418, .full, some ctWin, true,
        (hwSer5Core (hwCompress5Vec v0) (hwCompress5Vec v1)
          (lane16 (hwCompress5Even v0) 4) (lane16 (hwCompress5Odd v1) 6)).map some) := by
  rfl

private theorem ser5_cond_eq {c : Nat} (hc : c < 16) :
    (!((BitVec.ofNat 64 (10 * c) + 10#64) - 160#64 == 0#64)) = decide (c + 1 < 16) := by
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c <;> try omega
  all_goals decide

private theorem b301_ops_split :
    (kyberBlk 301).ops =
      (kyberBlk 301).ops.take 6 ++ [Op.pure (.bin .add .w64) [13, 15]] ++ (kyberBlk 301).ops.drop 7 := by
  decide +kernel

private theorem step_b300_to_b303
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {dq46 : Dfrac} {stack : List (BitVec 8)} {v16 : Poly16} {rs : RegEnv} {F : SepProp}
    (hLen : stack.length = 32992)
    (hV : (stack.drop 30944).take 512 = poly16ToBytes v16)
    (hCont : ∀ (stack' : List (BitVec 8)),
      stack'.length = 32992 →
      (stack'.drop 24560).take 160 = ct2Ser5Bytes v16 →
      (∀ lo n, (lo + n ≤ 24560 ∨ (24720 ≤ lo ∧ lo + n ≤ 32992)) →
        (stack'.drop lo).take n = (stack.drop lo).take n) →
      (ptsTo (ab 0) .full stack' ∗ ptsTo (envCtx.symAddr 46) dq46 cst8_off150Atom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 303 [.int .w64 (ab 0 + 33056#64)] rs) :
    (ptsTo (ab 0) .full stack ∗ ptsTo (envCtx.symAddr 46) dq46 cst8_off150Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 300 [.int .w64 (ab 0 + 33056#64)] rs := by
  -- Step 1: b300 -> b301
  let bases300 : Nat → BitVec 64 := fun i => match i with | 0 => ab 0 | _ => envCtx.symAddr 46
  let buf300_0 : ExtBuf := { base := ab 0, len := 32992, dq := .full, initBs := some stack }
  let buf300_1 : ExtBuf :=
    { base := envCtx.symAddr 46, len := 8, dq := dq46,
      constBytes := some cst8_off150Atom.bytes,
      cache8 := [(0, 0x0005000300010004#64)] }
  have h300Dq : stepExtBlock ser5SymMap46 prepAllocaMap 300 [.val (.int .w64 (ab 0 + 33056#64))]
      [buf300_0, buf300_1] =
      some (301,
        [ .val (.int .w64 0#64), .ptr 0 30960, .ptr 0 23152, .val (.int .w64 (ab 0 + 33056#64)),
          .val (.v128 (dup8x16 3329#16)),
          .val (.v128 (dup4x32 0x001fffe0#32)),
          .val (.v128 160963658725094870944756432904323103#128),
          .val (.v128 ((0x0005000300010004#64).zeroExtend 128)),
          .val (.v128 (dup4x32 10321340#32)),
          .val (.v128 (dup4x32 1664#32)) ],
        [buf300_0, buf300_1]) := rfl
  have hMatch300 : ExtBufsMatch [buf300_0, buf300_1]
      [.init (ab 0) .full stack, .init (envCtx.symAddr 46) dq46 cst8_off150Atom.bytes] := by
    refine extBufsMatch_cons ?_ (extBufsMatch_cons ?_ extBufsMatch_nil)
    · have hM := ExtBuf.Matches.init_stack (base := ab 0) (bs := stack) (ch := none) (w32 := none)
        (by omega) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      rwa [hLen] at hM
    · refine ⟨cst8_off150Atom.bytes, rfl, cst8_off150_bytes_len, by dsimp only [buf300_1]; decide,
        (fun cb h => by cases h; rfl),
        (fun _ h => by cases h),
        (fun _ _ h => by cases h),
        (fun off v h => by
          simp only [buf300_1, lookupNat] at h
          split at h
          · rename_i heq; have ho := Nat.eq_of_beq_eq_true heq; subst ho; cases h
            exact ⟨rfl, by dsimp only [buf300_1]; decide,
              by rw [List.drop_zero, List.take_of_length_le (by rw [cst8_off150_bytes_len])]; exact cst8_off150_bytes_eq⟩
          · cases h),
        (fun _ _ h => by cases h),
        (fun _ _ _ h => by cases h),
        (fun _ _ _ h => by cases h),
        (fun _ _ _ h => by cases h)⟩
  have hReach300 : BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
      (fun out m' =>
        out = .jump 301 ((ser5Args301 0#64 (ab 0 + 30960#64) (ab 0 + 23152#64) (ab 0 + 33056#64)).map (SymVal.eval bases300)) rs ∧
        ExtBufsMatch [buf300_0, buf300_1] m')
      300 [.int .w64 (ab 0 + 33056#64)] rs
      [.init (ab 0) .full stack, .init (envCtx.symAddr 46) dq46 cst8_off150Atom.bytes] arm64BufRawSem := by
    refine bufReaches_of_stepExtBlock (bases := bases300) (kyberBlk_lookup (by decide))
      (fun i sb hi => by cases i with | zero => simp [buf300_0] at hi; subst hi; rfl | succ i' => cases i' with | zero => simp [buf300_1] at hi; subst hi; rfl | succ _ => simp at hi)
      (fun s sv hs => by
        unfold ser5SymMap46 at hs; split at hs <;> cases hs
        rename_i heq; rw [Nat.eq_of_beq_eq_true heq]; rfl)
      (fun slot sv hs => by unfold prepAllocaMap at hs; cases slot <;> cases hs; rfl)
      h300Dq hMatch300 (fun m' hM' => BufReaches.done _ _ _ _ ⟨by simp [ser5Args301, SymVal.eval, bases300], hM'⟩)
  refine Entails.trans (Q := interpBufMem arm64V4Arch.logic
      [.init (ab 0) .full stack, .init (envCtx.symAddr 46) dq46 cst8_off150Atom.bytes] ∗ F)
    (by simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]; sep_perm) ?_
  refine arm64WpPromotedBlock_of_bufReaches kyberEncV5_keptPlan_valid
    (bufReaches_keptAllocaPlan hReach300) ?_ (fun _ _ _ h => by cases h.1)
  intro _ _ _ m301 ⟨hJ300, hM301⟩; cases hJ300
  rcases extBufsMatch_cons_elim hM301 with ⟨cS, mr1, rfl, hMcS, hMr1⟩
  rcases extBufsMatch_cons_elim hMr1 with ⟨cR, mr2, rfl, hMcR, hMr2⟩
  have hNil301 := extBufsMatch_nil_elim hMr2; subst hNil301
  have hCSEq : cS = .init (ab 0) .full stack := by
    rcases hMcS with ⟨bs', rfl, hBL, _, _, hI, _, _, _, _, _, _⟩
    dsimp only [buf300_0] at hBL
    congr 1; apply List.ext_getElem?; intro idx
    by_cases hi : idx < 32992
    · exact hI stack rfl idx hi (fun _ hp => by cases hp)
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [hLen]; omega)]
  have hCREq : cR = .init (envCtx.symAddr 46) dq46 cst8_off150Atom.bytes := by
    rcases hMcR with ⟨bs', rfl, _, _, hConst, _⟩
    congr 1; exact hConst _ rfl
  subst hCSEq hCREq
  simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]
  -- Step 2: 16-iter Compress5 + Serialize5 loop on b301..b302
  let ser5Chunk : Nat → List (BitVec 8) := fun c =>
    byteEncodeChunkVec 5
      (neonCompress8h 5 (PolyVec128 v16 ⟨2 * (c % 16), by omega⟩))
      (neonCompress8h 5 (PolyVec128 v16 ⟨2 * (c % 16) + 1, by omega⟩))
  have hChunkLen : ∀ j, (ser5Chunk j).length = 10 := fun _ => byteEncodeChunkVec_length 5 _ _
  let outerF := ptsTo (envCtx.symAddr 46) dq46 cst8_off150Atom.bytes ∗ F
  let Inv : Nat → List Val → RegEnv → SepProp := fun rem args regs =>
    sepExists fun c : Fin 16 => sepExists fun curStack : List (BitVec 8) =>
      ⌜rem = 16 - c.val ∧
        regs = rs ∧
        curStack.length = 32992 ∧
        args = (ser5Args301 (BitVec.ofNat 64 (10 * c.val))
          (ab 0 + BitVec.ofNat 64 (30960 + 32 * c.val))
          (ab 0 + 23152#64) (ab 0 + 33056#64)).map (SymVal.eval bases300) ∧
        (curStack.drop 24560).take (10 * c.val) = chunkPrefixBytes ser5Chunk c.val ∧
        (∀ lo n, (lo + n ≤ 24560 ∨ (24720 ≤ lo ∧ lo + n ≤ 32992)) →
          (curStack.drop lo).take n = (stack.drop lo).take n)⌝ ∗
      ptsTo (ab 0) .full curStack ∗ outerF
  have hLoop : ∀ rem args regs, Inv rem args regs ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 301 args regs := by
    refine arm64WpPromotedBlock_loop_nat 301 Inv fun rem args regs ih => ?_
    refine sepExists_elim fun ⟨c, hc⟩ => sepExists_elim fun curStack =>
      pure_sepConj_elim_left fun ⟨hRem, hRegs, hCurL, hArgs, hPref, hCurPres⟩ => ?_
    dsimp only at hRem hArgs hPref
    subst hRem hArgs; subst regs
    let ctWinOff := 23152 + 10 * c
    let vOff := 30944 + 32 * c
    let ctWinB := ab 0 + BitVec.ofNat 64 ctWinOff
    let vB := ab 0 + BitVec.ofNat 64 vOff
    let ctWin := (curStack.drop ctWinOff).take 1418
    let vSl := (curStack.drop vOff).take 32
    have hCtWinL : ctWin.length = 1418 := by simp [ctWin, hCurL]; omega
    have hVSlL : vSl.length = 32 := by simp [vSl, hCurL]; omega
    let v0 := PolyVec128 v16 ⟨2 * c, by omega⟩
    let v1 := PolyVec128 v16 ⟨2 * c + 1, by omega⟩
    have hSpS := ptsTo_split_disjoint2 (ab 0) curStack ctWinOff 1418 vOff 32 (by omega) (by omega) (by omega)
    let splitF :=
      ptsTo (ab 0) .full (curStack.take ctWinOff) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (ctWinOff + 1418)) .full ((curStack.drop (ctWinOff + 1418)).take (vOff - (ctWinOff + 1418))) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (vOff + 32)) .full (curStack.drop (vOff + 32)) ∗ outerF
    have hV0Eq : (vSl.drop 0).take 16 = Val.encodeLE .w128 (.v128 v0) := by
      have h1 : (vSl.drop 0).take 16 = (curStack.drop (30944 + 16 * (2 * c))).take 16 := by
        simp only [vSl, vOff, List.drop_zero, List.take_take, Nat.min_eq_left (by decide : 16 ≤ 32)]
        congr 2; omega
      rw [h1, hCurPres (30944 + 16 * (2 * c)) 16 (by omega)]
      have h2 : (stack.drop (30944 + 16 * (2 * c))).take 16 = ((poly16ToBytes v16).drop (16 * (2 * c))).take 16 := by
        rw [← hV, List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
      rw [h2]; exact poly16ToBytes_chunk16 v16 ⟨2 * c, by omega⟩
    have hV1Eq : (vSl.drop 16).take 16 = Val.encodeLE .w128 (.v128 v1) := by
      have h1 : (vSl.drop 16).take 16 = (curStack.drop (30944 + 16 * (2 * c + 1))).take 16 := by
        simp only [vSl, vOff, List.drop_take, List.take_take, Nat.min_eq_left (by decide : 16 ≤ 32 - 16), List.drop_drop]
        congr 2; omega
      rw [h1, hCurPres (30944 + 16 * (2 * c + 1)) 16 (by omega)]
      have h2 : (stack.drop (30944 + 16 * (2 * c + 1))).take 16 = ((poly16ToBytes v16).drop (16 * (2 * c + 1))).take 16 := by
        rw [← hV, List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
      rw [h2]; exact poly16ToBytes_chunk16 v16 ⟨2 * c + 1, by omega⟩
    -- Enter b301 via wpPromotedBlock_step_blk_eq, run take 6 on bufV, op 6 pure, then drop 7 + b302 on bufCt
    refine Entails.trans ?_ (wpPromotedBlock_step_blk_eq arm64V4Arch envCtx cfg ab (fun o _ => onExit o)
      (arm64WpSyscall_frame_l .erased cfg _) mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
      kyberEncV5_keptPlan_valid post tailPost 301 (blk := kyberBlk 301) (kyberBlk_lookup (by decide))
      (promoteBlock_ops_empty (keptAllocaPlan 32992) 301 (kyberBlk 301) rfl rfl) _ rs)
    rw [b301_ops_split, List.append_assoc, List.map_append]
    let basesA : Nat → BitVec 64 := fun _ => vB
    let bufV : ExtBuf :=
      { base := vB, len := 32, dq := .full, initBs := some vSl,
        chunk16 := some (fun k => if k == 0 then some v0 else if k == 1 then some v1 else none) }
    let sargsA : List SymVal :=
      [ .val (.int .w64 (BitVec.ofNat 64 (10 * c))), .ptr 0 16,
        .val (.int .w64 (ab 0 + 23152#64)), .val (.int .w64 (ab 0 + 33056#64)),
        .val (.v128 (dup8x16 3329#16)), .val (.v128 (dup4x32 0x001fffe0#32)),
        .val (.v128 160963658725094870944756432904323103#128),
        .val (.v128 ((0x0005000300010004#64).zeroExtend 128)),
        .val (.v128 (dup4x32 10321340#32)), .val (.v128 (dup4x32 1664#32)) ]
    have hVAdd16 : vB + 16#64 = ab 0 + BitVec.ofNat 64 (30960 + 32 * c) :=
      bv64_add_ofNat_eq (ab 0) vOff 16 (30960 + 32 * c) (by dsimp only [vOff]; omega)
    have hSargsAEq : sargsA.reverse.map (SymVal.eval basesA) =
        ((ser5Args301 (BitVec.ofNat 64 (10 * c)) (ab 0 + BitVec.ofNat 64 (30960 + 32 * c))
          (ab 0 + 23152#64) (ab 0 + 33056#64)).map (SymVal.eval bases300)).reverse := by
      rw [← List.map_reverse]; simp [sargsA, ser5Args301, SymVal.eval, basesA, bases300, hVAdd16]
    have hMatchV : ExtBufsMatch [bufV] [.init vB .full vSl] := by
      refine extBufsMatch_cons ?_ extBufsMatch_nil
      have hM := ExtBuf.Matches.init_stack (base := vB) (bs := vSl) (ch := bufV.chunk16) (w32 := none)
        (by omega) ?_ (fun _ _ _ h => by cases h)
      · rwa [hVSlL] at hM
      · intro f k v hf hv _; cases hf
        cases k with
        | zero => simp at hv; subst hv; exact hV0Eq
        | succ k' => cases k' with
          | zero => simp at hv; subst hv; exact hV1Eq
          | succ _ => simp at hv
    have hRunA : stepExtOpsFast (fun _ => none) (fun _ => none) ((kyberBlk 301).ops.take 6) sargsA.reverse [bufV] =
        some ([ .val (.v128 v1), .ptr 0 16, .val (.int .w64 16#64),
                .val (.v128 v0), .ptr 0 0, .val (.int .w64 18446744073709551600#64) ] ++ sargsA.reverse,
              [bufV]) :=
      ser5Step301a_eq vB (BitVec.ofNat 64 (10 * c)) (ab 0 + 23152#64) (ab 0 + 33056#64) vSl v0 v1
    have hPreA : (ptsTo (ab 0) .full curStack ∗ outerF) ⊢
        (interpBufMem arm64V4Arch.logic [.init vB .full vSl] ∗ (ptsTo ctWinB .full ctWin ∗ splitF)) := by
      simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]
      rw [hSpS]; dsimp only [splitF, ctWinB, ctWin, vB, vSl]; sep_perm
    refine Entails.trans hPreA ?_
    rw [← hSargsAEq]
    refine arm64WpFuncM_of_stepExtOpsFast (symMap := fun _ => none)
      (fun i sb hi => by cases i with | zero => simp [bufV] at hi; subst hi; rfl | succ _ => simp at hi)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      hRunA hMatchV fun mA hMA => ?_
    rcases extBufsMatch_cons_elim hMA with ⟨cV', mrA, rfl, hMcV', hMrA⟩
    have hNilA := extBufsMatch_nil_elim hMrA; subst hNilA
    have hCVEq : cV' = .init vB .full vSl := by
      rcases hMcV' with ⟨bs', rfl, hBL, _, _, hI, _, _, _, _, _, _⟩
      dsimp only [bufV] at hBL
      congr 1; apply List.ext_getElem?; intro idx
      by_cases hi : idx < 32
      · exact hI vSl rfl idx hi (fun _ hp => by cases hp)
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    subst hCVEq
    -- Evaluate op 6: ctPtr + off = ctWinB
    rw [List.cons_append, List.nil_append, List.map_cons]
    dsimp only [evalPromotedOps, evalCorePureOp, evalBinOp, argAt, envGetList, envGet]
    have hCtAdd : (ab 0 + 23152#64) + BitVec.ofNat 64 (10 * c) = ctWinB :=
      bv64_add_ofNat_eq (ab 0) 23152 (10 * c) ctWinOff rfl
    have hVSub16 : (ab 0 + BitVec.ofNat 64 (30960 + 32 * c)) - 16#64 = vB := by
      rw [← hVAdd16]; bv_solve
    let basesB : Nat → BitVec 64 := fun _ => ctWinB
    let senv7 : List SymVal :=
      [ .ptr 0 0, .val (.v128 v1), .val (.int .w64 (ab 0 + BitVec.ofNat 64 (30960 + 32 * c))),
        .val (.int .w64 16#64), .val (.v128 v0), .val (.int .w64 ((ab 0 + BitVec.ofNat 64 (30960 + 32 * c)) - 16#64)),
        .val (.int .w64 18446744073709551600#64) ] ++
      (ser5Args301 (BitVec.ofNat 64 (10 * c)) (ab 0 + BitVec.ofNat 64 (30960 + 32 * c))
        (ab 0 + 23152#64) (ab 0 + 33056#64)).reverse
    have hEnv7Eq : senv7.map (SymVal.eval basesB) =
        Val.int .w64 ((ab 0 + 23152#64) + BitVec.ofNat 64 (10 * c)) ::
        ([ SymVal.val (.v128 v1), .ptr 0 16, .val (.int .w64 16#64),
           .val (.v128 v0), .ptr 0 0, .val (.int .w64 18446744073709551600#64) ] ++ sargsA.reverse).map (SymVal.eval basesA) := by
      simp [senv7, sargsA, ser5Args301, SymVal.eval, basesA, basesB, hCtAdd, hVAdd16, hVSub16]
    let bufCt : ExtBuf := { base := ctWinB, len := 1418, dq := .full, initBs := some ctWin }
    have hMatchCt : ExtBufsMatch [bufCt] [.init ctWinB .full ctWin] := by
      refine extBufsMatch_cons ?_ extBufsMatch_nil
      have hM := ExtBuf.Matches.init_stack (base := ctWinB) (bs := ctWin) (ch := none) (w32 := none)
        (by omega) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      rwa [hCtWinL] at hM
    have hStepB := ser5Step301b302_eq ctWinB (BitVec.ofNat 64 (10 * c))
      (ab 0 + BitVec.ofNat 64 (30960 + 32 * c)) (ab 0 + 23152#64) (ab 0 + 33056#64) ctWin v0 v1
    dsimp only [ser5Step301b302] at hStepB
    cases hRun1 : stepExtOpsFast (fun _ => none) (fun _ => none) ((kyberBlk 301).ops.drop 7) senv7 [bufCt] with
    | none => rw [hRun1] at hStepB; cases hStepB
    | some p1 =>
        rcases p1 with ⟨e1, bs1⟩
        rw [hRun1, Option.bind_some] at hStepB
        let a302 := [110, 59, 60, 108, 106, 124, 66, 123, 122, 121, 120, 67, 119, 0, 10, 118, 101, 117, 44, 1, 5, 9, 62, 21, 69].map (symEnvGet e1)
        cases hRun2 : stepExtOpsFast (fun _ => none) (fun _ => none) (kyberBlk 302).ops a302.reverse bs1 with
        | none => rw [hRun2] at hStepB; cases hStepB
        | some p2 =>
            rcases p2 with ⟨e2, bs2⟩
            rw [hRun2, Option.bind_some] at hStepB
            cases bs2 with
            | nil => cases hStepB
            | cons sbCt rCt => cases rCt with
              | cons _ _ => cases hStepB
              | nil =>
                  simp only [Option.some.injEq, Prod.mk.injEq] at hStepB
                  rcases hStepB with ⟨hCond, hBackA, hExitA, hSbB, hSbL, hSbDq, hSbI, hSbD, hBytes⟩
                  have hPreB : (interpBufMem arm64V4Arch.logic [.init vB .full vSl] ∗ (ptsTo ctWinB .full ctWin ∗ splitF)) ⊢
                      (interpBufMem arm64V4Arch.logic [.init ctWinB .full ctWin] ∗ (ptsTo vB .full vSl ∗ splitF)) := by
                    simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]; sep_perm
                  refine Entails.trans hPreB ?_
                  change _ ⊢ arm64WpFuncM envCtx cfg onExit _ _
                    (evalPromotedOps envCtx.symAddr ab cfg.tlsBase
                      (((kyberBlk 301).ops.drop 7).map .orig ++ [])
                      (Val.int .w64 ((ab 0 + 23152#64) + BitVec.ofNat 64 (10 * c)) ::
                        ([ SymVal.val (.v128 v1), .ptr 0 16, .val (.int .w64 16#64),
                           .val (.v128 v0), .ptr 0 0, .val (.int .w64 18446744073709551600#64) ] ++ sargsA.reverse).map (SymVal.eval basesA))
                      rs _)
                  rw [← hEnv7Eq]
                  have hBasesB : ∀ i sb, [bufCt][i]? = some sb → sb.base = basesB i := fun i sb hi => by
                    cases i with | zero => simp [bufCt] at hi; subst hi; rfl | succ _ => simp at hi
                  refine arm64WpFuncM_of_stepExtOpsFast (symMap := fun _ => none) hBasesB (fun _ _ h => by cases h)
                    (fun _ _ h => by cases h)
                    hRun1 hMatchCt fun m1 hM1 => ?_
                  have hTerm301 : (kyberBlk 301).term =
                      .br 302 [110, 59, 60, 108, 106, 124, 66, 123, 122, 121, 120, 67, 119, 0, 10, 118, 101, 117, 44, 1, 5, 9, 62, 21, 69] := rfl
                  simp only [evalPromotedOps, hTerm301, evalPromotedTerm, envGetList_map_ext]
                  rw [arm64WpFuncM_ret]
                  have hBases1 := stepExtOpsFast_bases hBasesB hRun1
                  have hTerm302 : (kyberBlk 302).term =
                      .condBr 0 301 [97, 96, 95, 93, 92, 91, 90, 88, 85, 83] 303 [93] := rfl
                  have hReach302 : BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
                      (fun out m' =>
                        out = (if !((BitVec.ofNat 64 (10 * c) + 10#64) - 160#64 == 0#64)
                          then .jump 301 (([97, 96, 95, 93, 92, 91, 90, 88, 85, 83].map (symEnvGet e2)).map (SymVal.eval basesB)) rs
                          else .jump 303 (([93].map (symEnvGet e2)).map (SymVal.eval basesB)) rs) ∧
                        ExtBufsMatch [sbCt] m')
                      302 (a302.map (SymVal.eval basesB)) rs m1 arm64BufRawSem :=
                    bufReaches_condBr_of_stepExtOpsFast (kyberBlk_lookup (by decide)) hTerm302
                      hBases1 (fun _ _ h => by cases h) (fun _ _ h => by cases h)
                      hRun2 (by rw [hCond]; rfl) hM1
                      (fun m' hM' => by split <;> exact BufReaches.done _ _ _ _ ⟨by simp_all, hM'⟩)
                  refine arm64WpPromotedBlock_of_bufReaches kyberEncV5_keptPlan_valid
                    (bufReaches_keptAllocaPlan hReach302) ?_ (fun _ _ _ h => by rcases h with ⟨h1, _⟩; split at h1 <;> cases h1)
                  intro _ _ _ m2 ⟨hJ2, hM2⟩
                  rcases extBufsMatch_cons_elim hM2 with ⟨cCt', mr2, rfl, hMcCt', hMr2⟩
                  have hNil2 := extBufsMatch_nil_elim hMr2; subst hNil2
                  let ch10 := ser5Chunk c
                  have hCh10Eq : hwSer5Core (hwCompress5Vec v0) (hwCompress5Vec v1)
                      (lane16 (hwCompress5Even v0) 4) (lane16 (hwCompress5Odd v1) 6) = ch10 := by
                    rw [hwSer5Core_eq _ _ _ _ (lane16_hwCompress5Vec_mask v0) (lane16_hwCompress5Vec_mask v1)
                          (lane16_hwCompress5Even_4 v0) (lane16_hwCompress5Odd_6 v1),
                        neonSerialize5Bytes_eq, hwCompress5Vec_eq_neonCompress8h, hwCompress5Vec_eq_neonCompress8h]
                    dsimp only [ch10, ser5Chunk, v0, v1]
                    simp only [Nat.mod_eq_of_lt hc]
                  rw [hCh10Eq] at hBytes
                  have hCCtEq : cCt' = .init ctWinB .full (updateSlice ctWin 1408 ch10) := by
                    have hCopy := hMcCt'
                    rcases hMcCt' with ⟨bs', rfl, hBL, _, _, hI, _, _, hC1, _, _, _⟩
                    rw [hSbB, hSbDq]; rw [hSbL] at hBL
                    have hCh10L : ch10.length = 10 := hChunkLen c
                    congr 1; apply List.ext_getElem?; intro idx
                    by_cases h1408 : idx < 1408
                    · have hPres0 := hI ctWin hSbI idx (by rw [hSbL]; omega) fun p hp => by
                        have := disjointAll_true_iff.mp hSbD p hp; omega
                      rw [hPres0, updateSlice_getElem?_outside (by omega) (by omega)]
                    · by_cases h1418 : idx < 1418
                      · rw [updateSlice_getElem?_inside (by omega) (by omega)]
                        have hLk := congrArg (fun l => l[idx - 1408]?) hBytes
                        rw [List.getElem?_map, List.getElem?_eq_getElem (by omega : idx - 1408 < ch10.length), Option.map_some] at hLk
                        have hListLk : [lookupNat sbCt.cache1 1408, lookupNat sbCt.cache1 1409,
                            lookupNat sbCt.cache1 1410, lookupNat sbCt.cache1 1411,
                            lookupNat sbCt.cache1 1412, lookupNat sbCt.cache1 1413,
                            lookupNat sbCt.cache1 1414, lookupNat sbCt.cache1 1415,
                            lookupNat sbCt.cache1 1416, lookupNat sbCt.cache1 1417][idx - 1408]? =
                            some (lookupNat sbCt.cache1 idx) := by
                          match hq : idx - 1408 with
                          | 0 => have : idx = 1408 := by omega
                                 subst this; rfl
                          | 1 => have : idx = 1409 := by omega
                                 subst this; rfl
                          | 2 => have : idx = 1410 := by omega
                                 subst this; rfl
                          | 3 => have : idx = 1411 := by omega
                                 subst this; rfl
                          | 4 => have : idx = 1412 := by omega
                                 subst this; rfl
                          | 5 => have : idx = 1413 := by omega
                                 subst this; rfl
                          | 6 => have : idx = 1414 := by omega
                                 subst this; rfl
                          | 7 => have : idx = 1415 := by omega
                                 subst this; rfl
                          | 8 => have : idx = 1416 := by omega
                                 subst this; rfl
                          | 9 => have : idx = 1417 := by omega
                                 subst this; rfl
                          | _ + 10 => omega
                        rw [hListLk] at hLk
                        have hLk' := Option.some.inj hLk
                        rw [List.getElem?_eq_getElem (by omega : idx - 1408 < ch10.length)]
                        exact (hC1 idx _ hLk').2
                      · rw [List.getElem?_eq_none (by omega),
                            List.getElem?_eq_none (by rw [updateSlice_length (by omega), hCtWinL]; omega)]
                  subst hCCtEq
                  let nextStack := updateSlice curStack (24560 + 10 * c) ch10
                  have hCh10L : ch10.length = 10 := hChunkLen c
                  have hNextSL : nextStack.length = 32992 := by rw [updateSlice_length (by omega), hCurL]
                  have hMergeStack : (ptsTo ctWinB .full (updateSlice ctWin 1408 ch10) ∗ ptsTo vB .full vSl ∗ splitF) ⊢
                      (ptsTo (ab 0) .full nextStack ∗ outerF) := by
                    have hUL : (updateSlice ctWin 1408 ch10).length = 1418 := by
                      rw [updateSlice_length (by omega), hCtWinL]
                    have hM := ptsTo_merge_disjoint2 (ab 0) curStack (updateSlice ctWin 1408 ch10) vSl ctWinOff vOff
                      (by omega) (by omega) (by omega)
                    simp only [hUL, hVSlL] at hM
                    have hUpdS : updateSlice (updateSlice curStack ctWinOff (updateSlice ctWin 1408 ch10)) vOff vSl = nextStack := by
                      have hVId : ∀ bs : List (BitVec 8), bs.length = 32992 → (bs.drop vOff).take 32 = vSl →
                          updateSlice bs vOff vSl = bs := fun bs hBL hEq => by
                        have hD : bs.drop (vOff + 32) = (bs.drop vOff).drop 32 := by
                          rw [List.drop_drop]
                        dsimp only [updateSlice]
                        rw [hVSlL, ← hEq, List.append_assoc, hD, List.take_append_drop, List.take_append_drop]
                      have hInnerL : (updateSlice curStack ctWinOff (updateSlice ctWin 1408 ch10)).length = 32992 := by
                        rw [updateSlice_length (by omega), hCurL]
                      have hInnerV : ((updateSlice curStack ctWinOff (updateSlice ctWin 1408 ch10)).drop vOff).take 32 = vSl := by
                        rw [updateSlice_slice_disjoint (by omega) (by omega)]
                      rw [hVId _ hInnerL hInnerV]
                      apply List.ext_getElem?; intro i
                      by_cases hi : i < 32992
                      · by_cases hIn : 24560 + 10 * c ≤ i ∧ i < 24560 + 10 * c + 10
                        · have h1 : (updateSlice curStack ctWinOff (updateSlice ctWin 1408 ch10))[i]? =
                              (updateSlice ctWin 1408 ch10)[i - ctWinOff]? :=
                            updateSlice_getElem?_inside (by omega) (by omega)
                          have h2 : (updateSlice ctWin 1408 ch10)[i - ctWinOff]? = ch10[i - (24560 + 10 * c)]? := by
                            rw [updateSlice_getElem?_inside (by omega) (by omega)]
                            rw [show i - ctWinOff - 1408 = i - (24560 + 10 * c) by omega]
                          have h3 : nextStack[i]? = ch10[i - (24560 + 10 * c)]? :=
                            updateSlice_getElem?_inside (by omega) (by omega)
                          rw [h1, h2, h3]
                        · have hR : nextStack[i]? = curStack[i]? :=
                            updateSlice_getElem?_outside (by omega) (by omega)
                          rw [hR]
                          by_cases hWin : ctWinOff ≤ i ∧ i < ctWinOff + 1418
                          · rw [updateSlice_getElem?_inside (by omega) (by omega),
                                updateSlice_getElem?_outside (by omega) (by omega)]
                            simp only [ctWin, List.getElem?_take_of_lt (by omega : i - ctWinOff < 1418), List.getElem?_drop]
                            congr 1; omega
                          · exact updateSlice_getElem?_outside (by omega) (by omega)
                      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
                    rw [hUpdS] at hM
                    rw [← hM]; dsimp only [splitF, ctWinB, vB]; sep_perm
                  have hNextPref : (nextStack.drop 24560).take (10 * (c + 1)) = chunkPrefixBytes ser5Chunk (c + 1) := by
                    rw [chunkPrefixBytes_succ]
                    have hSp10 : (nextStack.drop 24560).take (10 * (c + 1)) =
                        (nextStack.drop 24560).take (10 * c) ++ (nextStack.drop (24560 + 10 * c)).take 10 := by
                      rw [show 10 * (c + 1) = 10 * c + 10 by omega,
                          ← List.take_append_drop (10 * c) ((nextStack.drop 24560).take (10 * c + 10)),
                          List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.drop_drop]
                      congr 2; omega
                    rw [hSp10, updateSlice_slice_disjoint (by omega) (by omega), hPref,
                        updateSlice_slice_eq hCh10L (by omega)]
                  have hNextPres : ∀ lo n, (lo + n ≤ 24560 ∨ (24720 ≤ lo ∧ lo + n ≤ 32992)) →
                      (nextStack.drop lo).take n = (stack.drop lo).take n := fun lo n hR => by
                    rw [updateSlice_slice_disjoint (by omega) (by rw [hCh10L]; rcases hR with h | ⟨h1, h2⟩ <;> omega)]
                    exact hCurPres lo n hR
                  rw [hBackA, hExitA, ser5_cond_eq hc] at hJ2
                  simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]
                  by_cases hlt : c + 1 < 16
                  · simp only [hlt, decide_true, ↓reduceIte] at hJ2; cases hJ2
                    have hOff10 : BitVec.ofNat 64 (10 * c) + 10#64 = BitVec.ofNat 64 (10 * (c + 1)) := by
                      rw [show (10#64 : BitVec 64) = BitVec.ofNat 64 10 from rfl, ← BitVec.ofNat_add,
                          show 10 * c + 10 = 10 * (c + 1) by omega]
                    have hV32 : (ab 0 + BitVec.ofNat 64 (30960 + 32 * c)) + 32#64 =
                        ab 0 + BitVec.ofNat 64 (30960 + 32 * (c + 1)) :=
                      bv64_add_ofNat_eq (ab 0) (30960 + 32 * c) 32 (30960 + 32 * (c + 1)) (by omega)
                    refine Entails.trans (by sep_perm) (Entails.trans hMergeStack ?_)
                    refine Entails.trans ?_ (ih (16 - (c + 1)) (by omega) _ rs)
                    refine Entails.trans ?_ (sepExists_intro _ ⟨c + 1, hlt⟩)
                    refine Entails.trans ?_ (sepExists_intro _ nextStack)
                    refine pure_sepConj_intro_left ⟨rfl, rfl, hNextSL, ?_, hNextPref, hNextPres⟩ (Entails.refl _)
                    simp [ser5Args301, SymVal.eval, basesB, bases300, hOff10, hV32]
                  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hJ2; cases hJ2
                    have hc15 : c = 15 := by omega
                    have hCt2Out : (nextStack.drop 24560).take 160 = ct2Ser5Bytes v16 := by
                      rw [show 160 = 10 * (c + 1) by omega, hNextPref, show c + 1 = 16 by omega]; rfl
                    refine Entails.trans (by sep_perm) (Entails.trans hMergeStack ?_)
                    refine Entails.trans (by dsimp only [outerF]; sep_perm)
                      (hCont nextStack hNextSL hCt2Out hNextPres)
  refine Entails.trans ?_ (hLoop 16 _ rs)
  refine Entails.trans ?_ (sepExists_intro _ ⟨0, by decide⟩)
  refine Entails.trans ?_ (sepExists_intro _ stack)
  refine pure_sepConj_intro_left ⟨rfl, rfl, hLen, ?_, ?_, fun _ _ _ => rfl⟩ (by dsimp only [outerF]; sep_perm)
  · simp [ser5Args301, SymVal.eval, bases300]
  · simp [chunkPrefixBytes_zero]

private theorem step_b299_to_b303
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {dq46 : Dfrac} {stack : List (BitVec 8)} {inv16 e2_16 msg16 : Poly16} {rs : RegEnv} {F : SepProp}
    (hLen : stack.length = 32992)
    (hInv : (stack.drop 30944).take 512 = poly16ToBytes inv16)
    (hMsg : (stack.drop 24768).take 512 = poly16ToBytes msg16)
    (hE2 : (stack.drop 31456).take 512 = poly16ToBytes e2_16)
    (hCont : ∀ (stack' : List (BitVec 8)),
      stack'.length = 32992 →
      (stack'.drop 24560).take 160 = ct2Ser5Bytes (reencVPoly16 inv16 e2_16 msg16) →
      (∀ lo n, (lo + n ≤ 24560 ∨ (24720 ≤ lo ∧ lo + n ≤ 30944) ∨ (31456 ≤ lo ∧ lo + n ≤ 32992)) →
        (stack'.drop lo).take n = (stack.drop lo).take n) →
      (ptsTo (ab 0) .full stack' ∗ ptsTo (envCtx.symAddr 46) dq46 cst8_off150Atom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 303 [.int .w64 (ab 0 + 33056#64)] rs) :
    (ptsTo (ab 0) .full stack ∗ ptsTo (envCtx.symAddr 46) dq46 cst8_off150Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 299 ((invArgs299 (ab 0 + 33056#64)).map (SymVal.eval fun _ => ab 0)) rs := by
  refine Entails.trans (Q := ptsTo (ab 0) .full stack ∗ (ptsTo (envCtx.symAddr 46) dq46 cst8_off150Atom.bytes ∗ F))
    (by sep_perm) ?_
  refine step_b299_to_b300 hLen hInv hMsg hE2 ?_
  intro stack1 hLen1 hV1 hPres1
  refine step_b300_to_b303 hLen1 hV1 ?_
  intro stack2 hLen2 hCt2 hPres2
  exact hCont stack2 hLen2 hCt2 fun lo n hR => by
    have hR2 : lo + n ≤ 24560 ∨ (24720 ≤ lo ∧ lo + n ≤ 32992) := by
      rcases hR with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [left; right; right] <;> omega
    have hR1 : lo + n ≤ 30944 ∨ (31456 ≤ lo ∧ lo + n ≤ 32992) := by
      rcases hR with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [left; left; right] <;> omega
    exact (hPres2 lo n hR2).trans (hPres1 lo n hR1)

/-! ## 8. Phase 7 (`b303..b304 → ret`): `memcpy` `ct`, `H(ct)`, `KDF` → `ss`, Stack Reclamation -/

private theorem ptsTo_reclaim_kept32992 (ab : AllocaId → BitVec 64) (bs : List (BitVec 8))
    (hLen : bs.length = 32992) :
    ptsTo (ab 0) .full bs ⊢
      |==> planKeptRes arm64V4Arch.logic mlkemV5KyberEnc_l1.allocas (keptAllocaPlan 32992) ab := by
  have hParts : allSlotPartitions mlkemV5KyberEnc_l1.allocas (keptAllocaPlan 32992) =
      [(0, [.kept 0 0 32992])] := by
    have hA : mlkemV5KyberEnc_l1.allocas = [{ size := 32992, align := 16 }] := rfl
    rw [hA]; rfl
  have hPlan : planKeptRes arm64V4Arch.logic mlkemV5KyberEnc_l1.allocas (keptAllocaPlan 32992) ab =
      ((ptsToUninit (ab 0 + 0#64) 32992 ∗ emp) ∗ emp) := by
    simp only [planKeptRes, hParts, List.foldr, slotKeptRes, arm64V4Arch_logic_ptsToUninit]
    rfl
  rw [hPlan, BitVec.add_zero]
  refine Entails.trans (AtomSep.IPM.ptsTo_to_uninit (ab 0) bs) ?_
  rw [hLen]
  exact bupd_mono (by dsimp only [AtomSep.IPM.IpmLogic.ptsToUninit, AtomSep.IPM.instIpmLogicAtomSep]; sep_perm)

private theorem leBytes128_word128OfBytesLE {bs : List (BitVec 8)} (hLen : bs.length = 16) :
    Val.encodeLE .w128 (.v128 (word128OfBytesLE bs 0)) = bs :=
  Val.encodeLE_decodeLE .w128 hLen

private theorem slice_concat {bs a b : List (BitVec 8)} {off n1 n2 : Nat}
    (h1 : (bs.drop off).take n1 = a) (h2 : (bs.drop (off + n1)).take n2 = b) :
    (bs.drop off).take (n1 + n2) = a ++ b := by
  rw [← List.take_append_drop n1 ((bs.drop off).take (n1 + n2)),
      List.take_take, Nat.min_eq_left (by omega), h1,
      List.drop_take, List.drop_drop, show n1 + n2 - n1 = n2 by omega,
      show off + n1 = n1 + off by omega]
  rw [show n1 + off = off + n1 by omega, h2]

private theorem slice32_eq_of_4x8 {bs : List (BitVec 8)} {off : Nat} {w0 w1 w2 w3 : BitVec 64}
    (h0 : (bs.drop off).take 8 = Val.encodeLE .w64 (.int .w64 w0))
    (h1 : (bs.drop (off + 8)).take 8 = Val.encodeLE .w64 (.int .w64 w1))
    (h2 : (bs.drop (off + 16)).take 8 = Val.encodeLE .w64 (.int .w64 w2))
    (h3 : (bs.drop (off + 24)).take 8 = Val.encodeLE .w64 (.int .w64 w3)) :
    (bs.drop off).take 32 = leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3 := by
  have h01 : (bs.drop off).take 16 = leBytes64 w0 ++ leBytes64 w1 :=
    slice_concat (n1 := 8) (n2 := 8) h0 h1
  have h23 : (bs.drop (off + 16)).take 16 = leBytes64 w2 ++ leBytes64 w3 :=
    slice_concat (n1 := 8) (n2 := 8) h2 (by rw [show off + 16 + 8 = off + 24 by omega]; exact h3)
  have hAll := slice_concat (n1 := 16) (n2 := 16) h01 h23
  simpa only [List.append_assoc] using hAll

private theorem b303_ops_split :
    (kyberBlk 303).ops =
      (kyberBlk 303).ops.take 13 ++
      [Op.call 4 1 [7, 5, 9]] ++
      ((kyberBlk 303).ops.drop 14).take 9 ++
      [Op.call 4 1 [0, 2, 4]] ++
      ((kyberBlk 303).ops.drop 24).take 29 ++
      [Op.call 0 1 [14, 12, 10]] ++
      ((kyberBlk 303).ops.drop 54).take 39 ++
      [Op.call 11 2 [17, 15, 9, 11, 7]] ++
      (kyberBlk 303).ops.drop 94 := by
  decide +kernel

private theorem b303_drop94_eq :
    (kyberBlk 303).ops.drop 94 =
      [ Op.pure (.allocaAddr 0 32752) [],
        Op.load .w128 0,
        Op.pure (.allocaAddr 0 32768) [],
        Op.load .w128 0,
        Op.pure (.const .w64 1568#64) [],
        Op.pure (.bin .add .w64) [67, 0],
        Op.store .w128 0 4,
        Op.pure (.const .w64 1584#64) [],
        Op.pure (.bin .add .w64) [69, 0],
        Op.store .w128 0 4 ] := by
  decide +kernel

private theorem b303_term_eq : (kyberBlk 303).term = .br 304 [8] := rfl
private theorem b304_ops_eq : (kyberBlk 304).ops = [] := rfl
private theorem b304_term_eq : (kyberBlk 304).term = .ret [0] := rfl

private def b303Segs1to4 (ab0 sretPtr r1 r3 : BitVec 64)
    (s0 s1 s3 : List (BitVec 8)) (kBar0 kBar1 hCt0 hCt1 : BitVec 128) :=
  let buf0 : ExtBuf := { base := ab0, len := 32992, dq := .full, initBs := some s0 }
  (stepExtOpsFast (fun _ => none) prepAllocaMap ((kyberBlk 303).ops.take 13) [.ptr 0 33056] [buf0]).bind fun (e1, bs1) =>
  let buf1 : ExtBuf :=
    { base := ab0, len := 32992, dq := .full, initBs := some s1, cache8 := [(8, sretPtr)] }
  (stepExtOpsFast (fun _ => none) prepAllocaMap (((kyberBlk 303).ops.drop 14).take 9)
    (.val (.int .w64 r1) :: e1) [buf1]).bind fun (e2, bs2) =>
  let buf2 : ExtBuf :=
    { base := ab0, len := 32992, dq := .full, initBs := some s1,
      chunk16 := some (fun k => if k == 159 then some kBar0 else if k == 160 then some kBar1 else none) }
  (stepExtOpsFast (fun _ => none) prepAllocaMap (((kyberBlk 303).ops.drop 24).take 29)
    (.val (.int .w64 sretPtr) :: e2) [buf2]).bind fun (e3, bs3) =>
  let buf3 : ExtBuf :=
    { base := ab0, len := 32992, dq := .full, initBs := some s3,
      chunk16 := some (fun k => if k == 2057 then some hCt0 else if k == 2058 then some hCt1 else none) }
  (stepExtOpsFast (fun _ => none) prepAllocaMap (((kyberBlk 303).ops.drop 54).take 39)
    (.val (.int .w64 r3) :: e3) [buf3]).bind fun (e4, bs4) =>
  match bs1, bs2, bs3, bs4 with
  | [sb1], [sb2], [sb3], [sb4] =>
      some (
        [7, 5, 9].map (symEnvGet e1), sb1.base, sb1.len, sb1.dq, sb1.initBs, sb1.dirty,
        [0, 2, 4].map (symEnvGet e2), sb2.base, sb2.len, sb2.dq, sb2.initBs, sb2.dirty,
        [14, 12, 10].map (symEnvGet e3), sb3.base, sb3.len, sb3.dq, sb3.initBs,
        disjointAll sb3.dirty 28896 1568,
        lookupNat sb3.cache16 12880, lookupNat sb3.cache16 12896,
        lookupNat sb3.cache8 2608, lookupNat sb3.cache8 2616,
        lookupNat sb3.cache8 2624, lookupNat sb3.cache8 2632,
        [17, 15, 9, 11, 7].map (symEnvGet e4), symEnvGet e4 61,
        sb4.base, sb4.len, sb4.dq, sb4.initBs,
        disjointAll sb4.dirty 12880 32,
        lookupNat sb4.cache16 12912, lookupNat sb4.cache16 12928,
        lookupNat sb4.cache8 2608, lookupNat sb4.cache8 2616,
        lookupNat sb4.cache8 2624, lookupNat sb4.cache8 2632)
  | _, _, _, _ => none

set_option maxRecDepth 4096 in
private theorem b303Segs1to4_eq (ab0 sretPtr r1 r3 : BitVec 64)
    (s0 s1 s3 : List (BitVec 8)) (kBar0 kBar1 hCt0 hCt1 : BitVec 128) :
    b303Segs1to4 ab0 sretPtr r1 r3 s0 s1 s3 kBar0 kBar1 hCt0 hCt1 =
      some (
        [.ptr 0 28896, .ptr 0 23152, .val (.int .w64 1568#64)], ab0, 32992, .full, some s0, [],
        [.val (.int .w64 (0#64 ||| sretPtr)), .ptr 0 28896, .val (.int .w64 1568#64)],
        ab0, 32992, .full, some s1, [],
        [.ptr 0 2608, .ptr 0 32912, .ptr 0 26816], ab0, 32992, .full, some s1, true,
        some kBar0, some kBar1,
        some (ab0 + 28896#64), some 1568#64, some (ab0 + 28896#64), some 1568#64,
        [.ptr 0 2608, .ptr 0 32752, .val (.int .w64 32#64), .ptr 0 26816, .val (.int .w64 32#64)],
        .val (.int .w64 sretPtr),
        ab0, 32992, .full, some s3, true,
        some hCt0, some hCt1,
        some (ab0 + 12880#64), some 64#64, some (ab0 + 12880#64), some 64#64) := by
  rfl

private theorem step_b303_to_ret
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr : BitVec 64} {ct kBar stack0 : List (BitVec 8)} {rs : RegEnv} {F : SepProp}
    (hCalls : KyberEncReencVCallsOk envCtx)
    (hAb : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hLen0 : stack0.length = 32992)
    (hCtLen : ct.length = 1568)
    (hKBarLen : kBar.length = 32)
    (hSret : (stack0.drop 8).take 8 = leBytes64 sretPtr)
    (hKBar : (stack0.drop 2544).take 32 = kBar)
    (hCtIn : (stack0.drop 23152).take 1568 = ct)
    (hPost : ∀ r0 : BitVec 64,
      let ss := shake256List 32 (kBar ++ sha3_256List ct)
      (ptsTo sretPtr .full (ct ++ ss) ∗ F) ⊢ post [.int .w64 r0]) :
    (ptsTo (ab 0) .full stack0 ∗ ptsToUninit sretPtr 1600 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 303 [.int .w64 (ab 0 + 33056#64)] rs := by
  -- Extract `sretPtr.toNat + 1600 ≤ 2 ^ 64` non-consumingly from `ptsToUninit sretPtr 1600`.
  have hSretVa : ptsToUninit sretPtr 1600 ⊢
      ⌜sretPtr.toNat + 1600 ≤ USER_VA_LIMIT⌝ ∗ ptsToUninit sretPtr 1600 :=
    arm64V4Arch.logic.assert_pure_left (AtomSep.ptsToUninit_va_bound (addr := sretPtr) (len := 1600) (by omega))
  refine Entails.trans (Q := ⌜sretPtr.toNat + 1600 ≤ USER_VA_LIMIT⌝ ∗
      (ptsTo (ab 0) .full stack0 ∗ ptsToUninit sretPtr 1600 ∗ F))
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hSretVa)) (by sep_perm)) ?_
  refine pure_sepConj_elim_left fun hVa => ?_
  have hSretBnd : sretPtr.toNat + 1600 ≤ 2 ^ 64 := by
    have hLim : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    omega
  -- Split `ptsToUninit sretPtr 1600` into `1568 + 16 + 16`
  have hUninitSplit : ptsToUninit sretPtr 1600 =
      (ptsToUninit sretPtr 1568 ∗ ptsToUninit (sretPtr + 1568#64) 16 ∗ ptsToUninit (sretPtr + 1584#64) 16) := by
    have h1 := AtomSep.ptsToUninit_add (addr := sretPtr) (m := 1568) (n := 32) (by omega)
    have h2 := AtomSep.ptsToUninit_add (addr := sretPtr + 1568#64) (m := 16) (n := 16) (by omega)
    rw [show (1568 + 32 : Nat) = 1600 from rfl] at h1
    rw [show (16 + 16 : Nat) = 32 from rfl, BitVec.add_assoc, show (1568#64 + 16#64 : BitVec 64) = 1584#64 from rfl] at h2
    rw [h1, h2]
  have hAbOff : ∀ off n, 0 < n → off + n ≤ 32992 → (ab 0 + BitVec.ofNat 64 off).toNat + n ≤ 2 ^ 64 := fun off n hpos h => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]; omega
  -- Enter block 303
  refine Entails.trans ?_ (wpPromotedBlock_step_blk_eq arm64V4Arch envCtx cfg ab (fun o _ => onExit o)
    (arm64WpSyscall_frame_l .erased cfg _) mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
    kyberEncV5_keptPlan_valid post tailPost 303 (blk := kyberBlk 303) (kyberBlk_lookup (by decide))
    (promoteBlock_ops_empty (keptAllocaPlan 32992) 303 (kyberBlk 303) rfl rfl) _ rs)
  rw [b303_ops_split]
  simp only [List.append_assoc, List.map_append, List.map_cons, List.cons_append, List.nil_append]
  let bases0 : Nat → BitVec 64 := fun _ => ab 0
  have hAlloca0 : ∀ slot sv, prepAllocaMap slot = some sv → sv.eval bases0 = .int .w64 (ab slot) := fun slot sv hs => by
    unfold prepAllocaMap at hs; cases slot with | zero => cases hs; rfl | succ _ => cases hs
  let kBar0 := word128OfBytesLE (kBar.take 16) 0
  let kBar1 := word128OfBytesLE (kBar.drop 16) 0
  have hKBar0 : Val.encodeLE .w128 (.v128 kBar0) = kBar.take 16 :=
    leBytes128_word128OfBytesLE (by simp [hKBarLen])
  have hKBar1 : Val.encodeLE .w128 (.v128 kBar1) = kBar.drop 16 :=
    leBytes128_word128OfBytesLE (by simp [hKBarLen])
  let hCt := sha3_256List ct
  have hHCtLen : hCt.length = 32 := sha3_256List_length ct
  let hCt0 := word128OfBytesLE (hCt.take 16) 0
  let hCt1 := word128OfBytesLE (hCt.drop 16) 0
  have hHCt0 : Val.encodeLE .w128 (.v128 hCt0) = hCt.take 16 :=
    leBytes128_word128OfBytesLE (by simp [hHCtLen])
  have hHCt1 : Val.encodeLE .w128 (.v128 hCt1) = hCt.drop 16 :=
    leBytes128_word128OfBytesLE (by simp [hHCtLen])
  let ss := shake256List 32 (kBar ++ hCt)
  have hSsLen : ss.length = 32 := shake256List_length 32 (kBar ++ hCt)
  let stack1 := updateSlice stack0 28896 ct
  have hLen1 : stack1.length = 32992 := by rw [updateSlice_length (by omega), hLen0]
  -- Extract Seg 1 first
  let buf0 : ExtBuf := { base := ab 0, len := 32992, dq := .full, initBs := some stack0 }
  have hMatch0 : ExtBufsMatch [buf0] [.init (ab 0) .full stack0] := by
    refine extBufsMatch_cons ?_ extBufsMatch_nil
    have hM := ExtBuf.Matches.init_stack (base := ab 0) (bs := stack0) (ch := none) (w32 := none)
      (by omega) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    rwa [hLen0] at hM
  have hBases0 : ∀ i sb, [buf0][i]? = some sb → sb.base = bases0 i := fun i sb hi => by
    cases i with | zero => simp [buf0] at hi; subst hi; rfl | succ _ => simp at hi
  -- Unpack b303Segs1to4 for Seg 1..2 (r3 will be bound after Call 3)
  have hSeg1_probe := b303Segs1to4_eq (ab 0) sretPtr (ab 0 + 28896#64) 0#64 stack0 stack1 stack1 kBar0 kBar1 hCt0 hCt1
  dsimp only [b303Segs1to4] at hSeg1_probe
  cases hRun1 : stepExtOpsFast (fun _ => none) prepAllocaMap ((kyberBlk 303).ops.take 13) [.ptr 0 33056] [buf0] with
  | none => rw [hRun1] at hSeg1_probe; cases hSeg1_probe
  | some p1 =>
      rcases p1 with ⟨e1, bs1⟩
      rw [hRun1, Option.bind_some] at hSeg1_probe
      let buf1 : ExtBuf := { base := ab 0, len := 32992, dq := .full, initBs := some stack1, cache8 := [(8, sretPtr)] }
      cases hRun2 : stepExtOpsFast (fun _ => none) prepAllocaMap (((kyberBlk 303).ops.drop 14).take 9)
          (.val (.int .w64 (ab 0 + 28896#64)) :: e1) [buf1] with
      | none => rw [hRun2] at hSeg1_probe; cases hSeg1_probe
      | some p2 =>
          rcases p2 with ⟨e2, bs2⟩
          rw [hRun2, Option.bind_some] at hSeg1_probe
          let buf2 : ExtBuf :=
            { base := ab 0, len := 32992, dq := .full, initBs := some stack1,
              chunk16 := some (fun k => if k == 159 then some kBar0 else if k == 160 then some kBar1 else none) }
          cases hRun3 : stepExtOpsFast (fun _ => none) prepAllocaMap (((kyberBlk 303).ops.drop 24).take 29)
              (.val (.int .w64 sretPtr) :: e2) [buf2] with
          | none => rw [hRun3] at hSeg1_probe; cases hSeg1_probe
          | some p3 =>
              rcases p3 with ⟨e3, bs3⟩
              rw [hRun3, Option.bind_some] at hSeg1_probe
              let buf3_dummy : ExtBuf :=
                { base := ab 0, len := 32992, dq := .full, initBs := some stack1,
                  chunk16 := some (fun k => if k == 2057 then some hCt0 else if k == 2058 then some hCt1 else none) }
              cases hRun4d : stepExtOpsFast (fun _ => none) prepAllocaMap (((kyberBlk 303).ops.drop 54).take 39)
                  (.val (.int .w64 0#64) :: e3) [buf3_dummy] with
              | none => rw [hRun4d] at hSeg1_probe; cases hSeg1_probe
              | some p4d =>
                  rcases p4d with ⟨_, bs4d⟩
                  rw [hRun4d, Option.bind_some] at hSeg1_probe
                  cases bs1 with | nil => cases hSeg1_probe | cons sb1 r1l => cases r1l with | cons _ _ => cases hSeg1_probe | nil =>
                  cases bs2 with | nil => cases hSeg1_probe | cons sb2 r2l => cases r2l with | cons _ _ => cases hSeg1_probe | nil =>
                  cases bs3 with | nil => cases hSeg1_probe | cons sb3 r3l => cases r3l with | cons _ _ => cases hSeg1_probe | nil =>
                  cases bs4d with | nil => cases hSeg1_probe | cons _ r4l => cases r4l with | cons _ _ => cases hSeg1_probe | nil =>
                  simp only [Option.some.injEq, Prod.mk.injEq] at hSeg1_probe
                  rcases hSeg1_probe with
                    ⟨hC1A, hSb1B, hSb1L, hSb1Dq, hSb1I, hSb1D,
                     hC2A, hSb2B, hSb2L, hSb2Dq, hSb2I, hSb2D,
                     hC3A, hSb3B, hSb3L, hSb3Dq, hSb3I, hSb3D,
                     hK0Lk, hK1Lk, hD1_0, hD1_1, hD1_2, hD1_3, _⟩
                  -- Step Seg 1 (ops 0..12)
                  refine Entails.trans (Q := interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack0] ∗
                      (ptsToUninit sretPtr 1600 ∗ F))
                    (by simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]; sep_perm) ?_
                  have hInitEnv : [.int .w64 (ab 0 + 33056#64)] = ([.ptr 0 33056] : List SymVal).map (SymVal.eval bases0) := by
                    simp [SymVal.eval, bases0]
                  rw [List.reverse_singleton, hInitEnv]
                  refine arm64WpFuncM_of_stepExtOpsFast (symMap := fun _ => none) hBases0 (fun _ _ h => by cases h)
                    hAlloca0 hRun1 hMatch0 fun m1 hM1 => ?_
                  rcases extBufsMatch_cons_elim hM1 with ⟨c1, mr1, rfl, hMc1, hMr1⟩
                  have hNil1 := extBufsMatch_nil_elim hMr1; subst hNil1
                  have hC1Eq : c1 = .init (ab 0) .full stack0 := by
                    rcases hMc1 with ⟨bs', rfl, hBL, _, _, hI, _, _, _, _, _, _⟩
                    rw [hSb1B, hSb1Dq]; rw [hSb1L] at hBL
                    congr 1; apply List.ext_getElem?; intro idx
                    by_cases hi : idx < 32992
                    · exact hI stack0 hSb1I idx (by rw [hSb1L]; exact hi) (fun _ hp => by rw [hSb1D] at hp; cases hp)
                    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
                  subst hC1Eq
                  simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]
                  -- Call 1: memcpy(ab 0 + 28896, ab 0 + 23152, 1568)
                  simp only [evalPromotedOps, envGetList_map_ext, hC1A]
                  let dst1 := (stack0.drop 28896).take 1568
                  have hDst1L : dst1.length = 1568 := by simp [dst1, hLen0]
                  have hSp1 := ptsTo_split_disjoint2 (ab 0) stack0 23152 1568 28896 1568 (by omega) (by omega) (by omega)
                  let call1F :=
                    ptsTo (ab 0) .full (stack0.take 23152) ∗
                    ptsTo (ab 0 + BitVec.ofNat 64 (23152 + 1568)) .full ((stack0.drop (23152 + 1568)).take (28896 - (23152 + 1568))) ∗
                    ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 1568)) .full (stack0.drop (28896 + 1568)) ∗
                    ptsToUninit sretPtr 1600 ∗ F
                  refine arm64WpFuncM_call (memcpyFullV4Spec 1 .full dst1 ct) (hCalls.memcpy_full_ok dst1 ct)
                    (P := (ptsTo (ab 0) .full stack0 ∗ emp) ∗ (ptsToUninit sretPtr 1600 ∗ F)) (F := call1F) ?_ ?_
                  · simp only [memcpyFullV4Spec, SymVal.eval, bases0, List.map_cons, List.map_nil,
                      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                      Val.as64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 1568 < 2 ^ 64 by omega)]
                    refine Entails.trans ?_ (sepConj_mono_left _
                      (pure_sepConj_intro_left ⟨hDst1L, hCtLen, hAbOff 28896 1568 (by omega) (by omega), hAbOff 23152 1568 (by omega) (by omega)⟩ (Entails.refl _)))
                    rw [hSp1, hCtIn]; dsimp only [call1F, dst1]; sep_perm
                  intro rets1
                  simp only [memcpyFullV4Spec, SymVal.eval, bases0, List.map_cons, List.map_nil,
                    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
                  refine Entails.trans (Q := ⌜rets1 = [.int .w64 (ab 0 + 28896#64)]⌝ ∗
                      (ptsTo (ab 0 + 28896#64) .full ct ∗ ptsTo (ab 0 + 23152#64) .full ct ∗ call1F))
                    (by sep_perm) (pure_sepConj_elim_left fun hRet1 => ?_)
                  subst hRet1
                  -- Merge stack1 = updateSlice stack0 28896 ct
                  have hMerge1 : (ptsTo (ab 0 + 28896#64) .full ct ∗ ptsTo (ab 0 + 23152#64) .full ct ∗ call1F) ⊢
                      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack1] ∗ (ptsToUninit sretPtr 1600 ∗ F)) := by
                    have hM := ptsTo_merge_disjoint2 (ab 0) stack0 ct ct 23152 28896 (by omega) (by omega) (by omega)
                    rw [hCtLen] at hM
                    have hId1 : updateSlice (updateSlice stack0 23152 ct) 28896 ct = stack1 := by
                      have h0 : updateSlice stack0 23152 ct = stack0 := by
                        dsimp only [updateSlice]; rw [hCtLen, ← hCtIn, List.append_assoc,
                          ← List.drop_drop, List.take_append_drop, List.take_append_drop]
                      rw [h0]
                    rw [hId1] at hM
                    simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]
                    rw [← hM]; dsimp only [call1F]; sep_perm
                  refine Entails.trans (by sep_perm) (Entails.trans hMerge1 ?_)
                  -- Step Seg 2 (ops 14..22)
                  have hSret1 : (stack1.drop 8).take 8 = leBytes64 sretPtr := by
                    rw [updateSlice_slice_disjoint (by omega) (by omega)]; exact hSret
                  have hKBar1S : (stack1.drop 2544).take 32 = kBar := by
                    rw [updateSlice_slice_disjoint (by omega) (by omega)]; exact hKBar
                  have hCt1S : (stack1.drop 28896).take 1568 = ct :=
                    updateSlice_slice_eq hCtLen (by omega)
                  have hMatch1 : ExtBufsMatch [buf1] [.init (ab 0) .full stack1] := by
                    refine extBufsMatch_cons ?_ extBufsMatch_nil
                    refine ⟨stack1, rfl, hLen1, by dsimp only [buf1]; omega,
                      (fun _ h => by cases h),
                      (fun bs0 h i _ _ => by cases h; rfl),
                      (fun _ _ h => by cases h),
                      (fun off v h => by
                        simp only [buf1, lookupNat] at h
                        split at h
                        · rename_i heq; have ho := Nat.eq_of_beq_eq_true heq; subst ho; cases h
                          exact ⟨rfl, by dsimp only [buf1]; omega, hSret1⟩
                        · cases h),
                      (fun _ _ h => by cases h),
                      (fun _ _ _ h => by cases h),
                      (fun _ _ _ h => by cases h),
                      (fun _ _ _ h => by cases h)⟩
                  have hBases1 : ∀ i sb, [buf1][i]? = some sb → sb.base = bases0 i := fun i sb hi => by
                    cases i with | zero => simp [buf1] at hi; subst hi; rfl | succ _ => simp at hi
                  change _ ⊢ arm64WpFuncM envCtx cfg onExit _ _
                    (evalPromotedOps envCtx.symAddr ab cfg.tlsBase _
                      ((SymVal.val (.int .w64 (ab 0 + 28896#64)) :: e1).map (SymVal.eval bases0)) rs _)
                  refine arm64WpFuncM_of_stepExtOpsFast (symMap := fun _ => none) hBases1 (fun _ _ h => by cases h)
                    hAlloca0 hRun2 hMatch1 fun m2 hM2 => ?_
                  rcases extBufsMatch_cons_elim hM2 with ⟨c2, mr2, rfl, hMc2, hMr2⟩
                  have hNil2 := extBufsMatch_nil_elim hMr2; subst hNil2
                  have hC2Eq : c2 = .init (ab 0) .full stack1 := by
                    rcases hMc2 with ⟨bs', rfl, hBL, _, _, hI, _, _, _, _, _, _⟩
                    rw [hSb2B, hSb2Dq]; rw [hSb2L] at hBL
                    congr 1; apply List.ext_getElem?; intro idx
                    by_cases hi : idx < 32992
                    · exact hI stack1 hSb2I idx (by rw [hSb2L]; exact hi) (fun _ hp => by rw [hSb2D] at hp; cases hp)
                    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
                  subst hC2Eq
                  simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]
                  -- Call 2: memcpy_uninit(sretPtr, ab 0 + 28896, 1568)
                  simp only [evalPromotedOps, envGetList_map_ext, hC2A]
                  have hOr0 : (0#64 : BitVec 64) ||| sretPtr = sretPtr := by bv_solve
                  have hSp2 := ptsTo_split_slice (ab 0) .full stack1 28896 1568 (by omega) (by omega)
                  let call2F :=
                    ptsTo (ab 0) .full (stack1.take 28896) ∗
                    ptsTo (ab 0 + BitVec.ofNat 64 (28896 + 1568)) .full (stack1.drop (28896 + 1568)) ∗
                    ptsToUninit (sretPtr + 1568#64) 16 ∗ ptsToUninit (sretPtr + 1584#64) 16 ∗ F
                  refine arm64WpFuncM_call (memcpyUninitV4Spec 1 .full ct) (hCalls.memcpy_uninit_ok ct)
                    (P := (ptsTo (ab 0) .full stack1 ∗ emp) ∗ (ptsToUninit sretPtr 1600 ∗ F)) (F := call2F) ?_ ?_
                  · simp only [memcpyUninitV4Spec, SymVal.eval, bases0, List.map_cons, List.map_nil,
                      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                      Val.as64, hOr0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 1568 < 2 ^ 64 by omega)]
                    refine Entails.trans ?_ (sepConj_mono_left _
                      (pure_sepConj_intro_left ⟨hCtLen, by omega, hAbOff 28896 1568 (by omega) (by omega)⟩ (Entails.refl _)))
                    rw [hUninitSplit, hSp2, hCt1S]; dsimp only [call2F]; sep_perm
                  intro rets2
                  simp only [memcpyUninitV4Spec, SymVal.eval, bases0, List.map_cons, List.map_nil,
                    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64, hOr0]
                  refine Entails.trans (Q := ⌜rets2 = [.int .w64 sretPtr]⌝ ∗
                      (ptsTo sretPtr .full ct ∗ ptsTo (ab 0 + 28896#64) .full ct ∗ call2F))
                    (by sep_perm) (pure_sepConj_elim_left fun hRet2 => ?_)
                  subst hRet2
                  let sretRestF := ptsTo sretPtr .full ct ∗ ptsToUninit (sretPtr + 1568#64) 16 ∗
                    ptsToUninit (sretPtr + 1584#64) 16 ∗ F
                  have hReass2 : (ptsTo sretPtr .full ct ∗ ptsTo (ab 0 + 28896#64) .full ct ∗ call2F) ⊢
                      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack1] ∗ sretRestF) := by
                    simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]
                    rw [hSp2, hCt1S]; dsimp only [call2F, sretRestF]; sep_perm
                  refine Entails.trans (by sep_perm) (Entails.trans hReass2 ?_)
                  -- Step Seg 3 (ops 24..52)
                  have hMatch2 : ExtBufsMatch [buf2] [.init (ab 0) .full stack1] := by
                    refine extBufsMatch_cons ?_ extBufsMatch_nil
                    have hM := ExtBuf.Matches.init_stack (base := ab 0) (bs := stack1) (ch := buf2.chunk16) (w32 := none)
                      (by omega) ?_ (fun _ _ _ h => by cases h)
                    · rwa [hLen1] at hM
                    · intro f k v hf hv _; cases hf
                      by_cases h159 : k = 159
                      · subst h159; simp at hv; subst hv
                        have hD : (stack1.drop 2544).take 16 = kBar.take 16 := by
                          rw [← hKBar1S, List.take_take, Nat.min_eq_left (by decide)]
                        rw [hD, hKBar0]
                      · by_cases h160 : k = 160
                        · subst h160; dsimp only at hv; simp at hv; subst hv
                          have hD : (stack1.drop 2560).take 16 = kBar.drop 16 := by
                            have h1 : (stack1.drop 2560).take 16 = (kBar.drop 16).take 16 := by
                              rw [← hKBar1S, List.drop_take, List.take_take, Nat.min_eq_left (by decide : 16 ≤ 32 - 16), List.drop_drop]
                            rw [h1, List.take_of_length_le (by simp [hKBarLen])]
                          rw [hD, hKBar1]
                        · simp [h159, h160] at hv
                  have hBases2 : ∀ i sb, [buf2][i]? = some sb → sb.base = bases0 i := fun i sb hi => by
                    cases i with | zero => simp [buf2] at hi; subst hi; rfl | succ _ => simp at hi
                  change _ ⊢ arm64WpFuncM envCtx cfg onExit _ _
                    (evalPromotedOps envCtx.symAddr ab cfg.tlsBase _
                      ((SymVal.val (.int .w64 sretPtr) :: e2).map (SymVal.eval bases0)) rs _)
                  refine arm64WpFuncM_of_stepExtOpsFast (symMap := fun _ => none) hBases2 (fun _ _ h => by cases h)
                    hAlloca0 hRun3 hMatch2 fun m3 hM3 => ?_
                  rcases extBufsMatch_cons_elim hM3 with ⟨c3, mr3, rfl, hMc3, hMr3⟩
                  have hNil3 := extBufsMatch_nil_elim hMr3; subst hNil3
                  have hMc3Copy := hMc3
                  rcases hMc3 with ⟨stack2, rfl, hLen2, _, _, _, hC16_3, hC8_3, _, _, _, _⟩
                  rw [hSb3B, hSb3Dq]; rw [hSb3L] at hLen2
                  have hCt2S : (stack2.drop 28896).take 1568 = ct := by
                    rw [ExtBuf.Matches.slice_preserved hMc3Copy rfl hSb3I (by rw [hSb3L]; omega) (by omega) hSb3D]
                    exact hCt1S
                  have hKBar2S : (stack2.drop 12880).take 32 = kBar := by
                    have h0 := (hC16_3 12880 kBar0 hK0Lk).2.2
                    have h1 := (hC16_3 12896 kBar1 hK1Lk).2.2
                    rw [hKBar0] at h0; rw [hKBar1] at h1
                    have hCat := slice_concat (n1 := 16) (n2 := 16) h0 h1
                    simpa only [List.take_append_drop] using hCat
                  have hDesc1 : (stack2.drop 2608).take 32 =
                      leBytes64 (ab 0 + 28896#64) ++ leBytes64 1568#64 ++
                      leBytes64 (ab 0 + 28896#64) ++ leBytes64 1568#64 :=
                    slice32_eq_of_4x8 (hC8_3 2608 _ hD1_0).2.2 (hC8_3 2616 _ hD1_1).2.2
                      (hC8_3 2624 _ hD1_2).2.2 (hC8_3 2632 _ hD1_3).2.2
                  simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]
                  -- Call 3: keccak2<136, 0x06> (H(ct))
                  simp only [evalPromotedOps, envGetList_map_ext, hC3A]
                  obtain ⟨spec3, hCall3, hPre3, hPost3⟩ :=
                    hCalls.keccak136_06_ok .full (ab 0 + 28896#64) ct (by omega)
                  have hSp3Out := ptsTo_split_disjoint2 (ab 0) stack2 26816 32 32912 32 (by omega) (by omega) (by omega)
                  have hSp3A := ptsTo_split_slice (ab 0) .full (stack2.take 26816) 2608 32 (by simp [hLen2]) (by simp [hLen2])
                  have hSp3B := ptsTo_split_slice (ab 0 + BitVec.ofNat 64 (26816 + 32)) .full
                    ((stack2.drop (26816 + 32)).take (32912 - (26816 + 32))) 2048 1568 (by simp [hLen2]) (by simp [hLen2])
                  have hSl3Desc : ((stack2.take 26816).drop 2608).take 32 = (stack2.drop 2608).take 32 := by
                    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
                  have hSl3Ct : (((stack2.drop (26816 + 32)).take (32912 - (26816 + 32))).drop 2048).take 1568 = ct := by
                    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
                    exact hCt2S
                  have hAddr3Ct : (ab 0 + BitVec.ofNat 64 (26816 + 32)) + BitVec.ofNat 64 2048 = ab 0 + 28896#64 := by
                    rw [BitVec.add_assoc]; rfl
                  let call3F :=
                    ptsTo (ab 0) .full ((stack2.take 26816).take 2608) ∗
                    ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 32)) .full ((stack2.take 26816).drop (2608 + 32)) ∗
                    ptsTo (ab 0 + BitVec.ofNat 64 (26816 + 32)) .full (((stack2.drop (26816 + 32)).take (32912 - (26816 + 32))).take 2048) ∗
                    ptsTo ((ab 0 + BitVec.ofNat 64 (26816 + 32)) + BitVec.ofNat 64 (2048 + 1568)) .full
                      (((stack2.drop (26816 + 32)).take (32912 - (26816 + 32))).drop (2048 + 1568)) ∗
                    ptsTo (ab 0 + BitVec.ofNat 64 (32912 + 32)) .full (stack2.drop (32912 + 32)) ∗ sretRestF
                  refine arm64WpFuncM_call spec3 hCall3
                    (P := (ptsTo (ab 0) .full stack2 ∗ emp) ∗ sretRestF) (F := call3F) ?_ ?_
                  · simp only [SymVal.eval, bases0, List.map_cons, List.map_nil]
                    have hUn0 : ptsTo (ab 0 + 32912#64) .full ((stack2.drop 32912).take 32) ⊢
                        |==> ptsToUninit (ab 0 + 32912#64) 32 := by
                      have h := AtomSep.IPM.ptsTo_to_uninit (ab 0 + 32912#64) ((stack2.drop 32912).take 32)
                      rwa [show ((stack2.drop 32912).take 32).length = 32 by simp [hLen2]] at h
                    have hUn1 : ptsTo (ab 0 + 26816#64) .full ((stack2.drop 26816).take 32) ⊢
                        |==> ptsToUninit (ab 0 + 26816#64) 32 := by
                      have h := AtomSep.IPM.ptsTo_to_uninit (ab 0 + 26816#64) ((stack2.drop 26816).take 32)
                      rwa [show ((stack2.drop 26816).take 32).length = 32 by simp [hLen2]] at h
                    refine Entails.trans ?_ (sepConj_mono_left _ (hPre3 (ab 0 + 2608#64) (ab 0 + 32912#64) (ab 0 + 26816#64)))
                    rw [hCtLen]
                    refine Entails.trans (Q := (ptsTo (ab 0 + 2608#64) .full ((stack2.drop 2608).take 32) ∗
                        ptsTo (ab 0 + 28896#64) .full ct ∗
                        ptsTo (ab 0 + 32912#64) .full ((stack2.drop 32912).take 32) ∗
                        ptsTo (ab 0 + 26816#64) .full ((stack2.drop 26816).take 32)) ∗ call3F) ?_ ?_
                    · rw [hSp3Out, hSp3A, hSp3B, hSl3Desc, hSl3Ct, hAddr3Ct]; dsimp only [call3F]; sep_perm
                    · rw [hDesc1]
                      exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono hUn0 hUn1)))
                  intro rets3
                  simp only [SymVal.eval, bases0, List.map_cons, List.map_nil]
                  refine Entails.trans (sepConj_mono_right _ (hPost3 (ab 0 + 2608#64) (ab 0 + 32912#64) (ab 0 + 26816#64) rets3)) ?_
                  refine Entails.trans (Q := ⌜∃ r3 : BitVec 64, rets3 = [.int .w64 r3]⌝ ∗
                      (ptsTo (ab 0 + 2608#64) .full
                        (leBytes64 (ab 0 + 28896#64) ++ leBytes64 (BitVec.ofNat 64 ct.length) ++
                         leBytes64 (ab 0 + 28896#64) ++ leBytes64 (BitVec.ofNat 64 ct.length)) ∗
                       ptsTo (ab 0 + 28896#64) .full ct ∗
                       ptsTo (ab 0 + 32912#64) .full hCt ∗
                       ptsTo (ab 0 + 26816#64) .full hCt ∗ call3F))
                    (by sep_perm) (pure_sepConj_elim_left fun ⟨r3, hRet3⟩ => ?_)
                  subst hRet3
                  let stack3 := updateSlice (updateSlice stack2 26816 hCt) 32912 hCt
                  have hLen3 : stack3.length = 32992 := by
                    rw [updateSlice_length (by rw [updateSlice_length (by omega), hLen2]; omega),
                        updateSlice_length (by omega), hLen2]
                  have hMerge3 : (ptsTo (ab 0 + 2608#64) .full
                        (leBytes64 (ab 0 + 28896#64) ++ leBytes64 (BitVec.ofNat 64 ct.length) ++
                         leBytes64 (ab 0 + 28896#64) ++ leBytes64 (BitVec.ofNat 64 ct.length)) ∗
                      ptsTo (ab 0 + 28896#64) .full ct ∗
                      ptsTo (ab 0 + 32912#64) .full hCt ∗
                      ptsTo (ab 0 + 26816#64) .full hCt ∗ call3F) ⊢
                      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack3] ∗ sretRestF) := by
                    have hM := ptsTo_merge_disjoint2 (ab 0) stack2 hCt hCt 26816 32912 (by omega) (by omega) (by omega)
                    rw [hHCtLen] at hM
                    simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]
                    rw [← hM, hSp3A, hSp3B, hSl3Desc, hSl3Ct, hAddr3Ct, hDesc1, hCtLen]
                    dsimp only [call3F]; sep_perm
                  refine Entails.trans (by sep_perm) (Entails.trans hMerge3 ?_)
                  -- Step Seg 4 (ops 54..92) with concrete `stack3` and `r3`
                  have hKBar3S : (stack3.drop 12880).take 32 = kBar := by
                    rw [updateSlice_slice_disjoint (by rw [updateSlice_length (by omega), hLen2]; omega) (by omega),
                        updateSlice_slice_disjoint (by omega) (by omega)]
                    exact hKBar2S
                  have hHCt3S : (stack3.drop 32912).take 32 = hCt :=
                    updateSlice_slice_eq hHCtLen (by rw [updateSlice_length (by omega), hLen2]; omega)
                  let buf3 : ExtBuf :=
                    { base := ab 0, len := 32992, dq := .full, initBs := some stack3,
                      chunk16 := some (fun k => if k == 2057 then some hCt0 else if k == 2058 then some hCt1 else none) }
                  have hSeg4 := b303Segs1to4_eq (ab 0) sretPtr (ab 0 + 28896#64) r3 stack0 stack1 stack3 kBar0 kBar1 hCt0 hCt1
                  dsimp only [b303Segs1to4] at hSeg4
                  rw [hRun1, Option.bind_some, hRun2, Option.bind_some, hRun3, Option.bind_some] at hSeg4
                  cases hRun4 : stepExtOpsFast (fun _ => none) prepAllocaMap (((kyberBlk 303).ops.drop 54).take 39)
                      (.val (.int .w64 r3) :: e3) [buf3] with
                  | none => rw [hRun4] at hSeg4; cases hSeg4
                  | some p4 =>
                      rcases p4 with ⟨e4, bs4⟩
                      rw [hRun4, Option.bind_some] at hSeg4
                      cases bs4 with | nil => cases hSeg4 | cons sb4 r4l => cases r4l with | cons _ _ => cases hSeg4 | nil =>
                      simp only [Option.some.injEq, Prod.mk.injEq] at hSeg4
                      rcases hSeg4 with
                        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                         hC4A, hE4_61, hSb4B, hSb4L, hSb4Dq, hSb4I, hSb4D,
                         hH0Lk, hH1Lk, hD2_0, hD2_1, hD2_2, hD2_3⟩
                      have hMatch3 : ExtBufsMatch [buf3] [.init (ab 0) .full stack3] := by
                        refine extBufsMatch_cons ?_ extBufsMatch_nil
                        have hM := ExtBuf.Matches.init_stack (base := ab 0) (bs := stack3) (ch := buf3.chunk16) (w32 := none)
                          (by omega) ?_ (fun _ _ _ h => by cases h)
                        · rwa [hLen3] at hM
                        · intro f k v hf hv _; cases hf
                          by_cases h2057 : k = 2057
                          · subst h2057; simp at hv; subst hv
                            have hD : (stack3.drop 32912).take 16 = hCt.take 16 := by
                              rw [← hHCt3S, List.take_take, Nat.min_eq_left (by decide)]
                            rw [hD, hHCt0]
                          · by_cases h2058 : k = 2058
                            · subst h2058; dsimp only at hv; simp at hv; subst hv
                              have hD : (stack3.drop 32928).take 16 = hCt.drop 16 := by
                                have h1 : (stack3.drop 32928).take 16 = (hCt.drop 16).take 16 := by
                                  rw [← hHCt3S, List.drop_take, List.take_take, Nat.min_eq_left (by decide : 16 ≤ 32 - 16), List.drop_drop]
                                rw [h1, List.take_of_length_le (by simp [hHCtLen])]
                              rw [hD, hHCt1]
                            · simp [h2057, h2058] at hv
                      have hBases3 : ∀ i sb, [buf3][i]? = some sb → sb.base = bases0 i := fun i sb hi => by
                        cases i with | zero => simp [buf3] at hi; subst hi; rfl | succ _ => simp at hi
                      change _ ⊢ arm64WpFuncM envCtx cfg onExit _ _
                        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase _
                          ((SymVal.val (.int .w64 r3) :: e3).map (SymVal.eval bases0)) rs _)
                      refine arm64WpFuncM_of_stepExtOpsFast (symMap := fun _ => none) hBases3 (fun _ _ h => by cases h)
                        hAlloca0 hRun4 hMatch3 fun m4 hM4 => ?_
                      rcases extBufsMatch_cons_elim hM4 with ⟨c4, mr4, rfl, hMc4, hMr4⟩
                      have hNil4 := extBufsMatch_nil_elim hMr4; subst hNil4
                      have hMc4Copy := hMc4
                      rcases hMc4 with ⟨stack4, rfl, hLen4, _, _, _, hC16_4, hC8_4, _, _, _, _⟩
                      rw [hSb4B, hSb4Dq]; rw [hSb4L] at hLen4
                      have hMsg64 : (stack4.drop 12880).take 64 = kBar ++ hCt := by
                        have hK4 : (stack4.drop 12880).take 32 = kBar := by
                          rw [ExtBuf.Matches.slice_preserved hMc4Copy rfl hSb4I (by rw [hSb4L]; omega) (by omega) hSb4D]
                          exact hKBar3S
                        have hH4 : (stack4.drop 12912).take 32 = hCt := by
                          have h0 := (hC16_4 12912 hCt0 hH0Lk).2.2
                          have h1 := (hC16_4 12928 hCt1 hH1Lk).2.2
                          rw [hHCt0] at h0; rw [hHCt1] at h1
                          have hCat := slice_concat (n1 := 16) (n2 := 16) h0 h1
                          simpa only [List.take_append_drop] using hCat
                        exact slice_concat (n1 := 32) (n2 := 32) hK4 hH4
                      have hDesc2 : (stack4.drop 2608).take 32 =
                          leBytes64 (ab 0 + 12880#64) ++ leBytes64 64#64 ++
                          leBytes64 (ab 0 + 12880#64) ++ leBytes64 64#64 :=
                        slice32_eq_of_4x8 (hC8_4 2608 _ hD2_0).2.2 (hC8_4 2616 _ hD2_1).2.2
                          (hC8_4 2624 _ hD2_2).2.2 (hC8_4 2632 _ hD2_3).2.2
                      simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]
                      -- Call 4: keccak2<136, 0x1f> (32-byte KDF -> ss)
                      simp only [evalPromotedOps, envGetList_map_ext, hC4A]
                      let oldOut0 := (stack4.drop 32752).take 32
                      let oldOut1 := (stack4.drop 26816).take 32
                      have hOld0L : oldOut0.length = 32 := by simp [oldOut0, hLen4]
                      have hOld1L : oldOut1.length = 32 := by simp [oldOut1, hLen4]
                      obtain ⟨spec4, hCall4, hPre4, hPost4⟩ :=
                        hCalls.keccak136_1f_32_ok (ab 0 + 12880#64) (kBar ++ hCt) oldOut0 oldOut1
                          (by simp [hKBarLen, hHCtLen]) hOld0L hOld1L (hAbOff 12880 64 (by omega) (by omega))
                      have hSp4Out := ptsTo_split_disjoint2 (ab 0) stack4 26816 32 32752 32 (by omega) (by omega) (by omega)
                      have hSp4In := ptsTo_split_disjoint2 (ab 0) (stack4.take 26816) 2608 32 12880 64
                        (by omega) (by simp [hLen4]) (by simp [hLen4])
                      have hSl4Desc : ((stack4.take 26816).drop 2608).take 32 = (stack4.drop 2608).take 32 := by
                        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
                      have hSl4Msg : ((stack4.take 26816).drop 12880).take 64 = kBar ++ hCt := by
                        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]; exact hMsg64
                      let call4F :=
                        ptsTo (ab 0) .full ((stack4.take 26816).take 2608) ∗
                        ptsTo (ab 0 + BitVec.ofNat 64 (2608 + 32)) .full
                          (((stack4.take 26816).drop (2608 + 32)).take (12880 - (2608 + 32))) ∗
                        ptsTo (ab 0 + BitVec.ofNat 64 (12880 + 64)) .full ((stack4.take 26816).drop (12880 + 64)) ∗
                        ptsTo (ab 0 + BitVec.ofNat 64 (26816 + 32)) .full ((stack4.drop (26816 + 32)).take (32752 - (26816 + 32))) ∗
                        ptsTo (ab 0 + BitVec.ofNat 64 (32752 + 32)) .full (stack4.drop (32752 + 32)) ∗ sretRestF
                      refine arm64WpFuncM_call spec4 hCall4
                        (P := (ptsTo (ab 0) .full stack4 ∗ emp) ∗ sretRestF) (F := call4F) ?_ ?_
                      · simp only [SymVal.eval, bases0, List.map_cons, List.map_nil]
                        refine Entails.trans ?_ (sepConj_mono_left _ (hPre4 (ab 0 + 2608#64) (ab 0 + 32752#64) (ab 0 + 26816#64)
                          (hAbOff 2608 32 (by omega) (by omega)) (hAbOff 32752 32 (by omega) (by omega)) (hAbOff 26816 32 (by omega) (by omega))))
                        rw [hSp4Out, hSp4In, hSl4Desc, hSl4Msg, hDesc2]
                        dsimp only [call4F, oldOut0, oldOut1]; sep_perm
                      intro rets4
                      simp only [SymVal.eval, bases0, List.map_cons, List.map_nil]
                      refine Entails.trans (sepConj_mono_right _ (hPost4 (ab 0 + 2608#64) (ab 0 + 32752#64) (ab 0 + 26816#64) rets4)) ?_
                      refine Entails.trans (Q := ⌜∃ r4 : BitVec 64, rets4 = [.int .w64 r4]⌝ ∗
                          (ptsTo (ab 0 + 2608#64) .full
                            (leBytes64 (ab 0 + 12880#64) ++ leBytes64 64#64 ++
                             leBytes64 (ab 0 + 12880#64) ++ leBytes64 64#64) ∗
                           ptsTo (ab 0 + 12880#64) .full (kBar ++ hCt) ∗
                           ptsTo (ab 0 + 32752#64) .full ss ∗
                           ptsTo (ab 0 + 26816#64) .full ss ∗ call4F))
                        (by sep_perm) (pure_sepConj_elim_left fun ⟨r4, hRet4⟩ => ?_)
                      subst hRet4
                      let stack5 := updateSlice (updateSlice stack4 26816 ss) 32752 ss
                      have hLen5 : stack5.length = 32992 := by
                        rw [updateSlice_length (by rw [updateSlice_length (by omega), hLen4]; omega),
                            updateSlice_length (by omega), hLen4]
                      have hSs5 : (stack5.drop 32752).take 32 = ss :=
                        updateSlice_slice_eq hSsLen (by rw [updateSlice_length (by omega), hLen4]; omega)
                      have hSs5Lo : (stack5.drop 32752).take 16 = ss.take 16 := by
                        rw [← hSs5, List.take_take, Nat.min_eq_left (by decide)]
                      have hSs5Hi : (stack5.drop 32768).take 16 = ss.drop 16 := by
                        have h1 : (stack5.drop 32768).take 16 = (ss.drop 16).take 16 := by
                          rw [← hSs5, List.drop_take, List.take_take, Nat.min_eq_left (by decide : 16 ≤ 32 - 16), List.drop_drop]
                        rw [h1, List.take_of_length_le (by simp [hSsLen])]
                      have hMerge4 : (ptsTo (ab 0 + 2608#64) .full
                            (leBytes64 (ab 0 + 12880#64) ++ leBytes64 64#64 ++
                             leBytes64 (ab 0 + 12880#64) ++ leBytes64 64#64) ∗
                          ptsTo (ab 0 + 12880#64) .full (kBar ++ hCt) ∗
                          ptsTo (ab 0 + 32752#64) .full ss ∗
                          ptsTo (ab 0 + 26816#64) .full ss ∗ call4F) ⊢
                          (interpBufMem arm64V4Arch.logic
                            [.init (ab 0) .full stack5,
                             .uninit (sretPtr + 1568#64) 16,
                             .uninit (sretPtr + 1584#64) 16] ∗
                           (ptsTo sretPtr .full ct ∗ F)) := by
                        have hM := ptsTo_merge_disjoint2 (ab 0) stack4 ss ss 26816 32752 (by omega) (by omega) (by omega)
                        rw [hSsLen] at hM
                        have hUn : ∀ a n, interpBufCell arm64V4Arch.logic (.uninit a n) = ptsToUninit a n := fun _ _ => rfl
                        simp only [interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init, hUn]
                        rw [← hM, hSp4In, hSl4Desc, hSl4Msg, hDesc2]
                        dsimp only [call4F, sretRestF]; sep_perm
                      refine Entails.trans (by sep_perm) (Entails.trans hMerge4 ?_)
                      -- Step Seg 5 (ops 94..103): load ss[0..16], ss[16..32], store to sretPtr+1568/1584, br 304 [r4]
                      rw [b303_drop94_eq]
                      have hEnv61 : (e4.map (SymVal.eval bases0)).getD 61 (.int .w64 0#64) = .int .w64 sretPtr := by
                        have h : envGet (e4.map (SymVal.eval bases0)) 61 = .int .w64 sretPtr := by
                          rw [envGet_map_ext, hE4_61]; rfl
                        exact h
                      let m5Init : BufMem :=
                        [.init (ab 0) .full stack5,
                         .uninit (sretPtr + 1568#64) 16,
                         .uninit (sretPtr + 1584#64) 16]
                      let m5Final : BufMem :=
                        [.init (ab 0) .full stack5,
                         .init (sretPtr + 1568#64) .full (ss.take 16),
                         .init (sretPtr + 1584#64) .full (ss.drop 16)]
                      have hSeg5Reach : BufFuncMReaches m5Init
                          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase
                            ([ Op.pure (.allocaAddr 0 32752) [],
                               Op.load .w128 0,
                               Op.pure (.allocaAddr 0 32768) [],
                               Op.load .w128 0,
                               Op.pure (.const .w64 1568#64) [],
                               Op.pure (.bin .add .w64) [67, 0],
                               Op.store .w128 0 4,
                               Op.pure (.const .w64 1584#64) [],
                               Op.pure (.bin .add .w64) [69, 0],
                               Op.store .w128 0 4 ].map .orig)
                            (Val.int .w64 r4 :: e4.map (SymVal.eval bases0)) rs
                            (fun env' rs' => evalPromotedTerm (kyberBlk 303).term env' rs'))
                          (fun out m' => out = .jump 304 [.int .w64 r4] rs ∧ m' = m5Final)
                          arm64BufRawSem := by
                        dsimp only [List.map, evalPromotedOps, evalCorePureOp, argAt, envGetList, envGet]
                        have hRdLo : (BufCell.init (ab 0) .full stack5).read (ab 0 + 32752#64) .w128 =
                            some (Val.decodeLE .w128 (ss.take 16)) := by
                          have h := BufCell.read_init_at (ab 0) .full stack5 32752 .w128
                            (by omega) (by rw [show MemW.w128.bytes = 16 from rfl]; omega)
                          rwa [show MemW.w128.bytes = 16 from rfl, hSs5Lo] at h
                        have hRdHi : (BufCell.init (ab 0) .full stack5).read (ab 0 + 32768#64) .w128 =
                            some (Val.decodeLE .w128 (ss.drop 16)) := by
                          have h := BufCell.read_init_at (ab 0) .full stack5 32768 .w128
                            (by omega) (by rw [show MemW.w128.bytes = 16 from rfl]; omega)
                          rwa [show MemW.w128.bytes = 16 from rfl, hSs5Hi] at h
                        have hWrLo : (BufCell.uninit (sretPtr + 1568#64) 16).write (sretPtr + 1568#64) .w128
                            (Val.decodeLE .w128 (ss.take 16)) =
                            some [.init (sretPtr + 1568#64) .full (ss.take 16)] := by
                          have h := BufCell.write_uninit_zero_eq (sretPtr + 1568#64) .w128 (Val.decodeLE .w128 (ss.take 16))
                          rwa [Val.encodeLE_decodeLE .w128 (by simp [hSsLen])] at h
                        have hWrHi : (BufCell.uninit (sretPtr + 1584#64) 16).write (sretPtr + 1584#64) .w128
                            (Val.decodeLE .w128 (ss.drop 16)) =
                            some [.init (sretPtr + 1584#64) .full (ss.drop 16)] := by
                          have h := BufCell.write_uninit_zero_eq (sretPtr + 1584#64) .w128 (Val.decodeLE .w128 (ss.drop 16))
                          rwa [Val.encodeLE_decodeLE .w128 (by simp [hSsLen])] at h
                        refine BufFuncMReachesAux.load_at (idx := 0) rfl hRdLo ?_
                        refine BufFuncMReachesAux.load_at (idx := 0) rfl hRdHi ?_
                        simp only [evalBinOp, List.getD_cons_zero, List.getD_cons_succ, hEnv61, Val.asInt, Val.as64]
                        refine BufFuncMReachesAux.store_at (idx := 1) rfl hWrLo ?_
                        simp only [BufMem.replaceAt]
                        refine BufFuncMReachesAux.store_at (idx := 2) rfl hWrHi ?_
                        simp only [BufMem.replaceAt, b303_term_eq, evalPromotedTerm, envGetList]
                        exact BufFuncMReachesAux.ret ⟨rfl, rfl⟩
                      refine wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o) hSeg5Reach ?_
                      intro out mFin ⟨hOut, hMFin⟩
                      subst hOut hMFin
                      -- Block 304: ops = [], term = Term.ret [0]
                      refine Entails.trans ?_ (wpPromotedBlock_step_blk_eq arm64V4Arch envCtx cfg ab (fun o _ => onExit o)
                        (arm64WpSyscall_frame_l .erased cfg _) mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
                        kyberEncV5_keptPlan_valid post tailPost 304 (blk := kyberBlk 304) (kyberBlk_lookup (by decide))
                        (promoteBlock_ops_empty (keptAllocaPlan 32992) 304 (kyberBlk 304) rfl rfl) [.int .w64 r4] rs)
                      simp only [b304_ops_eq, List.map_nil, evalPromotedOps, b304_term_eq,
                        evalPromotedTerm, envGetList]
                      change _ ⊢ arm64WpFuncM envCtx cfg onExit _ _ _
                      rw [arm64WpFuncM_ret]
                      simp only [m5Final, interpBufMem_arm64_cons, interpBufMem_arm64_nil, interpBufCell_arm64_init]
                      -- Merge `ct ++ ss` at `sretPtr`
                      have hMergeSs : (ptsTo (sretPtr + 1568#64) .full (ss.take 16) ∗
                          ptsTo (sretPtr + 1584#64) .full (ss.drop 16)) =
                          ptsTo (sretPtr + 1568#64) .full ss := by
                        have h := AtomSep.ptsTo_split_at (addr := sretPtr + 1568#64) (dq := .full)
                          (bs := ss) (n := 16) (by omega) (by omega)
                        rw [BitVec.add_assoc, show (1568#64 + 16#64 : BitVec 64) = 1584#64 from rfl] at h
                        exact h.symm
                      have hMergeOut : (ptsTo sretPtr .full ct ∗ ptsTo (sretPtr + 1568#64) .full ss) =
                          ptsTo sretPtr .full (ct ++ ss) := by
                        have h := AtomSep.ptsTo_split_at (addr := sretPtr) (dq := .full)
                          (bs := ct ++ ss) (n := 1568) (by simp [hCtLen]) (by simp [hCtLen, hSsLen])
                        rw [List.take_left' hCtLen, List.drop_left' hCtLen] at h
                        exact h.symm
                      have hReclaim := ptsTo_reclaim_kept32992 ab stack5 hLen5
                      refine Entails.trans (Q := ptsTo (ab 0) .full stack5 ∗ (ptsTo sretPtr .full (ct ++ ss) ∗ F))
                        (by change (_ ∗ _) ⊢ _; rw [← hMergeOut, ← hMergeSs]; sep_perm) ?_
                      refine Entails.trans (sepConj_mono_left _ hReclaim) ?_
                      refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
                      exact bupd_mono (sepConj_mono_right _ (hPost r4))

/-! ## 9. Public Entrypoint (`kyberEncV5_reencV_ok`) -/

public section

/-- End-to-end ProofLib V5 verification of `kyber_encapsulate` Phases 6+7 (`b256..b304 → ret`,
    `mlkemV5KyberEnc_l1` under `keptAllocaPlan 32992`).
    From block `256` with `[ab 0 + 10800#64, ab 0 + 33056#64]` and `ptsToUninit sretPtr 1600`:
    1. `b256..b261`: copies `r_hat[0..3]` (`24768..26816 → 12880..14928`), gathers `e2`
       (`1488..2000 → 31456..31968`), decompresses spilled `m` (`16..144 → 24768..25280`),
       and zeroes the dot accumulator (`26816..27328`) and spill area (`2272..2480`).
    2. `b262..b269`: rank-4 NTT dot product `dot = t_hat · r_hat`
       (`10800..12848 × 12880..14928 → 26816..27328`).
    3. `b270..b298`: 7-layer NEON InvNTT (`26816..27328 → 30944..31456`).
    4. `b299..b302`: `v = Barrett(InvNTT(t_hat · r_hat) + e2 + decompress_1(m))` and
       Compress5/Serialize5 `ct2` (`160` B) into `24560..24720` (`ct + 1408`).
    5. `b303..b304 (ret)`: copies `ct = ct1 ++ ct2` (`1568` B) to `sretPtr`, computes
       `H(ct) = SHA3-256(ct)` (`sym 0`) and `ss = SHAKE-256(K_bar ‖ H(ct), 32)` (`sym 11`),
       writes `ss` (`32` B) to `sretPtr + 1568..1600`, reclaims `ptsTo (ab 0) .full _` to
       `|==> planKeptRes (keptAllocaPlan 32992) ab`, and returns `[.int .w64 r0]`. -/
theorem kyberEncV5_reencV_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr zetasPtr : BitVec 64} {dqZ dq43 dq46 : Dfrac}
    {t0 t1 t2 t3 r0 r1 r2 r3 e2 : Poly16}
    {ft0 ft1 ft2 ft3 fr0 fr1 fr2 fr3 fe2 : Poly}
    {m kBar ct1 stack0 : List (BitVec 8)} {rs : RegEnv} {F : SepProp}
    (hCalls : KyberEncReencVCallsOk envCtx)
    (hSym37 : envCtx.symAddr 37 = zetasPtr + 134#64)
    (hSym44 : envCtx.symAddr 44 = zetasPtr + 248#64)
    (hSym45 : envCtx.symAddr 45 = zetasPtr + 124#64)
    (hAb : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hLen0 : stack0.length = 32992)
    (hmLen : m.length = 32)
    (hKBarLen : kBar.length = 32)
    (hCt1Len : ct1.length = 1408)
    (hSret : (stack0.drop 8).take 8 = leBytes64 sretPtr)
    (hM : ∀ p ∈ kyberEncMWordOffs,
      (stack0.drop p.1).take 4 = leBytes32 ((m.getD p.2 0#8).zeroExtend 32))
    (hE2 : (stack0.drop 1488).take 512 = poly16ToBytes e2)
    (hOff2720 : (stack0.drop 2000).take 16 = cst16_off2720Atom.bytes)
    (hOff2730 : (stack0.drop 2032).take 16 = cst16_off2730Atom.bytes)
    (hKBar : (stack0.drop 2544).take 32 = kBar)
    (hT0 : (stack0.drop 10800).take 512 = poly16ToBytes t0)
    (hT1 : (stack0.drop 11312).take 512 = poly16ToBytes t1)
    (hT2 : (stack0.drop 11824).take 512 = poly16ToBytes t2)
    (hT3 : (stack0.drop 12336).take 512 = poly16ToBytes t3)
    (hCt1 : (stack0.drop 23152).take 1408 = ct1)
    (hR0 : (stack0.drop 24768).take 512 = poly16ToBytes r0)
    (hR1 : (stack0.drop 25280).take 512 = poly16ToBytes r1)
    (hR2 : (stack0.drop 25792).take 512 = poly16ToBytes r2)
    (hR3 : (stack0.drop 26304).take 512 = poly16ToBytes r3)
    (ht0_b : PolyBounded16 4095 t0) (ht1_b : PolyBounded16 4095 t1)
    (ht2_b : PolyBounded16 4095 t2) (ht3_b : PolyBounded16 4095 t3)
    (hr0_b : PolyBounded16 4095 r0) (hr1_b : PolyBounded16 4095 r1)
    (hr2_b : PolyBounded16 4095 r2) (hr3_b : PolyBounded16 4095 r3)
    (he2_b : PolyBounded16 2 e2)
    (ht0_r : PolyRepresents t0 ft0) (ht1_r : PolyRepresents t1 ft1)
    (ht2_r : PolyRepresents t2 ft2) (ht3_r : PolyRepresents t3 ft3)
    (hr0_r : PolyRepresents r0 fr0) (hr1_r : PolyRepresents r1 fr1)
    (hr2_r : PolyRepresents r2 fr2) (hr3_r : PolyRepresents r3 fr3)
    (he2_r : PolyRepresents e2 fe2)
    (hPost : ∀ r0 : BitVec 64,
      let ct2 := compressAndEncode 5
        (polyAdd (polyAdd (polyInvNtt (vecDotNtt 4 #[ft0, ft1, ft2, ft3] #[fr0, fr1, fr2, fr3])) fe2)
          (decodeAndDecompress 1 m))
      let ct := ct1 ++ ct2
      let ss := shake256List 32 (kBar ++ sha3_256List ct)
      (ptsTo sretPtr .full (ct ++ ss) ∗ kyberEncReencVRoSep envCtx zetasPtr dqZ dq43 dq46 ∗ F) ⊢
        post [.int .w64 r0]) :
    (ptsTo (ab 0) .full stack0 ∗ ptsToUninit sretPtr 1600 ∗
      kyberEncReencVRoSep envCtx zetasPtr dqZ dq43 dq46 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 256 [.int .w64 (ab 0 + 10800#64), .int .w64 (ab 0 + 33056#64)] rs := by
  have hSub512 : ∀ {bs1 bs2 : List (BitVec 8)} {b1 b2 off : Nat},
      (bs1.drop b1).take 2048 = (bs2.drop b2).take 2048 → off + 512 ≤ 2048 →
      (bs1.drop (b1 + off)).take 512 = (bs2.drop (b2 + off)).take 512 := by
    intro bs1 bs2 b1 b2 off hEq hLe
    have h1 : (bs1.drop (b1 + off)).take 512 = (((bs1.drop b1).take 2048).drop off).take 512 := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
    have h2 : (bs2.drop (b2 + off)).take 512 = (((bs2.drop b2).take 2048).drop off).take 512 := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
    rw [h1, hEq, ← h2]
  -- Phase 6A: b256..b261 -> b262
  let F1 := ptsToUninit sretPtr 1600 ∗ ptsTo (envCtx.symAddr 46) dq46 cst8_off150Atom.bytes ∗ F
  refine Entails.trans (Q := ptsTo (ab 0) .full stack0 ∗
      ptsTo (envCtx.symAddr 43) dq43 cst16_off2740Atom.bytes ∗
      ptsTo zetasPtr dqZ zetaAtom.bytes ∗ F1)
    (by dsimp only [kyberEncReencVRoSep, F1]; sep_perm) ?_
  refine step_b256_to_b262 hCalls rfl hSym37 hAb hLen0 hmLen hE2 hM ?_
  intro stack1 hLen1 hSret1 h2000_1 h2032_1 hKBar1 hTAll1 hRAll1 hCt1_1 hE2_1 hMsg1 _hDotZero1 hSpill1
  -- Phase 6B: b262..b269 -> b270
  have hT0_1 : (stack1.drop 10800).take 512 = poly16ToBytes t0 := by
    rw [hSub512 hTAll1 (off := 0) (by omega)]; exact hT0
  have hT1_1 : (stack1.drop 11312).take 512 = poly16ToBytes t1 := by
    rw [hSub512 hTAll1 (off := 512) (by omega)]; exact hT1
  have hT2_1 : (stack1.drop 11824).take 512 = poly16ToBytes t2 := by
    rw [hSub512 hTAll1 (off := 1024) (by omega)]; exact hT2
  have hT3_1 : (stack1.drop 12336).take 512 = poly16ToBytes t3 := by
    rw [hSub512 hTAll1 (off := 1536) (by omega)]; exact hT3
  have hR0_1 : (stack1.drop 12880).take 512 = poly16ToBytes r0 := by
    rw [hSub512 hRAll1 (off := 0) (by omega)]; exact hR0
  have hR1_1 : (stack1.drop 13392).take 512 = poly16ToBytes r1 := by
    rw [hSub512 hRAll1 (off := 512) (by omega)]; exact hR1
  have hR2_1 : (stack1.drop 13904).take 512 = poly16ToBytes r2 := by
    rw [hSub512 hRAll1 (off := 1024) (by omega)]; exact hR2
  have hR3_1 : (stack1.drop 14416).take 512 = poly16ToBytes r3 := by
    rw [hSub512 hRAll1 (off := 1536) (by omega)]; exact hR3
  let F2 := ptsTo (envCtx.symAddr 43) dq43 cst16_off2740Atom.bytes ∗ F1
  refine Entails.trans (Q := ptsTo (ab 0) .full stack1 ∗ ptsTo zetasPtr dqZ zetaAtom.bytes ∗ F2)
    (by dsimp only [F2]; sep_perm) ?_
  have hBasesEq : extBases (prepInitBufs (ab 0) (envCtx.symAddr 43) zetasPtr dq43 dqZ stack0 e2 m) =
      extBases (prepInitBufs (ab 0) (envCtx.symAddr 43) zetasPtr dq43 dqZ stack1 e2 m) := by
    funext i; rcases i with _ | _ | _ | i <;> rfl
  rw [hBasesEq]
  refine step_b262_to_b270 hLen1 hT0_1 hT1_1 hT2_1 hT3_1 hR0_1 hR1_1 hR2_1 hR3_1 hSpill1 ?_
  intro stack2 hLen2 hSret2 h2000_2 h2032_2 hKBar2 hCt1_2 hMsg2 hE2_2 hDot2
  -- Phase 6C: b270..b298 -> b299
  let dot16 := kyberEncDot4Poly t0 t1 t2 t3 r0 r1 r2 r3
  have hDotSz : dot16.size = 256 := by
    have hD := neonVecDotNtt4_spec (fa := #[ft0, ft1, ft2, ft3]) (fb := #[fr0, fr1, fr2, fr3])
      ht0_b ht1_b ht2_b ht3_b hr0_b hr1_b hr2_b hr3_b
      (by simpa using ht0_r) (by simpa using ht1_r) (by simpa using ht2_r) (by simpa using ht3_r)
      (by simpa using hr0_r) (by simpa using hr1_r) (by simpa using hr2_r) (by simpa using hr3_r)
    exact hD.1.1
  have h2000_2' : (stack2.drop 2000).take 16 = cst16_off2720Atom.bytes :=
    h2000_2.trans (h2000_1.trans hOff2720)
  have h2032_2' : (stack2.drop 2032).take 16 = cst16_off2730Atom.bytes :=
    h2032_2.trans (h2032_1.trans hOff2730)
  refine step_b270_to_b299 hCalls hSym44 hSym45 hAb hLen2 hDotSz h2000_2' h2032_2' hDot2 ?_
  intro stack3 hLen3 hInv3 hPres3
  -- Phase 6D: b299..b302 -> b303
  have hMsg3 : (stack3.drop 24768).take 512 =
      poly16ToBytes ((decodeAndDecompress 1 m).map fun c => BitVec.ofNat 16 c) :=
    (hPres3 24768 512 (by omega)).trans (hMsg2.trans hMsg1)
  have hE2_3 : (stack3.drop 31456).take 512 = poly16ToBytes e2 :=
    (hPres3 31456 512 (by omega)).trans (hE2_2.trans hE2_1)
  let F3 := ptsTo zetasPtr dqZ zetaAtom.bytes ∗
    ptsTo (envCtx.symAddr 43) dq43 cst16_off2740Atom.bytes ∗ ptsToUninit sretPtr 1600 ∗ F
  refine Entails.trans (Q := ptsTo (ab 0) .full stack3 ∗
      ptsTo (envCtx.symAddr 46) dq46 cst8_off150Atom.bytes ∗ F3)
    (by dsimp only [F3, F2, F1]; sep_perm) ?_
  refine step_b299_to_b303 hLen3 hInv3 hMsg3 hE2_3 ?_
  intro stack4 hLen4 hCt2_4 hPres4
  -- Pure math bridge: ct2Ser5Bytes (reencVPoly16 ...) = compressAndEncode 5 (...)
  have hCt2Eq : ct2Ser5Bytes (reencVPoly16 (neonInvNttMontgomery16 dot16) e2
        ((decodeAndDecompress 1 m).map fun c => BitVec.ofNat 16 c)) =
      compressAndEncode 5
        (polyAdd (polyAdd (polyInvNtt (vecDotNtt 4 #[ft0, ft1, ft2, ft3] #[fr0, fr1, fr2, fr3])) fe2)
          (decodeAndDecompress 1 m)) :=
    kyberEnc_ct2Bytes_eq_compressAndEncode5 ht0_b ht1_b ht2_b ht3_b hr0_b hr1_b hr2_b hr3_b he2_b
      ht0_r ht1_r ht2_r ht3_r hr0_r hr1_r hr2_r hr3_r he2_r
  rw [hCt2Eq] at hCt2_4
  let ct2 := compressAndEncode 5
    (polyAdd (polyAdd (polyInvNtt (vecDotNtt 4 #[ft0, ft1, ft2, ft3] #[fr0, fr1, fr2, fr3])) fe2)
      (decodeAndDecompress 1 m))
  have hCt2Len : ct2.length = 160 := by
    dsimp only [ct2]; rw [← hCt2Eq]; exact ct2Ser5Bytes_length _
  have hSret4 : (stack4.drop 8).take 8 = leBytes64 sretPtr :=
    (hPres4 8 8 (by omega)).trans ((hPres3 8 8 (by omega)).trans (hSret2.trans (hSret1.trans hSret)))
  have hKBar4 : (stack4.drop 2544).take 32 = kBar :=
    (hPres4 2544 32 (by omega)).trans ((hPres3 2544 32 (by omega)).trans (hKBar2.trans (hKBar1.trans hKBar)))
  have hCt1_4 : (stack4.drop 23152).take 1408 = ct1 :=
    (hPres4 23152 1408 (by omega)).trans ((hPres3 23152 1408 (by omega)).trans (hCt1_2.trans (hCt1_1.trans hCt1)))
  have hCt4 : (stack4.drop 23152).take 1568 = ct1 ++ ct2 :=
    slice_concat (n1 := 1408) (n2 := 160) hCt1_4 hCt2_4
  -- Phase 7: b303..b304 -> ret
  refine Entails.trans (Q := ptsTo (ab 0) .full stack4 ∗ ptsToUninit sretPtr 1600 ∗
      (kyberEncReencVRoSep envCtx zetasPtr dqZ dq43 dq46 ∗ F))
    (by dsimp only [kyberEncReencVRoSep, F3]; sep_perm) ?_
  refine step_b303_to_ret hCalls hAb hLen4 (by simp [hCt1Len, hCt2Len]) hKBarLen hSret4 hKBar4 hCt4 ?_
  intro r0
  exact Entails.trans (by sep_perm) (hPost r0)

end

end LibsignalBinary.Proofs.Crypto.MlKem.KyberEncV5ReencV
