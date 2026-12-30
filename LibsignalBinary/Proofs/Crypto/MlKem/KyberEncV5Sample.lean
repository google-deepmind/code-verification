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
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncV5Prologue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5RejKeccak
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Core.FastExec

/-!
# ProofLib V5 Phase 2 for `neon::kyber_encapsulate` (`b11..b160` -> `b161`)

Steps `mlkemV5KyberEnc_l1` under `keptAllocaPlan 32992` from block `11`
(`args = kyberEncB11Args (ab 0) pkPtr`, `KyberEncPhase1Stack`) through `b11..b160` on a single flat
`32992`-byte stack cell (`ab 0`), delegating Keccak-f[1600] (`K1`–`K8`) and rejection ladders
(`b55..b88`, `b114..b147`) to `MlKemV5RejKeccak` and byte/slice/stack operations to
`MlKemV5SymEngine`, exiting at block `161` with `kyberEncB161Args (ab 0)` and
`KyberEncPhase2Stack`.
-/

set_option autoImplicit false

open scoped ProofLib.Core.FastExec

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberEncV5Sample

open Arm64 (leBytes16 leBytes32 leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AsmCore (word16OfBytesLE word32OfBytesLE word64OfBytesLE word128OfBytesLE)
open AtomSep (Dfrac SepProp Entails emp ptsTo ptsTo_append)
open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open CryptoGames.SHA3 (KeccakState keccakF1600 keccakF1600Round keccakRoundConstants
  sha3_256List sha3_512List keccakAbsorb keccakExtractRate keccakPermuteN)
open CryptoGames.MLKEM (Poly Poly16 zeroPoly byteDecodeMod sampleNtt sampleMatrixWith mlkemQ
  Shake128MatrixTerminates parseRej12Candidates shake128FirstBlocks)
open GeneratedLean.VDec.MlKemV5KyberEncDecomp (mlkemV5KyberEnc_l1)
open LibsignalBinary.Generated.Crypto (
  cst16_off2550Atom cst16_off2560Atom cst16_off2570Atom cst16_off2580Atom cst16_off2590Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  keccakRcAtom keccakRcAtom_word64 dualLane
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (
  keccakRcAtom_bytes_len cst16_off2550_word128 cst16_off2560_word128
  cst16_off2570_word128 cst16_off2580_word128 cst16_off2590_word128
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs (
  poly16ToBytes poly16ToBytes_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (Mat4Represents)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncV5Prologue (
  kyberEncB11Args kyberEncMWordOffs KyberEncPhase1Stack kyberEncV5_keptPlan_valid
)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (
  evalMlKemRaw evalMlKemRaw_sound keptAllocaPlan bufReaches_keptAllocaPlan
  lookupNat disjointRange evalPromotedOps_append_bind
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  RejSlotRawInv RejSlotClampedInv clampSampled
  parseRej12Chunk24 rejWriteCandidates rejChunkStepPure rejChunksFoldPure
  packHalfwordsLE packHalfwordsLE_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute (
  KParamDesc KExitDesc evalLoopParams evalLoopExitArgs
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak (
  shake128Seed shake128InitState keccakF1600_shake128InitState
  sampleMatrixWith_getD_4_false sampleMatrixPoly_of_clamped256
)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine (
  disjointRange_iff lookupNat_mem lookupNat_filter_of_mem
  updateBytes_length updateBytes_slice_eq updateBytes_slice_disjoint
  updateBytes_getElem?_inside updateBytes_getElem?_outside list_slice_eq_of_getElem?
  slice_of_slice slice_append_eq bv64_add_ofNat_add bv64_add_neg_ofNat bv64_align16_or
  bv64_add_toNat_le bv64_page_add_off ptsTo_split_slice ptsTo_merge_slice ptsTo_split_two_disjoint
  interpBufMem_pair_init allDisjoint arm64WpFuncM_isaRaw_preserveLow64
  arm64WpPromotedBlock_kept_of_bufReaches
)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5RejKeccak (
  bufMem_replaceAt_singleton list_set_eq_self
  KeccakLoopCfg checkKeccak24Flat bufReaches_keccak24_of_check
  RVal checkRejLadderWith bufReaches_rejLadderWith_flat_of_check
)

/-! ## 1. Public Callee Contracts, `.rodata` Context, `b161` Args, & Phase-2 Stack Invariant -/

/-- External `memset` contract at `(sym := 2, ccId := 1)` for `712`-byte and `2176`-byte zero-fills
    used inside `b13` and `b22`. -/
@[expose] def KyberEncSampleMemsetOk (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (n : Nat) (oldBs : List (BitVec 8)),
    oldBs.length = n → (n = 712 ∨ n = 2176) →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 2 1 spec ∧
      (∀ dst : BitVec 64,
        dst.toNat + n ≤ 2 ^ 64 →
        ptsTo dst .full oldBs ⊢
          spec.pre [.int .w64 dst, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 n)]) ∧
      (∀ dst : BitVec 64, ∀ rets : List Val,
        spec.post [.int .w64 dst, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 n)] rets ⊢
          ptsTo dst .full (List.replicate n 0#8) ∗ ⌜rets = [.int .w64 dst]⌝)

/-- External `memcpy` contract at `(sym := 4, ccId := 1)` for `512`-byte and `520`-byte
    full-ownership copies used inside `b11` and `b157..b160`. -/
@[expose] def KyberEncSampleMemcpyOk (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (n : Nat) (dstBs srcBs : List (BitVec 8)),
    dstBs.length = n → srcBs.length = n → (n = 512 ∨ n = 520) →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 4 1 spec ∧
      (∀ dst src : BitVec 64,
        dst.toNat + n ≤ 2 ^ 64 → src.toNat + n ≤ 2 ^ 64 →
        (ptsTo dst .full dstBs ∗ ptsTo src .full srcBs) ⊢
          spec.pre [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 n)]) ∧
      (∀ dst src : BitVec 64, ∀ rets : List Val,
        spec.post [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 n)] rets ⊢
          ptsTo dst .full srcBs ∗ ptsTo src .full srcBs ∗ ⌜rets = [.int .w64 dst]⌝)

/-- Read-only `.rodata` atoms accessed in `kyber_encapsulate` Phase 2 (`sym 5..10`). -/
@[expose] def kyberEncSampleRoSep (envCtx : Arm64EnvCtx) : SepProp :=
  ptsTo (envCtx.symAddr 5) .discarded cst16_off2550Atom.bytes ∗
  ptsTo (envCtx.symAddr 6) .discarded cst16_off2560Atom.bytes ∗
  ptsTo (envCtx.symAddr 7) .discarded keccakRcAtom.bytes ∗
  ptsTo (envCtx.symAddr 8) .discarded cst16_off2570Atom.bytes ∗
  ptsTo (envCtx.symAddr 9) .discarded cst16_off2590Atom.bytes ∗
  ptsTo (envCtx.symAddr 10) .discarded cst16_off2580Atom.bytes

/-- Exact 2 entry arguments `[x22, x29]` passed from `b12` into `b161`. -/
@[expose] def kyberEncB161Args (ab0 : BitVec 64) : List Val :=
  [.int .w64 (ab0 + 26816#64), .int .w64 (ab0 + 33056#64)]

/-- Complete stack-frame invariant on `alloca 0` (`32992` B at `ab 0`) upon entering block `161`
    after Phase 2 (`memcpy t_hat[3]` + `SampleNTT` 4×4 matrix `A^T`). -/
structure KyberEncPhase2Stack
    (ab0 sretPtr : BitVec 64) (pk rand : List (BitVec 8))
    (aMat16 : Fin 4 → Fin 4 → Poly16) (stack : List (BitVec 8)) : Prop where
  len : stack.length = 32992
  sretPtr_eq : (stack.drop 8).take 8 = leBytes64 sretPtr
  mWords_eq : ∀ p ∈ kyberEncMWordOffs,
    (stack.drop p.1).take 4 = leBytes32 (((sha3_256List rand).getD p.2 0#8).zeroExtend 32)
  ptr29160_eq : (stack.drop 232).take 8 = leBytes64 (ab0 + 29160#64)
  m_eq : (stack.drop 2480).take 32 = sha3_256List rand
  hPk_copy_eq : (stack.drop 2512).take 32 = sha3_256List pk
  kBar_eq : (stack.drop 2544).take 32 = (sha3_512List (sha3_256List rand ++ sha3_256List pk)).take 32
  coins_eq : (stack.drop 2576).take 32 = (sha3_512List (sha3_256List rand ++ sha3_256List pk)).drop 32
  aMat_eq : ∀ r c : Fin 4,
    (stack.drop (12880 + 2048 * r.1 + 512 * c.1)).take 512 = poly16ToBytes (aMat16 r c)
  aMat_rep : Mat4Represents aMat16 (sampleMatrixWith sampleNtt 4 ((pk.drop 1536).take 32) false)
  tHat0_eq : (stack.drop 21072).take 512 =
    poly16ToBytes ((byteDecodeMod 12 ((pk.drop 0).take 384)).map (BitVec.ofNat 16 ·))
  tHat1_eq : (stack.drop 21584).take 512 =
    poly16ToBytes ((byteDecodeMod 12 ((pk.drop 384).take 384)).map (BitVec.ofNat 16 ·))
  tHat2_eq : (stack.drop 22096).take 512 =
    poly16ToBytes ((byteDecodeMod 12 ((pk.drop 768).take 384)).map (BitVec.ofNat 16 ·))
  tHat3_eq : (stack.drop 22608).take 512 =
    poly16ToBytes ((byteDecodeMod 12 ((pk.drop 1152).take 384)).map (BitVec.ofNat 16 ·))
  tailZero32_eq : (stack.drop 23120).take 32 = List.replicate 32 0#8
  hPk_eq : (stack.drop 32944).take 32 = sha3_256List pk

/-! ## 2. Keccak-f[1600] 24-Round Loop Configs (`K1`–`K8`) via `MlKemV5RejKeccak` -/

private def kencK1Cfg : KeccakLoopCfg :=
  KeccakLoopCfg.ofInOut
    [.rcOff, .pass 0, .pass 1, .rcBase, .pass 2, .pass 3, .pass 4, .pass 5, .lane 0, .pass 6, .pass 7, .pass 8, .lane 3, .lane 19, .lane 22, .lane 13, .lane 9, .lane 8, .lane 15, .lane 4, .lane 14, .lane 23, .lane 5, .lane 24, .lane 10, .lane 11, .lane 6, .lane 1, .lane 20, .lane 18, .lane 12, .lane 21, .lane 2, .lane 17, .lane 16]
    [(1552, none), (1568, none), (1584, none), (1600, none), (1680, some 7), (1696, none), (1712, none), (1728, none), (2096, none), (2464, none)]
    [(1552, some 1), (1568, some 2), (1584, none), (1600, none), (1680, some 7), (1696, none), (1712, none), (1728, none), (2096, some 3), (2464, none)]
    [.pass 0, .pass 1, .rcBase, .pass 2, .pass 3, .pass 4, .pass 5, .lane 0, .pass 6, .pass 7, .pass 8, .lane 19, .lane 22, .lane 13, .lane 9, .lane 8, .lane 15, .lane 4, .lane 14, .lane 23, .lane 5, .lane 24, .lane 10, .lane 11, .lane 6, .lane 20, .lane 18, .lane 12, .lane 21, .lane 17, .lane 16]

private def kencK2Cfg : KeccakLoopCfg :=
  KeccakLoopCfg.ofInOut
    [.rcOff, .pass 0, .pass 1, .rcBase, .pass 2, .pass 3, .pass 4, .pass 5, .pass 6, .lane 0, .pass 7, .pass 8, .lane 3, .lane 8, .lane 18, .lane 14, .lane 11, .lane 10, .lane 19, .lane 24, .lane 5, .lane 6, .lane 1, .lane 15, .lane 13, .lane 21, .lane 2, .lane 16, .lane 12, .lane 22, .lane 17, .lane 20, .lane 23]
    [(1488, none), (1504, some 7), (1520, none), (1536, some 9), (1648, none), (1664, none), (1920, some 4), (2064, none), (2368, none), (2464, none)]
    [(1488, some 1), (1504, some 7), (1520, none), (1536, some 9), (1648, none), (1664, none), (1920, some 4), (2064, none), (2368, none), (2464, none)]
    [.pass 0, .pass 1, .rcBase, .pass 2, .pass 3, .pass 4, .pass 5, .pass 6, .lane 0, .pass 7, .pass 8, .lane 3, .lane 8, .lane 18, .lane 14, .lane 11, .lane 10, .lane 19, .lane 24, .lane 5, .lane 6, .lane 15, .lane 13, .lane 21, .lane 2, .lane 16, .lane 12, .lane 22, .lane 17, .lane 20, .lane 23]

private def kencK3Cfg : KeccakLoopCfg :=
  KeccakLoopCfg.ofInOut
    [.rcOff, .pass 0, .pass 1, .rcBase, .pass 2, .pass 3, .pass 4, .pass 5, .pass 6, .lane 1, .lane 19, .pass 7, .pass 8, .lane 2, .lane 8, .lane 9, .lane 15, .lane 14, .lane 17, .lane 0, .lane 13, .lane 24, .lane 22, .lane 10, .lane 6, .lane 20, .lane 16, .lane 11, .lane 21, .lane 7, .lane 12, .lane 3, .lane 18, .lane 23, .lane 5]
    [(1296, none), (1312, none), (1328, none), (1344, none), (1360, none), (1456, none), (1472, none), (1632, some 4), (2080, none), (2400, none), (2464, none)]
    [(1296, some 1), (1312, some 2), (1328, some 3), (1344, none), (1360, none), (1456, none), (1472, none), (1632, some 4), (2080, none), (2400, none), (2464, none)]
    [.pass 0, .pass 1, .rcBase, .pass 2, .pass 3, .pass 4, .pass 5, .pass 6, .lane 1, .lane 19, .pass 7, .pass 8, .lane 2, .lane 8, .lane 9, .lane 15, .lane 14, .lane 17, .lane 0, .lane 13, .lane 24, .lane 22, .lane 10, .lane 6, .lane 20, .lane 16, .lane 11, .lane 21, .lane 7, .lane 12, .lane 3, .lane 18, .lane 23, .lane 5]

private def kencK4Cfg : KeccakLoopCfg :=
  KeccakLoopCfg.ofInOut
    [.rcOff, .pass 0, .pass 1, .rcBase, .pass 2, .pass 3, .pass 4, .pass 5, .pass 6, .lane 0, .pass 7, .pass 8, .lane 2, .lane 1, .lane 9, .lane 10, .lane 14, .lane 17, .lane 6, .lane 13, .lane 24, .lane 22, .lane 18, .lane 7, .lane 4, .lane 12, .lane 16, .lane 19, .lane 21, .lane 20, .lane 8, .lane 15, .lane 3, .lane 11, .lane 23, .lane 5]
    [(1760, none), (1824, none), (1840, none), (1856, none), (1872, none), (1888, none), (2080, none), (2352, none), (2384, none), (2400, none), (2416, none), (2432, none), (2448, none), (2464, none)]
    [(1760, some 5), (1824, none), (1840, some 6), (1856, none), (1872, none), (1888, none), (2080, none), (2352, none), (2384, some 3), (2400, none), (2416, none), (2432, none), (2448, some 2), (2464, some 4)]
    [.pass 0, .pass 1, .rcBase, .pass 2, .pass 3, .pass 4, .pass 5, .pass 6, .lane 0, .pass 7, .pass 8, .lane 1, .lane 9, .lane 10, .lane 14, .lane 17, .lane 13, .lane 24, .lane 22, .lane 18, .lane 7, .lane 12, .lane 16, .lane 19, .lane 21, .lane 20, .lane 8, .lane 15, .lane 11, .lane 23]

private def kencK5Cfg : KeccakLoopCfg :=
  KeccakLoopCfg.ofInOut
    [.rcOff, .pass 0, .pass 1, .rcBase, .pass 2, .pass 3, .pass 4, .pass 5, .pass 6, .pass 7, .pass 8, .lane 2, .lane 7, .lane 12, .lane 11, .lane 0, .lane 1, .lane 19, .lane 16, .lane 22, .lane 6, .lane 21, .lane 13, .lane 23, .lane 18, .lane 17, .lane 10, .lane 20, .lane 15, .lane 14, .lane 24, .lane 5]
    [(1280, none), (1376, none), (1392, none), (1408, none), (1424, none), (1440, none), (1616, some 3), (1904, some 8), (2000, some 9), (2032, some 4), (2368, none), (2416, none), (2432, none)]
    [(1280, some 1), (1376, none), (1392, none), (1408, none), (1424, none), (1440, none), (1616, some 3), (1904, some 8), (2000, some 9), (2032, some 4), (2368, none), (2416, none), (2432, none)]
    [.pass 0, .pass 1, .rcBase, .pass 2, .pass 3, .pass 4, .pass 5, .pass 6, .pass 7, .pass 8, .lane 2, .lane 7, .lane 12, .lane 11, .lane 0, .lane 1, .lane 19, .lane 16, .lane 22, .lane 6, .lane 21, .lane 13, .lane 23, .lane 18, .lane 17, .lane 10, .lane 20, .lane 15, .lane 14, .lane 24, .lane 5]

private def kencK6Cfg : KeccakLoopCfg :=
  KeccakLoopCfg.ofInOut
    [.rcOff, .pass 0, .pass 1, .rcBase, .pass 2, .pass 3, .pass 4, .pass 5, .pass 6, .lane 9, .lane 0, .lane 17, .pass 7, .pass 8, .lane 1, .lane 14, .lane 8, .lane 2, .lane 10, .lane 11, .lane 21, .lane 18, .lane 23, .lane 19, .lane 20, .lane 22, .lane 24, .lane 16]
    [(1776, none), (1792, some 12), (1808, none), (1936, some 15), (1952, none), (1968, some 7), (1984, none), (2064, none), (2256, some 3), (2272, some 5), (2288, some 13), (2304, none), (2320, some 6), (2336, none), (2368, none), (2416, none), (2432, some 4)]
    [(1776, none), (1792, some 12), (1808, none), (1936, some 15), (1952, none), (1968, some 7), (1984, none), (2064, none), (2256, some 3), (2272, some 5), (2288, some 13), (2304, none), (2320, some 6), (2336, none), (2368, none), (2416, none), (2432, some 4)]
    [.pass 0, .pass 1, .rcBase, .pass 2, .pass 3, .pass 4, .pass 5, .pass 6, .lane 9, .lane 0, .lane 17, .pass 7, .pass 8, .lane 1, .lane 14, .lane 8, .lane 2, .lane 10, .lane 11, .lane 21, .lane 18, .lane 23, .lane 19, .lane 20, .lane 22, .lane 24, .lane 16]

private def kencK7Cfg : KeccakLoopCfg :=
  KeccakLoopCfg.ofInOut
    [.pass 0, .rcOff, .pass 1, .pass 2, .rcBase, .pass 3, .pass 4, .pass 5, .pass 6, .pass 7, .lane 0, .lane 5, .lane 23, .pass 8, .pass 9, .lane 1, .lane 8, .lane 3, .lane 16, .lane 24, .lane 13, .lane 2, .lane 14, .lane 7, .lane 19, .lane 22, .lane 11, .lane 12, .lane 6, .lane 18, .lane 21, .lane 9, .lane 10, .lane 20, .lane 17, .lane 4]
    [(2096, none), (2128, some 15), (2144, none), (2192, none), (2208, none), (2224, none), (2240, none), (2352, none), (2384, none), (2400, none), (2448, none), (2464, none)]
    [(2096, none), (2128, some 15), (2144, some 1), (2192, none), (2208, none), (2224, none), (2240, none), (2352, none), (2384, none), (2400, none), (2448, some 2), (2464, some 4)]
    [.pass 0, .pass 1, .pass 2, .rcBase, .pass 3, .pass 4, .pass 5, .pass 6, .pass 7, .lane 0, .lane 5, .lane 23, .pass 8, .pass 9, .lane 1, .lane 8, .lane 3, .lane 16, .lane 24, .lane 13, .lane 2, .lane 14, .lane 7, .lane 19, .lane 22, .lane 11, .lane 12, .lane 6, .lane 18, .lane 21, .lane 9, .lane 10, .lane 20, .lane 17, .lane 4]

private def kencK8Cfg : KeccakLoopCfg :=
  KeccakLoopCfg.ofInOut
    [.pass 0, .pass 1, .pass 2, .rcOff, .pass 3, .pass 4, .rcBase, .pass 5, .pass 6, .pass 7, .pass 8, .pass 9, .pass 10, .pass 11, .lane 14, .lane 21, .lane 18, .lane 7, .lane 16, .lane 23, .lane 24, .lane 0, .lane 12, .lane 22, .lane 15, .lane 19, .lane 13, .lane 11, .lane 6, .lane 17, .lane 8, .lane 20]
    [(2096, none), (2112, some 2), (2160, some 10), (2176, some 1), (2256, some 3), (2272, some 5), (2288, none), (2304, none), (2320, none), (2336, none), (2368, none), (2416, some 9), (2432, some 4)]
    [(2096, none), (2112, some 2), (2160, some 10), (2176, some 1), (2256, some 3), (2272, some 5), (2288, none), (2304, none), (2320, none), (2336, none), (2368, none), (2416, some 9), (2432, some 4)]
    [.pass 0, .pass 1, .pass 2, .pass 3, .pass 4, .rcBase, .pass 5, .pass 6, .pass 7, .pass 8, .pass 9, .pass 10, .pass 11, .lane 14, .lane 21, .lane 18, .lane 7, .lane 16, .lane 23, .lane 24, .lane 0, .lane 12, .lane 22, .lane 15, .lane 19, .lane 13, .lane 11, .lane 6, .lane 17, .lane 8, .lane 20]

private theorem kencK1_chk : checkKeccak24Flat mlkemV5KyberEnc_l1 14 18 32992 kencK1Cfg = true := by rfl_kernel
private theorem kencK2_chk : checkKeccak24Flat mlkemV5KyberEnc_l1 19 22 32992 kencK2Cfg = true := by rfl_kernel
private theorem kencK3_chk : checkKeccak24Flat mlkemV5KyberEnc_l1 23 27 32992 kencK3Cfg = true := by rfl_kernel
private theorem kencK4_chk : checkKeccak24Flat mlkemV5KyberEnc_l1 28 32 32992 kencK4Cfg = true := by rfl_kernel
private theorem kencK5_chk : checkKeccak24Flat mlkemV5KyberEnc_l1 33 37 32992 kencK5Cfg = true := by rfl_kernel
private theorem kencK6_chk : checkKeccak24Flat mlkemV5KyberEnc_l1 38 42 32992 kencK6Cfg = true := by rfl_kernel
private theorem kencK7_chk : checkKeccak24Flat mlkemV5KyberEnc_l1 97 101 32992 kencK7Cfg = true := by rfl_kernel
private theorem kencK8_chk : checkKeccak24Flat mlkemV5KyberEnc_l1 103 107 32992 kencK8Cfg = true := by rfl_kernel

/-! ## 3. Flat-Stack Rejection-Sampling Loops (`b50..b88`, `b109..b147`) via `MlKemV5RejKeccak` -/

private def rejInitEnv (nPass : Nat) : List RVal :=
  (List.range nPass).map (fun i => if i == 4 then .sampled else .pass i) ++
    [.slotPtr, .ldAddr 11, .pass (nPass + 2)]

private def rejExitEnv (nPass : Nat) : List RVal :=
  rejInitEnv nPass ++ [.acc 0]

private theorem rejChunksFoldPure_succ_drop (bs : List (BitVec 8)) (off n s : Nat)
    (hws : List (BitVec 16)) :
    rejChunksFoldPure (bs.drop off) (n + 1) s hws =
      let res := rejChunkStepPure s hws ((bs.drop off).take 24)
      rejChunksFoldPure (bs.drop (off + 24)) n res.1 res.2 := by
  unfold rejChunksFoldPure
  rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  simp only [Nat.mul_zero, List.drop_zero]
  have hFn : (fun (p : Nat × List (BitVec 16)) (i : Nat) =>
      rejChunkStepPure p.1 p.2 (((bs.drop off).drop (24 * (i + 1))).take 24)) =
      (fun (p : Nat × List (BitVec 16)) (i : Nat) =>
      rejChunkStepPure p.1 p.2 (((bs.drop (off + 24)).drop (24 * i)).take 24)) := by
    funext p i
    rw [List.drop_drop, List.drop_drop, show off + 24 * (i + 1) = off + 24 + 24 * i by omega]
  exact congrArg (fun f => List.foldl f (rejChunkStepPure s hws ((bs.drop off).take 24)) (List.range n)) hFn

private theorem envGet_eq_getD (xs : List Val) (i : Nat) : envGet xs i = xs.getD i (.int .w64 0#64) := by
  induction xs generalizing i with | nil => rfl | cons _ _ ih => cases i with | zero => rfl | succ j => exact ih j

private theorem envGet_eq_getElem {xs : List Val} {i : Nat} (hi : i < xs.length) : envGet xs i = xs[i] := by
  rw [envGet_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem envGet_append_right {xs ys : List Val} {i : Nat} (hi : xs.length ≤ i) :
    envGet (xs ++ ys) i = envGet ys (i - xs.length) := by
  rw [envGet_eq_getD, envGet_eq_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right hi]

private theorem envGetList_prefix_tail {k n : Nat} (pre suf tail : List Val)
    (hPre : pre.length = k) (hTail : tail.length = n) :
    envGetList (pre ++ (tail.reverse ++ suf)) ((List.range n).map (fun i => k + n - 1 - i)) = tail := by
  simp only [envGetList, List.map_map]; apply List.ext_getElem
  · simp [hTail]
  · intro i h1 _; simp only [List.getElem_map, List.getElem_range]
    have hi : i < n := by simpa using h1
    change envGet (pre ++ (tail.reverse ++ suf)) (k + n - 1 - i) = tail[i]
    rw [envGet_append_right (by rw [hPre]; omega), show k + n - 1 - i - pre.length = n - 1 - i by omega,
      envGet_eq_getElem (by simp [hTail]; omega), List.getElem_append_left (by simp [hTail]; omega), List.getElem_reverse]
    congr 1; omega

private theorem envGetList_rev_shift (prefixVals xs : List Val) :
    envGetList (prefixVals ++ xs.reverse)
      ((List.range xs.length).map (fun i => prefixVals.length + xs.length - 1 - i)) = xs := by
  simpa using envGetList_prefix_tail (k := prefixVals.length) (n := xs.length) prefixVals [] xs rfl rfl

private def kencRejTopoOffs : List Nat :=
  [0, 1, 2, 3, 4, 5, 20, 6, 21, 7, 22, 8, 23, 9, 24, 10, 25, 11, 26, 12, 27, 13, 28,
   14, 29, 15, 30, 16, 31, 17, 32, 18, 19, 33]

private def checkRejChunkLoop (fn : V4Fn) (bCheck bLadder bAdd bDec bDone : BlockId)
    (nPass : Nat) : Bool :=
  Nat.ble 5 nPass &&
  checkRejLadderWith fn bLadder bAdd (rejInitEnv nPass) (rejExitEnv nPass) (kencRejTopoOffs.map (bLadder + ·)) &&
  (match fn.blocks[bCheck]? with
   | some blk =>
     let idxs := (List.range (nPass + 3)).map (fun i => nPass + 9 - i)
     blk.params.length == nPass + 3 &&
     blk.ops == [
       .pure (.const .w64 256#64) [],
       .pure (.bin .sub .w64) [nPass - 1, 0],
       .pure (.const .w64 0#64) [],
       .pure (.cmp .slt .w64) [1, 0],
       .pure (.cmp .eq .w64) [2, 1],
       .pure (.cmp .uge .w64) [nPass + 3, 4],
       .pure (.ovf .subS .w64) [nPass + 4, 5]] &&
     blk.term == .condBr 1 bDec idxs bLadder idxs
   | none => false) &&
  (match fn.blocks[bAdd]? with
   | some blk =>
     let idxs := (List.range (nPass + 3)).map (fun i => if i == 4 then 0 else nPass + 4 - i)
     blk.params.length == nPass + 4 &&
     blk.ops == [.pure (.bin .add .w64) [0, nPass - 1]] &&
     blk.term == .br bDec idxs
   | none => false) &&
  (match fn.blocks[bDec]? with
   | some blk =>
     let passIdxs := (List.range nPass).map (fun i => nPass + 11 - i)
     blk.params.length == nPass + 3 &&
     blk.ops == [
       .pure (.const .w64 1#64) [],
       .pure (.bin .sub .w64) [1, 0],
       .pure (.const .w64 0#64) [],
       .pure (.cmp .slt .w64) [1, 0],
       .pure (.cmp .eq .w64) [2, 1],
       .pure (.cmp .uge .w64) [5, 4],
       .pure (.ovf .subS .w64) [6, 5],
       .pure (.const .w64 24#64) [],
       .pure (.bin .add .w64) [9, 0]] &&
     blk.term == .condBr 4 bDone passIdxs bCheck (passIdxs ++ [11, 0, 7])
   | none => false)

private def rejChunkArgs (passVals : List Val) (sampled : Nat) (slotPtr chunkPtr11 : BitVec 64)
    (rem : Nat) : List Val :=
  passVals.set 4 (.int .w64 (BitVec.ofNat 64 sampled)) ++
    [.int .w64 slotPtr, .int .w64 chunkPtr11, .int .w64 (BitVec.ofNat 64 rem)]

private theorem rejChunkArgs_eq_initEnv {passVals : List Val} {nPass sampled rem acc : Nat}
    (hLen : passVals.length = nPass) (_h5 : 5 ≤ nPass)
    (slotPtr chunkBase : BitVec 64) (chunk : List (BitVec 8)) :
    (rejInitEnv nPass).map (RVal.denote
      (passVals ++ [.int .w64 slotPtr, .int .w64 (chunkBase + 11#64), .int .w64 (BitVec.ofNat 64 rem)])
      sampled slotPtr chunkBase chunk acc) =
      rejChunkArgs passVals sampled slotPtr (chunkBase + 11#64) rem := by
  unfold rejInitEnv rejChunkArgs
  apply List.ext_getElem
  · simp [hLen]
  · intro i h1 h2
    simp only [List.length_map, List.length_append, List.length_range, List.length_cons,
      List.length_nil] at h1
    rw [List.getElem_map]
    by_cases hi : i < nPass
    · rw [List.getElem_append_left (by simp [hi]), List.getElem_map, List.getElem_range]
      rw [List.getElem_append_left (by simp [hLen, hi])]
      by_cases h4 : i = 4
      · subst h4; simp [RVal.denote]
      · simp only [h4, beq_iff_eq, ↓reduceIte, RVal.denote, List.getElem_set_ne (Ne.symm h4)]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          List.getElem?_eq_getElem (by omega), Option.getD_some]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp [hLen]; omega)]
      have hOff : i - nPass = 0 ∨ i - nPass = 1 ∨ i - nPass = 2 := by omega
      rcases hOff with h0 | h1' | h2'
      · simp [hLen, h0, RVal.denote]
      · simp [hLen, h1', RVal.denote]
      · simp only [List.length_map, List.length_range, h2', List.getElem_cons_succ,
          List.getElem_cons_zero, List.length_set, RVal.denote]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
        simp [hLen, h2']

private theorem envGet_zero (x : Val) (xs : List Val) : envGet (x :: xs) 0 = x := rfl
private theorem envGet_succ (x : Val) (xs : List Val) (n : Nat) : envGet (x :: xs) (n + 1) = envGet xs n := rfl

private theorem rejChunkArgs_rev_sampled {passVals : List Val} {nPass sampled rem : Nat}
    (hLen : passVals.length = nPass) (h5 : 5 ≤ nPass) (slotPtr chunkPtr11 : BitVec 64) :
    envGet (rejChunkArgs passVals sampled slotPtr chunkPtr11 rem).reverse (nPass - 2) =
      .int .w64 (BitVec.ofNat 64 sampled) := by
  unfold rejChunkArgs; rw [List.reverse_append]
  set ps := passVals.set 4 (.int .w64 (BitVec.ofNat 64 sampled))
  have hPsLen : ps.length = nPass := by simp [ps, hLen]
  rw [envGet_append_right (by simp; omega)]
  have hIdx : nPass - 2 - ([Val.int .w64 slotPtr, .int .w64 chunkPtr11, .int .w64 (BitVec.ofNat 64 rem)].reverse).length =
      ps.length - 1 - 4 := by simp [hPsLen]; omega
  rw [hIdx, envGet_eq_getElem (by simp [hPsLen]; omega), List.getElem_reverse]
  have h4 : ps[ps.length - 1 - (ps.length - 1 - 4)]'(by omega) = ps[4]'(by omega) := by congr 1; omega
  rw [h4]; simp [ps]

private theorem rejExitEnv_eq_chunkArgs {passVals : List Val} {nPass sampled rem acc : Nat}
    (hLen : passVals.length = nPass) (h5 : 5 ≤ nPass)
    (slotPtr chunkBase : BitVec 64) (chunk : List (BitVec 8)) :
    (rejExitEnv nPass).map (RVal.denote
      (passVals ++ [.int .w64 slotPtr, .int .w64 (chunkBase + 11#64), .int .w64 (BitVec.ofNat 64 rem)])
      sampled slotPtr chunkBase chunk acc) =
      rejChunkArgs passVals sampled slotPtr (chunkBase + 11#64) rem ++
        [.int .w64 (BitVec.ofNat 64 acc)] := by
  unfold rejExitEnv
  rw [List.map_append, List.map_singleton, rejChunkArgs_eq_initEnv hLen h5]
  simp [RVal.denote]

private theorem envGetList_rejAdd_update {passVals : List Val} {nPass sampled newSampled rem : Nat}
    (hPassLen : passVals.length = nPass) (h5 : 5 ≤ nPass)
    (slotPtr chunkPtr11 : BitVec 64) (v1 : Val) :
    envGetList (.int .w64 (BitVec.ofNat 64 newSampled) :: v1 ::
        (rejChunkArgs passVals sampled slotPtr chunkPtr11 rem).reverse)
      ((List.range (nPass + 3)).map (fun i => if i = 4 then 0 else nPass + 4 - i)) =
      rejChunkArgs passVals newSampled slotPtr chunkPtr11 rem := by
  set a0 := rejChunkArgs passVals sampled slotPtr chunkPtr11 rem
  have hA0Len : a0.length = nPass + 3 := by simp [a0, rejChunkArgs, hPassLen]
  simp only [envGetList, List.map_map]; apply List.ext_getElem
  · simp [rejChunkArgs, hPassLen]
  · intro i h1 _; simp only [List.getElem_map, List.getElem_range]
    have hi : i < nPass + 3 := by simpa using h1
    change envGet (.int .w64 (BitVec.ofNat 64 newSampled) :: v1 :: a0.reverse) (if i = 4 then 0 else nPass + 4 - i) = _
    by_cases h4 : i = 4
    · subst h4; simp [rejChunkArgs, hPassLen, show 4 < nPass by omega]
    · simp only [h4, ↓reduceIte]
      rw [show (.int .w64 (BitVec.ofNat 64 newSampled) :: v1 :: a0.reverse) =
        [.int .w64 (BitVec.ofNat 64 newSampled), v1] ++ a0.reverse from rfl,
        envGet_append_right (by simp; omega)]
      simp only [List.length_cons, List.length_nil]
      rw [show nPass + 4 - i - 2 = a0.length - 1 - i by omega, envGet_eq_getElem (by simp; omega), List.getElem_reverse]
      have hIdx : a0[a0.length - 1 - (a0.length - 1 - i)]'(by omega) = a0[i]'(by omega) := by congr 1; omega
      rw [hIdx]; dsimp only [a0, rejChunkArgs]; apply Option.some.inj
      have hL := List.getElem?_eq_getElem (l := passVals.set 4 (.int .w64 (BitVec.ofNat 64 sampled)) ++
          [.int .w64 slotPtr, .int .w64 chunkPtr11, .int .w64 (BitVec.ofNat 64 rem)]) (i := i) (by simp [hPassLen]; omega)
      have hR := List.getElem?_eq_getElem (l := passVals.set 4 (.int .w64 (BitVec.ofNat 64 newSampled)) ++
          [.int .w64 slotPtr, .int .w64 chunkPtr11, .int .w64 (BitVec.ofNat 64 rem)]) (i := i) (by simp [hPassLen]; omega)
      refine hL.symm.trans (Eq.trans ?_ hR)
      by_cases hip : i < nPass
      · rw [List.getElem?_append_left (by simp [hPassLen, hip]), List.getElem?_append_left (by simp [hPassLen, hip]),
          List.getElem?_set_ne (Ne.symm h4), List.getElem?_set_ne (Ne.symm h4)]
      · rw [List.getElem?_append_right (by simp [hPassLen]; omega), List.getElem?_append_right (by simp [hPassLen]; omega)]
        simp [hPassLen]

private theorem bufReaches_rejChunkLoop_flat
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {bCheck bLadder bAdd bDec bDone : BlockId} {nPass : Nat}
    (hChk : checkRejChunkLoop fn bCheck bLadder bAdd bDec bDone nPass = true)
    (passVals : List Val) (hPassLen : passVals.length = nPass)
    {stkBase : BitVec 64} {slotOff : Nat} {rs : RegEnv} {stkIdx : Nat}
    (hSlotOff : slotOff + 544 ≤ 32992) (rem : Nat) (hRem1 : 1 ≤ rem) (hRemBnd : rem < 2 ^ 64)
    {rateOff sampled : Nat} (hSampLe : sampled ≤ 271)
    (hRateOff : rateOff + 24 * rem ≤ 32992) (hDisjAll : slotOff + 544 ≤ rateOff)
    {hws : List (BitVec 16)} {stack : List (BitVec 8)} {m : BufMem}
    (hHwsLen : hws.length = 272) (hStkLen : stack.length = 32992)
    (hSlot : (stack.drop slotOff).take 544 = packHalfwordsLE hws)
    (hStkAt : m[stkIdx]? = some (.init stkBase .full stack))
    (hCont : ∀ stackFinal : List (BitVec 8),
      let res := rejChunksFoldPure (stack.drop rateOff) rem sampled hws
      stackFinal.length = 32992 →
      (stackFinal.drop slotOff).take 544 = packHalfwordsLE res.2 →
      (∀ i, (i < slotOff ∨ slotOff + 544 ≤ i) → stackFinal[i]? = stack[i]?) →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop bDone
        (passVals.set 4 (.int .w64 (BitVec.ofNat 64 res.1)))
        rs (m.set stkIdx (.init stkBase .full stackFinal)) arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop bCheck
      (rejChunkArgs passVals sampled (stkBase + BitVec.ofNat 64 slotOff)
        (stkBase + BitVec.ofNat 64 rateOff + 11#64) rem)
      rs m arm64BufRawSem := by
  unfold checkRejChunkLoop at hChk; simp only [Bool.and_eq_true, Nat.ble_eq] at hChk
  rcases hChk with ⟨⟨⟨⟨h5, hLadChk⟩, hCChk⟩, hAChk⟩, hDChk⟩
  cases hCBlk : fn.blocks[bCheck]? with | none => simp [hCBlk] at hCChk | some blkC =>
  cases hABlk : fn.blocks[bAdd]? with | none => simp [hABlk] at hAChk | some blkA =>
  cases hDBlk : fn.blocks[bDec]? with | none => simp [hDBlk] at hDChk | some blkD =>
  simp only [hCBlk, hABlk, hDBlk, Bool.and_eq_true, beq_iff_eq] at hCChk hAChk hDChk
  rcases hCChk with ⟨⟨_, hCOps⟩, hCTerm⟩; rcases hAChk with ⟨⟨_, hAOps⟩, hATerm⟩; rcases hDChk with ⟨⟨_, hDOps⟩, hDTerm⟩
  have hStkLt : stkIdx < m.length := (List.getElem?_eq_some_iff.mp hStkAt).1
  induction rem generalizing rateOff sampled hws stack m with
  | zero => omega
  | succ rem' ih =>
    set slotPtr := stkBase + BitVec.ofNat 64 slotOff
    set chunkBase := stkBase + BitVec.ofNat 64 rateOff
    set args0 := rejChunkArgs passVals sampled slotPtr (chunkBase + 11#64) (rem' + 1)
    refine BufReaches.step_blk_eq hCBlk (promoteBlock_ops_empty Mem2RegPlan.empty bCheck blkC rfl rfl) ?_
    rw [hCOps, hCTerm]
    have hArgs0Len : args0.length = nPass + 3 := by simp [args0, rejChunkArgs, hPassLen]
    have hSampAt := rejChunkArgs_rev_sampled (sampled := sampled) (rem := rem' + 1) hPassLen h5 slotPtr (chunkBase + 11#64)
    have hSamp1 : envGet (.int .w64 256#64 :: args0.reverse) (nPass - 1) = .int .w64 (BitVec.ofNat 64 sampled) := by
      rw [show nPass - 1 = (nPass - 2) + 1 by omega, envGet_succ]; exact hSampAt
    have hSamp5 : ∀ v4 v3 v2 v1 v0, envGet (v4 :: v3 :: v2 :: v1 :: v0 :: args0.reverse) (nPass + 3) = .int .w64 (BitVec.ofNat 64 sampled) := fun _ _ _ _ _ => by
      rw [show nPass + 3 = (nPass - 2) + 5 by omega, envGet_succ, envGet_succ, envGet_succ, envGet_succ, envGet_succ]; exact hSampAt
    simp only [List.map, evalPromotedOps, evalCorePureOp, evalBinOp,
      envGetList, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte, hSamp1, hSamp5, evalPromotedTerm]
    have hFwd : ∀ v6 v5 v4 v3 v2 v1 v0 : Val,
        envGetList (v6 :: v5 :: v4 :: v3 :: v2 :: v1 :: v0 :: args0.reverse) ((List.range (nPass + 3)).map (fun i => nPass + 9 - i)) = args0 := fun v6 v5 v4 v3 v2 v1 v0 => by
      have hS := envGetList_rev_shift [v6, v5, v4, v3, v2, v1, v0] args0
      simp only [List.length_cons, List.length_nil, hArgs0Len, List.cons_append, List.nil_append] at hS
      rwa [show (fun i => nPass + 9 - i) = (fun i => 7 + (nPass + 3) - 1 - i) from funext fun i => by omega]
    rw [show evalCmpPred .uge .w64 (BitVec.ofNat 64 sampled) 256#64 = decide (256 ≤ sampled) by
      simp only [evalCmpPred, BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show sampled < 2 ^ 64 by omega), show 256 % 2 ^ 64 = 256 from rfl]]
    have hStepDec : ∀ (sampled1 : Nat) (hws1 : List (BitVec 16)) (stack1 : List (BitVec 8)),
        sampled1 = (rejChunkStepPure sampled hws ((stack.drop rateOff).take 24)).1 →
        hws1 = (rejChunkStepPure sampled hws ((stack.drop rateOff).take 24)).2 →
        stack1.length = 32992 → (stack1.drop slotOff).take 544 = packHalfwordsLE hws1 →
        (∀ i, (i < slotOff ∨ slotOff + 544 ≤ i) → stack1[i]? = stack[i]?) →
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop bDec
          (rejChunkArgs passVals sampled1 slotPtr (chunkBase + 11#64) (rem' + 1))
          rs (m.set stkIdx (.init stkBase .full stack1)) arm64BufRawSem := by
      intro sampled1 hws1 stack1 hS1Eq hH1Eq hSL1 hSl1 hOut1
      refine BufReaches.step_blk_eq hDBlk (promoteBlock_ops_empty Mem2RegPlan.empty bDec blkD rfl rfl) ?_
      rw [hDOps, hDTerm, show (rejChunkArgs passVals sampled1 slotPtr (chunkBase + 11#64) (rem' + 1)).reverse =
          .int .w64 (BitVec.ofNat 64 (rem' + 1)) :: .int .w64 (chunkBase + 11#64) ::
          .int .w64 slotPtr :: (passVals.set 4 (.int .w64 (BitVec.ofNat 64 sampled1))).reverse by simp [rejChunkArgs, List.reverse_append]]
      simp only [List.map, evalPromotedOps, evalCorePureOp, evalBinOp,
        envGetList, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte, evalPromotedTerm]
      have hSub1 : BitVec.ofNat 64 (rem' + 1) - 1#64 = BitVec.ofNat 64 rem' :=
        BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_sub]; omega)
      rw [show evalCmpPred .eq .w64 (BitVec.ofNat 64 (rem' + 1) - 1#64) 0#64 = decide (rem' = 0) by
        rw [hSub1]; simp only [evalCmpPred]; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
        exact ⟨fun h => by have := congrArg BitVec.toNat h; simp at this; omega, fun h => by subst h; rfl⟩]
      have hPassFwd : ∀ v8 v7 v6 v5 v4 v3 v2 v1 v0 : Val,
          envGetList (v8 :: v7 :: v6 :: v5 :: v4 :: v3 :: v2 :: v1 :: v0 ::
              (.int .w64 (BitVec.ofNat 64 (rem' + 1)) :: .int .w64 (chunkBase + 11#64) ::
               .int .w64 slotPtr :: (passVals.set 4 (.int .w64 (BitVec.ofNat 64 sampled1))).reverse))
            ((List.range nPass).map (fun i => nPass + 11 - i)) = passVals.set 4 (.int .w64 (BitVec.ofNat 64 sampled1)) := fun v8 v7 v6 v5 v4 v3 v2 v1 v0 => by
        set ps := passVals.set 4 (.int .w64 (BitVec.ofNat 64 sampled1))
        have hS := envGetList_rev_shift [v8, v7, v6, v5, v4, v3, v2, v1, v0, .int .w64 (BitVec.ofNat 64 (rem' + 1)),
          .int .w64 (chunkBase + 11#64), .int .w64 slotPtr] ps
        simp only [List.length_cons, List.length_nil, show ps.length = nPass by simp [ps, hPassLen], List.cons_append, List.nil_append] at hS
        rwa [show (fun i => nPass + 11 - i) = (fun i => 12 + nPass - 1 - i) from funext fun i => by omega]
      cases rem' with
      | zero =>
        simp only [decide_true, ↓reduceIte, hPassFwd]; refine BufFuncMReaches.ret ?_; dsimp only
        rw [hS1Eq]; rw [hH1Eq] at hSl1
        simpa [rejChunksFoldPure_succ_drop stack rateOff 0 sampled hws, rejChunksFoldPure] using hCont stack1 hSL1 hSl1 hOut1
      | succ rem'' =>
        simp only [Nat.succ_ne_zero, decide_false]; refine BufFuncMReaches.ret ?_; dsimp only
        rw [List.map_append]; have hPassFwd' := hPassFwd; unfold envGetList at hPassFwd'; rw [hPassFwd']
        simp only [List.map, envGet_zero, envGet_succ, hSub1]
        rw [show chunkBase + 11#64 + 24#64 = stkBase + BitVec.ofNat 64 (rateOff + 24) + 11#64 by
          dsimp only [chunkBase]; rw [← bv64_add_ofNat_add]; bv_solve]
        have hS1Le : sampled1 ≤ 271 := by
          rw [hS1Eq]; unfold rejChunkStepPure; split
          · dsimp only; have := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24_length_le_16 ((stack.drop rateOff).take 24); omega
          · exact hSampLe
        have hH1Len : hws1.length = 272 := by rw [hH1Eq]; unfold rejChunkStepPure; split <;> simp [hHwsLen]
        have hDropEq : stack1.drop (rateOff + 24) = stack.drop (rateOff + 24) :=
          List.ext_getElem? fun k => by simp only [List.getElem?_drop]; exact hOut1 (rateOff + 24 + k) (Or.inr (by omega))
        have hRes := rejChunksFoldPure_succ_drop stack rateOff (rem'' + 1) sampled hws
        dsimp only at hRes hCont; rw [hRes, ← hS1Eq, ← hH1Eq] at hCont
        exact ih (rateOff := rateOff + 24) (sampled := sampled1) (hws := hws1) (stack := stack1)
          (m := m.set stkIdx (.init stkBase .full stack1))
          (by omega) (by omega) hS1Le (by omega) (by omega) hH1Len hSL1 hSl1
          (List.getElem?_set_self hStkLt) (fun stackFinal hSLF hSlF hOutF => by
            rw [List.set_set]; rw [hDropEq] at hSlF ⊢
            exact hCont stackFinal hSLF hSlF fun i hi => (hOutF i hi).trans (hOut1 i hi)) (by simpa using hStkLt)
    by_cases hDone : 256 ≤ sampled
    · simp only [hDone, decide_true, ↓reduceIte, hFwd]; refine BufFuncMReaches.ret ?_; dsimp only
      have hStepNo : rejChunkStepPure sampled hws ((stack.drop rateOff).take 24) = (sampled, hws) := by
        simp [rejChunkStepPure, show ¬(sampled < 256) by omega]
      rw [← list_set_eq_self hStkAt]
      exact hStepDec sampled hws stack (by rw [hStepNo]) (by rw [hStepNo]) hStkLen hSlot (fun _ _ => rfl)
    · simp only [hDone, decide_false, hFwd]; refine BufFuncMReaches.ret ?_; dsimp only
      have hSampLt : sampled < 256 := by omega
      dsimp only [args0]
      rw [(rejChunkArgs_eq_initEnv (sampled := sampled) (rem := rem' + 1) (acc := 0) hPassLen h5 slotPtr chunkBase ((stack.drop rateOff).take 24)).symm]
      refine bufReaches_rejLadderWith_flat_of_check hLadChk hSampLt hSlotOff (by omega) (Or.inl hDisjAll)
        hStkLen (by decide) hHwsLen hSlot hStkAt fun stack1 hSL1 hSl1 hOut1 => ?_
      rw [rejExitEnv_eq_chunkArgs hPassLen h5 slotPtr chunkBase ((stack.drop rateOff).take 24)]
      set cs := parseRej12Chunk24 ((stack.drop rateOff).take 24)
      refine BufReaches.step_blk_eq hABlk (promoteBlock_ops_empty Mem2RegPlan.empty bAdd blkA rfl rfl) ?_
      rw [hAOps, hATerm, show (args0 ++ [Val.int .w64 (BitVec.ofNat 64 cs.length)]).reverse =
        Val.int .w64 (BitVec.ofNat 64 cs.length) :: args0.reverse by simp [List.reverse_append]]
      have hSampA : envGet (.int .w64 (BitVec.ofNat 64 cs.length) :: args0.reverse) (nPass - 1) = .int .w64 (BitVec.ofNat 64 sampled) := by
        rw [show nPass - 1 = (nPass - 2) + 1 by omega, envGet_succ]; exact hSampAt
      simp only [List.map, evalPromotedOps, evalCorePureOp, evalBinOp,
        envGetList, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte, hSampA, evalPromotedTerm]
      refine BufFuncMReaches.ret ?_; dsimp only
      rw [show BitVec.ofNat 64 cs.length + BitVec.ofNat 64 sampled = BitVec.ofNat 64 (sampled + cs.length) by
        rw [BitVec.add_comm, BitVec.ofNat_add]]
      have hUpd := envGetList_rejAdd_update (sampled := sampled) (newSampled := sampled + cs.length)
        (rem := rem' + 1) hPassLen h5 slotPtr (chunkBase + 11#64) (.int .w64 (BitVec.ofNat 64 cs.length))
      unfold envGetList at hUpd; rw [hUpd]
      have hStepYes : rejChunkStepPure sampled hws ((stack.drop rateOff).take 24) = (sampled + cs.length, rejWriteCandidates hws sampled cs) := by
        simp [rejChunkStepPure, hSampLt, cs]
      exact hStepDec (sampled + cs.length) (rejWriteCandidates hws sampled cs) stack1 (by rw [hStepYes]) (by rw [hStepYes]) hSL1 hSl1 hOut1

/-! ### 3.1 4-Column Flat-Stack Rejection Wrapper (`b51/b50` and `b110/b109`) -/

private def packU64x4 (c0 c1 c2 c3 : Nat) : List (BitVec 8) :=
  leBytes64 (BitVec.ofNat 64 c0) ++ leBytes64 (BitVec.ofNat 64 c1) ++
  leBytes64 (BitVec.ofNat 64 c2) ++ leBytes64 (BitVec.ofNat 64 c3)

private def getU64x4 (c0 c1 c2 c3 : Nat) : Nat → Nat
  | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3

private def setU64x4 (c0 c1 c2 c3 col v : Nat) : List (BitVec 8) :=
  match col with
  | 0 => packU64x4 v c1 c2 c3
  | 1 => packU64x4 c0 v c2 c3
  | 2 => packU64x4 c0 c1 v c3
  | _ => packU64x4 c0 c1 c2 v

private theorem drop_take_packU64x4 (c0 c1 c2 c3 col : Nat) (hCol : col < 4) :
    ((packU64x4 c0 c1 c2 c3).drop (8 * col)).take 8 =
      leBytes64 (BitVec.ofNat 64 (getU64x4 c0 c1 c2 c3 col)) := by
  have hL : ∀ v : BitVec 64, (leBytes64 v).length = 8 := fun _ => rfl
  have : col = 0 ∨ col = 1 ∨ col = 2 ∨ col = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · simp [packU64x4, getU64x4, List.append_assoc, List.take_left', hL]
  · simp [packU64x4, getU64x4, List.append_assoc, List.drop_left', List.take_left', hL]
  · simp only [packU64x4, getU64x4]
    rw [List.append_assoc (leBytes64 (BitVec.ofNat 64 c0) ++ leBytes64 (BitVec.ofNat 64 c1)),
      List.drop_left' (by simp [hL]), List.take_left' (hL _)]
  · simp only [packU64x4, getU64x4]
    rw [List.drop_left' (by simp [hL]), List.take_of_length_le (by simp [hL])]

private theorem updateBytes_packU64x4 (c0 c1 c2 c3 col v : Nat) (hCol : col < 4) :
    updateBytes (packU64x4 c0 c1 c2 c3) (8 * col) (leBytes64 (BitVec.ofNat 64 v)) =
      setU64x4 c0 c1 c2 c3 col v := by
  have hL : ∀ w : BitVec 64, (leBytes64 w).length = 8 := fun _ => rfl
  have : col = 0 ∨ col = 1 ∨ col = 2 ∨ col = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · simp [packU64x4, setU64x4, updateBytes, List.append_assoc, List.drop_left', hL]
  · simp only [packU64x4, setU64x4, updateBytes, hL]
    rw [show (8 * 1 : Nat) = 8 from rfl, show (8 + 8 : Nat) = 16 from rfl,
      List.append_assoc (leBytes64 (BitVec.ofNat 64 c0)) (leBytes64 (BitVec.ofNat 64 c1)),
      List.append_assoc (leBytes64 (BitVec.ofNat 64 c0)), List.take_left' (hL _),
      List.append_assoc (leBytes64 (BitVec.ofNat 64 c1)),
      ← List.append_assoc (leBytes64 (BitVec.ofNat 64 c0)) (leBytes64 (BitVec.ofNat 64 c1)),
      List.drop_left' (by simp [hL])]
    simp [List.append_assoc]
  · simp only [packU64x4, setU64x4, updateBytes, hL]
    rw [List.drop_left' (by simp [hL]),
      List.append_assoc (leBytes64 (BitVec.ofNat 64 c0) ++ leBytes64 (BitVec.ofNat 64 c1)),
      List.take_left' (by simp [hL])]
  · simp only [packU64x4, setU64x4, updateBytes, hL]
    rw [List.take_left' (by simp [hL]), List.drop_eq_nil_of_le (by simp [hL]), List.append_nil]

private def checkRej4Cols (fn : V4Fn) (isInit : Bool)
    (bHdr bTail bCheck bLadder bAdd bDec bExit : BlockId) : Bool :=
  let nPass : Nat := if isInit then 29 else 30
  let nTail : Nat := nPass - 5
  let nChunks : BitVec 32 := if isInit then 21#32 else 7#32
  let stride : BitVec 64 := if isInit then 504#64 else 168#64
  checkRejChunkLoop fn bCheck bLadder bAdd bDec bTail nPass &&
  (match fn.blocks[bHdr]? with
   | some blk =>
     let tailIdxs := (List.range nTail).map (fun i => nTail + 13 - i)
     blk.params.length == nTail + 3 &&
     blk.ops == [
       .pure (.bin .mul .w64) [25, if isInit then 11 else 13],
       .pure (.bin .add .w64) [if isInit then 24 else 25, 0],
       .pure (.const .w64 3#64) [],
       .pure (.bin .shl .w64) [28, 0],
       .pure (.bin .add .w64) [if isInit then 19 else 21, 0],
       .load .w64 0,
       .pure (.const .w64 0#64) [],
       .pure (.bin .or .w64) [0, 32],
       .pure (.const .w64 1#64) [],
       .pure (.bin .add .w64) [34, 0],
       .pure (.const .w64 0#64) [],
       .pure (.bin .or .w64) [0, if isInit then 35 else 37],
       .pure (.const .w32 nChunks) [],
       .pure (.zext .w32 .w64) [0]] &&
     blk.term == .br bCheck
       ((if isInit then [40, 4, 38, 6, 8] else [41, 40, 6, 4, 8]) ++ tailIdxs ++ [12, 2, 0])
   | none => false) &&
  (match fn.blocks[bTail]? with
   | some blk =>
     let tailIdxs := (List.range nTail).map (fun i => nTail + 11 - i)
     let x1Idx := nTail + 16
     blk.params.length == nPass &&
     blk.ops == [
       .pure (.const .w64 4#64) [],
       .pure (.bin .sub .w64) [if isInit then 28 else 27, 0],
       .pure (.const .w64 0#64) [],
       .pure (.cmp .slt .w64) [1, 0],
       .pure (.cmp .eq .w64) [2, 1],
       .pure (.cmp .uge .w64) [if isInit then 32 else 31, 4],
       .pure (.ovf .subS .w64) [if isInit then 33 else 32, 5],
       .pure (.const .w64 stride) [],
       .pure (.bin .add .w64) [if isInit then 34 else 36, 0],
       .pure (.const .w64 3#64) [],
       .pure (.bin .shl .w64) [if isInit then 35 else 37, 0],
       .pure (.bin .add .w64) [if isInit then 26 else 28, 0],
       .store .w64 0 (if isInit then 36 else 37)] &&
     blk.term == .condBr 7 bExit (x1Idx :: tailIdxs) bHdr
       ((if isInit then [40, 39, 3] else [41, 3, 38]) ++ tailIdxs)
   | none => false)

private theorem kencRej4Cols1_chk :
    checkRej4Cols mlkemV5KyberEnc_l1 true 51 50 54 55 52 53 89 = true := by rfl_kernel

private theorem kencRej4Cols2_chk :
    checkRej4Cols mlkemV5KyberEnc_l1 false 110 109 113 114 111 112 148 = true := by rfl_kernel

private theorem envGet_prefix12_last {n : Nat}
    (v11 v10 v9 v8 v7 v6 v5 v4 v3 v2 v1 v0 b0 b1 b2 b3 x1 : Val) (tail : List Val)
    (hLen : tail.length = n) :
    envGet (v11 :: v10 :: v9 :: v8 :: v7 :: v6 :: v5 :: v4 :: v3 :: v2 :: v1 :: v0 ::
      (tail.reverse ++ [b0, b1, b2, b3, x1])) (n + 16) = x1 := by
  have h1 : envGet (v11 :: v10 :: v9 :: v8 :: v7 :: v6 :: v5 :: v4 :: v3 :: v2 :: v1 :: v0 ::
      (tail.reverse ++ [b0, b1, b2, b3, x1])) (n + 16) =
      envGet (tail.reverse ++ [b0, b1, b2, b3, x1]) (n + 4) := rfl
  rw [h1, envGet_append_right (by simp [hLen])]
  simp [hLen, envGet]

private theorem envGet_reverse_of_getElem? {tail : List Val} {idx : Nat} {v : Val}
    (hv : tail[idx]? = some v) (hi : idx < tail.length) :
    envGet tail.reverse (tail.length - 1 - idx) = v := by
  rw [envGet_eq_getElem (by simp; omega), List.getElem_reverse]
  have hIdx : tail.length - 1 - (tail.length - 1 - idx) = idx := by omega
  have h1 : tail[tail.length - 1 - (tail.length - 1 - idx)]'(by omega) = tail[idx]'hi := by
    simp only [hIdx]
  rw [h1]; exact Option.some.inj (by rw [← List.getElem?_eq_getElem hi, hv])

private theorem envGetList_exit12 {n : Nat}
    (v11 v10 v9 v8 v7 v6 v5 v4 v3 v2 v1 v0 b0 b1 b2 b3 x1 : Val) (tail : List Val)
    (hLen : tail.length = n) :
    envGetList (v11 :: v10 :: v9 :: v8 :: v7 :: v6 :: v5 :: v4 :: v3 :: v2 :: v1 :: v0 ::
      (tail.reverse ++ [b0, b1, b2, b3, x1]))
      ((n + 16) :: ((List.range n).map (fun i => n + 11 - i))) = x1 :: tail := by
  have hT := envGetList_prefix_tail (k := 12) (n := n)
    [v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, v0] [b0, b1, b2, b3, x1] tail rfl hLen
  unfold envGetList at hT ⊢; rw [List.map_cons]
  have hEq : (fun i => n + 11 - i) = (fun i => 12 + n - 1 - i) := by funext i; omega
  exact congrArg₂ List.cons
    (envGet_prefix12_last v11 v10 v9 v8 v7 v6 v5 v4 v3 v2 v1 v0 b0 b1 b2 b3 x1 tail hLen)
    (by rw [hEq]; exact hT)

private theorem updateBytes_cnt_slice_eq {stk1 : List (BitVec 8)} {c0 c1 c2 c3 col v : Nat}
    (hCol : col < 4) (hL1 : stk1.length = 32992)
    (hC1 : (stk1.drop 24768).take 32 = packU64x4 c0 c1 c2 c3) :
    ((updateBytes stk1 (24768 + 8 * col) (leBytes64 (BitVec.ofNat 64 v))).drop 24768).take 32 =
      setU64x4 c0 c1 c2 c3 col v := by
  have h8 : (leBytes64 (BitVec.ofNat 64 v)).length = 8 := rfl
  rw [← updateBytes_packU64x4 c0 c1 c2 c3 col v hCol, ← hC1]
  apply List.ext_getElem?; intro k
  by_cases hk : k < 32
  · rw [List.getElem?_take_of_lt hk, List.getElem?_drop]
    by_cases hIn : 8 * col ≤ k ∧ k < 8 * col + 8
    · rw [updateBytes_getElem?_inside (by simp [hL1, h8]; omega) (by omega) (by omega),
          updateBytes_getElem?_inside (by simp [hL1, h8]; omega) (by omega) (by omega)]
      exact congrArg (fun idx => (leBytes64 (BitVec.ofNat 64 v))[idx]?) (by omega)
    · rw [updateBytes_getElem?_outside (by simp [hL1, h8]; omega) (by omega),
          updateBytes_getElem?_outside (by simp [hL1, h8]; omega) (by omega),
          List.getElem?_take_of_lt hk, List.getElem?_drop]
  · have hUL1 : (updateBytes stk1 (24768 + 8 * col) (leBytes64 (BitVec.ofNat 64 v))).length = 32992 := by
      rw [updateBytes_length (by rw [h8, hL1]; omega), hL1]
    have hUL2 : (updateBytes ((stk1.drop 24768).take 32) (8 * col) (leBytes64 (BitVec.ofNat 64 v))).length = 32 := by
      rw [updateBytes_length (by simp [h8, hL1]; omega)]; simp [hL1]
    rw [List.getElem?_eq_none (by simp [hUL1]; omega), List.getElem?_eq_none (by omega)]

private theorem envGetList_prefix14 {n : Nat}
    (v13 v12 v11 v10 v9 v8 v7 v6 v5 v4 v3 v2 v1 v0 : Val) (suf tail : List Val) (hLen : tail.length = n) :
    envGetList (v13 :: v12 :: v11 :: v10 :: v9 :: v8 :: v7 :: v6 :: v5 :: v4 :: v3 :: v2 :: v1 :: v0 ::
        (tail.reverse ++ suf)) ((List.range n).map (fun i => n + 13 - i)) = tail := by
  have h := envGetList_prefix_tail (k := 14) (n := n)
    [v13, v12, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, v0] suf tail rfl hLen
  simpa only [List.cons_append, List.nil_append,
    show (fun i => 14 + n - 1 - i) = (fun i => n + 13 - i) from funext fun i => by omega] using h

private theorem envGetList_prefix12 {n : Nat}
    (v11 v10 v9 v8 v7 v6 v5 v4 v3 v2 v1 v0 : Val) (suf tail : List Val) (hLen : tail.length = n) :
    envGetList (v11 :: v10 :: v9 :: v8 :: v7 :: v6 :: v5 :: v4 :: v3 :: v2 :: v1 :: v0 ::
        (tail.reverse ++ suf)) ((List.range n).map (fun i => n + 11 - i)) = tail := by
  have h := envGetList_prefix_tail (k := 12) (n := n)
    [v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, v0] suf tail rfl hLen
  simpa only [List.cons_append, List.nil_append,
    show (fun i => 12 + n - 1 - i) = (fun i => n + 11 - i) from funext fun i => by omega] using h

private theorem envGet_tail_left {tail suf : List Val} {n idx : Nat} {v : Val}
    (hLen : tail.length = n) (hv : tail[idx]? = some v) (hi : idx < n) :
    envGet (tail.reverse ++ suf) (n - 1 - idx) = v := by
  rw [envGet_eq_getElem (by simp [hLen]; omega), List.getElem_append_left (by simp [hLen]; omega),
    ← envGet_eq_getElem (by simp [hLen]; omega), ← hLen]
  exact envGet_reverse_of_getElem? hv (by omega)

private theorem envGet_tail_right {tail suf : List Val} {n k : Nat} (hLen : tail.length = n) :
    envGet (tail.reverse ++ suf) (n + k) = envGet suf k := by
  rw [envGet_append_right (by simp [hLen])]; simp [hLen]

private theorem bufReaches_rejCol_flat
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    (isInit : Bool) {bHdr bTail bCheck bLadder bAdd bDec bExit : BlockId}
    (hChk : checkRej4Cols fn isInit bHdr bTail bCheck bLadder bAdd bDec bExit = true)
    (x1 : Val) (tail : List Val)
    (hTailLen : tail.length = if isInit then 24 else 25)
    {ab0 : BitVec 64}
    (hTailPoly : tail[0]? = some (.int .w64 (ab0 + 2608#64)))
    (hTailCnt : tail[if isInit then 8 else 7]? = some (.int .w64 (ab0 + 24768#64)))
    (hTail544 : tail[if isInit then 12 else 11]? = some (.int .w64 544#64))
    {col : Nat} (hCol : col < 4)
    {c0 c1 c2 c3 : Nat} (hCntLe : getU64x4 c0 c1 c2 c3 col ≤ 271)
    {hws : List (BitVec 16)} {stack : List (BitVec 8)} {rs : RegEnv} {m : BufMem} {stkIdx : Nat}
    (hHwsLen : hws.length = 272) (hStkLen : stack.length = 32992)
    (hSlot : (stack.drop (2608 + 544 * col)).take 544 = packHalfwordsLE hws)
    (hCnt : (stack.drop 24768).take 32 = packU64x4 c0 c1 c2 c3)
    (hStkAt : m[stkIdx]? = some (.init ab0 .full stack))
    (hCont : ∀ stackFinal : List (BitVec 8),
      let nChunks : Nat := if isInit then 21 else 7
      let stride : Nat := if isInit then 504 else 168
      let rateBaseOff : Nat := if isInit then 28896 else 26816
      let res := rejChunksFoldPure (stack.drop (rateBaseOff + stride * col)) nChunks (getU64x4 c0 c1 c2 c3 col) hws
      let m' := m.set stkIdx (.init ab0 .full stackFinal)
      stackFinal.length = 32992 →
      (stackFinal.drop (2608 + 544 * col)).take 544 = packHalfwordsLE res.2 →
      (stackFinal.drop 24768).take 32 = setU64x4 c0 c1 c2 c3 col res.1 →
      (∀ i, (i < 2608 + 544 * col ∨ 2608 + 544 * col + 544 ≤ i) →
        (i < 24768 ∨ 24800 ≤ i) → stackFinal[i]? = stack[i]?) →
      if col + 1 = 4 then
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop bExit (x1 :: tail) rs m' arm64BufRawSem
      else
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop bHdr
          ((if isInit then [x1, .int .w64 (BitVec.ofNat 64 (col + 1)),
              .int .w64 (ab0 + BitVec.ofNat 64 (rateBaseOff + stride * (col + 1)) + 11#64)]
            else [x1, .int .w64 (ab0 + BitVec.ofNat 64 (rateBaseOff + stride * (col + 1)) + 11#64),
              .int .w64 (BitVec.ofNat 64 (col + 1))]) ++ tail)
          rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop bHdr
      (let stride : Nat := if isInit then 504 else 168
       let rateBaseOff : Nat := if isInit then 28896 else 26816
       (if isInit then [x1, .int .w64 (BitVec.ofNat 64 col),
           .int .w64 (ab0 + BitVec.ofNat 64 (rateBaseOff + stride * col) + 11#64)]
         else [x1, .int .w64 (ab0 + BitVec.ofNat 64 (rateBaseOff + stride * col) + 11#64),
           .int .w64 (BitVec.ofNat 64 col)]) ++ tail)
      rs m arm64BufRawSem := by
  have hStkLt : stkIdx < m.length := (List.getElem?_eq_some_iff.mp hStkAt).1
  have hCol4 : col = 0 ∨ col = 1 ∨ col = 2 ∨ col = 3 := by omega
  have hMul544 : BitVec.ofNat 64 col * 544#64 = BitVec.ofNat 64 (544 * col) := by rcases hCol4 with rfl | rfl | rfl | rfl <;> decide
  have hShl3 : BitVec.ofNat 64 col <<< (3#64).toNat = BitVec.ofNat 64 (8 * col) := by rcases hCol4 with rfl | rfl | rfl | rfl <;> decide
  have hColAdd1 : BitVec.ofNat 64 col + 1#64 = BitVec.ofNat 64 (col + 1) := by rcases hCol4 with rfl | rfl | rfl | rfl <;> decide
  have hCmp4 : evalCmpPred .eq .w64 (BitVec.ofNat 64 (col + 1) - 4#64) 0#64 = decide (col + 1 = 4) := by
    rcases hCol4 with rfl | rfl | rfl | rfl <;> decide
  have hReadCnt : (BufCell.init ab0 .full stack).read (ab0 + 24768#64 + BitVec.ofNat 64 (8 * col)) .w64 =
      some (.int .w64 (BitVec.ofNat 64 (getU64x4 c0 c1 c2 c3 col))) := by
    rw [bv64_add_ofNat_add, BufCell.read_init_at ab0 .full stack (24768 + 8 * col) .w64 (by omega) (by simp [MemW.bytes]; omega)]
    dsimp only [MemW.bytes]
    rw [← slice_of_slice (o1 := 24768) (l1 := 32) (o2 := 8 * col) (l2 := 8) (by omega), hCnt,
      drop_take_packU64x4 c0 c1 c2 c3 col hCol]
    exact congrArg some (ProofLib.V4.Val.decodeLE_encodeLE .w64 (v := .int .w64 _) rfl)
  have hWriteCnt : ∀ (stk1 : List (BitVec 8)) (v : Nat), stk1.length = 32992 →
      (BufCell.init ab0 .full stk1).write (ab0 + 24768#64 + BitVec.ofNat 64 (8 * col)) .w64 (.int .w64 (BitVec.ofNat 64 v)) =
        some [.init ab0 .full (updateBytes stk1 (24768 + 8 * col) (leBytes64 (BitVec.ofNat 64 v)))] := fun stk1 v hL1 => by
    rw [bv64_add_ofNat_add, BufCell.write_init_at ab0 stk1 (24768 + 8 * col) .w64 _ (by omega) (by simp [MemW.bytes]; omega)]; rfl
  have hFinish : ∀ (stack1 : List (BitVec 8)) (res : Nat × List (BitVec 16)),
      stack1.length = 32992 → (stack1.drop (2608 + 544 * col)).take 544 = packHalfwordsLE res.2 →
      (∀ i, (i < 2608 + 544 * col ∨ 2608 + 544 * col + 544 ≤ i) → stack1[i]? = stack[i]?) →
      let sf := updateBytes stack1 (24768 + 8 * col) (leBytes64 (BitVec.ofNat 64 res.1))
      sf.length = 32992 ∧ (sf.drop (2608 + 544 * col)).take 544 = packHalfwordsLE res.2 ∧
      (sf.drop 24768).take 32 = setU64x4 c0 c1 c2 c3 col res.1 ∧
      (∀ i, (i < 2608 + 544 * col ∨ 2608 + 544 * col + 544 ≤ i) → (i < 24768 ∨ 24800 ≤ i) → sf[i]? = stack[i]?) := by
    intro stack1 res hSL1 hSl1 hOut1
    have hCnt1 : (stack1.drop 24768).take 32 = packU64x4 c0 c1 c2 c3 :=
      (list_slice_eq_of_getElem? fun j hj1 hj2 => hOut1 j (Or.inr (by omega))).trans hCnt
    refine ⟨by rw [updateBytes_length (by simp [hSL1]; omega), hSL1],
      by rw [← hSl1]; exact updateBytes_slice_disjoint (by simp [hSL1]; omega) (Or.inl (by omega)),
      updateBytes_cnt_slice_eq hCol hSL1 hCnt1,
      fun i hi1 hi2 => (updateBytes_getElem?_outside (by simp [hSL1]; omega) (by simp; omega)).trans (hOut1 i hi1)⟩
  unfold checkRej4Cols at hChk
  cases isInit
  · -- Refill (`isInit = false`): 7 chunks, stride 168, rateBase 26816, nTail = 25
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hChk hTailLen hTailCnt hTail544 hCont ⊢
    rcases hChk with ⟨⟨hLoopChk, hHdrChk⟩, hTailChk⟩
    cases hHBlk : fn.blocks[bHdr]? with | none => simp [hHBlk] at hHdrChk | some blkH =>
    cases hTBlk : fn.blocks[bTail]? with | none => simp [hTBlk] at hTailChk | some blkT =>
    simp only [hHBlk, hTBlk, Bool.and_eq_true, beq_iff_eq] at hHdrChk hTailChk
    rcases hHdrChk with ⟨⟨_, hHOps⟩, hHTerm⟩; rcases hTailChk with ⟨⟨_, hTOps⟩, hTTerm⟩
    set ratePtr := ab0 + BitVec.ofNat 64 (26816 + 168 * col) + 11#64
    change BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop bHdr
      (x1 :: .int .w64 ratePtr :: .int .w64 (BitVec.ofNat 64 col) :: tail) rs m arm64BufRawSem
    refine BufReaches.step_blk_eq hHBlk (promoteBlock_ops_empty Mem2RegPlan.empty bHdr blkH rfl rfl) ?_
    rw [hHOps, hHTerm, show (x1 :: .int .w64 ratePtr :: .int .w64 (BitVec.ofNat 64 col) :: tail).reverse =
      tail.reverse ++ [.int .w64 (BitVec.ofNat 64 col), .int .w64 ratePtr, x1] by simp [List.append_assoc]]
    have hT0 := envGet_tail_left (suf := [.int .w64 (BitVec.ofNat 64 col), .int .w64 ratePtr, x1]) hTailLen hTailPoly (by omega)
    have hT7 := envGet_tail_left (suf := [.int .w64 (BitVec.ofNat 64 col), .int .w64 ratePtr, x1]) hTailLen hTailCnt (by omega)
    have hT11 := envGet_tail_left (suf := [.int .w64 (BitVec.ofNat 64 col), .int .w64 ratePtr, x1]) hTailLen hTail544 (by omega)
    have hC25 : envGet (tail.reverse ++ [.int .w64 (BitVec.ofNat 64 col), .int .w64 ratePtr, x1]) 25 = .int .w64 (BitVec.ofNat 64 col) :=
      envGet_tail_right (k := 0) hTailLen
    have hR26 : envGet (tail.reverse ++ [.int .w64 (BitVec.ofNat 64 col), .int .w64 ratePtr, x1]) 26 = .int .w64 ratePtr :=
      envGet_tail_right (k := 1) hTailLen
    have hX27 : envGet (tail.reverse ++ [.int .w64 (BitVec.ofNat 64 col), .int .w64 ratePtr, x1]) 27 = x1 :=
      envGet_tail_right (k := 2) hTailLen
    simp only [List.map, evalPromotedOps, evalCorePureOp, evalBinOp, envGetList, argAt,
      List.getD_cons_zero, List.getD_cons_succ, Val.asInt, Val.as64, ↓reduceDIte, hC25, hT11, hT0, hT7]
    rw [show (3#64).toNat % W.w64.bits = (3#64).toNat by decide, hShl3]
    refine BufFuncMReaches.load_at hStkAt hReadCnt ?_; dsimp only [evalPromotedOps, evalPromotedTerm]
    refine BufFuncMReaches.ret ?_; dsimp only
    rw [show envGetList _ (_ ++ _) = envGetList _ _ ++ envGetList _ _ from List.map_append,
      show envGetList _ (_ ++ _) = envGetList _ _ ++ envGetList _ _ from List.map_append,
      show (30 - 5 : Nat) = 25 by decide, envGetList_prefix14 (n := 25) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tail hTailLen]
    simp only [envGetList, List.map, envGet_zero, envGet_succ, hX27, hR26, hMul544, hColAdd1,
      BitVec.zero_or, ↓reduceDIte, show (7#32).zeroExtend W.w64.bits = 7#64 by decide, bv64_add_ofNat_add]
    set passV := [x1, .int .w64 ratePtr, .int .w64 (BitVec.ofNat 64 col),
      .int .w64 (BitVec.ofNat 64 (col + 1)), .int .w64 (BitVec.ofNat 64 (getU64x4 c0 c1 c2 c3 col))] ++ tail
    rw [show [x1, .int .w64 ratePtr, .int .w64 (BitVec.ofNat 64 col), .int .w64 (BitVec.ofNat 64 (col + 1)),
        .int .w64 (BitVec.ofNat 64 (getU64x4 c0 c1 c2 c3 col))] ++ tail ++
        [.int .w64 (ab0 + BitVec.ofNat 64 (2608 + 544 * col)), .int .w64 ratePtr, .int .w64 7#64] =
      rejChunkArgs passV (getU64x4 c0 c1 c2 c3 col) (ab0 + BitVec.ofNat 64 (2608 + 544 * col)) ratePtr 7 by simp [passV, rejChunkArgs]]
    refine bufReaches_rejChunkLoop_flat hLoopChk passV (by simp [passV, hTailLen]) (by omega) 7 (by omega) (by decide)
      hCntLe (by omega) (by omega) hHwsLen hStkLen hSlot hStkAt fun stack1 hSL1 hSl1 hOut1 => ?_
    generalize rejChunksFoldPure (stack.drop (26816 + 168 * col)) 7 (getU64x4 c0 c1 c2 c3 col) hws = res at hSl1 hCont
    refine BufReaches.step_blk_eq hTBlk (promoteBlock_ops_empty Mem2RegPlan.empty bTail blkT rfl rfl) ?_
    rw [hTOps, hTTerm, show (passV.set 4 (.int .w64 (BitVec.ofNat 64 res.1))).reverse =
      tail.reverse ++ [.int .w64 (BitVec.ofNat 64 res.1), .int .w64 (BitVec.ofNat 64 (col + 1)),
        .int .w64 (BitVec.ofNat 64 col), .int .w64 ratePtr, x1] by simp [passV]]
    set sufT := [Val.int .w64 (BitVec.ofNat 64 res.1), .int .w64 (BitVec.ofNat 64 (col + 1)),
      .int .w64 (BitVec.ofNat 64 col), .int .w64 ratePtr, x1]
    have hE25 : envGet (tail.reverse ++ sufT) 25 = .int .w64 (BitVec.ofNat 64 res.1) := envGet_tail_right (k := 0) hTailLen
    have hE26 : envGet (tail.reverse ++ sufT) 26 = .int .w64 (BitVec.ofNat 64 (col + 1)) := envGet_tail_right (k := 1) hTailLen
    have hE27 : envGet (tail.reverse ++ sufT) 27 = .int .w64 (BitVec.ofNat 64 col) := envGet_tail_right (k := 2) hTailLen
    have hE28 : envGet (tail.reverse ++ sufT) 28 = .int .w64 ratePtr := envGet_tail_right (k := 3) hTailLen
    have hE29 : envGet (tail.reverse ++ sufT) 29 = x1 := envGet_tail_right (k := 4) hTailLen
    have hT7' := envGet_tail_left (suf := sufT) hTailLen hTailCnt (by omega)
    simp only [List.map, evalPromotedOps, evalCorePureOp, evalBinOp, envGetList, argAt,
      List.getD_cons_zero, List.getD_cons_succ, Val.asInt, Val.as64, ↓reduceDIte, hE25, hE26, hE27, hE28, hT7']
    rw [show (3#64).toNat % W.w64.bits = (3#64).toNat by decide, hShl3]
    refine BufFuncMReaches.store_at (List.getElem?_set_self hStkLt) (hWriteCnt stack1 res.1 hSL1) ?_
    rw [bufMem_replaceAt_singleton (by simp; omega), List.set_set]; dsimp only [evalPromotedOps, evalPromotedTerm]
    simp only [envGet_zero, envGet_succ, hCmp4]
    obtain ⟨hSF_len, hSF_slot, hSF_cnt, hSF_out⟩ := hFinish stack1 res hSL1 hSl1 hOut1
    by_cases hEnd : col + 1 = 4
    · simp only [hEnd, decide_true, ↓reduceIte]; refine BufFuncMReaches.ret ?_; dsimp only
      rw [envGetList_exit12 (n := 25) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x1 tail hTailLen]
      simpa [hEnd] using hCont _ hSF_len hSF_slot hSF_cnt hSF_out
    · simp only [hEnd, decide_false]; refine BufFuncMReaches.ret ?_; dsimp only
      rw [show envGetList _ (_ ++ _) = envGetList _ _ ++ envGetList _ _ from List.map_append,
        show (30 - 5 : Nat) = 25 by decide, envGetList_prefix12 (n := 25) _ _ _ _ _ _ _ _ _ _ _ _ sufT tail hTailLen]
      simp only [envGetList, List.map, envGet_zero, envGet_succ, hE29, hE26]
      rw [show ratePtr + 168#64 = ab0 + BitVec.ofNat 64 (26816 + 168 * (col + 1)) + 11#64 by
        dsimp only [ratePtr]; rw [show 26816 + 168 * (col + 1) = (26816 + 168 * col) + 168 by omega, ← bv64_add_ofNat_add]; bv_solve]
      simpa [hEnd] using hCont _ hSF_len hSF_slot hSF_cnt hSF_out
  · -- Init (`isInit = true`): 21 chunks, stride 504, rateBase 28896, nTail = 24
    simp only [↓reduceIte, Bool.and_eq_true] at hChk hTailLen hTailCnt hTail544 hCont ⊢
    rcases hChk with ⟨⟨hLoopChk, hHdrChk⟩, hTailChk⟩
    cases hHBlk : fn.blocks[bHdr]? with | none => simp [hHBlk] at hHdrChk | some blkH =>
    cases hTBlk : fn.blocks[bTail]? with | none => simp [hTBlk] at hTailChk | some blkT =>
    simp only [hHBlk, hTBlk, Bool.and_eq_true, beq_iff_eq] at hHdrChk hTailChk
    rcases hHdrChk with ⟨⟨_, hHOps⟩, hHTerm⟩; rcases hTailChk with ⟨⟨_, hTOps⟩, hTTerm⟩
    set ratePtr := ab0 + BitVec.ofNat 64 (28896 + 504 * col) + 11#64
    change BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop bHdr
      (x1 :: .int .w64 (BitVec.ofNat 64 col) :: .int .w64 ratePtr :: tail) rs m arm64BufRawSem
    refine BufReaches.step_blk_eq hHBlk (promoteBlock_ops_empty Mem2RegPlan.empty bHdr blkH rfl rfl) ?_
    rw [hHOps, hHTerm, show (x1 :: .int .w64 (BitVec.ofNat 64 col) :: .int .w64 ratePtr :: tail).reverse =
      tail.reverse ++ [.int .w64 ratePtr, .int .w64 (BitVec.ofNat 64 col), x1] by simp [List.append_assoc]]
    have hT0 := envGet_tail_left (suf := [.int .w64 ratePtr, .int .w64 (BitVec.ofNat 64 col), x1]) hTailLen hTailPoly (by omega)
    have hT8 := envGet_tail_left (suf := [.int .w64 ratePtr, .int .w64 (BitVec.ofNat 64 col), x1]) hTailLen hTailCnt (by omega)
    have hT12 := envGet_tail_left (suf := [.int .w64 ratePtr, .int .w64 (BitVec.ofNat 64 col), x1]) hTailLen hTail544 (by omega)
    have hR24 : envGet (tail.reverse ++ [.int .w64 ratePtr, .int .w64 (BitVec.ofNat 64 col), x1]) 24 = .int .w64 ratePtr :=
      envGet_tail_right (k := 0) hTailLen
    have hC25 : envGet (tail.reverse ++ [.int .w64 ratePtr, .int .w64 (BitVec.ofNat 64 col), x1]) 25 = .int .w64 (BitVec.ofNat 64 col) :=
      envGet_tail_right (k := 1) hTailLen
    have hX26 : envGet (tail.reverse ++ [.int .w64 ratePtr, .int .w64 (BitVec.ofNat 64 col), x1]) 26 = x1 :=
      envGet_tail_right (k := 2) hTailLen
    simp only [List.map, evalPromotedOps, evalCorePureOp, evalBinOp, envGetList, argAt,
      List.getD_cons_zero, List.getD_cons_succ, Val.asInt, Val.as64, ↓reduceDIte, hC25, hT12, hT0, hT8]
    rw [show (3#64).toNat % W.w64.bits = (3#64).toNat by decide, hShl3]
    refine BufFuncMReaches.load_at hStkAt hReadCnt ?_; dsimp only [evalPromotedOps, evalPromotedTerm]
    refine BufFuncMReaches.ret ?_; dsimp only
    rw [show envGetList _ (_ ++ _) = envGetList _ _ ++ envGetList _ _ from List.map_append,
      show envGetList _ (_ ++ _) = envGetList _ _ ++ envGetList _ _ from List.map_append,
      show (29 - 5 : Nat) = 24 by decide, envGetList_prefix14 (n := 24) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tail hTailLen]
    simp only [envGetList, List.map, envGet_zero, envGet_succ, hX26, hR24, hMul544, hColAdd1,
      BitVec.zero_or, ↓reduceDIte, show (21#32).zeroExtend W.w64.bits = 21#64 by decide, bv64_add_ofNat_add]
    set passV := [x1, .int .w64 (BitVec.ofNat 64 (col + 1)), .int .w64 ratePtr,
      .int .w64 (BitVec.ofNat 64 col), .int .w64 (BitVec.ofNat 64 (getU64x4 c0 c1 c2 c3 col))] ++ tail
    rw [show [x1, .int .w64 (BitVec.ofNat 64 (col + 1)), .int .w64 ratePtr, .int .w64 (BitVec.ofNat 64 col),
        .int .w64 (BitVec.ofNat 64 (getU64x4 c0 c1 c2 c3 col))] ++ tail ++
        [.int .w64 (ab0 + BitVec.ofNat 64 (2608 + 544 * col)), .int .w64 ratePtr, .int .w64 21#64] =
      rejChunkArgs passV (getU64x4 c0 c1 c2 c3 col) (ab0 + BitVec.ofNat 64 (2608 + 544 * col)) ratePtr 21 by simp [passV, rejChunkArgs]]
    refine bufReaches_rejChunkLoop_flat hLoopChk passV (by simp [passV, hTailLen]) (by omega) 21 (by omega) (by decide)
      hCntLe (by omega) (by omega) hHwsLen hStkLen hSlot hStkAt fun stack1 hSL1 hSl1 hOut1 => ?_
    generalize rejChunksFoldPure (stack.drop (28896 + 504 * col)) 21 (getU64x4 c0 c1 c2 c3 col) hws = res at hSl1 hCont
    refine BufReaches.step_blk_eq hTBlk (promoteBlock_ops_empty Mem2RegPlan.empty bTail blkT rfl rfl) ?_
    rw [hTOps, hTTerm, show (passV.set 4 (.int .w64 (BitVec.ofNat 64 res.1))).reverse =
      tail.reverse ++ [.int .w64 (BitVec.ofNat 64 res.1), .int .w64 (BitVec.ofNat 64 col),
        .int .w64 ratePtr, .int .w64 (BitVec.ofNat 64 (col + 1)), x1] by simp [passV]]
    set sufT := [Val.int .w64 (BitVec.ofNat 64 res.1), .int .w64 (BitVec.ofNat 64 col),
      .int .w64 ratePtr, .int .w64 (BitVec.ofNat 64 (col + 1)), x1]
    have hE24 : envGet (tail.reverse ++ sufT) 24 = .int .w64 (BitVec.ofNat 64 res.1) := envGet_tail_right (k := 0) hTailLen
    have hE25 : envGet (tail.reverse ++ sufT) 25 = .int .w64 (BitVec.ofNat 64 col) := envGet_tail_right (k := 1) hTailLen
    have hE26 : envGet (tail.reverse ++ sufT) 26 = .int .w64 ratePtr := envGet_tail_right (k := 2) hTailLen
    have hE27 : envGet (tail.reverse ++ sufT) 27 = .int .w64 (BitVec.ofNat 64 (col + 1)) := envGet_tail_right (k := 3) hTailLen
    have hE28 : envGet (tail.reverse ++ sufT) 28 = x1 := envGet_tail_right (k := 4) hTailLen
    have hT8' := envGet_tail_left (suf := sufT) hTailLen hTailCnt (by omega)
    simp only [List.map, evalPromotedOps, evalCorePureOp, evalBinOp, envGetList, argAt,
      List.getD_cons_zero, List.getD_cons_succ, Val.asInt, Val.as64, ↓reduceDIte, hE24, hE25, hE26, hE27, hT8']
    rw [show (3#64).toNat % W.w64.bits = (3#64).toNat by decide, hShl3]
    refine BufFuncMReaches.store_at (List.getElem?_set_self hStkLt) (hWriteCnt stack1 res.1 hSL1) ?_
    rw [bufMem_replaceAt_singleton (by simp; omega), List.set_set]; dsimp only [evalPromotedOps, evalPromotedTerm]
    simp only [envGet_zero, envGet_succ, hCmp4]
    obtain ⟨hSF_len, hSF_slot, hSF_cnt, hSF_out⟩ := hFinish stack1 res hSL1 hSl1 hOut1
    by_cases hEnd : col + 1 = 4
    · simp only [hEnd, decide_true, ↓reduceIte]; refine BufFuncMReaches.ret ?_; dsimp only
      rw [envGetList_exit12 (n := 24) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x1 tail hTailLen]
      simpa [hEnd] using hCont _ hSF_len hSF_slot hSF_cnt hSF_out
    · simp only [hEnd, decide_false]; refine BufFuncMReaches.ret ?_; dsimp only
      rw [show envGetList _ (_ ++ _) = envGetList _ _ ++ envGetList _ _ from List.map_append,
        show (29 - 5 : Nat) = 24 by decide, envGetList_prefix12 (n := 24) _ _ _ _ _ _ _ _ _ _ _ _ sufT tail hTailLen]
      simp only [envGetList, List.map, envGet_zero, envGet_succ, hE28, hE27]
      rw [show ratePtr + 504#64 = ab0 + BitVec.ofNat 64 (28896 + 504 * (col + 1)) + 11#64 by
        dsimp only [ratePtr]; rw [show 28896 + 504 * (col + 1) = (28896 + 504 * col) + 504 by omega, ← bv64_add_ofNat_add]; bv_solve]
      simpa [hEnd] using hCont _ hSF_len hSF_slot hSF_cnt hSF_out

private theorem bufReaches_rej4Cols_flat
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    (isInit : Bool) {bHdr bTail bCheck bLadder bAdd bDec bExit : BlockId}
    (hChk : checkRej4Cols fn isInit bHdr bTail bCheck bLadder bAdd bDec bExit = true)
    (x1 : Val) (tail : List Val) (hTailLen : tail.length = if isInit then 24 else 25) {ab0 : BitVec 64}
    (hTailPoly : tail[0]? = some (.int .w64 (ab0 + 2608#64)))
    (hTailCnt : tail[if isInit then 8 else 7]? = some (.int .w64 (ab0 + 24768#64)))
    (hTail544 : tail[if isInit then 12 else 11]? = some (.int .w64 544#64))
    {c0 c1 c2 c3 : Nat} (hc0 : c0 ≤ 271) (hc1 : c1 ≤ 271) (hc2 : c2 ≤ 271) (hc3 : c3 ≤ 271)
    {h0 h1 h2 h3 : List (BitVec 16)} {stack : List (BitVec 8)} {rs : RegEnv} {m : BufMem} {stkIdx : Nat}
    (hh0 : h0.length = 272) (hh1 : h1.length = 272) (hh2 : h2.length = 272) (hh3 : h3.length = 272)
    (hStkLen : stack.length = 32992)
    (hS0 : (stack.drop 2608).take 544 = packHalfwordsLE h0) (hS1 : (stack.drop 3152).take 544 = packHalfwordsLE h1)
    (hS2 : (stack.drop 3696).take 544 = packHalfwordsLE h2) (hS3 : (stack.drop 4240).take 544 = packHalfwordsLE h3)
    (hCnt : (stack.drop 24768).take 32 = packU64x4 c0 c1 c2 c3)
    (hStkAt : m[stkIdx]? = some (.init ab0 .full stack))
    (hCont : ∀ stackFinal : List (BitVec 8),
      let nChunks : Nat := if isInit then 21 else 7; let stride : Nat := if isInit then 504 else 168
      let rb : Nat := if isInit then 28896 else 26816
      let r0 := rejChunksFoldPure (stack.drop rb) nChunks c0 h0
      let r1 := rejChunksFoldPure (stack.drop (rb + stride)) nChunks c1 h1
      let r2 := rejChunksFoldPure (stack.drop (rb + 2 * stride)) nChunks c2 h2
      let r3 := rejChunksFoldPure (stack.drop (rb + 3 * stride)) nChunks c3 h3
      stackFinal.length = 32992 →
      (stackFinal.drop 2608).take 544 = packHalfwordsLE r0.2 → (stackFinal.drop 3152).take 544 = packHalfwordsLE r1.2 →
      (stackFinal.drop 3696).take 544 = packHalfwordsLE r2.2 → (stackFinal.drop 4240).take 544 = packHalfwordsLE r3.2 →
      (stackFinal.drop 24768).take 32 = packU64x4 r0.1 r1.1 r2.1 r3.1 →
      (∀ i, (i < 2608 ∨ 4784 ≤ i) → (i < 24768 ∨ 24800 ≤ i) → stackFinal[i]? = stack[i]?) →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop bExit (x1 :: tail)
        rs (m.set stkIdx (.init ab0 .full stackFinal)) arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop bHdr
      (let rb : Nat := if isInit then 28896 else 26816
       (if isInit then [x1, .int .w64 0#64, .int .w64 (ab0 + BitVec.ofNat 64 rb + 11#64)]
         else [x1, .int .w64 (ab0 + BitVec.ofNat 64 rb + 11#64), .int .w64 0#64]) ++ tail)
      rs m arm64BufRawSem := by
  have hStkLt : stkIdx < m.length := (List.getElem?_eq_some_iff.mp hStkAt).1
  have hRbGe : 26816 ≤ if isInit then 28896 else 26816 := by cases isInit <;> decide
  have hDropPres : ∀ (s : List (BitVec 8)) (hi off : Nat), hi ≤ 4784 → 26816 ≤ off →
      (∀ i, (i < 2608 ∨ hi ≤ i) → (i < 24768 ∨ 24800 ≤ i) → s[i]? = stack[i]?) →
      s.drop off = stack.drop off := fun s hi off hHi hOff hOut =>
    List.ext_getElem? fun k => by simp only [List.getElem?_drop]; exact hOut (off + k) (Or.inr (by omega)) (Or.inr (by omega))
  refine bufReaches_rejCol_flat (col := 0) isInit hChk x1 tail hTailLen hTailPoly hTailCnt hTail544
    (by decide) hc0 hh0 hStkLen (by simpa using hS0) hCnt hStkAt fun s1 hSL1 hS0_1 hC1 hOut1 => ?_
  simp only [Nat.zero_add, show ¬(1 = 4) by decide, ↓reduceIte, setU64x4, getU64x4, Nat.mul_zero, Nat.add_zero] at hC1 hS0_1 ⊢
  refine bufReaches_rejCol_flat (col := 1) isInit hChk x1 tail hTailLen hTailPoly hTailCnt hTail544
    (by decide) hc1 hh1 hSL1 (by rw [← hS1]; exact list_slice_eq_of_getElem? fun j hj1 hj2 => hOut1 j (Or.inr (by omega)) (Or.inl (by omega)))
    hC1 (List.getElem?_set_self hStkLt) fun s2 hSL2 hS1_2 hC2 hOut2 => ?_
  simp only [show ¬(1 + 1 = 4) by decide, ↓reduceIte, setU64x4, getU64x4, List.set_set, Nat.mul_one] at hC2 hS1_2 ⊢
  rw [hDropPres s1 3152 _ (by decide) (by omega) hOut1] at hC2 hS1_2
  have hOut20 : ∀ i, (i < 2608 ∨ 3696 ≤ i) → (i < 24768 ∨ 24800 ≤ i) → s2[i]? = stack[i]? := fun i hi1 hi2 =>
    (hOut2 i (by omega) hi2).trans (hOut1 i (by omega) hi2)
  refine bufReaches_rejCol_flat (col := 2) isInit hChk x1 tail hTailLen hTailPoly hTailCnt hTail544
    (by decide) hc2 hh2 hSL2 (by rw [← hS2]; exact list_slice_eq_of_getElem? fun j hj1 hj2 => hOut20 j (Or.inr (by omega)) (Or.inl (by omega)))
    hC2 (List.getElem?_set_self hStkLt) fun s3 hSL3 hS2_3 hC3 hOut3 => ?_
  simp only [show ¬(2 + 1 = 4) by decide, ↓reduceIte, setU64x4, getU64x4, List.set_set] at hC3 hS2_3 ⊢
  rw [show (if isInit then 504 else 168) * 2 = 2 * (if isInit then 504 else 168) by omega,
    hDropPres s2 3696 _ (by decide) (by omega) hOut20] at hC3 hS2_3
  have hOut30 : ∀ i, (i < 2608 ∨ 4240 ≤ i) → (i < 24768 ∨ 24800 ≤ i) → s3[i]? = stack[i]? := fun i hi1 hi2 =>
    (hOut3 i (by omega) hi2).trans (hOut20 i (by omega) hi2)
  refine bufReaches_rejCol_flat (col := 3) isInit hChk x1 tail hTailLen hTailPoly hTailCnt hTail544
    (by decide) hc3 hh3 hSL3 (by rw [← hS3]; exact list_slice_eq_of_getElem? fun j hj1 hj2 => hOut30 j (Or.inr (by omega)) (Or.inl (by omega)))
    hC3 (List.getElem?_set_self hStkLt) fun s4 hSL4 hS3_4 hC4 hOut4 => ?_
  simp only [show (3 + 1 = 4) by decide, ↓reduceIte, setU64x4, getU64x4, List.set_set] at hC4 hS3_4 ⊢
  rw [show (if isInit then 504 else 168) * 3 = 3 * (if isInit then 504 else 168) by omega,
    hDropPres s3 4240 _ (by decide) (by omega) hOut30] at hC4 hS3_4
  dsimp only at hCont ⊢
  refine hCont s4 hSL4 ?_ ?_ ?_ hS3_4 hC4 fun i hi1 hi2 => (hOut4 i (by omega) hi2).trans (hOut30 i (by omega) hi2)
  · rw [← hS0_1]; exact list_slice_eq_of_getElem? fun j hj1 hj2 =>
      (hOut4 j (Or.inl (by omega)) (Or.inl (by omega))).trans ((hOut3 j (Or.inl (by omega)) (Or.inl (by omega))).trans (hOut2 j (Or.inl (by omega)) (Or.inl (by omega))))
  · rw [← hS1_2]; exact list_slice_eq_of_getElem? fun j hj1 hj2 =>
      (hOut4 j (Or.inl (by omega)) (Or.inl (by omega))).trans (hOut3 j (Or.inl (by omega)) (Or.inl (by omega)))
  · rw [← hS2_3]; exact list_slice_eq_of_getElem? fun j hj1 hj2 => hOut4 j (Or.inl (by omega)) (Or.inl (by omega))

/-! ## 4. Flat-Stack Closed Symbolic AST Engine (`FlatKBuf`) -/

private structure KEnv where
  bases : Nat → BitVec 64
  dq : Nat → Dfrac
  v64 : Nat → BitVec 64
  v128 : Nat → BitVec 128
  chunk : Nat → Nat → BitVec 128

private inductive K128 where
  | const (v : BitVec 128)
  | var (id : Nat)
  | chunk (cell idx : Nat)
  | orr (a b : K128)
  | bsl (vd vn vm : K128)
  | bit (vd vn vm : K128)
  | fneg (a : K128)
  | zip1 (a b : K128)
  | zip2 (a b : K128)
  | ins64 (a b : K128)
  | zextHi (a : K128)
  | dupLo (a : K128)
  | dupHi (a : K128)
  | insb0Var64 (a : K128) (id : Nat)
  deriving DecidableEq

private def K128.eval (env : KEnv) : K128 → BitVec 128
  | .const v => v
  | .var id => env.v128 id
  | .chunk c k => env.chunk c k
  | .orr a b => a.eval env ||| b.eval env
  | .bsl vd vn vm => (((vn.eval env ^^^ vm.eval env) &&& vd.eval env) ^^^ vm.eval env)
  | .bit vd vn vm => (vd.eval env ^^^ ((vd.eval env ^^^ vn.eval env) &&& vm.eval env))
  | .fneg a => LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdFneg2d (a.eval env)
  | .zip1 a b => LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdZip1_2d (a.eval env) (b.eval env)
  | .zip2 a b => LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdZip2_2d (a.eval env) (b.eval env)
  | .ins64 a b => bvInsertBits 64 64 (a.eval env) (b.eval env)
  | .zextHi a => (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (a.eval env) 1).zeroExtend 128
  | .dupLo a => LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.dup2x64
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (a.eval env) 0)
  | .dupHi a => LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.dup2x64
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (a.eval env) 1)
  | .insb0Var64 a id => LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns8
      (a.eval env) 0 ((env.v64 id).truncate 8)

private inductive K64 where
  | const (v : BitVec 64)
  | var (id : Nat)
  | ptrVal (cell off : Nat)
  | add (a b : K64)
  | sub (a b : K64)
  | or (a b : K64)
  | and (a b : K64)
  | shl (a b : K64)
  | trunc128 (v : K128)
  | shr64Trunc128 (v : K128)
  | laneHi128 (v : K128)
  | clamp256 (x : K64)
  deriving DecidableEq

private def K64.eval (env : KEnv) : K64 → BitVec 64
  | .const v => v
  | .var id => env.v64 id
  | .ptrVal c o => env.bases c + BitVec.ofNat 64 o
  | .add a b => a.eval env + b.eval env
  | .sub a b => a.eval env - b.eval env
  | .or a b => a.eval env ||| b.eval env
  | .and a b => a.eval env &&& b.eval env
  | .shl a b => a.eval env <<< ((b.eval env).toNat % 64)
  | .trunc128 v => (v.eval env).truncate 64
  | .shr64Trunc128 v => ((v.eval env) >>> 64).truncate 64
  | .laneHi128 v => LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (v.eval env) 1
  | .clamp256 x =>
      let vx := x.eval env
      if ((255#64).ule vx && !(vx - 255#64 == 0#64)) then 256#64 else vx

private def K64.mkTrunc128 : K128 → K64
  | .const v => .const (v.truncate 64)
  | v => .trunc128 v

private def K64.mkShr64Trunc128 : K128 → K64
  | .const v => .const ((v >>> 64).truncate 64)
  | v => .shr64Trunc128 v

private theorem K64.mkTrunc128_eval (env : KEnv) (v : K128) :
    (K64.mkTrunc128 v).eval env = (v.eval env).truncate 64 := by cases v <;> rfl

private theorem K64.mkShr64Trunc128_eval (env : KEnv) (v : K128) :
    (K64.mkShr64Trunc128 v).eval env = ((v.eval env) >>> 64).truncate 64 := by cases v <;> rfl

private def K64.laneTarget (stateOf : Nat → Nat × Nat) : K64 → Option (Nat × Nat)
  | .trunc128 (.zip1 (.var a) (.var b)) =>
      let (p1, l1) := stateOf a; let (p2, _) := stateOf b
      if p1 == p2 then some (2 * p1, l1) else none
  | .shr64Trunc128 (.zip1 (.var a) (.var b)) =>
      let (p1, _) := stateOf a; let (p2, l2) := stateOf b
      if p1 == p2 then some (2 * p1, l2) else none
  | .trunc128 (.zip2 (.var a) (.var b)) =>
      let (p1, l1) := stateOf a; let (p2, _) := stateOf b
      if p1 == p2 then some (2 * p1 + 1, l1) else none
  | .shr64Trunc128 (.zip2 (.var a) (.var b)) =>
      let (p1, _) := stateOf a; let (p2, l2) := stateOf b
      if p1 == p2 then some (2 * p1 + 1, l2) else none
  | .trunc128 (.var a) => let (p1, l1) := stateOf a; some (2 * p1, l1)
  | .shr64Trunc128 (.var a) => let (p1, l1) := stateOf a; some (2 * p1 + 1, l1)
  | .trunc128 (.zextHi (.var a)) => let (p1, l1) := stateOf a; some (2 * p1 + 1, l1)
  | .laneHi128 (.var a) => let (p1, l1) := stateOf a; some (2 * p1 + 1, l1)
  | _ => none

private theorem bv128_truncate64_eq_lane64_0 (v : BitVec 128) :
    v.truncate 64 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v 0 := by
  unfold LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64; bv_solve

private theorem bv128_shr64_truncate64_eq_lane64_1 (v : BitVec 128) :
    (v >>> 64).truncate 64 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v 1 := by
  unfold LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64; bv_solve

private theorem k64_laneTarget_eval_bounded {env : KEnv} {st : Nat → KeccakState}
    {stateOf : Nat → Nat × Nat} {maxVar : Nat}
    (hf : ∀ i < maxVar, env.v128 i = dualLane (st (2 * (stateOf i).1)) (st (2 * (stateOf i).1 + 1)) (stateOf i).2)
    {e : K64} {sIdx lane : Nat}
    (hBnd : (match e with
      | .trunc128 (.zip1 (.var a) (.var b)) | .shr64Trunc128 (.zip1 (.var a) (.var b))
      | .trunc128 (.zip2 (.var a) (.var b)) | .shr64Trunc128 (.zip2 (.var a) (.var b)) =>
        a < maxVar && b < maxVar
      | .trunc128 (.var a) | .shr64Trunc128 (.var a) | .trunc128 (.zextHi (.var a)) | .laneHi128 (.var a) =>
        a < maxVar
      | _ => false) = true)
    (hT : e.laneTarget stateOf = some (sIdx, lane)) :
    e.eval env = (st sIdx).getD lane 0#64 := by
  have hZext : ∀ x : BitVec 64, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (x.zeroExtend 128) 0 = x := fun x => by
    unfold LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64; bv_solve
  have hF0 : (0 : Fin 2) = ⟨0, by decide⟩ := rfl
  have hF1 : (1 : Fin 2) = ⟨1, by decide⟩ := rfl
  cases e with
  | trunc128 v =>
    cases v with
    | zip1 a b | zip2 a b =>
      cases a <;> cases b <;> simp only at hBnd <;> try cases hBnd
      rename_i ia ib; simp only [Bool.and_eq_true, decide_eq_true_eq] at hBnd
      have hfa := hf ia hBnd.1; have hfb := hf ib hBnd.2
      rcases h1 : stateOf ia with ⟨p1, l1⟩; rcases h2 : stateOf ib with ⟨p2, l2⟩
      simp only [K64.laneTarget, h1, h2] at hT; split at hT; swap; · cases hT
      rename_i heq; have hp : p1 = p2 := eq_of_beq heq; subst hp
      injection hT with hP; injection hP with hS hL; subst hS; subst hL
      simp only [h1, h2] at hfa hfb
      simp only [K64.eval, K128.eval, hfa, hfb, bv128_truncate64_eq_lane64_0,
        LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.lane64_simdZip1_2d,
        LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.lane64_simdZip2_2d,
        hF0, KeccakNeonDefs.lane64_dualLane]; simp
    | var ia =>
      simp only [decide_eq_true_eq] at hBnd; have hfa := hf ia hBnd
      rcases h1 : stateOf ia with ⟨p1, l1⟩; simp only [K64.laneTarget, h1] at hT
      injection hT with hP; injection hP with hS hL; subst hS; subst hL
      simp only [h1] at hfa
      simp only [K64.eval, K128.eval, hfa, bv128_truncate64_eq_lane64_0, KeccakNeonDefs.lane64_dualLane]; simp
    | zextHi a =>
      cases a with
      | var ia =>
        simp only [decide_eq_true_eq] at hBnd; have hfa := hf ia hBnd
        rcases h1 : stateOf ia with ⟨p1, l1⟩; simp only [K64.laneTarget, h1] at hT
        injection hT with hP; injection hP with hS hL; subst hS; subst hL
        simp only [h1] at hfa
        simp only [K64.eval, K128.eval, hfa, hF1, KeccakNeonDefs.lane64_dualLane, bv128_truncate64_eq_lane64_0, hZext]; simp
      | _ => cases hBnd
    | _ => cases hBnd
  | shr64Trunc128 v =>
    cases v with
    | zip1 a b | zip2 a b =>
      cases a <;> cases b <;> simp only at hBnd <;> try cases hBnd
      rename_i ia ib; simp only [Bool.and_eq_true, decide_eq_true_eq] at hBnd
      have hfa := hf ia hBnd.1; have hfb := hf ib hBnd.2
      rcases h1 : stateOf ia with ⟨p1, l1⟩; rcases h2 : stateOf ib with ⟨p2, l2⟩
      simp only [K64.laneTarget, h1, h2] at hT; split at hT; swap; · cases hT
      rename_i heq; have hp : p1 = p2 := eq_of_beq heq; subst hp
      injection hT with hP; injection hP with hS hL; subst hS; subst hL
      simp only [h1, h2] at hfa hfb
      simp only [K64.eval, K128.eval, hfa, hfb, bv128_shr64_truncate64_eq_lane64_1,
        LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.lane64_simdZip1_2d,
        LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.lane64_simdZip2_2d,
        hF1, KeccakNeonDefs.lane64_dualLane]; simp
    | var ia =>
      simp only [decide_eq_true_eq] at hBnd; have hfa := hf ia hBnd
      rcases h1 : stateOf ia with ⟨p1, l1⟩; simp only [K64.laneTarget, h1] at hT
      injection hT with hP; injection hP with hS hL; subst hS; subst hL
      simp only [h1] at hfa
      simp only [K64.eval, K128.eval, hfa, bv128_shr64_truncate64_eq_lane64_1, hF1, KeccakNeonDefs.lane64_dualLane]; simp
    | _ => cases hBnd
  | laneHi128 v =>
    cases v with
    | var ia =>
      simp only [decide_eq_true_eq] at hBnd; have hfa := hf ia hBnd
      rcases h1 : stateOf ia with ⟨p1, l1⟩; simp only [K64.laneTarget, h1] at hT
      injection hT with hP; injection hP with hS hL; subst hS; subst hL
      simp only [h1] at hfa
      simp only [K64.eval, K128.eval, hfa, hF1, KeccakNeonDefs.lane64_dualLane]
      simp
    | _ => cases hBnd
  | _ => cases hBnd

private inductive KBool where
  | const (b : Bool)
  | eq64 (a b : K64)
  | uge64 (a b : K64)
  | slt64 (a b : K64)
  | ovfSubS64 (a b : K64)
  | not (a : KBool)
  | and (a b : KBool)
  deriving DecidableEq

private def KBool.eval (env : KEnv) : KBool → Bool
  | .const b => b
  | .eq64 a b => a.eval env == b.eval env
  | .uge64 a b => (b.eval env).ule (a.eval env)
  | .slt64 a b => (a.eval env).slt (b.eval env)
  | .ovfSubS64 a b => evalOvfPred .subS .w64 (a.eval env) (b.eval env)
  | .not a => !(a.eval env)
  | .and a b => a.eval env && b.eval env

private inductive KSymVal where
  | ptr (cell off : Nat)
  | ptrPage (cell : Nat)
  | ptrLow (cell : Nat)
  | k64 (x : K64)
  | k32 (v : BitVec 32)
  | k128 (x : K128)
  | kBool (x : KBool)
  deriving DecidableEq

private def KSymVal.evalVal (env : KEnv) : KSymVal → Val
  | .ptr c o => .int .w64 (env.bases c + BitVec.ofNat 64 o)
  | .ptrPage c => .int .w64 (env.bases c &&& 0xfffffffffffff000#64)
  | .ptrLow c => .int .w64 (env.bases c &&& 4095#64)
  | .k64 x => .int .w64 (x.eval env)
  | .k32 v => .int .w32 v
  | .k128 x => .v128 (x.eval env)
  | .kBool x => .bool (x.eval env)

private def KSymVal.toK64? : KSymVal → Option K64
  | .k64 x => some x
  | .ptr c o => some (.ptrVal c o)
  | _ => none

private theorem kSymVal_toK64_eval {env : KEnv} {sv : KSymVal} {x : K64} (h : sv.toK64? = some x) :
    sv.evalVal env = .int .w64 (x.eval env) := by
  cases sv <;> simp only [KSymVal.toK64?] at h <;> cases h <;> rfl

private def kEnvGet (senv : List KSymVal) (v : VarId) : KSymVal :=
  senv.getD v (.k64 (.const 0#64))

private theorem kEnvGet_eval (env : KEnv) (senv : List KSymVal) (v : VarId) :
    (kEnvGet senv v).evalVal env = envGet (senv.map (KSymVal.evalVal env)) v := by
  induction senv generalizing v with
  | nil => rfl
  | cons hd tl ih => cases v with | zero => rfl | succ j => exact ih j

private theorem envGetList_map_kSymVal_evalVal (env : KEnv) (senv : List KSymVal) (argVars : List VarId) :
    envGetList (senv.map (KSymVal.evalVal env)) argVars =
      (argVars.map (kEnvGet senv)).map (KSymVal.evalVal env) := by
  simp only [envGetList, List.map_map]
  apply List.map_congr_left; intro v _; exact (kEnvGet_eval env senv v).symm

private def kAddPtrOff (i off : Nat) (k : BitVec 64) : KSymVal :=
  if Nat.ble 0x8000000000000000 k.toNat then
    let neg := 0x10000000000000000 - k.toNat
    if Nat.ble neg off then .ptr i (off - neg) else .ptr i (off + k.toNat)
  else .ptr i (off + k.toNat)

private theorem kAddPtrOff_eval (env : KEnv) (i off : Nat) (k : BitVec 64) :
    (kAddPtrOff i off k).evalVal env = .int .w64 ((env.bases i + BitVec.ofNat 64 off) + k) := by
  unfold kAddPtrOff
  split
  · rename_i hGe
    have hkGe : 0x8000000000000000 ≤ k.toNat := Nat.ble_eq.mp hGe
    dsimp only
    split
    · rename_i hLe
      have hLe' : 0x10000000000000000 - k.toNat ≤ off := Nat.ble_eq.mp hLe
      simp only [KSymVal.evalVal]; apply congrArg (Val.int .w64)
      have hNeg : (0#64 - k).toNat = 0x10000000000000000 - k.toNat := by
        rw [BitVec.toNat_sub]; have := k.isLt; simp only [BitVec.toNat_ofNat]; omega
      rw [← hNeg]; exact (bv64_add_neg_ofNat (env.bases i) (by omega)).symm
    · simp only [KSymVal.evalVal]; apply congrArg (Val.int .w64)
      rw [BitVec.add_assoc, BitVec.ofNat_add]; simp
  · simp only [KSymVal.evalVal]; apply congrArg (Val.int .w64)
    rw [BitVec.add_assoc, BitVec.ofNat_add]; simp

private def stepKPureAdd : List KSymVal → Option KSymVal
  | [.ptr i o, .k64 (.const k)] | [.k64 (.const k), .ptr i o] => some (kAddPtrOff i o k)
  | [.ptrPage c, .ptrLow c'] | [.ptrLow c', .ptrPage c] => if c == c' then some (.ptr c 0) else none
  | [.k64 (.const a), .k64 (.const b)] => some (.k64 (.const (a + b)))
  | [a, b] => (a.toK64?).bind fun ka => (b.toK64?).map fun kb => .k64 (.add ka kb)
  | _ => none

private def stepKPureSub : List KSymVal → Option KSymVal
  | [.k64 (.const a), .k64 (.const b)] => some (.k64 (.const (a - b)))
  | [a, b] => (a.toK64?).bind fun ka => (b.toK64?).map fun kb => .k64 (.sub ka kb)
  | _ => none

private def stepKPureOr64 : List KSymVal → Option KSymVal
  | [.ptr i o, .k64 (.const k)] | [.k64 (.const k), .ptr i o] =>
    if k == 0#64 then some (.ptr i o)
    else if Nat.beq i 0 && Nat.beq (o % 16) 0 && Nat.blt k.toNat 16 then
      some (.ptr 0 (o + k.toNat)) else none
  | [.k64 (.const 0#64), .k64 x] | [.k64 x, .k64 (.const 0#64)] => some (.k64 x)
  | [.k64 (.const a), .k64 (.const b)] => some (.k64 (.const (a ||| b)))
  | [.k64 a, .k64 b] => some (.k64 (.or a b))
  | _ => none

private def stepKPureAnd64 : List KSymVal → Option KSymVal
  | [.ptr c 0, .k64 (.const k)] =>
    if k == 0xfffffffffffff000#64 then some (.ptrPage c)
    else if k == 4095#64 then some (.ptrLow c)
    else none
  | [.k64 (.const a), .k64 (.const b)] => some (.k64 (.const (a &&& b)))
  | [.k64 a, .k64 b] => some (.k64 (.and a b))
  | _ => none

private def stepKPure (symMap : SymId → Option KSymVal) (allocaMap : AllocaId → Option KSymVal)
    (p : CorePureOp) (sargs : List KSymVal) : Option KSymVal :=
  match p with
  | .allocaAddr slot off =>
    match sargs with
    | [] => if off ≥ 0 then
        match allocaMap slot with | some (.ptr i b) => some (.ptr i (b + off.toNat)) | _ => none
      else none
    | _ => none
  | .symAddr s off =>
    match sargs with
    | [] => if off ≥ 0 then
        match symMap s with | some (.ptr i b) => some (.ptr i (b + off.toNat)) | _ => none
      else none
    | _ => none
  | .const .w64 v => match sargs with | [] => some (.k64 (.const v)) | _ => none
  | .const .w32 v => match sargs with | [] => some (.k32 v) | _ => none
  | .const128 v => match sargs with | [] => some (.k128 (.const v)) | _ => none
  | .constBool b => match sargs with | [] => some (.kBool (.const b)) | _ => none
  | .zext .w32 .w64 => match sargs with | [.k32 v] => some (.k64 (.const (v.zeroExtend 64))) | _ => none
  | .insertLane128 lo wd =>
    if lo == 64 && wd == 64 then match sargs with | [.k128 a, .k128 b] => some (.k128 (.ins64 a b)) | _ => none
    else none
  | .bin .add .w64 => stepKPureAdd sargs
  | .bin .sub .w64 => stepKPureSub sargs
  | .bin .or .w64 => stepKPureOr64 sargs
  | .bin .or .w32 => match sargs with | [.k32 a, .k32 b] => some (.k32 (a ||| b)) | _ => none
  | .bin .and .w64 => stepKPureAnd64 sargs
  | .bin .shl .w64 =>
    match sargs with
    | [.k64 (.const a), .k64 (.const b)] => some (.k64 (.const (a <<< (b.toNat % 64))))
    | [.k64 a, .k64 b] => some (.k64 (.shl a b))
    | _ => none
  | .cmp .eq .w64 =>
    match sargs with
    | [.k64 (.const a), .k64 (.const b)] => some (.kBool (.const (a == b)))
    | [.k64 a, .k64 b] => some (.kBool (.eq64 a b))
    | _ => none
  | .cmp .uge .w64 =>
    match sargs with
    | [.k64 (.const a), .k64 (.const b)] => some (.kBool (.const (b.ule a)))
    | [.k64 a, .k64 b] => some (.kBool (.uge64 a b))
    | _ => none
  | .cmp .slt .w64 =>
    match sargs with
    | [.k64 (.const a), .k64 (.const b)] => some (.kBool (.const (a.slt b)))
    | [.k64 a, .k64 b] => some (.kBool (.slt64 a b))
    | _ => none
  | .ovf .subS .w64 => match sargs with | [.k64 a, .k64 b] => some (.kBool (.ovfSubS64 a b)) | _ => none
  | .boolNot =>
    match sargs with
    | [.kBool (.const b)] => some (.kBool (.const (!b)))
    | [.kBool a] => some (.kBool (.not a))
    | _ => none
  | .boolAnd =>
    match sargs with
    | [.kBool (.const a), .kBool (.const b)] => some (.kBool (.const (a && b)))
    | [.kBool a, .kBool b] => some (.kBool (.and a b))
    | _ => none
  | .select (.int .w64) =>
    match sargs with
    | [.kBool (.and (.uge64 x (.const 255#64)) (.not (.eq64 (.sub x' (.const 255#64)) (.const 0#64)))),
       .k64 (.const 256#64), .k64 x''] =>
      if x == x' && x == x'' then some (.k64 (.clamp256 x)) else none
    | _ => none
  | _ => none

private theorem stepKPure_sound {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {env : KEnv} {symMap : SymId → Option KSymVal} {allocaMap : AllocaId → Option KSymVal}
    {p : CorePureOp} {sargs : List KSymVal} {out : KSymVal}
    (hBase0 : (env.bases 0).toNat % 16 = 0)
    (hSym : ∀ s sv, symMap s = some sv → sv.evalVal env = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.evalVal env = .int .w64 (ab slot))
    (h : stepKPure symMap allocaMap p sargs = some out) :
    evalCorePureOp symAddr ab tls p (sargs.map (KSymVal.evalVal env)) = out.evalVal env := by
  have hOffAddr : ∀ (base : BitVec 64) (i b : Nat) (off : Int),
      off ≥ 0 → (KSymVal.ptr i b).evalVal env = .int .w64 base →
      Val.int .w64 (base + BitVec.ofInt 64 off) = (KSymVal.ptr i (b + off.toNat)).evalVal env := by
    intro base i b off hoff hEq
    simp only [KSymVal.evalVal, Val.int.injEq, true_and, heq_eq_eq] at hEq ⊢
    rw [← hEq, show BitVec.ofInt 64 off = BitVec.ofNat 64 off.toNat by cases off <;> [rfl; omega],
      BitVec.add_assoc, BitVec.ofNat_add]
  cases p with
  | allocaAddr slot off =>
    cases sargs with
    | nil =>
      simp only [stepKPure] at h; split at h; swap; · cases h
      rename_i hoff; cases ha : allocaMap slot with | none => simp [ha] at h | some sv =>
      cases sv with
      | ptr i b => simp only [ha, Option.some.injEq] at h; subst h; exact hOffAddr _ i b off hoff (hAlloca slot _ ha)
      | _ => simp [ha] at h
    | cons _ _ => simp [stepKPure] at h
  | symAddr s off =>
    cases sargs with
    | nil =>
      simp only [stepKPure] at h; split at h; swap; · cases h
      rename_i hoff; cases hs : symMap s with | none => simp [hs] at h | some sv =>
      cases sv with
      | ptr i b => simp only [hs, Option.some.injEq] at h; subst h; exact hOffAddr _ i b off hoff (hSym s _ hs)
      | _ => simp [hs] at h
    | cons _ _ => simp [stepKPure] at h
  | const w _ => cases w <;> cases sargs <;> simp only [stepKPure] at h <;> cases h <;> rfl
  | const128 _ | constBool _ => cases sargs <;> simp only [stepKPure] at h <;> cases h; rfl
  | zext w1 w2 =>
    cases w1 <;> cases w2 <;> simp [stepKPure] at h
    split at h <;> cases h; rfl
  | insertLane128 _ _ =>
    simp only [stepKPure] at h; split at h; swap; · cases h
    rename_i hlw; simp only [Bool.and_eq_true, beq_iff_eq] at hlw; rcases hlw with ⟨rfl, rfl⟩; split at h <;> cases h; rfl
  | bin op w =>
    cases op <;> cases w <;> simp only [stepKPure] at h <;> try cases h
    · unfold stepKPureAdd at h; split at h
      · cases h; rw [kAddPtrOff_eval]; rfl
      · cases h; rw [kAddPtrOff_eval]; simp [evalCorePureOp, evalBinOp, argAt, Val.asInt, KSymVal.evalVal, K64.eval, BitVec.add_comm]
      · split at h; swap; · cases h
        rename_i hEq; have hC := eq_of_beq hEq; subst hC; cases h
        simp [evalCorePureOp, evalBinOp, argAt, Val.asInt, KSymVal.evalVal, MlKemV5SymEngine.bv64_page_add_off]
      · split at h; swap; · cases h
        rename_i hEq; have hC := eq_of_beq hEq; subst hC; cases h
        simp only [List.map, evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte, KSymVal.evalVal, BitVec.add_zero]
        rw [BitVec.add_comm, MlKemV5SymEngine.bv64_page_add_off]
      · cases h; rfl
      · next a b _ _ _ _ _ =>
        cases ha : a.toK64? with | none => simp [ha] at h | some ka =>
        cases hb : b.toK64? with | none => simp [ha, hb] at h | some kb =>
        simp only [ha, hb, Option.bind_some, Option.map_some, Option.some.injEq] at h; subst h
        rw [List.map, List.map, List.map, kSymVal_toK64_eval ha, kSymVal_toK64_eval hb]; rfl
      · cases h
    · unfold stepKPureSub at h; split at h
      · cases h; rfl
      · next a b _ =>
        cases ha : a.toK64? with | none => simp [ha] at h | some ka =>
        cases hb : b.toK64? with | none => simp [ha, hb] at h | some kb =>
        simp only [ha, hb, Option.bind_some, Option.map_some, Option.some.injEq] at h; subst h
        rw [List.map, List.map, List.map, kSymVal_toK64_eval ha, kSymVal_toK64_eval hb]; rfl
      · cases h
    · unfold stepKPureAnd64 at h; split at h
      · split at h
        · rename_i hk; have hK := eq_of_beq hk; subst hK; cases h; simp [evalCorePureOp, evalBinOp, argAt, Val.asInt, KSymVal.evalVal, K64.eval]
        · split at h
          · rename_i hk; have hK := eq_of_beq hk; subst hK; cases h; simp [evalCorePureOp, evalBinOp, argAt, Val.asInt, KSymVal.evalVal, K64.eval]
          · cases h
      · cases h; rfl
      · cases h; rfl
      · cases h
    · split at h <;> cases h; rfl
    · unfold stepKPureOr64 at h; split at h
      · split at h
        · rename_i hk; have hK := eq_of_beq hk; subst hK; cases h; simp [evalCorePureOp, evalBinOp, argAt, Val.asInt, KSymVal.evalVal, K64.eval]
        · split at h; swap; · cases h
          rename_i hc; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hc; rcases hc with ⟨⟨rfl, hMod⟩, hLt⟩; cases h
          simp [evalCorePureOp, evalBinOp, argAt, Val.asInt, KSymVal.evalVal, K64.eval, bv64_align16_or hBase0 hMod hLt]
      · split at h
        · rename_i hk; have hK := eq_of_beq hk; subst hK; cases h; simp [evalCorePureOp, evalBinOp, argAt, Val.asInt, KSymVal.evalVal, K64.eval]
        · split at h; swap; · cases h
          rename_i hc; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hc; rcases hc with ⟨⟨rfl, hMod⟩, hLt⟩; cases h
          simp [evalCorePureOp, evalBinOp, argAt, Val.asInt, KSymVal.evalVal, K64.eval, BitVec.or_comm, bv64_align16_or hBase0 hMod hLt]
      · cases h; simp [evalCorePureOp, evalBinOp, argAt, Val.asInt, KSymVal.evalVal, K64.eval]
      · cases h; simp [evalCorePureOp, evalBinOp, argAt, Val.asInt, KSymVal.evalVal, K64.eval]
      · cases h; rfl
      · cases h; rfl
      · cases h
    · split at h <;> cases h <;> rfl
  | cmp pred w =>
    cases pred <;> cases w <;> simp [stepKPure] at h
    all_goals (split at h <;> cases h <;> rfl)
  | ovf op w =>
    cases op <;> cases w <;> simp [stepKPure] at h
    split at h <;> cases h; rfl
  | boolNot | boolAnd => simp only [stepKPure] at h; split at h <;> cases h <;> rfl
  | select ty =>
    cases ty <;> simp only [stepKPure] at h <;> try cases h
    rename_i w; cases w <;> simp only at h <;> try cases h
    split at h; swap; · cases h
    split at h; swap; · cases h
    rename_i hEq; simp only [Bool.and_eq_true, beq_iff_eq] at hEq; rcases hEq with ⟨rfl, rfl⟩; cases h
    simp only [List.map, evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, KSymVal.evalVal, KBool.eval, K64.eval, Val.asBool]
    split <;> rfl
  | _ => simp [stepKPure] at h

private def stepKRaw (id : RawId) (ins : List KSymVal) : Option (List KSymVal) :=
  match id, ins with
  | 0x0107, [.k128 v] | 0x0111, [.k128 v] => some [.k64 (K64.mkTrunc128 v)]
  | 0x08b8, [.k128 v] => some [.k128 (.zextHi v)]
  | 0x1480, [.k128 v] => some [.k128 (.dupLo v)]
  | 0x1580, [.k128 v] => some [.k128 (.dupHi v)]
  | 0x1587, [.k128 v] => some [.k64 (.laneHi128 v)]
  | 0x0343, [.k128 a, .k128 b] => some [.k128 (if a == b then a else .orr a b)]
  | 0x03a3, [.k128 vd, .k128 vn, .k128 vm] => some [.k128 (.bsl vd vn vm)]
  | 0x03c3, [.k128 vd, .k128 vn, .k128 vm] => some [.k128 (.bit vd vn vm)]
  | 0x05ef, [.k128 v] => some [.k128 (.fneg v)]
  | 0x083b, [.k128 a, .k128 b] => some [.k128 (.zip1 a b)]
  | 0x083f, [.k128 a, .k128 b] => some [.k128 (.zip2 a b)]
  | 0x1413, [.k128 a, .k64 (.var vid)] => some [.k128 (.insb0Var64 a vid)]
  | _, _ => none

private theorem stepKRaw_sound (env : KEnv) {id : RawId} {ins outs : List KSymVal}
    (h : stepKRaw id ins = some outs) :
    evalMlKemRaw id (ins.map (KSymVal.evalVal env)) = some (outs.map (KSymVal.evalVal env)) := by
  unfold stepKRaw at h
  split at h <;> cases h
  · simp only [List.map, KSymVal.evalVal, K64.mkTrunc128_eval]; rfl
  · simp only [List.map, KSymVal.evalVal, K64.mkTrunc128_eval]; rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rename_i a b
    by_cases hab : (a == b) = true
    · have := eq_of_beq hab; subst this; simp [KSymVal.evalVal, evalMlKemRaw, BitVec.or_self]
    · simp [hab, KSymVal.evalVal, K128.eval, evalMlKemRaw]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-! ### 4.1 `FlatKBuf`: Multi-Width Cache + Clobber-Tracked Flat Stack Representation -/

private structure FlatKBuf where
  len : Nat
  full : Bool := true
  splitW128From : Option Nat := none
  chunk : Option (Nat × Nat × Nat) := none
  cache16 : List (Nat × K128) := []
  cache8 : List (Nat × K64) := []
  clob : List (Nat × Nat) := []
  deriving DecidableEq

private def FlatKBuf.Matches (env : KEnv) (ci : Nat) (origBs : List (BitVec 8))
    (kb : FlatKBuf) (c : BufCell) : Prop :=
  ∃ bs : List (BitVec 8),
    c = .init (env.bases ci) (env.dq ci) bs ∧
    (kb.full = true → env.dq ci = .full) ∧
    bs.length = kb.len ∧ kb.len ≤ 2 ^ 64 ∧
    (∀ off e, lookupNat kb.cache16 off = some e →
      off + 16 ≤ kb.len ∧ (bs.drop off).take 16 = leBytes128 (e.eval env)) ∧
    (∀ off e, lookupNat kb.cache8 off = some e →
      off + 8 ≤ kb.len ∧ (bs.drop off).take 8 = leBytes64 (e.eval env)) ∧
    (∀ cBase cLen cId, kb.chunk = some (cBase, cLen, cId) →
      ∀ k, 16 * k + 16 ≤ cLen → cBase + 16 * k + 16 ≤ kb.len →
        allDisjoint kb.clob (cBase + 16 * k) 16 = true →
        (bs.drop (cBase + 16 * k)).take 16 = leBytes128 (env.chunk cId k)) ∧
    (∀ i, (∀ p ∈ kb.clob, i < p.1 ∨ p.1 + p.2 ≤ i) → bs[i]? = origBs[i]?)

private def FlatKBufsMatch (env : KEnv) (origs : List (List (BitVec 8)))
    (kbufs : List FlatKBuf) (m : BufMem) : Prop :=
  kbufs.length = m.length ∧ origs.length = m.length ∧
  ∀ (i : Nat) (kb : FlatKBuf) orig c, kbufs[i]? = some kb → origs[i]? = some orig → m[i]? = some c →
    kb.Matches env i orig c

private def kBufLoad (kb : FlatKBuf) (w : MemW) (off : Nat) : Option KSymVal :=
  if Nat.ble (off + w.bytes) kb.len then
    match w with
    | .w128 =>
      if Nat.beq (off % 16) 0 then
        match lookupNat kb.cache16 off with
        | some v => some (.k128 v)
        | none =>
          match kb.chunk with
          | some (cBase, cLen, cId) =>
            if Nat.ble cBase off && Nat.ble (off + 16) (cBase + cLen) &&
               Nat.beq ((off - cBase) % 16) 0 && allDisjoint kb.clob off 16 then
              some (.k128 (.chunk cId ((off - cBase) / 16)))
            else none
          | none => none
      else none
    | .w64 =>
      if Nat.beq (off % 8) 0 then
        match lookupNat kb.cache8 off with
        | some (.ptrVal c o) => some (.ptr c o)
        | some v => some (.k64 v)
        | none =>
          if Nat.beq (off % 16) 0 then
            (lookupNat kb.cache16 off).map fun v => .k64 (K64.mkTrunc128 v)
          else
            (lookupNat kb.cache16 (off - 8)).map fun v => .k64 (K64.mkShr64Trunc128 v)
      else none
    | _ => none
  else none

private theorem leBytes128_split_lo_hi (v : BitVec 128) :
    (leBytes128 v).take 8 = leBytes64 (v.truncate 64) ∧
    (leBytes128 v).drop 8 = leBytes64 ((v >>> 64).truncate 64) := by
  simp only [leBytes128, leBytes64, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, List.cons.injEq, and_true]
  exact ⟨⟨by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve⟩,
    ⟨by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve⟩⟩

private theorem kBufLoad_sound {env : KEnv} {ci off : Nat} {origBs : List (BitVec 8)}
    {kb : FlatKBuf} {w : MemW} {out : KSymVal} {c : BufCell}
    (hM : kb.Matches env ci origBs c) (hLd : kBufLoad kb w off = some out) :
    c.read (env.bases ci + BitVec.ofNat 64 off) w = some (out.evalVal env) := by
  rcases hM with ⟨bs, rfl, _, hLen, hBnd, hC16, hC8, hCh, _⟩
  unfold kBufLoad at hLd; split at hLd; swap; · cases hLd
  rename_i hEnd; have hEnd' : off + w.bytes ≤ kb.len := Nat.ble_eq.mp hEnd
  rw [BufCell.read_init_at (env.bases ci) (env.dq ci) bs off w (by omega) (by omega)]
  cases w with
  | w128 =>
    dsimp only [MemW.bytes] at hEnd' ⊢; simp only at hLd; split at hLd; swap; · cases hLd
    cases hLk : lookupNat kb.cache16 off with
    | some e =>
      simp only [hLk, Option.some.injEq] at hLd; subst hLd; rw [(hC16 off e hLk).2]
      exact congrArg some (ProofLib.V4.Val.decodeLE_encodeLE .w128 (v := .v128 _) rfl)
    | none =>
      simp only [hLk] at hLd
      cases hChunk : kb.chunk with | none => simp [hChunk] at hLd | some p =>
      rcases p with ⟨cBase, cLen, cId⟩; simp only [hChunk] at hLd; split at hLd; swap; · cases hLd
      rename_i hCond; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hCond; rcases hCond with ⟨⟨⟨hGe, hLe⟩, hMod⟩, hDisj⟩
      simp only [Option.some.injEq] at hLd; subst hLd
      have hOffEq : cBase + 16 * ((off - cBase) / 16) = off := by omega
      have hBs := hCh cBase cLen cId hChunk ((off - cBase) / 16) (by omega) (by omega) (by rwa [hOffEq])
      rw [hOffEq] at hBs; rw [hBs]
      exact congrArg some (ProofLib.V4.Val.decodeLE_encodeLE .w128 (v := .v128 _) rfl)
  | w64 =>
    dsimp only [MemW.bytes] at hEnd' ⊢; simp only at hLd; split at hLd; swap; · cases hLd
    rename_i hMod8; have hMod8' : off % 8 = 0 := Nat.beq_eq.mp hMod8
    cases hLk8 : lookupNat kb.cache8 off with
    | some e =>
      simp only [hLk8] at hLd
      cases e with
      | ptrVal c o =>
        simp only [Option.some.injEq] at hLd; subst hLd; rw [(hC8 off _ hLk8).2]
        exact congrArg some (ProofLib.V4.Val.decodeLE_encodeLE .w64 (v := .int .w64 _) rfl)
      | _ =>
        simp only [Option.some.injEq] at hLd; subst hLd; rw [(hC8 off _ hLk8).2]
        exact congrArg some (ProofLib.V4.Val.decodeLE_encodeLE .w64 (v := .int .w64 _) rfl)
    | none =>
      simp only [hLk8] at hLd; split at hLd
      · cases hLk16 : lookupNat kb.cache16 off with | none => simp [hLk16] at hLd | some v =>
        simp only [hLk16, Option.map_some, Option.some.injEq] at hLd; subst hLd
        have hLo : (bs.drop off).take 8 = leBytes64 ((v.eval env).truncate 64) := by
          simpa [List.take_take, (leBytes128_split_lo_hi (v.eval env)).1] using congrArg (List.take 8) (hC16 off v hLk16).2
        rw [hLo, show (KSymVal.k64 (K64.mkTrunc128 v)).evalVal env = .int .w64 ((v.eval env).truncate 64) by simp [KSymVal.evalVal, K64.mkTrunc128_eval]]
        exact congrArg some (ProofLib.V4.Val.decodeLE_encodeLE .w64 (v := .int .w64 _) rfl)
      · cases hLk16 : lookupNat kb.cache16 (off - 8) with | none => simp [hLk16] at hLd | some v =>
        rename_i hNe16; have hGe8 : 8 ≤ off := by have : off % 16 ≠ 0 := fun h => hNe16 (Nat.beq_eq.mpr h); omega
        simp only [hLk16, Option.map_some, Option.some.injEq] at hLd; subst hLd
        have hHi : (bs.drop off).take 8 = leBytes64 (((v.eval env) >>> 64).truncate 64) := by
          have h1 := congrArg (List.drop 8) (hC16 (off - 8) v hLk16).2
          rwa [List.drop_take, List.drop_drop, show off - 8 + 8 = off by omega, show 16 - 8 = 8 by rfl, (leBytes128_split_lo_hi (v.eval env)).2] at h1
        rw [hHi, show (KSymVal.k64 (K64.mkShr64Trunc128 v)).evalVal env = .int .w64 (((v.eval env) >>> 64).truncate 64) by simp [KSymVal.evalVal, K64.mkShr64Trunc128_eval]]
        exact congrArg some (ProofLib.V4.Val.decodeLE_encodeLE .w64 (v := .int .w64 _) rfl)
  | w8 | w16 | w32 => simp at hLd

private def kBufStore (kb : FlatKBuf) (w : MemW) (off : Nat) (sv : KSymVal) : Option FlatKBuf :=
  if kb.full && Nat.ble (off + w.bytes) kb.len && Nat.beq (off % 8) 0 then
    let c16 := kb.cache16.filter (fun p => disjointRange p.1 16 off w.bytes)
    let c8 := kb.cache8.filter (fun p => disjointRange p.1 8 off w.bytes)
    let clob' := (off, w.bytes) :: kb.clob
    match w with
    | .w128 =>
      match sv with
      | .k128 v =>
        let doSplit := match kb.splitW128From with | some lo => Nat.ble lo off | none => false
        if doSplit then
          some { kb with
            cache16 := c16
            cache8 := (off, K64.mkTrunc128 v) :: (off + 8, K64.mkShr64Trunc128 v) :: c8
            clob := clob' }
        else
          some { kb with cache16 := (off, v) :: c16, cache8 := c8, clob := clob' }
      | _ => none
    | .w64 =>
      sv.toK64?.map fun x => { kb with cache16 := c16, cache8 := (off, x) :: c8, clob := clob' }
    | _ => none
  else none

private theorem allDisjoint_cons_iff {a la off len : Nat} {clob : List (Nat × Nat)} :
    allDisjoint ((a, la) :: clob) off len = true ↔
      (a + la ≤ off ∨ off + len ≤ a) ∧ allDisjoint clob off len = true := by
  simp [allDisjoint, disjointRange_iff]; tauto

private theorem lookupNat_filter_back {α : Type} {f : Nat → Bool} {l : List (Nat × α)} {o : Nat} {e : α}
    (hLk : lookupNat (l.filter (fun p => f p.1)) o = some e) (hf : f o = true) :
    lookupNat l o = some e := by
  induction l with
  | nil => cases hLk
  | cons p tl ih =>
    simp only [List.filter_cons] at hLk
    split at hLk
    · simp only [lookupNat] at hLk ⊢
      cases hEq : Nat.beq p.1 o <;> simp only [hEq] at hLk
      · exact ih hLk
      · exact hLk
    · rename_i hF
      have hNe : Nat.beq p.1 o = false := by
        cases hEq : Nat.beq p.1 o with
        | false => rfl
        | true => have := Nat.beq_eq.mp hEq; subst this; simp [hf] at hF
      simp only [lookupNat, hNe]; exact ih hLk

private theorem updateBytes_slice_eq_len {bs patch : List (BitVec 8)} {off len : Nat}
    (hPLen : patch.length = len) (hEnd : off + len ≤ bs.length) :
    ((updateBytes bs off patch).drop off).take len = patch := by
  rw [← hPLen]; exact updateBytes_slice_eq (by omega)

private theorem kBufStore_sound {env : KEnv} {ci off : Nat} {origBs : List (BitVec 8)}
    {kb kb' : FlatKBuf} {w : MemW} {sv : KSymVal} {c : BufCell}
    (hM : kb.Matches env ci origBs c) (hSt : kBufStore kb w off sv = some kb') :
    ∃ c', c.write (env.bases ci + BitVec.ofNat 64 off) w (sv.evalVal env) = some [c'] ∧
      kb'.Matches env ci origBs c' := by
  rcases hM with ⟨bs, rfl, hFullDq, hLen, hBnd, hC16, hC8, hCh, hOrig⟩
  unfold kBufStore at hSt
  split at hSt; swap; · cases hSt
  rename_i hCond; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hCond
  rcases hCond with ⟨⟨hFull, hEnd⟩, _⟩
  have hDq : env.dq ci = .full := hFullDq hFull
  have hBase : ∀ (patch : List (BitVec 8)), patch.length = w.bytes →
      let bs' := updateBytes bs off patch
      bs'.length = kb.len ∧
      (∀ o e, lookupNat (kb.cache16.filter (fun p => disjointRange p.1 16 off w.bytes)) o = some e →
        o + 16 ≤ kb.len ∧ (bs'.drop o).take 16 = leBytes128 (e.eval env)) ∧
      (∀ o e, lookupNat (kb.cache8.filter (fun p => disjointRange p.1 8 off w.bytes)) o = some e →
        o + 8 ≤ kb.len ∧ (bs'.drop o).take 8 = leBytes64 (e.eval env)) ∧
      (∀ cBase cLen cId, kb.chunk = some (cBase, cLen, cId) →
        ∀ k, 16 * k + 16 ≤ cLen → cBase + 16 * k + 16 ≤ kb.len →
          allDisjoint ((off, w.bytes) :: kb.clob) (cBase + 16 * k) 16 = true →
          (bs'.drop (cBase + 16 * k)).take 16 = leBytes128 (env.chunk cId k)) ∧
      (∀ i, (∀ p ∈ (off, w.bytes) :: kb.clob, i < p.1 ∨ p.1 + p.2 ≤ i) → bs'[i]? = origBs[i]?) := by
    intro patch hPL
    refine ⟨by rw [updateBytes_length (by omega), hLen], ?_, ?_, ?_, ?_⟩
    · intro o e hLk; have hMem := List.mem_filter.mp (lookupNat_mem hLk)
      have hD := (disjointRange_iff _ _ _ _).mp hMem.2
      have hOld := lookupNat_filter_back (f := fun x => disjointRange x 16 off w.bytes) hLk hMem.2
      exact ⟨(hC16 o e hOld).1, (updateBytes_slice_disjoint (by omega) (by omega)).trans (hC16 o e hOld).2⟩
    · intro o e hLk; have hMem := List.mem_filter.mp (lookupNat_mem hLk)
      have hD := (disjointRange_iff _ _ _ _).mp hMem.2
      have hOld := lookupNat_filter_back (f := fun x => disjointRange x 8 off w.bytes) hLk hMem.2
      exact ⟨(hC8 o e hOld).1, (updateBytes_slice_disjoint (by omega) (by omega)).trans (hC8 o e hOld).2⟩
    · intro cBase cLen cId hChunk k hk1 hk2 hD; obtain ⟨hD1, hD2⟩ := allDisjoint_cons_iff.mp hD
      exact (updateBytes_slice_disjoint (by omega) (by omega)).trans (hCh cBase cLen cId hChunk k hk1 hk2 hD2)
    · intro i hi; have hOut := hi (off, w.bytes) (List.mem_cons_self ..)
      exact (updateBytes_getElem?_outside (by omega) (by omega)).trans (hOrig i fun p hp => hi p (List.mem_cons_of_mem _ hp))
  cases w with
  | w128 =>
    cases sv with
    | k128 v =>
      obtain ⟨hLen', hFilt16, hFilt8, hCh', hOrig'⟩ := hBase (leBytes128 (v.eval env)) rfl
      set bs' := updateBytes bs off (leBytes128 (v.eval env))
      have hWr : (BufCell.init (env.bases ci) (env.dq ci) bs).write
          (env.bases ci + BitVec.ofNat 64 off) .w128 (.v128 (v.eval env)) =
          some [.init (env.bases ci) (env.dq ci) bs'] := by
        rw [hDq, BufCell.write_init_at (env.bases ci) bs off .w128 _ (by omega) (by simp [MemW.bytes] at hEnd ⊢; omega)]; rfl
      have hSelf16 : (bs'.drop off).take 16 = leBytes128 (v.eval env) :=
        updateBytes_slice_eq_len (bs := bs) (patch := leBytes128 (v.eval env)) rfl (by simp [MemW.bytes] at hEnd; omega)
      dsimp only [MemW.bytes] at hSt hEnd hFilt16 hFilt8 hCh' hOrig'
      by_cases hSp : (match kb.splitW128From with | some lo => Nat.ble lo off | none => false) = true
      · simp only [hSp, ↓reduceIte, Option.some.injEq] at hSt; subst hSt
        refine ⟨.init (env.bases ci) (env.dq ci) bs', hWr, ⟨bs', rfl, fun _ => hDq, hLen', hBnd, hFilt16, ?_, hCh', hOrig'⟩⟩
        intro o e hLk; simp only [lookupNat] at hLk
        split at hLk
        · rename_i hEq; have hO := Nat.beq_eq.mp hEq; subst hO; simp only [Option.some.injEq] at hLk; subst hLk
          exact ⟨by dsimp only; omega, by rw [K64.mkTrunc128_eval, ← (leBytes128_split_lo_hi (v.eval env)).1, ← hSelf16]; simp [List.take_take]⟩
        · split at hLk
          · rename_i hEq; have hO := Nat.beq_eq.mp hEq; subst hO; simp only [Option.some.injEq] at hLk; subst hLk
            exact ⟨by dsimp only; omega, by rw [K64.mkShr64Trunc128_eval, ← (leBytes128_split_lo_hi (v.eval env)).2, ← hSelf16, List.drop_take, List.drop_drop]⟩
          · exact hFilt8 o e hLk
      · simp only [hSp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hSt; subst hSt
        refine ⟨.init (env.bases ci) (env.dq ci) bs', hWr, ⟨bs', rfl, fun _ => hDq, hLen', hBnd, ?_, hFilt8, hCh', hOrig'⟩⟩
        intro o e hLk; simp only [lookupNat] at hLk
        split at hLk
        · rename_i hEq; have hO := Nat.beq_eq.mp hEq; subst hO; simp only [Option.some.injEq] at hLk; subst hLk; exact ⟨by omega, hSelf16⟩
        · exact hFilt16 o e hLk
    | _ => simp at hSt
  | w64 =>
    cases hx : sv.toK64? with
    | none => simp [hx] at hSt
    | some x =>
      simp only [hx, Option.map_some, Option.some.injEq] at hSt; subst hSt
      obtain ⟨hLen', hFilt16, hFilt8, hCh', hOrig'⟩ := hBase (leBytes64 (x.eval env)) rfl
      set bs' := updateBytes bs off (leBytes64 (x.eval env))
      have hWr : (BufCell.init (env.bases ci) (env.dq ci) bs).write
          (env.bases ci + BitVec.ofNat 64 off) .w64 (sv.evalVal env) =
          some [.init (env.bases ci) (env.dq ci) bs'] := by
        rw [kSymVal_toK64_eval (env := env) hx, hDq,
          BufCell.write_init_at (env.bases ci) bs off .w64 _ (by omega) (by simp [MemW.bytes] at hEnd ⊢; omega)]; rfl
      dsimp only [MemW.bytes] at hEnd hFilt16 hFilt8 hCh' hOrig'
      refine ⟨.init (env.bases ci) (env.dq ci) bs', hWr, ⟨bs', rfl, fun _ => hDq, hLen', hBnd, hFilt16, ?_, hCh', hOrig'⟩⟩
      intro o e hLk; simp only [lookupNat] at hLk
      split at hLk
      · rename_i hEq; have hO := Nat.beq_eq.mp hEq; subst hO; simp only [Option.some.injEq] at hLk; subst hLk
        exact ⟨by omega, updateBytes_slice_eq_len (bs := bs) (patch := leBytes64 (x.eval env)) rfl (by omega)⟩
      · exact hFilt8 o e hLk
  | w8 | w16 | w32 => simp at hSt

private def stepKOp
    (symMap : SymId → Option KSymVal) (allocaMap : AllocaId → Option KSymVal)
    (op : Op) (senv : List KSymVal) (kbufs : List FlatKBuf) : Option (List KSymVal × List FlatKBuf) :=
  match op with
  | .pure p argVars =>
    (stepKPure symMap allocaMap p (argVars.map (kEnvGet senv))).map fun sv => (sv :: senv, kbufs)
  | .isaRaw id argVars =>
    (stepKRaw id (argVars.map (kEnvGet senv))).map fun outs => (outs.reverse ++ senv, kbufs)
  | .load w addrVar =>
    match kEnvGet senv addrVar with
    | .ptr ci off => (kbufs[ci]?).bind fun kb => (kBufLoad kb w off).map fun sv => (sv :: senv, kbufs)
    | _ => none
  | .store w addrVar valVar =>
    match kEnvGet senv addrVar with
    | .ptr ci off =>
      (kbufs[ci]?).bind fun kb =>
        (kBufStore kb w off (kEnvGet senv valVar)).map fun kb' => (senv, kbufs.set ci kb')
    | _ => none
  | _ => none

private def stepKOps
    (symMap : SymId → Option KSymVal) (allocaMap : AllocaId → Option KSymVal) :
    List Op → List KSymVal → List FlatKBuf → Option (List KSymVal × List FlatKBuf)
  | [], senv, kbufs => some (senv, kbufs)
  | op :: rest, senv, kbufs =>
    (stepKOp symMap allocaMap op senv kbufs).bind fun (senv', kbufs') =>
      stepKOps symMap allocaMap rest senv' kbufs'

private theorem bufFuncMReaches_of_stepKOps
    {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {env : KEnv} {origs : List (List (BitVec 8))}
    {symMap : SymId → Option KSymVal} {allocaMap : AllocaId → Option KSymVal}
    {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List KSymVal} {kbufs kbufs' : List FlatKBuf}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop} {m : BufMem}
    (hBase0 : (env.bases 0).toNat % 16 = 0)
    (hSym : ∀ s sv, symMap s = some sv → sv.evalVal env = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.evalVal env = .int .w64 (ab slot))
    (hStep : stepKOps symMap allocaMap ops senv kbufs = some (senv', kbufs'))
    (hMatch : FlatKBufsMatch env origs kbufs m)
    (hCont : ∀ m', FlatKBufsMatch env origs kbufs' m' →
      (∀ j : Nat, kbufs[j]?.map FlatKBuf.full = some false → m'[j]? = m[j]?) →
      BufFuncMReaches m'
        (evalPromotedOps symAddr ab tls rest (senv'.map (KSymVal.evalVal env)) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (ops.map .orig ++ rest) (senv.map (KSymVal.evalVal env)) regs k)
      Q arm64BufRawSem := by
  induction ops generalizing senv kbufs m with
  | nil => cases hStep; exact hCont m hMatch (fun _ _ => rfl)
  | cons op tl ih =>
    unfold stepKOps at hStep
    cases h1 : stepKOp symMap allocaMap op senv kbufs with | none => simp [h1] at hStep | some p =>
    rcases p with ⟨se1, kb1⟩; simp only [h1, Option.bind_some] at hStep; simp only [List.map_cons, List.cons_append]
    cases op with
    | pure pOp argVars =>
      unfold stepKOp at h1; cases hp : stepKPure symMap allocaMap pOp (argVars.map (kEnvGet senv)) with | none => simp [hp] at h1 | some sv =>
      simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩
      dsimp only [evalPromotedOps]; rw [envGetList_map_kSymVal_evalVal, stepKPure_sound hBase0 hSym hAlloca hp]
      exact ih hStep hMatch hCont
    | isaRaw id argVars =>
      unfold stepKOp at h1; cases hr : stepKRaw id (argVars.map (kEnvGet senv)) with | none => simp [hr] at h1 | some outs =>
      simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩
      dsimp only [evalPromotedOps]; rw [envGetList_map_kSymVal_evalVal]
      obtain ⟨_, _, _, hTbl, hRel⟩ := evalMlKemRaw_sound id _ _ (stepKRaw_sound env hr)
      refine BufFuncMReaches.isaRaw_det hTbl (fun outs' h => by rcases h with ⟨c, hc⟩; exact hRel c outs' hc) ?_
      rw [← List.map_reverse, ← List.map_append]; exact ih hStep hMatch hCont
    | load w addrVar =>
      unfold stepKOp at h1
      cases ha : kEnvGet senv addrVar with
      | ptr ci off =>
        simp only [ha] at h1
        cases hKb : kbufs[ci]? with | none => simp [hKb] at h1 | some kb =>
        simp only [hKb, Option.bind_some] at h1
        cases hLd : kBufLoad kb w off with | none => simp [hLd] at h1 | some sv =>
        simp only [hLd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩
        have hMLt : ci < m.length := hMatch.1 ▸ (List.getElem?_eq_some_iff.mp hKb).1
        have hOLt : ci < origs.length := hMatch.2.1.symm ▸ hMLt
        have hCAt : m[ci]? = some (m[ci]'hMLt) := List.getElem?_eq_getElem hMLt
        have hCM := hMatch.2.2 ci kb (origs[ci]'hOLt) (m[ci]'hMLt) hKb (List.getElem?_eq_getElem hOLt) hCAt
        dsimp only [evalPromotedOps]; rw [show (envGet (senv.map (KSymVal.evalVal env)) addrVar).as64 = env.bases ci + BitVec.ofNat 64 off by rw [← kEnvGet_eval, ha]; rfl]
        exact BufFuncMReaches.load_at hCAt (kBufLoad_sound hCM hLd) (ih hStep hMatch hCont)
      | _ => simp [ha] at h1
    | store w addrVar valVar =>
      unfold stepKOp at h1
      cases ha : kEnvGet senv addrVar with
      | ptr ci off =>
        simp only [ha] at h1
        cases hKb : kbufs[ci]? with | none => simp [hKb] at h1 | some kb =>
        simp only [hKb, Option.bind_some] at h1
        cases hSt : kBufStore kb w off (kEnvGet senv valVar) with | none => simp [hSt] at h1 | some kb' =>
        simp only [hSt, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩
        have hCiLt : ci < kbufs.length := (List.getElem?_eq_some_iff.mp hKb).1
        have hMLt : ci < m.length := hMatch.1 ▸ hCiLt; have hOLt : ci < origs.length := hMatch.2.1.symm ▸ hMLt
        have hCAt : m[ci]? = some (m[ci]'hMLt) := List.getElem?_eq_getElem hMLt
        have hOAt : origs[ci]? = some (origs[ci]'hOLt) := List.getElem?_eq_getElem hOLt
        obtain ⟨c', hWr, hCM'⟩ := kBufStore_sound (hMatch.2.2 ci kb _ _ hKb hOAt hCAt) hSt
        have hKbFull : kb.full = true := by
          unfold kBufStore at hSt; split at hSt; swap; · cases hSt
          rename_i hc; exact (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hc).1).1
        dsimp only [evalPromotedOps]; rw [show (envGet (senv.map (KSymVal.evalVal env)) addrVar).as64 = env.bases ci + BitVec.ofNat 64 off by rw [← kEnvGet_eval, ha]; rfl, ← kEnvGet_eval]
        refine BufFuncMReaches.store_at hCAt hWr ?_; rw [bufMem_replaceAt_singleton hMLt]
        have hM1 : FlatKBufsMatch env origs (kbufs.set ci kb') (m.set ci c') := ⟨by simp [hMatch.1], by simp [hMatch.2.1], fun j kbj origj cj hkj hoj hcj => by
          by_cases hcj' : ci = j
          · subst hcj'; rw [List.getElem?_set_self hCiLt, Option.some.injEq] at hkj; subst hkj
            rw [List.getElem?_set_self hMLt, Option.some.injEq] at hcj; subst hcj; rw [hOAt, Option.some.injEq] at hoj; subst hoj; exact hCM'
          · rw [List.getElem?_set_ne hcj'] at hkj hcj; exact hMatch.2.2 j kbj origj cj hkj hoj hcj⟩
        refine ih hStep hM1 fun m' hM' hRo' => hCont m' hM' fun j hj => ?_
        have hNe : ci ≠ j := fun hEq => by subst hEq; simp [hKb, hKbFull] at hj
        exact (hRo' j (by rwa [List.getElem?_set_ne hNe])).trans (List.getElem?_set_ne hNe)
      | _ => simp [ha] at h1
    | _ => simp [stepKOp] at h1

private theorem arm64WpFuncM_of_stepKOps
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {env : KEnv} {origs : List (List (BitVec 8))}
    {symMap : SymId → Option KSymVal} {allocaMap : AllocaId → Option KSymVal}
    {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List KSymVal} {kbufs kbufs' : List FlatKBuf}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {m : BufMem} {F : SepProp}
    (hBase0 : (env.bases 0).toNat % 16 = 0)
    (hSym : ∀ s sv, symMap s = some sv → sv.evalVal env = .int .w64 (envCtx.symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.evalVal env = .int .w64 (ab slot))
    (hStep : stepKOps symMap allocaMap ops senv kbufs = some (senv', kbufs'))
    (hMatch : FlatKBufsMatch env origs kbufs m)
    (hCont : ∀ m', FlatKBufsMatch env origs kbufs' m' →
      (∀ j : Nat, kbufs[j]?.map FlatKBuf.full = some false → m'[j]? = m[j]?) →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (senv'.map (KSymVal.evalVal env)) regs k)) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest)
          (senv.map (KSymVal.evalVal env)) regs k) := by
  rw [evalPromotedOps_append_bind]
  have hReach : BufFuncMReaches m
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ [])
        (senv.map (KSymVal.evalVal env)) regs (fun e r => .ret (e, r)))
      (fun p m' => p = (senv'.map (KSymVal.evalVal env), regs) ∧
        FlatKBufsMatch env origs kbufs' m' ∧
        (∀ j, kbufs[j]?.map FlatKBuf.full = some false → m'[j]? = m[j]?))
      arm64BufRawSem :=
    bufFuncMReaches_of_stepKOps hBase0 hSym hAlloca hStep hMatch
      fun m' hM' hRo' => BufFuncMReaches.ret ⟨rfl, hM', hRo'⟩
  rw [List.append_nil] at hReach
  unfold arm64WpFuncM
  rw [wpFuncM_bind arm64V4Arch envCtx cfg (fun o _ => onExit o)]
  refine wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o) hReach
    fun p m' ⟨hP, hM', hRo'⟩ => by rw [hP]; exact hCont m' hM' hRo'

private def stepKBrBlock (fn : V4Fn) (symMap : SymId → Option KSymVal) (allocaMap : AllocaId → Option KSymVal)
    (b : BlockId) (sargs : List KSymVal) (kbufs : List FlatKBuf) :
    Option (BlockId × List KSymVal × List FlatKBuf) :=
  (fn.blocks[b]?).bind fun blk =>
    (stepKOps symMap allocaMap blk.ops sargs.reverse kbufs).bind fun (senv', kbufs') =>
      match blk.term with
      | .br tgt argVars => some (tgt, argVars.map (kEnvGet senv'), kbufs')
      | _ => none

private def runKBrChain (fn : V4Fn) (symMap : SymId → Option KSymVal) (allocaMap : AllocaId → Option KSymVal) :
    Nat → BlockId → List KSymVal → List FlatKBuf → Option (BlockId × List KSymVal × List FlatKBuf)
  | 0, b, sargs, kbufs => some (b, sargs, kbufs)
  | n + 1, b, sargs, kbufs =>
    (stepKBrBlock fn symMap allocaMap b sargs kbufs).bind fun (b', sargs', kbufs') =>
      runKBrChain fn symMap allocaMap n b' sargs' kbufs'

private def stepKCondBrBlock (fn : V4Fn) (symMap : SymId → Option KSymVal) (allocaMap : AllocaId → Option KSymVal)
    (b : BlockId) (sargs : List KSymVal) (kbufs : List FlatKBuf) :
    Option (KBool × BlockId × List KSymVal × BlockId × List KSymVal × List FlatKBuf) :=
  (fn.blocks[b]?).bind fun blk =>
    (stepKOps symMap allocaMap blk.ops sargs.reverse kbufs).bind fun (senv', kbufs') =>
      match blk.term with
      | .condBr cVar tBid tArgs fBid fArgs =>
        match kEnvGet senv' cVar with
        | .kBool cb => some (cb, tBid, tArgs.map (kEnvGet senv'), fBid, fArgs.map (kEnvGet senv'), kbufs')
        | _ => none
      | _ => none

private theorem kBufStore_preserves_len_full {kb kb' : FlatKBuf} {w : MemW} {off : Nat} {sv : KSymVal}
    (h : kBufStore kb w off sv = some kb') : kb'.len = kb.len ∧ kb'.full = kb.full := by
  unfold kBufStore at h; split at h; swap; · cases h
  cases w with
  | w128 =>
    cases sv with
    | k128 _ =>
      simp only at h
      by_cases hSp : (match kb.splitW128From with | some lo => Nat.ble lo off | none => false) = true <;>
        simp only [hSp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h <;> (subst h; exact ⟨rfl, rfl⟩)
    | _ => simp at h
  | w64 =>
    cases hk : sv.toK64? with
    | none => simp [hk] at h
    | some _ => simp only [hk, Option.map_some, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | _ => cases h

private theorem stepKOps_preserves_len_full {symMap : SymId → Option KSymVal}
    {allocaMap : AllocaId → Option KSymVal} {ops : List Op}
    {se se' : List KSymVal} {kbs kbs' : List FlatKBuf}
    (h : stepKOps symMap allocaMap ops se kbs = some (se', kbs')) :
    kbs'.length = kbs.length ∧
    ∀ (i : Nat) (kb kb' : FlatKBuf), kbs[i]? = some kb → kbs'[i]? = some kb' → kb'.len = kb.len ∧ kb'.full = kb.full := by
  induction ops generalizing se kbs with
  | nil => cases h; exact ⟨rfl, fun _ _ _ h1 h2 => by rw [h1, Option.some.injEq] at h2; subst h2; exact ⟨rfl, rfl⟩⟩
  | cons op tl ih =>
    unfold stepKOps at h
    cases h1 : stepKOp symMap allocaMap op se kbs with | none => simp [h1] at h | some q =>
    rcases q with ⟨se1, kbs1⟩; simp only [h1, Option.bind_some] at h
    obtain ⟨hLen2, hPres2⟩ := ih h
    have hStep1 : kbs1.length = kbs.length ∧
        ∀ (i : Nat) (kb kb1 : FlatKBuf), kbs[i]? = some kb → kbs1[i]? = some kb1 → kb1.len = kb.len ∧ kb1.full = kb.full := by
      cases op with
      | pure p avs => unfold stepKOp at h1; cases h2 : stepKPure symMap allocaMap p (avs.map (kEnvGet se)) <;> simp [h2] at h1; rcases h1 with ⟨_, rfl⟩; exact ⟨rfl, fun _ _ _ a b => by rw [a, Option.some.injEq] at b; subst b; exact ⟨rfl, rfl⟩⟩
      | isaRaw id avs => unfold stepKOp at h1; cases h2 : stepKRaw id (avs.map (kEnvGet se)) <;> simp [h2] at h1; rcases h1 with ⟨_, rfl⟩; exact ⟨rfl, fun _ _ _ a b => by rw [a, Option.some.injEq] at b; subst b; exact ⟨rfl, rfl⟩⟩
      | load w av =>
        unfold stepKOp at h1; cases ha : kEnvGet se av <;> simp [ha] at h1; rename_i ci off
        cases hKb : kbs[ci]? <;> simp [hKb] at h1; rename_i kb0; cases hLd : kBufLoad kb0 w off <;> simp [hLd] at h1
        rcases h1 with ⟨_, rfl⟩; exact ⟨rfl, fun _ _ _ a b => by rw [a, Option.some.injEq] at b; subst b; exact ⟨rfl, rfl⟩⟩
      | store w av vv =>
        unfold stepKOp at h1; cases ha : kEnvGet se av <;> simp [ha] at h1; rename_i ci off
        cases hKb : kbs[ci]? <;> simp [hKb] at h1; rename_i kb0; cases hSt : kBufStore kb0 w off (kEnvGet se vv) <;> simp [hSt] at h1
        rename_i kb0'; rcases h1 with ⟨_, rfl⟩
        refine ⟨List.length_set, fun i kb kb1 hki hki1 => ?_⟩
        by_cases heq : ci = i
        · subst heq; rw [hKb, Option.some.injEq] at hki; subst hki
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hKb).1, Option.some.injEq] at hki1; subst hki1
          exact kBufStore_preserves_len_full hSt
        · rw [List.getElem?_set_ne heq] at hki1; rw [hki, Option.some.injEq] at hki1; subst hki1; exact ⟨rfl, rfl⟩
      | _ => simp [stepKOp] at h1
    refine ⟨hLen2.trans hStep1.1, fun i kb kb' hki hki' => ?_⟩
    have hiLt : i < kbs1.length := hStep1.1.symm ▸ (List.getElem?_eq_some_iff.mp hki).1
    have h1' := hStep1.2 i kb (kbs1[i]'hiLt) hki (List.getElem?_eq_getElem hiLt)
    have h2' := hPres2 i (kbs1[i]'hiLt) kb' (List.getElem?_eq_getElem hiLt) hki'
    exact ⟨h2'.1.trans h1'.1, h2'.2.trans h1'.2⟩

private theorem bufReaches_of_runKBrChain
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {env : KEnv} {origs : List (List (BitVec 8))}
    {symMap : SymId → Option KSymVal} {allocaMap : AllocaId → Option KSymVal} {rs : RegEnv}
    (hBase0 : (env.bases 0).toNat % 16 = 0)
    (hSym : ∀ s sv, symMap s = some sv → sv.evalVal env = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.evalVal env = .int .w64 (ab slot)) :
    ∀ (n : Nat) (b bEnd : BlockId) (sargs sargsEnd : List KSymVal) (kbufs kbufsEnd : List FlatKBuf) (m : BufMem),
      runKBrChain fn symMap allocaMap n b sargs kbufs = some (bEnd, sargsEnd, kbufsEnd) →
      FlatKBufsMatch env origs kbufs m →
      (∀ m', FlatKBufsMatch env origs kbufsEnd m' →
        (∀ j : Nat, kbufs[j]?.map FlatKBuf.full = some false → m'[j]? = m[j]?) →
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop bEnd
          (sargsEnd.map (KSymVal.evalVal env)) rs m' arm64BufRawSem) →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b
        (sargs.map (KSymVal.evalVal env)) rs m arm64BufRawSem
  | 0, _, _, _, _, _, _, m, hRun, hM, hCont => by cases hRun; exact hCont m hM (fun _ _ => rfl)
  | n + 1, b, bEnd, sargs, sargsEnd, kbufs, kbufsEnd, m, hRun, hM, hCont => by
    unfold runKBrChain stepKBrBlock at hRun
    cases hBlk : fn.blocks[b]? with | none => simp [hBlk] at hRun | some blk =>
    simp only [hBlk, Option.bind_some] at hRun
    cases hOps : stepKOps symMap allocaMap blk.ops sargs.reverse kbufs with | none => simp [hOps] at hRun | some p1 =>
    rcases p1 with ⟨senv1, kb1⟩; simp only [hOps, Option.bind_some] at hRun
    cases hTerm : blk.term with
    | br tgt argVars =>
      simp only [hTerm, Option.bind_some] at hRun
      refine BufReaches.step_blk_eq hBlk (promoteBlock_ops_empty Mem2RegPlan.empty b blk rfl rfl) ?_
      rw [← List.map_reverse, show blk.ops.map PromotedOp.orig = blk.ops.map PromotedOp.orig ++ [] from by simp]
      refine bufFuncMReaches_of_stepKOps hBase0 hSym hAlloca hOps hM fun m1 hM1 hRo1 => ?_
      dsimp only [evalPromotedOps]; rw [hTerm]; dsimp only [evalPromotedTerm]; rw [envGetList_map_kSymVal_evalVal]
      refine BufFuncMReaches.ret ?_; dsimp only
      obtain ⟨hL1, hP1⟩ := stepKOps_preserves_len_full hOps
      have hFullPres : ∀ j : Nat, kbufs[j]?.map FlatKBuf.full = some false → kb1[j]?.map FlatKBuf.full = some false := fun j hj => by
        cases hK : kbufs[j]? with | none => simp [hK] at hj | some kbj =>
        have hjLt : j < kb1.length := hL1.symm ▸ (List.getElem?_eq_some_iff.mp hK).1
        rw [List.getElem?_eq_getElem hjLt, Option.map_some, (hP1 j kbj (kb1[j]'hjLt) hK (List.getElem?_eq_getElem hjLt)).2]
        simpa [hK] using hj
      exact bufReaches_of_runKBrChain hBase0 hSym hAlloca n tgt bEnd _ sargsEnd kb1 kbufsEnd m1 hRun hM1
        fun m' hM' hRo' => hCont m' hM' fun j hj => (hRo' j (hFullPres j hj)).trans (hRo1 j hj)
    | _ => simp [hTerm] at hRun

private theorem bufReaches_of_stepKCondBr
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {env : KEnv} {origs : List (List (BitVec 8))}
    {symMap : SymId → Option KSymVal} {allocaMap : AllocaId → Option KSymVal} {rs : RegEnv}
    {b tBid fBid : BlockId} {cb : KBool} {sargs tArgs fArgs : List KSymVal}
    {kbufs kbufs' : List FlatKBuf} {m : BufMem}
    (hBase0 : (env.bases 0).toNat % 16 = 0)
    (hSym : ∀ s sv, symMap s = some sv → sv.evalVal env = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.evalVal env = .int .w64 (ab slot))
    (hStep : stepKCondBrBlock fn symMap allocaMap b sargs kbufs = some (cb, tBid, tArgs, fBid, fArgs, kbufs'))
    (hM : FlatKBufsMatch env origs kbufs m)
    (hCont : ∀ m', FlatKBufsMatch env origs kbufs' m' →
      (∀ j : Nat, kbufs[j]?.map FlatKBuf.full = some false → m'[j]? = m[j]?) →
      if cb.eval env then
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop tBid (tArgs.map (KSymVal.evalVal env)) rs m' arm64BufRawSem
      else
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop fBid (fArgs.map (KSymVal.evalVal env)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b (sargs.map (KSymVal.evalVal env)) rs m arm64BufRawSem := by
  unfold stepKCondBrBlock at hStep
  cases hBlk : fn.blocks[b]? with | none => simp [hBlk] at hStep | some blk =>
  simp only [hBlk, Option.bind_some] at hStep
  cases hOps : stepKOps symMap allocaMap blk.ops sargs.reverse kbufs with | none => simp [hOps] at hStep | some p1 =>
  rcases p1 with ⟨senv1, kb1⟩; simp only [hOps, Option.bind_some] at hStep
  cases hTerm : blk.term with
  | condBr cVar tB tA fB fA =>
    simp only [hTerm] at hStep
    cases hC : kEnvGet senv1 cVar with
    | kBool cb0 =>
      simp only [hC, Option.some.injEq, Prod.mk.injEq] at hStep
      rcases hStep with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      refine BufReaches.step_blk_eq hBlk (promoteBlock_ops_empty Mem2RegPlan.empty b blk rfl rfl) ?_
      rw [← List.map_reverse, show blk.ops.map PromotedOp.orig = blk.ops.map PromotedOp.orig ++ [] from by simp]
      refine bufFuncMReaches_of_stepKOps hBase0 hSym hAlloca hOps hM fun m1 hM1 hRo1 => ?_
      dsimp only [evalPromotedOps]; rw [hTerm]; dsimp only [evalPromotedTerm]
      rw [← kEnvGet_eval, hC, envGetList_map_kSymVal_evalVal, envGetList_map_kSymVal_evalVal]
      simp only [KSymVal.evalVal]
      have hC1 := hCont m1 hM1 hRo1
      by_cases hEv : cb0.eval env = true <;> simp only [hEv, Val.asBool, Bool.false_eq_true, ↓reduceIte] at hC1 ⊢ <;> exact BufFuncMReaches.ret hC1
    | _ => simp [hC] at hStep
  | _ => simp [hTerm] at hStep

/-! ### 4.2 Flat-Stack Helpers: Scratch-Area Preservation, Rate Extraction, & `KScript` -/

private def inScratchRange (off len : Nat) : Bool :=
  (Nat.ble 240 off && Nat.ble (off + len) 272) ||
  (Nat.ble 352 off && Nat.ble (off + len) 2480) ||
  (Nat.ble 2608 off && Nat.ble (off + len) 4784) ||
  (Nat.ble 24768 off && Nat.ble (off + len) 24800) ||
  (Nat.ble 26816 off && Nat.ble (off + len) 27488) ||
  (Nat.ble 28896 off && Nat.ble (off + len) 30912)

private def isScratchByte (i : Nat) : Prop :=
  (240 ≤ i ∧ i < 272) ∨ (352 ≤ i ∧ i < 2480) ∨ (2608 ≤ i ∧ i < 4784) ∨
  (24768 ≤ i ∧ i < 24800) ∨ (26816 ≤ i ∧ i < 27488) ∨ (28896 ≤ i ∧ i < 30912)

private theorem not_isScratchByte_outside {off len i : Nat}
    (hIn : inScratchRange off len = true) (hNot : ¬ isScratchByte i) :
    i < off ∨ off + len ≤ i := by
  unfold inScratchRange at hIn
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hIn
  unfold isScratchByte at hNot
  rcases hIn with ((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩ <;> omega

private theorem flatKBuf_preserves_nonScratch {env : KEnv} {origBs bs : List (BitVec 8)}
    {kb : FlatKBuf} (hM : kb.Matches env 0 origBs (.init (env.bases 0) (env.dq 0) bs))
    (hClob : kb.clob.all (fun p => inScratchRange p.1 p.2) = true) :
    ∀ i, ¬ isScratchByte i → bs[i]? = origBs[i]? := by
  rcases hM with ⟨bs', hEq, _, _, _, _, _, _, hOrig⟩
  injection hEq with _ _ hBs; subst hBs
  intro i hNot
  exact hOrig i fun p hp => not_isScratchByte_outside (List.all_eq_true.mp hClob p hp) hNot

private def checkKBufBlock (kb : FlatKBuf) (stateOf : Nat → Nat × Nat) (maxVar baseOff sIdx : Nat) : Bool :=
  (List.range 21).all fun k =>
    match lookupNat kb.cache8 (baseOff + 8 * k) with
    | some e =>
      let okIdx : Bool := match e with
        | .trunc128 (.zip1 (.var a) (.var b)) | .shr64Trunc128 (.zip1 (.var a) (.var b))
        | .trunc128 (.zip2 (.var a) (.var b)) | .shr64Trunc128 (.zip2 (.var a) (.var b)) =>
          a < maxVar && b < maxVar
        | .trunc128 (.var a) | .shr64Trunc128 (.var a) | .trunc128 (.zextHi (.var a)) | .laneHi128 (.var a) =>
          a < maxVar
        | _ => false
      okIdx && e.laneTarget stateOf == some (sIdx, k)
    | none => false

private theorem slice168_of_checkKBufBlock
    {env : KEnv} {origBs bs : List (BitVec 8)} {kb : FlatKBuf}
    {st : Nat → KeccakState} {stateOf : Nat → Nat × Nat} {maxVar baseOff sIdx : Nat}
    (hM : kb.Matches env 0 origBs (.init (env.bases 0) (env.dq 0) bs))
    (hf : ∀ i < maxVar, env.v128 i = dualLane (st (2 * (stateOf i).1)) (st (2 * (stateOf i).1 + 1)) (stateOf i).2)
    (hChk : checkKBufBlock kb stateOf maxVar baseOff sIdx = true) :
    (bs.drop baseOff).take 168 = keccakExtractRate 21 (st sIdx) := by
  rcases hM with ⟨bs', hEq, _, hLen, _, _, hC8, _, _⟩
  injection hEq with _ _ hBs; subst hBs
  have hWord : ∀ k < 21, (bs.drop (baseOff + 8 * k)).take 8 = leBytes64 ((st sIdx).getD k 0#64) := by
    intro k hk
    have hAll := List.all_eq_true.mp hChk k (List.mem_range.mpr hk)
    cases hLk : lookupNat kb.cache8 (baseOff + 8 * k) with
    | none => simp [hLk] at hAll
    | some e =>
      simp only [hLk, Bool.and_eq_true, beq_iff_eq] at hAll
      rw [(hC8 (baseOff + 8 * k) e hLk).2, k64_laneTarget_eval_bounded hf hAll.1 hAll.2]
  have hEnd : baseOff + 168 ≤ bs.length := by
    have h20 := List.all_eq_true.mp hChk 20 (List.mem_range.mpr (by decide))
    cases hLk : lookupNat kb.cache8 (baseOff + 8 * 20) with
    | none => simp [hLk] at h20
    | some e => have := (hC8 _ e hLk).1; omega
  have hRec : ∀ m ≤ 21, (bs.drop baseOff).take (8 * m) =
      ((List.range m).map fun k => leBytes64 ((st sIdx).getD k 0#64)).flatten := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [show 8 * (m + 1) = 8 * m + 8 by omega, ← slice_append_eq (by omega),
        ih (by omega), hWord m (by omega), List.range_succ, List.map_append, List.flatten_append]
      simp
  have hUnpack : ∀ w : BitVec 64, CryptoGames.SHA3.unpackLane64 w = leBytes64 w := by
    intro w; simp only [CryptoGames.SHA3.unpackLane64, leBytes64, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_solve
  simpa [keccakExtractRate, hUnpack] using hRec 21 (le_refl 21)

private def updateKBufAfterKeccak (kb : FlatKBuf) (kcfg : KeccakLoopCfg) (outOff : Nat) : FlatKBuf :=
  let slotOffs := kcfg.slots.map Prod.fst
  let c16 := kb.cache16.filter (fun p => slotOffs.all (fun o => disjointRange p.1 16 o 16))
  let c8 := kb.cache8.filter (fun p => slotOffs.all (fun o => disjointRange p.1 8 o 16))
  let outEntries := kcfg.outSlots.filterMap fun (o, ok) => ok.map fun k => (o.toNat, K128.var (outOff + k))
  let newClob := slotOffs.map (fun o => (o, 16)) ++ kb.clob
  { kb with cache16 := outEntries ++ c16, cache8 := c8, clob := newClob }

private def kPassRowSyms : List KSymVal :=
  [ .ptr 0 2608, .k64 (.var 0), .ptr 0 26816, .ptr 0 26827,
    .ptr 0 27080, .ptr 0 33056, .ptr 0 24768,
    .k64 (.const 256#64), .k64 (.const 544#64) ]

private def kParamsK (passSyms : List KSymVal) (laneOff : Nat) (kcfg : KeccakLoopCfg) : List KSymVal :=
  kcfg.params.map fun
    | .rcOff => .k64 (.const 0#64)
    | .rcBase => .ptr 1 0
    | .lane k => .k128 (.var (laneOff + k))
    | .pass idx => passSyms.getD idx (.k64 (.const 0#64))
    | .abOff off => .ptr 0 off.toNat

private def kExitK (passSyms : List KSymVal) (laneOff : Nat) (kcfg : KeccakLoopCfg) : List KSymVal :=
  kcfg.exitArgs.map fun
    | .rcBase => .ptr 1 0
    | .lane k => .k128 (.var (laneOff + k))
    | .pass idx => passSyms.getD idx (.k64 (.const 0#64))
    | .abOff off => .ptr 0 off.toNat

private def kCfgLanesLt25 (kcfg : KeccakLoopCfg) : Bool :=
  kcfg.params.all (fun | .lane k => decide (k < 25) | _ => true) &&
  kcfg.exitArgs.all (fun | .lane k => decide (k < 25) | _ => true) &&
  kcfg.inSlots.all (fun p => match p.2 with | some k => decide (k < 25) | none => true) &&
  kcfg.outSlots.all (fun p => match p.2 with | some k => decide (k < 25) | none => true)

private theorem kParamsK_eval {env : KEnv} {passSyms : List KSymVal} {laneOff : Nat}
    {kcfg : KeccakLoopCfg} {s0 s1 : KeccakState}
    (hLt : kcfg.params.all (fun | .lane k => decide (k < 25) | _ => true) = true)
    (hLanes : ∀ k < 25, env.v128 (laneOff + k) = dualLane s0 s1 k) :
    (kParamsK passSyms laneOff kcfg).map (KSymVal.evalVal env) =
      evalLoopParams (env.bases 0) s0 s1 (env.bases 1) 0#64 (passSyms.map (KSymVal.evalVal env)) kcfg.params := by
  unfold kParamsK
  generalize kcfg.params = ps at hLt ⊢
  induction ps with
  | nil => rfl
  | cons p tl ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hLt
    simp only [List.map_cons, ih hLt.2]
    cases p with
    | rcOff => rfl
    | rcBase => simp [KSymVal.evalVal, evalLoopParams]
    | lane k => simp only [decide_eq_true_eq] at hLt; simp [KSymVal.evalVal, K128.eval, evalLoopParams, hLanes k hLt.1]
    | pass idx =>
      simp only [evalLoopParams]; congr 1; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases passSyms[idx]? <;> rfl
    | abOff off => simp [KSymVal.evalVal, evalLoopParams]

private theorem kExitK_eval {env : KEnv} {passSyms : List KSymVal} {laneOff : Nat}
    {kcfg : KeccakLoopCfg} {s0 s1 : KeccakState}
    (hLt : kcfg.exitArgs.all (fun | .lane k => decide (k < 25) | _ => true) = true)
    (hLanes : ∀ k < 25, env.v128 (laneOff + k) = dualLane s0 s1 k) :
    (kExitK passSyms laneOff kcfg).map (KSymVal.evalVal env) =
      evalLoopExitArgs (env.bases 0) s0 s1 (env.bases 1) (passSyms.map (KSymVal.evalVal env)) kcfg.exitArgs := by
  unfold kExitK
  generalize kcfg.exitArgs = es at hLt ⊢
  induction es with
  | nil => rfl
  | cons p tl ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hLt
    simp only [List.map_cons, ih hLt.2]
    cases p with
    | rcBase => simp [KSymVal.evalVal, evalLoopExitArgs]
    | lane k => simp only [decide_eq_true_eq] at hLt; simp [KSymVal.evalVal, K128.eval, evalLoopExitArgs, hLanes k hLt.1]
    | pass idx =>
      simp only [evalLoopExitArgs]; congr 1; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases passSyms[idx]? <;> rfl
    | abOff off => simp [KSymVal.evalVal, evalLoopExitArgs]

private theorem lookupNat_append_of_nodup_or_left {α : Type} (xs ys : List (Nat × α)) (k : Nat) :
    lookupNat (xs ++ ys) k = match lookupNat xs k with | some v => some v | none => lookupNat ys k := by
  induction xs with
  | nil => rfl
  | cons p tl ih =>
    simp only [List.cons_append, lookupNat]
    cases Nat.beq p.1 k <;> simp [ih]

private theorem flatKBuf_matches_after_keccak24
    {env : KEnv} {origBs stack stack' : List (BitVec 8)} {kb : FlatKBuf}
    {kcfg : KeccakLoopCfg} {outOff : Nat} {s0' s1' : KeccakState}
    (hM : kb.Matches env 0 origBs (.init (env.bases 0) (env.dq 0) stack))
    (hLen : kb.len = 32992) (hLen' : stack'.length = 32992)
    (hOutBnd : ∀ p ∈ kcfg.outSlots, p.1.toNat + 16 ≤ 32992)
    (hOutSlots : ∀ p ∈ kcfg.outSlots, ∀ k, p.2 = some k →
      (stack'.drop p.1.toNat).take 16 = leBytes128 (dualLane s0' s1' k))
    (hOutLt : kcfg.outSlots.all (fun p => match p.2 with | some k => decide (k < 25) | none => true) = true)
    (hLanes : ∀ k < 25, env.v128 (outOff + k) = dualLane s0' s1' k)
    (hPres : ∀ i, (∀ o ∈ kcfg.slots.map Prod.fst, i < o ∨ o + 16 ≤ i) → stack'[i]? = stack[i]?) :
    (updateKBufAfterKeccak kb kcfg outOff).Matches env 0 origBs (.init (env.bases 0) (env.dq 0) stack') := by
  rcases hM with ⟨bs0, hEq, hFullDq, hL0, hBnd, hC16, hC8, hCh, hOrig⟩
  injection hEq with _ _ hBs0; subst hBs0
  refine ⟨stack', rfl, hFullDq, by dsimp only [updateKBufAfterKeccak]; omega, hBnd, ?_, ?_, ?_, ?_⟩
  · intro off e hLk
    unfold updateKBufAfterKeccak at hLk; dsimp only at hLk
    rw [lookupNat_append_of_nodup_or_left] at hLk
    cases hL : lookupNat (kcfg.outSlots.filterMap fun (o, ok) => ok.map fun k => (o.toNat, K128.var (outOff + k))) off with
    | some v =>
      simp only [hL, Option.some.injEq] at hLk; subst hLk
      have hMem := List.mem_filterMap.mp (lookupNat_mem hL)
      rcases hMem with ⟨⟨o, ok⟩, hIn, hMap⟩
      cases ok with
      | none => simp at hMap
      | some k =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hMap
        rcases hMap with ⟨hO, rfl⟩; subst hO
        have hkLt : k < 25 := by
          have := List.all_eq_true.mp hOutLt (o, some k) hIn; simpa using this
        refine ⟨by dsimp only [updateKBufAfterKeccak]; have := hOutBnd _ hIn; dsimp only at this; omega, ?_⟩
        rw [hOutSlots _ hIn k rfl, K128.eval, hLanes k hkLt]
    | none =>
      simp only [hL] at hLk
      have hMem := List.mem_filter.mp (lookupNat_mem hLk)
      have hOld := lookupNat_filter_back (f := fun x => (kcfg.slots.map Prod.fst).all (fun o => disjointRange x 16 o 16)) hLk hMem.2
      refine ⟨(hC16 off e hOld).1, ?_⟩
      rw [← (hC16 off e hOld).2]
      refine list_slice_eq_of_getElem? fun j hj1 hj2 => hPres j fun o ho => ?_
      have hd := (disjointRange_iff _ _ _ _).mp (List.all_eq_true.mp hMem.2 o ho); omega
  · intro off e hLk
    unfold updateKBufAfterKeccak at hLk; dsimp only at hLk
    have hMem := List.mem_filter.mp (lookupNat_mem hLk)
    have hOld := lookupNat_filter_back (f := fun x => (kcfg.slots.map Prod.fst).all (fun o => disjointRange x 8 o 16)) hLk hMem.2
    refine ⟨(hC8 off e hOld).1, ?_⟩
    rw [← (hC8 off e hOld).2]
    refine list_slice_eq_of_getElem? fun j hj1 hj2 => hPres j fun o ho => ?_
    have hd := (disjointRange_iff _ _ _ _).mp (List.all_eq_true.mp hMem.2 o ho); omega
  · intro cBase cLen cId hChunk k hk1 hk2 hD
    unfold updateKBufAfterKeccak at hD; dsimp only at hD
    unfold allDisjoint at hD; simp only [List.all_append, Bool.and_eq_true] at hD
    rw [← hCh cBase cLen cId hChunk k hk1 hk2 hD.2]
    refine list_slice_eq_of_getElem? fun j hj1 hj2 => hPres j fun o ho => ?_
    have hD1 := List.all_eq_true.mp hD.1 (o, 16) (List.mem_map.mpr ⟨o, ho, rfl⟩)
    have hd := (disjointRange_iff _ _ _ _).mp hD1; omega
  · intro i hi
    have hPresI : stack'[i]? = stack[i]? := hPres i fun o ho =>
      hi (o, 16) (List.mem_append_left _ (List.mem_map.mpr ⟨o, ho, rfl⟩))
    exact hPresI.trans (hOrig i fun p hp => hi p (List.mem_append_right _ hp))

private def kencSymMap : SymId → Option KSymVal
  | 7 => some (.ptr 1 0)
  | _ => none

private def kencAllocaMap : AllocaId → Option KSymVal
  | 0 => some (.ptr 0 0)
  | _ => none

private theorem kencSymMap_ok {env : KEnv} {symAddr : SymId → BitVec 64}
    (h1 : env.bases 1 = symAddr 7) :
    ∀ s sv, kencSymMap s = some sv → sv.evalVal env = .int .w64 (symAddr s) := by
  intro s sv h; match s with
  | 7 => simp only [kencSymMap, Option.some.injEq] at h; subst h; simp [KSymVal.evalVal, h1]
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 8 => simp [kencSymMap] at h

private theorem kencAllocaMap_ok {env : KEnv} {ab : AllocaId → BitVec 64}
    (h0 : env.bases 0 = ab 0) :
    ∀ slot sv, kencAllocaMap slot = some sv → sv.evalVal env = .int .w64 (ab slot) := by
  intro slot sv h; cases slot with
  | zero => simp only [kencAllocaMap, Option.some.injEq] at h; subst h; simp [KSymVal.evalVal, h0]
  | succ _ => simp [kencAllocaMap] at h

private theorem bufReaches_keccak_flat
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    {env : KEnv} {origStk : List (BitVec 8)} {kb0 kb1 : FlatKBuf}
    {bid exitBid : BlockId} {fuel inOff outOff : Nat} {kcfg : KeccakLoopCfg}
    {s0 s1 : KeccakState} {passSyms : List KSymVal} {rs : RegEnv} {m : BufMem}
    (hB0 : env.bases 0 = ab 0) (hB1 : env.bases 1 = symAddr 7)
    (hChk : checkKeccak24Flat mlkemV5KyberEnc_l1 bid exitBid 32992 kcfg fuel = true)
    (hLt : kCfgLanesLt25 kcfg = true)
    (hInLanes : ∀ k < 25, env.v128 (inOff + k) = dualLane s0 s1 k)
    (hOutLanes : ∀ k < 25, env.v128 (outOff + k) = dualLane (keccakF1600 s0) (keccakF1600 s1) k)
    (hKb0Len : kb0.len = 32992) (hKb0Full : kb0.full = true) (_hKb1Full : kb1.full = false)
    (hRcAt : m[1]? = some (.init (symAddr 7) .discarded keccakRcAtom.bytes))
    (hM : FlatKBufsMatch env [origStk, keccakRcAtom.bytes] [kb0, kb1] m)
    (hInSlots : kcfg.inSlots.all (fun p => match p.2 with
      | some k => lookupNat kb0.cache16 p.1.toNat == some (.var (inOff + k))
      | none => true) = true)
    (hCont : ∀ m',
      FlatKBufsMatch env [origStk, keccakRcAtom.bytes] [updateKBufAfterKeccak kb0 kcfg outOff, kb1] m' →
      m'[1]? = some (.init (symAddr 7) .discarded keccakRcAtom.bytes) →
      BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop exitBid
        ((kExitK passSyms outOff kcfg).map (KSymVal.evalVal env)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop bid
      ((kParamsK passSyms inOff kcfg).map (KSymVal.evalVal env)) rs m arm64BufRawSem := by
  have hLt' := hLt; unfold kCfgLanesLt25 at hLt'
  simp only [Bool.and_eq_true] at hLt'
  rcases hLt' with ⟨⟨⟨hLtP, hLtE⟩, hLtIn⟩, hLtOut⟩
  have hMLen : m.length = 2 := by simpa using hM.1.symm
  let c0 : BufCell := m[0]'(by omega)
  have hC0At : m[0]? = some c0 := List.getElem?_eq_getElem (by omega)
  have hM0 : kb0.Matches env 0 origStk c0 := hM.2.2 0 kb0 origStk c0 rfl rfl hC0At
  rcases hM0 with ⟨stk, hC0Eq, hFull0, hStkLen, _, hC16, _, _, _⟩
  have hDq0 : env.dq 0 = .full := hFull0 hKb0Full
  have hC0Init : c0 = .init (ab 0) .full stk := by rw [hC0Eq, hB0, hDq0]
  rw [hC0Init] at hC0At
  have hM0' : kb0.Matches env 0 origStk (.init (env.bases 0) (env.dq 0) stk) := by
    rw [← hC0Eq]; exact hM.2.2 0 kb0 origStk c0 rfl rfl (by rw [hC0Init]; exact hC0At)
  have hOutBnd : ∀ p ∈ kcfg.outSlots, p.1.toNat + 16 ≤ 32992 := by
    unfold checkKeccak24Flat KeccakLoopCfg.flatValid at hChk
    simp only [Bool.and_eq_true] at hChk
    have hDisj : KeccakLoopCfg.slotsDisjointIn 32992 (kcfg.slots.map Prod.fst) = true := hChk.1.2
    have hAll : ∀ l : List Nat, KeccakLoopCfg.slotsDisjointIn 32992 l = true → ∀ o ∈ l, o + 16 ≤ 32992 := by
      intro l; induction l with
      | nil => intro _ _ h; cases h
      | cons hd tl ih =>
        intro h o ho
        simp only [KeccakLoopCfg.slotsDisjointIn, Bool.and_eq_true, Nat.ble_eq] at h
        rcases List.mem_cons.mp ho with rfl | hMem
        · exact h.1.1
        · exact ih h.2 o hMem
    intro p hp
    simp only [KeccakLoopCfg.outSlots, List.mem_map] at hp
    rcases hp with ⟨⟨o, _, outL⟩, hMem, rfl⟩
    have ho := hAll _ hDisj o (List.mem_map.mpr ⟨(o, _, outL), hMem, rfl⟩)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega)]; exact ho
  rw [kParamsK_eval hLtP hInLanes, hB0, hB1]
  refine bufReaches_keccak24_of_check kcfg hChk (by decide : (0 : Nat) ≠ 1) (by decide)
    (by omega) (fun p hp k hpk => ?_) hC0At hRcAt fun stk' hStkLen' hOutSlots hPres => ?_
  · have hAll := List.all_eq_true.mp hInSlots p hp
    simp only [hpk, beq_iff_eq] at hAll
    have hkLt : k < 25 := by have := List.all_eq_true.mp hLtIn p hp; simpa [hpk] using this
    rw [(hC16 p.1.toNat (.var (inOff + k)) hAll).2, K128.eval, hInLanes k hkLt]
  · rw [← hB0, ← hB1, ← kExitK_eval hLtE hOutLanes]
    refine hCont (m.set 0 (.init (env.bases 0) .full stk')) ?_ (by rw [List.getElem?_set_ne (by decide)]; exact hRcAt)
    refine ⟨by simp [hMLen], by simp [hMLen], ?_⟩
    intro i kbi origi ci hki hoi hci
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hki hoi; subst hki; subst hoi
      rw [List.getElem?_set_self (by omega), Option.some.injEq] at hci; subst hci
      rw [← hDq0]
      exact flatKBuf_matches_after_keccak24 hM0' hKb0Len hStkLen' hOutBnd hOutSlots hLtOut hOutLanes hPres
    | succ j =>
      simp only [List.getElem?_cons_succ] at hki hoi
      rw [List.getElem?_set_ne (by omega)] at hci
      exact hM.2.2 (j + 1) kbi origi ci (by simpa using hki) (by simpa using hoi) hci

private inductive KScriptStep where
  | brChain (n : Nat)
  | keccak (bid exitBid : BlockId) (kcfg : KeccakLoopCfg) (inOff outOff : Nat)

private def rcFlatKBuf : FlatKBuf := { len := 192, full := false }

private def runKScriptStep (passSyms : List KSymVal) (step : KScriptStep) (b : BlockId)
    (sargs : List KSymVal) (kb0 : FlatKBuf) : Option (BlockId × List KSymVal × FlatKBuf) :=
  match step with
  | .brChain n =>
    (runKBrChain mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap n b sargs [kb0, rcFlatKBuf]).bind
      fun (b', sargs', kbs') =>
        match kbs' with
        | [kb0', kb1'] => if kb1' == rcFlatKBuf then some (b', sargs', kb0') else none
        | _ => none
  | .keccak bid exitBid kcfg inOff outOff =>
    if b == bid && sargs == kParamsK passSyms inOff kcfg && kCfgLanesLt25 kcfg &&
       kb0.len == 32992 && kb0.full &&
       kcfg.inSlots.all (fun p => match p.2 with
         | some k => lookupNat kb0.cache16 p.1.toNat == some (.var (inOff + k)) | none => true) then
      some (exitBid, kExitK passSyms outOff kcfg, updateKBufAfterKeccak kb0 kcfg outOff)
    else none

private def runKScript (passSyms : List KSymVal) :
    List KScriptStep → BlockId → List KSymVal → FlatKBuf → Option (BlockId × List KSymVal × FlatKBuf)
  | [], b, sargs, kb0 => some (b, sargs, kb0)
  | step :: rest, b, sargs, kb0 =>
    (runKScriptStep passSyms step b sargs kb0).bind fun (b', sargs', kb0') =>
      runKScript passSyms rest b' sargs' kb0'

private theorem bufReaches_of_runKScript
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    {env : KEnv} {origStk : List (BitVec 8)} {passSyms : List KSymVal} {rs : RegEnv}
    (hB0 : env.bases 0 = ab 0) (hB1 : env.bases 1 = symAddr 7)
    (hAlign : (ab 0).toNat % 16 = 0) :
    ∀ (steps : List KScriptStep) (b bEnd : BlockId) (sargs sargsEnd : List KSymVal)
      (kb0 kb0End : FlatKBuf) (m : BufMem),
      (∀ bid exitBid kcfg inOff outOff,
        KScriptStep.keccak bid exitBid kcfg inOff outOff ∈ steps →
        ∃ fuel s0 s1, checkKeccak24Flat mlkemV5KyberEnc_l1 bid exitBid 32992 kcfg fuel = true ∧
          (∀ k < 25, env.v128 (inOff + k) = dualLane s0 s1 k) ∧
          (∀ k < 25, env.v128 (outOff + k) = dualLane (keccakF1600 s0) (keccakF1600 s1) k)) →
      m[1]? = some (.init (symAddr 7) .discarded keccakRcAtom.bytes) →
      FlatKBufsMatch env [origStk, keccakRcAtom.bytes] [kb0, rcFlatKBuf] m →
      runKScript passSyms steps b sargs kb0 = some (bEnd, sargsEnd, kb0End) →
      (∀ m', FlatKBufsMatch env [origStk, keccakRcAtom.bytes] [kb0End, rcFlatKBuf] m' →
        m'[1]? = some (.init (symAddr 7) .discarded keccakRcAtom.bytes) →
        BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop bEnd
          (sargsEnd.map (KSymVal.evalVal env)) rs m' arm64BufRawSem) →
      BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop b
        (sargs.map (KSymVal.evalVal env)) rs m arm64BufRawSem
  | [], _, _, _, _, _, _, m, _, hRc, hM, hRun, hCont => by cases hRun; exact hCont m hM hRc
  | step :: rest, b, bEnd, sargs, sargsEnd, kb0, kb0End, m, hKAll, hRc, hM, hRun, hCont => by
    unfold runKScript at hRun
    cases hS : runKScriptStep passSyms step b sargs kb0 with | none => simp [hS] at hRun | some p1 =>
    rcases p1 with ⟨b1, sargs1, kb1⟩; simp only [hS, Option.bind_some] at hRun
    have hKRest := fun bid exitBid kcfg inOff outOff hMem => hKAll bid exitBid kcfg inOff outOff (List.Mem.tail _ hMem)
    cases step with
    | brChain n =>
      unfold runKScriptStep at hS
      cases hR : runKBrChain mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap n b sargs [kb0, rcFlatKBuf] with | none => simp [hR] at hS | some q =>
      rcases q with ⟨bq, sq, kbq⟩; simp only [hR, Option.bind_some] at hS
      cases kbq with | nil => simp at hS | cons a r1 =>
      cases r1 with | nil => simp at hS | cons c r2 =>
      cases r2 with | cons _ _ => simp at hS | nil =>
      simp only at hS; split at hS; swap; · cases hS
      rename_i hEqRc; have := eq_of_beq hEqRc; subst this
      simp only [Option.some.injEq, Prod.mk.injEq] at hS; rcases hS with ⟨rfl, rfl, rfl⟩
      refine bufReaches_of_runKBrChain (by rwa [hB0]) (kencSymMap_ok hB1) (kencAllocaMap_ok hB0)
        n b bq sargs sq [kb0, rcFlatKBuf] [a, rcFlatKBuf] m hR hM fun m1 hM1 hRo1 =>
        bufReaches_of_runKScript hB0 hB1 hAlign rest bq bEnd sq sargsEnd a kb0End m1 hKRest ((hRo1 1 rfl).trans hRc) hM1 hRun hCont
    | keccak bid exitBid kcfg inOff outOff =>
      unfold runKScriptStep at hS; dsimp only at hS; split at hS; swap; · simp at hS
      rename_i hc; simp only [Option.some.injEq, Prod.mk.injEq] at hS; rcases hS with ⟨rfl, rfl, rfl⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨⟨⟨⟨⟨rfl, rfl⟩, hLt⟩, hLen⟩, hFull⟩, hIn⟩
      obtain ⟨fuel, s0, s1, hChk, hInL, hOutL⟩ := hKAll b exitBid kcfg inOff outOff (List.mem_cons_self ..)
      exact bufReaches_keccak_flat hB0 hB1 hChk hLt hInL hOutL hLen hFull rfl hRc hM hIn
        fun m1 hM1 hRc1 => bufReaches_of_runKScript hB0 hB1 hAlign rest exitBid bEnd _ sargsEnd _ kb0End m1 hKRest hRc1 hM1 hRun hCont

/-! ### 4.3 Fast 8-wide `KChunkEnv` + `NatTrie` `FlatKBufFast` Mirror -/

private structure KChunk8 (α : Type) where
  a0 : α
  a1 : α
  a2 : α
  a3 : α
  a4 : α
  a5 : α
  a6 : α
  a7 : α

private def KChunk8.get {α : Type} (c : KChunk8 α) (k : Nat) : α :=
  match k with
  | 0 => c.a0 | 1 => c.a1 | 2 => c.a2 | 3 => c.a3
  | 4 => c.a4 | 5 => c.a5 | 6 => c.a6 | _ => c.a7

private def kChunksToList {α : Type} : List (KChunk8 α) → List α
  | [] => []
  | c :: rest => c.a0 :: c.a1 :: c.a2 :: c.a3 :: c.a4 :: c.a5 :: c.a6 :: c.a7 :: kChunksToList rest

private def kChunksGetD {α : Type} (dflt : α) : List (KChunk8 α) → Nat → Nat → α
  | [], _, _ => dflt
  | c :: _, 0, m => c.get m
  | _ :: rest, q + 1, m => kChunksGetD dflt rest q m

private theorem kChunksGetD_eq {α : Type} (dflt : α) :
    ∀ (cs : List (KChunk8 α)) (j : Nat),
      kChunksGetD dflt cs (Nat.div j 8) (Nat.mod j 8) = (kChunksToList cs).getD j dflt
  | [], j => by simp [kChunksGetD, kChunksToList]
  | c :: rest, j => by
      rcases j with _ | _ | _ | _ | _ | _ | _ | _ | k
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · have hDiv : Nat.div (k + 8) 8 = Nat.div k 8 + 1 := by change (k + 8) / 8 = k / 8 + 1; omega
        have hMod : Nat.mod (k + 8) 8 = Nat.mod k 8 := by change (k + 8) % 8 = k % 8; omega
        rw [hDiv, hMod]; exact kChunksGetD_eq dflt rest k

private inductive KChunkEnv (α : Type) where
  | c0 (r : List (KChunk8 α))
  | c1 (a0 : α) (r : List (KChunk8 α))
  | c2 (a0 a1 : α) (r : List (KChunk8 α))
  | c3 (a0 a1 a2 : α) (r : List (KChunk8 α))
  | c4 (a0 a1 a2 a3 : α) (r : List (KChunk8 α))
  | c5 (a0 a1 a2 a3 a4 : α) (r : List (KChunk8 α))
  | c6 (a0 a1 a2 a3 a4 a5 : α) (r : List (KChunk8 α))
  | c7 (a0 a1 a2 a3 a4 a5 a6 : α) (r : List (KChunk8 α))

private def KChunkEnv.push {α : Type} (e : KChunkEnv α) (v : α) : KChunkEnv α :=
  match e with
  | .c0 r => .c1 v r
  | .c1 a0 r => .c2 v a0 r
  | .c2 a0 a1 r => .c3 v a0 a1 r
  | .c3 a0 a1 a2 r => .c4 v a0 a1 a2 r
  | .c4 a0 a1 a2 a3 r => .c5 v a0 a1 a2 a3 r
  | .c5 a0 a1 a2 a3 a4 r => .c6 v a0 a1 a2 a3 a4 r
  | .c6 a0 a1 a2 a3 a4 a5 r => .c7 v a0 a1 a2 a3 a4 a5 r
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => .c0 (⟨v, a0, a1, a2, a3, a4, a5, a6⟩ :: r)

private def KChunkEnv.pushList {α : Type} (e : KChunkEnv α) : List α → KChunkEnv α
  | [] => e
  | v :: vs => pushList (e.push v) vs

private def KChunkEnv.ofArgs {α : Type} (args : List α) : KChunkEnv α :=
  (KChunkEnv.c0 []).pushList args

private def KChunkEnv.getD {α : Type} (e : KChunkEnv α) (i : Nat) (dflt : α) : α :=
  match e with
  | .c0 r => kChunksGetD dflt r (Nat.div i 8) (Nat.mod i 8)
  | .c1 a0 r => match i with | 0 => a0 | j + 1 => kChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c2 a0 a1 r => match i with | 0 => a0 | 1 => a1 | j + 2 => kChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c3 a0 a1 a2 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | j + 3 => kChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c4 a0 a1 a2 a3 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | j + 4 => kChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c5 a0 a1 a2 a3 a4 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | j + 5 => kChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c6 a0 a1 a2 a3 a4 a5 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | j + 6 => kChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | j + 7 => kChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)

private def KChunkEnv.toList {α : Type} : KChunkEnv α → List α
  | .c0 r => kChunksToList r
  | .c1 a0 r => a0 :: kChunksToList r
  | .c2 a0 a1 r => a0 :: a1 :: kChunksToList r
  | .c3 a0 a1 a2 r => a0 :: a1 :: a2 :: kChunksToList r
  | .c4 a0 a1 a2 a3 r => a0 :: a1 :: a2 :: a3 :: kChunksToList r
  | .c5 a0 a1 a2 a3 a4 r => a0 :: a1 :: a2 :: a3 :: a4 :: kChunksToList r
  | .c6 a0 a1 a2 a3 a4 a5 r => a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: kChunksToList r
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: kChunksToList r

private theorem KChunkEnv.toList_push {α : Type} (e : KChunkEnv α) (v : α) :
    (e.push v).toList = v :: e.toList := by cases e <;> rfl

private theorem KChunkEnv.toList_pushList {α : Type} :
    ∀ (e : KChunkEnv α) (vs : List α), (e.pushList vs).toList = vs.reverse ++ e.toList
  | _, [] => rfl
  | e, v :: vs => by simp [KChunkEnv.pushList, toList_pushList, toList_push]

private theorem KChunkEnv.toList_ofArgs {α : Type} (args : List α) :
    (KChunkEnv.ofArgs args).toList = args.reverse := by
  simpa [KChunkEnv.ofArgs, KChunkEnv.toList, kChunksToList] using
    KChunkEnv.toList_pushList (KChunkEnv.c0 []) args

private theorem KChunkEnv.getD_eq {α : Type} (e : KChunkEnv α) (i : Nat) (dflt : α) :
    e.getD i dflt = e.toList.getD i dflt := by
  cases e <;> dsimp only [KChunkEnv.getD, KChunkEnv.toList]
  · exact kChunksGetD_eq dflt _ i
  · rcases i with _ | j <;> first | rfl | exact kChunksGetD_eq dflt _ j
  · rcases i with _ | _ | j <;> first | rfl | exact kChunksGetD_eq dflt _ j
  · rcases i with _ | _ | _ | j <;> first | rfl | exact kChunksGetD_eq dflt _ j
  · rcases i with _ | _ | _ | _ | j <;> first | rfl | exact kChunksGetD_eq dflt _ j
  · rcases i with _ | _ | _ | _ | _ | j <;> first | rfl | exact kChunksGetD_eq dflt _ j
  · rcases i with _ | _ | _ | _ | _ | _ | j <;> first | rfl | exact kChunksGetD_eq dflt _ j
  · rcases i with _ | _ | _ | _ | _ | _ | _ | j <;> first | rfl | exact kChunksGetD_eq dflt _ j

private def kEnvGetFE (fe : KChunkEnv KSymVal) (v : VarId) : KSymVal :=
  fe.getD v (.k64 (.const 0#64))

private theorem kEnvGetFE_eq {fe : KChunkEnv KSymVal} {senv : List KSymVal}
    (hE : fe.toList = senv) (v : VarId) : kEnvGetFE fe v = kEnvGet senv v := by
  rw [← hE]; exact fe.getD_eq v (.k64 (.const 0#64))

private theorem kEnvGetFE_map_eq (fe : KChunkEnv KSymVal) (vs : List VarId) :
    vs.map (kEnvGetFE fe) = vs.map (kEnvGet fe.toList) :=
  List.map_congr_left fun v _ => kEnvGetFE_eq rfl v

private def strictKFE {β : Type} (fe : KChunkEnv KSymVal) (k : KChunkEnv KSymVal → β) : β :=
  match fe with
  | .c0 r => k (.c0 r) | .c1 a0 r => k (.c1 a0 r)
  | .c2 a0 a1 r => k (.c2 a0 a1 r) | .c3 a0 a1 a2 r => k (.c3 a0 a1 a2 r)
  | .c4 a0 a1 a2 a3 r => k (.c4 a0 a1 a2 a3 r) | .c5 a0 a1 a2 a3 a4 r => k (.c5 a0 a1 a2 a3 a4 r)
  | .c6 a0 a1 a2 a3 a4 a5 r => k (.c6 a0 a1 a2 a3 a4 a5 r)
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => k (.c7 a0 a1 a2 a3 a4 a5 a6 r)

private theorem strictKFE_eq {β : Type} (fe : KChunkEnv KSymVal) (k : KChunkEnv KSymVal → β) :
    strictKFE fe k = k fe := by cases fe <;> rfl

private theorem kForceTrie_eq {α β : Type} (t : MlKemV5SymEngine.NatTrie α)
    (k : MlKemV5SymEngine.NatTrie α → β) :
    MlKemV5RejKeccak.forceTrie t k = k t := by cases t <;> rfl

private theorem k_shr3_eq_div8 (n : Nat) : Nat.shiftRight n 3 = n / 8 := by
  change n >>> 3 = n / 8; rw [Nat.shiftRight_eq_div_pow]

private theorem k_land7_eq_mod8 (n : Nat) : Nat.land n 7 = n % 8 := by
  change n &&& 7 = n % 8; simpa using Nat.and_two_pow_sub_one_eq_mod n 3

private theorem k_land15_eq_mod16 (n : Nat) : Nat.land n 15 = n % 16 := by
  change n &&& 15 = n % 16; simpa using Nat.and_two_pow_sub_one_eq_mod n 4

private def kListToTrie8 {α : Type} : List (Nat × α) → MlKemV5SymEngine.NatTrie α
  | [] => .empty
  | (o, v) :: rest => (kListToTrie8 rest).set (Nat.shiftRight o 3) (some v)

private def kAllAligned8 {α : Type} : List (Nat × α) → Bool
  | [] => true
  | (o, _) :: rest => Nat.beq (Nat.land o 7) 0 && kAllAligned8 rest

private theorem kListToTrie8_get? {α : Type} :
    ∀ {xs : List (Nat × α)}, kAllAligned8 xs = true →
      ∀ off : Nat, off % 8 = 0 →
        (kListToTrie8 xs).get? (Nat.shiftRight off 3) = lookupNat xs off
  | [], _, off, _ => by simp [kListToTrie8, MlKemV5SymEngine.NatTrie.get?, lookupNat]
  | (o, v) :: rest, hAl, off, hOff => by
      simp only [kAllAligned8, Bool.and_eq_true, k_land7_eq_mod8] at hAl
      have hO8 : o % 8 = 0 := Nat.eq_of_beq_eq_true hAl.1
      simp only [kListToTrie8, MlKemV5SymEngine.NatTrie.get?_set, k_shr3_eq_div8, lookupNat]
      by_cases hEq : off / 8 = o / 8
      · have hOEq : o = off := by omega
        subst hOEq; simp only [Nat.beq_refl, ↓reduceIte]
      · have hNe : Nat.beq o off = false := by
          cases hb : Nat.beq o off with
          | false => rfl
          | true => have := Nat.eq_of_beq_eq_true hb; omega
        simp only [hEq, hNe, Bool.false_eq_true, ↓reduceIte]
        rw [← k_shr3_eq_div8]; exact kListToTrie8_get? hAl.2 off hOff

private structure FlatKBufFast where
  len : Nat
  full : Bool := true
  splitW128From : Option Nat := none
  chunk : Option (Nat × Nat × Nat) := none
  cache16 : MlKemV5SymEngine.NatTrie K128 := .empty
  cache8 : MlKemV5SymEngine.NatTrie K64 := .empty
  clob : List (Nat × Nat) := []

private def FlatKBufFast.ofFlatKBuf (kb : FlatKBuf) : FlatKBufFast :=
  { len := kb.len, full := kb.full, splitW128From := kb.splitW128From, chunk := kb.chunk,
    cache16 := kListToTrie8 kb.cache16, cache8 := kListToTrie8 kb.cache8, clob := kb.clob }

private def FlatKBufFast.Equiv (bf : FlatKBufFast) (kb : FlatKBuf) : Prop :=
  bf.len = kb.len ∧ bf.full = kb.full ∧ bf.splitW128From = kb.splitW128From ∧
  bf.chunk = kb.chunk ∧ bf.clob = kb.clob ∧
  (∀ off : Nat, off % 8 = 0 → bf.cache16.get? (Nat.shiftRight off 3) = lookupNat kb.cache16 off) ∧
  (∀ off : Nat, off % 8 = 0 → bf.cache8.get? (Nat.shiftRight off 3) = lookupNat kb.cache8 off)

private theorem FlatKBufFast.equiv_ofFlatKBuf {kb : FlatKBuf}
    (h16 : kAllAligned8 kb.cache16 = true) (h8 : kAllAligned8 kb.cache8 = true) :
    (FlatKBufFast.ofFlatKBuf kb).Equiv kb :=
  ⟨rfl, rfl, rfl, rfl, rfl, kListToTrie8_get? h16, kListToTrie8_get? h8⟩

private def kBufFastLoad (bf : FlatKBufFast) (w : MemW) (off : Nat) : Option KSymVal :=
  if Nat.ble (off + w.bytes) bf.len then
    match w with
    | .w128 =>
      if Nat.beq (Nat.land off 15) 0 then
        match bf.cache16.get? (Nat.shiftRight off 3) with
        | some v => some (.k128 v)
        | none =>
          match bf.chunk with
          | some (cBase, cLen, cId) =>
            if Nat.ble cBase off && Nat.ble (off + 16) (cBase + cLen) &&
               Nat.beq (Nat.land (off - cBase) 15) 0 && allDisjoint bf.clob off 16 then
              some (.k128 (.chunk cId (Nat.shiftRight (off - cBase) 4)))
            else none
          | none => none
      else none
    | .w64 =>
      if Nat.beq (Nat.land off 7) 0 then
        let k := Nat.shiftRight off 3
        match bf.cache8.get? k with
        | some (.ptrVal c o) => some (.ptr c o)
        | some v => some (.k64 v)
        | none =>
          if Nat.beq (Nat.land off 15) 0 then
            (bf.cache16.get? k).map fun v => .k64 (K64.mkTrunc128 v)
          else
            (bf.cache16.get? (Nat.sub k 1)).map fun v => .k64 (K64.mkShr64Trunc128 v)
      else none
    | _ => none
  else none

private def kClearTrie16 (t : MlKemV5SymEngine.NatTrie K128) (k : Nat) (is16 : Bool) :
    MlKemV5SymEngine.NatTrie K128 :=
  match t with
  | .empty => .empty
  | _ =>
    let t1 := t.set k none
    let t2 := if Nat.beq k 0 then t1 else t1.set (Nat.sub k 1) none
    if is16 then t2.set (Nat.add k 1) none else t2

private def kClearTrie8 (t : MlKemV5SymEngine.NatTrie K64) (k : Nat) (is16 : Bool) :
    MlKemV5SymEngine.NatTrie K64 :=
  match t with
  | .empty => .empty
  | _ =>
    let t1 := t.set k none
    if is16 then t1.set (Nat.add k 1) none else t1

private theorem kLookupNat_filter_disjoint {α : Type} {xs : List (Nat × α)} {w1 off w2 k : Nat} :
    lookupNat (xs.filter fun p => disjointRange p.1 w1 off w2) k =
      if disjointRange k w1 off w2 then lookupNat xs k else none := by
  induction xs with
  | nil => simp [lookupNat]
  | cons p rest ih =>
      rcases p with ⟨p0, p1⟩
      simp only [List.filter_cons]
      by_cases hP : disjointRange p0 w1 off w2 = true
      · simp only [hP, ↓reduceIte, lookupNat]
        by_cases hEq : Nat.beq p0 k = true
        · have hPK : p0 = k := Nat.eq_of_beq_eq_true hEq; subst hPK; simp [hP]
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact ih
      · simp only [hP, Bool.false_eq_true, ↓reduceIte, lookupNat]
        by_cases hEq : Nat.beq p0 k = true
        · have hPK : p0 = k := Nat.eq_of_beq_eq_true hEq
          subst hPK; simp only [hP, Bool.false_eq_true, ↓reduceIte] at ih ⊢; exact ih
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact ih

private theorem kClearTrie16_get? (t : MlKemV5SymEngine.NatTrie K128) {off k : Nat} (is16 : Bool)
    (hOff : off % 8 = 0) (hk : k % 8 = 0) :
    (kClearTrie16 t (Nat.shiftRight off 3) is16).get? (Nat.shiftRight k 3) =
      if disjointRange k 16 off (if is16 then 16 else 8) then t.get? (Nat.shiftRight k 3) else none := by
  have hDisj : disjointRange k 16 off (if is16 then 16 else 8) = true ↔
      (k / 8 ≠ off / 8 ∧ (off / 8 = 0 ∨ k / 8 ≠ off / 8 - 1) ∧ (is16 = false ∨ k / 8 ≠ off / 8 + 1)) := by
    cases is16
    · simp only [disjointRange, Bool.or_eq_true, Nat.ble_eq, Bool.false_eq_true, ↓reduceIte, true_or, and_true]; omega
    · simp only [disjointRange, Bool.or_eq_true, Nat.ble_eq, ↓reduceIte, Bool.true_eq_false, false_or]; omega
  cases t with
  | empty => simp only [kClearTrie16, MlKemV5SymEngine.NatTrie.get?, ite_self]
  | node v l r =>
      simp only [kClearTrie16, k_shr3_eq_div8]
      cases is16 <;> by_cases hZ : Nat.beq (off / 8) 0 = true
      · have hZ0 : off / 8 = 0 := Nat.eq_of_beq_eq_true hZ
        simp only [hZ, Bool.false_eq_true, ↓reduceIte]
        rw [MlKemV5SymEngine.NatTrie.get?_set]
        by_cases hK : k / 8 = off / 8
        · have hD : disjointRange k 16 off 8 = false := by
            cases hd : disjointRange k 16 off 8 with | false => rfl | true => exfalso; exact (hDisj.mp hd).1 hK
          rw [hD]; split_ifs <;> first | rfl | contradiction
        · have hD : disjointRange k 16 off 8 = true := hDisj.mpr ⟨hK, Or.inl hZ0, Or.inl rfl⟩
          rw [hD]; split_ifs <;> first | rfl | contradiction
      · have hZne : off / 8 ≠ 0 := fun h => hZ (by simp [h])
        simp only [hZ, Bool.false_eq_true, ↓reduceIte, MlKemV5SymEngine.NatTrie.get?_set]
        by_cases hKm : k / 8 = off / 8 - 1
        · have hD : disjointRange k 16 off 8 = false := by
            cases hd : disjointRange k 16 off 8 with
            | false => rfl
            | true => exfalso; rcases (hDisj.mp hd).2.1 with h | h <;> contradiction
          rw [show Nat.sub (off / 8) 1 = off / 8 - 1 from rfl, hD]; split_ifs <;> first | rfl | contradiction
        · by_cases hK : k / 8 = off / 8
          · have hD : disjointRange k 16 off 8 = false := by
              cases hd : disjointRange k 16 off 8 with | false => rfl | true => exfalso; exact (hDisj.mp hd).1 hK
            rw [show Nat.sub (off / 8) 1 = off / 8 - 1 from rfl, hD]; split_ifs <;> first | rfl | contradiction
          · have hD : disjointRange k 16 off 8 = true := hDisj.mpr ⟨hK, Or.inr hKm, Or.inl rfl⟩
            rw [show Nat.sub (off / 8) 1 = off / 8 - 1 from rfl, hD]; split_ifs <;> first | rfl | contradiction
      · have hZ0 : off / 8 = 0 := Nat.eq_of_beq_eq_true hZ
        simp only [hZ, ↓reduceIte]
        rw [MlKemV5SymEngine.NatTrie.get?_set, MlKemV5SymEngine.NatTrie.get?_set]
        by_cases hKp : k / 8 = off / 8 + 1
        · have hD : disjointRange k 16 off 16 = false := by
            cases hd : disjointRange k 16 off 16 with
            | false => rfl
            | true => exfalso; cases (hDisj.mp hd).2.2 with | inl h => cases h | inr h => exact h hKp
          rw [show Nat.add (off / 8) 1 = off / 8 + 1 from rfl, hD]; split_ifs <;> first | rfl | contradiction
        · by_cases hK : k / 8 = off / 8
          · have hD : disjointRange k 16 off 16 = false := by
              cases hd : disjointRange k 16 off 16 with | false => rfl | true => exfalso; exact (hDisj.mp hd).1 hK
            rw [show Nat.add (off / 8) 1 = off / 8 + 1 from rfl, hD]; split_ifs <;> first | rfl | contradiction
          · have hD : disjointRange k 16 off 16 = true := hDisj.mpr ⟨hK, Or.inl hZ0, Or.inr hKp⟩
            rw [show Nat.add (off / 8) 1 = off / 8 + 1 from rfl, hD]; split_ifs <;> first | rfl | contradiction
      · have hZne : off / 8 ≠ 0 := fun h => hZ (by simp [h])
        simp only [hZ, Bool.false_eq_true, ↓reduceIte, MlKemV5SymEngine.NatTrie.get?_set]
        by_cases hKp : k / 8 = off / 8 + 1
        · have hD : disjointRange k 16 off 16 = false := by
            cases hd : disjointRange k 16 off 16 with
            | false => rfl
            | true => exfalso; cases (hDisj.mp hd).2.2 with | inl h => cases h | inr h => exact h hKp
          rw [show Nat.add (off / 8) 1 = off / 8 + 1 from rfl, hD]; split_ifs <;> first | rfl | contradiction
        · by_cases hKm : k / 8 = off / 8 - 1
          · have hD : disjointRange k 16 off 16 = false := by
              cases hd : disjointRange k 16 off 16 with
              | false => rfl
              | true => exfalso; rcases (hDisj.mp hd).2.1 with h | h <;> contradiction
            rw [show Nat.add (off / 8) 1 = off / 8 + 1 from rfl, show Nat.sub (off / 8) 1 = off / 8 - 1 from rfl,
              hD]; split_ifs <;> first | rfl | contradiction
          · by_cases hK : k / 8 = off / 8
            · have hD : disjointRange k 16 off 16 = false := by
                cases hd : disjointRange k 16 off 16 with | false => rfl | true => exfalso; exact (hDisj.mp hd).1 hK
              rw [show Nat.add (off / 8) 1 = off / 8 + 1 from rfl, show Nat.sub (off / 8) 1 = off / 8 - 1 from rfl,
                hD]; split_ifs <;> first | rfl | contradiction
            · have hD : disjointRange k 16 off 16 = true := hDisj.mpr ⟨hK, Or.inr hKm, Or.inr hKp⟩
              rw [show Nat.add (off / 8) 1 = off / 8 + 1 from rfl, show Nat.sub (off / 8) 1 = off / 8 - 1 from rfl,
                hD]; split_ifs <;> first | rfl | contradiction

private theorem kClearTrie8_get? (t : MlKemV5SymEngine.NatTrie K64) {off k : Nat} (is16 : Bool)
    (hOff : off % 8 = 0) (hk : k % 8 = 0) :
    (kClearTrie8 t (Nat.shiftRight off 3) is16).get? (Nat.shiftRight k 3) =
      if disjointRange k 8 off (if is16 then 16 else 8) then t.get? (Nat.shiftRight k 3) else none := by
  have hDisj : disjointRange k 8 off (if is16 then 16 else 8) = true ↔
      (k / 8 ≠ off / 8 ∧ (is16 = false ∨ k / 8 ≠ off / 8 + 1)) := by
    cases is16
    · simp only [disjointRange, Bool.or_eq_true, Nat.ble_eq, Bool.false_eq_true, ↓reduceIte, true_or, and_true]; omega
    · simp only [disjointRange, Bool.or_eq_true, Nat.ble_eq, ↓reduceIte, Bool.true_eq_false, false_or]; omega
  cases t with
  | empty => simp only [kClearTrie8, MlKemV5SymEngine.NatTrie.get?, ite_self]
  | node v l r =>
      simp only [kClearTrie8, k_shr3_eq_div8]
      cases is16
      · simp only [Bool.false_eq_true, ↓reduceIte, MlKemV5SymEngine.NatTrie.get?_set]
        by_cases hK : k / 8 = off / 8
        · have hD : disjointRange k 8 off 8 = false := by
            cases hd : disjointRange k 8 off 8 with | false => rfl | true => exfalso; exact (hDisj.mp hd).1 hK
          rw [hD]; split_ifs <;> first | rfl | contradiction
        · have hD : disjointRange k 8 off 8 = true := hDisj.mpr ⟨hK, Or.inl rfl⟩
          rw [hD]; split_ifs <;> first | rfl | contradiction
      · simp only [↓reduceIte, MlKemV5SymEngine.NatTrie.get?_set]
        by_cases hKp : k / 8 = off / 8 + 1
        · have hD : disjointRange k 8 off 16 = false := by
            cases hd : disjointRange k 8 off 16 with
            | false => rfl
            | true => exfalso; cases (hDisj.mp hd).2 with | inl h => cases h | inr h => exact h hKp
          rw [show Nat.add (off / 8) 1 = off / 8 + 1 from rfl, hD]; split_ifs <;> first | rfl | contradiction
        · by_cases hK : k / 8 = off / 8
          · have hD : disjointRange k 8 off 16 = false := by
              cases hd : disjointRange k 8 off 16 with | false => rfl | true => exfalso; exact (hDisj.mp hd).1 hK
            rw [show Nat.add (off / 8) 1 = off / 8 + 1 from rfl, hD]; split_ifs <;> first | rfl | contradiction
          · have hD : disjointRange k 8 off 16 = true := hDisj.mpr ⟨hK, Or.inr hKp⟩
            rw [show Nat.add (off / 8) 1 = off / 8 + 1 from rfl, hD]; split_ifs <;> first | rfl | contradiction

private def kBufFastStore (bf : FlatKBufFast) (w : MemW) (off : Nat) (sv : KSymVal) : Option FlatKBufFast :=
  if bf.full && Nat.ble (off + w.bytes) bf.len && Nat.beq (Nat.land off 7) 0 then
    let k := Nat.shiftRight off 3
    let clob' := (off, w.bytes) :: bf.clob
    match w with
    | .w128 =>
      match sv with
      | .k128 v =>
        let c16 := kClearTrie16 bf.cache16 k true
        let c8 := kClearTrie8 bf.cache8 k true
        let doSplit := match bf.splitW128From with | some lo => Nat.ble lo off | none => false
        if doSplit then
          MlKemV5RejKeccak.forceTrie c16 fun c16' =>
            MlKemV5RejKeccak.forceTrie ((c8.set k (some (K64.mkTrunc128 v))).set (Nat.add k 1) (some (K64.mkShr64Trunc128 v))) fun c8' =>
              some { bf with cache16 := c16', cache8 := c8', clob := clob' }
        else
          MlKemV5RejKeccak.forceTrie (c16.set k (some v)) fun c16' =>
            MlKemV5RejKeccak.forceTrie c8 fun c8' =>
              some { bf with cache16 := c16', cache8 := c8', clob := clob' }
      | _ => none
    | .w64 =>
      sv.toK64?.map fun x =>
        MlKemV5RejKeccak.forceTrie (kClearTrie16 bf.cache16 k false) fun c16' =>
          MlKemV5RejKeccak.forceTrie (bf.cache8.set k (some x)) fun c8' =>
            { bf with cache16 := c16', cache8 := c8', clob := clob' }
    | _ => none
  else none

private theorem kBufFastLoad_eq {bf : FlatKBufFast} {kb : FlatKBuf}
    (hEq : bf.Equiv kb) (w : MemW) (off : Nat) :
    kBufFastLoad bf w off = kBufLoad kb w off := by
  rcases hEq with ⟨hLen, hFull, hSp, hCh, hClob, hC16, hC8⟩
  unfold kBufFastLoad kBufLoad
  rw [hLen, hCh, hClob]
  by_cases hBnd : Nat.ble (off + w.bytes) kb.len = true
  · simp only [hBnd, ↓reduceIte]
    cases w with
    | w128 =>
        simp only [k_land15_eq_mod16]
        by_cases hM16 : Nat.beq (off % 16) 0 = true
        · have hM16' : off % 16 = 0 := Nat.eq_of_beq_eq_true hM16
          have hM8 : off % 8 = 0 := by omega
          simp only [hM16, ↓reduceIte, hC16 off hM8]
          cases lookupNat kb.cache16 off with
          | some _ => rfl
          | none =>
              cases kb.chunk with
              | none => rfl
              | some p =>
                  rcases p with ⟨cBase, cLen, cId⟩
                  simp only [show Nat.shiftRight (off - cBase) 4 = (off - cBase) / 16 by
                    change (off - cBase) >>> 4 = (off - cBase) / 16; rw [Nat.shiftRight_eq_div_pow]]
        · simp only [hM16, Bool.false_eq_true, ↓reduceIte]
    | w64 =>
        simp only [k_land7_eq_mod8]
        by_cases hM8 : Nat.beq (off % 8) 0 = true
        · have hM8' : off % 8 = 0 := Nat.eq_of_beq_eq_true hM8
          simp only [hM8, ↓reduceIte, hC8 off hM8']
          cases lookupNat kb.cache8 off with
          | some v => cases v <;> rfl
          | none =>
              simp only [k_land15_eq_mod16]
              by_cases hM16 : Nat.beq (off % 16) 0 = true
              · simp only [hM16, ↓reduceIte, hC16 off hM8']
              · have hNe16 : off % 16 ≠ 0 := fun h => hM16 (by simp [h])
                have hGe8 : 8 ≤ off := by omega
                have hSub : Nat.sub (Nat.shiftRight off 3) 1 = Nat.shiftRight (off - 8) 3 := by
                  rw [k_shr3_eq_div8, k_shr3_eq_div8]; change off / 8 - 1 = (off - 8) / 8; omega
                simp only [hM16, Bool.false_eq_true, ↓reduceIte, hSub, hC16 (off - 8) (by omega)]
        · simp only [hM8, Bool.false_eq_true, ↓reduceIte]
    | w8 | w16 | w32 => rfl
  · simp only [hBnd, Bool.false_eq_true, ↓reduceIte]

private theorem kBufFastStore_eq {bf : FlatKBufFast} {kb : FlatKBuf}
    (hEq : bf.Equiv kb) (w : MemW) (off : Nat) (sv : KSymVal) :
    match kBufFastStore bf w off sv, kBufStore kb w off sv with
    | none, none => True
    | some bf', some kb' => bf'.Equiv kb'
    | _, _ => False := by
  rcases hEq with ⟨hLen, hFull, hSp, hCh, hClob, hC16, hC8⟩
  unfold kBufFastStore kBufStore
  rw [hLen, hFull, hSp, hCh, hClob, k_land7_eq_mod8]
  by_cases hCond : (kb.full && Nat.ble (off + w.bytes) kb.len && Nat.beq (off % 8) 0) = true
  · have hOff8 : off % 8 = 0 := Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp hCond).2
    simp only [hCond, ↓reduceIte]
    cases w with
    | w128 =>
        cases sv with
        | k128 v =>
            dsimp only
            by_cases hDo : (match kb.splitW128From with | some lo => Nat.ble lo off | none => false) = true
            · simp only [hDo, ↓reduceIte, kForceTrie_eq]
              refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
              · intro k hk
                rw [kClearTrie16_get? _ true hOff8 hk, hC16 k hk, kLookupNat_filter_disjoint]; rfl
              · intro k hk
                rw [MlKemV5SymEngine.NatTrie.get?_set, MlKemV5SymEngine.NatTrie.get?_set,
                  kClearTrie8_get? _ true hOff8 hk, hC8 k hk]
                simp only [k_shr3_eq_div8, lookupNat]
                have hAdd1 : Nat.add (off / 8) 1 = off / 8 + 1 := rfl
                rw [hAdd1]
                by_cases hK0 : k / 8 = off / 8
                · have hEq0 : off = k := by omega
                  have hNe1 : k / 8 ≠ off / 8 + 1 := by omega
                  subst hEq0; simp only [hNe1, ↓reduceIte, Nat.beq_refl]
                · have hNe0 : Nat.beq off k = false := by
                    cases hb : Nat.beq off k with | false => rfl | true => have := Nat.eq_of_beq_eq_true hb; omega
                  by_cases hK1 : k / 8 = off / 8 + 1
                  · have hEq1 : off + 8 = k := by omega
                    simp only [hK1, hNe0, hEq1, Nat.beq_refl, Bool.false_eq_true, ↓reduceIte]
                  · have hNe1 : Nat.beq (off + 8) k = false := by
                      cases hb : Nat.beq (off + 8) k with | false => rfl | true => have := Nat.eq_of_beq_eq_true hb; omega
                    simp only [hK0, hK1, hNe0, hNe1, Bool.false_eq_true, ↓reduceIte]
                    rw [kLookupNat_filter_disjoint]
            · simp only [hDo, Bool.false_eq_true, ↓reduceIte, kForceTrie_eq]
              refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
              · intro k hk
                rw [MlKemV5SymEngine.NatTrie.get?_set, kClearTrie16_get? _ true hOff8 hk, hC16 k hk]
                simp only [k_shr3_eq_div8, lookupNat]
                by_cases hK0 : k / 8 = off / 8
                · have hEq0 : off = k := by omega
                  subst hEq0; simp only [Nat.beq_refl, ↓reduceIte]
                · have hNe0 : Nat.beq off k = false := by
                    cases hb : Nat.beq off k with | false => rfl | true => have := Nat.eq_of_beq_eq_true hb; omega
                  simp only [hK0, hNe0, Bool.false_eq_true, ↓reduceIte]
                  rw [kLookupNat_filter_disjoint]
              · intro k hk
                rw [kClearTrie8_get? _ true hOff8 hk, hC8 k hk, kLookupNat_filter_disjoint]; rfl
        | _ => trivial
    | w64 =>
        cases sv.toK64? with
        | none => trivial
        | some x =>
            simp only [Option.map_some, kForceTrie_eq]
            refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
            · intro k hk
              rw [kClearTrie16_get? _ false hOff8 hk, hC16 k hk, kLookupNat_filter_disjoint]; rfl
            · intro k hk
              rw [MlKemV5SymEngine.NatTrie.get?_set, hC8 k hk]
              simp only [k_shr3_eq_div8, lookupNat]
              by_cases hK0 : k / 8 = off / 8
              · have hEq0 : off = k := by omega
                subst hEq0; simp only [Nat.beq_refl, ↓reduceIte]
              · have hNe0 : Nat.beq off k = false := by
                  cases hb : Nat.beq off k with | false => rfl | true => have := Nat.eq_of_beq_eq_true hb; omega
                have hDisj : disjointRange k 8 off 8 = true := by
                  simp only [disjointRange, Bool.or_eq_true, Nat.ble_eq]; omega
                simp only [hK0, hNe0, Bool.false_eq_true, ↓reduceIte]
                rw [kLookupNat_filter_disjoint]
                simp only [MemW.bytes, hDisj, ↓reduceIte]
    | w8 | w16 | w32 => trivial
  · simp only [hCond, Bool.false_eq_true, ↓reduceIte]

private def FlatKBufsFastEquiv (bfs : List FlatKBufFast) (kbs : List FlatKBuf) : Prop :=
  List.Forall₂ FlatKBufFast.Equiv bfs kbs

private theorem flatKBufsFastEquiv_getElem? {bfs : List FlatKBufFast} {kbs : List FlatKBuf}
    (h : FlatKBufsFastEquiv bfs kbs) (i : Nat) :
    match bfs[i]?, kbs[i]? with
    | none, none => True
    | some bf, some kb => bf.Equiv kb
    | _, _ => False := by
  induction h generalizing i with
  | nil => simp
  | cons hHd hTl ih => cases i with | zero => exact hHd | succ n => exact ih n

private theorem flatKBufsFastEquiv_set {bfs : List FlatKBufFast} {kbs : List FlatKBuf}
    (h : FlatKBufsFastEquiv bfs kbs) {i : Nat} {bf' : FlatKBufFast} {kb' : FlatKBuf}
    (hNew : bf'.Equiv kb') : FlatKBufsFastEquiv (bfs.set i bf') (kbs.set i kb') := by
  induction h generalizing i with
  | nil => exact List.Forall₂.nil
  | cons hHd hTl ih => cases i with | zero => exact List.Forall₂.cons hNew hTl | succ n => exact List.Forall₂.cons hHd (ih (i := n))

private def stepKOpFE
    (symMap : SymId → Option KSymVal) (allocaMap : AllocaId → Option KSymVal)
    (op : Op) (fe : KChunkEnv KSymVal) (bfs : List FlatKBufFast) :
    Option (KChunkEnv KSymVal × List FlatKBufFast) :=
  match op with
  | .pure p argVars =>
    (stepKPure symMap allocaMap p (argVars.map (kEnvGetFE fe))).map fun sv => (fe.push sv, bfs)
  | .isaRaw id argVars =>
    (stepKRaw id (argVars.map (kEnvGetFE fe))).map fun outs => (fe.pushList outs, bfs)
  | .load w addrVar =>
    match kEnvGetFE fe addrVar with
    | .ptr ci off => (bfs[ci]?).bind fun bf => (kBufFastLoad bf w off).map fun sv => (fe.push sv, bfs)
    | _ => none
  | .store w addrVar valVar =>
    match kEnvGetFE fe addrVar with
    | .ptr ci off =>
      (bfs[ci]?).bind fun bf =>
        (kBufFastStore bf w off (kEnvGetFE fe valVar)).map fun bf' => (fe, bfs.set ci bf')
    | _ => none
  | _ => none

private def stepKOpsFE
    (symMap : SymId → Option KSymVal) (allocaMap : AllocaId → Option KSymVal) :
    List Op → KChunkEnv KSymVal → List FlatKBufFast → Option (KChunkEnv KSymVal × List FlatKBufFast)
  | [], fe, bfs => some (fe, bfs)
  | op :: rest, fe, bfs =>
    match stepKOpFE symMap allocaMap op fe bfs with
    | none => none
    | some (fe', bfs') =>
      strictKFE fe' fun fe'' => stepKOpsFE symMap allocaMap rest fe'' bfs'

private theorem stepKOpFE_eq {symMap : SymId → Option KSymVal} {allocaMap : AllocaId → Option KSymVal}
    {op : Op} {fe : KChunkEnv KSymVal} {senv : List KSymVal}
    {bfs : List FlatKBufFast} {kbs : List FlatKBuf}
    (hE : fe.toList = senv) (hB : FlatKBufsFastEquiv bfs kbs) :
    match stepKOpFE symMap allocaMap op fe bfs, stepKOp symMap allocaMap op senv kbs with
    | none, none => True
    | some (fe', bfs'), some (senv', kbs') => fe'.toList = senv' ∧ FlatKBufsFastEquiv bfs' kbs'
    | _, _ => False := by
  have hMap : ∀ vs : List VarId, vs.map (kEnvGetFE fe) = vs.map (kEnvGet senv) := fun vs =>
    List.map_congr_left fun v _ => kEnvGetFE_eq hE v
  cases op with
  | pure p argVars =>
      simp only [stepKOpFE, stepKOp, hMap]
      cases stepKPure symMap allocaMap p (argVars.map (kEnvGet senv)) with
      | none => trivial
      | some sv => dsimp only [Option.map]; exact ⟨by rw [KChunkEnv.toList_push, hE], hB⟩
  | isaRaw id argVars =>
      simp only [stepKOpFE, stepKOp, hMap]
      cases stepKRaw id (argVars.map (kEnvGet senv)) with
      | none => trivial
      | some outs => dsimp only [Option.map]; exact ⟨by rw [KChunkEnv.toList_pushList, hE], hB⟩
  | load w addrVar =>
      simp only [stepKOpFE, stepKOp, kEnvGetFE_eq hE]
      cases kEnvGet senv addrVar with
      | ptr ci off =>
          dsimp only
          have hGi := flatKBufsFastEquiv_getElem? hB ci
          cases hF : bfs[ci]? with
          | none => cases hS : kbs[ci]? with | none => trivial | some _ => simp only [hF, hS] at hGi
          | some bf =>
              cases hS : kbs[ci]? with
              | none => simp only [hF, hS] at hGi
              | some kb =>
                  simp only [hF, hS] at hGi; dsimp only [Option.bind]
                  rw [kBufFastLoad_eq hGi w off]
                  cases kBufLoad kb w off with
                  | none => trivial
                  | some sv => dsimp only [Option.map]; exact ⟨by rw [KChunkEnv.toList_push, hE], hB⟩
      | _ => trivial
  | store w addrVar valVar =>
      simp only [stepKOpFE, stepKOp, kEnvGetFE_eq hE]
      cases kEnvGet senv addrVar with
      | ptr ci off =>
          dsimp only
          have hGi := flatKBufsFastEquiv_getElem? hB ci
          cases hF : bfs[ci]? with
          | none => cases hS : kbs[ci]? with | none => trivial | some _ => simp only [hF, hS] at hGi
          | some bf =>
              cases hS : kbs[ci]? with
              | none => simp only [hF, hS] at hGi
              | some kb =>
                  simp only [hF, hS] at hGi; dsimp only [Option.bind]
                  have hSt := kBufFastStore_eq hGi w off (kEnvGet senv valVar)
                  cases hSF : kBufFastStore bf w off (kEnvGet senv valVar) with
                  | none => cases hSS : kBufStore kb w off (kEnvGet senv valVar) with | none => trivial | some _ => simp only [hSF, hSS] at hSt
                  | some bf' =>
                      cases hSS : kBufStore kb w off (kEnvGet senv valVar) with
                      | none => simp only [hSF, hSS] at hSt
                      | some kb' => simp only [hSF, hSS] at hSt; dsimp only [Option.map]; exact ⟨hE, flatKBufsFastEquiv_set hB hSt⟩
      | _ => trivial
  | _ => trivial

private theorem stepKOpsFE_eq {symMap : SymId → Option KSymVal} {allocaMap : AllocaId → Option KSymVal} :
    ∀ (ops : List Op) {fe : KChunkEnv KSymVal} {senv : List KSymVal}
      {bfs : List FlatKBufFast} {kbs : List FlatKBuf},
      fe.toList = senv → FlatKBufsFastEquiv bfs kbs →
      match stepKOpsFE symMap allocaMap ops fe bfs, stepKOps symMap allocaMap ops senv kbs with
      | none, none => True
      | some (fe', bfs'), some (senv', kbs') => fe'.toList = senv' ∧ FlatKBufsFastEquiv bfs' kbs'
      | _, _ => False
  | [], _, _, _, _, hE, hB => ⟨hE, hB⟩
  | op :: rest, fe, senv, bfs, kbs, hE, hB => by
      simp only [stepKOpsFE, stepKOps]
      have h1 := stepKOpFE_eq (symMap := symMap) (allocaMap := allocaMap) (op := op) hE hB
      cases hF : stepKOpFE symMap allocaMap op fe bfs with
      | none => cases hS : stepKOp symMap allocaMap op senv kbs with | none => trivial | some _ => simp only [hF, hS] at h1
      | some pF =>
          cases hS : stepKOp symMap allocaMap op senv kbs with
          | none => simp only [hF, hS] at h1
          | some pS =>
              simp only [hF, hS] at h1; rcases pF with ⟨fe1, bfs1⟩; rcases pS with ⟨senv1, kbs1⟩
              rcases h1 with ⟨hE1, hB1⟩; dsimp only [Option.bind]; rw [strictKFE_eq]
              exact stepKOpsFE_eq rest hE1 hB1

private def strictKSymVals {α : Type} : List KSymVal → (List KSymVal → α) → α
  | [], k => k []
  | .ptr c o :: rest, k => strictKSymVals rest (fun rest' => k (.ptr c o :: rest'))
  | .ptrPage c :: rest, k => strictKSymVals rest (fun rest' => k (.ptrPage c :: rest'))
  | .ptrLow c :: rest, k => strictKSymVals rest (fun rest' => k (.ptrLow c :: rest'))
  | .k64 x :: rest, k => strictKSymVals rest (fun rest' => k (.k64 x :: rest'))
  | .k32 v :: rest, k => strictKSymVals rest (fun rest' => k (.k32 v :: rest'))
  | .k128 x :: rest, k => strictKSymVals rest (fun rest' => k (.k128 x :: rest'))
  | .kBool x :: rest, k => strictKSymVals rest (fun rest' => k (.kBool x :: rest'))

private theorem strictKSymVals_eq {α : Type} (xs : List KSymVal) (k : List KSymVal → α) :
    strictKSymVals xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => cases x <;> exact ih (fun xs' => k (_ :: xs'))

private def stepKBrBlockFE (symMap : SymId → Option KSymVal) (allocaMap : AllocaId → Option KSymVal)
    (b : BlockId) (sargs : List KSymVal) (bfs : List FlatKBufFast) :
    Option (BlockId × List KSymVal × List FlatKBufFast) :=
  (mlkemV5KyberEnc_l1.blocks[b]?).bind fun blk =>
    (stepKOpsFE symMap allocaMap blk.ops (KChunkEnv.ofArgs sargs) bfs).bind fun (fe', bfs') =>
      match blk.term with
      | .br tgt argVars =>
          strictKSymVals (argVars.map (kEnvGetFE fe')) fun a' => some (tgt, a', bfs')
      | _ => none

private def runKBrChainFE (symMap : SymId → Option KSymVal) (allocaMap : AllocaId → Option KSymVal) :
    Nat → BlockId → List KSymVal → List FlatKBufFast → Option (BlockId × List KSymVal × List FlatKBufFast)
  | 0, b, sargs, bfs => some (b, sargs, bfs)
  | n + 1, b, sargs, bfs =>
    (stepKBrBlockFE symMap allocaMap b sargs bfs).bind fun (b', sargs', bfs') =>
      runKBrChainFE symMap allocaMap n b' sargs' bfs'

private def stepKCondBrBlockFE (symMap : SymId → Option KSymVal) (allocaMap : AllocaId → Option KSymVal)
    (b : BlockId) (sargs : List KSymVal) (bfs : List FlatKBufFast) :
    Option (KBool × BlockId × List KSymVal × BlockId × List KSymVal × List FlatKBufFast) :=
  (mlkemV5KyberEnc_l1.blocks[b]?).bind fun blk =>
    (stepKOpsFE symMap allocaMap blk.ops (KChunkEnv.ofArgs sargs) bfs).bind fun (fe', bfs') =>
      match blk.term with
      | .condBr cVar tBid tArgs fBid fArgs =>
        match kEnvGetFE fe' cVar with
        | .kBool cb => some (cb, tBid, tArgs.map (kEnvGetFE fe'), fBid, fArgs.map (kEnvGetFE fe'), bfs')
        | _ => none
      | _ => none

private theorem stepKBrBlockFE_eq {symMap : SymId → Option KSymVal} {allocaMap : AllocaId → Option KSymVal}
    {b : BlockId} {sargs : List KSymVal} {bfs : List FlatKBufFast} {kbs : List FlatKBuf}
    (hB : FlatKBufsFastEquiv bfs kbs) :
    match stepKBrBlockFE symMap allocaMap b sargs bfs,
          stepKBrBlock mlkemV5KyberEnc_l1 symMap allocaMap b sargs kbs with
    | none, none => True
    | some (b1, a1, bfs1), some (b2, a2, kbs2) => b1 = b2 ∧ a1 = a2 ∧ FlatKBufsFastEquiv bfs1 kbs2
    | _, _ => False := by
  unfold stepKBrBlockFE stepKBrBlock
  cases mlkemV5KyberEnc_l1.blocks[b]? with
  | none => trivial
  | some blk =>
      dsimp only [Option.bind]
      have hOps := stepKOpsFE_eq (symMap := symMap) (allocaMap := allocaMap) blk.ops (KChunkEnv.toList_ofArgs sargs) hB
      cases hF : stepKOpsFE symMap allocaMap blk.ops (KChunkEnv.ofArgs sargs) bfs with
      | none => cases hS : stepKOps symMap allocaMap blk.ops sargs.reverse kbs with | none => trivial | some _ => simp only [hF, hS] at hOps
      | some pF =>
          cases hS : stepKOps symMap allocaMap blk.ops sargs.reverse kbs with
          | none => simp only [hF, hS] at hOps
          | some pS =>
              simp only [hF, hS] at hOps; rcases pF with ⟨fe', bfs'⟩; rcases pS with ⟨senv', kbs'⟩
              rcases hOps with ⟨rfl, hB'⟩; dsimp only [Option.bind]
              cases blk.term with
              | br tgt argVars => dsimp only; rw [strictKSymVals_eq]; exact ⟨rfl, kEnvGetFE_map_eq fe' argVars, hB'⟩
              | _ => trivial

private theorem runKBrChainFE_eq {symMap : SymId → Option KSymVal} {allocaMap : AllocaId → Option KSymVal} :
    ∀ (n : Nat) {b : BlockId} {sargs : List KSymVal} {bfs : List FlatKBufFast} {kbs : List FlatKBuf},
      FlatKBufsFastEquiv bfs kbs →
      match runKBrChainFE symMap allocaMap n b sargs bfs,
            runKBrChain mlkemV5KyberEnc_l1 symMap allocaMap n b sargs kbs with
      | none, none => True
      | some (b1, a1, bfs1), some (b2, a2, kbs2) => b1 = b2 ∧ a1 = a2 ∧ FlatKBufsFastEquiv bfs1 kbs2
      | _, _ => False
  | 0, _, _, _, _, hB => ⟨rfl, rfl, hB⟩
  | n + 1, b, sargs, bfs, kbs, hB => by
      simp only [runKBrChainFE, runKBrChain]
      have h1 := stepKBrBlockFE_eq (symMap := symMap) (allocaMap := allocaMap) (b := b) (sargs := sargs) hB
      cases hF : stepKBrBlockFE symMap allocaMap b sargs bfs with
      | none => cases hS : stepKBrBlock mlkemV5KyberEnc_l1 symMap allocaMap b sargs kbs with | none => trivial | some _ => simp only [hF, hS] at h1
      | some pF =>
          cases hS : stepKBrBlock mlkemV5KyberEnc_l1 symMap allocaMap b sargs kbs with
          | none => simp only [hF, hS] at h1
          | some pS =>
              simp only [hF, hS] at h1; rcases pF with ⟨b1, a1, bfs1⟩; rcases pS with ⟨b2, a2, kbs2⟩
              rcases h1 with ⟨rfl, rfl, hB1⟩; dsimp only [Option.bind]
              exact runKBrChainFE_eq n hB1

private theorem stepKCondBrBlockFE_eq {symMap : SymId → Option KSymVal} {allocaMap : AllocaId → Option KSymVal}
    {b : BlockId} {sargs : List KSymVal} {bfs : List FlatKBufFast} {kbs : List FlatKBuf}
    (hB : FlatKBufsFastEquiv bfs kbs) :
    match stepKCondBrBlockFE symMap allocaMap b sargs bfs,
          stepKCondBrBlock mlkemV5KyberEnc_l1 symMap allocaMap b sargs kbs with
    | none, none => True
    | some (c1, t1, ta1, f1, fa1, bfs1), some (c2, t2, ta2, f2, fa2, kbs2) =>
        c1 = c2 ∧ t1 = t2 ∧ ta1 = ta2 ∧ f1 = f2 ∧ fa1 = fa2 ∧ FlatKBufsFastEquiv bfs1 kbs2
    | _, _ => False := by
  unfold stepKCondBrBlockFE stepKCondBrBlock
  cases mlkemV5KyberEnc_l1.blocks[b]? with
  | none => trivial
  | some blk =>
      dsimp only [Option.bind]
      have hOps := stepKOpsFE_eq (symMap := symMap) (allocaMap := allocaMap) blk.ops (KChunkEnv.toList_ofArgs sargs) hB
      cases hF : stepKOpsFE symMap allocaMap blk.ops (KChunkEnv.ofArgs sargs) bfs with
      | none => cases hS : stepKOps symMap allocaMap blk.ops sargs.reverse kbs with | none => trivial | some _ => simp only [hF, hS] at hOps
      | some pF =>
          cases hS : stepKOps symMap allocaMap blk.ops sargs.reverse kbs with
          | none => simp only [hF, hS] at hOps
          | some pS =>
              simp only [hF, hS] at hOps; rcases pF with ⟨fe', bfs'⟩; rcases pS with ⟨senv', kbs'⟩
              rcases hOps with ⟨rfl, hB'⟩; dsimp only [Option.bind]
              cases blk.term with
              | condBr cVar tBid tArgs fBid fArgs =>
                  dsimp only
                  rw [kEnvGetFE_eq (senv := fe'.toList) rfl cVar]
                  cases kEnvGet fe'.toList cVar with
                  | kBool cb => exact ⟨rfl, rfl, kEnvGetFE_map_eq fe' tArgs, rfl, kEnvGetFE_map_eq fe' fArgs, hB'⟩
                  | _ => trivial
              | _ => trivial

private def kClearList16 (t : MlKemV5SymEngine.NatTrie K128) : List Nat → MlKemV5SymEngine.NatTrie K128
  | [] => t
  | o :: rest => kClearList16 (kClearTrie16 t (Nat.shiftRight o 3) true) rest

private def kClearList8 (t : MlKemV5SymEngine.NatTrie K64) : List Nat → MlKemV5SymEngine.NatTrie K64
  | [] => t
  | o :: rest => kClearList8 (kClearTrie8 t (Nat.shiftRight o 3) true) rest

private def kSetOutSlots16 (t : MlKemV5SymEngine.NatTrie K128) (outOff : Nat) :
    List (BitVec 64 × Option Nat) → MlKemV5SymEngine.NatTrie K128
  | [] => t
  | (o, some k) :: rest => (kSetOutSlots16 t outOff rest).set (Nat.shiftRight o.toNat 3) (some (.var (outOff + k)))
  | (_, none) :: rest => kSetOutSlots16 t outOff rest

private theorem kClearList16_get? :
    ∀ (offs : List Nat) (t : MlKemV5SymEngine.NatTrie K128) {k : Nat},
      offs.all (fun o => Nat.beq (Nat.land o 7) 0) = true → k % 8 = 0 →
      (kClearList16 t offs).get? (Nat.shiftRight k 3) =
        if offs.all (fun o => disjointRange k 16 o 16) then t.get? (Nat.shiftRight k 3) else none
  | [], t, k, _, _ => by simp [kClearList16]
  | o :: rest, t, k, hAl, hk => by
      simp only [List.all_cons, Bool.and_eq_true] at hAl
      have hO8 : o % 8 = 0 := by rw [k_land7_eq_mod8] at hAl; exact Nat.eq_of_beq_eq_true hAl.1
      rw [kClearList16, kClearList16_get? rest _ hAl.2 hk, kClearTrie16_get? t true hO8 hk]
      simp only [List.all_cons]
      by_cases h1 : disjointRange k 16 o 16 = true <;>
        by_cases h2 : rest.all (fun o => disjointRange k 16 o 16) = true <;> simp [h1, h2]

private theorem kClearList8_get? :
    ∀ (offs : List Nat) (t : MlKemV5SymEngine.NatTrie K64) {k : Nat},
      offs.all (fun o => Nat.beq (Nat.land o 7) 0) = true → k % 8 = 0 →
      (kClearList8 t offs).get? (Nat.shiftRight k 3) =
        if offs.all (fun o => disjointRange k 8 o 16) then t.get? (Nat.shiftRight k 3) else none
  | [], t, k, _, _ => by simp [kClearList8]
  | o :: rest, t, k, hAl, hk => by
      simp only [List.all_cons, Bool.and_eq_true] at hAl
      have hO8 : o % 8 = 0 := by rw [k_land7_eq_mod8] at hAl; exact Nat.eq_of_beq_eq_true hAl.1
      rw [kClearList8, kClearList8_get? rest _ hAl.2 hk, kClearTrie8_get? t true hO8 hk]
      simp only [List.all_cons]
      by_cases h1 : disjointRange k 8 o 16 = true <;>
        by_cases h2 : rest.all (fun o => disjointRange k 8 o 16) = true <;> simp [h1, h2]

private theorem kLookupNat_filter_all {α : Type} {xs : List (Nat × α)} {w1 : Nat} {offs : List Nat} {k : Nat} :
    lookupNat (xs.filter fun p => offs.all (fun o => disjointRange p.1 w1 o 16)) k =
      if offs.all (fun o => disjointRange k w1 o 16) then lookupNat xs k else none := by
  induction xs with
  | nil => simp [lookupNat]
  | cons p rest ih =>
      rcases p with ⟨p0, p1⟩
      simp only [List.filter_cons]
      by_cases hP : offs.all (fun o => disjointRange p0 w1 o 16) = true
      · simp only [hP, ↓reduceIte, lookupNat]
        by_cases hEq : Nat.beq p0 k = true
        · have hPK : p0 = k := Nat.eq_of_beq_eq_true hEq; subst hPK; simp [hP]
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact ih
      · simp only [hP, Bool.false_eq_true, ↓reduceIte, lookupNat]
        by_cases hEq : Nat.beq p0 k = true
        · have hPK : p0 = k := Nat.eq_of_beq_eq_true hEq
          subst hPK; simp only [hP, Bool.false_eq_true, ↓reduceIte] at ih ⊢; exact ih
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact ih

private theorem kLookupNat_append {α : Type} :
    ∀ (xs ys : List (Nat × α)) (k : Nat),
      lookupNat (xs ++ ys) k = match lookupNat xs k with | some v => some v | none => lookupNat ys k
  | [], ys, k => rfl
  | (o, v) :: rest, ys, k => by
      simp only [List.cons_append, lookupNat]
      cases Nat.beq o k <;> simp [kLookupNat_append rest ys k]

private theorem kSetOutSlots16_get? (t : MlKemV5SymEngine.NatTrie K128) (outOff : Nat) :
    ∀ (os : List (BitVec 64 × Option Nat)) {k : Nat},
      os.all (fun p => Nat.beq (Nat.land p.1.toNat 7) 0) = true → k % 8 = 0 →
      (kSetOutSlots16 t outOff os).get? (Nat.shiftRight k 3) =
        match lookupNat (os.filterMap fun (o, ok) => ok.map fun j => (o.toNat, K128.var (outOff + j))) k with
        | some v => some v
        | none => t.get? (Nat.shiftRight k 3)
  | [], _, _, _ => by simp [kSetOutSlots16, lookupNat]
  | (o, none) :: rest, k, hAl, hk => by
      simp only [List.all_cons, Bool.and_eq_true] at hAl
      simp only [kSetOutSlots16, List.filterMap_cons, Option.map_none]
      exact kSetOutSlots16_get? t outOff rest hAl.2 hk
  | (o, some j) :: rest, k, hAl, hk => by
      simp only [List.all_cons, Bool.and_eq_true] at hAl
      have hO8 : o.toNat % 8 = 0 := by rw [k_land7_eq_mod8] at hAl; exact Nat.eq_of_beq_eq_true hAl.1
      simp only [kSetOutSlots16, List.filterMap_cons, Option.map_some, lookupNat,
        MlKemV5SymEngine.NatTrie.get?_set, k_shr3_eq_div8]
      by_cases hEq : k / 8 = o.toNat / 8
      · have hOEq : o.toNat = k := by omega
        simp only [hEq, hOEq, Nat.beq_refl, ↓reduceIte]
      · have hNe : Nat.beq o.toNat k = false := by
          cases hb : Nat.beq o.toNat k with | false => rfl | true => have := Nat.eq_of_beq_eq_true hb; omega
        simp only [hEq, hNe, Bool.false_eq_true, ↓reduceIte]
        rw [← k_shr3_eq_div8]; exact kSetOutSlots16_get? t outOff rest hAl.2 hk

private def updateKBufFastAfterKeccak (bf : FlatKBufFast) (kcfg : KeccakLoopCfg) (outOff : Nat) : FlatKBufFast :=
  let slotOffs := kcfg.slots.map Prod.fst
  let c16 := kSetOutSlots16 (kClearList16 bf.cache16 slotOffs) outOff kcfg.outSlots
  let c8 := kClearList8 bf.cache8 slotOffs
  let newClob := slotOffs.map (fun o => (o, 16)) ++ bf.clob
  MlKemV5RejKeccak.forceTrie c16 fun c16' =>
    MlKemV5RejKeccak.forceTrie c8 fun c8' =>
      { bf with cache16 := c16', cache8 := c8', clob := newClob }

private theorem updateKBufFastAfterKeccak_equiv {bf : FlatKBufFast} {kb : FlatKBuf}
    {kcfg : KeccakLoopCfg} {outOff : Nat}
    (hEq : bf.Equiv kb)
    (hSlots : (kcfg.slots.map Prod.fst).all (fun o => Nat.beq (Nat.land o 7) 0) = true)
    (hOut : kcfg.outSlots.all (fun p => Nat.beq (Nat.land p.1.toNat 7) 0) = true) :
    (updateKBufFastAfterKeccak bf kcfg outOff).Equiv (updateKBufAfterKeccak kb kcfg outOff) := by
  rcases hEq with ⟨hLen, hFull, hSp, hCh, hClob, hC16, hC8⟩
  simp only [updateKBufFastAfterKeccak, updateKBufAfterKeccak, kForceTrie_eq]
  refine ⟨hLen, hFull, hSp, hCh, by rw [hClob], ?_, ?_⟩
  · intro k hk
    rw [kSetOutSlots16_get? _ outOff kcfg.outSlots hOut hk, kClearList16_get? _ _ hSlots hk,
      hC16 k hk, kLookupNat_append, kLookupNat_filter_all]
    cases lookupNat (kcfg.outSlots.filterMap fun (o, ok) => ok.map fun j => (o.toNat, K128.var (outOff + j))) k <;> rfl
  · intro k hk
    rw [kClearList8_get? _ _ hSlots hk, hC8 k hk, kLookupNat_filter_all]

private def rcFlatKBufFast : FlatKBufFast := FlatKBufFast.ofFlatKBuf rcFlatKBuf

private theorem rcFlatKBufFast_equiv : rcFlatKBufFast.Equiv rcFlatKBuf :=
  FlatKBufFast.equiv_ofFlatKBuf rfl rfl

private def rcFlatKBufFastEq (bf : FlatKBufFast) : Bool :=
  bf.len == 192 && !bf.full && bf.splitW128From.isNone && bf.chunk.isNone && bf.clob.isEmpty &&
  match bf.cache16, bf.cache8 with | .empty, .empty => true | _, _ => false

private def runKScriptStepFE (passSyms : List KSymVal) (step : KScriptStep) (b : BlockId)
    (sargs : List KSymVal) (bf0 : FlatKBufFast) : Option (BlockId × List KSymVal × FlatKBufFast) :=
  match step with
  | .brChain n =>
    (runKBrChainFE kencSymMap kencAllocaMap n b sargs [bf0, rcFlatKBufFast]).bind
      fun (b', sargs', bfs') =>
        match bfs' with
        | [bf0', bf1'] => if rcFlatKBufFastEq bf1' then some (b', sargs', bf0') else none
        | _ => none
  | .keccak bid exitBid kcfg inOff outOff =>
    if b == bid && sargs == kParamsK passSyms inOff kcfg && kCfgLanesLt25 kcfg &&
       bf0.len == 32992 && bf0.full &&
       (kcfg.slots.map Prod.fst).all (fun o => Nat.beq (Nat.land o 7) 0) &&
       kcfg.outSlots.all (fun p => Nat.beq (Nat.land p.1.toNat 7) 0) &&
       kcfg.inSlots.all (fun p => match p.2 with
         | some k => Nat.beq (Nat.land p.1.toNat 7) 0 &&
             bf0.cache16.get? (Nat.shiftRight p.1.toNat 3) == some (.var (inOff + k))
         | none => true) then
      some (exitBid, kExitK passSyms outOff kcfg, updateKBufFastAfterKeccak bf0 kcfg outOff)
    else none

private def runKScriptFE (passSyms : List KSymVal) :
    List KScriptStep → BlockId → List KSymVal → FlatKBufFast → Option (BlockId × List KSymVal × FlatKBufFast)
  | [], b, sargs, bf0 => some (b, sargs, bf0)
  | step :: rest, b, sargs, bf0 =>
    (runKScriptStepFE passSyms step b sargs bf0).bind fun (b', sargs', bf0') =>
      runKScriptFE passSyms rest b' sargs' bf0'

private theorem runKBrChain_preserves_rc_eq {n : Nat} {b b' : BlockId} {sargs sargs' : List KSymVal}
    {kb0 kb0' kb1' : FlatKBuf}
    (h : runKBrChain mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap n b sargs [kb0, rcFlatKBuf] =
      some (b', sargs', [kb0', kb1'])) : kb1' = rcFlatKBuf := by
  have hStep : ∀ (ops : List Op) (se se' : List KSymVal) (k0 k0' k1' : FlatKBuf),
      stepKOps kencSymMap kencAllocaMap ops se [k0, rcFlatKBuf] = some (se', [k0', k1']) →
      k1' = rcFlatKBuf := by
    intro ops; induction ops with
    | nil => intro _ _ _ _ _ h0; cases h0; rfl
    | cons op tl ih =>
        intro se se' k0 k0' k1' h0
        unfold stepKOps at h0
        cases h1 : stepKOp kencSymMap kencAllocaMap op se [k0, rcFlatKBuf] with
        | none => rw [h1] at h0; cases h0
        | some p =>
            rcases p with ⟨se1, kbs1⟩; rw [h1, Option.bind_some] at h0
            have hK1 : ∃ k0_1, kbs1 = [k0_1, rcFlatKBuf] := by
              unfold stepKOp at h1
              cases op with
              | pure _ _ =>
                  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h1
                  rcases h1 with ⟨_, _, _, rfl⟩; exact ⟨k0, rfl⟩
              | isaRaw _ _ =>
                  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h1
                  rcases h1 with ⟨_, _, _, rfl⟩; exact ⟨k0, rfl⟩
              | load w addr =>
                  cases hE : kEnvGet se addr with
                  | ptr ci off =>
                      simp only [hE, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h1
                      rcases h1 with ⟨_, _, _, _, _, hEqK⟩; exact ⟨k0, hEqK.symm⟩
                  | _ => simp [hE] at h1
              | store w addr val =>
                  cases hE : kEnvGet se addr with
                  | ptr ci off =>
                      simp only [hE] at h1
                      cases ci with
                      | zero =>
                          cases hSt : kBufStore k0 w off (kEnvGet se val) with
                          | none => simp [hSt] at h1
                          | some k0_1 => simp [hSt] at h1; exact ⟨k0_1, h1.2.symm⟩
                      | succ n =>
                          cases n with
                          | zero =>
                              simp [kBufStore, rcFlatKBuf] at h1
                          | succ _ => simp at h1
                  | _ => simp [hE] at h1
              | _ => simp at h1
            rcases hK1 with ⟨k0_1, rfl⟩
            exact ih se1 se' k0_1 k0' k1' h0
  induction n generalizing b sargs kb0 with
  | zero => cases h; rfl
  | succ m ih =>
      unfold runKBrChain at h
      cases hB : stepKBrBlock mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap b sargs [kb0, rcFlatKBuf] with
      | none => rw [hB] at h; cases h
      | some q =>
          rcases q with ⟨b1, s1, kbs1⟩; rw [hB, Option.bind_some] at h
          unfold stepKBrBlock at hB
          cases hBlk : mlkemV5KyberEnc_l1.blocks[b]? with
          | none => rw [hBlk] at hB; cases hB
          | some blk =>
              rw [hBlk, Option.bind_some] at hB
              cases hOps : stepKOps kencSymMap kencAllocaMap blk.ops sargs.reverse [kb0, rcFlatKBuf] with
              | none => rw [hOps] at hB; cases hB
              | some p =>
                  rcases p with ⟨se1, kbs1'⟩; rw [hOps, Option.bind_some] at hB
                  cases hT : blk.term with
                  | br tgt avs =>
                      rw [hT] at hB; cases hB
                      have hLen := (stepKOps_preserves_len_full hOps).1
                      cases kbs1 with
                      | nil => simp at hLen
                      | cons k0_1 r1 => cases r1 with
                        | nil => simp at hLen
                        | cons k1_1 r2 => cases r2 with
                          | cons _ _ => simp at hLen
                          | nil =>
                              have hEqRc := hStep blk.ops sargs.reverse se1 kb0 k0_1 k1_1 hOps
                              subst hEqRc; exact ih h
                  | _ => rw [hT] at hB; cases hB

private theorem stepKOps_preserves_rc_eq :
    ∀ (ops : List Op) {se se' : List KSymVal} {k0 k0' k1' : FlatKBuf},
      stepKOps kencSymMap kencAllocaMap ops se [k0, rcFlatKBuf] = some (se', [k0', k1']) →
      k1' = rcFlatKBuf
  | [], _, _, _, _, _, h => by cases h; rfl
  | op :: rest, se, se', k0, k0', k1', h => by
      simp only [stepKOps] at h
      cases h1 : stepKOp kencSymMap kencAllocaMap op se [k0, rcFlatKBuf] with
      | none => rw [h1] at h; cases h
      | some p =>
          rcases p with ⟨se1, kbs1⟩; rw [h1, Option.bind_some] at h
          have hK1 : ∃ k0_1, kbs1 = [k0_1, rcFlatKBuf] := by
            cases op with
            | pure _ _ => simp only [stepKOp, Option.map_eq_some_iff, Prod.mk.injEq] at h1; rcases h1 with ⟨_, _, _, rfl⟩; exact ⟨k0, rfl⟩
            | isaRaw _ _ => simp only [stepKOp, Option.map_eq_some_iff, Prod.mk.injEq] at h1; rcases h1 with ⟨_, _, _, rfl⟩; exact ⟨k0, rfl⟩
            | load _ addr =>
                simp only [stepKOp] at h1
                cases hE : kEnvGet se addr with
                | ptr _ _ => simp only [hE, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h1; rcases h1 with ⟨_, _, _, _, _, rfl⟩; exact ⟨k0, rfl⟩
                | _ => simp [hE] at h1
            | store w addr val =>
                simp only [stepKOp] at h1
                cases hE : kEnvGet se addr with
                | ptr ci off =>
                    simp only [hE] at h1
                    cases ci with
                    | zero =>
                        cases hSt : kBufStore k0 w off (kEnvGet se val) with
                        | none => simp [hSt] at h1
                        | some k0_1 => simp [hSt] at h1; exact ⟨k0_1, h1.2.symm⟩
                    | succ n =>
                        cases n with
                        | zero => simp [kBufStore, rcFlatKBuf] at h1
                        | succ _ => simp at h1
                | _ => simp [hE] at h1
            | _ => simp only [stepKOp] at h1; cases h1
          rcases hK1 with ⟨k0_1, rfl⟩
          exact stepKOps_preserves_rc_eq rest h

private theorem stepKCondBrBlock_preserves_rc_eq {b tb fb : BlockId} {cb : KBool}
    {sargs ta fa : List KSymVal} {k0 k0' k1' : FlatKBuf}
    (h : stepKCondBrBlock mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap b sargs [k0, rcFlatKBuf] =
      some (cb, tb, ta, fb, fa, [k0', k1'])) :
    k1' = rcFlatKBuf := by
  unfold stepKCondBrBlock at h
  cases hBlk : mlkemV5KyberEnc_l1.blocks[b]? with
  | none => rw [hBlk] at h; cases h
  | some blk =>
      rw [hBlk, Option.bind_some] at h
      cases hOps : stepKOps kencSymMap kencAllocaMap blk.ops sargs.reverse [k0, rcFlatKBuf] with
      | none => rw [hOps] at h; cases h
      | some p =>
          rcases p with ⟨se1, kbs1⟩; rw [hOps, Option.bind_some] at h; dsimp only at h
          cases hT : blk.term with
          | condBr cv _ _ _ _ =>
              rw [hT] at h; dsimp only at h
              cases hC : kEnvGet se1 cv with
              | kBool _ => rw [hC] at h; cases h; exact stepKOps_preserves_rc_eq blk.ops hOps
              | _ => rw [hC] at h; cases h
          | _ => rw [hT] at h; cases h

private theorem runKBrChainFE_to_orig {symMap : SymId → Option KSymVal} {allocaMap : AllocaId → Option KSymVal}
    {n : Nat} {b b' : BlockId} {sargs a' : List KSymVal} {bfs bfs' : List FlatKBufFast} {kbs : List FlatKBuf}
    (hB : FlatKBufsFastEquiv bfs kbs)
    (hF : runKBrChainFE symMap allocaMap n b sargs bfs = some (b', a', bfs')) :
    ∃ kbs', runKBrChain mlkemV5KyberEnc_l1 symMap allocaMap n b sargs kbs = some (b', a', kbs') ∧
      FlatKBufsFastEquiv bfs' kbs' := by
  have hEq := runKBrChainFE_eq (symMap := symMap) (allocaMap := allocaMap) n (b := b) (sargs := sargs) hB
  rw [hF] at hEq
  cases hS : runKBrChain mlkemV5KyberEnc_l1 symMap allocaMap n b sargs kbs with
  | none => rw [hS] at hEq; exact False.elim hEq
  | some p =>
      rcases p with ⟨b2, a2, kbs2⟩; rw [hS] at hEq
      rcases hEq with ⟨rfl, rfl, hB'⟩
      exact ⟨kbs2, rfl, hB'⟩

private theorem stepKCondBrBlockFE_to_orig {symMap : SymId → Option KSymVal} {allocaMap : AllocaId → Option KSymVal}
    {b tb fb : BlockId} {cb : KBool} {sargs ta fa : List KSymVal}
    {bfs bfs' : List FlatKBufFast} {kbs : List FlatKBuf}
    (hB : FlatKBufsFastEquiv bfs kbs)
    (hF : stepKCondBrBlockFE symMap allocaMap b sargs bfs = some (cb, tb, ta, fb, fa, bfs')) :
    ∃ kbs', stepKCondBrBlock mlkemV5KyberEnc_l1 symMap allocaMap b sargs kbs = some (cb, tb, ta, fb, fa, kbs') ∧
      FlatKBufsFastEquiv bfs' kbs' := by
  have hEq := stepKCondBrBlockFE_eq (symMap := symMap) (allocaMap := allocaMap) (b := b) (sargs := sargs) hB
  rw [hF] at hEq
  cases hS : stepKCondBrBlock mlkemV5KyberEnc_l1 symMap allocaMap b sargs kbs with
  | none => rw [hS] at hEq; exact False.elim hEq
  | some p =>
      rcases p with ⟨c2, t2, ta2, f2, fa2, kbs2⟩; rw [hS] at hEq
      rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl, hB'⟩
      exact ⟨kbs2, rfl, hB'⟩

private theorem runKScriptStepFE_to_orig {passSyms : List KSymVal} {step : KScriptStep}
    {b b' : BlockId} {sargs sargs' : List KSymVal} {bf0 bf0' : FlatKBufFast} {kb0 : FlatKBuf}
    (hEq : bf0.Equiv kb0)
    (hFE : runKScriptStepFE passSyms step b sargs bf0 = some (b', sargs', bf0')) :
    ∃ kb0', runKScriptStep passSyms step b sargs kb0 = some (b', sargs', kb0') ∧ bf0'.Equiv kb0' := by
  cases step with
  | brChain n =>
      unfold runKScriptStepFE at hFE; dsimp only at hFE
      have hB0 : FlatKBufsFastEquiv [bf0, rcFlatKBufFast] [kb0, rcFlatKBuf] :=
        List.Forall₂.cons hEq (List.Forall₂.cons rcFlatKBufFast_equiv List.Forall₂.nil)
      have hCh := runKBrChainFE_eq (symMap := kencSymMap) (allocaMap := kencAllocaMap) n (b := b) (sargs := sargs) hB0
      cases hF : runKBrChainFE kencSymMap kencAllocaMap n b sargs [bf0, rcFlatKBufFast] with
      | none => rw [hF] at hFE; cases hFE
      | some pF =>
          rw [hF] at hCh hFE; rcases pF with ⟨b1, s1, bfs1⟩; dsimp only [Option.bind] at hFE
          cases hS : runKBrChain mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap n b sargs [kb0, rcFlatKBuf] with
          | none => rw [hS] at hCh; exact False.elim hCh
          | some pS =>
              rw [hS] at hCh; rcases pS with ⟨b2, s2, kbs2⟩; rcases hCh with ⟨rfl, rfl, hB1⟩
              cases bfs1 with
              | nil => cases hFE
              | cons bf0_1 r1 => cases r1 with
                | nil => cases hFE
                | cons bf1_1 r2 => cases r2 with
                  | cons _ _ => cases hFE
                  | nil =>
                      cases hRcEq : rcFlatKBufFastEq bf1_1 with
                      | false => simp [hRcEq] at hFE
                      | true =>
                          simp only [hRcEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hFE
                          rcases hFE with ⟨rfl, rfl, rfl⟩
                          cases kbs2 with
                          | nil => cases hB1
                          | cons kb0_1 kr1 => cases kr1 with
                            | nil => cases hB1 with | cons _ hR => cases hR
                            | cons kb1_1 kr2 => cases kr2 with
                              | cons _ _ => cases hB1 with | cons _ hR => cases hR with | cons _ hN => cases hN
                              | nil =>
                                  cases hB1 with
                                  | cons hEq0 _ =>
                                      have hRc := runKBrChain_preserves_rc_eq hS; subst hRc
                                      refine ⟨kb0_1, ?_, hEq0⟩
                                      simp [runKScriptStep, hS]
  | keccak bid exitBid kcfg inOff outOff =>
      unfold runKScriptStepFE at hFE; dsimp only at hFE
      split at hFE; swap; · cases hFE
      rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hFE; rcases hFE with ⟨rfl, rfl, rfl⟩
      simp only [Bool.and_eq_true] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨⟨hB, hA⟩, hLt⟩, hL⟩, hFull⟩, hSlAl⟩, hOutAl⟩, hIn⟩
      have hIn' : kcfg.inSlots.all (fun p => match p.2 with
          | some k => lookupNat kb0.cache16 p.1.toNat == some (.var (inOff + k)) | none => true) = true := by
        rw [List.all_eq_true] at hIn ⊢
        intro p hp; have hP := hIn p hp
        cases hP2 : p.2 with
        | none => rfl
        | some k =>
            simp only [hP2, Bool.and_eq_true, k_land7_eq_mod8] at hP
            have hP8 : p.1.toNat % 8 = 0 := Nat.eq_of_beq_eq_true hP.1
            rw [← hEq.2.2.2.2.2.1 p.1.toNat hP8]; exact hP.2
      refine ⟨updateKBufAfterKeccak kb0 kcfg outOff, ?_, updateKBufFastAfterKeccak_equiv hEq hSlAl hOutAl⟩
      unfold runKScriptStep
      simp only [hB, hA, hLt, ← hEq.1, hL, ← hEq.2.1, hFull, hIn', Bool.and_true, ↓reduceIte]

private theorem runKScriptFE_to_orig {passSyms : List KSymVal} :
    ∀ {steps : List KScriptStep} {b b' : BlockId} {sargs sargs' : List KSymVal}
      {bf0 bf0' : FlatKBufFast} {kb0 : FlatKBuf},
      bf0.Equiv kb0 →
      runKScriptFE passSyms steps b sargs bf0 = some (b', sargs', bf0') →
      ∃ kb0', runKScript passSyms steps b sargs kb0 = some (b', sargs', kb0') ∧ bf0'.Equiv kb0'
  | [], _, _, _, _, _, _, _, hEq, h => by cases h; exact ⟨_, rfl, hEq⟩
  | step :: rest, b, b', sargs, sargs', bf0, bf0', kb0, hEq, h => by
      unfold runKScriptFE at h
      cases h1 : runKScriptStepFE passSyms step b sargs bf0 with
      | none => rw [h1] at h; cases h
      | some p =>
          rcases p with ⟨b1, s1, bf1⟩; rw [h1, Option.bind_some] at h
          obtain ⟨kb1, hOrig1, hEq1⟩ := runKScriptStepFE_to_orig hEq h1
          obtain ⟨kb', hOrig2, hEq2⟩ := runKScriptFE_to_orig hEq1 h
          exact ⟨kb', by simp [runKScript, hOrig1, hOrig2], hEq2⟩

private def checkKBufBlockFE (bf : FlatKBufFast) (stateOf : Nat → Nat × Nat) (maxVar baseOff sIdx : Nat) : Bool :=
  Nat.beq (Nat.land baseOff 7) 0 &&
  (List.range 21).all fun k =>
    match bf.cache8.get? (Nat.add (Nat.shiftRight baseOff 3) k) with
    | some e =>
      let okIdx : Bool := match e with
        | .trunc128 (.zip1 (.var a) (.var b)) | .shr64Trunc128 (.zip1 (.var a) (.var b))
        | .trunc128 (.zip2 (.var a) (.var b)) | .shr64Trunc128 (.zip2 (.var a) (.var b)) =>
          a < maxVar && b < maxVar
        | .trunc128 (.var a) | .shr64Trunc128 (.var a) | .trunc128 (.zextHi (.var a)) | .laneHi128 (.var a) =>
          a < maxVar
        | _ => false
      okIdx && e.laneTarget stateOf == some (sIdx, k)
    | none => false

private theorem checkKBufBlockFE_sound {bf : FlatKBufFast} {kb : FlatKBuf}
    {stateOf : Nat → Nat × Nat} {maxVar baseOff sIdx : Nat}
    (hEq : bf.Equiv kb) (h : checkKBufBlockFE bf stateOf maxVar baseOff sIdx = true) :
    checkKBufBlock kb stateOf maxVar baseOff sIdx = true := by
  unfold checkKBufBlockFE at h
  simp only [Bool.and_eq_true, k_land7_eq_mod8] at h
  have hB8 : baseOff % 8 = 0 := Nat.eq_of_beq_eq_true h.1
  unfold checkKBufBlock
  rw [List.all_eq_true] at h ⊢
  intro k hk
  have hK := h.2 k hk
  have hShr : Nat.add (Nat.shiftRight baseOff 3) k = Nat.shiftRight (baseOff + 8 * k) 3 := by
    rw [k_shr3_eq_div8, k_shr3_eq_div8]; change baseOff / 8 + k = (baseOff + 8 * k) / 8; omega
  rw [hShr, hEq.2.2.2.2.2.2 (baseOff + 8 * k) (by omega)] at hK
  exact hK

/-! ## 5. Closed Reflective Checkers (`b11`, `b12`, `b13`, `b18`, `b22`, `b23..b51`, `b89..b160`) -/

private def roCache16 : List (Nat × K128) :=
  [ (144, .const 0x00000000000000040000000000000000#128),
    (160, .const 0x000000000000000000000000001f0300#128),
    (176, .const 0x000000000000000000000000001f0200#128),
    (192, .const 0x000000000000000000000000001f0100#128),
    (272, .const 0xffffffffffffffffffffffffff0000ff#128),
    (288, .var 203), (304, .var 202), (320, .var 201), (336, .var 200) ]

private def roCache8 : List (Nat × K64) :=
  [ (216, .ptrVal 0 26827), (224, .ptrVal 0 28907), (232, .ptrVal 0 29160) ]

private def mkStackKBuf (kScr16 : List (Nat × K128) := []) (extra8 : List (Nat × K64) := [])
    (chunk : Option (Nat × Nat × Nat) := none) : FlatKBuf :=
  { len := 32992, full := true, splitW128From := some 24768, chunk := chunk,
    cache16 := kScr16 ++ roCache16, cache8 := extra8 ++ roCache8 }

private def cntZero8 : List (Nat × K64) :=
  [(24768, .const 0#64), (24776, .const 0#64), (24784, .const 0#64), (24792, .const 0#64)]

private def cntSym8 : List (Nat × K64) :=
  [(24768, .var 1), (24776, .var 2), (24784, .var 3), (24792, .var 4)]

private def checkClampCnt8 (kb : FlatKBuf) : Bool :=
  lookupNat kb.cache8 24768 == some (.clamp256 (.var 1)) &&
  lookupNat kb.cache8 24776 == some (.clamp256 (.var 2)) &&
  lookupNat kb.cache8 24784 == some (.clamp256 (.var 3)) &&
  lookupNat kb.cache8 24792 == some (.clamp256 (.var 4))

private def b18BitK : K128 :=
  .bit (.const 0x000000000000000000000000001f0200#128) (.var 210) (.const 0xffffffffffffffffffffffffff0000ff#128)

private def b18BslK : K128 :=
  .bsl (.const 0xffffffffffffffffffffffffff0000ff#128) (.var 210) (.const 0x000000000000000000000000001f0300#128)

private def b18OutLaneK : Nat → K128
  | 0 => .var 200 | 1 => .var 201 | 2 => .var 202 | 3 => .var 203
  | 5 => .zip2 b18BitK b18BslK | 20 => .fneg (.const 0#128) | _ => .const 0#128

private def b18K2ParamsK : List KSymVal :=
  kencK2Cfg.params.map fun
    | .rcOff => .k64 (.const 0#64) | .rcBase => .ptr 1 0
    | .lane k => .k128 (b18OutLaneK k)
    | .pass idx => kPassRowSyms.getD idx (.k64 (.const 0#64))
    | .abOff off => .ptr 0 off.toNat

private def b14InitKScr : List (Nat × K128) :=
  [(1680, .const 0#128), (2448, .var 210)]

private def b22KScrSlotsK : List (Nat × K128) :=
  [ (800, .var 0), (816, .var 18), (832, .var 20), (976, .var 15), (992, .var 10),
    (1008, .var 16), (1024, .var 5), (1040, .var 17), (1056, .var 11), (1072, .var 6),
    (1088, .var 12), (1104, .var 14), (1264, .var 21), (1488, .var 76), (1504, .var 82),
    (1536, .var 84), (1552, .var 1), (1568, .var 2), (1584, .var 8), (1600, .var 9),
    (1680, .var 7), (1696, .var 13), (1712, .var 19), (1728, .var 4), (1920, .var 79),
    (2080, .var 23), (2096, .var 3), (2240, .var 22), (2400, .var 24) ]

private def b18InKBuf : FlatKBuf :=
  updateKBufAfterKeccak (mkStackKBuf b14InitKScr cntZero8) kencK1Cfg 0

private def checkB18 : Bool :=
  match runKBrChain mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap 1 18
      (kExitK kPassRowSyms 0 kencK1Cfg) [b18InKBuf, rcFlatKBuf] with
  | some (b', sargs', [kb0', kb1']) =>
    b' == 19 && sargs' == b18K2ParamsK && kb1' == rcFlatKBuf &&
    kb0'.clob.all (fun p => inScratchRange p.1 p.2) &&
    allDisjoint kb0'.clob 2608 2176 && allDisjoint kb0'.clob 24768 32 &&
    lookupNat kb0'.cache16 1504 == some (.const 0#128) &&
    lookupNat kb0'.cache16 1536 == some (.const 0#128) &&
    lookupNat kb0'.cache16 1920 == some (.ins64 b18BitK b18BslK) &&
    let kbPost := updateKBufAfterKeccak kb0' kencK2Cfg 75
    b22KScrSlotsK.all (fun p => lookupNat kbPost.cache16 p.1 == some p.2)
  | _ => false

private def b23KScrSlotsK : List (Nat × K128) :=
  [ (1632, .var 4), (2064, .var 98), (2368, .var 99), (1744, .var 97), (1248, .var 96), (1664, .var 89),
    (1520, .var 83), (1648, .var 94), (960, .var 88), (944, .var 93), (928, .var 87), (912, .var 86),
    (896, .var 92), (880, .var 91), (864, .var 85), (848, .var 90), (784, .var 78), (768, .var 81),
    (752, .var 77), (736, .var 80), (720, .var 95), (704, .var 75), (1488, .var 76), (1504, .var 82),
    (1536, .var 84), (1920, .var 79), (1712, .var 19), (992, .var 10), (976, .var 15), (2240, .var 22),
    (1264, .var 21), (1072, .var 6), (2080, .var 23), (2400, .var 24), (832, .var 20), (1728, .var 4),
    (1600, .var 9), (1104, .var 14), (1040, .var 17), (1024, .var 5), (1008, .var 16), (1584, .var 8),
    (1088, .var 12), (1696, .var 13), (1056, .var 11), (816, .var 18), (800, .var 0), (1552, .var 1),
    (1568, .var 2), (1680, .var 7), (2096, .var 3) ]

private def b96KScrSpec : List (Nat × Sum Nat Nat) :=
  [ (1184, .inr 0), (1760, .inl 5), (1776, .inr 17), (1808, .inr 18), (1840, .inl 6),
    (1888, .inl 14), (1936, .inr 15), (1952, .inr 16), (1968, .inr 7), (1984, .inr 8),
    (2032, .inr 11), (2064, .inr 23), (2112, .inr 2), (2128, .inl 15), (2160, .inr 10),
    (2176, .inr 1), (2192, .inl 19), (2256, .inr 3), (2272, .inr 5), (2368, .inr 24),
    (2384, .inl 3), (2416, .inr 9), (2432, .inr 4) ]

private def b96KScrSlotsK (o01 o23 : Nat) : List (Nat × K128) :=
  b96KScrSpec.map fun p => (p.1, match p.2 with | .inl k => .var (o01 + k) | .inr k => .var (o23 + k))

private def b51KScrSlotsK : List (Nat × K128) :=
  b96KScrSlotsK 50 125 ++
  [ (1200, .var 60), (1216, .var 61), (1232, .var 58), (1248, .var 146), (1264, .var 71),
    (1744, .var 147), (2080, .var 73), (2208, .var 57), (2224, .var 63), (2336, .var 139),
    (2352, .var 59), (2400, .var 74), (2464, .var 54) ]

private def b51TailK : List KSymVal :=
  [ .ptr 0 2608, .k64 (.var 0), .ptr 1 0, .ptr 0 26816, .ptr 0 26827,
    .ptr 0 27080, .ptr 0 33056, .k128 (.var 72), .ptr 0 24768,
    .k128 (.var 50), .k128 (.var 137), .k64 (.const 256#64), .k64 (.const 544#64),
    .k128 (.var 70), .k128 (.var 51), .k128 (.var 52), .k128 (.var 66),
    .k128 (.var 138), .k128 (.var 144), .k128 (.var 62), .k128 (.var 68),
    .k128 (.var 131), .k128 (.var 67), .k128 (.var 145) ]

private def b51ArgsK : List KSymVal :=
  [ .k64 (.add (.var 0) (.const 1#64)), .k64 (.const 0#64), .ptr 0 28907 ] ++ b51TailK

private def b23To33Script : List KScriptStep :=
  [ .keccak 23 27 kencK3Cfg 0 25, .brChain 1,
    .keccak 28 32 kencK4Cfg 25 50, .brChain 1 ]

private def b33To42Script : List KScriptStep :=
  [ .keccak 33 37 kencK5Cfg 75 100, .brChain 1,
    .keccak 38 42 kencK6Cfg 100 125 ]

private def b42To44Script : List KScriptStep := [ .brChain 2 ]
private def b44To46Script : List KScriptStep := [ .brChain 2 ]
private def b46To48Script : List KScriptStep := [ .brChain 2 ]
private def b48To51Script : List KScriptStep := [ .brChain 2 ]

private def initStateOf (i : Nat) : Nat × Nat := (i / 25, i % 25)

private def initBufBlockChecksA : List (Nat × Nat) :=
  [ (29064, 2), (29232, 4), (29568, 3), (29736, 5) ]

private def initBufBlockChecksB1 : List (Nat × Nat) :=
  [ (29904, 6) ]

private def initBufBlockChecksB2 : List (Nat × Nat) :=
  [ (28896, 0), (29400, 1), (30072, 8), (30240, 10), (30408, 7), (30576, 9), (30744, 11) ]

private def b46PresRanges : List (Nat × Nat) :=
  [ (29064, 168), (29232, 168), (29568, 168), (29736, 168) ]

private def b48PresRanges : List (Nat × Nat) :=
  (29904, 168) :: b46PresRanges

private def b33KScrSlotsK : List (Nat × K128) :=
  [(1616, K128.var 78), (2240, K128.var 72), (1856, K128.var 62), (2144, K128.var 51), (1152, K128.var 50),
      (2080, K128.var 73), (2400, K128.var 74), (2352, K128.var 59), (2192, K128.var 69), (2224, K128.var 63),
      (1872, K128.var 68), (1216, K128.var 61), (1200, K128.var 60), (2032, K128.var 79), (1264, K128.var 71),
      (1888, K128.var 64), (1232, K128.var 58), (2208, K128.var 57), (1824, K128.var 67), (1904, K128.var 83),
      (1168, K128.var 66), (2000, K128.var 84), (2128, K128.var 65), (1136, K128.var 70), (1760, K128.var 55),
      (1840, K128.var 56), (2384, K128.var 53), (2448, K128.var 52), (2464, K128.var 54), (512, K128.var 25),
      (640, K128.var 32), (1360, K128.var 34), (624, K128.var 37), (608, K128.var 36), (688, K128.var 39),
      (1456, K128.var 42), (592, K128.var 31), (576, K128.var 41), (560, K128.var 40), (544, K128.var 30),
      (528, K128.var 35), (1344, K128.var 33), (672, K128.var 38), (656, K128.var 43), (1472, K128.var 44),
      (256, K128.var 45), (1296, K128.var 26), (1312, K128.var 27), (1328, K128.var 28), (1632, K128.var 29),
      (2064, K128.var 98), (2368, K128.var 99), (1744, K128.var 97), (1248, K128.var 96), (1664, K128.var 89),
      (1520, K128.var 83), (1648, K128.var 94), (960, K128.var 88), (944, K128.var 93), (928, K128.var 87),
      (912, K128.var 86), (896, K128.var 92), (880, K128.var 91), (864, K128.var 85), (848, K128.var 90),
      (784, K128.var 78), (768, K128.var 81), (752, K128.var 77), (736, K128.var 80), (720, K128.var 95),
      (704, K128.var 75), (1488, K128.var 76), (1504, K128.var 82), (1536, K128.var 84), (1920, K128.var 79),
      (1712, K128.var 19), (992, K128.var 10), (976, K128.var 15), (1072, K128.var 6), (832, K128.var 20),
      (1728, K128.var 4), (1600, K128.var 9), (1104, K128.var 14), (1040, K128.var 17), (1024, K128.var 5),
      (1008, K128.var 16), (1584, K128.var 8), (1088, K128.var 12), (1696, K128.var 13), (1056, K128.var 11),
      (816, K128.var 18), (800, K128.var 0), (1552, K128.var 1), (1568, K128.var 2), (1680, K128.var 7),
      (2096, K128.var 3)]

private def b42KScrSlotsK : List (Nat × K128) :=
  [(1792, K128.var 137), (1936, K128.var 140), (1968, K128.var 132), (2256, K128.var 128), (2272, K128.var 130),
      (2288, K128.var 138), (2320, K128.var 131), (2432, K128.var 129), (352, K128.var 100), (464, K128.var 102),
      (1440, K128.var 114), (1392, K128.var 112), (496, K128.var 113), (480, K128.var 107), (448, K128.var 111),
      (432, K128.var 106), (1376, K128.var 117), (1408, K128.var 118), (1424, K128.var 119), (240, K128.var 120),
      (416, K128.var 116), (400, K128.var 115), (384, K128.var 105), (368, K128.var 110), (1280, K128.var 101),
      (1616, K128.var 103), (1904, K128.var 108), (2000, K128.var 109), (2032, K128.var 104), (2240, K128.var 72),
      (1856, K128.var 62), (2144, K128.var 51), (1152, K128.var 50), (2080, K128.var 73), (2400, K128.var 74),
      (2352, K128.var 59), (2192, K128.var 69), (2224, K128.var 63), (1872, K128.var 68), (1216, K128.var 61),
      (1200, K128.var 60), (1264, K128.var 71), (1888, K128.var 64), (1232, K128.var 58), (2208, K128.var 57),
      (1824, K128.var 67), (1168, K128.var 66), (2128, K128.var 65), (1136, K128.var 70), (1760, K128.var 55),
      (1840, K128.var 56), (2384, K128.var 53), (2448, K128.var 52), (2464, K128.var 54), (512, K128.var 25),
      (640, K128.var 32), (1360, K128.var 34), (624, K128.var 37), (608, K128.var 36), (688, K128.var 39),
      (1456, K128.var 42), (592, K128.var 31), (576, K128.var 41), (560, K128.var 40), (544, K128.var 30),
      (528, K128.var 35), (1344, K128.var 33), (672, K128.var 38), (656, K128.var 43), (1472, K128.var 44),
      (256, K128.var 45), (1296, K128.var 26), (1312, K128.var 27), (1328, K128.var 28), (1632, K128.var 29),
      (1744, K128.var 97), (1248, K128.var 96), (1664, K128.var 89), (1520, K128.var 83), (1648, K128.var 94),
      (960, K128.var 88), (944, K128.var 93), (928, K128.var 87), (912, K128.var 86), (896, K128.var 92),
      (880, K128.var 91), (864, K128.var 85), (848, K128.var 90), (784, K128.var 78), (768, K128.var 81),
      (752, K128.var 77), (736, K128.var 80), (720, K128.var 95), (704, K128.var 75), (1488, K128.var 76),
      (1504, K128.var 82), (1536, K128.var 84), (1920, K128.var 79), (1712, K128.var 19), (992, K128.var 10),
      (976, K128.var 15), (1072, K128.var 6), (832, K128.var 20), (1728, K128.var 4), (1600, K128.var 9),
      (1104, K128.var 14), (1040, K128.var 17), (1024, K128.var 5), (1008, K128.var 16), (1584, K128.var 8),
      (1088, K128.var 12), (1696, K128.var 13), (1056, K128.var 11), (816, K128.var 18), (800, K128.var 0),
      (1552, K128.var 1), (1568, K128.var 2), (1680, K128.var 7), (2096, K128.var 3)]

private def b46ArgsK : List KSymVal :=
  [KSymVal.k64 ((K64.var 0).add (K64.const 1#64)), KSymVal.k64 (K64.const 0#64),
      KSymVal.ptr 0 29160, KSymVal.ptr 0 2608, KSymVal.k64 (K64.var 0), KSymVal.ptr 1 0, KSymVal.ptr 0 26816,
      KSymVal.ptr 0 26827, KSymVal.ptr 0 27080, KSymVal.ptr 0 33056, KSymVal.k128 (K128.var 86), KSymVal.ptr 0 24768,
      KSymVal.k128 (K128.var 50), KSymVal.k128 (K128.var 84), KSymVal.k128 (K128.var 81),
      KSymVal.k64 (K64.const 256#64), KSymVal.k64 (K64.const 544#64),
      KSymVal.k128 (K128.var 70), KSymVal.k128 (K128.var 78), KSymVal.k128 (K128.var 51), KSymVal.k128 (K128.var 128),
      KSymVal.k128 (K128.var 127), KSymVal.k128 (K128.var 136), KSymVal.k128 (K128.var 82), KSymVal.k128 (K128.var 136),
      KSymVal.k128 (K128.var 52), KSymVal.k128 (K128.var 66), KSymVal.k128 ((K128.var 83).zip1 (K128.var 84)),
      KSymVal.k128 ((K128.var 81).zip1 (K128.var 82)), KSymVal.k128 ((K128.var 75).zip2 (K128.var 76)),
      KSymVal.k128 (K128.var 108), KSymVal.k128 (K128.var 83), KSymVal.k128 (K128.var 139), KSymVal.k128 (K128.var 144),
      KSymVal.k128 (K128.var 62), KSymVal.k128 (K128.var 80), KSymVal.k128 (K128.var 68), KSymVal.k128 (K128.var 79),
      KSymVal.k128 (K128.var 142), KSymVal.k128 (K128.var 85), KSymVal.k128 (K128.var 143), KSymVal.k128 (K128.var 67),
      KSymVal.k128 ((K128.var 79).zip1 (K128.var 80)), KSymVal.k128 (K128.var 77)]

private def b46KScrSlotsK : List (Nat × K128) :=
  [(2112, K128.var 127), (1120, K128.var 145), (2336, K128.var 139), (1984, K128.var 133), (2368, K128.var 149),
      (2176, K128.var 126), (1808, K128.var 143), (2304, K128.var 144), (1952, K128.var 141), (2064, K128.var 148),
      (2160, K128.var 135), (1248, K128.var 146), (2416, K128.var 134), (1776, K128.var 142), (1184, K128.var 125),
      (1744, K128.var 147), (1792, K128.var 137), (1936, K128.var 140), (1968, K128.var 132), (2256, K128.var 128),
      (2272, K128.var 130), (2288, K128.var 138), (2320, K128.var 131), (2432, K128.var 129), (352, K128.var 100),
      (464, K128.var 102), (1440, K128.var 114), (1392, K128.var 112), (496, K128.var 113), (480, K128.var 107),
      (448, K128.var 111), (432, K128.var 106), (1376, K128.var 117), (1408, K128.var 118), (1424, K128.var 119),
      (240, K128.var 120), (416, K128.var 116), (400, K128.var 115), (384, K128.var 105), (368, K128.var 110),
      (1280, K128.var 101), (1616, K128.var 103), (1904, K128.var 108), (2000, K128.var 109), (2032, K128.var 104),
      (2240, K128.var 72), (1856, K128.var 62), (2144, K128.var 51), (1152, K128.var 50), (2080, K128.var 73),
      (2400, K128.var 74), (2352, K128.var 59), (2192, K128.var 69), (2224, K128.var 63), (1872, K128.var 68),
      (1216, K128.var 61), (1200, K128.var 60), (1264, K128.var 71), (1888, K128.var 64), (1232, K128.var 58),
      (2208, K128.var 57), (1824, K128.var 67), (1168, K128.var 66), (2128, K128.var 65), (1136, K128.var 70),
      (1760, K128.var 55), (1840, K128.var 56), (2384, K128.var 53), (2448, K128.var 52), (2464, K128.var 54),
      (512, K128.var 25), (640, K128.var 32), (1360, K128.var 34), (624, K128.var 37), (608, K128.var 36),
      (688, K128.var 39), (1456, K128.var 42), (592, K128.var 31), (576, K128.var 41), (560, K128.var 40),
      (544, K128.var 30), (528, K128.var 35), (1344, K128.var 33), (672, K128.var 38), (656, K128.var 43),
      (1472, K128.var 44), (256, K128.var 45), (1296, K128.var 26), (1312, K128.var 27), (1328, K128.var 28),
      (1632, K128.var 29), (1664, K128.var 89), (1520, K128.var 83), (1648, K128.var 94), (960, K128.var 88),
      (944, K128.var 93), (928, K128.var 87), (912, K128.var 86), (896, K128.var 92), (880, K128.var 91),
      (864, K128.var 85), (848, K128.var 90), (784, K128.var 78), (768, K128.var 81), (752, K128.var 77),
      (736, K128.var 80), (720, K128.var 95), (704, K128.var 75), (1488, K128.var 76), (1504, K128.var 82),
      (1536, K128.var 84), (1920, K128.var 79), (1712, K128.var 19), (992, K128.var 10), (976, K128.var 15),
      (1072, K128.var 6), (832, K128.var 20), (1728, K128.var 4), (1600, K128.var 9), (1104, K128.var 14),
      (1040, K128.var 17), (1024, K128.var 5), (1008, K128.var 16), (1584, K128.var 8), (1088, K128.var 12),
      (1696, K128.var 13), (1056, K128.var 11), (816, K128.var 18), (800, K128.var 0), (1552, K128.var 1),
      (1568, K128.var 2), (1680, K128.var 7), (2096, K128.var 3)]

private def b46KCache8 : List (Nat × K64) :=
  [(29904, K64.trunc128 ((K128.var 75).zip1 (K128.var 76))),
      (29912, K64.shr64Trunc128 ((K128.var 75).zip1 (K128.var 76))),
      (29920, K64.trunc128 ((K128.var 77).zip1 (K128.var 78))),
      (29928, K64.shr64Trunc128 ((K128.var 77).zip1 (K128.var 78))),
      (29544, K64.trunc128 ((K128.var 18).zip2 (K128.var 19))),
      (29552, K64.shr64Trunc128 ((K128.var 18).zip2 (K128.var 19))),
      (29528, K64.trunc128 ((K128.var 16).zip2 (K128.var 17))),
      (29536, K64.shr64Trunc128 ((K128.var 16).zip2 (K128.var 17))),
      (29512, K64.trunc128 ((K128.var 14).zip2 (K128.var 15))),
      (29520, K64.shr64Trunc128 ((K128.var 14).zip2 (K128.var 15))),
      (29496, K64.trunc128 ((K128.var 12).zip2 (K128.var 13))),
      (29504, K64.shr64Trunc128 ((K128.var 12).zip2 (K128.var 13))),
      (29480, K64.trunc128 ((K128.var 10).zip2 (K128.var 11))),
      (29488, K64.shr64Trunc128 ((K128.var 10).zip2 (K128.var 11))),
      (29464, K64.trunc128 ((K128.var 8).zip2 (K128.var 9))),
      (29472, K64.shr64Trunc128 ((K128.var 8).zip2 (K128.var 9))),
      (29448, K64.trunc128 ((K128.var 6).zip2 (K128.var 7))),
      (29456, K64.shr64Trunc128 ((K128.var 6).zip2 (K128.var 7))),
      (29432, K64.trunc128 ((K128.var 4).zip2 (K128.var 5))),
      (29440, K64.shr64Trunc128 ((K128.var 4).zip2 (K128.var 5))),
      (29416, K64.trunc128 ((K128.var 2).zip2 (K128.var 3))),
      (29424, K64.shr64Trunc128 ((K128.var 2).zip2 (K128.var 3))),
      (29400, K64.trunc128 ((K128.var 0).zip2 (K128.var 1))),
      (29408, K64.shr64Trunc128 ((K128.var 0).zip2 (K128.var 1))),
      (29040, K64.trunc128 ((K128.var 18).zip1 (K128.var 19))),
      (29048, K64.shr64Trunc128 ((K128.var 18).zip1 (K128.var 19))),
      (29024, K64.trunc128 ((K128.var 16).zip1 (K128.var 17))),
      (29032, K64.shr64Trunc128 ((K128.var 16).zip1 (K128.var 17))),
      (29008, K64.trunc128 ((K128.var 14).zip1 (K128.var 15))),
      (29016, K64.shr64Trunc128 ((K128.var 14).zip1 (K128.var 15))),
      (28992, K64.trunc128 ((K128.var 12).zip1 (K128.var 13))),
      (29000, K64.shr64Trunc128 ((K128.var 12).zip1 (K128.var 13))),
      (28976, K64.trunc128 ((K128.var 10).zip1 (K128.var 11))),
      (28984, K64.shr64Trunc128 ((K128.var 10).zip1 (K128.var 11))),
      (28960, K64.trunc128 ((K128.var 8).zip1 (K128.var 9))),
      (28968, K64.shr64Trunc128 ((K128.var 8).zip1 (K128.var 9))),
      (28944, K64.trunc128 ((K128.var 6).zip1 (K128.var 7))),
      (28952, K64.shr64Trunc128 ((K128.var 6).zip1 (K128.var 7))),
      (28928, K64.trunc128 ((K128.var 4).zip1 (K128.var 5))),
      (28936, K64.shr64Trunc128 ((K128.var 4).zip1 (K128.var 5))),
      (28912, K64.trunc128 ((K128.var 2).zip1 (K128.var 3))),
      (28920, K64.shr64Trunc128 ((K128.var 2).zip1 (K128.var 3))),
      (28896, K64.trunc128 ((K128.var 0).zip1 (K128.var 1))),
      (28904, K64.shr64Trunc128 ((K128.var 0).zip1 (K128.var 1))), (24768, K64.const 0#64),
      (24776, K64.const 0#64), (24784, K64.const 0#64),
      (24792, K64.const 0#64)]

private def checkKScriptPhaseCore (passSyms : List KSymVal) (steps : List KScriptStep)
    (b0 : BlockId) (sargs0 : List KSymVal) (kb0 : FlatKBuf)
    (b1 : BlockId) (sargs1 : List KSymVal)
    (slots16 : List (Nat × K128)) (slots8 : List (Nat × K64))
    (presRanges : List (Nat × Nat)) (blkChecks : List (Nat × Nat)) : Bool :=
  match runKScript passSyms steps b0 sargs0 kb0 with
  | some (b', sargs', kb') =>
    b' == b1 && sargs' == sargs1 &&
    kb'.clob.all (fun p => inScratchRange p.1 p.2) &&
    allDisjoint kb'.clob 2608 2176 && allDisjoint kb'.clob 24768 32 &&
    presRanges.all (fun p => allDisjoint kb'.clob p.1 p.2) &&
    slots16.all (fun p => lookupNat kb'.cache16 p.1 == some p.2) &&
    slots8.all (fun p => lookupNat kb'.cache8 p.1 == some p.2) &&
    blkChecks.all (fun p => checkKBufBlock kb' initStateOf 150 p.1 p.2)
  | none => false

private theorem checkKScriptPhaseCore_elim
    {passSyms : List KSymVal} {steps : List KScriptStep}
    {b0 : BlockId} {sargs0 : List KSymVal} {kb0 : FlatKBuf}
    {b1 : BlockId} {sargs1 : List KSymVal}
    {slots16 : List (Nat × K128)} {slots8 : List (Nat × K64)}
    {presRanges : List (Nat × Nat)} {blkChecks : List (Nat × Nat)}
    (h : checkKScriptPhaseCore passSyms steps b0 sargs0 kb0 b1 sargs1 slots16 slots8 presRanges blkChecks = true) :
    ∃ kb',
      runKScript passSyms steps b0 sargs0 kb0 = some (b1, sargs1, kb') ∧
      kb'.clob.all (fun p => inScratchRange p.1 p.2) = true ∧
      allDisjoint kb'.clob 2608 2176 = true ∧
      allDisjoint kb'.clob 24768 32 = true ∧
      presRanges.all (fun p => allDisjoint kb'.clob p.1 p.2) = true ∧
      slots16.all (fun p => lookupNat kb'.cache16 p.1 == some p.2) = true ∧
      slots8.all (fun p => lookupNat kb'.cache8 p.1 == some p.2) = true ∧
      blkChecks.all (fun p => checkKBufBlock kb' initStateOf 150 p.1 p.2) = true := by
  unfold checkKScriptPhaseCore at h
  cases hRun : runKScript passSyms steps b0 sargs0 kb0 with
  | none => rw [hRun] at h; cases h
  | some q =>
    rcases q with ⟨bq, sq, kb'⟩
    rw [hRun] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hClob⟩, hNoPoly⟩, hNoCnt⟩, hPres⟩, hS16⟩, hS8⟩, hBlks⟩
    exact ⟨kb', rfl, hClob, hNoPoly, hNoCnt, hPres, hS16, hS8, hBlks⟩

private def checkKScriptPhaseCoreFE (passSyms : List KSymVal) (steps : List KScriptStep)
    (b0 : BlockId) (sargs0 : List KSymVal) (kb0 : FlatKBuf)
    (b1 : BlockId) (sargs1 : List KSymVal)
    (slots16 : List (Nat × K128)) (slots8 : List (Nat × K64))
    (presRanges : List (Nat × Nat)) (blkChecks : List (Nat × Nat)) : Bool :=
  match runKScriptFE passSyms steps b0 sargs0 (FlatKBufFast.ofFlatKBuf kb0) with
  | some (b', sargs', bf') =>
    b' == b1 && sargs' == sargs1 &&
    bf'.clob.all (fun p => inScratchRange p.1 p.2) &&
    allDisjoint bf'.clob 2608 2176 && allDisjoint bf'.clob 24768 32 &&
    presRanges.all (fun p => allDisjoint bf'.clob p.1 p.2) &&
    slots16.all (fun p => Nat.beq (Nat.land p.1 7) 0 && bf'.cache16.get? (Nat.shiftRight p.1 3) == some p.2) &&
    slots8.all (fun p => Nat.beq (Nat.land p.1 7) 0 && bf'.cache8.get? (Nat.shiftRight p.1 3) == some p.2) &&
    blkChecks.all (fun p => checkKBufBlockFE bf' initStateOf 150 p.1 p.2)
  | none => false

private theorem checkKScriptPhaseCore_of_FE {passSyms : List KSymVal} {steps : List KScriptStep}
    {b0 : BlockId} {sargs0 : List KSymVal} {kb0 : FlatKBuf}
    {b1 : BlockId} {sargs1 : List KSymVal}
    {slots16 : List (Nat × K128)} {slots8 : List (Nat × K64)}
    {presRanges : List (Nat × Nat)} {blkChecks : List (Nat × Nat)}
    (hAl16 : kAllAligned8 kb0.cache16 = true) (hAl8 : kAllAligned8 kb0.cache8 = true)
    (hFE : checkKScriptPhaseCoreFE passSyms steps b0 sargs0 kb0 b1 sargs1 slots16 slots8 presRanges blkChecks = true) :
    checkKScriptPhaseCore passSyms steps b0 sargs0 kb0 b1 sargs1 slots16 slots8 presRanges blkChecks = true := by
  unfold checkKScriptPhaseCoreFE at hFE
  cases hRun : runKScriptFE passSyms steps b0 sargs0 (FlatKBufFast.ofFlatKBuf kb0) with
  | none => rw [hRun] at hFE; cases hFE
  | some q =>
      rcases q with ⟨bq, sq, bf'⟩; rw [hRun] at hFE
      simp only [Bool.and_eq_true] at hFE
      rcases hFE with ⟨⟨⟨⟨⟨⟨⟨⟨hB, hA⟩, hClob⟩, hNoP⟩, hNoC⟩, hPres⟩, hS16⟩, hS8⟩, hBlks⟩
      obtain ⟨kb', hOrig, hEq⟩ := runKScriptFE_to_orig (FlatKBufFast.equiv_ofFlatKBuf hAl16 hAl8) hRun
      unfold checkKScriptPhaseCore; rw [hOrig]
      simp only [Bool.and_eq_true]
      refine ⟨⟨⟨⟨⟨⟨⟨⟨hB, hA⟩, by rwa [← hEq.2.2.2.2.1]⟩, by rwa [← hEq.2.2.2.2.1]⟩,
        by rwa [← hEq.2.2.2.2.1]⟩, by rwa [← hEq.2.2.2.2.1]⟩, ?_⟩, ?_⟩, ?_⟩
      · rw [List.all_eq_true] at hS16 ⊢
        intro p hp; have hP := hS16 p hp
        simp only [Bool.and_eq_true, k_land7_eq_mod8] at hP
        rw [← hEq.2.2.2.2.2.1 p.1 (Nat.eq_of_beq_eq_true hP.1)]; exact hP.2
      · rw [List.all_eq_true] at hS8 ⊢
        intro p hp; have hP := hS8 p hp
        simp only [Bool.and_eq_true, k_land7_eq_mod8] at hP
        rw [← hEq.2.2.2.2.2.2 p.1 (Nat.eq_of_beq_eq_true hP.1)]; exact hP.2
      · rw [List.all_eq_true] at hBlks ⊢
        intro p hp; exact checkKBufBlockFE_sound hEq (hBlks p hp)

private theorem b23_to_b33_chk :
    checkKScriptPhaseCore kPassRowSyms b23To33Script 23 (kParamsK kPassRowSyms 0 kencK3Cfg)
      (mkStackKBuf b23KScrSlotsK cntZero8) 33 (kParamsK kPassRowSyms 75 kencK5Cfg)
      b33KScrSlotsK [] [] [] = true :=
  checkKScriptPhaseCore_of_FE (by rfl_kernel) (by rfl_kernel) (by rfl_kernel)

private theorem b33_to_b42_chk :
    checkKScriptPhaseCore kPassRowSyms b33To42Script 33 (kParamsK kPassRowSyms 75 kencK5Cfg)
      (mkStackKBuf b33KScrSlotsK cntZero8) 42 (kExitK kPassRowSyms 125 kencK6Cfg)
      b42KScrSlotsK [] [] [] = true :=
  checkKScriptPhaseCore_of_FE (by rfl_kernel) (by rfl_kernel) (by rfl_kernel)

private def b44ArgsK : List KSymVal :=
  [KSymVal.k64 ((K64.var 0).add (K64.const 1#64)), KSymVal.k64 (K64.const 0#64),
      KSymVal.ptr 0 29160, KSymVal.ptr 0 2608, KSymVal.k64 (K64.var 0), KSymVal.ptr 1 0, KSymVal.ptr 0 26816,
      KSymVal.ptr 0 26827, KSymVal.ptr 0 27080, KSymVal.ptr 0 33056, KSymVal.k128 ((K128.var 58).zip1 (K128.var 59)),
      KSymVal.ptr 0 24768, KSymVal.k128 (K128.var 50), KSymVal.k128 (K128.var 33), KSymVal.k128 (K128.var 58),
      KSymVal.k64 (K64.const 256#64), KSymVal.k64 (K64.const 544#64),
      KSymVal.k128 (K128.var 60), KSymVal.k128 (K128.var 66), KSymVal.k128 (K128.var 2), KSymVal.k128 (K128.var 51),
      KSymVal.k128 (K128.var 127), KSymVal.k128 (K128.var 53), KSymVal.k128 (K128.var 9), KSymVal.k128 (K128.var 136),
      KSymVal.k128 (K128.var 52), KSymVal.k128 (K128.var 18), KSymVal.k128 ((K128.var 54).zip1 (K128.var 55)),
      KSymVal.k128 ((K128.var 56).zip1 (K128.var 57)), KSymVal.k128 ((K128.var 0).zip2 (K128.var 1)),
      KSymVal.k128 (K128.var 63), KSymVal.k128 (K128.var 54), KSymVal.k128 (K128.var 61), KSymVal.k128 (K128.var 55),
      KSymVal.k128 (K128.var 62), KSymVal.k128 (K128.var 57), KSymVal.k128 (K128.var 68), KSymVal.k128 (K128.var 64),
      KSymVal.k128 (K128.var 8), KSymVal.k128 (K128.var 69), KSymVal.k128 (K128.var 65), KSymVal.k128 (K128.var 34),
      KSymVal.k128 (K128.var 67), KSymVal.k128 ((K128.var 60).zip1 (K128.var 61)), KSymVal.k128 (K128.var 59)]

private def b44KScrSlotsK : List (Nat × K128) := b46KScrSlotsK.drop 1

private def b44KCache8 : List (Nat × K64) :=
  [(29248, K64.trunc128 ((K128.var 52).zip1 (K128.var 53))),
   (29256, K64.shr64Trunc128 ((K128.var 52).zip1 (K128.var 53))),
   (29232, K64.trunc128 ((K128.var 50).zip1 (K128.var 51))),
   (29240, K64.shr64Trunc128 ((K128.var 50).zip1 (K128.var 51))),
   (29208, K64.trunc128 ((K128.var 43).zip1 (K128.var 44))),
   (29216, K64.shr64Trunc128 ((K128.var 43).zip1 (K128.var 44))),
   (29192, K64.trunc128 ((K128.var 41).zip1 (K128.var 42))),
   (29200, K64.shr64Trunc128 ((K128.var 41).zip1 (K128.var 42))),
   (29176, K64.trunc128 ((K128.var 39).zip1 (K128.var 40))),
   (29184, K64.shr64Trunc128 ((K128.var 39).zip1 (K128.var 40))),
   (29160, K64.trunc128 ((K128.var 37).zip1 (K128.var 38))),
   (29168, K64.shr64Trunc128 ((K128.var 37).zip1 (K128.var 38))),
   (29144, K64.trunc128 ((K128.var 35).zip1 (K128.var 36))),
   (29152, K64.shr64Trunc128 ((K128.var 35).zip1 (K128.var 36))),
   (29128, K64.trunc128 ((K128.var 33).zip1 (K128.var 34))),
   (29136, K64.shr64Trunc128 ((K128.var 33).zip1 (K128.var 34))),
   (29112, K64.trunc128 ((K128.var 31).zip1 (K128.var 32))),
   (29120, K64.shr64Trunc128 ((K128.var 31).zip1 (K128.var 32))),
   (29096, K64.trunc128 ((K128.var 29).zip1 (K128.var 30))),
   (29104, K64.shr64Trunc128 ((K128.var 29).zip1 (K128.var 30))),
   (29080, K64.trunc128 ((K128.var 27).zip1 (K128.var 28))),
   (29088, K64.shr64Trunc128 ((K128.var 27).zip1 (K128.var 28))),
   (29064, K64.trunc128 ((K128.var 25).zip1 (K128.var 26))),
   (29072, K64.shr64Trunc128 ((K128.var 25).zip1 (K128.var 26)))] ++ b46KCache8.drop 24

private def b48ArgsK : List KSymVal :=
  [KSymVal.k64 ((K64.var 0).add (K64.const 1#64)), KSymVal.k64 (K64.const 0#64),
      KSymVal.ptr 0 29160, KSymVal.ptr 0 2608, KSymVal.k64 (K64.var 0), KSymVal.ptr 1 0, KSymVal.ptr 0 26816,
      KSymVal.ptr 0 26827, KSymVal.ptr 0 27080, KSymVal.ptr 0 33056, KSymVal.k128 (K128.var 105), KSymVal.ptr 0 24768,
      KSymVal.k128 (K128.var 50), KSymVal.k128 (K128.var 104), KSymVal.k64 (K64.const 256#64),
      KSymVal.k64 (K64.const 544#64), KSymVal.k128 (K128.var 70), KSymVal.k128 (K128.var 51),
      KSymVal.k128 (K128.var 128), KSymVal.k128 (K128.var 138), KSymVal.k128 (K128.var 136),
      KSymVal.k128 (K128.var 137), KSymVal.k128 (K128.var 52), KSymVal.k128 (K128.var 66),
      KSymVal.k128 ((K128.var 102).zip2 (K128.var 103)), KSymVal.k128 ((K128.var 100).zip2 (K128.var 101)),
      KSymVal.k128 (K128.var 108), KSymVal.k128 (K128.var 139), KSymVal.k128 (K128.var 144), KSymVal.k128 (K128.var 62),
      KSymVal.k128 (K128.var 68), KSymVal.k128 (K128.var 131), KSymVal.k128 (K128.var 142), KSymVal.k128 (K128.var 134),
      KSymVal.k128 (K128.var 143), KSymVal.k128 (K128.var 67), KSymVal.k128 (K128.var 95).zextHi,
      KSymVal.k128 (K128.var 107)]

private def b48KCache8 : List (Nat × K64) :=
  [(30552, K64.trunc128 ((K128.var 93).zip2 (K128.var 94))),
   (30560, K64.shr64Trunc128 ((K128.var 93).zip2 (K128.var 94))),
   (30536, K64.trunc128 ((K128.var 91).zip2 (K128.var 92))),
   (30544, K64.shr64Trunc128 ((K128.var 91).zip2 (K128.var 92))),
   (30520, K64.trunc128 ((K128.var 89).zip2 (K128.var 90))),
   (30528, K64.shr64Trunc128 ((K128.var 89).zip2 (K128.var 90))),
   (30488, K64.trunc128 ((K128.var 85).zip2 (K128.var 86))),
   (30496, K64.shr64Trunc128 ((K128.var 85).zip2 (K128.var 86))),
   (30504, K64.trunc128 ((K128.var 87).zip2 (K128.var 88))),
   (30512, K64.shr64Trunc128 ((K128.var 87).zip2 (K128.var 88))),
   (30456, K64.trunc128 ((K128.var 81).zip2 (K128.var 82))),
   (30464, K64.shr64Trunc128 ((K128.var 81).zip2 (K128.var 82))),
   (30440, K64.trunc128 ((K128.var 79).zip2 (K128.var 80))),
   (30448, K64.shr64Trunc128 ((K128.var 79).zip2 (K128.var 80))),
   (30472, K64.trunc128 ((K128.var 83).zip2 (K128.var 84))),
   (30480, K64.shr64Trunc128 ((K128.var 83).zip2 (K128.var 84))),
   (30424, K64.trunc128 ((K128.var 77).zip2 (K128.var 78))),
   (30432, K64.shr64Trunc128 ((K128.var 77).zip2 (K128.var 78))),
   (30368, K64.trunc128 ((K128.var 141).zip1 (K128.var 142))),
   (30376, K64.shr64Trunc128 ((K128.var 141).zip1 (K128.var 142))),
   (30352, K64.trunc128 ((K128.var 139).zip1 (K128.var 140))),
   (30360, K64.shr64Trunc128 ((K128.var 139).zip1 (K128.var 140))),
   (30384, K64.trunc128 ((K128.var 143).zip1 (K128.var 144))),
   (30392, K64.shr64Trunc128 ((K128.var 143).zip1 (K128.var 144))),
   (30336, K64.trunc128 ((K128.var 137).zip1 (K128.var 138))),
   (30344, K64.shr64Trunc128 ((K128.var 137).zip1 (K128.var 138))),
   (30304, K64.trunc128 ((K128.var 133).zip1 (K128.var 134))),
   (30312, K64.shr64Trunc128 ((K128.var 133).zip1 (K128.var 134))),
   (30320, K64.trunc128 ((K128.var 135).zip1 (K128.var 136))),
   (30328, K64.shr64Trunc128 ((K128.var 135).zip1 (K128.var 136))),
   (30288, K64.trunc128 ((K128.var 131).zip1 (K128.var 132))),
   (30296, K64.shr64Trunc128 ((K128.var 131).zip1 (K128.var 132))),
   (30272, K64.trunc128 ((K128.var 129).zip1 (K128.var 130))),
   (30280, K64.shr64Trunc128 ((K128.var 129).zip1 (K128.var 130))),
   (30240, K64.trunc128 ((K128.var 125).zip1 (K128.var 126))),
   (30248, K64.shr64Trunc128 ((K128.var 125).zip1 (K128.var 126))),
   (30256, K64.trunc128 ((K128.var 127).zip1 (K128.var 128))),
   (30264, K64.shr64Trunc128 ((K128.var 127).zip1 (K128.var 128))),
   (30216, K64.trunc128 ((K128.var 118).zip1 (K128.var 119))),
   (30224, K64.shr64Trunc128 ((K128.var 118).zip1 (K128.var 119))),
   (30200, K64.trunc128 ((K128.var 116).zip1 (K128.var 117))),
   (30208, K64.shr64Trunc128 ((K128.var 116).zip1 (K128.var 117))),
   (30184, K64.trunc128 ((K128.var 114).zip1 (K128.var 115))),
   (30192, K64.shr64Trunc128 ((K128.var 114).zip1 (K128.var 115))),
   (30168, K64.trunc128 ((K128.var 112).zip1 (K128.var 113))),
   (30176, K64.shr64Trunc128 ((K128.var 112).zip1 (K128.var 113))),
   (30152, K64.trunc128 ((K128.var 110).zip1 (K128.var 111))),
   (30160, K64.shr64Trunc128 ((K128.var 110).zip1 (K128.var 111))),
   (30136, K64.trunc128 ((K128.var 108).zip1 (K128.var 109))),
   (30144, K64.shr64Trunc128 ((K128.var 108).zip1 (K128.var 109))),
   (30120, K64.trunc128 ((K128.var 106).zip1 (K128.var 107))),
   (30128, K64.shr64Trunc128 ((K128.var 106).zip1 (K128.var 107))),
   (30104, K64.trunc128 ((K128.var 104).zip1 (K128.var 105))),
   (30112, K64.shr64Trunc128 ((K128.var 104).zip1 (K128.var 105))),
   (30088, K64.trunc128 ((K128.var 102).zip1 (K128.var 103))),
   (30096, K64.shr64Trunc128 ((K128.var 102).zip1 (K128.var 103))),
   (30072, K64.trunc128 ((K128.var 100).zip1 (K128.var 101))),
   (30080, K64.shr64Trunc128 ((K128.var 100).zip1 (K128.var 101))),
   (30408, K64.trunc128 ((K128.var 75).zip2 (K128.var 76))),
   (30416, K64.shr64Trunc128 ((K128.var 75).zip2 (K128.var 76)))] ++ b46KCache8.drop 4

private theorem b42_to_b44_chk :
    checkKScriptPhaseCore kPassRowSyms b42To44Script 42 (kExitK kPassRowSyms 125 kencK6Cfg)
      (mkStackKBuf b42KScrSlotsK cntZero8) 44 b44ArgsK
      b44KScrSlotsK b44KCache8 [] [] = true :=
  checkKScriptPhaseCore_of_FE (by rfl_kernel) (by rfl_kernel) (by rfl_kernel)

private theorem b44_to_b46_chk :
    checkKScriptPhaseCore kPassRowSyms b44To46Script 44 b44ArgsK
      (mkStackKBuf b44KScrSlotsK b44KCache8) 46 b46ArgsK
      b46KScrSlotsK b46KCache8 [] initBufBlockChecksA = true :=
  checkKScriptPhaseCore_of_FE (by rfl_kernel) (by rfl_kernel) (by rfl_kernel)

private theorem b46_to_b48_chk :
    checkKScriptPhaseCore kPassRowSyms b46To48Script 46 b46ArgsK
      (mkStackKBuf b46KScrSlotsK b46KCache8) 48 b48ArgsK
      b46KScrSlotsK b48KCache8 b46PresRanges initBufBlockChecksB1 = true :=
  checkKScriptPhaseCore_of_FE (by rfl_kernel) (by rfl_kernel) (by rfl_kernel)

private theorem b48_to_b51_chk :
    checkKScriptPhaseCore kPassRowSyms b48To51Script 48 b48ArgsK
      (mkStackKBuf b46KScrSlotsK b48KCache8) 51 b51ArgsK
      b51KScrSlotsK [] b48PresRanges initBufBlockChecksB2 = true :=
  checkKScriptPhaseCore_of_FE (by rfl_kernel) (by rfl_kernel) (by rfl_kernel)

private def b96ArgsK (o01 o23 : Nat) : List KSymVal :=
  [ .k64 (.add (.var 0) (.const 1#64)), .ptr 0 2608, .k64 (.var 0), .ptr 1 0, .ptr 0 26816, .ptr 0 26827,
    .ptr 0 27080, .ptr 0 33056, .k128 (.var (o01 + 22)), .ptr 0 24768,
    .k128 (.var (o01 + 0)), .k128 (.var (o23 + 12)), .k128 (.var (o01 + 23)),
    .k64 (.const 256#64), .k64 (.const 544#64),
    .k128 (.var (o01 + 20)), .k128 (.var (o01 + 9)), .k128 (.var (o01 + 1)),
    .k128 (.var (o01 + 8)), .k128 (.var (o23 + 14)), .k128 (.var (o01 + 24)),
    .k128 (.var (o01 + 13)), .k128 (.var (o01 + 2)), .k128 (.var (o01 + 16)),
    .k128 (.var (o23 + 13)), .k128 (.var (o23 + 19)), .k128 (.var (o01 + 7)),
    .k128 (.var (o23 + 22)), .k128 (.var (o01 + 11)), .k128 (.var (o01 + 12)),
    .k128 (.var (o01 + 18)), .k128 (.var (o01 + 21)), .k128 (.var (o23 + 6)),
    .k128 (.var (o23 + 21)), .k128 (.var (o01 + 10)), .k128 (.var (o01 + 17)),
    .k128 (.var (o23 + 20)), .k128 (.var (o01 + 4)) ]

private def b152ArgsK : List KSymVal :=
  [ .k64 (.add (.var 0) (.const 1#64)), .ptr 0 2608, .k64 (.var 0), .ptr 1 0,
    .ptr 0 27080, .ptr 0 33056, .ptr 0 24768, .k64 (.const 544#64) ]

private def kPassK7Syms : List KSymVal := .k64 (.add (.var 0) (.const 1#64)) :: kPassRowSyms

private def kPassK8Syms : List KSymVal :=
  [ .k64 (.add (.var 0) (.const 1#64)), .k64 (.laneHi128 (.var 70)), .k64 (.trunc128 (.var 70)) ] ++ kPassRowSyms

private def b110TailK : List KSymVal :=
  [ .ptr 0 2608, .k64 (.var 0), .ptr 1 0, .ptr 0 26816, .ptr 0 26827,
    .ptr 0 27080, .ptr 0 33056, .ptr 0 24768,
    .k128 (.var 90), .k128 (.var 87), .k64 (.const 256#64), .k64 (.const 544#64),
    .k128 (.var 89), .k128 (.var 93), .k128 (.var 94), .k128 (.var 88),
    .k128 (.var 75), .k128 (.var 96), .k128 (.var 91), .k128 (.var 86),
    .k128 (.var 81), .k128 (.var 99), .k128 (.var 83), .k128 (.var 98), .k128 (.var 95) ]

private def b110ArgsK : List KSymVal :=
  [ .k64 (.add (.var 0) (.const 1#64)), .ptr 0 26827, .k64 (.const 0#64) ] ++ b110TailK

private def b110KScrSlotsK : List (Nat × K128) :=
  [ (1136, .var 70), (1152, .var 50), (1168, .var 66), (1200, .var 60), (1216, .var 61), (1232, .var 58),
    (1264, .var 71), (1744, .var 97), (1760, .var 55), (1776, .var 92), (1824, .var 67), (1840, .var 56),
    (1856, .var 62), (1872, .var 68), (1888, .var 64), (1968, .var 82), (2080, .var 73), (2112, .var 77),
    (2128, .var 65), (2144, .var 51), (2160, .var 85), (2176, .var 76), (2192, .var 69), (2208, .var 57),
    (2224, .var 63), (2240, .var 72), (2256, .var 78), (2272, .var 80), (2352, .var 59), (2384, .var 53),
    (2400, .var 74), (2416, .var 84), (2432, .var 79), (2448, .var 52), (2464, .var 54) ]

private def refillBufBlockChecks : List (Nat × Nat) :=
  [ (26816, 4), (26984, 5), (27152, 6), (27320, 7) ]

private def checkRefillCore (passA passB : List KSymVal) (stepsA stepsB : List KScriptStep)
    (b0 : BlockId) (sargs0 : List KSymVal) (kb0 : FlatKBuf)
    (bEnd : BlockId) (sargsEnd : List KSymVal)
    (slots16 : List (Nat × K128)) (blkChecks : List (Nat × Nat)) : Bool :=
  match runKScript passA stepsA b0 sargs0 kb0 with
  | none => false
  | some (bMid, sMid, kbMid) =>
    match runKScript passB stepsB bMid sMid kbMid with
    | none => false
    | some (b', s', kb') =>
      b' == bEnd && s' == sargsEnd &&
      kb'.clob.all (fun p => inScratchRange p.1 p.2) &&
      allDisjoint kb'.clob 2608 2176 && allDisjoint kb'.clob 24768 32 &&
      slots16.all (fun p => lookupNat kb'.cache16 p.1 == some p.2) &&
      blkChecks.all (fun p => checkKBufBlock kb' initStateOf 100 p.1 p.2)

private theorem checkRefillCore_elim {passA passB : List KSymVal} {stepsA stepsB : List KScriptStep}
    {b0 : BlockId} {sargs0 : List KSymVal} {kb0 : FlatKBuf}
    {bEnd : BlockId} {sargsEnd : List KSymVal}
    {slots16 : List (Nat × K128)} {blkChecks : List (Nat × Nat)}
    (h : checkRefillCore passA passB stepsA stepsB b0 sargs0 kb0 bEnd sargsEnd slots16 blkChecks = true) :
    ∃ bMid sMid kbMid kbEnd,
      runKScript passA stepsA b0 sargs0 kb0 = some (bMid, sMid, kbMid) ∧
      runKScript passB stepsB bMid sMid kbMid = some (bEnd, sargsEnd, kbEnd) ∧
      kbEnd.clob.all (fun p => inScratchRange p.1 p.2) = true ∧
      allDisjoint kbEnd.clob 2608 2176 = true ∧
      allDisjoint kbEnd.clob 24768 32 = true ∧
      slots16.all (fun p => lookupNat kbEnd.cache16 p.1 == some p.2) = true ∧
      blkChecks.all (fun p => checkKBufBlock kbEnd initStateOf 100 p.1 p.2) = true := by
  unfold checkRefillCore at h
  cases hA : runKScript passA stepsA b0 sargs0 kb0 with
  | none => rw [hA] at h; cases h
  | some qA =>
    rcases qA with ⟨bMid, sMid, kbMid⟩
    rw [hA] at h; dsimp only at h
    cases hB : runKScript passB stepsB bMid sMid kbMid with
    | none => rw [hB] at h; cases h
    | some qB =>
      rcases qB with ⟨b', s', kb'⟩
      rw [hB] at h; dsimp only at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hClob⟩, hNoPoly⟩, hNoCnt⟩, hSlots⟩, hBlks⟩
      exact ⟨bMid, sMid, kbMid, kb', rfl, hB, hClob, hNoPoly, hNoCnt, hSlots, hBlks⟩

private def checkRefillCoreFE (passA passB : List KSymVal) (stepsA stepsB : List KScriptStep)
    (b0 : BlockId) (sargs0 : List KSymVal) (kb0 : FlatKBuf)
    (bEnd : BlockId) (sargsEnd : List KSymVal)
    (slots16 : List (Nat × K128)) (blkChecks : List (Nat × Nat)) : Bool :=
  match runKScriptFE passA stepsA b0 sargs0 (FlatKBufFast.ofFlatKBuf kb0) with
  | none => false
  | some (bMid, sMid, bfMid) =>
    match runKScriptFE passB stepsB bMid sMid bfMid with
    | none => false
    | some (b', s', bf') =>
      b' == bEnd && s' == sargsEnd &&
      bf'.clob.all (fun p => inScratchRange p.1 p.2) &&
      allDisjoint bf'.clob 2608 2176 && allDisjoint bf'.clob 24768 32 &&
      slots16.all (fun p => Nat.beq (Nat.land p.1 7) 0 && bf'.cache16.get? (Nat.shiftRight p.1 3) == some p.2) &&
      blkChecks.all (fun p => checkKBufBlockFE bf' initStateOf 100 p.1 p.2)

private theorem checkRefillCore_of_FE {passA passB : List KSymVal} {stepsA stepsB : List KScriptStep}
    {b0 : BlockId} {sargs0 : List KSymVal} {kb0 : FlatKBuf}
    {bEnd : BlockId} {sargsEnd : List KSymVal}
    {slots16 : List (Nat × K128)} {blkChecks : List (Nat × Nat)}
    (hAl16 : kAllAligned8 kb0.cache16 = true) (hAl8 : kAllAligned8 kb0.cache8 = true)
    (hFE : checkRefillCoreFE passA passB stepsA stepsB b0 sargs0 kb0 bEnd sargsEnd slots16 blkChecks = true) :
    checkRefillCore passA passB stepsA stepsB b0 sargs0 kb0 bEnd sargsEnd slots16 blkChecks = true := by
  unfold checkRefillCoreFE at hFE
  cases hA : runKScriptFE passA stepsA b0 sargs0 (FlatKBufFast.ofFlatKBuf kb0) with
  | none => rw [hA] at hFE; cases hFE
  | some qA =>
      rcases qA with ⟨bMid, sMid, bfMid⟩; rw [hA] at hFE; dsimp only at hFE
      cases hB : runKScriptFE passB stepsB bMid sMid bfMid with
      | none => rw [hB] at hFE; cases hFE
      | some qB =>
          rcases qB with ⟨b', s', bf'⟩; rw [hB] at hFE; dsimp only at hFE
          simp only [Bool.and_eq_true] at hFE
          rcases hFE with ⟨⟨⟨⟨⟨⟨hEnd, hArgs⟩, hClob⟩, hNoP⟩, hNoC⟩, hS16⟩, hBlks⟩
          obtain ⟨kbMid, hOrigA, hEqA⟩ := runKScriptFE_to_orig (FlatKBufFast.equiv_ofFlatKBuf hAl16 hAl8) hA
          obtain ⟨kb', hOrigB, hEqB⟩ := runKScriptFE_to_orig hEqA hB
          unfold checkRefillCore; rw [hOrigA]; dsimp only; rw [hOrigB]; dsimp only
          simp only [Bool.and_eq_true]
          refine ⟨⟨⟨⟨⟨⟨hEnd, hArgs⟩, by rwa [← hEqB.2.2.2.2.1]⟩, by rwa [← hEqB.2.2.2.2.1]⟩,
            by rwa [← hEqB.2.2.2.2.1]⟩, ?_⟩, ?_⟩
          · rw [List.all_eq_true] at hS16 ⊢
            intro p hp; have hP := hS16 p hp
            simp only [Bool.and_eq_true, k_land7_eq_mod8] at hP
            rw [← hEqB.2.2.2.2.2.1 p.1 (Nat.eq_of_beq_eq_true hP.1)]; exact hP.2
          · rw [List.all_eq_true] at hBlks ⊢
            intro p hp; exact checkKBufBlockFE_sound hEqB (hBlks p hp)

private theorem b96_to_b110_chk :
    checkRefillCore kPassK7Syms kPassK8Syms
      [.brChain 1, .keccak 97 101 kencK7Cfg 0 50]
      [.brChain 2, .keccak 103 107 kencK8Cfg 25 75, .brChain 2]
      96 (b96ArgsK 0 25) (mkStackKBuf (b96KScrSlotsK 0 25) cntSym8)
      110 b110ArgsK b110KScrSlotsK refillBufBlockChecks = true :=
  checkRefillCore_of_FE (by rfl_kernel) (by rfl_kernel) (by rfl_kernel)

private def b89ArgsK : List KSymVal := .k64 (.add (.var 0) (.const 1#64)) :: b51TailK
private def b148ArgsK : List KSymVal := .k64 (.add (.var 0) (.const 1#64)) :: b110TailK

private def checkB89To95 : Bool :=
  let kbInit := [mkStackKBuf b51KScrSlotsK cntSym8, rcFlatKBuf]
  match stepKCondBrBlock mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap 89 b89ArgsK kbInit with
  | some (cb3, t3, ta3, f3, fa3, [kb89, kbRc]) =>
    t3 == 94 && f3 == 90 &&
    cb3 == .not (.uge64 (.var 4) (.const 256#64)) && kbRc == rcFlatKBuf &&
    kb89.clob.all (fun p => inScratchRange p.1 p.2) && allDisjoint kb89.clob 2608 2176 &&
    (b96KScrSlotsK 50 125).all (fun p => lookupNat kb89.cache16 p.1 == some p.2) &&
    checkClampCnt8 kb89 &&
    (match runKBrChain mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap 1 94 ta3 [kb89, rcFlatKBuf] with
     | some (b96a, s96a, kb94) => b96a == 96 && s96a == b96ArgsK 50 125 && kb94 == [kb89, rcFlatKBuf] | _ => false) &&
    (match stepKCondBrBlock mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap 90 fa3 [kb89, rcFlatKBuf] with
     | some (cb2, t2, ta2, f2, fa2, kb90) =>
       t2 == 95 && f2 == 91 &&
       cb2 == .not (.uge64 (.var 3) (.const 256#64)) && kb90 == [kb89, rcFlatKBuf] &&
       (match runKBrChain mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap 1 95 ta2 kb90 with
        | some (b96b, s96b, kb95a) => b96b == 96 && s96b == b96ArgsK 50 125 && kb95a == [kb89, rcFlatKBuf] | _ => false) &&
       (match stepKCondBrBlock mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap 91 fa2 kb90 with
        | some (cb1, t1, ta1, f1, fa1, kb91) =>
          t1 == 95 && f1 == 92 &&
          cb1 == .not (.uge64 (.var 2) (.const 256#64)) && kb91 == [kb89, rcFlatKBuf] &&
          (match runKBrChain mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap 1 95 ta1 kb91 with
           | some (b96c, s96c, kb95b) => b96c == 96 && s96c == b96ArgsK 50 125 && kb95b == [kb89, rcFlatKBuf] | _ => false) &&
          (match stepKCondBrBlock mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap 92 fa1 kb91 with
           | some (cb0, t0, ta0, f0, fa0, kb92) =>
             t0 == 152 && f0 == 93 &&
             cb0 == .and (.uge64 (.var 1) (.const 255#64)) (.not (.eq64 (.sub (.var 1) (.const 255#64)) (.const 0#64))) &&
             ta0 == b152ArgsK && kb92 == [kb89, rcFlatKBuf] &&
             (match runKBrChain mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap 1 93 fa0 kb92 with
              | some (b96d, s96d, kb93) => b96d == 96 && s96d == b96ArgsK 50 125 && kb93 == [kb89, rcFlatKBuf] | _ => false)
           | _ => false)
        | _ => false)
     | _ => false)
  | _ => false

private def checkB148To151 : Bool :=
  let kbInit := [mkStackKBuf b110KScrSlotsK cntSym8, rcFlatKBuf]
  match stepKCondBrBlock mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap 148 b148ArgsK kbInit with
  | some (cb3, t3, ta3, f3, fa3, [kb148, kbRc]) =>
    t3 == 96 && f3 == 149 &&
    cb3 == .not (.uge64 (.var 4) (.const 256#64)) && ta3 == b96ArgsK 50 75 && kbRc == rcFlatKBuf &&
    kb148.clob.all (fun p => inScratchRange p.1 p.2) && allDisjoint kb148.clob 2608 2176 &&
    (b96KScrSlotsK 50 75).all (fun p => lookupNat kb148.cache16 p.1 == some p.2) &&
    checkClampCnt8 kb148 &&
    (match stepKCondBrBlock mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap 149 fa3 [kb148, rcFlatKBuf] with
     | some (cb2, t2, ta2, f2, fa2, kb149) =>
       t2 == 96 && f2 == 150 &&
       cb2 == .not (.uge64 (.var 3) (.const 256#64)) && ta2 == b96ArgsK 50 75 && kb149 == [kb148, rcFlatKBuf] &&
       (match stepKCondBrBlock mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap 150 fa2 kb149 with
        | some (cb1, t1, ta1, f1, fa1, kb150) =>
          t1 == 96 && f1 == 151 &&
          cb1 == .not (.uge64 (.var 2) (.const 256#64)) && ta1 == b96ArgsK 50 75 && kb150 == [kb148, rcFlatKBuf] &&
          (match stepKCondBrBlock mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap 151 fa1 kb150 with
           | some (cb0, t0, ta0, f0, fa0, kb151) =>
             t0 == 96 && f0 == 152 &&
             cb0 == .not (.and (.uge64 (.var 1) (.const 255#64)) (.not (.eq64 (.sub (.var 1) (.const 255#64)) (.const 0#64)))) &&
             ta0 == b96ArgsK 50 75 && fa0 == b152ArgsK && kb151 == [kb148, rcFlatKBuf]
           | _ => false)
        | _ => false)
     | _ => false)
  | _ => false

private def b12ArgsK : List KSymVal :=
  [ .k64 (.add (.var 0) (.const 1#64)), .ptr 0 2608, .ptr 1 0,
    .ptr 0 27080, .ptr 0 33056, .ptr 0 24768, .k64 (.const 544#64) ]

private def b13ArgsK (rExpr : K64) : List KSymVal :=
  [ .k64 rExpr, .ptr 0 2608, .ptr 1 0, .ptr 0 26816, .ptr 0 26827,
    .ptr 0 27080, .ptr 0 33056, .ptr 0 24768, .k64 (.const 256#64), .k64 (.const 544#64) ]

private def noStoreOps (ops : List Op) : Bool :=
  ops.all fun | .store _ _ _ => false | _ => true

private theorem stepKOps_noStore_preserves {symMap : SymId → Option KSymVal} {allocaMap : AllocaId → Option KSymVal} :
    ∀ (ops : List Op) {se se' : List KSymVal} {kbs kbs' : List FlatKBuf},
      noStoreOps ops = true → stepKOps symMap allocaMap ops se kbs = some (se', kbs') → kbs' = kbs
  | [], _, _, _, _, _, h => by cases h; rfl
  | op :: rest, se, se', kbs, kbs', hNS, h => by
      simp only [noStoreOps, List.all_cons, Bool.and_eq_true] at hNS
      simp only [stepKOps] at h
      cases h1 : stepKOp symMap allocaMap op se kbs with
      | none => simp only [h1] at h; cases h
      | some p =>
          rcases p with ⟨se1, kbs1⟩; simp only [h1, Option.bind_some] at h
          have hEq1 : kbs1 = kbs := by
            cases op with
            | store _ _ _ => cases hNS.1
            | pure _ _ => simp only [stepKOp, Option.map_eq_some_iff, Prod.mk.injEq] at h1; rcases h1 with ⟨_, _, _, rfl⟩; rfl
            | isaRaw _ _ => simp only [stepKOp, Option.map_eq_some_iff, Prod.mk.injEq] at h1; rcases h1 with ⟨_, _, _, rfl⟩; rfl
            | load _ addr =>
                simp only [stepKOp] at h1
                cases hG : kEnvGet se addr with
                | ptr _ _ => simp only [hG, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h1; rcases h1 with ⟨_, _, _, _, _, rfl⟩; rfl
                | _ => simp only [hG] at h1; cases h1
            | _ => simp only [stepKOp] at h1; cases h1
          subst hEq1
          exact stepKOps_noStore_preserves rest hNS.2 h

private def stepKBrNoStoreFE (b : BlockId) (sargs : List KSymVal) (bfs : List FlatKBufFast) :
    Option (BlockId × List KSymVal) :=
  (mlkemV5KyberEnc_l1.blocks[b]?).bind fun blk =>
    if noStoreOps blk.ops then
      (stepKOpsFE kencSymMap kencAllocaMap blk.ops (KChunkEnv.ofArgs sargs) bfs).bind fun (fe', _) =>
        match blk.term with | .br tgt argVars => some (tgt, argVars.map (kEnvGetFE fe')) | _ => none
    else none

private theorem stepKBrNoStoreFE_sound {b nb : BlockId} {sargs nArgs : List KSymVal}
    {bfs : List FlatKBufFast} {kbs : List FlatKBuf}
    (hB : FlatKBufsFastEquiv bfs kbs)
    (h : stepKBrNoStoreFE b sargs bfs = some (nb, nArgs)) :
    runKBrChain mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap 1 b sargs kbs = some (nb, nArgs, kbs) := by
  unfold stepKBrNoStoreFE at h
  cases hBlk : mlkemV5KyberEnc_l1.blocks[b]? with
  | none => rw [hBlk] at h; cases h
  | some blk =>
      simp only [hBlk, Option.bind_some] at h
      cases hNS : noStoreOps blk.ops with
      | false => simp only [hNS, Bool.false_eq_true, ↓reduceIte] at h; cases h
      | true =>
          simp only [hNS, ↓reduceIte] at h
          have hOps := stepKOpsFE_eq (symMap := kencSymMap) (allocaMap := kencAllocaMap) blk.ops (KChunkEnv.toList_ofArgs sargs) hB
          cases hF : stepKOpsFE kencSymMap kencAllocaMap blk.ops (KChunkEnv.ofArgs sargs) bfs with
          | none => simp only [hF] at h; cases h
          | some pF =>
              rcases pF with ⟨fe', bfs'⟩; simp only [hF, Option.bind_some] at h
              cases hS : stepKOps kencSymMap kencAllocaMap blk.ops sargs.reverse kbs with
              | none => simp only [hF, hS] at hOps
              | some pS =>
                  rcases pS with ⟨se', kbs'⟩; simp only [hF, hS] at hOps
                  rcases hOps with ⟨rfl, _⟩
                  have hKbsEq := stepKOps_noStore_preserves blk.ops hNS hS
                  subst hKbsEq
                  cases hT : blk.term with
                  | br tgt argVars =>
                      simp only [hT, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      simp only [runKBrChain, stepKBrBlock, hBlk, hS, hT, Option.bind_some, kEnvGetFE_map_eq]
                  | _ => simp only [hT] at h; cases h

private def stepKCondBrNoStoreFE (b : BlockId) (sargs : List KSymVal) (bfs : List FlatKBufFast) :
    Option (KBool × BlockId × List KSymVal × BlockId × List KSymVal) :=
  (mlkemV5KyberEnc_l1.blocks[b]?).bind fun blk =>
    if noStoreOps blk.ops then
      (stepKOpsFE kencSymMap kencAllocaMap blk.ops (KChunkEnv.ofArgs sargs) bfs).bind fun (fe', _) =>
        match blk.term with
        | .condBr cVar tBid tArgs fBid fArgs =>
            match kEnvGetFE fe' cVar with
            | .kBool cb => some (cb, tBid, tArgs.map (kEnvGetFE fe'), fBid, fArgs.map (kEnvGetFE fe'))
            | _ => none
        | _ => none
    else none

private theorem stepKCondBrNoStoreFE_sound {b tb fb : BlockId} {cb : KBool} {sargs ta fa : List KSymVal}
    {bfs : List FlatKBufFast} {kbs : List FlatKBuf}
    (hB : FlatKBufsFastEquiv bfs kbs)
    (h : stepKCondBrNoStoreFE b sargs bfs = some (cb, tb, ta, fb, fa)) :
    stepKCondBrBlock mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap b sargs kbs = some (cb, tb, ta, fb, fa, kbs) := by
  unfold stepKCondBrNoStoreFE at h
  cases hBlk : mlkemV5KyberEnc_l1.blocks[b]? with
  | none => rw [hBlk] at h; cases h
  | some blk =>
      simp only [hBlk, Option.bind_some] at h
      cases hNS : noStoreOps blk.ops with
      | false => simp only [hNS, Bool.false_eq_true, ↓reduceIte] at h; cases h
      | true =>
          simp only [hNS, ↓reduceIte] at h
          have hOps := stepKOpsFE_eq (symMap := kencSymMap) (allocaMap := kencAllocaMap) blk.ops (KChunkEnv.toList_ofArgs sargs) hB
          cases hF : stepKOpsFE kencSymMap kencAllocaMap blk.ops (KChunkEnv.ofArgs sargs) bfs with
          | none => simp only [hF] at h; cases h
          | some pF =>
              rcases pF with ⟨fe', bfs'⟩; simp only [hF, Option.bind_some] at h
              cases hS : stepKOps kencSymMap kencAllocaMap blk.ops sargs.reverse kbs with
              | none => simp only [hF, hS] at hOps
              | some pS =>
                  rcases pS with ⟨se', kbs'⟩; simp only [hF, hS] at hOps
                  rcases hOps with ⟨rfl, _⟩
                  have hKbsEq := stepKOps_noStore_preserves blk.ops hNS hS
                  subst hKbsEq
                  cases hT : blk.term with
                  | condBr cVar tBid tArgs fBid fArgs =>
                      simp only [hT] at h
                      rw [kEnvGetFE_eq (senv := fe'.toList) rfl cVar] at h
                      cases hC : kEnvGet fe'.toList cVar with
                      | kBool cb0 =>
                          simp only [hC, Option.some.injEq, Prod.mk.injEq] at h
                          rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
                          simp only [stepKCondBrBlock, hBlk, hS, hT, hC, Option.bind_some, kEnvGetFE_map_eq]
                      | _ => simp only [hC] at h; cases h
                  | _ => simp only [hT] at h; cases h

private def checkClampCnt8FE (bf : FlatKBufFast) : Bool :=
  bf.cache8.get? (Nat.shiftRight 24768 3) == some (.clamp256 (.var 1)) &&
  bf.cache8.get? (Nat.shiftRight 24776 3) == some (.clamp256 (.var 2)) &&
  bf.cache8.get? (Nat.shiftRight 24784 3) == some (.clamp256 (.var 3)) &&
  bf.cache8.get? (Nat.shiftRight 24792 3) == some (.clamp256 (.var 4))

private theorem checkClampCnt8FE_sound {bf : FlatKBufFast} {kb : FlatKBuf} (hEq : bf.Equiv kb)
    (h : checkClampCnt8FE bf = true) : checkClampCnt8 kb = true := by
  unfold checkClampCnt8FE at h; unfold checkClampCnt8
  simp only [Bool.and_eq_true] at h ⊢
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rwa [← hEq.2.2.2.2.2.2 24768 rfl]
  · rwa [← hEq.2.2.2.2.2.2 24776 rfl]
  · rwa [← hEq.2.2.2.2.2.2 24784 rfl]
  · rwa [← hEq.2.2.2.2.2.2 24792 rfl]

private def checkB18FE : Bool :=
  let bfIn := updateKBufFastAfterKeccak (FlatKBufFast.ofFlatKBuf (mkStackKBuf b14InitKScr cntZero8)) kencK1Cfg 0
  match runKBrChainFE kencSymMap kencAllocaMap 1 18 (kExitK kPassRowSyms 0 kencK1Cfg) [bfIn, rcFlatKBufFast] with
  | some (b', sargs', [bf0', bf1']) =>
    b' == 19 && sargs' == b18K2ParamsK && rcFlatKBufFastEq bf1' &&
    bf0'.clob.all (fun p => inScratchRange p.1 p.2) &&
    allDisjoint bf0'.clob 2608 2176 && allDisjoint bf0'.clob 24768 32 &&
    bf0'.cache16.get? (Nat.shiftRight 1504 3) == some (.const 0#128) &&
    bf0'.cache16.get? (Nat.shiftRight 1536 3) == some (.const 0#128) &&
    bf0'.cache16.get? (Nat.shiftRight 1920 3) == some (.ins64 b18BitK b18BslK) &&
    let bfPost := updateKBufFastAfterKeccak bf0' kencK2Cfg 75
    b22KScrSlotsK.all (fun p => Nat.beq (Nat.land p.1 7) 0 && bfPost.cache16.get? (Nat.shiftRight p.1 3) == some p.2)
  | _ => false

private theorem b18_chk_fe : checkB18FE = true := by rfl_kernel

private theorem checkB18FE_sound (h : checkB18FE = true) :
    ∃ kb18,
      runKBrChain mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap 1 18
        (kExitK kPassRowSyms 0 kencK1Cfg) [b18InKBuf, rcFlatKBuf] = some (19, b18K2ParamsK, [kb18, rcFlatKBuf]) ∧
      kb18.clob.all (fun p => inScratchRange p.1 p.2) = true ∧
      allDisjoint kb18.clob 2608 2176 = true ∧ allDisjoint kb18.clob 24768 32 = true ∧
      lookupNat kb18.cache16 1504 = some (.const 0#128) ∧
      lookupNat kb18.cache16 1536 = some (.const 0#128) ∧
      lookupNat kb18.cache16 1920 = some (.ins64 b18BitK b18BslK) ∧
      b22KScrSlotsK.all (fun p => lookupNat (updateKBufAfterKeccak kb18 kencK2Cfg 75).cache16 p.1 == some p.2) = true := by
  unfold checkB18FE at h; dsimp only at h
  cases hF : runKBrChainFE kencSymMap kencAllocaMap 1 18 (kExitK kPassRowSyms 0 kencK1Cfg)
      [updateKBufFastAfterKeccak (FlatKBufFast.ofFlatKBuf (mkStackKBuf b14InitKScr cntZero8)) kencK1Cfg 0, rcFlatKBufFast] with
  | none => rw [hF] at h; cases h
  | some q =>
      rcases q with ⟨bq, sq, bfq⟩; rw [hF] at h
      cases bfq with | nil => cases h | cons bf0' r1 =>
      cases r1 with | nil => cases h | cons bf1' r2 =>
      cases r2 with | cons _ _ => cases h | nil =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hRc⟩, hClob⟩, hNoP⟩, hNoC⟩, h1504⟩, h1536⟩, h1920⟩, hPost⟩
      have hEqIn : FlatKBufsFastEquiv
          [updateKBufFastAfterKeccak (FlatKBufFast.ofFlatKBuf (mkStackKBuf b14InitKScr cntZero8)) kencK1Cfg 0, rcFlatKBufFast]
          [b18InKBuf, rcFlatKBuf] :=
        List.Forall₂.cons
          (updateKBufFastAfterKeccak_equiv (FlatKBufFast.equiv_ofFlatKBuf (by rfl_kernel) (by rfl_kernel))
            (by rfl_kernel) (by rfl_kernel))
          (List.Forall₂.cons rcFlatKBufFast_equiv List.Forall₂.nil)
      obtain ⟨kbsS, hS, hBEq⟩ := runKBrChainFE_to_orig hEqIn hF
      rcases hBEq with _ | @⟨_, kb18, _, _, hEq0, hR1⟩
      rcases hR1 with _ | @⟨_, kbRc, _, _, _, hNil⟩; cases hNil
      have hRcEq := runKBrChain_preserves_rc_eq hS; subst hRcEq
      have hEqPost := updateKBufFastAfterKeccak_equiv hEq0 (kcfg := kencK2Cfg) (outOff := 75) (by rfl_kernel) (by rfl_kernel)
      refine ⟨kb18, hS, by rwa [← hEq0.2.2.2.2.1], by rwa [← hEq0.2.2.2.2.1], by rwa [← hEq0.2.2.2.2.1],
        by rw [← hEq0.2.2.2.2.2.1 1504 rfl]; exact h1504,
        by rw [← hEq0.2.2.2.2.2.1 1536 rfl]; exact h1536,
        by rw [← hEq0.2.2.2.2.2.1 1920 rfl]; exact h1920, ?_⟩
      rw [List.all_eq_true] at hPost ⊢; intro p hp
      have hP := hPost p hp; simp only [Bool.and_eq_true, k_land7_eq_mod8] at hP
      rw [← hEqPost.2.2.2.2.2.1 p.1 (Nat.eq_of_beq_eq_true hP.1)]; exact hP.2

private def checkB89To95FE : Bool :=
  let bfInit := [FlatKBufFast.ofFlatKBuf (mkStackKBuf b51KScrSlotsK cntSym8), rcFlatKBufFast]
  match stepKCondBrBlockFE kencSymMap kencAllocaMap 89 b89ArgsK bfInit with
  | some (cb3, t3, ta3, f3, fa3, [bf89, bfRc]) =>
    t3 == 94 && f3 == 90 &&
    cb3 == .not (.uge64 (.var 4) (.const 256#64)) && rcFlatKBufFastEq bfRc &&
    bf89.clob.all (fun p => inScratchRange p.1 p.2) && allDisjoint bf89.clob 2608 2176 &&
    (b96KScrSlotsK 50 125).all (fun p => Nat.beq (Nat.land p.1 7) 0 && bf89.cache16.get? (Nat.shiftRight p.1 3) == some p.2) &&
    checkClampCnt8FE bf89 &&
    (match stepKBrNoStoreFE 94 ta3 [bf89, rcFlatKBufFast] with
     | some (b96a, s96a) => b96a == 96 && s96a == b96ArgsK 50 125 | _ => false) &&
    (match stepKCondBrNoStoreFE 90 fa3 [bf89, rcFlatKBufFast] with
     | some (cb2, t2, ta2, f2, fa2) =>
       t2 == 95 && f2 == 91 && cb2 == .not (.uge64 (.var 3) (.const 256#64)) &&
       (match stepKBrNoStoreFE 95 ta2 [bf89, rcFlatKBufFast] with
        | some (b96b, s96b) => b96b == 96 && s96b == b96ArgsK 50 125 | _ => false) &&
       (match stepKCondBrNoStoreFE 91 fa2 [bf89, rcFlatKBufFast] with
        | some (cb1, t1, ta1, f1, fa1) =>
          t1 == 95 && f1 == 92 && cb1 == .not (.uge64 (.var 2) (.const 256#64)) &&
          (match stepKBrNoStoreFE 95 ta1 [bf89, rcFlatKBufFast] with
           | some (b96c, s96c) => b96c == 96 && s96c == b96ArgsK 50 125 | _ => false) &&
          (match stepKCondBrNoStoreFE 92 fa1 [bf89, rcFlatKBufFast] with
           | some (cb0, t0, ta0, f0, fa0) =>
             t0 == 152 && f0 == 93 &&
             cb0 == .and (.uge64 (.var 1) (.const 255#64)) (.not (.eq64 (.sub (.var 1) (.const 255#64)) (.const 0#64))) &&
             ta0 == b152ArgsK &&
             (match stepKBrNoStoreFE 93 fa0 [bf89, rcFlatKBufFast] with
              | some (b96d, s96d) => b96d == 96 && s96d == b96ArgsK 50 125 | _ => false)
           | _ => false)
        | _ => false)
     | _ => false)
  | _ => false

private theorem b89_to_b95_chk_fe : checkB89To95FE = true := by rfl_kernel

private theorem checkB89To95FE_sound (h : checkB89To95FE = true) :
    ∃ ta3 fa3 ta2 fa2 ta1 fa1 fa0 kb89,
      stepKCondBrBlock mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap 89 b89ArgsK [mkStackKBuf b51KScrSlotsK cntSym8, rcFlatKBuf] =
        some (.not (.uge64 (.var 4) (.const 256#64)), 94, ta3, 90, fa3, [kb89, rcFlatKBuf]) ∧
      kb89.clob.all (fun p => inScratchRange p.1 p.2) = true ∧
      allDisjoint kb89.clob 2608 2176 = true ∧
      (b96KScrSlotsK 50 125).all (fun p => lookupNat kb89.cache16 p.1 == some p.2) = true ∧
      checkClampCnt8 kb89 = true ∧
      runKBrChain mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap 1 94 ta3 [kb89, rcFlatKBuf] = some (96, b96ArgsK 50 125, [kb89, rcFlatKBuf]) ∧
      stepKCondBrBlock mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap 90 fa3 [kb89, rcFlatKBuf] =
        some (.not (.uge64 (.var 3) (.const 256#64)), 95, ta2, 91, fa2, [kb89, rcFlatKBuf]) ∧
      runKBrChain mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap 1 95 ta2 [kb89, rcFlatKBuf] = some (96, b96ArgsK 50 125, [kb89, rcFlatKBuf]) ∧
      stepKCondBrBlock mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap 91 fa2 [kb89, rcFlatKBuf] =
        some (.not (.uge64 (.var 2) (.const 256#64)), 95, ta1, 92, fa1, [kb89, rcFlatKBuf]) ∧
      runKBrChain mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap 1 95 ta1 [kb89, rcFlatKBuf] = some (96, b96ArgsK 50 125, [kb89, rcFlatKBuf]) ∧
      stepKCondBrBlock mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap 92 fa1 [kb89, rcFlatKBuf] =
        some (.and (.uge64 (.var 1) (.const 255#64)) (.not (.eq64 (.sub (.var 1) (.const 255#64)) (.const 0#64))),
          152, b152ArgsK, 93, fa0, [kb89, rcFlatKBuf]) ∧
      runKBrChain mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap 1 93 fa0 [kb89, rcFlatKBuf] = some (96, b96ArgsK 50 125, [kb89, rcFlatKBuf]) := by
  unfold checkB89To95FE at h; dsimp only at h
  cases h89F : stepKCondBrBlockFE kencSymMap kencAllocaMap 89 b89ArgsK [FlatKBufFast.ofFlatKBuf (mkStackKBuf b51KScrSlotsK cntSym8), rcFlatKBufFast] with
  | none => rw [h89F] at h; cases h
  | some q89 =>
      rcases q89 with ⟨cb3, t3, ta3, f3, fa3, bfs89⟩; rw [h89F] at h
      cases bfs89 with | nil => cases h | cons bf89 r1 =>
      cases r1 with | nil => cases h | cons bfRc r2 =>
      cases r2 with | cons _ _ => cases h | nil =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hRc⟩, hClob⟩, hNoP⟩, hSlots⟩, hClamp⟩, hR94⟩, hR90⟩
      have hEqIn : FlatKBufsFastEquiv [FlatKBufFast.ofFlatKBuf (mkStackKBuf b51KScrSlotsK cntSym8), rcFlatKBufFast]
          [mkStackKBuf b51KScrSlotsK cntSym8, rcFlatKBuf] :=
        List.Forall₂.cons (FlatKBufFast.equiv_ofFlatKBuf (by rfl_kernel) (by rfl_kernel))
          (List.Forall₂.cons rcFlatKBufFast_equiv List.Forall₂.nil)
      obtain ⟨kbsS, h89S, hBEq⟩ := stepKCondBrBlockFE_to_orig hEqIn h89F
      rcases hBEq with _ | @⟨_, kb89, _, _, hEq89, hR1⟩
      rcases hR1 with _ | @⟨_, kbRc, _, _, _, hNil⟩; cases hNil
      have hRcEq := stepKCondBrBlock_preserves_rc_eq h89S; subst hRcEq
      have hEqPair : FlatKBufsFastEquiv [bf89, rcFlatKBufFast] [kb89, rcFlatKBuf] :=
        List.Forall₂.cons hEq89 (List.Forall₂.cons rcFlatKBufFast_equiv List.Forall₂.nil)
      cases h94 : stepKBrNoStoreFE 94 ta3 [bf89, rcFlatKBufFast] with | none => rw [h94] at hR94; cases hR94 | some p94 =>
      rcases p94 with ⟨b96a, s96a⟩; rw [h94] at hR94; simp only [Bool.and_eq_true, beq_iff_eq] at hR94; rcases hR94 with ⟨rfl, rfl⟩
      cases h90 : stepKCondBrNoStoreFE 90 fa3 [bf89, rcFlatKBufFast] with | none => rw [h90] at hR90; cases hR90 | some p90 =>
      rcases p90 with ⟨cb2, t2, ta2, f2, fa2⟩; rw [h90] at hR90; simp only [Bool.and_eq_true, beq_iff_eq] at hR90
      rcases hR90 with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hR95a⟩, hR91⟩
      cases h95a : stepKBrNoStoreFE 95 ta2 [bf89, rcFlatKBufFast] with | none => rw [h95a] at hR95a; cases hR95a | some p95a =>
      rcases p95a with ⟨b96b, s96b⟩; rw [h95a] at hR95a; simp only [Bool.and_eq_true, beq_iff_eq] at hR95a; rcases hR95a with ⟨rfl, rfl⟩
      cases h91 : stepKCondBrNoStoreFE 91 fa2 [bf89, rcFlatKBufFast] with | none => rw [h91] at hR91; cases hR91 | some p91 =>
      rcases p91 with ⟨cb1, t1, ta1, f1, fa1⟩; rw [h91] at hR91; simp only [Bool.and_eq_true, beq_iff_eq] at hR91
      rcases hR91 with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hR95b⟩, hR92⟩
      cases h95b : stepKBrNoStoreFE 95 ta1 [bf89, rcFlatKBufFast] with | none => rw [h95b] at hR95b; cases hR95b | some p95b =>
      rcases p95b with ⟨b96c, s96c⟩; rw [h95b] at hR95b; simp only [Bool.and_eq_true, beq_iff_eq] at hR95b; rcases hR95b with ⟨rfl, rfl⟩
      cases h92 : stepKCondBrNoStoreFE 92 fa1 [bf89, rcFlatKBufFast] with | none => rw [h92] at hR92; cases hR92 | some p92 =>
      rcases p92 with ⟨cb0, t0, ta0, f0, fa0⟩; rw [h92] at hR92; simp only [Bool.and_eq_true, beq_iff_eq] at hR92
      rcases hR92 with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hR93⟩
      cases h93 : stepKBrNoStoreFE 93 fa0 [bf89, rcFlatKBufFast] with | none => rw [h93] at hR93; cases hR93 | some p93 =>
      rcases p93 with ⟨b96d, s96d⟩; rw [h93] at hR93; simp only [Bool.and_eq_true, beq_iff_eq] at hR93; rcases hR93 with ⟨rfl, rfl⟩
      refine ⟨ta3, fa3, ta2, fa2, ta1, fa1, fa0, kb89, h89S, by rwa [← hEq89.2.2.2.2.1], by rwa [← hEq89.2.2.2.2.1], ?_,
        checkClampCnt8FE_sound hEq89 hClamp,
        stepKBrNoStoreFE_sound hEqPair h94, stepKCondBrNoStoreFE_sound hEqPair h90,
        stepKBrNoStoreFE_sound hEqPair h95a, stepKCondBrNoStoreFE_sound hEqPair h91,
        stepKBrNoStoreFE_sound hEqPair h95b, stepKCondBrNoStoreFE_sound hEqPair h92,
        stepKBrNoStoreFE_sound hEqPair h93⟩
      rw [List.all_eq_true] at hSlots ⊢; intro p hp
      have hP := hSlots p hp; simp only [Bool.and_eq_true, k_land7_eq_mod8] at hP
      rw [← hEq89.2.2.2.2.2.1 p.1 (Nat.eq_of_beq_eq_true hP.1)]; exact hP.2

private def checkB148To151FE : Bool :=
  let bfInit := [FlatKBufFast.ofFlatKBuf (mkStackKBuf b110KScrSlotsK cntSym8), rcFlatKBufFast]
  match stepKCondBrBlockFE kencSymMap kencAllocaMap 148 b148ArgsK bfInit with
  | some (cb3, t3, ta3, f3, fa3, [bf148, bfRc]) =>
    t3 == 96 && f3 == 149 &&
    cb3 == .not (.uge64 (.var 4) (.const 256#64)) && ta3 == b96ArgsK 50 75 && rcFlatKBufFastEq bfRc &&
    bf148.clob.all (fun p => inScratchRange p.1 p.2) && allDisjoint bf148.clob 2608 2176 &&
    (b96KScrSlotsK 50 75).all (fun p => Nat.beq (Nat.land p.1 7) 0 && bf148.cache16.get? (Nat.shiftRight p.1 3) == some p.2) &&
    checkClampCnt8FE bf148 &&
    (match stepKCondBrNoStoreFE 149 fa3 [bf148, rcFlatKBufFast] with
     | some (cb2, t2, ta2, f2, fa2) =>
       t2 == 96 && f2 == 150 && cb2 == .not (.uge64 (.var 3) (.const 256#64)) && ta2 == b96ArgsK 50 75 &&
       (match stepKCondBrNoStoreFE 150 fa2 [bf148, rcFlatKBufFast] with
        | some (cb1, t1, ta1, f1, fa1) =>
          t1 == 96 && f1 == 151 && cb1 == .not (.uge64 (.var 2) (.const 256#64)) && ta1 == b96ArgsK 50 75 &&
          (match stepKCondBrNoStoreFE 151 fa1 [bf148, rcFlatKBufFast] with
           | some (cb0, t0, ta0, f0, fa0) =>
             t0 == 96 && f0 == 152 &&
             cb0 == .not (.and (.uge64 (.var 1) (.const 255#64)) (.not (.eq64 (.sub (.var 1) (.const 255#64)) (.const 0#64)))) &&
             ta0 == b96ArgsK 50 75 && fa0 == b152ArgsK
           | _ => false)
        | _ => false)
     | _ => false)
  | _ => false

private theorem b148_to_b151_chk_fe : checkB148To151FE = true := by rfl_kernel

private theorem checkB148To151FE_sound (h : checkB148To151FE = true) :
    ∃ fa3 fa2 fa1 kb148,
      stepKCondBrBlock mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap 148 b148ArgsK [mkStackKBuf b110KScrSlotsK cntSym8, rcFlatKBuf] =
        some (.not (.uge64 (.var 4) (.const 256#64)), 96, b96ArgsK 50 75, 149, fa3, [kb148, rcFlatKBuf]) ∧
      kb148.clob.all (fun p => inScratchRange p.1 p.2) = true ∧
      allDisjoint kb148.clob 2608 2176 = true ∧
      (b96KScrSlotsK 50 75).all (fun p => lookupNat kb148.cache16 p.1 == some p.2) = true ∧
      checkClampCnt8 kb148 = true ∧
      stepKCondBrBlock mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap 149 fa3 [kb148, rcFlatKBuf] =
        some (.not (.uge64 (.var 3) (.const 256#64)), 96, b96ArgsK 50 75, 150, fa2, [kb148, rcFlatKBuf]) ∧
      stepKCondBrBlock mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap 150 fa2 [kb148, rcFlatKBuf] =
        some (.not (.uge64 (.var 2) (.const 256#64)), 96, b96ArgsK 50 75, 151, fa1, [kb148, rcFlatKBuf]) ∧
      stepKCondBrBlock mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap 151 fa1 [kb148, rcFlatKBuf] =
        some (.not (.and (.uge64 (.var 1) (.const 255#64)) (.not (.eq64 (.sub (.var 1) (.const 255#64)) (.const 0#64)))),
          96, b96ArgsK 50 75, 152, b152ArgsK, [kb148, rcFlatKBuf]) := by
  unfold checkB148To151FE at h; dsimp only at h
  cases h148F : stepKCondBrBlockFE kencSymMap kencAllocaMap 148 b148ArgsK [FlatKBufFast.ofFlatKBuf (mkStackKBuf b110KScrSlotsK cntSym8), rcFlatKBufFast] with
  | none => rw [h148F] at h; cases h
  | some q148 =>
      rcases q148 with ⟨cb3, t3, ta3, f3, fa3, bfs148⟩; rw [h148F] at h
      cases bfs148 with | nil => cases h | cons bf148 r1 =>
      cases r1 with | nil => cases h | cons bfRc r2 =>
      cases r2 with | cons _ _ => cases h | nil =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hRc⟩, hClob⟩, hNoP⟩, hSlots⟩, hClamp⟩, hR149⟩
      have hEqIn : FlatKBufsFastEquiv [FlatKBufFast.ofFlatKBuf (mkStackKBuf b110KScrSlotsK cntSym8), rcFlatKBufFast]
          [mkStackKBuf b110KScrSlotsK cntSym8, rcFlatKBuf] :=
        List.Forall₂.cons (FlatKBufFast.equiv_ofFlatKBuf (by rfl_kernel) (by rfl_kernel))
          (List.Forall₂.cons rcFlatKBufFast_equiv List.Forall₂.nil)
      obtain ⟨kbsS, h148S, hBEq⟩ := stepKCondBrBlockFE_to_orig hEqIn h148F
      rcases hBEq with _ | @⟨_, kb148, _, _, hEq148, hR1⟩
      rcases hR1 with _ | @⟨_, kbRc, _, _, _, hNil⟩; cases hNil
      have hRcEq := stepKCondBrBlock_preserves_rc_eq h148S; subst hRcEq
      have hEqPair : FlatKBufsFastEquiv [bf148, rcFlatKBufFast] [kb148, rcFlatKBuf] :=
        List.Forall₂.cons hEq148 (List.Forall₂.cons rcFlatKBufFast_equiv List.Forall₂.nil)
      cases h149 : stepKCondBrNoStoreFE 149 fa3 [bf148, rcFlatKBufFast] with | none => rw [h149] at hR149; cases hR149 | some p149 =>
      rcases p149 with ⟨cb2, t2, ta2, f2, fa2⟩; rw [h149] at hR149; simp only [Bool.and_eq_true, beq_iff_eq] at hR149
      rcases hR149 with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hR150⟩
      cases h150 : stepKCondBrNoStoreFE 150 fa2 [bf148, rcFlatKBufFast] with | none => rw [h150] at hR150; cases hR150 | some p150 =>
      rcases p150 with ⟨cb1, t1, ta1, f1, fa1⟩; rw [h150] at hR150; simp only [Bool.and_eq_true, beq_iff_eq] at hR150
      rcases hR150 with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hR151⟩
      cases h151 : stepKCondBrNoStoreFE 151 fa1 [bf148, rcFlatKBufFast] with | none => rw [h151] at hR151; cases hR151 | some p151 =>
      rcases p151 with ⟨cb0, t0, ta0, f0, fa0⟩; rw [h151] at hR151; simp only [Bool.and_eq_true, beq_iff_eq] at hR151
      rcases hR151 with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      refine ⟨fa3, fa2, fa1, kb148, h148S, by rwa [← hEq148.2.2.2.2.1], by rwa [← hEq148.2.2.2.2.1], ?_,
        checkClampCnt8FE_sound hEq148 hClamp,
        stepKCondBrNoStoreFE_sound hEqPair h149, stepKCondBrNoStoreFE_sound hEqPair h150,
        stepKCondBrNoStoreFE_sound hEqPair h151⟩
      rw [List.all_eq_true] at hSlots ⊢; intro p hp
      have hP := hSlots p hp; simp only [Bool.and_eq_true, k_land7_eq_mod8] at hP
      rw [← hEq148.2.2.2.2.2.1 p.1 (Nat.eq_of_beq_eq_true hP.1)]; exact hP.2

private def checkB12 : Bool :=
  let kbs := [mkStackKBuf, rcFlatKBuf]
  match stepKCondBrBlock mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap 12 b12ArgsK kbs with
  | some (cb, tb, ta, fb, fa, kbs') =>
    tb == 161 && fb == 13 &&
    cb == .eq64 (.sub (.add (.var 0) (.const 1#64)) (.const 4#64)) (.const 0#64) &&
    ta == [.ptr 0 26816, .ptr 0 33056] &&
    fa == b13ArgsK (.add (.var 0) (.const 1#64)) &&
    kbs' == kbs
  | _ => false

private theorem b12_chk : checkB12 = true := by rfl_kernel

private def b157ArgsK : List KSymVal :=
  [ .k64 (.add (.var 0) (.const 1#64)), .ptr 0 2608, .k64 (.var 0), .ptr 1 0,
    .ptr 0 27080, .ptr 0 33056, .ptr 0 24768,
    .k64 (.const 0#64), .k64 (.const 544#64), .k64 (.const 4#64) ]

private def checkCompactedPoly (kb : FlatKBuf) : Bool :=
  (List.range 4).all fun col =>
    (List.range 32).all fun k =>
      lookupNat kb.cache16 (2624 + 512 * col + 16 * k) == some (.chunk 0 (34 * col + k))

private def checkCompactedPolyFE (bf : FlatKBufFast) : Bool :=
  (List.range 4).all fun col =>
    (List.range 32).all fun k =>
      bf.cache16.get? (Nat.shiftRight (2624 + 512 * col + 16 * k) 3) == some (.chunk 0 (34 * col + k))

private def checkB152To156FE : Bool :=
  let bfs0 := [FlatKBufFast.ofFlatKBuf (mkStackKBuf [] [] (some (2608, 2176, 0))), rcFlatKBufFast]
  match runKBrChainFE kencSymMap kencAllocaMap 4 152 b152ArgsK bfs0 with
  | some (b156, s156, [bf0_156, bf1_156]) =>
    b156 == 156 &&
    match stepKCondBrBlockFE kencSymMap kencAllocaMap 156 s156 [bf0_156, bf1_156] with
    | some (cb, tb, _, fb, fa, [bfEnd, bfRc]) =>
      cb == .const false && tb == 12 && fb == 157 &&
      fa == b157ArgsK && rcFlatKBufFastEq bfRc &&
      bfEnd.clob.all (fun p => inScratchRange p.1 p.2) &&
      checkCompactedPolyFE bfEnd
    | _ => false
  | _ => false

private theorem b152_to_b156_chk_fe : checkB152To156FE = true := by rfl_kernel

private theorem checkB152To156FE_sound (h : checkB152To156FE = true) :
    ∃ s156 kbs156 ta kbEnd,
      runKBrChain mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap 4 152 b152ArgsK
        [mkStackKBuf [] [] (some (2608, 2176, 0)), rcFlatKBuf] = some (156, s156, kbs156) ∧
      stepKCondBrBlock mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap 156 s156 kbs156 =
        some (.const false, 12, ta, 157, b157ArgsK, [kbEnd, rcFlatKBuf]) ∧
      kbEnd.clob.all (fun p => inScratchRange p.1 p.2) = true ∧
      checkCompactedPoly kbEnd = true := by
  unfold checkB152To156FE at h; dsimp only at h
  cases hRF : runKBrChainFE kencSymMap kencAllocaMap 4 152 b152ArgsK
      [FlatKBufFast.ofFlatKBuf (mkStackKBuf [] [] (some (2608, 2176, 0))), rcFlatKBufFast] with
  | none => rw [hRF] at h; cases h
  | some q1 =>
      rcases q1 with ⟨b156, s156, bfs156⟩; rw [hRF] at h
      cases bfs156 with | nil => cases h | cons bf0_156 br1 =>
      cases br1 with | nil => cases h | cons bf1_156 br2 =>
      cases br2 with | cons _ _ => cases h | nil =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, h⟩
      cases hCF : stepKCondBrBlockFE kencSymMap kencAllocaMap 156 s156 [bf0_156, bf1_156] with
      | none => rw [hCF] at h; cases h
      | some q2 =>
          rcases q2 with ⟨cb, tb, ta, fb, fa, bfsEnd⟩; rw [hCF] at h
          cases bfsEnd with | nil => cases h | cons bfEnd r1 =>
          cases r1 with | nil => cases h | cons bfRc r2 =>
          cases r2 with | cons _ _ => cases h | nil =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hRc⟩, hClob⟩, hComp⟩
          have hEq0 : FlatKBufsFastEquiv
              [FlatKBufFast.ofFlatKBuf (mkStackKBuf [] [] (some (2608, 2176, 0))), rcFlatKBufFast]
              [mkStackKBuf [] [] (some (2608, 2176, 0)), rcFlatKBuf] :=
            List.Forall₂.cons (FlatKBufFast.equiv_ofFlatKBuf rfl rfl)
              (List.Forall₂.cons rcFlatKBufFast_equiv List.Forall₂.nil)
          obtain ⟨kbs156, hRS, hEq156⟩ := runKBrChainFE_to_orig hEq0 hRF
          rcases hEq156 with _ | @⟨_, k0_156, _, _, hEq0_156, hR156⟩
          rcases hR156 with _ | @⟨_, k1_156, _, _, hEq1_156, hN156⟩; cases hN156
          have hRc156 := runKBrChain_preserves_rc_eq hRS; subst hRc156
          have hEq156' : FlatKBufsFastEquiv [bf0_156, bf1_156] [k0_156, rcFlatKBuf] :=
            List.Forall₂.cons hEq0_156 (List.Forall₂.cons hEq1_156 List.Forall₂.nil)
          obtain ⟨kbsEnd, hCS, hEqEnd⟩ := stepKCondBrBlockFE_to_orig hEq156' hCF
          rcases hEqEnd with _ | @⟨_, kbEnd, _, _, hEqBEnd, hR1⟩
          rcases hR1 with _ | @⟨_, kbRc, _, _, _, hNil⟩; cases hNil
          have hRcEnd := stepKCondBrBlock_preserves_rc_eq hCS; subst hRcEnd
          refine ⟨s156, [k0_156, rcFlatKBuf], ta, kbEnd, hRS, hCS, by rw [← hEqBEnd.2.2.2.2.1]; exact hClob, ?_⟩
          unfold checkCompactedPolyFE at hComp; unfold checkCompactedPoly
          rw [List.all_eq_true] at hComp ⊢; intro col hCol
          have hCol' := hComp col hCol; rw [List.all_eq_true] at hCol' ⊢; intro k hk
          have hMod : (2624 + 512 * col + 16 * k) % 8 = 0 := by omega
          rw [← hEqBEnd.2.2.2.2.2.1 (2624 + 512 * col + 16 * k) hMod]; exact hCol' k hk

private def checkB152To156 : Bool :=
  let kbs0 := [mkStackKBuf [] [] (some (2608, 2176, 0)), rcFlatKBuf]
  match runKBrChain mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap 4 152 b152ArgsK kbs0 with
  | some (b156, s156, kbs156) =>
    b156 == 156 &&
    match stepKCondBrBlock mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap 156 s156 kbs156 with
    | some (cb, tb, _, fb, fa, [kbEnd, kbRc]) =>
      cb == .const false && tb == 12 && fb == 157 &&
      fa == b157ArgsK && kbRc == rcFlatKBuf &&
      kbEnd.clob.all (fun p => inScratchRange p.1 p.2) &&
      checkCompactedPoly kbEnd
    | _ => false
  | _ => false

private def stepCallSplit (ops : List Op) (idx : Nat) (senv : List KSymVal) (kbufs : List FlatKBuf)
    (sym : SymId) (cc : CallConvId) (expArgs : List KSymVal) (retVal : KSymVal)
    (symMap : SymId → Option KSymVal := kencSymMap)
    (allocaMap : AllocaId → Option KSymVal := kencAllocaMap) :
    Option (List KSymVal × List FlatKBuf) :=
  (stepKOps symMap allocaMap (ops.take idx) senv kbufs).bind fun (se1, kb1) =>
    match ops[idx]? with
    | some (.call s c argVars) =>
      if s == sym && c == cc && argVars.map (kEnvGet se1) == expArgs then some (retVal :: se1, kb1)
      else none
    | _ => none

private def rowMatDstK (colOff : Nat) : KSymVal :=
  if colOff == 0 then .k64 (.add (.ptrVal 0 12880) (.shl (.var 0) (.const 11#64)))
  else .k64 (.add (.add (.ptrVal 0 12880) (.shl (.var 0) (.const 11#64))) (.const (BitVec.ofNat 64 colOff)))

private def checkB157Col (bid c0 c1 c2 : Nat) (inArgs : List KSymVal) (colIdx : Nat) (nextBid : BlockId) :
    Option (List KSymVal) :=
  let kbs0 := [mkStackKBuf, rcFlatKBuf]
  (mlkemV5KyberEnc_l1.blocks[bid]?).bind fun blk =>
    (stepCallSplit blk.ops c0 inArgs.reverse kbs0 4 1
      [.ptr 0 28904, .ptr 0 (2624 + 512 * colIdx), .k64 (.const 512#64)] (.ptr 0 28904)).bind fun (se1, kb1) =>
    match kb1 with
    | [k1, r1] =>
      (stepCallSplit (blk.ops.drop (c0 + 1)) (c1 - c0 - 1) se1 [{ k1 with clob := [] }, r1] 4 1
        [.ptr 0 26816, .ptr 0 28896, .k64 (.const 520#64)] (.ptr 0 26816)).bind fun (se2, kb2) =>
      match kb2 with
      | [k2, r2] =>
        (stepCallSplit (blk.ops.drop (c1 + 1)) (c2 - c1 - 1) se2 [{ k2 with clob := [] }, r2] 4 1
          [rowMatDstK (512 * colIdx), .ptr 0 26824, .k64 (.const 512#64)] (rowMatDstK (512 * colIdx))).bind fun (se3, kb3) =>
        match kb3 with
        | [k3, r3] =>
          (stepKOps kencSymMap kencAllocaMap (blk.ops.drop (c2 + 1)) se3 [{ k3 with clob := [] }, r3]).bind fun (se4, kb4) =>
          match kb4 with
          | [k4, r4] =>
            if r1 == rcFlatKBuf && r2 == rcFlatKBuf && r3 == rcFlatKBuf && r4 == rcFlatKBuf &&
               k1.clob.all (fun p => inScratchRange p.1 p.2) &&
               allDisjoint k1.clob 2624 2048 &&
               k1.chunk.isNone && k2.chunk.isNone && k3.chunk.isNone &&
               allDisjoint (k1.cache16.map fun p => (p.1, 16)) 28904 512 &&
               allDisjoint (k1.cache8.map fun p => (p.1, 8)) 28904 512 &&
               allDisjoint (k2.cache16.map fun p => (p.1, 16)) 26816 520 &&
               allDisjoint (k2.cache8.map fun p => (p.1, 8)) 26816 520 &&
               allDisjoint (k3.cache16.map fun p => (p.1, 16)) 12880 8192 &&
               allDisjoint (k3.cache8.map fun p => (p.1, 8)) 12880 8192 &&
               k2.clob.isEmpty && k3.clob.isEmpty && k4.clob.isEmpty then
              match blk.term with
              | .condBr cv _ _ fb fa =>
                if kEnvGet se4 cv == .kBool (.const false) && fb == nextBid then some (fa.map (kEnvGet se4)) else none
              | .br tgt args => if tgt == nextBid then some (args.map (kEnvGet se4)) else none
              | _ => none
            else none
          | _ => none
        | _ => none
      | _ => none
    | _ => none

private theorem b157_to_b160_chk :
    (match checkB157Col 157 22 31 41 b157ArgsK 0 158 with
     | some s158 => match checkB157Col 158 14 23 33 s158 1 159 with
       | some s159 => match checkB157Col 159 18 27 37 s159 2 160 with
         | some s160 => match checkB157Col 160 9 18 28 s160 3 12 with
           | some s12 => s12 == b12ArgsK | none => false
         | none => false
       | none => false
     | none => false) = true := by rfl_kernel

private def b11SymMap : SymId → Option KSymVal
  | 5 => some (.ptr 3 0)
  | 6 => some (.ptr 4 0)
  | 7 => some (.ptr 1 0)
  | 8 => some (.ptr 5 0)
  | 9 => some (.ptr 6 0)
  | 10 => some (.ptr 7 0)
  | _ => none

private def b11InitKBufs : List FlatKBuf :=
  [ { len := 32992, full := true, splitW128From := some 26816, cache8 := [(232, .ptrVal 0 29160)] },
    rcFlatKBuf,
    { len := 1568, full := false, chunk := some (0, 1568, 2) },
    { len := 16, full := false, cache16 := [(0, .const 0xffffffffffffffffffffffffff0000ff#128)] },
    { len := 16, full := false, cache16 := [(0, .const 0x000000000000000000000000001f0100#128)] },
    { len := 16, full := false, cache16 := [(0, .const 0x000000000000000000000000001f0200#128)] },
    { len := 16, full := false, cache16 := [(0, .const 0x00000000000000040000000000000000#128)] },
    { len := 16, full := false, cache16 := [(0, .const 0x000000000000000000000000001f0300#128)] } ]

private def b11ArgsK : List KSymVal :=
  [ .ptr 2 0, .ptr 0 26816, .ptr 0 27080, .ptr 0 33056 ]

private def b11ExpectedRo16 : List (Nat × K128) :=
  [ (144, .const 0x00000000000000040000000000000000#128),
    (160, .const 0x000000000000000000000000001f0300#128),
    (176, .const 0x000000000000000000000000001f0200#128),
    (192, .const 0x000000000000000000000000001f0100#128),
    (272, .const 0xffffffffffffffffffffffffff0000ff#128),
    (288, .dupHi (.chunk 2 97)), (304, .dupLo (.chunk 2 97)),
    (320, .dupHi (.chunk 2 96)), (336, .dupLo (.chunk 2 96)) ]

private theorem b11_full_chk :
    (match mlkemV5KyberEnc_l1.blocks[11]? with
     | some blk =>
       match stepCallSplit blk.ops 10 b11ArgsK.reverse b11InitKBufs 4 1
           [.ptr 0 22608, .ptr 0 2608, .k64 (.const 512#64)] (.ptr 0 22608) b11SymMap kencAllocaMap with
       | some (se1, kb1) =>
         kb1 == b11InitKBufs &&
         match stepKOps b11SymMap kencAllocaMap (blk.ops.drop 11) se1 kb1 with
         | some (se2, kb0' :: rest') =>
           match blk.term with
           | .br tgt argVars =>
             tgt == 13 &&
             argVars.map (kEnvGet se2) == b13ArgsK (.const 0#64) &&
             rest' == b11InitKBufs.tail &&
             kb0'.clob.all (fun p => Nat.ble 144 p.1 && Nat.ble (p.1 + p.2) 352) &&
             b11ExpectedRo16.all (fun p => lookupNat kb0'.cache16 p.1 == some p.2) &&
             roCache8.all (fun p => lookupNat kb0'.cache8 p.1 == some p.2)
           | _ => false
         | _ => false
       | none => false
     | none => false) = true := by rfl_kernel

private def b13Lane4K : K128 :=
  .ins64 (.bsl (.const 0xffffffffffffffffffffffffff0000ff#128) (.insb0Var64 (.const 0#128) 0) (.const 0x001f001f001f001f001f001f001f001f#128))
         (.bsl (.const 0xffffffffffffffffffffffffff0000ff#128) (.insb0Var64 (.const 0#128) 0) (.const 0x000000000000000000000000001f0100#128))

private def b13OutLaneK : Nat → K128
  | 0 => .var 200 | 1 => .var 201 | 2 => .var 202 | 3 => .var 203
  | 4 => b13Lane4K | 20 => .fneg (.const 0#128) | _ => .const 0#128

private def b13K1ParamsK : List KSymVal :=
  kencK1Cfg.params.map fun
    | .rcOff => .k64 (.const 0#64) | .rcBase => .ptr 1 0
    | .lane k => .k128 (b13OutLaneK k)
    | .pass idx => kPassRowSyms.getD idx (.k64 (.const 0#64))
    | .abOff off => .ptr 0 off.toNat

private theorem b13_full_chk :
    (match mlkemV5KyberEnc_l1.blocks[13]? with
     | some blk =>
       match stepCallSplit blk.ops 14 (b13ArgsK (.var 0)).reverse [mkStackKBuf, rcFlatKBuf] 2 1
           [.ptr 0 2608, .k64 (.const 0#64), .k64 (.const 2176#64)] (.ptr 0 2608) with
       | some (se1, [kb1, r1]) =>
         r1 == rcFlatKBuf && kb1.clob.all (fun p => inScratchRange p.1 p.2) &&
         kb1.chunk.isNone &&
         allDisjoint (kb1.cache16.map fun p => (p.1, 16)) 2608 2176 &&
         allDisjoint (kb1.cache8.map fun p => (p.1, 8)) 2608 2176 &&
         match stepKOps kencSymMap kencAllocaMap (blk.ops.drop 15) se1 [{ kb1 with clob := [] }, rcFlatKBuf] with
         | some (se2, [kb2, r2]) =>
           match blk.term with
           | .br tgt argVars =>
             tgt == 14 &&
             r2 == rcFlatKBuf && argVars.map (kEnvGet se2) == b13K1ParamsK &&
             kb2.clob.all (fun p => inScratchRange p.1 p.2) &&
             allDisjoint kb2.clob 2608 2176 &&
             lookupNat kb2.cache16 1680 == some (.const 0#128) &&
             lookupNat kb2.cache16 2448 == some (.insb0Var64 (.const 0#128) 0) &&
             cntZero8.all (fun p => lookupNat kb2.cache8 p.1 == some p.2)
           | _ => false
         | _ => false
       | _ => false
     | none => false) = true := by rfl_kernel

private def k128V128Lt (bound : Nat) : K128 → Bool
  | .const _ | .chunk _ _ => true
  | .var id => decide (id < bound)
  | .orr a b | .zip1 a b | .zip2 a b | .ins64 a b => k128V128Lt bound a && k128V128Lt bound b
  | .bsl a b c | .bit a b c => k128V128Lt bound a && k128V128Lt bound b && k128V128Lt bound c
  | .fneg a | .zextHi a | .dupLo a | .dupHi a | .insb0Var64 a _ => k128V128Lt bound a

private def k64V128Lt (bound : Nat) : K64 → Bool
  | .const _ | .var _ | .ptrVal _ _ => true
  | .add a b | .sub a b | .or a b | .and a b | .shl a b => k64V128Lt bound a && k64V128Lt bound b
  | .trunc128 v | .shr64Trunc128 v | .laneHi128 v => k128V128Lt bound v
  | .clamp256 x => k64V128Lt bound x

private def kBoolV128Lt (bound : Nat) : KBool → Bool
  | .const _ => true
  | .eq64 a b | .uge64 a b | .slt64 a b | .ovfSubS64 a b => k64V128Lt bound a && k64V128Lt bound b
  | .not a => kBoolV128Lt bound a
  | .and a b => kBoolV128Lt bound a && kBoolV128Lt bound b

private def kSymValV128Lt (bound : Nat) : KSymVal → Bool
  | .ptr .. | .ptrPage _ | .ptrLow _ | .k32 _ => true
  | .k64 x => k64V128Lt bound x
  | .k128 x => k128V128Lt bound x
  | .kBool x => kBoolV128Lt bound x

private def flatKBufV128Lt (bound : Nat) (kb : FlatKBuf) : Bool :=
  kb.cache16.all (fun p => k128V128Lt bound p.2) && kb.cache8.all (fun p => k64V128Lt bound p.2)

private def b22Pres64ArgOk (op : Op) (senv : List KSymVal) : Bool :=
  match op with
  | .isaRaw 280 [v] => match kEnvGet senv v with | .k128 _ => true | _ => false
  | _ => false

private theorem b22_full_chk :
    (match mlkemV5KyberEnc_l1.blocks[22]? with
     | some blk =>
       let kbInit := mkStackKBuf b22KScrSlotsK cntZero8
       match stepCallSplit blk.ops 60 (kExitK kPassRowSyms 75 kencK2Cfg).reverse [kbInit, rcFlatKBuf] 2 1
           [.ptr 0 30200, .k64 (.const 0#64), .k64 (.const 712#64)] (.ptr 0 30200) with
       | some (se1, [kb1, r1]) =>
         let se2 := [.k128 (.var 225), .k128 (.var 224), .k128 (.var 223),
                     .k128 (.var 222), .k128 (.var 221), .k128 (.var 220)] ++ se1
         let okPres := (List.range 6).all fun k =>
           match blk.ops[61 + k]? with
           | some op => b22Pres64ArgOk op (se2.drop (6 - k))
           | none => false
         r1 == rcFlatKBuf && okPres &&
         se1.all (kSymValV128Lt 220) && flatKBufV128Lt 220 kb1 && kb1.chunk.isNone &&
         kb1.clob.all (fun p => inScratchRange p.1 p.2) &&
         allDisjoint kb1.clob 2608 2176 && allDisjoint kb1.clob 24768 32 &&
         allDisjoint (kb1.cache16.map fun p => (p.1, 16)) 30200 712 &&
         allDisjoint (kb1.cache8.map fun p => (p.1, 8)) 30200 712 &&
         match stepKOps kencSymMap kencAllocaMap (blk.ops.drop 67) se2 [{ kb1 with clob := [] }, rcFlatKBuf] with
         | some (se3, [kb3, r3]) =>
           match blk.term with
           | .br tgt argVars =>
             tgt == 23 &&
             r3 == rcFlatKBuf &&
             argVars.map (kEnvGet se3) == kParamsK kPassRowSyms 0 kencK3Cfg &&
             (kParamsK kPassRowSyms 0 kencK3Cfg).all (kSymValV128Lt 220) &&
             kb3.clob.all (fun p => inScratchRange p.1 p.2) &&
             allDisjoint kb3.clob 2608 2176 && allDisjoint kb3.clob 24768 32 &&
             b23KScrSlotsK.all (fun p => lookupNat kb3.cache16 p.1 == some p.2)
           | _ => false
         | _ => false
       | _ => false
     | none => false) = true := by rfl_kernel

/-! ## 6. Tier-1 Row Core (`b14..b157` and `b12`) -/

private theorem bv64_sub_eq_zero_iff (a b : BitVec 64) : a - b = 0#64 ↔ a = b := by
  constructor
  · intro h
    have := congrArg (· + b) h
    simpa [BitVec.sub_add_cancel, BitVec.zero_add] using this
  · intro h; subst h; simp

private theorem b18_lane5_eq_zero {r : Nat} (hr : r < 4) :
    let insbR : BitVec 128 := ((BitVec.ofNat 64 r).truncate 8).zeroExtend 128
    let a : BitVec 128 := 0x000000000000000000000000001f0200#128 ^^^
      ((0x000000000000000000000000001f0200#128 ^^^ insbR) &&& 0xffffffffffffffffffffffffff0000ff#128)
    let b : BitVec 128 := ((insbR ^^^ 0x000000000000000000000000001f0300#128) &&&
      0xffffffffffffffffffffffffff0000ff#128) ^^^ 0x000000000000000000000000001f0300#128
    LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdZip2_2d a b = 0#128 := by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

private theorem b18_lane4_eq_dual (rho : List (BitVec 8)) {r : Nat} (hr : r < 4) :
    let insbR : BitVec 128 := ((BitVec.ofNat 64 r).truncate 8).zeroExtend 128
    let a : BitVec 128 := 0x000000000000000000000000001f0200#128 ^^^
      ((0x000000000000000000000000001f0200#128 ^^^ insbR) &&& 0xffffffffffffffffffffffffff0000ff#128)
    let b : BitVec 128 := ((insbR ^^^ 0x000000000000000000000000001f0300#128) &&&
      0xffffffffffffffffffffffffff0000ff#128) ^^^ 0x000000000000000000000000001f0300#128
    bvInsertBits 64 64 a b = dualLane (shake128InitState rho r 2) (shake128InitState rho r 3) 4 := by
  rw [← KyberSampleKeccak.hw_lane4_pair23 rho hr]
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

private theorem simdIns8_zero_eq_zext (b : BitVec 8) :
    LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns8 0#128 0 b = b.zeroExtend 128 := by
  unfold LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns8
  bv_solve

private theorem list_eq_concat4 {α : Type} {xs a b c d : List α} {k : Nat}
    (hLen : xs.length = 4 * k)
    (h0 : (xs.drop 0).take k = a) (h1 : (xs.drop k).take k = b)
    (h2 : (xs.drop (2 * k)).take k = c) (h3 : (xs.drop (3 * k)).take k = d) :
    xs = a ++ b ++ c ++ d := by
  have h01 : (xs.drop 0).take (2 * k) = a ++ b := by
    rw [show 2 * k = k + k by omega, List.take_add, List.drop_drop, Nat.zero_add, h0, h1]
  have h012 : (xs.drop 0).take (3 * k) = a ++ b ++ c := by
    rw [show 3 * k = 2 * k + k by omega, List.take_add, List.drop_drop, Nat.zero_add, h01, h2]
  have h0123 : (xs.drop 0).take (4 * k) = a ++ b ++ c ++ d := by
    rw [show 4 * k = 3 * k + k by omega, List.take_add, List.drop_drop, Nat.zero_add, h012, h3]
  rw [List.drop_zero, ← hLen, List.take_length] at h0123
  exact h0123

private theorem list_eq_concat3_slice {α : Type} {xs a b c : List α} {off k : Nat}
    (h0 : (xs.drop off).take k = a) (h1 : (xs.drop (off + k)).take k = b)
    (h2 : (xs.drop (off + 2 * k)).take k = c) :
    (xs.drop off).take (3 * k) = a ++ b ++ c := by
  have h01 : (xs.drop off).take (2 * k) = a ++ b := by
    rw [show 2 * k = k + k by omega, List.take_add, List.drop_drop, h0, h1]
  rw [show 3 * k = 2 * k + k by omega, List.take_add, List.drop_drop, h01, h2]

private theorem bv64_sub_255_eq_zero_iff {c : Nat} (hc : c ≤ 271) :
    (BitVec.ofNat 64 c - 255#64 == 0#64) = decide (c = 255) := by
  apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq, bv64_sub_eq_zero_iff]
  exact ⟨fun h => by have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega, fun h => by subst h; rfl⟩

private theorem clamp256_eval_of_le271 {env : KEnv} {vid c : Nat}
    (hv : env.v64 vid = BitVec.ofNat 64 c) (hc : c ≤ 271) :
    (K64.clamp256 (.var vid)).eval env = BitVec.ofNat 64 (clampSampled c) := by
  simp only [K64.eval, hv, clampSampled, BitVec.ule, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 255 < 2 ^ 64 by decide), Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega), bv64_sub_255_eq_zero_iff hc]
  by_cases h : c < 256
  · by_cases h255 : c = 255
    · subst h255; decide
    · simp [h255, show ¬(255 ≤ c) by omega, show ¬(255 < c) by omega]
  · simp [show 255 ≤ c by omega, show c ≠ 255 by omega, show 255 < c by omega]

private theorem kbool_lt256_eval_of_le271 {env : KEnv} {vid c : Nat}
    (hv : env.v64 vid = BitVec.ofNat 64 c) (hc : c ≤ 271) :
    (KBool.not (.uge64 (.var vid) (.const 256#64))).eval env = decide (c < 256) := by
  simp only [KBool.eval, K64.eval, hv, BitVec.ule, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 256 < 2 ^ 64 by decide), Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega)]
  by_cases h : c < 256
  · simp [h, show ¬(256 ≤ c) by omega]
  · simp [h, show 256 ≤ c by omega]

private theorem kbool_ge256_eval_of_le271 {env : KEnv} {vid c : Nat}
    (hv : env.v64 vid = BitVec.ofNat 64 c) (hc : c ≤ 271) :
    (KBool.and (.uge64 (.var vid) (.const 255#64))
      (.not (.eq64 (.sub (.var vid) (.const 255#64)) (.const 0#64)))).eval env = decide (256 ≤ c) := by
  simp only [KBool.eval, K64.eval, hv, BitVec.ule, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 255 < 2 ^ 64 by decide), Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega), bv64_sub_255_eq_zero_iff hc]
  by_cases h : 256 ≤ c
  · simp [h, show 255 ≤ c by omega, show c ≠ 255 by omega]
  · by_cases h255 : c = 255
    · subst h255; decide
    · simp [h, h255, show ¬(255 ≤ c) by omega]

private theorem shake128Row4_witness {rho : List (BitVec 8)} (hRho : rho.length = 32)
    (hMat : Shake128MatrixTerminates rho 4) {r : Nat} (hr : r < 4) :
    ∃ maxExtra : Nat, ∀ c < 4,
      256 ≤ (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r c) (maxExtra + 3))).length := by
  have hS : ∀ c < 4, ∃ w : Nat, 256 ≤ (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r c) (w + 3))).length := by
    intro c hc
    have hT := hMat r c hr hc
    unfold CryptoGames.MLKEM.Shake128SeedTerminates at hT
    unfold shake128Seed
    rwa [List.take_of_length_le (by omega : rho.length ≤ 32)] at hT
  obtain ⟨w0, hw0⟩ := hS 0 (by omega)
  obtain ⟨w1, hw1⟩ := hS 1 (by omega)
  obtain ⟨w2, hw2⟩ := hS 2 (by omega)
  obtain ⟨w3, hw3⟩ := hS 3 (by omega)
  refine ⟨max (max w0 w1) (max w2 w3), fun c hc => ?_⟩
  have hMono : ∀ w, w ≤ max (max w0 w1) (max w2 w3) →
      256 ≤ (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r c) (w + 3))).length →
      256 ≤ (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r c) (max (max w0 w1) (max w2 w3) + 3))).length :=
    fun w hle hge => Nat.le_trans hge
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Candidates_shake128_mono (by omega))
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact hMono w0 (by omega) hw0
  · exact hMono w1 (by omega) hw1
  · exact hMono w2 (by omega) hw2
  · exact hMono w3 (by omega) hw3

private theorem rejChunksFoldPure_congr {b1 b2 : List (BitVec 8)} {n s : Nat} {h : List (BitVec 16)}
    (hEq : ∀ i < n, (b1.drop (24 * i)).take 24 = (b2.drop (24 * i)).take 24) :
    rejChunksFoldPure b1 n s h = rejChunksFoldPure b2 n s h := by
  unfold rejChunksFoldPure
  have hL : ∀ (l : List Nat) (acc : Nat × List (BitVec 16)),
      (∀ i ∈ l, i < n) →
      l.foldl (fun p i => rejChunkStepPure p.1 p.2 ((b1.drop (24 * i)).take 24)) acc =
      l.foldl (fun p i => rejChunkStepPure p.1 p.2 ((b2.drop (24 * i)).take 24)) acc := by
    intro l; induction l with
    | nil => intro _ _; simp only [List.foldl_nil]
    | cons x xs ih =>
      intro acc hmem; simp only [List.foldl_cons]
      rw [hEq x (hmem x List.mem_cons_self)]
      exact ih _ (fun y hy => hmem y (List.mem_cons_of_mem _ hy))
  exact hL (List.range n) (s, h) (fun i hi => List.mem_range.mp hi)

private theorem rejChunksFoldPure_step_chunks {cands : List Nat} {s : Nat} {h : List (BitVec 16)}
    (hcl : RejSlotClampedInv cands s h) {blk : List (BitVec 8)} {n : Nat} (hLen : blk.length = 24 * n) :
    RejSlotRawInv (cands ++ parseRej12Candidates blk)
      (rejChunksFoldPure blk n s h).1 (rejChunksFoldPure blk n s h).2 := by
  have hStep := hcl.1.step_chunks blk n (by omega)
  rwa [List.take_of_length_le (by omega)] at hStep

private theorem keccakExtractRate21_length (s : KeccakState) :
    (keccakExtractRate 21 s).length = 168 := by
  rw [← KyberSampleKeccak.extractRate21_eq_lanes]
  have hL : ∀ w : BitVec 64, (leBytes64 w).length = 8 := fun _ => rfl
  simp only [List.length_append, hL]

private theorem shake128FirstBlocks3_length (seed : List (BitVec 8)) :
    (shake128FirstBlocks seed 3).length = 504 := by
  rw [← KyberSampleKeccak.shake128FirstBlocks_three_of_absorb rfl]
  simp only [List.length_append, keccakExtractRate21_length]

private theorem rejSlotRawInv_le_271 {cands : List Nat} {s : Nat} {h : List (BitVec 16)}
    (hr : RejSlotRawInv cands s h) : s ≤ 271 := by
  rcases hr.2.1 with ⟨h1, _⟩ | ⟨_, h2, _⟩ <;> omega

private theorem clampSampled_eq_256_of_ge {c : Nat} (hc : 256 ≤ c) : clampSampled c = 256 := by
  unfold clampSampled; split <;> omega

private theorem clampSampled_lt_256_of_lt {c : Nat} (hc : c < 256) : clampSampled c < 256 := by
  unfold clampSampled; split <;> omega

/-! ### 6.1 Flat-Stack `KEnv` Constructors & `StackRoOk` Bridge -/

private def kencFlatBases (ab0 sym7 : BitVec 64) : Nat → BitVec 64
  | 0 => ab0
  | _ => sym7

private def kencFlatDq : Nat → Dfrac
  | 0 => .full
  | _ => .discarded

private def rhoLane128 (rho : List (BitVec 8)) (i : Nat) : BitVec 128 :=
  if i = 200 then LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.dup2x64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (word128OfBytesLE rho 0) ⟨0, by decide⟩)
  else if i = 201 then LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.dup2x64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (word128OfBytesLE rho 0) ⟨1, by decide⟩)
  else if i = 202 then LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.dup2x64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (word128OfBytesLE rho 16) ⟨0, by decide⟩)
  else if i = 203 then LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.dup2x64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (word128OfBytesLE rho 16) ⟨1, by decide⟩)
  else 0#128

private def mkRowEnv (ab0 sym7 : BitVec 64) (rho : List (BitVec 8)) (r : Nat)
    (polyBs : List (BitVec 8) := []) : KEnv :=
  { bases := kencFlatBases ab0 sym7,
    dq := kencFlatDq,
    v64 := fun | 0 => BitVec.ofNat 64 r | _ => 0#64,
    v128 := rhoLane128 rho,
    chunk := fun _ k => word128OfBytesLE polyBs (16 * k) }

private def mkInitEnv (ab0 sym7 : BitVec 64) (rho : List (BitVec 8)) (r : Nat) : KEnv :=
  let s01_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho r 0)
  let s11_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho r 1)
  let s21_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho r 2)
  let s31_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho r 3)
  let s01_1 := keccakF1600 s01_0; let s01_2 := keccakF1600 s01_1
  let s11_1 := keccakF1600 s11_0; let s11_2 := keccakF1600 s11_1
  let s21_1 := keccakF1600 s21_0; let s21_2 := keccakF1600 s21_1
  let s31_1 := keccakF1600 s31_0; let s31_2 := keccakF1600 s31_1
  { bases := kencFlatBases ab0 sym7,
    dq := kencFlatDq,
    v64 := fun | 0 => BitVec.ofNat 64 r | _ => 0#64,
    v128 := fun i =>
      if i < 25 then dualLane s01_0 s11_0 i
      else if i < 50 then dualLane s01_1 s11_1 (i - 25)
      else if i < 75 then dualLane s01_2 s11_2 (i - 50)
      else if i < 100 then dualLane s21_0 s31_0 (i - 75)
      else if i < 125 then dualLane s21_1 s31_1 (i - 100)
      else if i < 150 then dualLane s21_2 s31_2 (i - 125)
      else if i = 210 then ((BitVec.ofNat 64 r).truncate 8).zeroExtend 128
      else rhoLane128 rho i,
    chunk := fun _ _ => 0#128 }

private def mkB89Env (ab0 sym7 : BitVec 64) (rho : List (BitVec 8))
    (r c0 c1 c2 c3 : Nat) (polyBs : List (BitVec 8)) : KEnv :=
  let base := mkInitEnv ab0 sym7 rho r
  { bases := base.bases,
    dq := kencFlatDq,
    v64 := fun
      | 0 => BitVec.ofNat 64 r | 1 => BitVec.ofNat 64 c0 | 2 => BitVec.ofNat 64 c1
      | 3 => BitVec.ofNat 64 c2 | 4 => BitVec.ofNat 64 c3 | _ => 0#64,
    v128 := base.v128,
    chunk := fun _ k => word128OfBytesLE polyBs (16 * k) }

private def mkRefillEnv (ab0 sym7 : BitVec 64) (rho : List (BitVec 8))
    (r c0 c1 c2 c3 : Nat) (s0 s1 s2 s3 : KeccakState) (polyBs : List (BitVec 8)) : KEnv :=
  { bases := kencFlatBases ab0 sym7,
    dq := kencFlatDq,
    v64 := fun
      | 0 => BitVec.ofNat 64 r | 1 => BitVec.ofNat 64 c0 | 2 => BitVec.ofNat 64 c1
      | 3 => BitVec.ofNat 64 c2 | 4 => BitVec.ofNat 64 c3 | _ => 0#64,
    v128 := fun i =>
      if i < 25 then dualLane s0 s1 i
      else if i < 50 then dualLane s2 s3 (i - 25)
      else if i < 75 then dualLane (keccakF1600 s0) (keccakF1600 s1) (i - 50)
      else if i < 100 then dualLane (keccakF1600 s2) (keccakF1600 s3) (i - 75)
      else rhoLane128 rho i,
    chunk := fun _ k => word128OfBytesLE polyBs (16 * k) }

private def initStates (rho : List (BitVec 8)) (r : Nat) : Nat → KeccakState
  | 0 => keccakAbsorb 21 0x1f#8 (shake128Seed rho r 0)
  | 1 => keccakAbsorb 21 0x1f#8 (shake128Seed rho r 1)
  | 2 => keccakF1600 (keccakAbsorb 21 0x1f#8 (shake128Seed rho r 0))
  | 3 => keccakF1600 (keccakAbsorb 21 0x1f#8 (shake128Seed rho r 1))
  | 4 => keccakF1600 (keccakF1600 (keccakAbsorb 21 0x1f#8 (shake128Seed rho r 0)))
  | 5 => keccakF1600 (keccakF1600 (keccakAbsorb 21 0x1f#8 (shake128Seed rho r 1)))
  | 6 => keccakAbsorb 21 0x1f#8 (shake128Seed rho r 2)
  | 7 => keccakAbsorb 21 0x1f#8 (shake128Seed rho r 3)
  | 8 => keccakF1600 (keccakAbsorb 21 0x1f#8 (shake128Seed rho r 2))
  | 9 => keccakF1600 (keccakAbsorb 21 0x1f#8 (shake128Seed rho r 3))
  | 10 => keccakF1600 (keccakF1600 (keccakAbsorb 21 0x1f#8 (shake128Seed rho r 2)))
  | _ => keccakF1600 (keccakF1600 (keccakAbsorb 21 0x1f#8 (shake128Seed rho r 3)))

private theorem mkInitEnv_v128_initStates {ab0 sym7 : BitVec 64} {rho : List (BitVec 8)} {r i : Nat}
    (hi : i < 150) :
    (mkInitEnv ab0 sym7 rho r).v128 i =
      dualLane (initStates rho r (2 * (initStateOf i).1))
        (initStates rho r (2 * (initStateOf i).1 + 1)) (initStateOf i).2 := by
  unfold mkInitEnv initStateOf
  have hq : i / 25 = 0 ∨ i / 25 = 1 ∨ i / 25 = 2 ∨ i / 25 = 3 ∨ i / 25 = 4 ∨ i / 25 = 5 := by omega
  rcases hq with h | h | h | h | h | h <;>
    simp [h, hi, initStates, show i % 25 = i - 25 * (i / 25) by omega,
      show i < 25 ↔ i / 25 = 0 by omega, show i < 50 ↔ i / 25 ≤ 1 by omega,
      show i < 75 ↔ i / 25 ≤ 2 by omega, show i < 100 ↔ i / 25 ≤ 3 by omega, show i < 125 ↔ i / 25 ≤ 4 by omega]

private def refillStates (s0 s1 s2 s3 : KeccakState) : Nat → KeccakState
  | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3
  | 4 => keccakF1600 s0 | 5 => keccakF1600 s1
  | 6 => keccakF1600 s2 | _ => keccakF1600 s3

private theorem mkRefillEnv_v128_refillStates {ab0 sym7 : BitVec 64} {rho polyBs : List (BitVec 8)}
    {r c0 c1 c2 c3 : Nat} {s0 s1 s2 s3 : KeccakState} {i : Nat} (hi : i < 100) :
    (mkRefillEnv ab0 sym7 rho r c0 c1 c2 c3 s0 s1 s2 s3 polyBs).v128 i =
      dualLane (refillStates s0 s1 s2 s3 (2 * (initStateOf i).1))
        (refillStates s0 s1 s2 s3 (2 * (initStateOf i).1 + 1)) (initStateOf i).2 := by
  unfold mkRefillEnv initStateOf
  have hq : i / 25 = 0 ∨ i / 25 = 1 ∨ i / 25 = 2 ∨ i / 25 = 3 := by omega
  rcases hq with h | h | h | h <;>
    simp [h, hi, refillStates, show i % 25 = i - 25 * (i / 25) by omega,
      show i < 25 ↔ i / 25 = 0 by omega, show i < 50 ↔ i / 25 ≤ 1 by omega, show i < 75 ↔ i / 25 ≤ 2 by omega]

private theorem b13Lane4_eval_eq (ab0 sym7 : BitVec 64) (rho : List (BitVec 8)) {r : Nat} (hr : r < 4) :
    b13Lane4K.eval (mkInitEnv ab0 sym7 rho r) =
      dualLane (shake128InitState rho r 0) (shake128InitState rho r 1) 4 := by
  rw [← KyberSampleKeccak.hw_lane4_pair01 rho hr]
  simp only [b13Lane4K, K128.eval, mkInitEnv, simdIns8_zero_eq_zext]
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

private theorem kParams_eval_by_lane {env : KEnv} {passSyms : List KSymVal} {laneFn : Nat → K128}
    {ps : List KParamDesc} {s0 s1 : KeccakState}
    (hLanes : ∀ k, KParamDesc.lane k ∈ ps → (laneFn k).eval env = dualLane s0 s1 k) :
    (ps.map fun p => match p with
      | .rcOff => .k64 (.const 0#64) | .rcBase => .ptr 1 0 | .lane k => .k128 (laneFn k)
      | .pass idx => passSyms.getD idx (.k64 (.const 0#64)) | .abOff off => .ptr 0 off.toNat).map (KSymVal.evalVal env) =
      evalLoopParams (env.bases 0) s0 s1 (env.bases 1) 0#64 (passSyms.map (KSymVal.evalVal env)) ps := by
  induction ps with
  | nil => rfl
  | cons p tl ih =>
    simp only [List.map_cons, ih (fun k hk => hLanes k (List.mem_cons_of_mem _ hk))]
    cases p with
    | rcOff => rfl
    | rcBase | abOff _ => simp [KSymVal.evalVal, evalLoopParams]
    | lane k => simp [KSymVal.evalVal, evalLoopParams, hLanes k List.mem_cons_self]
    | pass idx =>
      simp only [evalLoopParams]; congr 1; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases passSyms[idx]? <;> rfl

private theorem b13K1ParamsK_eval_eq (ab0 sym7 : BitVec 64) {rho : List (BitVec 8)}
    {r : Nat} (hr : r < 4) :
    b13K1ParamsK.map (KSymVal.evalVal (mkInitEnv ab0 sym7 rho r)) =
      evalLoopParams ab0 (shake128InitState rho r 0) (shake128InitState rho r 1) sym7 0#64
        (kPassRowSyms.map (KSymVal.evalVal (mkInitEnv ab0 sym7 rho r))) kencK1Cfg.params := by
  have hL : ∀ k, KParamDesc.lane k ∈ kencK1Cfg.params → k < 25 := by
    have : kencK1Cfg.params.all (fun | .lane k => decide (k < 25) | _ => true) = true := by decide
    exact fun k hk => decide_eq_true_eq.mp (List.all_eq_true.mp this _ hk)
  refine kParams_eval_by_lane (env := mkInitEnv ab0 sym7 rho r) fun k hk => ?_
  have hkLt := hL k hk
  match k with
  | 0 => exact KyberSampleKeccak.hw_rho_lane0 rho r 0 1
  | 1 => exact KyberSampleKeccak.hw_rho_lane1 rho r 0 1
  | 2 => exact KyberSampleKeccak.hw_rho_lane2 rho r 0 1
  | 3 => exact KyberSampleKeccak.hw_rho_lane3 rho r 0 1
  | 4 => exact b13Lane4_eval_eq ab0 sym7 rho hr
  | 20 => exact KyberSampleKeccak.hw_lane20_fneg rho r 0 1
  | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 21 | 22 | 23 | 24 =>
    exact KyberSampleKeccak.hw_lane_zero rho r 0 1 _ (by omega) (by omega) hkLt
  | _ + 25 => omega

private theorem b18K2ParamsK_eval_eq (ab0 sym7 : BitVec 64) {rho : List (BitVec 8)}
    {r : Nat} (hr : r < 4) :
    b18K2ParamsK.map (KSymVal.evalVal (mkInitEnv ab0 sym7 rho r)) =
      evalLoopParams ab0 (shake128InitState rho r 2) (shake128InitState rho r 3) sym7 0#64
        (kPassRowSyms.map (KSymVal.evalVal (mkInitEnv ab0 sym7 rho r))) kencK2Cfg.params := by
  have hL : ∀ k, KParamDesc.lane k ∈ kencK2Cfg.params → k < 25 ∧ k ≠ 4 := by
    have : kencK2Cfg.params.all (fun | .lane k => decide (k < 25 ∧ k ≠ 4) | _ => true) = true := by decide
    exact fun k hk => decide_eq_true_eq.mp (List.all_eq_true.mp this _ hk)
  refine kParams_eval_by_lane (env := mkInitEnv ab0 sym7 rho r) fun k hk => ?_
  obtain ⟨hkLt, hkNe4⟩ := hL k hk
  match k with
  | 0 => exact KyberSampleKeccak.hw_rho_lane0 rho r 2 3
  | 1 => exact KyberSampleKeccak.hw_rho_lane1 rho r 2 3
  | 2 => exact KyberSampleKeccak.hw_rho_lane2 rho r 2 3
  | 3 => exact KyberSampleKeccak.hw_rho_lane3 rho r 2 3
  | 4 => omega
  | 5 =>
    have hz := KyberSampleKeccak.hw_lane_zero rho r 2 3 5 (by omega) (by omega) (by omega)
    rw [← hz]; simpa [b18OutLaneK, b18BitK, b18BslK, K128.eval, mkInitEnv] using b18_lane5_eq_zero hr
  | 20 => exact KyberSampleKeccak.hw_lane20_fneg rho r 2 3
  | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 21 | 22 | 23 | 24 =>
    exact KyberSampleKeccak.hw_lane_zero rho r 2 3 _ (by omega) (by omega) hkLt
  | _ + 25 => omega

private def StackRoOk (ab0 : BitVec 64) (rho : List (BitVec 8)) (stk : List (BitVec 8)) : Prop :=
  stk.length = 32992 ∧
  (∀ p ∈ roCache16, (stk.drop p.1).take 16 = leBytes128 (p.2.eval (mkRowEnv ab0 0#64 rho 0))) ∧
  (∀ p ∈ roCache8, (stk.drop p.1).take 8 = leBytes64 (p.2.eval (mkRowEnv ab0 0#64 rho 0)))

private theorem roCache16_not_scratch :
    ∀ p ∈ roCache16, ∀ j, p.1 ≤ j → j < p.1 + 16 → ¬ isScratchByte j := by
  intro p hp j h1 h2
  simp only [roCache16, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold isScratchByte <;> omega

private theorem roCache8_not_scratch :
    ∀ p ∈ roCache8, ∀ j, p.1 ≤ j → j < p.1 + 8 → ¬ isScratchByte j := by
  intro p hp j h1 h2
  simp only [roCache8, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> unfold isScratchByte <;> omega

private theorem stackRoOk_of_pres {ab0 : BitVec 64} {rho stk stk' : List (BitVec 8)}
    (hRo : StackRoOk ab0 rho stk) (hLen' : stk'.length = 32992)
    (hPres : ∀ i, ¬ isScratchByte i → stk'[i]? = stk[i]?) :
    StackRoOk ab0 rho stk' := by
  refine ⟨hLen', fun p hp => ?_, fun p hp => ?_⟩
  · rw [← hRo.2.1 p hp]
    exact list_slice_eq_of_getElem? fun j h1 h2 => hPres j (roCache16_not_scratch p hp j h1 h2)
  · rw [← hRo.2.2 p hp]
    exact list_slice_eq_of_getElem? fun j h1 h2 => hPres j (roCache8_not_scratch p hp j h1 h2)

private theorem polySlot_of_poly2176_eq {stk1 stk2 : List (BitVec 8)} {off : Nat} {h : List (BitVec 16)}
    (hOff : off + 544 ≤ 2176)
    (hPoly : (stk2.drop 2608).take 2176 = (stk1.drop 2608).take 2176)
    (hS : (stk1.drop (2608 + off)).take 544 = packHalfwordsLE h) :
    (stk2.drop (2608 + off)).take 544 = packHalfwordsLE h := by
  rw [← hS, ← slice_of_slice (o1 := 2608) (l1 := 2176) (o2 := off) (l2 := 544) hOff, hPoly, slice_of_slice hOff]

private theorem clampSampled_or4_lt_256 {c0 c1 c2 c3 : Nat}
    (h : c0 < 256 ∨ c1 < 256 ∨ c2 < 256 ∨ c3 < 256) :
    clampSampled c0 < 256 ∨ clampSampled c1 < 256 ∨ clampSampled c2 < 256 ∨ clampSampled c3 < 256 := by
  rcases h with h | h | h | h
  · exact Or.inl (clampSampled_lt_256_of_lt h)
  · exact Or.inr (Or.inl (clampSampled_lt_256_of_lt h))
  · exact Or.inr (Or.inr (Or.inl (clampSampled_lt_256_of_lt h)))
  · exact Or.inr (Or.inr (Or.inr (clampSampled_lt_256_of_lt h)))

private theorem stackRoOk_of_pres_outside {ab0 : BitVec 64} {rho s1 s2 : List (BitVec 8)} {lo hi : Nat}
    (hLo : 352 ≤ lo) (hR : StackRoOk ab0 rho s1) (hL : s2.length = 32992)
    (hP : ∀ i, ¬ isScratchByte i → (i < lo ∨ hi ≤ i) → s2[i]? = s1[i]?) :
    StackRoOk ab0 rho s2 := by
  refine ⟨hL, fun p hp => ?_, fun p hp => ?_⟩
  · rw [← hR.2.1 p hp]
    refine list_slice_eq_of_getElem? fun j hj1 hj2 => hP j (roCache16_not_scratch p hp j hj1 hj2) (Or.inl ?_)
    simp only [roCache16, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · rw [← hR.2.2 p hp]
    refine list_slice_eq_of_getElem? fun j hj1 hj2 => hP j (roCache8_not_scratch p hp j hj1 hj2) (Or.inl ?_)
    simp only [roCache8, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> omega

private theorem flatKBuf_matches_rc {env : KEnv} {sym7 : BitVec 64}
    (hB1 : env.bases 1 = sym7) (hDq1 : env.dq 1 = .discarded) :
    rcFlatKBuf.Matches env 1 keccakRcAtom.bytes (.init sym7 .discarded keccakRcAtom.bytes) := by
  refine ⟨keccakRcAtom.bytes, (by rw [hB1, hDq1]), (fun h => by cases h), keccakRcAtom_bytes_len,
    (by decide), (fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ _ h => by cases h),
    (fun _ _ => rfl)⟩

private theorem flatKBufsMatch_pair {env : KEnv} {ab0 sym7 : BitVec 64} {rho stk : List (BitVec 8)}
    {kScr16 : List (Nat × K128)} {extra8 : List (Nat × K64)} {chunk : Option (Nat × Nat × Nat)}
    (hB0 : env.bases 0 = ab0) (hB1 : env.bases 1 = sym7)
    (hDq0 : env.dq 0 = .full) (hDq1 : env.dq 1 = .discarded)
    (hRhoV : ∀ i ∈ [200, 201, 202, 203], env.v128 i = rhoLane128 rho i)
    (hRo : StackRoOk ab0 rho stk)
    (hK16 : ∀ p ∈ kScr16, p.1 + 16 ≤ 32992 ∧ (stk.drop p.1).take 16 = leBytes128 (p.2.eval env))
    (hE8 : ∀ p ∈ extra8, p.1 + 8 ≤ 32992 ∧ (stk.drop p.1).take 8 = leBytes64 (p.2.eval env))
    (hCh : ∀ cBase cLen cId, chunk = some (cBase, cLen, cId) →
      ∀ k, 16 * k + 16 ≤ cLen → cBase + 16 * k + 16 ≤ 32992 →
        (stk.drop (cBase + 16 * k)).take 16 = leBytes128 (env.chunk cId k)) :
    FlatKBufsMatch env [stk, keccakRcAtom.bytes] [mkStackKBuf kScr16 extra8 chunk, rcFlatKBuf]
      [.init ab0 .full stk, .init sym7 .discarded keccakRcAtom.bytes] := by
  refine ⟨rfl, rfl, fun i kbi origi ci hki hoi hci => ?_⟩
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hki hoi hci
    subst hki; subst hoi; subst hci
    refine ⟨stk, (by rw [hB0, hDq0]), (fun _ => hDq0), hRo.1, (by dsimp [mkStackKBuf]; decide), ?_, ?_, ?_, (fun _ _ => rfl)⟩
    · intro off e hLk
      rcases List.mem_append.mp (lookupNat_mem hLk) with h1 | h2
      · exact hK16 (off, e) h1
      · have hR := hRo.2.1 (off, e) h2
        dsimp only [mkStackKBuf]
        simp only [roCache16, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h2
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨by decide, hR⟩
        · exact ⟨by decide, hR⟩
        · exact ⟨by decide, hR⟩
        · exact ⟨by decide, hR⟩
        · exact ⟨by decide, hR⟩
        · exact ⟨by decide, by rw [K128.eval, hRhoV 203 (by decide)]; exact hR⟩
        · exact ⟨by decide, by rw [K128.eval, hRhoV 202 (by decide)]; exact hR⟩
        · exact ⟨by decide, by rw [K128.eval, hRhoV 201 (by decide)]; exact hR⟩
        · exact ⟨by decide, by rw [K128.eval, hRhoV 200 (by decide)]; exact hR⟩
    · intro off e hLk
      rcases List.mem_append.mp (lookupNat_mem hLk) with h1 | h2
      · exact hE8 (off, e) h1
      · have hR := hRo.2.2 (off, e) h2
        dsimp only [mkStackKBuf]
        simp only [roCache8, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h2
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact ⟨by decide, by simpa [K64.eval, hB0, mkRowEnv, kencFlatBases] using hR⟩
    · exact fun cBase cLen cId hC k hk1 hk2 _ => hCh cBase cLen cId hC k hk1 hk2
  | succ j =>
    cases j with
    | zero => simp at hki hoi hci; subst hki; subst hoi; subst hci; exact flatKBuf_matches_rc hB1 hDq1
    | succ _ => simp at hki

private theorem flatKBufsMatch_pair_rho {env : KEnv} {ab0 sym7 : BitVec 64} {rho stk : List (BitVec 8)}
    {kScr16 : List (Nat × K128)} {extra8 : List (Nat × K64)}
    (hB0 : env.bases 0 = ab0) (hB1 : env.bases 1 = sym7)
    (hDq0 : env.dq 0 = .full) (hDq1 : env.dq 1 = .discarded)
    (h200 : env.v128 200 = rhoLane128 rho 200) (h201 : env.v128 201 = rhoLane128 rho 201)
    (h202 : env.v128 202 = rhoLane128 rho 202) (h203 : env.v128 203 = rhoLane128 rho 203)
    (hRo : StackRoOk ab0 rho stk)
    (hK16 : ∀ p ∈ kScr16, p.1 + 16 ≤ 32992 ∧ (stk.drop p.1).take 16 = leBytes128 (p.2.eval env))
    (hE8 : ∀ p ∈ extra8, p.1 + 8 ≤ 32992 ∧ (stk.drop p.1).take 8 = leBytes64 (p.2.eval env)) :
    FlatKBufsMatch env [stk, keccakRcAtom.bytes] [mkStackKBuf kScr16 extra8, rcFlatKBuf]
      [.init ab0 .full stk, .init sym7 .discarded keccakRcAtom.bytes] :=
  flatKBufsMatch_pair (chunk := none) hB0 hB1 hDq0 hDq1 (fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> assumption) hRo hK16 hE8 (fun _ _ _ h => by cases h)

private theorem flatKBufsMatch_pair_mk {env : KEnv} {ab0 sym7 : BitVec 64} {origStk stk : List (BitVec 8)}
    {kb : FlatKBuf} (hB1 : env.bases 1 = sym7) (hDq1 : env.dq 1 = .discarded)
    (h0 : kb.Matches env 0 origStk (.init ab0 .full stk)) :
    FlatKBufsMatch env [origStk, keccakRcAtom.bytes] [kb, rcFlatKBuf]
      [.init ab0 .full stk, .init sym7 .discarded keccakRcAtom.bytes] := by
  refine ⟨rfl, rfl, fun i kbi origi ci hki hoi hci => ?_⟩
  cases i with
  | zero => simp at hki hoi hci; subst hki; subst hoi; subst hci; exact h0
  | succ j => cases j with
    | zero => simp at hki hoi hci; subst hki; subst hoi; subst hci; exact flatKBuf_matches_rc hB1 hDq1
    | succ _ => simp at hki

private theorem flatKBufsMatch_pair_elim {env : KEnv} {ab0 sym7 : BitVec 64}
    {origStk : List (BitVec 8)} {kb' : FlatKBuf} {m' : BufMem}
    (hB0 : env.bases 0 = ab0) (hFull : kb'.full = true)
    (hRc : m'[1]? = some (.init sym7 .discarded keccakRcAtom.bytes))
    (hM : FlatKBufsMatch env [origStk, keccakRcAtom.bytes] [kb', rcFlatKBuf] m') :
    ∃ stk', m' = [.init ab0 .full stk', .init sym7 .discarded keccakRcAtom.bytes] ∧
      kb'.Matches env 0 origStk (.init ab0 .full stk') := by
  have hMLen : m'.length = 2 := hM.1.symm
  rcases m' with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩ <;> simp at hMLen
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hRc; subst hRc
  have hM0 := hM.2.2 0 kb' origStk c0 rfl rfl rfl
  rcases hM0 with ⟨stk', hC0, hF, hL, hB, h16, h8, hCh, hO⟩
  have hDq0 := hF hFull
  rw [hB0, hDq0] at hC0; subst hC0
  exact ⟨stk', rfl, ⟨stk', by rw [hB0, hDq0], hF, hL, hB, h16, h8, hCh, hO⟩⟩

private theorem flatKBufsMatch_pair_elim_at0 {env : KEnv} {ab0 sym7 : BitVec 64}
    {origStk stk : List (BitVec 8)} {kb' : FlatKBuf} {m' : BufMem}
    (hB0 : env.bases 0 = ab0) (hFull : kb'.full = true)
    (hAt0 : m'[0]? = some (.init ab0 .full stk))
    (hRc : m'[1]? = some (.init sym7 .discarded keccakRcAtom.bytes))
    (hM : FlatKBufsMatch env [origStk, keccakRcAtom.bytes] [kb', rcFlatKBuf] m') :
    m' = [.init ab0 .full stk, .init sym7 .discarded keccakRcAtom.bytes] ∧
      kb'.Matches env 0 origStk (.init ab0 .full stk) := by
  obtain ⟨stk', hEq, hM0⟩ := flatKBufsMatch_pair_elim hB0 hFull hRc hM
  have : stk' = stk := by rw [hEq] at hAt0; simp at hAt0; exact hAt0
  subst stk'; exact ⟨hEq, hM0⟩

private theorem rejChunksFoldPure_of_take_eq {bs tgt : List (BitVec 8)} {n c : Nat} {h : List (BitVec 16)}
    (hSl : bs.take (24 * n) = tgt) :
    rejChunksFoldPure bs n c h = rejChunksFoldPure tgt n c h := by
  rw [← hSl]; exact rejChunksFoldPure_congr fun i hi => by rw [List.drop_take, List.take_take]; congr 1; omega

private theorem flatKBuf_clob_empty_eq {env : KEnv} {origStk stk : List (BitVec 8)} {kb : FlatKBuf}
    (hM : kb.Matches env 0 origStk (.init (env.bases 0) (env.dq 0) stk))
    (hEmpty : kb.clob.isEmpty = true) :
    stk = origStk := by
  rcases hM with ⟨bs, hEq, _, _, _, _, _, _, hO⟩
  injection hEq with _ _ hBs; subst hBs
  apply List.ext_getElem?; intro i
  exact hO i fun p hp => by cases hC : kb.clob with | nil => rw [hC] at hp; cases hp | cons _ _ => rw [hC] at hEmpty; simp at hEmpty

private theorem slots16_of_matches {env : KEnv} {origStk stk : List (BitVec 8)} {kb : FlatKBuf}
    {slots : List (Nat × K128)}
    (hM : kb.Matches env 0 origStk (.init (env.bases 0) (env.dq 0) stk))
    (hLen : kb.len = 32992)
    (hSub : slots.all (fun p => lookupNat kb.cache16 p.1 == some p.2) = true) :
    ∀ p ∈ slots, p.1 + 16 ≤ 32992 ∧ (stk.drop p.1).take 16 = leBytes128 (p.2.eval env) := by
  rcases hM with ⟨bs, hEq, _, _, _, h16, _, _, _⟩
  injection hEq with _ _ hBs; subst hBs
  intro p hp
  have hLk : lookupNat kb.cache16 p.1 = some p.2 := eq_of_beq (List.all_eq_true.mp hSub p hp)
  have h := h16 p.1 p.2 hLk
  exact ⟨hLen ▸ h.1, h.2⟩

private theorem slots8_of_matches {env : KEnv} {origStk stk : List (BitVec 8)} {kb : FlatKBuf}
    {slots : List (Nat × K64)}
    (hM : kb.Matches env 0 origStk (.init (env.bases 0) (env.dq 0) stk))
    (hLen : kb.len = 32992)
    (hSub : slots.all (fun p => lookupNat kb.cache8 p.1 == some p.2) = true) :
    ∀ p ∈ slots, p.1 + 8 ≤ 32992 ∧ (stk.drop p.1).take 8 = leBytes64 (p.2.eval env) := by
  rcases hM with ⟨bs, hEq, _, _, _, _, h8, _, _⟩
  injection hEq with _ _ hBs; subst hBs
  intro p hp
  have hLk : lookupNat kb.cache8 p.1 = some p.2 := eq_of_beq (List.all_eq_true.mp hSub p hp)
  have h := h8 p.1 p.2 hLk
  exact ⟨hLen ▸ h.1, h.2⟩

private theorem flatKBuf_matches_len {env : KEnv} {ci : Nat} {origStk stk : List (BitVec 8)}
    {base : BitVec 64} {dq : Dfrac} {kb : FlatKBuf}
    (hM : kb.Matches env ci origStk (.init base dq stk)) : stk.length = kb.len := by
  rcases hM with ⟨bs, hEq, _, hL, _, _, _, _, _⟩
  injection hEq with _ _ hBs; subst hBs; exact hL

private theorem slice_preserved_of_matches {env : KEnv} {origStk stk : List (BitVec 8)} {kb : FlatKBuf}
    {off len : Nat}
    (hM : kb.Matches env 0 origStk (.init (env.bases 0) (env.dq 0) stk))
    (hDisj : allDisjoint kb.clob off len = true) :
    (stk.drop off).take len = (origStk.drop off).take len := by
  rcases hM with ⟨bs, hEq, _, _, _, _, _, _, hO⟩
  injection hEq with _ _ hBs; subst hBs
  exact list_slice_eq_of_getElem? fun j h1 h2 =>
    hO j fun p hp => by
      have hD := (disjointRange_iff _ _ _ _).mp (List.all_eq_true.mp hDisj p hp)
      omega

private theorem cnt_slice_of_checkClampCnt8 {env : KEnv} {origStk stk : List (BitVec 8)} {kb : FlatKBuf}
    {c0 c1 c2 c3 : Nat}
    (hv1 : env.v64 1 = BitVec.ofNat 64 c0) (hv2 : env.v64 2 = BitVec.ofNat 64 c1)
    (hv3 : env.v64 3 = BitVec.ofNat 64 c2) (hv4 : env.v64 4 = BitVec.ofNat 64 c3)
    (hc0 : c0 ≤ 271) (hc1 : c1 ≤ 271) (hc2 : c2 ≤ 271) (hc3 : c3 ≤ 271)
    (hM : kb.Matches env 0 origStk (.init (env.bases 0) (env.dq 0) stk))
    (hLen : kb.len = 32992)
    (hChk : checkClampCnt8 kb = true) :
    (stk.drop 24768).take 32 = packU64x4 (clampSampled c0) (clampSampled c1) (clampSampled c2) (clampSampled c3) := by
  rcases hM with ⟨bs, hEq, _, hBsLen, _, _, h8, _, _⟩
  injection hEq with _ _ hBs; subst hBs
  unfold checkClampCnt8 at hChk
  simp only [Bool.and_eq_true, beq_iff_eq] at hChk
  rcases hChk with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  have hS : ∀ off vid c, lookupNat kb.cache8 off = some (.clamp256 (.var vid)) →
      env.v64 vid = BitVec.ofNat 64 c → c ≤ 271 →
      (stk.drop off).take 8 = leBytes64 (BitVec.ofNat 64 (clampSampled c)) := fun off vid c hLk hv hc => by
    rw [(h8 off _ hLk).2, clamp256_eval_of_le271 hv hc]
  unfold packU64x4
  refine list_eq_concat4 (k := 8) (by simp [hBsLen, hLen])
    (by rw [slice_of_slice (by omega), Nat.add_zero]; exact hS 24768 1 c0 h0 hv1 hc0)
    (by rw [slice_of_slice (by omega)]; exact hS 24776 2 c1 h1 hv2 hc1)
    (by rw [slice_of_slice (by omega)]; exact hS 24784 3 c2 h2 hv3 hc2)
    (by rw [slice_of_slice (by omega)]; exact hS 24792 4 c3 h3 hv4 hc3)

private theorem cnt_slice_col {stk : List (BitVec 8)} {c0 c1 c2 c3 col : Nat}
    (hCol : col < 4) (hCnt : (stk.drop 24768).take 32 = packU64x4 c0 c1 c2 c3) :
    (stk.drop (24768 + 8 * col)).take 8 = leBytes64 (BitVec.ofNat 64 (getU64x4 c0 c1 c2 c3 col)) := by
  rw [← slice_of_slice (o1 := 24768) (l1 := 32) (o2 := 8 * col) (l2 := 8) (by omega), hCnt]
  exact drop_take_packU64x4 c0 c1 c2 c3 col hCol

private theorem cntSym8_of_packU64x4 {env : KEnv} {stk : List (BitVec 8)} {c0 c1 c2 c3 : Nat}
    (hv1 : env.v64 1 = BitVec.ofNat 64 c0) (hv2 : env.v64 2 = BitVec.ofNat 64 c1)
    (hv3 : env.v64 3 = BitVec.ofNat 64 c2) (hv4 : env.v64 4 = BitVec.ofNat 64 c3)
    (hCnt : (stk.drop 24768).take 32 = packU64x4 c0 c1 c2 c3) :
    ∀ p ∈ cntSym8, p.1 + 8 ≤ 32992 ∧ (stk.drop p.1).take 8 = leBytes64 (p.2.eval env) := by
  intro p hp; simp only [cntSym8, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨by decide, by simpa [K64.eval, hv1, getU64x4] using cnt_slice_col (col := 0) (by decide) hCnt⟩
  · exact ⟨by decide, by simpa [K64.eval, hv2, getU64x4] using cnt_slice_col (col := 1) (by decide) hCnt⟩
  · exact ⟨by decide, by simpa [K64.eval, hv3, getU64x4] using cnt_slice_col (col := 2) (by decide) hCnt⟩
  · exact ⟨by decide, by simpa [K64.eval, hv4, getU64x4] using cnt_slice_col (col := 3) (by decide) hCnt⟩

private theorem cntZero8_of_packU64x4 {env : KEnv} {stk : List (BitVec 8)}
    (hCnt : (stk.drop 24768).take 32 = packU64x4 0 0 0 0) :
    ∀ p ∈ cntZero8, p.1 + 8 ≤ 32992 ∧ (stk.drop p.1).take 8 = leBytes64 (p.2.eval env) := by
  intro p hp; simp only [cntZero8, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨by decide, by simpa [K64.eval, getU64x4] using cnt_slice_col (col := 0) (by decide) hCnt⟩
  · exact ⟨by decide, by simpa [K64.eval, getU64x4] using cnt_slice_col (col := 1) (by decide) hCnt⟩
  · exact ⟨by decide, by simpa [K64.eval, getU64x4] using cnt_slice_col (col := 2) (by decide) hCnt⟩
  · exact ⟨by decide, by simpa [K64.eval, getU64x4] using cnt_slice_col (col := 3) (by decide) hCnt⟩

private theorem b96ArgsK_eval_congr {e1 e2 : KEnv} {o01 o23 o01' o23' : Nat}
    (hB0 : e1.bases 0 = e2.bases 0) (hB1 : e1.bases 1 = e2.bases 1)
    (hV0 : e1.v64 0 = e2.v64 0)
    (h01 : ∀ k < 25, e1.v128 (o01 + k) = e2.v128 (o01' + k))
    (h23 : ∀ k < 25, e1.v128 (o23 + k) = e2.v128 (o23' + k)) :
    (b96ArgsK o01 o23).map (KSymVal.evalVal e1) = (b96ArgsK o01' o23').map (KSymVal.evalVal e2) := by
  simp only [b96ArgsK, List.map_cons, List.map_nil, KSymVal.evalVal, K64.eval, K128.eval,
    hB0, hB1, hV0,
    h01 0 (by decide), h01 1 (by decide), h01 2 (by decide), h01 4 (by decide), h01 7 (by decide),
    h01 8 (by decide), h01 9 (by decide), h01 10 (by decide), h01 11 (by decide), h01 12 (by decide),
    h01 13 (by decide), h01 16 (by decide), h01 17 (by decide), h01 18 (by decide), h01 20 (by decide),
    h01 21 (by decide), h01 22 (by decide), h01 23 (by decide), h01 24 (by decide),
    h23 6 (by decide), h23 12 (by decide), h23 13 (by decide), h23 14 (by decide), h23 19 (by decide),
    h23 20 (by decide), h23 21 (by decide), h23 22 (by decide)]

private theorem b96KScrSlotsK_congr {e1 e2 : KEnv} {o01 o23 o01' o23' : Nat} {stk : List (BitVec 8)}
    (h01 : ∀ k < 25, e1.v128 (o01 + k) = e2.v128 (o01' + k))
    (h23 : ∀ k < 25, e1.v128 (o23 + k) = e2.v128 (o23' + k))
    (hSlots : ∀ p ∈ b96KScrSlotsK o01 o23, p.1 + 16 ≤ 32992 ∧ (stk.drop p.1).take 16 = leBytes128 (p.2.eval e1)) :
    ∀ p ∈ b96KScrSlotsK o01' o23', p.1 + 16 ≤ 32992 ∧ (stk.drop p.1).take 16 = leBytes128 (p.2.eval e2) := by
  have hLt : b96KScrSpec.all (fun x => match x.2 with | .inl k => decide (k < 25) | .inr k => decide (k < 25)) = true := by
    decide
  intro p hp
  rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
  have hq := hSlots _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
  have hkx := List.all_eq_true.mp hLt x hx
  cases hX2 : x.2 with
  | inl k => simp only [hX2, decide_eq_true_eq] at hkx hq ⊢; simpa [K128.eval, h01 k hkx] using hq
  | inr k => simp only [hX2, decide_eq_true_eq] at hkx hq ⊢; simpa [K128.eval, h23 k hkx] using hq

private def k128IsVar : K128 → Bool | .var _ => true | _ => false

private theorem slots16_preserved_below_2608 {e1 e2 : KEnv} {stk1 stk2 : List (BitVec 8)}
    {slots : List (Nat × K128)}
    (hSlotsOk : slots.all (fun p => decide (p.1 + 16 ≤ 2608) && k128IsVar p.2) = true)
    (hV128 : ∀ i, e2.v128 i = e1.v128 i)
    (hOut : ∀ i, (i < 2608 ∨ 4784 ≤ i) → (i < 24768 ∨ 24800 ≤ i) → stk2[i]? = stk1[i]?)
    (hK16 : ∀ p ∈ slots, p.1 + 16 ≤ 32992 ∧ (stk1.drop p.1).take 16 = leBytes128 (p.2.eval e1)) :
    ∀ p ∈ slots, p.1 + 16 ≤ 32992 ∧ (stk2.drop p.1).take 16 = leBytes128 (p.2.eval e2) := by
  intro p hp
  have hP := List.all_eq_true.mp hSlotsOk p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
  have h1 := hK16 p hp
  have hSl : (stk2.drop p.1).take 16 = (stk1.drop p.1).take 16 :=
    list_slice_eq_of_getElem? fun j hj1 hj2 => hOut j (Or.inl (by omega)) (Or.inl (by omega))
  have hEv : p.2.eval e2 = p.2.eval e1 := by
    cases h2 : p.2 with
    | var id => exact hV128 id
    | _ => simp [h2, k128IsVar] at hP
  exact ⟨h1.1, by rw [hSl, hEv]; exact h1.2⟩

private theorem runKBrChain_preserves_len_full {fn : V4Fn} {symMap : SymId → Option KSymVal}
    {allocaMap : AllocaId → Option KSymVal} {n : Nat} {b b' : BlockId}
    {sa sa' : List KSymVal} {kbs kbs' : List FlatKBuf}
    (h : runKBrChain fn symMap allocaMap n b sa kbs = some (b', sa', kbs')) :
    kbs'.length = kbs.length ∧
    ∀ (i : Nat) (kb kb' : FlatKBuf), kbs[i]? = some kb → kbs'[i]? = some kb' → kb'.len = kb.len ∧ kb'.full = kb.full := by
  induction n generalizing b sa kbs with
  | zero => cases h; exact ⟨rfl, fun _ _ _ a b => by rw [a, Option.some.injEq] at b; subst b; exact ⟨rfl, rfl⟩⟩
  | succ n ih =>
    unfold runKBrChain stepKBrBlock at h
    cases hBlk : fn.blocks[b]? with | none => simp [hBlk] at h | some blk =>
    simp only [hBlk, Option.bind_some] at h
    cases hOps : stepKOps symMap allocaMap blk.ops sa.reverse kbs with | none => simp [hOps] at h | some q =>
    rcases q with ⟨se1, kbs1⟩; simp only [hOps, Option.bind_some] at h
    cases hT : blk.term <;> simp only [hT, Option.bind_some] at h <;> try cases h
    obtain ⟨hL1, hP1⟩ := stepKOps_preserves_len_full hOps; obtain ⟨hL2, hP2⟩ := ih h
    refine ⟨hL2.trans hL1, fun i kb kb' hki hki' => ?_⟩
    have hiLt : i < kbs1.length := hL1.symm ▸ (List.getElem?_eq_some_iff.mp hki).1
    have p1 := hP1 i kb (kbs1[i]'hiLt) hki (List.getElem?_eq_getElem hiLt)
    have p2 := hP2 i (kbs1[i]'hiLt) kb' (List.getElem?_eq_getElem hiLt) hki'
    exact ⟨p2.1.trans p1.1, p2.2.trans p1.2⟩

private theorem stepKCondBrBlock_preserves_len_full {fn : V4Fn} {symMap : SymId → Option KSymVal}
    {allocaMap : AllocaId → Option KSymVal} {b tb fb : BlockId} {cb : KBool}
    {sa ta fa : List KSymVal} {kbs kbs' : List FlatKBuf}
    (h : stepKCondBrBlock fn symMap allocaMap b sa kbs = some (cb, tb, ta, fb, fa, kbs')) :
    kbs'.length = kbs.length ∧
    ∀ (i : Nat) (kb kb' : FlatKBuf), kbs[i]? = some kb → kbs'[i]? = some kb' → kb'.len = kb.len ∧ kb'.full = kb.full := by
  unfold stepKCondBrBlock at h
  cases hBlk : fn.blocks[b]? with | none => simp [hBlk] at h | some blk =>
  simp only [hBlk, Option.bind_some] at h
  cases hOps : stepKOps symMap allocaMap blk.ops sa.reverse kbs with | none => simp [hOps] at h | some q =>
  rcases q with ⟨se1, kbs1⟩; simp only [hOps, Option.bind_some] at h
  cases hT : blk.term <;> simp only [hT] at h <;> try cases h
  rename_i cv _ _ _ _; cases hc : kEnvGet se1 cv <;> simp only [hc] at h <;> cases h
  exact stepKOps_preserves_len_full hOps

private theorem runKScriptStep_preserves_len_full {passSyms : List KSymVal} {step : KScriptStep}
    {b b' : BlockId} {sa sa' : List KSymVal} {kb kb' : FlatKBuf}
    (h : runKScriptStep passSyms step b sa kb = some (b', sa', kb')) :
    kb'.len = kb.len ∧ kb'.full = kb.full := by
  cases step with
  | brChain n =>
    unfold runKScriptStep at h
    cases hR : runKBrChain mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap n b sa [kb, rcFlatKBuf] with | none => simp [hR] at h | some q =>
    rcases q with ⟨bq, sq, kbq⟩; simp only [hR, Option.bind_some] at h
    cases kbq with | nil => simp at h | cons a r1 =>
    cases r1 with | nil => simp at h | cons c r2 =>
    cases r2 with | cons _ _ => simp at h | nil =>
    simp only at h; split at h; swap; · cases h
    simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, _, rfl⟩
    exact (runKBrChain_preserves_len_full hR).2 0 kb a rfl rfl
  | keccak _ _ _ _ _ =>
    unfold runKScriptStep at h; dsimp only at h; split at h; swap; · cases h
    simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, _, rfl⟩; exact ⟨rfl, rfl⟩

private theorem runKScript_preserves_len_full {passSyms : List KSymVal} {steps : List KScriptStep}
    {b b' : BlockId} {sa sa' : List KSymVal} {kb kb' : FlatKBuf}
    (h : runKScript passSyms steps b sa kb = some (b', sa', kb')) :
    kb'.len = kb.len ∧ kb'.full = kb.full := by
  induction steps generalizing b sa kb with
  | nil => cases h; exact ⟨rfl, rfl⟩
  | cons st rest ih =>
    unfold runKScript at h
    cases h1 : runKScriptStep passSyms st b sa kb with | none => simp [h1] at h | some q =>
    rcases q with ⟨b1, sa1, kb1⟩; simp only [h1, Option.bind_some] at h
    exact ⟨(ih h).1.trans (runKScriptStep_preserves_len_full h1).1, (ih h).2.trans (runKScriptStep_preserves_len_full h1).2⟩

/-! ### 6.2 `b14..b22` (`K1` → `b18` → `K2`) -/

private theorem bufReaches_b14_to_b22
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    {rho stk : List (BitVec 8)} {r : Nat} {rs : RegEnv}
    (hRho : rho.length = 32) (hr : r < 4) (hAlign : (ab 0).toNat % 16 = 0)
    (hRo : StackRoOk (ab 0) rho stk)
    (hK16 : ∀ p ∈ b14InitKScr, p.1 + 16 ≤ 32992 ∧
      (stk.drop p.1).take 16 = leBytes128 (p.2.eval (mkInitEnv (ab 0) (symAddr 7) rho r)))
    (hCnt0 : (stk.drop 24768).take 32 = packU64x4 0 0 0 0)
    (hCont : ∀ stk',
      stk'.length = 32992 →
      (∀ i, ¬ isScratchByte i → stk'[i]? = stk[i]?) →
      (∀ i, 2608 ≤ i → i < 4784 → stk'[i]? = stk[i]?) →
      (stk'.drop 24768).take 32 = packU64x4 0 0 0 0 →
      (∀ p ∈ b22KScrSlotsK, p.1 + 16 ≤ 32992 ∧
        (stk'.drop p.1).take 16 = leBytes128 (p.2.eval (mkInitEnv (ab 0) (symAddr 7) rho r))) →
      BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 22
        ((kExitK kPassRowSyms 75 kencK2Cfg).map (KSymVal.evalVal (mkInitEnv (ab 0) (symAddr 7) rho r))) rs
        [.init (ab 0) .full stk', .init (symAddr 7) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 14
      (b13K1ParamsK.map (KSymVal.evalVal (mkInitEnv (ab 0) (symAddr 7) rho r))) rs
      [.init (ab 0) .full stk, .init (symAddr 7) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  set env := mkInitEnv (ab 0) (symAddr 7) rho r
  have hB0 : env.bases 0 = ab 0 := rfl
  have hB1 : env.bases 1 = symAddr 7 := rfl
  have hK1In : ∀ p ∈ kencK1Cfg.inSlots, ∀ k, p.2 = some k →
      (stk.drop p.1.toNat).take 16 = leBytes128 (dualLane (shake128InitState rho r 0) (shake128InitState rho r 1) k) := by
    intro p hp k hpk
    have hEq : p = (1680#64, some 7) := by
      have : ∀ p ∈ kencK1Cfg.inSlots, p.2.isSome → p = (1680#64, some 7) := by decide
      exact this p hp (by simp [hpk])
    subst hEq; cases hpk
    have h0 := (hK16 (1680, .const 0#128) (by decide)).2
    have hz := KyberSampleKeccak.hw_lane_zero rho r 0 1 7 (by omega) (by omega) (by omega)
    simpa [K128.eval, ← hz] using h0
  rw [b13K1ParamsK_eval_eq (ab 0) (symAddr 7) hr]
  refine bufReaches_keccak24_of_check kencK1Cfg kencK1_chk (by decide : (0 : Nat) ≠ 1) (by decide)
    hRo.1 hK1In rfl rfl fun stk1 hLen1 hOut1 hPres1 => ?_
  have hOutLanes1 : ∀ k < 25, env.v128 (0 + k) =
      dualLane (keccakF1600 (shake128InitState rho r 0)) (keccakF1600 (shake128InitState rho r 1)) k := fun k hk => by
    simp only [Nat.zero_add, env, mkInitEnv, hk, ↓reduceIte]
    rw [keccakF1600_shake128InitState hRho r 0, keccakF1600_shake128InitState hRho r 1]
  have hExit1 : evalLoopExitArgs (ab 0) (keccakF1600 (shake128InitState rho r 0)) (keccakF1600 (shake128InitState rho r 1))
      (symAddr 7) (kPassRowSyms.map (KSymVal.evalVal env)) kencK1Cfg.exitArgs =
      (kExitK kPassRowSyms 0 kencK1Cfg).map (KSymVal.evalVal env) := by
    rw [← hB0, ← hB1]; exact (kExitK_eval (by decide) hOutLanes1).symm
  rw [hExit1]
  have hM0 := flatKBufsMatch_pair_rho hB0 hB1 rfl rfl rfl rfl rfl rfl hRo hK16 (cntZero8_of_packU64x4 hCnt0)
  have hM1 := flatKBufsMatch_pair_mk hB1 rfl
    (flatKBuf_matches_after_keccak24 (hM0.2.2 0 _ _ _ rfl rfl rfl) rfl hLen1 (by decide) hOut1 (by decide) hOutLanes1 hPres1)
  obtain ⟨kb18, hR18, hClob18, hNoPoly18, hNoCnt18, hL1504, hL1536, hL1920, hPost22⟩ := checkB18FE_sound b18_chk_fe
  obtain ⟨hKb18Len, hKb18Full⟩ := (runKBrChain_preserves_len_full hR18).2 0 b18InKBuf kb18 rfl rfl
  refine bufReaches_of_runKBrChain hAlign (kencSymMap_ok hB1) (kencAllocaMap_ok hB0)
    1 18 19 _ _ [b18InKBuf, rcFlatKBuf] [kb18, rcFlatKBuf] _ hR18 hM1 fun m2 hM2 hRo2 => ?_
  have hRc2 : m2[1]? = some (.init (symAddr 7) .discarded keccakRcAtom.bytes) := (hRo2 1 rfl).trans rfl
  obtain ⟨stk2, rfl, hM2_0⟩ := flatKBufsMatch_pair_elim hB0 hKb18Full hRc2 hM2
  have hLen2 : stk2.length = 32992 := (flatKBuf_matches_len hM2_0).trans hKb18Len
  have hK2In : ∀ p ∈ kencK2Cfg.inSlots, ∀ k, p.2 = some k →
      (stk2.drop p.1.toNat).take 16 = leBytes128 (dualLane (shake128InitState rho r 2) (shake128InitState rho r 3) k) := by
    rcases hM2_0 with ⟨bs, hEq, _, _, _, h16, _, _, _⟩; injection hEq with _ _ hBs; subst hBs
    intro p hp k hpk
    have hMem : p = (1504#64, some 7) ∨ p = (1536#64, some 9) ∨ p = (1920#64, some 4) :=
      (by decide : ∀ p ∈ kencK2Cfg.inSlots, p.2.isSome → p = (1504#64, some 7) ∨ p = (1536#64, some 9) ∨ p = (1920#64, some 4)) p hp (by simp [hpk])
    rcases hMem with rfl | rfl | rfl <;> cases hpk
    · simpa [K128.eval, ← KyberSampleKeccak.hw_lane_zero rho r 2 3 7 (by omega) (by omega) (by omega)] using (h16 1504 _ hL1504).2
    · simpa [K128.eval, ← KyberSampleKeccak.hw_lane_zero rho r 2 3 9 (by omega) (by omega) (by omega)] using (h16 1536 _ hL1536).2
    · simpa [K128.eval, b18BitK, b18BslK, mkInitEnv] using (h16 1920 _ hL1920).2.trans (congrArg leBytes128 (b18_lane4_eq_dual rho hr))
  rw [b18K2ParamsK_eval_eq (ab 0) (symAddr 7) hr]
  refine bufReaches_keccak24_of_check kencK2Cfg kencK2_chk (by decide : (0 : Nat) ≠ 1) (by decide)
    hLen2 hK2In rfl rfl fun stk3 hLen3 hOut3 hPres3 => ?_
  have hOutLanes2 : ∀ k < 25, env.v128 (75 + k) =
      dualLane (keccakF1600 (shake128InitState rho r 2)) (keccakF1600 (shake128InitState rho r 3)) k := fun k hk => by
    simp only [env, mkInitEnv, show ¬(75 + k < 25) by omega, show ¬(75 + k < 50) by omega,
      show ¬(75 + k < 75) by omega, show 75 + k < 100 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [keccakF1600_shake128InitState hRho r 2, keccakF1600_shake128InitState hRho r 3]
  have hExit2 : evalLoopExitArgs (ab 0) (keccakF1600 (shake128InitState rho r 2)) (keccakF1600 (shake128InitState rho r 3))
      (symAddr 7) (kPassRowSyms.map (KSymVal.evalVal env)) kencK2Cfg.exitArgs =
      (kExitK kPassRowSyms 75 kencK2Cfg).map (KSymVal.evalVal env) := by
    rw [← hB0, ← hB1]; exact (kExitK_eval (by decide) hOutLanes2).symm
  rw [hExit2]
  have hM3_0 := flatKBuf_matches_after_keccak24 hM2_0 (by simpa [b18InKBuf, updateKBufAfterKeccak, mkStackKBuf] using hKb18Len)
    hLen3 (by decide) hOut3 (by decide) hOutLanes2 hPres3
  have hK2SlotsIn : ∀ o ∈ kencK2Cfg.slots.map Prod.fst, inScratchRange o 16 = true := by decide
  have hK2NoPoly : ∀ o ∈ kencK2Cfg.slots.map Prod.fst, o + 16 ≤ 2608 ∨ 4784 ≤ o := by decide
  have hK2NoCnt : ∀ o ∈ kencK2Cfg.slots.map Prod.fst, o + 16 ≤ 24768 ∨ 24800 ≤ o := by decide
  exact hCont stk3 hLen3
    (fun i hi => (hPres3 i fun o ho => not_isScratchByte_outside (hK2SlotsIn o ho) hi).trans (flatKBuf_preserves_nonScratch hM2_0 hClob18 i hi))
    (fun i h1 h2 => (hPres3 i fun o ho => by have := hK2NoPoly o ho; omega).trans
      (by rcases hM2_0 with ⟨bs, hEq, _, _, _, _, _, _, hO⟩; injection hEq with _ _ hBs; subst hBs
          exact hO i fun p hp => by have := (disjointRange_iff _ _ _ _).mp (List.all_eq_true.mp hNoPoly18 p hp); omega))
    (by rw [← hCnt0, ← slice_preserved_of_matches hM2_0 hNoCnt18]
        exact list_slice_eq_of_getElem? fun j h1 h2 => hPres3 j fun o ho => by have := hK2NoCnt o ho; omega)
    (slots16_of_matches hM3_0 (by simpa [updateKBufAfterKeccak, b18InKBuf, mkStackKBuf] using hKb18Len) hPost22)

/-! ### 6.3 `b23..b51` (`K3 → K4 → K5 → K6` + 12-Block Rate Extraction) -/

private theorem bufReaches_b23_to_b51
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    {rho stk : List (BitVec 8)} {r : Nat} {rs : RegEnv}
    (hAlign : (ab 0).toNat % 16 = 0)
    (hRo : StackRoOk (ab 0) rho stk)
    (hK16 : ∀ p ∈ b23KScrSlotsK, p.1 + 16 ≤ 32992 ∧
      (stk.drop p.1).take 16 = leBytes128 (p.2.eval (mkInitEnv (ab 0) (symAddr 7) rho r)))
    (hCnt0 : (stk.drop 24768).take 32 = packU64x4 0 0 0 0)
    (hCont : ∀ stk',
      stk'.length = 32992 →
      (∀ i, ¬ isScratchByte i → stk'[i]? = stk[i]?) →
      (stk'.drop 2608).take 2176 = (stk.drop 2608).take 2176 →
      (stk'.drop 24768).take 32 = packU64x4 0 0 0 0 →
      (∀ p ∈ b51KScrSlotsK, p.1 + 16 ≤ 32992 ∧
        (stk'.drop p.1).take 16 = leBytes128 (p.2.eval (mkInitEnv (ab 0) (symAddr 7) rho r))) →
      (stk'.drop 28896).take 504 = shake128FirstBlocks (shake128Seed rho r 0) 3 →
      (stk'.drop 29400).take 504 = shake128FirstBlocks (shake128Seed rho r 1) 3 →
      (stk'.drop 29904).take 504 = shake128FirstBlocks (shake128Seed rho r 2) 3 →
      (stk'.drop 30408).take 504 = shake128FirstBlocks (shake128Seed rho r 3) 3 →
      BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 51
        (b51ArgsK.map (KSymVal.evalVal (mkInitEnv (ab 0) (symAddr 7) rho r))) rs
        [.init (ab 0) .full stk', .init (symAddr 7) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 23
      ((kParamsK kPassRowSyms 0 kencK3Cfg).map (KSymVal.evalVal (mkInitEnv (ab 0) (symAddr 7) rho r))) rs
      [.init (ab 0) .full stk, .init (symAddr 7) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  set env := mkInitEnv (ab 0) (symAddr 7) rho r
  have hB0 : env.bases 0 = ab 0 := rfl
  have hB1 : env.bases 1 = symAddr 7 := rfl
  have hL : ∀ p < 6, ∀ k < 25, env.v128 (25 * p + k) = dualLane (initStates rho r (2 * p)) (initStates rho r (2 * p + 1)) k := fun p hp k hk => by
    simpa [initStateOf, show (25 * p + k) / 25 = p by omega, show (25 * p + k) % 25 = k by omega] using
      mkInitEnv_v128_initStates (ab0 := ab 0) (sym7 := symAddr 7) (rho := rho) (r := r) (i := 25 * p + k) (by omega)
  rcases checkKScriptPhaseCore_elim b23_to_b33_chk with ⟨kb1, hRun1, hClob1, hNoPoly1, hNoCnt1, _, hS16_1, _, _⟩
  rcases checkKScriptPhaseCore_elim b33_to_b42_chk with ⟨kb2, hRun2, hClob2, hNoPoly2, hNoCnt2, _, hS16_2, _, _⟩
  rcases checkKScriptPhaseCore_elim b42_to_b44_chk with ⟨kb3a, hRun3a, hClob3a, hNoPoly3a, hNoCnt3a, _, hS16_3a, hS8_3a, _⟩
  rcases checkKScriptPhaseCore_elim b44_to_b46_chk with ⟨kb3, hRun3, hClob3, hNoPoly3, hNoCnt3, _, hS16_3, hS8_3, hBlksA⟩
  rcases checkKScriptPhaseCore_elim b46_to_b48_chk with ⟨kb4a, hRun4a, hClob4a, hNoPoly4a, hNoCnt4a, hPres4aR, hS16_4a, hS8_4a, hBlksB1⟩
  rcases checkKScriptPhaseCore_elim b48_to_b51_chk with ⟨kb4, hRun4, hClob4, hNoPoly4, hNoCnt4, hPres4R, hS16_4, _, hBlksB2⟩
  obtain ⟨hKb1Len, hKb1Full⟩ := runKScript_preserves_len_full hRun1
  obtain ⟨hKb2Len, hKb2Full⟩ := runKScript_preserves_len_full hRun2
  obtain ⟨hKb3aLen, hKb3aFull⟩ := runKScript_preserves_len_full hRun3a
  obtain ⟨hKb3Len, hKb3Full⟩ := runKScript_preserves_len_full hRun3
  obtain ⟨hKb4aLen, hKb4aFull⟩ := runKScript_preserves_len_full hRun4a
  obtain ⟨hKb4Len, hKb4Full⟩ := runKScript_preserves_len_full hRun4
  have hM0 := flatKBufsMatch_pair_rho hB0 hB1 rfl rfl rfl rfl rfl rfl hRo hK16 (cntZero8_of_packU64x4 hCnt0)
  refine bufReaches_of_runKScript hB0 hB1 hAlign b23To33Script 23 33 _ _ _ kb1 _ (fun bid exitBid kcfg inOff outOff hMem => by
    simp only [b23To33Script, List.mem_cons, List.not_mem_nil, or_false, false_or, reduceCtorEq] at hMem
    rcases hMem with h | h <;> (injection h with h1 h2 h3 h4 h5; subst h1; subst h2; subst h3; subst h4; subst h5)
    · exact ⟨8, initStates rho r 0, initStates rho r 1, kencK3_chk, hL 0 (by decide), hL 1 (by decide)⟩
    · exact ⟨8, initStates rho r 2, initStates rho r 3, kencK4_chk, hL 1 (by decide), hL 2 (by decide)⟩)
    rfl hM0 hRun1 fun m1 hM1 hRc1 => ?_
  obtain ⟨stk1, rfl, hM1_0⟩ := flatKBufsMatch_pair_elim hB0 hKb1Full hRc1 hM1
  have hLen1 : stk1.length = 32992 := (flatKBuf_matches_len hM1_0).trans hKb1Len
  have hPres1 := flatKBuf_preserves_nonScratch hM1_0 hClob1
  have hRo1 := stackRoOk_of_pres hRo hLen1 hPres1
  have hPoly1 := slice_preserved_of_matches hM1_0 hNoPoly1
  have hCnt1 : (stk1.drop 24768).take 32 = packU64x4 0 0 0 0 := (slice_preserved_of_matches hM1_0 hNoCnt1).trans hCnt0
  have hM1' := flatKBufsMatch_pair_rho hB0 hB1 rfl rfl rfl rfl rfl rfl hRo1 (slots16_of_matches hM1_0 hKb1Len hS16_1) (cntZero8_of_packU64x4 hCnt1)
  refine bufReaches_of_runKScript hB0 hB1 hAlign b33To42Script 33 42 _ _ _ kb2 _ (fun bid exitBid kcfg inOff outOff hMem => by
    simp only [b33To42Script, List.mem_cons, List.not_mem_nil, or_false, false_or, reduceCtorEq] at hMem
    rcases hMem with h | h <;> (injection h with h1 h2 h3 h4 h5; subst h1; subst h2; subst h3; subst h4; subst h5)
    · exact ⟨8, initStates rho r 6, initStates rho r 7, kencK5_chk, hL 3 (by decide), hL 4 (by decide)⟩
    · exact ⟨8, initStates rho r 8, initStates rho r 9, kencK6_chk, hL 4 (by decide), hL 5 (by decide)⟩)
    rfl hM1' hRun2 fun m2 hM2 hRc2 => ?_
  obtain ⟨stk2, rfl, hM2_0⟩ := flatKBufsMatch_pair_elim hB0 hKb2Full hRc2 hM2
  have hLen2 : stk2.length = 32992 := (flatKBuf_matches_len hM2_0).trans hKb2Len
  have hPres2 := flatKBuf_preserves_nonScratch hM2_0 hClob2
  have hRo2 := stackRoOk_of_pres hRo1 hLen2 hPres2
  have hPoly2 := (slice_preserved_of_matches hM2_0 hNoPoly2).trans hPoly1
  have hCnt2 : (stk2.drop 24768).take 32 = packU64x4 0 0 0 0 := (slice_preserved_of_matches hM2_0 hNoCnt2).trans hCnt1
  have hM2' := flatKBufsMatch_pair_rho hB0 hB1 rfl rfl rfl rfl rfl rfl hRo2 (slots16_of_matches hM2_0 hKb2Len hS16_2) (cntZero8_of_packU64x4 hCnt2)
  refine bufReaches_of_runKScript hB0 hB1 hAlign b42To44Script 42 44 _ _ _ kb3a _ (fun _ _ _ _ _ hMem => by
    simp only [b42To44Script, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hMem)
    rfl hM2' hRun3a fun m3a hM3a hRc3a => ?_
  obtain ⟨stk3a, rfl, hM3a_0⟩ := flatKBufsMatch_pair_elim hB0 hKb3aFull hRc3a hM3a
  have hLen3a : stk3a.length = 32992 := (flatKBuf_matches_len hM3a_0).trans hKb3aLen
  have hPres3a := flatKBuf_preserves_nonScratch hM3a_0 hClob3a
  have hRo3a := stackRoOk_of_pres hRo2 hLen3a hPres3a
  have hPoly3a := (slice_preserved_of_matches hM3a_0 hNoPoly3a).trans hPoly2
  have hCnt3a : (stk3a.drop 24768).take 32 = packU64x4 0 0 0 0 := (slice_preserved_of_matches hM3a_0 hNoCnt3a).trans hCnt2
  have hM3a' := flatKBufsMatch_pair_rho hB0 hB1 rfl rfl rfl rfl rfl rfl hRo3a
    (slots16_of_matches hM3a_0 hKb3aLen hS16_3a) (slots8_of_matches hM3a_0 hKb3aLen hS8_3a)
  refine bufReaches_of_runKScript hB0 hB1 hAlign b44To46Script 44 46 _ _ _ kb3 _ (fun _ _ _ _ _ hMem => by
    simp only [b44To46Script, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hMem)
    rfl hM3a' hRun3 fun m3 hM3 hRc3 => ?_
  obtain ⟨stk3, rfl, hM3_0⟩ := flatKBufsMatch_pair_elim hB0 hKb3Full hRc3 hM3
  have hLen3 : stk3.length = 32992 := (flatKBuf_matches_len hM3_0).trans hKb3Len
  have hPres3 := flatKBuf_preserves_nonScratch hM3_0 hClob3
  have hRo3 := stackRoOk_of_pres hRo3a hLen3 hPres3
  have hPoly3 := (slice_preserved_of_matches hM3_0 hNoPoly3).trans hPoly3a
  have hCnt3 : (stk3.drop 24768).take 32 = packU64x4 0 0 0 0 := (slice_preserved_of_matches hM3_0 hNoCnt3).trans hCnt3a
  have hM3' := flatKBufsMatch_pair_rho hB0 hB1 rfl rfl rfl rfl rfl rfl hRo3
    (slots16_of_matches hM3_0 hKb3Len hS16_3) (slots8_of_matches hM3_0 hKb3Len hS8_3)
  refine bufReaches_of_runKScript hB0 hB1 hAlign b46To48Script 46 48 _ _ _ kb4a _ (fun _ _ _ _ _ hMem => by
    simp only [b46To48Script, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hMem)
    rfl hM3' hRun4a fun m4a hM4a hRc4a => ?_
  obtain ⟨stk4a, rfl, hM4a_0⟩ := flatKBufsMatch_pair_elim hB0 hKb4aFull hRc4a hM4a
  have hLen4a : stk4a.length = 32992 := (flatKBuf_matches_len hM4a_0).trans hKb4aLen
  have hPres4a := flatKBuf_preserves_nonScratch hM4a_0 hClob4a
  have hRo4a := stackRoOk_of_pres hRo3 hLen4a hPres4a
  have hPoly4a := (slice_preserved_of_matches hM4a_0 hNoPoly4a).trans hPoly3
  have hCnt4a : (stk4a.drop 24768).take 32 = packU64x4 0 0 0 0 := (slice_preserved_of_matches hM4a_0 hNoCnt4a).trans hCnt3
  have hM4a' := flatKBufsMatch_pair_rho hB0 hB1 rfl rfl rfl rfl rfl rfl hRo4a
    (slots16_of_matches hM4a_0 hKb4aLen hS16_4a) (slots8_of_matches hM4a_0 hKb4aLen hS8_4a)
  refine bufReaches_of_runKScript hB0 hB1 hAlign b48To51Script 48 51 _ _ _ kb4 _ (fun _ _ _ _ _ hMem => by
    simp only [b48To51Script, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hMem)
    rfl hM4a' hRun4 fun m4 hM4 hRc4 => ?_
  obtain ⟨stk4, rfl, hM4_0⟩ := flatKBufsMatch_pair_elim hB0 hKb4Full hRc4 hM4
  have hLen4 : stk4.length = 32992 := (flatKBuf_matches_len hM4_0).trans hKb4Len
  have hPres4 := flatKBuf_preserves_nonScratch hM4_0 hClob4
  have hBlkA : ∀ off sIdx, (off, sIdx) ∈ initBufBlockChecksA → (off, 168) ∈ b46PresRanges → (off, 168) ∈ b48PresRanges →
      (stk4.drop off).take 168 = keccakExtractRate 21 (initStates rho r sIdx) := fun off sIdx hMem hR1 hR2 =>
    (slice_preserved_of_matches hM4_0 (List.all_eq_true.mp hPres4R (off, 168) hR2)).trans
      ((slice_preserved_of_matches hM4a_0 (List.all_eq_true.mp hPres4aR (off, 168) hR1)).trans
        (slice168_of_checkKBufBlock hM3_0 (fun _ hi => mkInitEnv_v128_initStates hi) (List.all_eq_true.mp hBlksA (off, sIdx) hMem)))
  have hBlkB1 : ∀ off sIdx, (off, sIdx) ∈ initBufBlockChecksB1 → (off, 168) ∈ b48PresRanges →
      (stk4.drop off).take 168 = keccakExtractRate 21 (initStates rho r sIdx) := fun off sIdx hMem hR2 =>
    (slice_preserved_of_matches hM4_0 (List.all_eq_true.mp hPres4R (off, 168) hR2)).trans
      (slice168_of_checkKBufBlock hM4a_0 (fun _ hi => mkInitEnv_v128_initStates hi) (List.all_eq_true.mp hBlksB1 (off, sIdx) hMem))
  have hBlkB2 : ∀ off sIdx, (off, sIdx) ∈ initBufBlockChecksB2 →
      (stk4.drop off).take 168 = keccakExtractRate 21 (initStates rho r sIdx) := fun off sIdx hMem =>
    slice168_of_checkKBufBlock hM4_0 (fun _ hi => mkInitEnv_v128_initStates hi) (List.all_eq_true.mp hBlksB2 (off, sIdx) hMem)
  have hS : ∀ col o0 o1 o2 s0 s1 s2,
      (stk4.drop o0).take 168 = keccakExtractRate 21 (initStates rho r s0) →
      (stk4.drop o1).take 168 = keccakExtractRate 21 (initStates rho r s1) →
      (stk4.drop o2).take 168 = keccakExtractRate 21 (initStates rho r s2) →
      o1 = o0 + 168 → o2 = o0 + 336 →
      initStates rho r s0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho r col) →
      initStates rho r s1 = keccakF1600 (keccakAbsorb 21 0x1f#8 (shake128Seed rho r col)) →
      initStates rho r s2 = keccakF1600 (keccakF1600 (keccakAbsorb 21 0x1f#8 (shake128Seed rho r col))) →
      (stk4.drop o0).take 504 = shake128FirstBlocks (shake128Seed rho r col) 3 := fun col o0 o1 o2 s0 s1 s2 h0 h1 h2 ho1 ho2 hs0 hs1 hs2 => by
    subst ho1; subst ho2; rw [← KyberSampleKeccak.shake128FirstBlocks_three_of_absorb rfl]
    exact list_eq_concat3_slice (k := 168) (by rw [← hs0]; exact h0) (by rw [← hs1]; exact h1) (by rw [← hs2]; exact h2)
  exact hCont stk4 hLen4
    (fun i hi => (hPres4 i hi).trans ((hPres4a i hi).trans ((hPres3 i hi).trans ((hPres3a i hi).trans ((hPres2 i hi).trans (hPres1 i hi))))))
    ((slice_preserved_of_matches hM4_0 hNoPoly4).trans hPoly4a)
    ((slice_preserved_of_matches hM4_0 hNoCnt4).trans hCnt4a)
    (slots16_of_matches hM4_0 hKb4Len hS16_4)
    (hS 0 28896 29064 29232 0 2 4 (hBlkB2 28896 0 (by decide)) (hBlkA 29064 2 (by decide) (by decide) (by decide)) (hBlkA 29232 4 (by decide) (by decide) (by decide)) rfl rfl rfl rfl rfl)
    (hS 1 29400 29568 29736 1 3 5 (hBlkB2 29400 1 (by decide)) (hBlkA 29568 3 (by decide) (by decide) (by decide)) (hBlkA 29736 5 (by decide) (by decide) (by decide)) rfl rfl rfl rfl rfl)
    (hS 2 29904 30072 30240 6 8 10 (hBlkB1 29904 6 (by decide) (by decide)) (hBlkB2 30072 8 (by decide)) (hBlkB2 30240 10 (by decide)) rfl rfl rfl rfl rfl)
    (hS 3 30408 30576 30744 7 9 11 (hBlkB2 30408 7 (by decide)) (hBlkB2 30576 9 (by decide)) (hBlkB2 30744 11 (by decide)) rfl rfl rfl rfl rfl)

/-! ### 6.4 `b96..b110` (`K7 → K8` Refill Permute & 4-Block Rate Extraction) -/

private theorem bufReaches_b96_to_b110
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    {rho stk : List (BitVec 8)} {r c0 c1 c2 c3 : Nat} {s0 s1 s2 s3 : KeccakState} {rs : RegEnv}
    (hAlign : (ab 0).toNat % 16 = 0)
    (hRo : StackRoOk (ab 0) rho stk)
    (hK16 : ∀ p ∈ b96KScrSlotsK 0 25, p.1 + 16 ≤ 32992 ∧
      (stk.drop p.1).take 16 = leBytes128 (p.2.eval (mkRefillEnv (ab 0) (symAddr 7) rho r c0 c1 c2 c3 s0 s1 s2 s3 [])))
    (hCnt : (stk.drop 24768).take 32 = packU64x4 c0 c1 c2 c3)
    (hCont : ∀ stk',
      stk'.length = 32992 →
      (∀ i, ¬ isScratchByte i → stk'[i]? = stk[i]?) →
      (stk'.drop 2608).take 2176 = (stk.drop 2608).take 2176 →
      (stk'.drop 24768).take 32 = packU64x4 c0 c1 c2 c3 →
      (∀ p ∈ b110KScrSlotsK, p.1 + 16 ≤ 32992 ∧
        (stk'.drop p.1).take 16 = leBytes128 (p.2.eval (mkRefillEnv (ab 0) (symAddr 7) rho r c0 c1 c2 c3 s0 s1 s2 s3 []))) →
      (stk'.drop 26816).take 168 = keccakExtractRate 21 (keccakF1600 s0) →
      (stk'.drop 26984).take 168 = keccakExtractRate 21 (keccakF1600 s1) →
      (stk'.drop 27152).take 168 = keccakExtractRate 21 (keccakF1600 s2) →
      (stk'.drop 27320).take 168 = keccakExtractRate 21 (keccakF1600 s3) →
      BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 110
        (b110ArgsK.map (KSymVal.evalVal (mkRefillEnv (ab 0) (symAddr 7) rho r c0 c1 c2 c3 s0 s1 s2 s3 []))) rs
        [.init (ab 0) .full stk', .init (symAddr 7) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 96
      ((b96ArgsK 0 25).map (KSymVal.evalVal (mkRefillEnv (ab 0) (symAddr 7) rho r c0 c1 c2 c3 s0 s1 s2 s3 []))) rs
      [.init (ab 0) .full stk, .init (symAddr 7) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  set env := mkRefillEnv (ab 0) (symAddr 7) rho r c0 c1 c2 c3 s0 s1 s2 s3 []
  have hB0 : env.bases 0 = ab 0 := rfl
  have hB1 : env.bases 1 = symAddr 7 := rfl
  rcases checkRefillCore_elim b96_to_b110_chk with
    ⟨b101, s101, kb101, kb110, hRunA, hRunB, hClob, hNoPoly, hNoCnt, hSlots110, hBlks⟩
  have hKbLen : kb110.len = 32992 := (runKScript_preserves_len_full hRunB).1.trans (runKScript_preserves_len_full hRunA).1
  have hKbFull : kb110.full = true := (runKScript_preserves_len_full hRunB).2.trans (runKScript_preserves_len_full hRunA).2
  have hM0 := flatKBufsMatch_pair_rho hB0 hB1 rfl rfl rfl rfl rfl rfl hRo hK16 (cntSym8_of_packU64x4 rfl rfl rfl rfl hCnt)
  have hLRef : ∀ p < 4, ∀ k < 25, env.v128 (25 * p + k) =
      dualLane (refillStates s0 s1 s2 s3 (2 * p)) (refillStates s0 s1 s2 s3 (2 * p + 1)) k := fun p hp k hk => by
    simpa [initStateOf, show (25 * p + k) / 25 = p by omega, show (25 * p + k) % 25 = k by omega] using
      mkRefillEnv_v128_refillStates (ab0 := ab 0) (sym7 := symAddr 7) (rho := rho) (polyBs := [])
        (r := r) (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) (s0 := s0) (s1 := s1) (s2 := s2) (s3 := s3) (i := 25 * p + k) (by omega)
  refine bufReaches_of_runKScript hB0 hB1 hAlign [.brChain 1, .keccak 97 101 kencK7Cfg 0 50]
    96 b101 _ s101 _ kb101 _ (fun bid exitBid kcfg inOff outOff hMem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, reduceCtorEq] at hMem
      injection hMem with h1 h2 h3 h4 h5; subst h1; subst h2; subst h3; subst h4; subst h5
      exact ⟨8, s0, s1, kencK7_chk, hLRef 0 (by decide), hLRef 2 (by decide)⟩)
    rfl hM0 hRunA fun m1 hM1 hRc1 => ?_
  refine bufReaches_of_runKScript hB0 hB1 hAlign [.brChain 2, .keccak 103 107 kencK8Cfg 25 75, .brChain 2]
    b101 110 s101 b110ArgsK kb101 kb110 m1 (fun bid exitBid kcfg inOff outOff hMem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, reduceCtorEq] at hMem
      injection hMem with h1 h2 h3 h4 h5; subst h1; subst h2; subst h3; subst h4; subst h5
      exact ⟨8, s2, s3, kencK8_chk, hLRef 1 (by decide), hLRef 3 (by decide)⟩)
    hRc1 hM1 hRunB fun m2 hM2 hRc2 => ?_
  obtain ⟨stk2, rfl, hM2_0⟩ := flatKBufsMatch_pair_elim hB0 hKbFull hRc2 hM2
  have hBlk : ∀ off sIdx, (off, sIdx) ∈ refillBufBlockChecks →
      (stk2.drop off).take 168 = keccakExtractRate 21 (refillStates s0 s1 s2 s3 sIdx) := fun off sIdx hMem =>
    slice168_of_checkKBufBlock hM2_0 (fun _ hi => mkRefillEnv_v128_refillStates hi) (List.all_eq_true.mp hBlks (off, sIdx) hMem)
  exact hCont stk2 ((flatKBuf_matches_len hM2_0).trans hKbLen) (flatKBuf_preserves_nonScratch hM2_0 hClob)
    (slice_preserved_of_matches hM2_0 hNoPoly) (by rw [← hCnt]; exact slice_preserved_of_matches hM2_0 hNoCnt)
    (slots16_of_matches hM2_0 hKbLen hSlots110)
    (hBlk 26816 4 (by decide)) (hBlk 26984 5 (by decide)) (hBlk 27152 6 (by decide)) (hBlk 27320 7 (by decide))

/-! ### 6.5 `b148..b151`, Refill Loop (`b96`), `b89..b95`, `b152..b157`, `b23..b157`, & `b12` -/

private theorem bufReaches_b148_to_b96_or_b152
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    {rho stk : List (BitVec 8)} {r c0 c1 c2 c3 : Nat} {s0 s1 s2 s3 : KeccakState} {rs : RegEnv}
    (hAlign : (ab 0).toNat % 16 = 0)
    (hc0 : c0 ≤ 271) (hc1 : c1 ≤ 271) (hc2 : c2 ≤ 271) (hc3 : c3 ≤ 271)
    (hRo : StackRoOk (ab 0) rho stk)
    (hK16 : ∀ p ∈ b110KScrSlotsK, p.1 + 16 ≤ 32992 ∧
      (stk.drop p.1).take 16 = leBytes128 (p.2.eval (mkRefillEnv (ab 0) (symAddr 7) rho r c0 c1 c2 c3 s0 s1 s2 s3 [])))
    (hCnt : (stk.drop 24768).take 32 = packU64x4 c0 c1 c2 c3)
    (hLoop : (c0 < 256 ∨ c1 < 256 ∨ c2 < 256 ∨ c3 < 256) →
      ∀ stk', stk'.length = 32992 →
        (∀ i, ¬ isScratchByte i → stk'[i]? = stk[i]?) →
        (stk'.drop 2608).take 2176 = (stk.drop 2608).take 2176 →
        (stk'.drop 24768).take 32 = packU64x4 (clampSampled c0) (clampSampled c1) (clampSampled c2) (clampSampled c3) →
        (∀ p ∈ b96KScrSlotsK 0 25, p.1 + 16 ≤ 32992 ∧
          (stk'.drop p.1).take 16 = leBytes128 (p.2.eval (mkRefillEnv (ab 0) (symAddr 7) rho r
            (clampSampled c0) (clampSampled c1) (clampSampled c2) (clampSampled c3)
            (keccakF1600 s0) (keccakF1600 s1) (keccakF1600 s2) (keccakF1600 s3) []))) →
        BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 96
          ((b96ArgsK 0 25).map (KSymVal.evalVal (mkRefillEnv (ab 0) (symAddr 7) rho r
            (clampSampled c0) (clampSampled c1) (clampSampled c2) (clampSampled c3)
            (keccakF1600 s0) (keccakF1600 s1) (keccakF1600 s2) (keccakF1600 s3) []))) rs
          [.init (ab 0) .full stk', .init (symAddr 7) .discarded keccakRcAtom.bytes] arm64BufRawSem)
    (hDone : (256 ≤ c0 ∧ 256 ≤ c1 ∧ 256 ≤ c2 ∧ 256 ≤ c3) →
      ∀ stk', stk'.length = 32992 →
        (∀ i, ¬ isScratchByte i → stk'[i]? = stk[i]?) →
        (stk'.drop 2608).take 2176 = (stk.drop 2608).take 2176 →
        BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 152
          (b152ArgsK.map (KSymVal.evalVal (mkRowEnv (ab 0) (symAddr 7) rho r))) rs
          [.init (ab 0) .full stk', .init (symAddr 7) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 148
      (b148ArgsK.map (KSymVal.evalVal (mkRefillEnv (ab 0) (symAddr 7) rho r c0 c1 c2 c3 s0 s1 s2 s3 []))) rs
      [.init (ab 0) .full stk, .init (symAddr 7) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  set env := mkRefillEnv (ab 0) (symAddr 7) rho r c0 c1 c2 c3 s0 s1 s2 s3 []
  set envNext := mkRefillEnv (ab 0) (symAddr 7) rho r (clampSampled c0) (clampSampled c1) (clampSampled c2) (clampSampled c3)
    (keccakF1600 s0) (keccakF1600 s1) (keccakF1600 s2) (keccakF1600 s3) []
  have hB0 : env.bases 0 = ab 0 := rfl
  have hB1 : env.bases 1 = symAddr 7 := rfl
  obtain ⟨fa3, fa2, fa1, kb148, h148, hClob, hNoPoly, hSlots96, hClamp, h149, h150, h151⟩ :=
    checkB148To151FE_sound b148_to_b151_chk_fe
  obtain ⟨hKbLen, hKbFull⟩ := (stepKCondBrBlock_preserves_len_full h148).2 0 _ kb148 rfl rfl
  have hM0 := flatKBufsMatch_pair_rho hB0 hB1 rfl rfl rfl rfl rfl rfl hRo hK16 (cntSym8_of_packU64x4 rfl rfl rfl rfl hCnt)
  have hShift01 : ∀ k < 25, env.v128 (50 + k) = envNext.v128 (0 + k) := fun k hk => by
    simp [env, envNext, mkRefillEnv, show ¬(50 + k < 25) by omega, show ¬(50 + k < 50) by omega, show 50 + k < 75 by omega, hk]
  have hShift23 : ∀ k < 25, env.v128 (75 + k) = envNext.v128 (25 + k) := fun k hk => by
    simp [env, envNext, mkRefillEnv, show ¬(75 + k < 25) by omega, show ¬(75 + k < 50) by omega, show ¬(75 + k < 75) by omega, show 75 + k < 100 by omega, show ¬(25 + k < 25) by omega, show 25 + k < 50 by omega]
  have hArgs96 := b96ArgsK_eval_congr (e1 := env) (e2 := envNext) rfl rfl rfl hShift01 hShift23
  have hMkLoop : ∀ m', FlatKBufsMatch env [stk, keccakRcAtom.bytes] [kb148, rcFlatKBuf] m' →
      m'[1]? = some (.init (symAddr 7) .discarded keccakRcAtom.bytes) →
      (c0 < 256 ∨ c1 < 256 ∨ c2 < 256 ∨ c3 < 256) →
      BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 96
        ((b96ArgsK 50 75).map (KSymVal.evalVal env)) rs m' arm64BufRawSem := fun m' hM' hRc' hNeed => by
    obtain ⟨stk', rfl, hM0'⟩ := flatKBufsMatch_pair_elim hB0 hKbFull hRc' hM'
    rw [hArgs96]
    exact hLoop hNeed stk' ((flatKBuf_matches_len hM0').trans hKbLen) (flatKBuf_preserves_nonScratch hM0' hClob)
      (slice_preserved_of_matches hM0' hNoPoly)
      (cnt_slice_of_checkClampCnt8 rfl rfl rfl rfl hc0 hc1 hc2 hc3 hM0' hKbLen hClamp)
      (b96KScrSlotsK_congr hShift01 hShift23 (slots16_of_matches hM0' hKbLen hSlots96))
  refine bufReaches_of_stepKCondBr hAlign (kencSymMap_ok hB1) (kencAllocaMap_ok hB0) h148 hM0 fun m1 hM1 hRo1 => ?_
  have hRc1 : m1[1]? = some (.init (symAddr 7) .discarded keccakRcAtom.bytes) := (hRo1 1 rfl).trans rfl
  rw [kbool_lt256_eval_of_le271 rfl hc3]
  by_cases h3 : c3 < 256
  · simp only [h3, decide_true, ↓reduceIte]; exact hMkLoop m1 hM1 hRc1 (Or.inr (Or.inr (Or.inr h3)))
  · simp only [h3, decide_false]
    refine bufReaches_of_stepKCondBr hAlign (kencSymMap_ok hB1) (kencAllocaMap_ok hB0) h149 hM1 fun m2 hM2 hRo2 => ?_
    have hRc2 : m2[1]? = some (.init (symAddr 7) .discarded keccakRcAtom.bytes) := (hRo2 1 rfl).trans hRc1
    rw [kbool_lt256_eval_of_le271 rfl hc2]
    by_cases h2 : c2 < 256
    · simp only [h2, decide_true, ↓reduceIte]; exact hMkLoop m2 hM2 hRc2 (Or.inr (Or.inr (Or.inl h2)))
    · simp only [h2, decide_false]
      refine bufReaches_of_stepKCondBr hAlign (kencSymMap_ok hB1) (kencAllocaMap_ok hB0) h150 hM2 fun m3 hM3 hRo3 => ?_
      have hRc3 : m3[1]? = some (.init (symAddr 7) .discarded keccakRcAtom.bytes) := (hRo3 1 rfl).trans hRc2
      rw [kbool_lt256_eval_of_le271 rfl hc1]
      by_cases h1 : c1 < 256
      · simp only [h1, decide_true, ↓reduceIte]; exact hMkLoop m3 hM3 hRc3 (Or.inr (Or.inl h1))
      · simp only [h1, decide_false]
        refine bufReaches_of_stepKCondBr hAlign (kencSymMap_ok hB1) (kencAllocaMap_ok hB0) h151 hM3 fun m4 hM4 hRo4 => ?_
        have hRc4 : m4[1]? = some (.init (symAddr 7) .discarded keccakRcAtom.bytes) := (hRo4 1 rfl).trans hRc3
        rw [show KBool.eval env (.not (.and (.uge64 (.var 1) (.const 255#64)) (.not (.eq64 (.sub (.var 1) (.const 255#64)) (.const 0#64))))) = !decide (256 ≤ c0) by
          rw [KBool.eval, kbool_ge256_eval_of_le271 rfl hc0]]
        by_cases h0 : c0 < 256
        · simp only [show ¬(256 ≤ c0) by omega, decide_false, Bool.not_false, ↓reduceIte]; exact hMkLoop m4 hM4 hRc4 (Or.inl h0)
        · simp only [show 256 ≤ c0 by omega, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨stk4, rfl, hM04⟩ := flatKBufsMatch_pair_elim hB0 hKbFull hRc4 hM4
          exact hDone ⟨by omega, by omega, by omega, by omega⟩ stk4 ((flatKBuf_matches_len hM04).trans hKbLen)
            (flatKBuf_preserves_nonScratch hM04 hClob) (slice_preserved_of_matches hM04 hNoPoly)

private theorem bufReaches_b96_refill_loop
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    {rho : List (BitVec 8)} {r : Nat} {rs : RegEnv}
    (hAlign : (ab 0).toNat % 16 = 0)
    (fuel : Nat) :
    ∀ (extra c0 c1 c2 c3 : Nat) (h0 h1 h2 h3 : List (BitVec 16)) (stk : List (BitVec 8)),
      (∀ c < 4, 256 ≤ (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r c) (extra + fuel + 3))).length) →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r 0) (extra + 3))) c0 h0 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r 1) (extra + 3))) c1 h1 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r 2) (extra + 3))) c2 h2 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r 3) (extra + 3))) c3 h3 →
      (c0 < 256 ∨ c1 < 256 ∨ c2 < 256 ∨ c3 < 256) →
      StackRoOk (ab 0) rho stk →
      (stk.drop 2608).take 544 = packHalfwordsLE h0 →
      (stk.drop 3152).take 544 = packHalfwordsLE h1 →
      (stk.drop 3696).take 544 = packHalfwordsLE h2 →
      (stk.drop 4240).take 544 = packHalfwordsLE h3 →
      (stk.drop 24768).take 32 = packU64x4 c0 c1 c2 c3 →
      (∀ p ∈ b96KScrSlotsK 0 25, p.1 + 16 ≤ 32992 ∧
        (stk.drop p.1).take 16 = leBytes128 (p.2.eval (mkRefillEnv (ab 0) (symAddr 7) rho r c0 c1 c2 c3
          (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho r 0)))
          (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho r 1)))
          (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho r 2)))
          (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho r 3))) []))) →
      (∀ stk' extra' h0' h1' h2' h3',
        stk'.length = 32992 →
        (∀ i, ¬ isScratchByte i → stk'[i]? = stk[i]?) →
        RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r 0) (extra' + 3))) 256 h0' →
        RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r 1) (extra' + 3))) 256 h1' →
        RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r 2) (extra' + 3))) 256 h2' →
        RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r 3) (extra' + 3))) 256 h3' →
        (stk'.drop 2608).take 544 = packHalfwordsLE h0' →
        (stk'.drop 3152).take 544 = packHalfwordsLE h1' →
        (stk'.drop 3696).take 544 = packHalfwordsLE h2' →
        (stk'.drop 4240).take 544 = packHalfwordsLE h3' →
        BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 152
          (b152ArgsK.map (KSymVal.evalVal (mkRowEnv (ab 0) (symAddr 7) rho r))) rs
          [.init (ab 0) .full stk', .init (symAddr 7) .discarded keccakRcAtom.bytes] arm64BufRawSem) →
      BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 96
        ((b96ArgsK 0 25).map (KSymVal.evalVal (mkRefillEnv (ab 0) (symAddr 7) rho r c0 c1 c2 c3
          (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho r 0)))
          (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho r 1)))
          (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho r 2)))
          (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho r 3))) []))) rs
        [.init (ab 0) .full stk, .init (symAddr 7) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  induction fuel with
  | zero =>
    intro extra c0 c1 c2 c3 h0 h1 h2 h3 stk hTerm hcl0 hcl1 hcl2 hcl3 hNeed
    exfalso
    have hGe0 := hTerm 0 (by omega); have hGe1 := hTerm 1 (by omega)
    have hGe2 := hTerm 2 (by omega); have hGe3 := hTerm 3 (by omega)
    simp only [Nat.add_zero] at hGe0 hGe1 hGe2 hGe3
    rcases hNeed with h | h | h | h
    · exact absurd (hcl0.lt256_iff.mp h) (by omega)
    · exact absurd (hcl1.lt256_iff.mp h) (by omega)
    · exact absurd (hcl2.lt256_iff.mp h) (by omega)
    · exact absurd (hcl3.lt256_iff.mp h) (by omega)
  | succ fuel ih =>
    intro extra c0 c1 c2 c3 h0 h1 h2 h3 stk hTerm hcl0 hcl1 hcl2 hcl3 _ hRo hS0 hS1 hS2 hS3 hCnt hK16 hCont
    set s0 := keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho r 0))
    set s1 := keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho r 1))
    set s2 := keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho r 2))
    set s3 := keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho r 3))
    refine bufReaches_b96_to_b110 hAlign hRo hK16 hCnt
      fun stk1 hLen1 hPres1 hPoly1 hCnt1 hK16_1 hR0 hR1 hR2 hR3 => ?_
    set env := mkRefillEnv (ab 0) (symAddr 7) rho r c0 c1 c2 c3 s0 s1 s2 s3 []
    have hS0_1 := polySlot_of_poly2176_eq (off := 0) (by decide) hPoly1 hS0
    have hS1_1 := polySlot_of_poly2176_eq (off := 544) (by decide) hPoly1 hS1
    have hS2_1 := polySlot_of_poly2176_eq (off := 1088) (by decide) hPoly1 hS2
    have hS3_1 := polySlot_of_poly2176_eq (off := 1632) (by decide) hPoly1 hS3
    have hB110Eq : b110ArgsK.map (KSymVal.evalVal env) =
        ([KSymVal.evalVal env (.k64 (.add (.var 0) (.const 1#64))),
          .int .w64 (ab 0 + 26816#64 + 11#64), .int .w64 0#64] ++
         b110TailK.map (KSymVal.evalVal env)) := by
      simp only [b110ArgsK, List.map_append, List.map_cons, List.map_nil, KSymVal.evalVal, K64.eval]
      have h26827 : env.bases 0 + 26827#64 = ab 0 + 26816#64 + 11#64 := by
        show ab 0 + 26827#64 = ab 0 + 26816#64 + 11#64; bv_solve
      rw [h26827]
    rw [hB110Eq]
    refine bufReaches_rej4Cols_flat false kencRej4Cols2_chk
      (KSymVal.evalVal env (.k64 (.add (.var 0) (.const 1#64))))
      (b110TailK.map (KSymVal.evalVal env))
      rfl rfl rfl rfl (by have := hcl0.1.2; omega) (by have := hcl1.1.2; omega)
      (by have := hcl2.1.2; omega) (by have := hcl3.1.2; omega)
      hcl0.1.1 hcl1.1.1 hcl2.1.1 hcl3.1.1 hLen1 hS0_1 hS1_1 hS2_1 hS3_1 hCnt1 (stkIdx := 0) rfl
      fun stk2 hLen2 hS0_2 hS1_2 hS2_2 hS3_2 hCnt2 hOut2 => ?_
    simp only [Bool.false_eq_true, ↓reduceIte, List.set] at hS0_2 hS1_2 hS2_2 hS3_2 hCnt2 ⊢
    rw [rejChunksFoldPure_of_take_eq (n := 7) hR0] at hS0_2 hCnt2
    rw [rejChunksFoldPure_of_take_eq (n := 7) hR1] at hS1_2 hCnt2
    rw [rejChunksFoldPure_of_take_eq (n := 7) hR2] at hS2_2 hCnt2
    rw [rejChunksFoldPure_of_take_eq (n := 7) hR3] at hS3_2 hCnt2
    have hStepRaw : ∀ k (sk : KeccakState) (ck : Nat) (hk : List (BitVec 16)),
        sk = keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho r k)) →
        RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r k) (extra + 3))) ck hk →
        RejSlotRawInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r k) (extra + 1 + 3)))
          (rejChunksFoldPure (keccakExtractRate 21 (keccakF1600 sk)) 7 ck hk).1
          (rejChunksFoldPure (keccakExtractRate 21 (keccakF1600 sk)) 7 ck hk).2 := by
      intro k sk ck hk hSk hCl
      have hStep := rejChunksFoldPure_step_chunks hCl (n := 7) (blk := keccakExtractRate 21 (keccakF1600 sk))
        (keccakExtractRate21_length (keccakF1600 sk))
      rw [show extra + 1 + 3 = (extra + 3) + 1 by omega,
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Candidates_shake128FirstBlocks_succ,
        show extra + 3 = (extra + 2) + 1 by omega,
        ← (KyberSampleKeccak.shake128BlockAt_of_permute_succ hSk).2]
      exact hStep
    have hRaw0 := hStepRaw 0 s0 c0 h0 rfl hcl0
    have hRaw1 := hStepRaw 1 s1 c1 h1 rfl hcl1
    have hRaw2 := hStepRaw 2 s2 c2 h2 rfl hcl2
    have hRaw3 := hStepRaw 3 s3 c3 h3 rfl hcl3
    generalize rejChunksFoldPure (keccakExtractRate 21 (keccakF1600 s0)) 7 c0 h0 = r0 at hS0_2 hCnt2 hRaw0
    generalize rejChunksFoldPure (keccakExtractRate 21 (keccakF1600 s1)) 7 c1 h1 = r1 at hS1_2 hCnt2 hRaw1
    generalize rejChunksFoldPure (keccakExtractRate 21 (keccakF1600 s2)) 7 c2 h2 = r2 at hS2_2 hCnt2 hRaw2
    generalize rejChunksFoldPure (keccakExtractRate 21 (keccakF1600 s3)) 7 c3 h3 = r3 at hS3_2 hCnt2 hRaw3
    have hPres2 : ∀ i, ¬ isScratchByte i → stk2[i]? = stk[i]? := fun i hi =>
      (hOut2 i (by unfold isScratchByte at hi; omega) (by unfold isScratchByte at hi; omega)).trans (hPres1 i hi)
    have hRo2 : StackRoOk (ab 0) rho stk2 := stackRoOk_of_pres hRo hLen2 hPres2
    have hK16_2 : ∀ p ∈ b110KScrSlotsK, p.1 + 16 ≤ 32992 ∧
        (stk2.drop p.1).take 16 = leBytes128 (p.2.eval (mkRefillEnv (ab 0) (symAddr 7) rho r r0.1 r1.1 r2.1 r3.1 s0 s1 s2 s3 [])) :=
      slots16_preserved_below_2608 (e1 := env) (by decide) (fun _ => rfl) hOut2 hK16_1
    have hArgs148 : KSymVal.evalVal env (.k64 (.add (.var 0) (.const 1#64))) :: b110TailK.map (KSymVal.evalVal env) =
        b148ArgsK.map (KSymVal.evalVal (mkRefillEnv (ab 0) (symAddr 7) rho r r0.1 r1.1 r2.1 r3.1 s0 s1 s2 s3 [])) := rfl
    rw [hArgs148]
    refine bufReaches_b148_to_b96_or_b152 hAlign (rejSlotRawInv_le_271 hRaw0) (rejSlotRawInv_le_271 hRaw1)
      (rejSlotRawInv_le_271 hRaw2) (rejSlotRawInv_le_271 hRaw3) hRo2 hK16_2 hCnt2 ?_ ?_
    · intro hNeed' stk3 hLen3 hPres3 hPoly3 hCnt3 hK16_3
      have hPres30 : ∀ i, ¬ isScratchByte i → stk3[i]? = stk[i]? := fun i hi => (hPres3 i hi).trans (hPres2 i hi)
      have hPermSucc : ∀ k, keccakF1600 (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho r k))) =
          keccakPermuteN (extra + 1 + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho r k)) := fun k => by
        rw [show extra + 1 + 2 = (extra + 2) + 1 by omega]; exact (KyberSampleKeccak.shake128BlockAt_of_permute_succ rfl).1
      simp only [s0, s1, s2, s3, hPermSucc] at hK16_3 ⊢
      exact ih (extra + 1) (clampSampled r0.1) (clampSampled r1.1) (clampSampled r2.1) (clampSampled r3.1)
        r0.2 r1.2 r2.2 r3.2 stk3
        (fun c hc => by rw [show extra + 1 + fuel + 3 = extra + (fuel + 1) + 3 by omega]; exact hTerm c hc)
        hRaw0.clamp hRaw1.clamp hRaw2.clamp hRaw3.clamp (clampSampled_or4_lt_256 hNeed')
        (stackRoOk_of_pres hRo2 hLen3 hPres3)
        (polySlot_of_poly2176_eq (off := 0) (by decide) hPoly3 hS0_2)
        (polySlot_of_poly2176_eq (off := 544) (by decide) hPoly3 hS1_2)
        (polySlot_of_poly2176_eq (off := 1088) (by decide) hPoly3 hS2_2)
        (polySlot_of_poly2176_eq (off := 1632) (by decide) hPoly3 hS3_2) hCnt3 hK16_3
        fun stk' extra' h0' h1' h2' h3' hLen' hPres' =>
          hCont stk' extra' h0' h1' h2' h3' hLen' (fun i hi => (hPres' i hi).trans (hPres30 i hi))
    · intro ⟨hGe0, hGe1, hGe2, hGe3⟩ stk3 hLen3 hPres3 hPoly3
      exact hCont stk3 (extra + 1) r0.2 r1.2 r2.2 r3.2 hLen3 (fun i hi => (hPres3 i hi).trans (hPres2 i hi))
        (by rw [← clampSampled_eq_256_of_ge hGe0]; exact hRaw0.clamp)
        (by rw [← clampSampled_eq_256_of_ge hGe1]; exact hRaw1.clamp)
        (by rw [← clampSampled_eq_256_of_ge hGe2]; exact hRaw2.clamp)
        (by rw [← clampSampled_eq_256_of_ge hGe3]; exact hRaw3.clamp)
        (polySlot_of_poly2176_eq (off := 0) (by decide) hPoly3 hS0_2)
        (polySlot_of_poly2176_eq (off := 544) (by decide) hPoly3 hS1_2)
        (polySlot_of_poly2176_eq (off := 1088) (by decide) hPoly3 hS2_2)
        (polySlot_of_poly2176_eq (off := 1632) (by decide) hPoly3 hS3_2)

private theorem bufReaches_b89_to_b152
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    {rho stk : List (BitVec 8)} {r c0 c1 c2 c3 : Nat} {h0 h1 h2 h3 : List (BitVec 16)} {rs : RegEnv}
    (hRho : rho.length = 32) (hr : r < 4) (hMat : Shake128MatrixTerminates rho 4)
    (hAlign : (ab 0).toNat % 16 = 0)
    (hRaw0 : RejSlotRawInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r 0) 3)) c0 h0)
    (hRaw1 : RejSlotRawInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r 1) 3)) c1 h1)
    (hRaw2 : RejSlotRawInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r 2) 3)) c2 h2)
    (hRaw3 : RejSlotRawInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r 3) 3)) c3 h3)
    (hRo : StackRoOk (ab 0) rho stk)
    (hS0 : (stk.drop 2608).take 544 = packHalfwordsLE h0)
    (hS1 : (stk.drop 3152).take 544 = packHalfwordsLE h1)
    (hS2 : (stk.drop 3696).take 544 = packHalfwordsLE h2)
    (hS3 : (stk.drop 4240).take 544 = packHalfwordsLE h3)
    (hCnt : (stk.drop 24768).take 32 = packU64x4 c0 c1 c2 c3)
    (hK16 : ∀ p ∈ b51KScrSlotsK, p.1 + 16 ≤ 32992 ∧
      (stk.drop p.1).take 16 = leBytes128 (p.2.eval (mkB89Env (ab 0) (symAddr 7) rho r c0 c1 c2 c3 [])))
    (hCont : ∀ stk' extra' h0' h1' h2' h3',
      stk'.length = 32992 →
      (∀ i, ¬ isScratchByte i → stk'[i]? = stk[i]?) →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r 0) (extra' + 3))) 256 h0' →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r 1) (extra' + 3))) 256 h1' →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r 2) (extra' + 3))) 256 h2' →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r 3) (extra' + 3))) 256 h3' →
      (stk'.drop 2608).take 544 = packHalfwordsLE h0' →
      (stk'.drop 3152).take 544 = packHalfwordsLE h1' →
      (stk'.drop 3696).take 544 = packHalfwordsLE h2' →
      (stk'.drop 4240).take 544 = packHalfwordsLE h3' →
      BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 152
        (b152ArgsK.map (KSymVal.evalVal (mkRowEnv (ab 0) (symAddr 7) rho r))) rs
        [.init (ab 0) .full stk', .init (symAddr 7) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 89
      (b89ArgsK.map (KSymVal.evalVal (mkB89Env (ab 0) (symAddr 7) rho r c0 c1 c2 c3 []))) rs
      [.init (ab 0) .full stk, .init (symAddr 7) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  set env := mkB89Env (ab 0) (symAddr 7) rho r c0 c1 c2 c3 []
  set envRef := mkRefillEnv (ab 0) (symAddr 7) rho r (clampSampled c0) (clampSampled c1) (clampSampled c2) (clampSampled c3)
    (keccakPermuteN 2 (keccakAbsorb 21 0x1f#8 (shake128Seed rho r 0)))
    (keccakPermuteN 2 (keccakAbsorb 21 0x1f#8 (shake128Seed rho r 1)))
    (keccakPermuteN 2 (keccakAbsorb 21 0x1f#8 (shake128Seed rho r 2)))
    (keccakPermuteN 2 (keccakAbsorb 21 0x1f#8 (shake128Seed rho r 3))) []
  have hB0 : env.bases 0 = ab 0 := rfl
  have hB1 : env.bases 1 = symAddr 7 := rfl
  have hc0 := rejSlotRawInv_le_271 hRaw0; have hc1 := rejSlotRawInv_le_271 hRaw1
  have hc2 := rejSlotRawInv_le_271 hRaw2; have hc3 := rejSlotRawInv_le_271 hRaw3
  obtain ⟨maxExtra, hTerm⟩ := shake128Row4_witness hRho hMat hr
  obtain ⟨ta3, fa3, ta2, fa2, ta1, fa1, fa0, kb89, h89, hClob, hNoPoly, hSlots96, hClamp, hR94, h90, hR95a, h91, hR95b, h92, hR93⟩ :=
    checkB89To95FE_sound b89_to_b95_chk_fe
  obtain ⟨hKbLen, hKbFull⟩ := (stepKCondBrBlock_preserves_len_full h89).2 0 _ kb89 rfl rfl
  have hM0 := flatKBufsMatch_pair_rho hB0 hB1 rfl rfl rfl rfl rfl rfl hRo hK16 (cntSym8_of_packU64x4 rfl rfl rfl rfl hCnt)
  have hShift01 : ∀ k < 25, env.v128 (50 + k) = envRef.v128 (0 + k) := fun k hk => by
    simp [env, envRef, mkB89Env, mkInitEnv, mkRefillEnv, keccakPermuteN,
      show ¬(50 + k < 25) by omega, show ¬(50 + k < 50) by omega, show 50 + k < 75 by omega, hk]
  have hShift23 : ∀ k < 25, env.v128 (125 + k) = envRef.v128 (25 + k) := fun k hk => by
    simp [env, envRef, mkB89Env, mkInitEnv, mkRefillEnv, keccakPermuteN,
      show ¬(125 + k < 25) by omega, show ¬(125 + k < 50) by omega, show ¬(125 + k < 75) by omega,
      show ¬(125 + k < 100) by omega, show ¬(125 + k < 125) by omega, show 125 + k < 150 by omega,
      show ¬(25 + k < 25) by omega, show 25 + k < 50 by omega]
  have hArgs96 := b96ArgsK_eval_congr (e1 := env) (e2 := envRef) rfl rfl rfl hShift01 hShift23
  have hGo96 : ∀ m', FlatKBufsMatch env [stk, keccakRcAtom.bytes] [kb89, rcFlatKBuf] m' →
      m'[1]? = some (.init (symAddr 7) .discarded keccakRcAtom.bytes) →
      (c0 < 256 ∨ c1 < 256 ∨ c2 < 256 ∨ c3 < 256) →
      BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 96
        ((b96ArgsK 50 125).map (KSymVal.evalVal env)) rs m' arm64BufRawSem := fun m' hM' hRc' hNeed => by
    obtain ⟨stk', rfl, hM0'⟩ := flatKBufsMatch_pair_elim hB0 hKbFull hRc' hM'
    have hLen' := (flatKBuf_matches_len hM0').trans hKbLen
    have hPres' := flatKBuf_preserves_nonScratch hM0' hClob
    have hPoly' := slice_preserved_of_matches hM0' hNoPoly
    rw [hArgs96]
    exact bufReaches_b96_refill_loop hAlign maxExtra 0
      (clampSampled c0) (clampSampled c1) (clampSampled c2) (clampSampled c3) h0 h1 h2 h3 stk'
      (fun c hc => by simpa using hTerm c hc)
      hRaw0.clamp hRaw1.clamp hRaw2.clamp hRaw3.clamp (clampSampled_or4_lt_256 hNeed)
      (stackRoOk_of_pres hRo hLen' hPres')
      (polySlot_of_poly2176_eq (off := 0) (by decide) hPoly' hS0)
      (polySlot_of_poly2176_eq (off := 544) (by decide) hPoly' hS1)
      (polySlot_of_poly2176_eq (off := 1088) (by decide) hPoly' hS2)
      (polySlot_of_poly2176_eq (off := 1632) (by decide) hPoly' hS3)
      (cnt_slice_of_checkClampCnt8 rfl rfl rfl rfl hc0 hc1 hc2 hc3 hM0' hKbLen hClamp)
      (b96KScrSlotsK_congr hShift01 hShift23 (slots16_of_matches hM0' hKbLen hSlots96))
      fun stk'' extra'' h0'' h1'' h2'' h3'' hLen'' hPres'' =>
        hCont stk'' extra'' h0'' h1'' h2'' h3'' hLen'' (fun i hi => (hPres'' i hi).trans (hPres' i hi))
  have hRunTo96 : ∀ b s m' (hNeed : c0 < 256 ∨ c1 < 256 ∨ c2 < 256 ∨ c3 < 256),
      FlatKBufsMatch env [stk, keccakRcAtom.bytes] [kb89, rcFlatKBuf] m' →
      m'[1]? = some (.init (symAddr 7) .discarded keccakRcAtom.bytes) →
      runKBrChain mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap 1 b s [kb89, rcFlatKBuf] = some (96, b96ArgsK 50 125, [kb89, rcFlatKBuf]) →
      BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop b (s.map (KSymVal.evalVal env)) rs m' arm64BufRawSem :=
    fun b s m' hNeed hM' hRc' hC =>
      bufReaches_of_runKBrChain hAlign (kencSymMap_ok hB1) (kencAllocaMap_ok hB0) 1 b 96 s _ _ _ m' hC hM'
        fun m'' hM'' hRo'' => hGo96 m'' hM'' ((hRo'' 1 rfl).trans hRc') hNeed
  refine bufReaches_of_stepKCondBr hAlign (kencSymMap_ok hB1) (kencAllocaMap_ok hB0) h89 hM0 fun m1 hM1 hRo1 => ?_
  have hRc1 : m1[1]? = some (.init (symAddr 7) .discarded keccakRcAtom.bytes) := (hRo1 1 rfl).trans rfl
  rw [kbool_lt256_eval_of_le271 rfl hc3]
  by_cases hLt3 : c3 < 256
  · simp only [hLt3, decide_true, ↓reduceIte]; exact hRunTo96 94 ta3 m1 (Or.inr (Or.inr (Or.inr hLt3))) hM1 hRc1 hR94
  · simp only [hLt3, decide_false]
    refine bufReaches_of_stepKCondBr hAlign (kencSymMap_ok hB1) (kencAllocaMap_ok hB0) h90 hM1 fun m2 hM2 hRo2 => ?_
    have hRc2 : m2[1]? = some (.init (symAddr 7) .discarded keccakRcAtom.bytes) := (hRo2 1 rfl).trans hRc1
    rw [kbool_lt256_eval_of_le271 rfl hc2]
    by_cases hLt2 : c2 < 256
    · simp only [hLt2, decide_true, ↓reduceIte]; exact hRunTo96 95 ta2 m2 (Or.inr (Or.inr (Or.inl hLt2))) hM2 hRc2 hR95a
    · simp only [hLt2, decide_false]
      refine bufReaches_of_stepKCondBr hAlign (kencSymMap_ok hB1) (kencAllocaMap_ok hB0) h91 hM2 fun m3 hM3 hRo3 => ?_
      have hRc3 : m3[1]? = some (.init (symAddr 7) .discarded keccakRcAtom.bytes) := (hRo3 1 rfl).trans hRc2
      rw [kbool_lt256_eval_of_le271 rfl hc1]
      by_cases hLt1 : c1 < 256
      · simp only [hLt1, decide_true, ↓reduceIte]; exact hRunTo96 95 ta1 m3 (Or.inr (Or.inl hLt1)) hM3 hRc3 hR95b
      · simp only [hLt1, decide_false]
        refine bufReaches_of_stepKCondBr hAlign (kencSymMap_ok hB1) (kencAllocaMap_ok hB0) h92 hM3 fun m4 hM4 hRo4 => ?_
        have hRc4 : m4[1]? = some (.init (symAddr 7) .discarded keccakRcAtom.bytes) := (hRo4 1 rfl).trans hRc3
        rw [kbool_ge256_eval_of_le271 rfl hc0]
        by_cases hGe0 : 256 ≤ c0
        · simp only [hGe0, decide_true, ↓reduceIte]
          obtain ⟨stk4, rfl, hM04⟩ := flatKBufsMatch_pair_elim hB0 hKbFull hRc4 hM4
          have hPoly4 := slice_preserved_of_matches hM04 hNoPoly
          exact hCont stk4 0 h0 h1 h2 h3 ((flatKBuf_matches_len hM04).trans hKbLen) (flatKBuf_preserves_nonScratch hM04 hClob)
            (by rw [← clampSampled_eq_256_of_ge hGe0]; simpa using hRaw0.clamp)
            (by rw [← clampSampled_eq_256_of_ge (by omega : 256 ≤ c1)]; simpa using hRaw1.clamp)
            (by rw [← clampSampled_eq_256_of_ge (by omega : 256 ≤ c2)]; simpa using hRaw2.clamp)
            (by rw [← clampSampled_eq_256_of_ge (by omega : 256 ≤ c3)]; simpa using hRaw3.clamp)
            (polySlot_of_poly2176_eq (off := 0) (by decide) hPoly4 hS0)
            (polySlot_of_poly2176_eq (off := 544) (by decide) hPoly4 hS1)
            (polySlot_of_poly2176_eq (off := 1088) (by decide) hPoly4 hS2)
            (polySlot_of_poly2176_eq (off := 1632) (by decide) hPoly4 hS3)
        · simp only [hGe0, decide_false]; exact hRunTo96 93 fa0 m4 (Or.inl (by omega)) hM4 hRc4 hR93

private theorem bufReaches_b152_to_b157
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    {rho stk : List (BitVec 8)} {r : Nat} {h0 h1 h2 h3 : List (BitVec 16)} {rs : RegEnv}
    (hAlign : (ab 0).toNat % 16 = 0)
    (_hh0 : h0.length = 272) (_hh1 : h1.length = 272) (_hh2 : h2.length = 272) (_hh3 : h3.length = 272)
    (hRo : StackRoOk (ab 0) rho stk)
    (hS0 : (stk.drop 2608).take 544 = packHalfwordsLE h0)
    (hS1 : (stk.drop 3152).take 544 = packHalfwordsLE h1)
    (hS2 : (stk.drop 3696).take 544 = packHalfwordsLE h2)
    (hS3 : (stk.drop 4240).take 544 = packHalfwordsLE h3)
    (hCont : ∀ stk',
      stk'.length = 32992 →
      (∀ i, ¬ isScratchByte i → stk'[i]? = stk[i]?) →
      (stk'.drop 2624).take 512 = (packHalfwordsLE h0).take 512 →
      (stk'.drop 3136).take 512 = (packHalfwordsLE h1).take 512 →
      (stk'.drop 3648).take 512 = (packHalfwordsLE h2).take 512 →
      (stk'.drop 4160).take 512 = (packHalfwordsLE h3).take 512 →
      BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 157
        (b157ArgsK.map (KSymVal.evalVal (mkRowEnv (ab 0) (symAddr 7) rho r))) rs
        [.init (ab 0) .full stk', .init (symAddr 7) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 152
      (b152ArgsK.map (KSymVal.evalVal (mkRowEnv (ab 0) (symAddr 7) rho r))) rs
      [.init (ab 0) .full stk, .init (symAddr 7) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  set polyBs := (stk.drop 2608).take 2176
  set env := mkRowEnv (ab 0) (symAddr 7) rho r polyBs
  have hB0 : env.bases 0 = ab 0 := rfl
  have hB1 : env.bases 1 = symAddr 7 := rfl
  have hPolyLen : polyBs.length = 2176 := List.length_take_of_le (by simp [hRo.1])
  obtain ⟨s156, kbs156, ta, kbEnd, hR, hC, hClob, hComp⟩ := checkB152To156FE_sound b152_to_b156_chk_fe
  obtain ⟨hL1, hP1⟩ := runKBrChain_preserves_len_full hR
  obtain ⟨_, hP2⟩ := stepKCondBrBlock_preserves_len_full hC
  have h0Lt : 0 < kbs156.length := by simp at hL1; omega
  have h1Lt : 1 < kbs156.length := by simp at hL1; omega
  have hKb156 := hP1 0 _ (kbs156[0]'h0Lt) rfl (List.getElem?_eq_getElem h0Lt)
  have hKbEnd := hP2 0 (kbs156[0]'h0Lt) kbEnd (List.getElem?_eq_getElem h0Lt) rfl
  have hKbLen : kbEnd.len = 32992 := hKbEnd.1.trans hKb156.1
  have hKbFull : kbEnd.full = true := hKbEnd.2.trans hKb156.2
  have hM0 := flatKBufsMatch_pair (kScr16 := []) (extra8 := []) (chunk := some (2608, 2176, 0))
    hB0 hB1 rfl rfl (fun _ _ => rfl) hRo (fun _ h => by cases h) (fun _ h => by cases h)
    fun _ _ _ hEq k hk1 _ => by cases hEq; dsimp only [env, mkRowEnv]; rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := polyBs) (by omega), slice_of_slice (by omega)]
  have hArgs152 : b152ArgsK.map (KSymVal.evalVal (mkRowEnv (ab 0) (symAddr 7) rho r)) = b152ArgsK.map (KSymVal.evalVal env) := by
    simp only [b152ArgsK, List.map, KSymVal.evalVal, K64.eval, env, mkRowEnv]
  rw [hArgs152]
  refine bufReaches_of_runKBrChain hAlign (kencSymMap_ok hB1) (kencAllocaMap_ok hB0) 4 152 156 _ _ _ _ _ hR hM0 fun m1 hM1 hRo1 => ?_
  have hFull156 : kbs156[1]?.map FlatKBuf.full = some false := by
    rw [List.getElem?_eq_getElem h1Lt, Option.map_some, (hP1 1 rcFlatKBuf (kbs156[1]'h1Lt) rfl (List.getElem?_eq_getElem h1Lt)).2]; rfl
  refine bufReaches_of_stepKCondBr hAlign (kencSymMap_ok hB1) (kencAllocaMap_ok hB0) hC hM1 fun m2 hM2 hRo2 => ?_
  simp only [KBool.eval, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨stk2, rfl, hM02⟩ := flatKBufsMatch_pair_elim hB0 hKbFull ((hRo2 1 hFull156).trans ((hRo1 1 rfl).trans rfl)) hM2
  have hColEq : ∀ col < 4, (stk2.drop (2624 + 512 * col)).take 512 = (polyBs.drop (544 * col)).take 512 := by
    rcases hM02 with ⟨bs, hEq, _, hBsLen, _, h16, _, _, _⟩; injection hEq with _ _ hBs; subst hBs
    intro col hCol; apply List.ext_getElem?; intro j
    by_cases hj : j < 512
    · have hLk := eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp hComp col (List.mem_range.mpr hCol)) (j / 16) (List.mem_range.mpr (by omega)))
      have hW := (h16 _ _ hLk).2; dsimp only [K128.eval, env, mkRowEnv] at hW
      rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := polyBs) (by omega)] at hW
      have hElem := congrArg (fun l => l[j % 16]?) hW
      simp only [List.getElem?_take_of_lt (by omega : j % 16 < 16), List.getElem?_drop] at hElem
      rw [List.getElem?_take_of_lt hj, List.getElem?_drop, List.getElem?_take_of_lt hj, List.getElem?_drop,
        show 2624 + 512 * col + j = 2624 + 512 * col + 16 * (j / 16) + j % 16 by omega,
        show 544 * col + j = 16 * (34 * col + j / 16) + j % 16 by omega]; exact hElem
    · rw [List.getElem?_eq_none (by simp [hBsLen, hKbLen]; omega), List.getElem?_eq_none (by simp [hPolyLen]; omega)]
  have hColTake : ∀ (col : Nat) (h : List (BitVec 16)), col < 4 → (stk.drop (2608 + 544 * col)).take 544 = packHalfwordsLE h →
      (stk2.drop (2624 + 512 * col)).take 512 = (packHalfwordsLE h).take 512 := fun col h hCol hSl => by
    rw [hColEq col hCol, ← hSl, List.take_take, Nat.min_eq_left (by omega : 512 ≤ 544),
      slice_of_slice (o1 := 2608) (l1 := 2176) (o2 := 544 * col) (l2 := 512) (by omega)]
  rw [show b157ArgsK.map (KSymVal.evalVal env) = b157ArgsK.map (KSymVal.evalVal (mkRowEnv (ab 0) (symAddr 7) rho r)) by
    simp only [b157ArgsK, List.map, KSymVal.evalVal, K64.eval, env, mkRowEnv]]
  exact hCont stk2 ((flatKBuf_matches_len hM02).trans hKbLen) (flatKBuf_preserves_nonScratch hM02 hClob)
    (hColTake 0 h0 (by decide) hS0) (hColTake 1 h1 (by decide) hS1) (hColTake 2 h2 (by decide) hS2) (hColTake 3 h3 (by decide) hS3)

private theorem bufReaches_b23_to_b157
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    {rho stk : List (BitVec 8)} {r : Nat} {rs : RegEnv}
    (hRho : rho.length = 32) (hr : r < 4) (hMat : Shake128MatrixTerminates rho 4)
    (hAlign : (ab 0).toNat % 16 = 0)
    (hRo : StackRoOk (ab 0) rho stk)
    (hPoly0 : (stk.drop 2608).take 2176 = List.replicate 2176 0#8)
    (hCnt0 : (stk.drop 24768).take 32 = packU64x4 0 0 0 0)
    (hK16 : ∀ p ∈ b23KScrSlotsK, p.1 + 16 ≤ 32992 ∧
      (stk.drop p.1).take 16 = leBytes128 (p.2.eval (mkInitEnv (ab 0) (symAddr 7) rho r)))
    (hCont : ∀ stk' extra' h0' h1' h2' h3',
      stk'.length = 32992 →
      (∀ i, ¬ isScratchByte i → stk'[i]? = stk[i]?) →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r 0) (extra' + 3))) 256 h0' →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r 1) (extra' + 3))) 256 h1' →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r 2) (extra' + 3))) 256 h2' →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r 3) (extra' + 3))) 256 h3' →
      (stk'.drop 2624).take 512 = (packHalfwordsLE h0').take 512 →
      (stk'.drop 3136).take 512 = (packHalfwordsLE h1').take 512 →
      (stk'.drop 3648).take 512 = (packHalfwordsLE h2').take 512 →
      (stk'.drop 4160).take 512 = (packHalfwordsLE h3').take 512 →
      BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 157
        (b157ArgsK.map (KSymVal.evalVal (mkRowEnv (ab 0) (symAddr 7) rho r))) rs
        [.init (ab 0) .full stk', .init (symAddr 7) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 23
      ((kParamsK kPassRowSyms 0 kencK3Cfg).map (KSymVal.evalVal (mkInitEnv (ab 0) (symAddr 7) rho r))) rs
      [.init (ab 0) .full stk, .init (symAddr 7) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  refine bufReaches_b23_to_b51 hAlign hRo hK16 hCnt0
    fun stk1 hLen1 hPres1 hPoly1 hCnt1 hK16_1 hS0 hS1 hS2 hS3 => ?_
  set env := mkInitEnv (ab 0) (symAddr 7) rho r
  have hZeroSlot : ∀ off : Nat, off + 544 ≤ 2176 → (stk1.drop (2608 + off)).take 544 = packHalfwordsLE (List.replicate 272 0#16) := fun off hOff => by
    rw [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE_replicate_zero 272,
      ← slice_of_slice (o1 := 2608) (l1 := 2176) (o2 := off) (l2 := 544) hOff, hPoly1, hPoly0,
      List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega)]
  have hB51Eq : b51ArgsK.map (KSymVal.evalVal env) =
      ([KSymVal.evalVal env (.k64 (.add (.var 0) (.const 1#64))),
        .int .w64 0#64, .int .w64 (ab 0 + 28896#64 + 11#64)] ++
       b51TailK.map (KSymVal.evalVal env)) := by
    simp only [b51ArgsK, List.map_append, List.map_cons, List.map_nil, KSymVal.evalVal, K64.eval]
    have h28907 : env.bases 0 + 28907#64 = ab 0 + 28896#64 + 11#64 := by
      show ab 0 + 28907#64 = ab 0 + 28896#64 + 11#64; bv_solve
    rw [h28907]
  rw [hB51Eq]
  refine bufReaches_rej4Cols_flat true kencRej4Cols1_chk
    (KSymVal.evalVal env (.k64 (.add (.var 0) (.const 1#64))))
    (b51TailK.map (KSymVal.evalVal env))
    rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    List.length_replicate List.length_replicate List.length_replicate List.length_replicate hLen1
    (hZeroSlot 0 (by decide)) (hZeroSlot 544 (by decide)) (hZeroSlot 1088 (by decide)) (hZeroSlot 1632 (by decide))
    hCnt1 (stkIdx := 0) rfl
    fun stk2 hLen2 hSl0 hSl1 hSl2 hSl3 hCnt2 hOut2 => ?_
  simp only [↓reduceIte, List.set] at hSl0 hSl1 hSl2 hSl3 hCnt2 ⊢
  rw [rejChunksFoldPure_of_take_eq (n := 21) hS0] at hSl0 hCnt2
  rw [rejChunksFoldPure_of_take_eq (n := 21) hS1] at hSl1 hCnt2
  rw [rejChunksFoldPure_of_take_eq (n := 21) hS2] at hSl2 hCnt2
  rw [rejChunksFoldPure_of_take_eq (n := 21) hS3] at hSl3 hCnt2
  have hRawInit : ∀ k, RejSlotRawInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r k) 3))
      (rejChunksFoldPure (shake128FirstBlocks (shake128Seed rho r k) 3) 21 0 (List.replicate 272 0#16)).1
      (rejChunksFoldPure (shake128FirstBlocks (shake128Seed rho r k) 3) 21 0 (List.replicate 272 0#16)).2 := fun k => by
    have h := rejChunksFoldPure_step_chunks
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.rejSlotClampedInv_init
      (n := 21) (shake128FirstBlocks3_length (shake128Seed rho r k))
    rwa [List.nil_append] at h
  have hRaw0 := hRawInit 0; have hRaw1 := hRawInit 1; have hRaw2 := hRawInit 2; have hRaw3 := hRawInit 3
  generalize rejChunksFoldPure (shake128FirstBlocks (shake128Seed rho r 0) 3) 21 0 (List.replicate 272 0#16) = r0 at hSl0 hCnt2 hRaw0
  generalize rejChunksFoldPure (shake128FirstBlocks (shake128Seed rho r 1) 3) 21 0 (List.replicate 272 0#16) = r1 at hSl1 hCnt2 hRaw1
  generalize rejChunksFoldPure (shake128FirstBlocks (shake128Seed rho r 2) 3) 21 0 (List.replicate 272 0#16) = r2 at hSl2 hCnt2 hRaw2
  generalize rejChunksFoldPure (shake128FirstBlocks (shake128Seed rho r 3) 3) 21 0 (List.replicate 272 0#16) = r3 at hSl3 hCnt2 hRaw3
  have hPres2 : ∀ i, ¬ isScratchByte i → stk2[i]? = stk[i]? := fun i hi =>
    (hOut2 i (by unfold isScratchByte at hi; omega) (by unfold isScratchByte at hi; omega)).trans (hPres1 i hi)
  have hRo2 := stackRoOk_of_pres hRo hLen2 hPres2
  have hK16_2 : ∀ p ∈ b51KScrSlotsK, p.1 + 16 ≤ 32992 ∧
      (stk2.drop p.1).take 16 = leBytes128 (p.2.eval (mkB89Env (ab 0) (symAddr 7) rho r r0.1 r1.1 r2.1 r3.1 [])) :=
    slots16_preserved_below_2608 (e1 := env) (by decide) (fun _ => rfl) hOut2 hK16_1
  have hArgs89 : KSymVal.evalVal env (.k64 (.add (.var 0) (.const 1#64))) :: b51TailK.map (KSymVal.evalVal env) =
      b89ArgsK.map (KSymVal.evalVal (mkB89Env (ab 0) (symAddr 7) rho r r0.1 r1.1 r2.1 r3.1 [])) := rfl
  rw [hArgs89]
  refine bufReaches_b89_to_b152 hRho hr hMat hAlign hRaw0 hRaw1 hRaw2 hRaw3
    hRo2 hSl0 hSl1 hSl2 hSl3 hCnt2 hK16_2
    fun stk3 extra' h0' h1' h2' h3' hLen3 hPres3 hcl0 hcl1 hcl2 hcl3 hS0_3 hS1_3 hS2_3 hS3_3 => ?_
  have hPres30 : ∀ i, ¬ isScratchByte i → stk3[i]? = stk[i]? := fun i hi => (hPres3 i hi).trans (hPres2 i hi)
  refine bufReaches_b152_to_b157 hAlign hcl0.1.1 hcl1.1.1 hcl2.1.1 hcl3.1.1
    (stackRoOk_of_pres hRo2 hLen3 hPres3) hS0_3 hS1_3 hS2_3 hS3_3
    fun stk4 hLen4 hPres4 hC0 hC1 hC2 hC3 =>
      hCont stk4 extra' h0' h1' h2' h3' hLen4 (fun i hi => (hPres4 i hi).trans (hPres30 i hi))
        hcl0 hcl1 hcl2 hcl3 hC0 hC1 hC2 hC3

private theorem bufReaches_b12_step
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    {rho stk : List (BitVec 8)} {r : Nat} {rs : RegEnv}
    (hr : r < 4) (hAlign : (ab 0).toNat % 16 = 0)
    (hRo : StackRoOk (ab 0) rho stk)
    (hDone : r = 3 →
      BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 161
        (kyberEncB161Args (ab 0)) rs
        [.init (ab 0) .full stk, .init (symAddr 7) .discarded keccakRcAtom.bytes] arm64BufRawSem)
    (hNext : r + 1 < 4 →
      BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 13
        ((b13ArgsK (.var 0)).map (KSymVal.evalVal (mkRowEnv (ab 0) (symAddr 7) rho (r + 1)))) rs
        [.init (ab 0) .full stk, .init (symAddr 7) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 12
      (b12ArgsK.map (KSymVal.evalVal (mkRowEnv (ab 0) (symAddr 7) rho r))) rs
      [.init (ab 0) .full stk, .init (symAddr 7) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  set env := mkRowEnv (ab 0) (symAddr 7) rho r
  have hB0 : env.bases 0 = ab 0 := rfl
  have hB1 : env.bases 1 = symAddr 7 := rfl
  have hChk := b12_chk
  unfold checkB12 at hChk; dsimp only at hChk
  cases h12 : stepKCondBrBlock mlkemV5KyberEnc_l1 kencSymMap kencAllocaMap 12 b12ArgsK [mkStackKBuf, rcFlatKBuf] with | none => simp [h12] at hChk | some q =>
  rcases q with ⟨cb, tb, ta, fb, fa, kbs'⟩; simp only [h12, Bool.and_eq_true, beq_iff_eq] at hChk
  rcases hChk with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hKbs'⟩; rw [hKbs'] at h12
  have hM0 := flatKBufsMatch_pair (kScr16 := []) (extra8 := []) (chunk := none)
    hB0 hB1 rfl rfl (fun _ _ => rfl) hRo (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ _ h => by cases h)
  refine bufReaches_of_stepKCondBr hAlign (kencSymMap_ok hB1) (kencAllocaMap_ok hB0) h12 hM0 fun m1 hM1 hRo1 => ?_
  obtain ⟨stk1, rfl, hM01⟩ := flatKBufsMatch_pair_elim hB0 rfl ((hRo1 1 rfl).trans rfl) hM1
  have hStkEq : stk1 = stk := flatKBuf_clob_empty_eq hM01 rfl
  subst hStkEq
  rw [show (KBool.eq64 (.sub (.add (.var 0) (.const 1#64)) (.const 4#64)) (.const 0#64)).eval env = decide (r = 3) by
    simp only [KBool.eval, K64.eval, env, mkRowEnv]
    have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide]
  by_cases h3 : r = 3
  · simp only [h3, decide_true, ↓reduceIte]; exact hDone h3
  · simp only [h3, decide_false]
    have hAdd : BitVec.ofNat 64 r + 1#64 = BitVec.ofNat 64 (r + 1) := by
      have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    rw [show (b13ArgsK (.add (.var 0) (.const 1#64))).map (KSymVal.evalVal env) =
      (b13ArgsK (.var 0)).map (KSymVal.evalVal (mkRowEnv (ab 0) (symAddr 7) rho (r + 1))) by
      simp [b13ArgsK, KSymVal.evalVal, K64.eval, env, mkRowEnv, hAdd]]
    exact hNext (by omega)

/-! ## 7. Tier-2 Call-Bearing Blocks & Top-Level `kyberEncV5_sample_ok` -/

private theorem evalPromotedBlockStep_keptAllocaPlan {fn : V4Fn} {sz : Nat}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {bid : BlockId} {blk : V4Block} (hBlk : fn.blocks[bid]? = some blk)
    (args : List Val) (regs : RegEnv) :
    evalPromotedBlockStep (promoteFn fn (keptAllocaPlan sz)) symAddr ab tls bid args regs =
    evalPromotedOps symAddr ab tls (blk.ops.map .orig) args.reverse regs
      (fun env' regs' => evalPromotedTerm blk.term env' regs') := by
  rw [evalPromotedBlockStep_of_eq fn (keptAllocaPlan sz) symAddr ab tls bid hBlk args regs]
  have hOps : (promoteBlock (keptAllocaPlan sz) bid blk).ops = blk.ops.map .orig := by
    simp only [promoteBlock, keptAllocaPlan]; exact ProofLib.Core.V5.promoteOps_empty _ blk.ops
  rw [hOps]

private theorem list_split_at_getElem {α : Type} {xs : List α} {idx : Nat} {x : α}
    (h : xs[idx]? = some x) : xs = xs.take idx ++ x :: xs.drop (idx + 1) := by
  induction xs generalizing idx with
  | nil => simp at h
  | cons a rest ih =>
    cases idx with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp
    | succ n =>
      simp only [List.getElem?_cons_succ] at h
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      exact congrArg (List.cons a) (ih h)

private theorem flatKBuf_matches_reset_clob_updateBytes {env : KEnv} {origStk stk patch : List (BitVec 8)}
    {kb : FlatKBuf} {off : Nat}
    (hM : kb.Matches env 0 origStk (.init (env.bases 0) (env.dq 0) stk))
    (hChunk : kb.chunk.isNone = true) (hEnd : off + patch.length ≤ kb.len)
    (h16 : allDisjoint (kb.cache16.map fun p => (p.1, 16)) off patch.length = true)
    (h8 : allDisjoint (kb.cache8.map fun p => (p.1, 8)) off patch.length = true) :
    { kb with clob := [] }.Matches env 0 (updateBytes stk off patch)
      (.init (env.bases 0) (env.dq 0) (updateBytes stk off patch)) := by
  rcases hM with ⟨bs, hEq, hFull, hLen, hBnd, hC16, hC8, _, _⟩
  injection hEq with _ _ hBs; subst hBs
  refine ⟨updateBytes stk off patch, rfl, hFull, (updateBytes_length (by omega)).trans hLen, hBnd, ?_, ?_, ?_, fun _ _ => rfl⟩
  · intro o e hLk
    have hMem := lookupNat_mem hLk
    have hD := (disjointRange_iff _ _ _ _).mp (List.all_eq_true.mp h16 (o, 16) (List.mem_map.mpr ⟨(o, e), hMem, rfl⟩))
    have hOld := hC16 o e hLk
    exact ⟨hOld.1, (updateBytes_slice_disjoint (by omega) (by omega)).trans hOld.2⟩
  · intro o e hLk
    have hMem := lookupNat_mem hLk
    have hD := (disjointRange_iff _ _ _ _).mp (List.all_eq_true.mp h8 (o, 8) (List.mem_map.mpr ⟨(o, e), hMem, rfl⟩))
    have hOld := hC8 o e hLk
    exact ⟨hOld.1, (updateBytes_slice_disjoint (by omega) (by omega)).trans hOld.2⟩
  · intro cB cL cI hEq'; rw [hEq'] at hChunk; simp at hChunk

private theorem stepCallSplit_preserves_len_full {ops : List Op} {idx : Nat}
    {senv senv' : List KSymVal} {kbufs kbufs' : List FlatKBuf}
    {sym : SymId} {cc : CallConvId} {expArgs : List KSymVal} {retVal : KSymVal}
    {symMap : SymId → Option KSymVal} {allocaMap : AllocaId → Option KSymVal}
    (h : stepCallSplit ops idx senv kbufs sym cc expArgs retVal symMap allocaMap = some (senv', kbufs')) :
    idx < ops.length ∧ kbufs'.length = kbufs.length ∧
    ∀ (i : Nat) (kb kb' : FlatKBuf), kbufs[i]? = some kb → kbufs'[i]? = some kb' → kb'.len = kb.len ∧ kb'.full = kb.full := by
  unfold stepCallSplit at h
  cases hO : stepKOps symMap allocaMap (ops.take idx) senv kbufs with
  | none => simp [hO] at h
  | some q =>
    rcases q with ⟨sq, kq⟩; simp only [hO, Option.bind_some] at h
    cases hA : ops[idx]? with
    | none => simp [hA] at h
    | some op =>
      cases op with
      | call s c argVars =>
        simp only [hA] at h
        split at h; swap; · simp at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
        exact ⟨(List.getElem?_eq_some_iff.mp hA).1, stepKOps_preserves_len_full hO⟩
      | _ => simp [hA] at h

private theorem interpBufCell_init_arm64 (a : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    interpBufCell arm64V4Arch.logic (.init a dq bs) = ptsTo a dq bs := rfl

private theorem interpBufMem_nil_arm64 : interpBufMem arm64V4Arch.logic [] = emp := rfl

private theorem interpBufMem_cons_arm64 (c : BufCell) (rest : BufMem) :
    interpBufMem arm64V4Arch.logic (c :: rest) =
      (interpBufCell arm64V4Arch.logic c ∗ interpBufMem arm64V4Arch.logic rest) := by
  cases rest <;> simp [interpBufMem, AtomSep.sepConj_emp]

private theorem arm64WpFuncM_stepCallSplit_core
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {env : KEnv} {symMap : SymId → Option KSymVal} {allocaMap : AllocaId → Option KSymVal}
    {ops : List Op} {rest : List PromotedOp} {idx : Nat} {sym : SymId} {cc : CallConvId}
    {expArgs : List KSymVal} {retVal : KSymVal}
    {senv senv' : List KSymVal} {kbufs kbufs' : List FlatKBuf}
    {origs : List (List (BitVec 8))} {m : BufMem} {F : SepProp} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α}
    (hB0 : env.bases 0 = ab 0) (hDq0 : env.dq 0 = .full) (hAlign : (env.bases 0).toNat % 16 = 0)
    (hSym : ∀ s sv, symMap s = some sv → sv.evalVal env = .int .w64 (envCtx.symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.evalVal env = .int .w64 (ab slot))
    (hSplit : stepCallSplit ops idx senv kbufs sym cc expArgs retVal symMap allocaMap = some (senv', kbufs'))
    (hMatch : FlatKBufsMatch env origs kbufs m)
    (hKb0 : ∃ kb0, kbufs'[0]? = some kb0 ∧ kb0.len = 32992 ∧ kb0.full = true)
    (hCallStep : ∀ m1 stk1 restM se1,
      senv' = retVal :: se1 →
      m1 = .init (ab 0) .full stk1 :: restM →
      FlatKBufsMatch env origs kbufs' m1 →
      (∀ j : Nat, kbufs[j]?.map FlatKBuf.full = some false → m1[j]? = m[j]?) →
      m1[0]? = some (.init (ab 0) .full stk1) → stk1.length = 32992 →
      (interpBufMem arm64V4Arch.logic m1 ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail
          (.call sym cc (expArgs.map (KSymVal.evalVal env)) fun rets =>
            evalPromotedOps envCtx.symAddr ab cfg.tlsBase ((ops.drop (idx + 1)).map .orig ++ rest)
              (rets.reverse ++ se1.map (KSymVal.evalVal env)) regs k)) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest)
          (senv.map (KSymVal.evalVal env)) regs k) := by
  unfold stepCallSplit at hSplit
  cases hOps : stepKOps symMap allocaMap (ops.take idx) senv kbufs with | none => simp [hOps] at hSplit | some p1 =>
  rcases p1 with ⟨se1, kb1⟩; simp only [hOps, Option.bind_some] at hSplit
  cases hAt : ops[idx]? with | none => simp [hAt] at hSplit | some op =>
  cases op with
  | call s c argVars =>
    simp only [hAt] at hSplit; split at hSplit; swap; · simp at hSplit
    rename_i hCond; simp only [Bool.and_eq_true, beq_iff_eq] at hCond; rcases hCond with ⟨⟨rfl, rfl⟩, hArgs⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hSplit; rcases hSplit with ⟨rfl, rfl⟩
    rw [show ops.map .orig ++ rest = (ops.take idx).map .orig ++ (.orig (.call s c argVars) :: ((ops.drop (idx + 1)).map .orig ++ rest)) by
      conv_lhs => rw [list_split_at_getElem hAt]
      simp [List.map_append, List.append_assoc]]
    refine arm64WpFuncM_of_stepKOps hAlign hSym hAlloca hOps hMatch fun m1 hM1 hRo1 => ?_
    obtain ⟨kb0, hKb0At, hL0, _⟩ := hKb0
    have h0LtK := (List.getElem?_eq_some_iff.mp hKb0At).1
    have h0LtM : 0 < m1.length := by have := hM1.1; omega
    have h0LtO : 0 < origs.length := by have := hM1.2.1; omega
    rcases hM1.2.2 0 kb0 (origs[0]'h0LtO) (m1[0]'h0LtM) hKb0At (List.getElem?_eq_getElem h0LtO) (List.getElem?_eq_getElem h0LtM) with
      ⟨stk1, hEq0, _, hStkLen, _, _, _, _, _⟩
    have hAt0 : m1[0]? = some (.init (ab 0) .full stk1) := by rw [List.getElem?_eq_getElem h0LtM, hEq0, hB0, hDq0]
    obtain ⟨restM, hM1Eq⟩ : ∃ restM, m1 = .init (ab 0) .full stk1 :: restM := by
      cases m1 with | nil => simp at hAt0 | cons _ tl => simp at hAt0; subst hAt0; exact ⟨tl, rfl⟩
    dsimp only [evalPromotedOps]; rw [envGetList_map_kSymVal_evalVal, hArgs]
    exact hCallStep m1 stk1 restM se1 rfl hM1Eq hM1 hRo1 hAt0 (hStkLen.trans hL0)
  | _ => simp [hAt] at hSplit

private theorem arm64WpFuncM_stepCallSplit_memset_flat
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {env : KEnv} {symMap : SymId → Option KSymVal} {allocaMap : AllocaId → Option KSymVal}
    {ops : List Op} {rest : List PromotedOp} {idx dstOff n : Nat}
    {senv senv' : List KSymVal} {kbufs kbufs' : List FlatKBuf}
    {origs : List (List (BitVec 8))} {m : BufMem} {F : SepProp} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α}
    (hMemset : KyberEncSampleMemsetOk envCtx) (hn : n = 712 ∨ n = 2176)
    (hB0 : env.bases 0 = ab 0) (hDq0 : env.dq 0 = .full) (hAlign : (env.bases 0).toNat % 16 = 0)
    (hNoWrap : (ab 0).toNat + 32992 ≤ 2 ^ 64) (hDstEnd : dstOff + n ≤ 32992)
    (hSym : ∀ s sv, symMap s = some sv → sv.evalVal env = .int .w64 (envCtx.symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.evalVal env = .int .w64 (ab slot))
    (hSplit : stepCallSplit ops idx senv kbufs 2 1
      [.ptr 0 dstOff, .k64 (.const 0#64), .k64 (.const (BitVec.ofNat 64 n))] (.ptr 0 dstOff)
      symMap allocaMap = some (senv', kbufs'))
    (hMatch : FlatKBufsMatch env origs kbufs m)
    (hKb0 : ∃ kb0, kbufs'[0]? = some kb0 ∧ kb0.len = 32992 ∧ kb0.full = true)
    (hCont : ∀ m1 stk1, FlatKBufsMatch env origs kbufs' m1 →
      (∀ j : Nat, kbufs[j]?.map FlatKBuf.full = some false → m1[j]? = m[j]?) →
      m1[0]? = some (.init (ab 0) .full stk1) → stk1.length = 32992 →
      (interpBufMem arm64V4Arch.logic (m1.set 0 (.init (ab 0) .full (updateBytes stk1 dstOff (List.replicate n 0#8)))) ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase ((ops.drop (idx + 1)).map .orig ++ rest)
            (senv'.map (KSymVal.evalVal env)) regs k)) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest)
          (senv.map (KSymVal.evalVal env)) regs k) := by
  refine arm64WpFuncM_stepCallSplit_core hB0 hDq0 hAlign hSym hAlloca hSplit hMatch hKb0
    fun m1 stk1 restM se1 hSe' hM1Eq hM1 hRo1 hAt0 hStkLen' => ?_
  obtain ⟨spec, hCall, hPre, hPost⟩ := hMemset n ((stk1.drop dstOff).take n) (by simp [hStkLen']; omega) hn
  simp only [List.map_cons, List.map_nil, KSymVal.evalVal, K64.eval, hB0]
  have hSplitS := ptsTo_split_slice (base := ab 0) (dq := .full) (bs := stk1) (off := dstOff) (len := n) (by omega) (by omega)
  have hMergeS := ptsTo_merge_slice (base := ab 0) (dq := .full) (bs := stk1) (patch := List.replicate n 0#8)
    (off := dstOff) (len := n) (by omega) (by omega) (List.length_replicate)
  refine Entails.trans (show (interpBufMem arm64V4Arch.logic m1 ∗ F) ⊢
      (ptsTo (ab 0 + BitVec.ofNat 64 dstOff) .full ((stk1.drop dstOff).take n) ∗
       (ptsTo (ab 0) .full (stk1.take dstOff) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (dstOff + n)) .full (stk1.drop (dstOff + n)) ∗
        interpBufMem arm64V4Arch.logic restM ∗ F)) by
    rw [hM1Eq, interpBufMem_cons_arm64, interpBufCell_init_arm64, hSplitS]; sep_perm) ?_
  refine arm64WpFuncM_call spec hCall
    (AtomSep.sepConj_mono (hPre (ab 0 + BitVec.ofNat 64 dstOff) (bv64_add_toNat_le hNoWrap hDstEnd)) (Entails.refl _))
    fun rets => Entails.trans (AtomSep.sepConj_mono (Entails.refl _) (hPost (ab 0 + BitVec.ofNat 64 dstOff) rets)) ?_
  refine Entails.trans (show _ ⊢ ((interpBufMem arm64V4Arch.logic (m1.set 0 (.init (ab 0) .full (updateBytes stk1 dstOff (List.replicate n 0#8)))) ∗ F) ∗
      ⌜rets = [.int .w64 (ab 0 + BitVec.ofNat 64 dstOff)]⌝) by
    rw [hM1Eq, List.set_cons_zero, interpBufMem_cons_arm64, interpBufCell_init_arm64, ← hMergeS]; sep_perm) ?_
  refine AtomSep.pure_sepConj_elim_right fun hRets => ?_
  subst hRets; subst hSe'
  rw [show [.int .w64 (ab 0 + BitVec.ofNat 64 dstOff)].reverse ++ se1.map (KSymVal.evalVal env) =
      ((.ptr 0 dstOff) :: se1).map (KSymVal.evalVal env) by simp [KSymVal.evalVal, hB0]]
  exact hCont m1 stk1 hM1 hRo1 hAt0 hStkLen'

private theorem arm64WpFuncM_stepCallSplit_memcpy_flat
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {env : KEnv} {symMap : SymId → Option KSymVal} {allocaMap : AllocaId → Option KSymVal}
    {ops : List Op} {rest : List PromotedOp} {idx dstOff srcOff n : Nat} {dstK : KSymVal}
    {senv senv' : List KSymVal} {kbufs kbufs' : List FlatKBuf}
    {origs : List (List (BitVec 8))} {m : BufMem} {F : SepProp} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α}
    (hMemcpy : KyberEncSampleMemcpyOk envCtx) (hn : n = 512 ∨ n = 520)
    (hDstK : dstK.evalVal env = .int .w64 (ab 0 + BitVec.ofNat 64 dstOff))
    (hB0 : env.bases 0 = ab 0) (hDq0 : env.dq 0 = .full) (hAlign : (env.bases 0).toNat % 16 = 0)
    (hNoWrap : (ab 0).toNat + 32992 ≤ 2 ^ 64) (hDstEnd : dstOff + n ≤ 32992) (hSrcEnd : srcOff + n ≤ 32992)
    (hDisj : dstOff + n ≤ srcOff ∨ srcOff + n ≤ dstOff)
    (hSym : ∀ s sv, symMap s = some sv → sv.evalVal env = .int .w64 (envCtx.symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.evalVal env = .int .w64 (ab slot))
    (hSplit : stepCallSplit ops idx senv kbufs 4 1
      [dstK, .ptr 0 srcOff, .k64 (.const (BitVec.ofNat 64 n))] dstK symMap allocaMap = some (senv', kbufs'))
    (hMatch : FlatKBufsMatch env origs kbufs m)
    (hKb0 : ∃ kb0, kbufs'[0]? = some kb0 ∧ kb0.len = 32992 ∧ kb0.full = true)
    (hCont : ∀ m1 stk1, FlatKBufsMatch env origs kbufs' m1 →
      (∀ j : Nat, kbufs[j]?.map FlatKBuf.full = some false → m1[j]? = m[j]?) →
      m1[0]? = some (.init (ab 0) .full stk1) → stk1.length = 32992 →
      (interpBufMem arm64V4Arch.logic (m1.set 0 (.init (ab 0) .full (updateBytes stk1 dstOff ((stk1.drop srcOff).take n)))) ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase ((ops.drop (idx + 1)).map .orig ++ rest)
            (senv'.map (KSymVal.evalVal env)) regs k)) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest)
          (senv.map (KSymVal.evalVal env)) regs k) := by
  refine arm64WpFuncM_stepCallSplit_core hB0 hDq0 hAlign hSym hAlloca hSplit hMatch hKb0
    fun m1 stk1 restM se1 hSe' hM1Eq hM1 hRo1 hAt0 hStkLen' => ?_
  obtain ⟨spec, hCall, hPre, hPost⟩ := hMemcpy n ((stk1.drop dstOff).take n) ((stk1.drop srcOff).take n)
    (by simp [hStkLen']; omega) (by simp [hStkLen']; omega) hn
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, hDstK]
  simp only [KSymVal.evalVal, K64.eval, hB0]
  obtain ⟨restSeg, hSplitS, hMergeS⟩ := ptsTo_split_two_disjoint (base := ab 0) (dq := .full) (bs := stk1)
    (o1 := dstOff) (l1 := n) (o2 := srcOff) (l2 := n) (by omega) (by omega) hDisj (by omega)
  refine Entails.trans (show (interpBufMem arm64V4Arch.logic m1 ∗ F) ⊢
      ((ptsTo (ab 0 + BitVec.ofNat 64 dstOff) .full ((stk1.drop dstOff).take n) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 srcOff) .full ((stk1.drop srcOff).take n)) ∗
       (restSeg ∗ interpBufMem arm64V4Arch.logic restM ∗ F)) by
    rw [hM1Eq, interpBufMem_cons_arm64, interpBufCell_init_arm64, hSplitS]; sep_perm) ?_
  refine arm64WpFuncM_call spec hCall
    (AtomSep.sepConj_mono (hPre (ab 0 + BitVec.ofNat 64 dstOff) (ab 0 + BitVec.ofNat 64 srcOff)
      (bv64_add_toNat_le hNoWrap hDstEnd) (bv64_add_toNat_le hNoWrap hSrcEnd)) (Entails.refl _))
    fun rets => Entails.trans (AtomSep.sepConj_mono (Entails.refl _)
      (hPost (ab 0 + BitVec.ofNat 64 dstOff) (ab 0 + BitVec.ofNat 64 srcOff) rets)) ?_
  have hRejoin := hMergeS ((stk1.drop srcOff).take n) (by simp [hStkLen']; omega)
  refine Entails.trans (show _ ⊢ ((interpBufMem arm64V4Arch.logic (m1.set 0 (.init (ab 0) .full (updateBytes stk1 dstOff ((stk1.drop srcOff).take n)))) ∗ F) ∗
      ⌜rets = [.int .w64 (ab 0 + BitVec.ofNat 64 dstOff)]⌝) by
    rw [hM1Eq, List.set_cons_zero, interpBufMem_cons_arm64, interpBufCell_init_arm64, ← hRejoin]; sep_perm) ?_
  refine AtomSep.pure_sepConj_elim_right fun hRets => ?_
  subst hRets; subst hSe'
  rw [show [.int .w64 (ab 0 + BitVec.ofNat 64 dstOff)].reverse ++ se1.map (KSymVal.evalVal env) =
      (dstK :: se1).map (KSymVal.evalVal env) by simp [hDstK]]
  exact hCont m1 stk1 hM1 hRo1 hAt0 hStkLen'

private theorem bv64_rowMatDst (ab0 sym7 : BitVec 64) {rho : List (BitVec 8)} {r colIdx : Nat}
    (hr : r < 4) (hc : colIdx < 4) :
    (rowMatDstK (512 * colIdx)).evalVal (mkRowEnv ab0 sym7 rho r) =
      .int .w64 (ab0 + BitVec.ofNat 64 (12880 + 2048 * r + 512 * colIdx)) := by
  have h1 : (BitVec.ofNat 64 r) <<< 11 = BitVec.ofNat 64 (2048 * r) := by
    have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  unfold rowMatDstK
  have : colIdx = 0 ∨ colIdx = 1 ∨ colIdx = 2 ∨ colIdx = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;>
    simp [KSymVal.evalVal, K64.eval, mkRowEnv, kencFlatBases, h1]

/-! ### 7.1 `wp_b157_to_b12` (`12` × `memcpy` Matrix Row Store) -/

private theorem wp_b157_col
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {rho stk : List (BitVec 8)} {r bid c0 c1 c2 colIdx nextBid : Nat}
    {inArgs nextArgs : List KSymVal} {regs : RegEnv} {F : SepProp}
    (hMemcpy : KyberEncSampleMemcpyOk envCtx)
    (hr : r < 4) (hCol : colIdx < 4) (hc01 : c0 < c1) (hc12 : c1 < c2)
    (hAlign : (ab 0).toNat % 16 = 0) (hNoWrap : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hRo : StackRoOk (ab 0) rho stk)
    (hChk : checkB157Col bid c0 c1 c2 inArgs colIdx nextBid = some nextArgs)
    (hCont : ∀ stk',
      stk'.length = 32992 →
      (stk'.drop (12880 + 2048 * r + 512 * colIdx)).take 512 = (stk.drop (2624 + 512 * colIdx)).take 512 →
      (∀ i, ¬ isScratchByte i → (i < 12880 + 2048 * r + 512 * colIdx ∨ 12880 + 2048 * r + 512 * colIdx + 512 ≤ i) →
        stk'[i]? = stk[i]?) →
      (∀ c < 4, (stk'.drop (2624 + 512 * c)).take 512 = (stk.drop (2624 + 512 * c)).take 512) →
      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stk', .init (envCtx.symAddr 7) .discarded keccakRcAtom.bytes] ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost nextBid (nextArgs.map (KSymVal.evalVal (mkRowEnv (ab 0) (envCtx.symAddr 7) rho r))) regs) :
    (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stk, .init (envCtx.symAddr 7) .discarded keccakRcAtom.bytes] ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost bid (inArgs.map (KSymVal.evalVal (mkRowEnv (ab 0) (envCtx.symAddr 7) rho r))) regs := by
  set env := mkRowEnv (ab 0) (envCtx.symAddr 7) rho r
  have hB0 : env.bases 0 = ab 0 := rfl
  have hB1 : env.bases 1 = envCtx.symAddr 7 := rfl
  unfold checkB157Col at hChk
  cases hBlk : mlkemV5KyberEnc_l1.blocks[bid]? with | none => simp [hBlk] at hChk | some blk =>
  simp only [hBlk, Option.bind_some] at hChk
  cases hS1 : stepCallSplit blk.ops c0 inArgs.reverse [mkStackKBuf, rcFlatKBuf] 4 1
      [.ptr 0 28904, .ptr 0 (2624 + 512 * colIdx), .k64 (.const 512#64)] (.ptr 0 28904) with | none => simp [hS1] at hChk | some p1 =>
  rcases p1 with ⟨se1, kb1⟩; simp only [hS1, Option.bind_some] at hChk
  rcases kb1 with _ | ⟨k1, _ | ⟨r1, _ | _⟩⟩ <;> try (simp at hChk; done)
  cases hS2 : stepCallSplit (blk.ops.drop (c0 + 1)) (c1 - c0 - 1) se1 [{ k1 with clob := [] }, r1] 4 1
      [.ptr 0 26816, .ptr 0 28896, .k64 (.const 520#64)] (.ptr 0 26816) with | none => simp [hS2] at hChk | some p2 =>
  rcases p2 with ⟨se2, kb2⟩; simp only [hS2, Option.bind_some] at hChk
  rcases kb2 with _ | ⟨k2, _ | ⟨r2, _ | _⟩⟩ <;> try (simp at hChk; done)
  cases hS3 : stepCallSplit (blk.ops.drop (c1 + 1)) (c2 - c1 - 1) se2 [{ k2 with clob := [] }, r2] 4 1
      [rowMatDstK (512 * colIdx), .ptr 0 26824, .k64 (.const 512#64)] (rowMatDstK (512 * colIdx)) with | none => simp [hS3] at hChk | some p3 =>
  rcases p3 with ⟨se3, kb3⟩; simp only [hS3, Option.bind_some] at hChk
  rcases kb3 with _ | ⟨k3, _ | ⟨r3, _ | _⟩⟩ <;> try (simp at hChk; done)
  cases hS4 : stepKOps kencSymMap kencAllocaMap (blk.ops.drop (c2 + 1)) se3 [{ k3 with clob := [] }, r3] with | none => simp [hS4] at hChk | some p4 =>
  rcases p4 with ⟨se4, kb4⟩; simp only [hS4, Option.bind_some] at hChk
  rcases kb4 with _ | ⟨k4, _ | ⟨r4, _ | _⟩⟩ <;> try (dsimp only at hChk; cases hChk)
  dsimp only at hChk; split at hChk; swap; · simp at hChk
  rename_i hCond; simp only [Bool.and_eq_true, beq_iff_eq] at hCond
  rcases hCond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hClob1⟩, hNoP1⟩, hCh1⟩, hCh2⟩, hCh3⟩,
    hC16_1⟩, hC8_1⟩, hC16_2⟩, hC8_2⟩, hC16_3⟩, hC8_3⟩, hE2⟩, hE3⟩, hE4⟩
  obtain ⟨_, _, hP1⟩ := stepCallSplit_preserves_len_full hS1
  obtain ⟨hC1Lt, _, hP2⟩ := stepCallSplit_preserves_len_full hS2
  obtain ⟨hC2Lt, _, hP3⟩ := stepCallSplit_preserves_len_full hS3
  have hLF1 : k1.len = 32992 ∧ k1.full = true := hP1 0 _ _ rfl rfl
  have hLF2 : k2.len = 32992 ∧ k2.full = true := let h := hP2 0 _ _ rfl rfl; ⟨h.1.trans hLF1.1, h.2.trans hLF1.2⟩
  have hLF3 : k3.len = 32992 ∧ k3.full = true := let h := hP3 0 _ _ rfl rfl; ⟨h.1.trans hLF2.1, h.2.trans hLF2.2⟩
  have hLF4 : k4.len = 32992 ∧ k4.full = true := let h := (stepKOps_preserves_len_full hS4).2 0 _ _ rfl rfl; ⟨h.1.trans hLF3.1, h.2.trans hLF3.2⟩
  have hDrop1 : (blk.ops.drop (c0 + 1)).drop (c1 - c0 - 1 + 1) = blk.ops.drop (c1 + 1) := by rw [List.drop_drop]; congr 1; simp at hC1Lt; omega
  have hDrop2 : (blk.ops.drop (c1 + 1)).drop (c2 - c1 - 1 + 1) = blk.ops.drop (c2 + 1) := by rw [List.drop_drop]; congr 1; simp at hC2Lt; omega
  have hM0 := flatKBufsMatch_pair (kScr16 := []) (extra8 := []) (chunk := none)
    hB0 hB1 rfl rfl (fun _ _ => rfl) hRo (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ _ h => by cases h)
  refine Entails.trans ?_ (arm64WpPromotedBlock_step kyberEncV5_keptPlan_valid)
  rw [evalPromotedBlockStep_keptAllocaPlan hBlk, show blk.ops.map PromotedOp.orig = blk.ops.map PromotedOp.orig ++ [] by simp, ← List.map_reverse]
  refine arm64WpFuncM_stepCallSplit_memcpy_flat hMemcpy (Or.inl rfl) (dstOff := 28904) (by simp [KSymVal.evalVal, hB0])
    hB0 rfl hAlign hNoWrap (by omega) (by omega) (by omega) (kencSymMap_ok hB1) (kencAllocaMap_ok hB0)
    hS1 hM0 ⟨k1, rfl, hLF1⟩ fun m1 stk1 hM1 hRo1 hAt1 hLen1 => ?_
  obtain ⟨hM1Eq, hM1_0⟩ := flatKBufsMatch_pair_elim_at0 hB0 hLF1.2 hAt1 ((hRo1 1 rfl).trans rfl) hM1
  set stk1u := updateBytes stk1 28904 ((stk1.drop (2624 + 512 * colIdx)).take 512)
  have hL1p : ((stk1.drop (2624 + 512 * colIdx)).take 512).length = 512 := List.length_take_of_le (by simp [hLen1]; omega)
  have hM1u := flatKBufsMatch_pair_mk hB1 rfl
    (flatKBuf_matches_reset_clob_updateBytes (off := 28904) hM1_0 hCh1 (by rw [hL1p, hLF1.1]; omega) (by rw [hL1p]; exact hC16_1) (by rw [hL1p]; exact hC8_1))
  rw [hM1Eq, List.set_cons_zero]
  refine arm64WpFuncM_stepCallSplit_memcpy_flat hMemcpy (Or.inr rfl) (dstOff := 26816) (by simp [KSymVal.evalVal, hB0])
    hB0 rfl hAlign hNoWrap (by omega) (by omega) (by omega) (kencSymMap_ok hB1) (kencAllocaMap_ok hB0)
    hS2 hM1u ⟨k2, rfl, hLF2⟩ fun m2 stk2 hM2 hRo2 hAt2 hLen2 => ?_
  obtain ⟨hM2Eq, hM2_0⟩ := flatKBufsMatch_pair_elim_at0 hB0 hLF2.2 hAt2 ((hRo2 1 rfl).trans rfl) hM2
  have hEq2 : stk2 = stk1u := flatKBuf_clob_empty_eq hM2_0 hE2
  set stk2u := updateBytes stk2 26816 ((stk2.drop 28896).take 520)
  have hL2p : ((stk2.drop 28896).take 520).length = 520 := List.length_take_of_le (by simp [hLen2])
  have hM2u := flatKBufsMatch_pair_mk hB1 rfl
    (flatKBuf_matches_reset_clob_updateBytes (off := 26816) hM2_0 hCh2 (by rw [hL2p, hLF2.1]; omega) (by rw [hL2p]; exact hC16_2) (by rw [hL2p]; exact hC8_2))
  rw [hM2Eq, List.set_cons_zero, hDrop1]
  refine arm64WpFuncM_stepCallSplit_memcpy_flat hMemcpy (Or.inl rfl) (bv64_rowMatDst (ab 0) (envCtx.symAddr 7) hr hCol)
    hB0 rfl hAlign hNoWrap (by omega) (by omega) (by omega) (kencSymMap_ok hB1) (kencAllocaMap_ok hB0)
    hS3 hM2u ⟨k3, rfl, hLF3⟩ fun m3 stk3 hM3 hRo3 hAt3 hLen3 => ?_
  obtain ⟨hM3Eq, hM3_0⟩ := flatKBufsMatch_pair_elim_at0 hB0 hLF3.2 hAt3 ((hRo3 1 rfl).trans rfl) hM3
  have hEq3 : stk3 = stk2u := flatKBuf_clob_empty_eq hM3_0 hE3
  set matOff := 12880 + 2048 * r + 512 * colIdx
  set stk3u := updateBytes stk3 matOff ((stk3.drop 26824).take 512)
  have hL3p : ((stk3.drop 26824).take 512).length = 512 := List.length_take_of_le (by simp [hLen3])
  have hLen3u : stk3u.length = 32992 := (updateBytes_length (by rw [hL3p, hLen3]; omega)).trans hLen3
  have hM3u := flatKBufsMatch_pair_mk hB1 rfl
    (flatKBuf_matches_reset_clob_updateBytes (off := matOff) hM3_0 hCh3 (by rw [hL3p, hLF3.1]; omega)
      (by rw [hL3p]; exact List.all_eq_true.mpr fun p hp => (disjointRange_iff _ _ _ _).mpr (by have := (disjointRange_iff _ _ _ _).mp (List.all_eq_true.mp hC16_3 p hp); omega))
      (by rw [hL3p]; exact List.all_eq_true.mpr fun p hp => (disjointRange_iff _ _ _ _).mpr (by have := (disjointRange_iff _ _ _ _).mp (List.all_eq_true.mp hC8_3 p hp); omega)))
  rw [hM3Eq, List.set_cons_zero, hDrop2]
  refine arm64WpFuncM_of_stepKOps hAlign (kencSymMap_ok hB1) (kencAllocaMap_ok hB0) hS4 hM3u fun m4 hM4 hRo4 => ?_
  obtain ⟨stk4, rfl, hM4_0⟩ := flatKBufsMatch_pair_elim hB0 hLF4.2 ((hRo4 1 rfl).trans rfl) hM4
  have hEq4 : stk4 = stk3u := flatKBuf_clob_empty_eq hM4_0 hE4
  have hPolyPres1 : ∀ c < 4, (stk1.drop (2624 + 512 * c)).take 512 = (stk.drop (2624 + 512 * c)).take 512 := fun c hc => by
    rw [← slice_of_slice (o1 := 2624) (l1 := 2048) (o2 := 512 * c) (l2 := 512) (by omega),
      slice_preserved_of_matches hM1_0 hNoP1, slice_of_slice (by omega)]
  have hMatEq : (stk4.drop matOff).take 512 = (stk.drop (2624 + 512 * colIdx)).take 512 := by
    rw [hEq4, show stk3u = updateBytes stk3 matOff ((stk3.drop 26824).take 512) from rfl, updateBytes_slice_eq_len hL3p (by omega),
      hEq3, show stk2u = updateBytes stk2 26816 ((stk2.drop 28896).take 520) from rfl,
      ← slice_of_slice (o1 := 26816) (l1 := 520) (o2 := 8) (l2 := 512) (by omega), updateBytes_slice_eq_len hL2p (by omega), slice_of_slice (by omega),
      hEq2, show stk1u = updateBytes stk1 28904 ((stk1.drop (2624 + 512 * colIdx)).take 512) from rfl, updateBytes_slice_eq_len hL1p (by omega), hPolyPres1 colIdx hCol]
  have hPres : ∀ i, ¬ isScratchByte i → (i < matOff ∨ matOff + 512 ≤ i) → stk4[i]? = stk[i]? := fun i hi hOut => by
    rw [hEq4, updateBytes_getElem?_outside (by rw [hL3p, hLen3]; omega) (by rw [hL3p]; exact hOut),
      hEq3, updateBytes_getElem?_outside (by rw [hL2p, hLen2]; omega) (by unfold isScratchByte at hi; rw [hL2p]; omega),
      hEq2, updateBytes_getElem?_outside (by rw [hL1p, hLen1]; omega) (by unfold isScratchByte at hi; rw [hL1p]; omega)]
    exact flatKBuf_preserves_nonScratch hM1_0 hClob1 i hi
  have hPolyPres4 : ∀ c < 4, (stk4.drop (2624 + 512 * c)).take 512 = (stk.drop (2624 + 512 * c)).take 512 := fun c hc => by
    rw [hEq4, updateBytes_slice_disjoint (by rw [hL3p, hLen3]; omega) (by rw [hL3p]; omega),
      hEq3, updateBytes_slice_disjoint (by rw [hL2p, hLen2]; omega) (by rw [hL2p]; omega),
      hEq2, updateBytes_slice_disjoint (by rw [hL1p, hLen1]; omega) (by rw [hL1p]; omega)]
    exact hPolyPres1 c hc
  dsimp only [evalPromotedOps]
  cases hTerm : blk.term <;> simp only [hTerm] at hChk <;> try cases hChk
  case condBr cv tb ta fb fa =>
    split at hChk; swap; · simp at hChk
    rename_i hTc; simp only [Bool.and_eq_true, beq_iff_eq] at hTc; rcases hTc with ⟨hCv, rfl⟩
    simp only [Option.some.injEq] at hChk; subst hChk; dsimp only [evalPromotedTerm]
    rw [show envGet (se4.map (KSymVal.evalVal env)) cv = .bool false by rw [← kEnvGet_eval, hCv]; rfl]
    simp only [Val.asBool, Bool.false_eq_true, ↓reduceIte, arm64WpFuncM_ret, envGetList_map_kSymVal_evalVal]
    exact hCont stk4 (by rw [hEq4, hLen3u]) hMatEq hPres hPolyPres4
  case br tgt args =>
    split at hChk; swap; · simp at hChk
    rename_i hTgt; have := eq_of_beq hTgt; subst this; simp only [Option.some.injEq] at hChk; subst hChk
    dsimp only [evalPromotedTerm]; simp only [arm64WpFuncM_ret, envGetList_map_kSymVal_evalVal]
    exact hCont stk4 (by rw [hEq4, hLen3u]) hMatEq hPres hPolyPres4

private theorem wp_b157_to_b12
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {rho stk : List (BitVec 8)} {r : Nat} {regs : RegEnv} {F : SepProp}
    (hMemcpy : KyberEncSampleMemcpyOk envCtx)
    (hr : r < 4) (hAlign : (ab 0).toNat % 16 = 0) (hNoWrap : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hRo : StackRoOk (ab 0) rho stk)
    (hCont : ∀ stk',
      stk'.length = 32992 →
      (∀ col < 4, (stk'.drop (12880 + 2048 * r + 512 * col)).take 512 = (stk.drop (2624 + 512 * col)).take 512) →
      (∀ i, ¬ isScratchByte i → (i < 12880 + 2048 * r ∨ 12880 + 2048 * r + 2048 ≤ i) → stk'[i]? = stk[i]?) →
      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stk', .init (envCtx.symAddr 7) .discarded keccakRcAtom.bytes] ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 12 (b12ArgsK.map (KSymVal.evalVal (mkRowEnv (ab 0) (envCtx.symAddr 7) rho r))) regs) :
    (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stk, .init (envCtx.symAddr 7) .discarded keccakRcAtom.bytes] ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 157 (b157ArgsK.map (KSymVal.evalVal (mkRowEnv (ab 0) (envCtx.symAddr 7) rho r))) regs := by
  have hChk := b157_to_b160_chk
  cases h0 : checkB157Col 157 22 31 41 b157ArgsK 0 158 with | none => simp [h0] at hChk | some s158 =>
  simp only [h0] at hChk
  cases h1 : checkB157Col 158 14 23 33 s158 1 159 with | none => simp [h1] at hChk | some s159 =>
  simp only [h1] at hChk
  cases h2 : checkB157Col 159 18 27 37 s159 2 160 with | none => simp [h2] at hChk | some s160 =>
  simp only [h2] at hChk
  cases h3 : checkB157Col 160 9 18 28 s160 3 12 with | none => simp [h3] at hChk | some s12 =>
  simp only [h3, beq_iff_eq] at hChk; subst hChk
  have hNotScrMat : ∀ col i, col < 4 → 12880 + 2048 * r + 512 * col ≤ i → i < 12880 + 2048 * r + 512 * col + 512 →
      ¬ isScratchByte i := fun _ _ _ _ _ => by unfold isScratchByte; omega
  refine wp_b157_col hMemcpy hr (by decide) (by decide) (by decide) hAlign hNoWrap hRo h0 fun stk1 hL1 hM0 hP1 hPoly1 => ?_
  have hRo1 := stackRoOk_of_pres_outside (by omega) hRo hL1 hP1
  refine wp_b157_col hMemcpy hr (by decide) (by decide) (by decide) hAlign hNoWrap hRo1 h1 fun stk2 hL2 hM1 hP2 hPoly2 => ?_
  have hRo2 := stackRoOk_of_pres_outside (by omega) hRo1 hL2 hP2
  refine wp_b157_col hMemcpy hr (by decide) (by decide) (by decide) hAlign hNoWrap hRo2 h2 fun stk3 hL3 hM2 hP3 hPoly3 => ?_
  refine wp_b157_col hMemcpy hr (by decide) (by decide) (by decide) hAlign hNoWrap
    (stackRoOk_of_pres_outside (by omega) hRo2 hL3 hP3) h3 fun stk4 hL4 hM3 hP4 _ => ?_
  refine hCont stk4 hL4 (fun col hCol => ?_) (fun i hi hOut =>
    (hP4 i hi (by omega)).trans ((hP3 i hi (by omega)).trans ((hP2 i hi (by omega)).trans (hP1 i hi (by omega)))))
  have : col = 0 ∨ col = 1 ∨ col = 2 ∨ col = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · rw [← hM0]; exact list_slice_eq_of_getElem? fun j hj1 hj2 =>
      (hP4 j (hNotScrMat 0 j (by decide) hj1 hj2) (Or.inl (by omega))).trans
        ((hP3 j (hNotScrMat 0 j (by decide) hj1 hj2) (Or.inl (by omega))).trans
          (hP2 j (hNotScrMat 0 j (by decide) hj1 hj2) (Or.inl (by omega))))
  · rw [← hPoly1 1 (by decide), ← hM1]; exact list_slice_eq_of_getElem? fun j hj1 hj2 =>
      (hP4 j (hNotScrMat 1 j (by decide) hj1 hj2) (Or.inl (by omega))).trans
        (hP3 j (hNotScrMat 1 j (by decide) hj1 hj2) (Or.inl (by omega)))
  · rw [← hPoly1 2 (by decide), ← hPoly2 2 (by decide), ← hM2]; exact list_slice_eq_of_getElem? fun j hj1 hj2 =>
      hP4 j (hNotScrMat 2 j (by decide) hj1 hj2) (Or.inl (by omega))
  · rw [hM3, hPoly3 3 (by decide), hPoly2 3 (by decide), hPoly1 3 (by decide)]

/-! ### 7.2 `wp_b22_to_b23` (`memset 712` + 6 × `preserveLow64`) -/

private theorem k128_eval_congr_lt {e1 e2 : KEnv} {bound : Nat} {x : K128}
    (hV64 : e1.v64 = e2.v64) (hChunk : e1.chunk = e2.chunk)
    (hV128 : ∀ i < bound, e1.v128 i = e2.v128 i)
    (hLt : k128V128Lt bound x = true) : x.eval e1 = x.eval e2 := by
  induction x with
  | const _ => rfl
  | chunk c k => simp [K128.eval, hChunk]
  | var id => simp only [k128V128Lt, decide_eq_true_eq] at hLt; exact hV128 id hLt
  | orr a b iha ihb | zip1 a b iha ihb | zip2 a b iha ihb | ins64 a b iha ihb =>
    simp only [k128V128Lt, Bool.and_eq_true] at hLt; simp only [K128.eval, iha hLt.1, ihb hLt.2]
  | bsl a b c iha ihb ihc | bit a b c iha ihb ihc =>
    simp only [k128V128Lt, Bool.and_eq_true] at hLt; simp only [K128.eval, iha hLt.1.1, ihb hLt.1.2, ihc hLt.2]
  | fneg a iha | zextHi a iha | dupLo a iha | dupHi a iha =>
    simp only [K128.eval, iha hLt]
  | insb0Var64 a id iha => simp only [K128.eval, iha hLt, hV64]

private theorem k64_eval_congr_lt {e1 e2 : KEnv} {bound : Nat} {x : K64}
    (hB : e1.bases = e2.bases) (hV64 : e1.v64 = e2.v64) (hChunk : e1.chunk = e2.chunk)
    (hV128 : ∀ i < bound, e1.v128 i = e2.v128 i)
    (hLt : k64V128Lt bound x = true) : x.eval e1 = x.eval e2 := by
  induction x with
  | const _ => rfl
  | var _ => simp [K64.eval, hV64]
  | ptrVal _ _ => simp [K64.eval, hB]
  | add a b iha ihb | sub a b iha ihb | or a b iha ihb | and a b iha ihb | shl a b iha ihb =>
    simp only [k64V128Lt, Bool.and_eq_true] at hLt; simp only [K64.eval, iha hLt.1, ihb hLt.2]
  | trunc128 v | shr64Trunc128 v | laneHi128 v =>
    simp only [K64.eval, k128_eval_congr_lt hV64 hChunk hV128 hLt]
  | clamp256 a iha => simp only [K64.eval, iha hLt]

private theorem kBool_eval_congr_lt {e1 e2 : KEnv} {bound : Nat} {x : KBool}
    (hB : e1.bases = e2.bases) (hV64 : e1.v64 = e2.v64) (hChunk : e1.chunk = e2.chunk)
    (hV128 : ∀ i < bound, e1.v128 i = e2.v128 i)
    (hLt : kBoolV128Lt bound x = true) : x.eval e1 = x.eval e2 := by
  induction x with
  | const _ => rfl
  | eq64 a b | uge64 a b | slt64 a b | ovfSubS64 a b =>
    simp only [kBoolV128Lt, Bool.and_eq_true] at hLt
    simp only [KBool.eval, k64_eval_congr_lt hB hV64 hChunk hV128 hLt.1, k64_eval_congr_lt hB hV64 hChunk hV128 hLt.2]
  | not a iha => simp only [KBool.eval, iha hLt]
  | and a b iha ihb => simp only [kBoolV128Lt, Bool.and_eq_true] at hLt; simp only [KBool.eval, iha hLt.1, ihb hLt.2]

private theorem kSymVal_eval_congr_lt {e1 e2 : KEnv} {bound : Nat} {sv : KSymVal}
    (hB : e1.bases = e2.bases) (hV64 : e1.v64 = e2.v64) (hChunk : e1.chunk = e2.chunk)
    (hV128 : ∀ i < bound, e1.v128 i = e2.v128 i)
    (hLt : kSymValV128Lt bound sv = true) : sv.evalVal e1 = sv.evalVal e2 := by
  cases sv with
  | ptr _ _ | ptrPage _ | ptrLow _ | k32 _ => simp [KSymVal.evalVal, hB]
  | k64 x => simp [KSymVal.evalVal, k64_eval_congr_lt hB hV64 hChunk hV128 hLt]
  | k128 x => simp [KSymVal.evalVal, k128_eval_congr_lt hV64 hChunk hV128 hLt]
  | kBool x => simp [KSymVal.evalVal, kBool_eval_congr_lt hB hV64 hChunk hV128 hLt]

private theorem flatKBuf_matches_congr_lt {e1 e2 : KEnv} {bound ci : Nat}
    {origStk : List (BitVec 8)} {kb : FlatKBuf} {c : BufCell}
    (hB : e1.bases = e2.bases) (hDq : e1.dq = e2.dq) (hV64 : e1.v64 = e2.v64) (hChunk : e1.chunk = e2.chunk)
    (hV128 : ∀ i < bound, e1.v128 i = e2.v128 i)
    (hLt : flatKBufV128Lt bound kb = true)
    (hM : kb.Matches e1 ci origStk c) : kb.Matches e2 ci origStk c := by
  simp only [flatKBufV128Lt, Bool.and_eq_true] at hLt
  rcases hM with ⟨bs, hEq, hFull, hLen, hBnd, h16, h8, hCh, hO⟩
  refine ⟨bs, by rw [← hB, ← hDq]; exact hEq, by rw [← hDq]; exact hFull, hLen, hBnd, ?_, ?_, ?_, hO⟩
  · intro o e hLk; have h := h16 o e hLk
    rw [k128_eval_congr_lt hV64 hChunk hV128 (List.all_eq_true.mp hLt.1 (o, e) (lookupNat_mem hLk))] at h; exact h
  · intro o e hLk; have h := h8 o e hLk
    rw [k64_eval_congr_lt hB hV64 hChunk hV128 (List.all_eq_true.mp hLt.2 (o, e) (lookupNat_mem hLk))] at h; exact h
  · intro cB cL cI hE k h1 h2; rw [← hChunk]; exact hCh cB cL cI hE k h1 h2

private theorem wp_b22_to_b23
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {rho stk : List (BitVec 8)} {r : Nat} {regs : RegEnv} {F : SepProp}
    (hMemset : KyberEncSampleMemsetOk envCtx)
    (hAlign : (ab 0).toNat % 16 = 0) (hNoWrap : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hRo : StackRoOk (ab 0) rho stk)
    (hCnt0 : (stk.drop 24768).take 32 = packU64x4 0 0 0 0)
    (hK16 : ∀ p ∈ b22KScrSlotsK, p.1 + 16 ≤ 32992 ∧
      (stk.drop p.1).take 16 = leBytes128 (p.2.eval (mkInitEnv (ab 0) (envCtx.symAddr 7) rho r)))
    (hCont : ∀ stk',
      stk'.length = 32992 →
      (∀ i, ¬ isScratchByte i → stk'[i]? = stk[i]?) →
      (stk'.drop 2608).take 2176 = (stk.drop 2608).take 2176 →
      (stk'.drop 24768).take 32 = packU64x4 0 0 0 0 →
      (∀ p ∈ b23KScrSlotsK, p.1 + 16 ≤ 32992 ∧
        (stk'.drop p.1).take 16 = leBytes128 (p.2.eval (mkInitEnv (ab 0) (envCtx.symAddr 7) rho r))) →
      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stk', .init (envCtx.symAddr 7) .discarded keccakRcAtom.bytes] ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 23 ((kParamsK kPassRowSyms 0 kencK3Cfg).map (KSymVal.evalVal (mkInitEnv (ab 0) (envCtx.symAddr 7) rho r))) regs) :
    (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stk, .init (envCtx.symAddr 7) .discarded keccakRcAtom.bytes] ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 22 ((kExitK kPassRowSyms 75 kencK2Cfg).map (KSymVal.evalVal (mkInitEnv (ab 0) (envCtx.symAddr 7) rho r))) regs := by
  set env := mkInitEnv (ab 0) (envCtx.symAddr 7) rho r
  have hB0 : env.bases 0 = ab 0 := rfl
  have hB1 : env.bases 1 = envCtx.symAddr 7 := rfl
  have hChk := b22_full_chk
  cases hBlk : mlkemV5KyberEnc_l1.blocks[22]? with | none => simp [hBlk] at hChk | some blk =>
  simp only [hBlk] at hChk
  cases hS1 : stepCallSplit blk.ops 60 (kExitK kPassRowSyms 75 kencK2Cfg).reverse
      [mkStackKBuf b22KScrSlotsK cntZero8, rcFlatKBuf] 2 1
      [.ptr 0 30200, .k64 (.const 0#64), .k64 (.const 712#64)] (.ptr 0 30200) with | none => simp [hS1] at hChk | some p1 =>
  rcases p1 with ⟨se1, kb1s⟩; simp only [hS1] at hChk
  cases kb1s with | nil => simp at hChk | cons kb1 r1s =>
  cases r1s with | nil => simp at hChk | cons r1 r1t =>
  cases r1t with | cons _ _ => simp at hChk | nil =>
  let se2 : List KSymVal := [.k128 (.var 225), .k128 (.var 224), .k128 (.var 223),
                             .k128 (.var 222), .k128 (.var 221), .k128 (.var 220)] ++ se1
  simp only [Bool.and_eq_true, beq_iff_eq] at hChk
  rcases hChk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, hOkPres⟩, hSe1Lt⟩, hKb1Lt⟩, hCh1⟩, hClob1⟩, hNoP1⟩, hNoC1⟩, hC16_1⟩, hC8_1⟩, hRest22⟩
  cases hS3 : stepKOps kencSymMap kencAllocaMap (blk.ops.drop 67) se2 [{ kb1 with clob := [] }, rcFlatKBuf] with
  | none => dsimp only [se2] at hS3; rw [hS3] at hRest22; simp at hRest22
  | some p3 =>
    rcases p3 with ⟨se3, kb3s⟩; dsimp only [se2] at hS3; rw [hS3] at hRest22
    cases kb3s with | nil => simp at hRest22 | cons kb3 r3s =>
    cases r3s with | nil => simp at hRest22 | cons r3 r3t =>
    cases r3t with | cons _ _ => simp at hRest22 | nil =>
    cases hTerm : blk.term <;> simp only [hTerm, Bool.false_eq_true] at hRest22
    case br tgt argVars =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hRest22
      rcases hRest22 with ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hArgEq⟩, hOutLt⟩, hClob3⟩, hNoP3⟩, hNoC3⟩, hSlots23⟩
      have hLF1 : kb1.len = 32992 ∧ kb1.full = true := (stepCallSplit_preserves_len_full hS1).2.2 0 _ _ rfl rfl
      have hLF3 : kb3.len = 32992 ∧ kb3.full = true := let h := (stepKOps_preserves_len_full hS3).2 0 _ _ rfl rfl; ⟨h.1.trans hLF1.1, h.2.trans hLF1.2⟩
      have hM0 := flatKBufsMatch_pair_rho hB0 hB1 rfl rfl rfl rfl rfl rfl hRo hK16 (cntZero8_of_packU64x4 hCnt0)
      refine Entails.trans ?_ (arm64WpPromotedBlock_step kyberEncV5_keptPlan_valid)
      rw [evalPromotedBlockStep_keptAllocaPlan hBlk, show blk.ops.map PromotedOp.orig = blk.ops.map PromotedOp.orig ++ [] by simp, ← List.map_reverse]
      refine arm64WpFuncM_stepCallSplit_memset_flat hMemset (Or.inl rfl) hB0 rfl hAlign hNoWrap (by omega)
        (kencSymMap_ok hB1) (kencAllocaMap_ok hB0) hS1 hM0 ⟨kb1, rfl, hLF1⟩
        fun m1 stk1 hM1 hRo1 hAt1 hLen1 => ?_
      obtain ⟨hM1Eq, hM1_0⟩ := flatKBufsMatch_pair_elim_at0 hB0 hLF1.2 hAt1 ((hRo1 1 rfl).trans rfl) hM1
      set stk1u := updateBytes stk1 30200 (List.replicate 712 0#8)
      rw [hM1Eq, List.set_cons_zero]
      -- Step the 6 `isaRaw 280` (`preserveLow64`) ops at indices 61..66
      let pref : Nat → List KSymVal := fun m => (List.range m).reverse.map fun j => .k128 (.var (220 + j))
      have hPrefSucc : ∀ m, pref (m + 1) = .k128 (.var (220 + m)) :: pref m := fun m => by
        simp [pref, List.range_succ, List.reverse_append]
      have hOpAt : ∀ k < 6, ∃ v e, blk.ops[61 + k]? = some (.isaRaw 280 [v]) ∧
          kEnvGet (pref k ++ se1) v = .k128 e := by
        intro k hk
        have hP := List.all_eq_true.mp hOkPres k (List.mem_range.mpr hk)
        have hDropEq : pref k ++ se1 = se2.drop (6 - k) := by
          have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        rw [hDropEq]
        cases hO : blk.ops[61 + k]? with
        | none => simp [hO] at hP
        | some op =>
          simp only [hO, b22Pres64ArgOk] at hP
          split at hP
          · rename_i v
            cases hG : kEnvGet (se2.drop (6 - k)) v with
            | k128 e => exact ⟨v, e, rfl, hG⟩
            | _ => rw [hG] at hP; simp at hP
          · simp at hP
      have hStepPres : ∀ (n m : Nat) (f : Nat → BitVec 128), m + n = 6 →
          (∀ i < 220, env.v128 i = f i) →
          (∀ f' : Nat → BitVec 128, (∀ i < 220, env.v128 i = f' i) →
            (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stk1u, .init (envCtx.symAddr 7) .discarded keccakRcAtom.bytes] ∗ F) ⊢
              arm64WpFuncM envCtx cfg onExit
                (fun out => match out with
                  | .jump nb nvs nrs => arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992) post tailPost nb nvs nrs
                  | .ret vals _ => |==> (planKeptRes arm64V4Arch.logic mlkemV5KyberEnc_l1.allocas (keptAllocaPlan 32992) ab ∗ post vals))
                (fun vals => |==> (planKeptRes arm64V4Arch.logic mlkemV5KyberEnc_l1.allocas (keptAllocaPlan 32992) ab ∗ tailPost vals))
                (evalPromotedOps envCtx.symAddr ab cfg.tlsBase ((blk.ops.drop 67).map PromotedOp.orig ++ [])
                  ((pref 6 ++ se1).map (KSymVal.evalVal { env with v128 := f' })) regs fun env' regs' => evalPromotedTerm blk.term env' regs')) →
          (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stk1u, .init (envCtx.symAddr 7) .discarded keccakRcAtom.bytes] ∗ F) ⊢
            arm64WpFuncM envCtx cfg onExit
              (fun out => match out with
                | .jump nb nvs nrs => arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992) post tailPost nb nvs nrs
                | .ret vals _ => |==> (planKeptRes arm64V4Arch.logic mlkemV5KyberEnc_l1.allocas (keptAllocaPlan 32992) ab ∗ post vals))
              (fun vals => |==> (planKeptRes arm64V4Arch.logic mlkemV5KyberEnc_l1.allocas (keptAllocaPlan 32992) ab ∗ tailPost vals))
              (evalPromotedOps envCtx.symAddr ab cfg.tlsBase ((blk.ops.drop (61 + m)).map PromotedOp.orig ++ [])
                ((pref m ++ se1).map (KSymVal.evalVal { env with v128 := f })) regs fun env' regs' => evalPromotedTerm blk.term env' regs') := by
        intro n; induction n with
        | zero =>
          intro m f hmn hLt hC
          have hm : m = 6 := by omega
          subst hm; exact hC f hLt
        | succ n ih =>
          intro m f hmn hLt hC
          obtain ⟨v, e, hOpM, hGM⟩ := hOpAt m (by omega)
          have hDropM : blk.ops.drop (61 + m) = .isaRaw 280 [v] :: blk.ops.drop (61 + (m + 1)) := by
            rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hOpM).1, (List.getElem?_eq_some_iff.mp hOpM).2]; rfl
          rw [hDropM]; simp only [List.map_cons, List.cons_append]
          have hEv : envGet ((pref m ++ se1).map (KSymVal.evalVal { env with v128 := f })) v = .v128 (e.eval { env with v128 := f }) := by
            rw [← kEnvGet_eval, hGM]; rfl
          refine arm64WpFuncM_isaRaw_preserveLow64 (v := e.eval { env with v128 := f }) (by simp only [envGetList, List.map, hEv]) fun w _ => ?_
          let f' : Nat → BitVec 128 := fun i => if i = 220 + m then w else f i
          have hMapEq : Val.v128 w :: (pref m ++ se1).map (KSymVal.evalVal { env with v128 := f }) =
              (pref (m + 1) ++ se1).map (KSymVal.evalVal { env with v128 := f' }) := by
            rw [hPrefSucc m, List.cons_append, List.map_cons]
            simp only [KSymVal.evalVal, K128.eval, f', ↓reduceIte]
            congr 1; rw [List.map_append, List.map_append]; congr 1
            · refine List.map_congr_left fun sv hsv => ?_
              simp only [pref, List.mem_map, List.mem_reverse, List.mem_range] at hsv
              rcases hsv with ⟨j, hj, rfl⟩; simp [KSymVal.evalVal, K128.eval, show j ≠ m by omega]
            · exact List.map_congr_left fun sv hsv =>
                kSymVal_eval_congr_lt rfl rfl rfl (fun i hi => by simp [show i ≠ 220 + m by omega]) (List.all_eq_true.mp hSe1Lt sv hsv)
          rw [hMapEq]
          exact ih (m + 1) f' (by omega) (fun i hi => (hLt i hi).trans (by simp [f', show i ≠ 220 + m by omega])) hC
      have hSe2Eq : pref 6 ++ se1 = se2 := rfl
      refine hStepPres 6 0 env.v128 rfl (fun _ _ => rfl) fun f5 hLt220 => ?_
      let env5 : KEnv := { env with v128 := f5 }
      rw [hSe2Eq]
      have hM1u := flatKBufsMatch_pair_mk (env := env5) hB1 rfl
        (flatKBuf_matches_congr_lt (e1 := env) (e2 := env5) (kb := { kb1 with clob := [] }) rfl rfl rfl rfl hLt220 hKb1Lt
          (flatKBuf_matches_reset_clob_updateBytes (off := 30200) (patch := List.replicate 712 0#8)
            hM1_0 hCh1 (by simp only [List.length_replicate, hLF1.1]; omega)
            (by simpa only [List.length_replicate] using hC16_1) (by simpa only [List.length_replicate] using hC8_1)))
      refine arm64WpFuncM_of_stepKOps (env := env5) hAlign (kencSymMap_ok (env := env5) hB1) (kencAllocaMap_ok (env := env5) hB0) hS3 hM1u fun m3 hM3 hRo3 => ?_
      have hRc3 : m3[1]? = some (.init (envCtx.symAddr 7) .discarded keccakRcAtom.bytes) := (hRo3 1 rfl).trans rfl
      obtain ⟨stk3, rfl, hM3_0⟩ := flatKBufsMatch_pair_elim (env := env5) hB0 hLF3.2 hRc3 hM3
      have hLen3 : stk3.length = 32992 := (flatKBuf_matches_len hM3_0).trans hLF3.1
      dsimp only [evalPromotedOps]; rw [hTerm]; dsimp only [evalPromotedTerm]; simp only [arm64WpFuncM_ret]
      rw [envGetList_map_kSymVal_evalVal, hArgEq]
      have hOutEq : (kParamsK kPassRowSyms 0 kencK3Cfg).map (KSymVal.evalVal env5) =
          (kParamsK kPassRowSyms 0 kencK3Cfg).map (KSymVal.evalVal env) :=
        List.map_congr_left fun sv hsv => (kSymVal_eval_congr_lt (e1 := env) (e2 := env5) rfl rfl rfl hLt220 (List.all_eq_true.mp hOutLt sv hsv)).symm
      rw [hOutEq]
      have hPres3 : ∀ i, ¬ isScratchByte i → stk3[i]? = stk[i]? := fun i hi =>
        (flatKBuf_preserves_nonScratch hM3_0 hClob3 i hi).trans
          ((updateBytes_getElem?_outside (by simp only [List.length_replicate, hLen1]; omega)
            (by unfold isScratchByte at hi; simp only [List.length_replicate]; omega)).trans
            (flatKBuf_preserves_nonScratch hM1_0 hClob1 i hi))
      have hPoly3 : (stk3.drop 2608).take 2176 = (stk.drop 2608).take 2176 :=
        (slice_preserved_of_matches hM3_0 hNoP3).trans
          ((updateBytes_slice_disjoint (by simp only [List.length_replicate, hLen1]; omega) (by simp only [List.length_replicate]; omega)).trans
            (slice_preserved_of_matches hM1_0 hNoP1))
      have hCnt3 : (stk3.drop 24768).take 32 = packU64x4 0 0 0 0 :=
        (slice_preserved_of_matches hM3_0 hNoC3).trans
          ((updateBytes_slice_disjoint (by simp only [List.length_replicate, hLen1]; omega) (by simp only [List.length_replicate]; omega)).trans
            ((slice_preserved_of_matches hM1_0 hNoC1).trans hCnt0))
      have hSlots23_env : ∀ p ∈ b23KScrSlotsK, p.1 + 16 ≤ 32992 ∧ (stk3.drop p.1).take 16 = leBytes128 (p.2.eval env) := by
        have hS5 := slots16_of_matches hM3_0 hLF3.1 hSlots23
        have hLt23 : b23KScrSlotsK.all (fun p => k128V128Lt 220 p.2) = true := by decide
        intro p hp; have h := hS5 p hp
        rw [← k128_eval_congr_lt (e1 := env) (e2 := env5) rfl rfl hLt220 (List.all_eq_true.mp hLt23 p hp)] at h; exact h
      exact hCont stk3 hLen3 hPres3 hPoly3 hCnt3 hSlots23_env

/-! ### 7.3 `wp_b13_to_b14` (`memset 2176` Poly Zero + Row Init) -/

private theorem wp_b13_to_b14
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {rho stk : List (BitVec 8)} {r : Nat} {regs : RegEnv} {F : SepProp}
    (hMemset : KyberEncSampleMemsetOk envCtx)
    (hAlign : (ab 0).toNat % 16 = 0) (hNoWrap : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hRo : StackRoOk (ab 0) rho stk)
    (hCont : ∀ stk',
      stk'.length = 32992 →
      (∀ i, ¬ isScratchByte i → stk'[i]? = stk[i]?) →
      (stk'.drop 2608).take 2176 = List.replicate 2176 0#8 →
      (stk'.drop 24768).take 32 = packU64x4 0 0 0 0 →
      (∀ p ∈ b14InitKScr, p.1 + 16 ≤ 32992 ∧
        (stk'.drop p.1).take 16 = leBytes128 (p.2.eval (mkInitEnv (ab 0) (envCtx.symAddr 7) rho r))) →
      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stk', .init (envCtx.symAddr 7) .discarded keccakRcAtom.bytes] ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 14 (b13K1ParamsK.map (KSymVal.evalVal (mkInitEnv (ab 0) (envCtx.symAddr 7) rho r))) regs) :
    (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stk, .init (envCtx.symAddr 7) .discarded keccakRcAtom.bytes] ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 13 ((b13ArgsK (.var 0)).map (KSymVal.evalVal (mkRowEnv (ab 0) (envCtx.symAddr 7) rho r))) regs := by
  set env := mkInitEnv (ab 0) (envCtx.symAddr 7) rho r
  have hB0 : env.bases 0 = ab 0 := rfl
  have hB1 : env.bases 1 = envCtx.symAddr 7 := rfl
  have hArgsEq : (b13ArgsK (.var 0)).map (KSymVal.evalVal (mkRowEnv (ab 0) (envCtx.symAddr 7) rho r)) =
      (b13ArgsK (.var 0)).map (KSymVal.evalVal env) := by
    simp [b13ArgsK, KSymVal.evalVal, K64.eval, env, mkInitEnv, mkRowEnv]
  rw [hArgsEq]
  have hChk := b13_full_chk
  cases hBlk : mlkemV5KyberEnc_l1.blocks[13]? with | none => simp [hBlk] at hChk | some blk =>
  simp only [hBlk] at hChk
  cases hS1 : stepCallSplit blk.ops 14 (b13ArgsK (.var 0)).reverse [mkStackKBuf, rcFlatKBuf] 2 1
      [.ptr 0 2608, .k64 (.const 0#64), .k64 (.const 2176#64)] (.ptr 0 2608) with | none => simp [hS1] at hChk | some p1 =>
  rcases p1 with ⟨se1, kb1s⟩; simp only [hS1] at hChk
  cases kb1s with | nil => simp at hChk | cons kb1 r1s =>
  cases r1s with | nil => simp at hChk | cons r1 r1t =>
  cases r1t with | cons _ _ => simp at hChk | nil =>
  simp only [Bool.and_eq_true, beq_iff_eq] at hChk
  rcases hChk with ⟨⟨⟨⟨⟨rfl, hClob1⟩, hCh1⟩, hC16_1⟩, hC8_1⟩, hRest13⟩
  cases hS2 : stepKOps kencSymMap kencAllocaMap (blk.ops.drop 15) se1 [{ kb1 with clob := [] }, rcFlatKBuf] with | none => simp [hS2] at hRest13 | some p2 =>
  rcases p2 with ⟨se2, kb2s⟩; simp only [hS2] at hRest13
  cases kb2s with | nil => simp at hRest13 | cons kb2 r2s =>
  cases r2s with | nil => simp at hRest13 | cons r2 r2t =>
  cases r2t with | cons _ _ => simp at hRest13 | nil =>
  cases hTerm : blk.term <;> simp only [hTerm, Bool.false_eq_true] at hRest13
  case br tgt argVars =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hRest13
    rcases hRest13 with ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hArgEq⟩, hClob2⟩, hNoP2⟩, hL1680⟩, hL2448⟩, hCnt2⟩
    have hLF1 : kb1.len = 32992 ∧ kb1.full = true := (stepCallSplit_preserves_len_full hS1).2.2 0 _ _ rfl rfl
    have hLF2 : kb2.len = 32992 ∧ kb2.full = true := let h := (stepKOps_preserves_len_full hS2).2 0 _ _ rfl rfl; ⟨h.1.trans hLF1.1, h.2.trans hLF1.2⟩
    have hM0 := flatKBufsMatch_pair_rho (kScr16 := []) (extra8 := []) hB0 hB1 rfl rfl rfl rfl rfl rfl hRo (fun _ h => by cases h) (fun _ h => by cases h)
    refine Entails.trans ?_ (arm64WpPromotedBlock_step kyberEncV5_keptPlan_valid)
    rw [evalPromotedBlockStep_keptAllocaPlan hBlk, show blk.ops.map PromotedOp.orig = blk.ops.map PromotedOp.orig ++ [] by simp, ← List.map_reverse]
    refine arm64WpFuncM_stepCallSplit_memset_flat hMemset (Or.inr rfl) hB0 rfl hAlign hNoWrap (by omega)
      (kencSymMap_ok hB1) (kencAllocaMap_ok hB0) hS1 hM0 ⟨kb1, rfl, hLF1⟩
      fun m1 stk1 hM1 hRo1 hAt1 hLen1 => ?_
    obtain ⟨hM1Eq, hM1_0⟩ := flatKBufsMatch_pair_elim_at0 hB0 hLF1.2 hAt1 ((hRo1 1 rfl).trans rfl) hM1
    set stk1u := updateBytes stk1 2608 (List.replicate 2176 0#8)
    have hM1u := flatKBufsMatch_pair_mk hB1 rfl
      (flatKBuf_matches_reset_clob_updateBytes (off := 2608) (patch := List.replicate 2176 0#8)
        hM1_0 hCh1 (by simp only [List.length_replicate, hLF1.1]; omega)
        (by simpa only [List.length_replicate] using hC16_1) (by simpa only [List.length_replicate] using hC8_1))
    rw [hM1Eq, List.set_cons_zero]
    refine arm64WpFuncM_of_stepKOps hAlign (kencSymMap_ok hB1) (kencAllocaMap_ok hB0) hS2 hM1u fun m2 hM2 hRo2 => ?_
    obtain ⟨stk2, rfl, hM2_0⟩ := flatKBufsMatch_pair_elim hB0 hLF2.2 ((hRo2 1 rfl).trans rfl) hM2
    dsimp only [evalPromotedOps]; rw [hTerm]; dsimp only [evalPromotedTerm]; simp only [arm64WpFuncM_ret]
    rw [envGetList_map_kSymVal_evalVal, hArgEq]
    have hPres2 : ∀ i, ¬ isScratchByte i → stk2[i]? = stk[i]? := fun i hi =>
      (flatKBuf_preserves_nonScratch hM2_0 hClob2 i hi).trans
        ((updateBytes_getElem?_outside (by simp only [List.length_replicate, hLen1]; omega)
          (by unfold isScratchByte at hi; simp only [List.length_replicate]; omega)).trans (flatKBuf_preserves_nonScratch hM1_0 hClob1 i hi))
    have hPoly2 : (stk2.drop 2608).take 2176 = List.replicate 2176 0#8 :=
      (slice_preserved_of_matches hM2_0 hNoP2).trans (updateBytes_slice_eq_len List.length_replicate (by omega))
    have hCnt2' : (stk2.drop 24768).take 32 = packU64x4 0 0 0 0 := by
      rcases hM2_0 with ⟨bs, hEq, _, hBsL, _, _, h8, _, _⟩; injection hEq with _ _ hBs; subst hBs
      unfold packU64x4
      refine list_eq_concat4 (k := 8) (by simp [hBsL, hLF2.1])
        (by rw [slice_of_slice (by omega), Nat.add_zero]; exact (h8 24768 (.const 0#64) (eq_of_beq (List.all_eq_true.mp hCnt2 (24768, .const 0#64) (by decide)))).2)
        (by rw [slice_of_slice (by omega)]; exact (h8 24776 (.const 0#64) (eq_of_beq (List.all_eq_true.mp hCnt2 (24776, .const 0#64) (by decide)))).2)
        (by rw [slice_of_slice (by omega)]; exact (h8 24784 (.const 0#64) (eq_of_beq (List.all_eq_true.mp hCnt2 (24784, .const 0#64) (by decide)))).2)
        (by rw [slice_of_slice (by omega)]; exact (h8 24792 (.const 0#64) (eq_of_beq (List.all_eq_true.mp hCnt2 (24792, .const 0#64) (by decide)))).2)
    have hScr14 : ∀ p ∈ b14InitKScr, p.1 + 16 ≤ 32992 ∧ (stk2.drop p.1).take 16 = leBytes128 (p.2.eval env) := by
      rcases hM2_0 with ⟨bs, hEq, _, _, _, h16, _, _, _⟩; injection hEq with _ _ hBs; subst hBs
      intro p hp; simp only [b14InitKScr, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨by decide, (h16 1680 _ hL1680).2⟩
      · exact ⟨by decide, by simpa [K128.eval, env, mkInitEnv, simdIns8_zero_eq_zext] using (h16 2448 _ hL2448).2⟩
    exact hCont stk2 ((flatKBuf_matches_len hM2_0).trans hLF2.1) hPres2 hPoly2 hCnt2' hScr14

/-! ### 7.4 Full Row (`b13 → b14 → b22 → b23 → b157 → b12`) -/

private theorem wp_row_b13_to_b12
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {rho stk : List (BitVec 8)} {r : Nat} {regs : RegEnv} {F : SepProp}
    (hMemset : KyberEncSampleMemsetOk envCtx) (hMemcpy : KyberEncSampleMemcpyOk envCtx)
    (hRho : rho.length = 32) (hr : r < 4) (hMat : Shake128MatrixTerminates rho 4)
    (hAlign : (ab 0).toNat % 16 = 0) (hNoWrap : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hRo : StackRoOk (ab 0) rho stk)
    (hCont : ∀ stk' extra' h0' h1' h2' h3',
      stk'.length = 32992 →
      (∀ i, ¬ isScratchByte i → (i < 12880 + 2048 * r ∨ 12880 + 2048 * r + 2048 ≤ i) → stk'[i]? = stk[i]?) →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r 0) (extra' + 3))) 256 h0' →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r 1) (extra' + 3))) 256 h1' →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r 2) (extra' + 3))) 256 h2' →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r 3) (extra' + 3))) 256 h3' →
      (stk'.drop (12880 + 2048 * r + 0)).take 512 = (packHalfwordsLE h0').take 512 →
      (stk'.drop (12880 + 2048 * r + 512)).take 512 = (packHalfwordsLE h1').take 512 →
      (stk'.drop (12880 + 2048 * r + 1024)).take 512 = (packHalfwordsLE h2').take 512 →
      (stk'.drop (12880 + 2048 * r + 1536)).take 512 = (packHalfwordsLE h3').take 512 →
      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stk', .init (envCtx.symAddr 7) .discarded keccakRcAtom.bytes] ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 12 (b12ArgsK.map (KSymVal.evalVal (mkRowEnv (ab 0) (envCtx.symAddr 7) rho r))) regs) :
    (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stk, .init (envCtx.symAddr 7) .discarded keccakRcAtom.bytes] ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 13 ((b13ArgsK (.var 0)).map (KSymVal.evalVal (mkRowEnv (ab 0) (envCtx.symAddr 7) rho r))) regs := by
  refine wp_b13_to_b14 hMemset hAlign hNoWrap hRo fun stk1 hL1 hP1 hPoly1 hCnt1 hK14 => ?_
  have hRo1 := stackRoOk_of_pres hRo hL1 hP1
  refine arm64WpPromotedBlock_kept_of_bufReaches kyberEncV5_keptPlan_valid
    (Stop := fun out m' => ∃ stk2, m' = [.init (ab 0) .full stk2, .init (envCtx.symAddr 7) .discarded keccakRcAtom.bytes] ∧
      out = .jump 22 ((kExitK kPassRowSyms 75 kencK2Cfg).map (KSymVal.evalVal (mkInitEnv (ab 0) (envCtx.symAddr 7) rho r))) regs ∧
      stk2.length = 32992 ∧ (∀ i, ¬ isScratchByte i → stk2[i]? = stk1[i]?) ∧
      (∀ i, 2608 ≤ i → i < 4784 → stk2[i]? = stk1[i]?) ∧ (stk2.drop 24768).take 32 = packU64x4 0 0 0 0 ∧
      (∀ p ∈ b22KScrSlotsK, p.1 + 16 ≤ 32992 ∧ (stk2.drop p.1).take 16 = leBytes128 (p.2.eval (mkInitEnv (ab 0) (envCtx.symAddr 7) rho r))))
    (bufReaches_b14_to_b22 hRho hr hAlign hRo1 hK14 hCnt1 fun stk2 hL2 hP2 hPoly2 hCnt2 hK22 =>
      BufReaches.done _ _ _ _ ⟨stk2, rfl, rfl, hL2, hP2, hPoly2, hCnt2, hK22⟩)
    (fun nb nvs nrs m' hSt => ?_) (fun _ _ _ hSt => by rcases hSt with ⟨_, _, h, _⟩; cases h)
  rcases hSt with ⟨stk2, rfl, hJ, hL2, hP2, hPoly2, hCnt2, hK22⟩
  injection hJ with h1 h2 h3; subst nb; subst nvs; subst nrs
  have hRo2 := stackRoOk_of_pres hRo1 hL2 hP2
  have hPoly2' : (stk2.drop 2608).take 2176 = List.replicate 2176 0#8 := by
    rw [← hPoly1]; exact list_slice_eq_of_getElem? fun j hj1 hj2 => hPoly2 j hj1 hj2
  refine wp_b22_to_b23 hMemset hAlign hNoWrap hRo2 hCnt2 hK22 fun stk3 hL3 hP3 hPoly3 hCnt3 hK23 => ?_
  have hRo3 := stackRoOk_of_pres hRo2 hL3 hP3
  refine arm64WpPromotedBlock_kept_of_bufReaches kyberEncV5_keptPlan_valid
    (Stop := fun out m' => ∃ stk4 extra' h0' h1' h2' h3',
      m' = [.init (ab 0) .full stk4, .init (envCtx.symAddr 7) .discarded keccakRcAtom.bytes] ∧
      out = .jump 157 (b157ArgsK.map (KSymVal.evalVal (mkRowEnv (ab 0) (envCtx.symAddr 7) rho r))) regs ∧
      stk4.length = 32992 ∧ (∀ i, ¬ isScratchByte i → stk4[i]? = stk3[i]?) ∧
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r 0) (extra' + 3))) 256 h0' ∧
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r 1) (extra' + 3))) 256 h1' ∧
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r 2) (extra' + 3))) 256 h2' ∧
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r 3) (extra' + 3))) 256 h3' ∧
      (stk4.drop 2624).take 512 = (packHalfwordsLE h0').take 512 ∧
      (stk4.drop 3136).take 512 = (packHalfwordsLE h1').take 512 ∧
      (stk4.drop 3648).take 512 = (packHalfwordsLE h2').take 512 ∧
      (stk4.drop 4160).take 512 = (packHalfwordsLE h3').take 512)
    (bufReaches_b23_to_b157 hRho hr hMat hAlign hRo3 (hPoly3.trans hPoly2') hCnt3 hK23
      fun stk4 extra' h0' h1' h2' h3' hL4 hP4 hc0 hc1 hc2 hc3 hC0 hC1 hC2 hC3 =>
        BufReaches.done _ _ _ _ ⟨stk4, extra', h0', h1', h2', h3', rfl, rfl, hL4, hP4, hc0, hc1, hc2, hc3, hC0, hC1, hC2, hC3⟩)
    (fun nb nvs nrs m' hSt => ?_) (fun _ _ _ hSt => by rcases hSt with ⟨_, _, _, _, _, _, _, h, _⟩; cases h)
  rcases hSt with ⟨stk4, extra', h0', h1', h2', h3', rfl, hJ, hL4, hP4, hc0, hc1, hc2, hc3, hC0, hC1, hC2, hC3⟩
  injection hJ with h1 h2 h3; subst nb; subst nvs; subst nrs
  refine wp_b157_to_b12 hMemcpy hr hAlign hNoWrap (stackRoOk_of_pres hRo3 hL4 hP4) fun stk5 hL5 hMat5 hP5 => ?_
  exact hCont stk5 extra' h0' h1' h2' h3' hL5
    (fun i hi hOut => (hP5 i hi hOut).trans ((hP4 i hi).trans ((hP3 i hi).trans ((hP2 i hi).trans (hP1 i hi)))))
    hc0 hc1 hc2 hc3
    ((hMat5 0 (by decide)).trans hC0) ((hMat5 1 (by decide)).trans hC1)
    ((hMat5 2 (by decide)).trans hC2) ((hMat5 3 (by decide)).trans hC3)

/-! ### 7.5 `wp_b11_to_b13` (`memcpy t_hat[3]` + `.rodata` & `rho` Lanes Setup) -/

private def b11Env (envCtx : Arm64EnvCtx) (ab0 pkPtr : BitVec 64) (dqPk : Dfrac) (pk : List (BitVec 8)) : KEnv :=
  { bases := fun
      | 0 => ab0 | 1 => envCtx.symAddr 7 | 2 => pkPtr | 3 => envCtx.symAddr 5
      | 4 => envCtx.symAddr 6 | 5 => envCtx.symAddr 8 | 6 => envCtx.symAddr 9 | 7 => envCtx.symAddr 10
      | _ => 0#64,
    dq := fun | 0 => .full | 2 => dqPk | _ => .discarded,
    v64 := fun _ => 0#64,
    v128 := fun _ => 0#128,
    chunk := fun _ k => word128OfBytesLE pk (16 * k) }

private theorem wp_b11_to_b13
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {pkPtr : BitVec 64} {dqPk : Dfrac} {pk stk : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hMemcpy : KyberEncSampleMemcpyOk envCtx)
    (hAlign : (ab 0).toNat % 16 = 0) (hNoWrap : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hPkLen : pk.length = 1568) (hSLen : stk.length = 32992)
    (hPtr232 : (stk.drop 232).take 8 = leBytes64 (ab 0 + 29160#64))
    (hCont : ∀ stk',
      stk'.length = 32992 →
      StackRoOk (ab 0) ((pk.drop 1536).take 32) stk' →
      (stk'.drop 22608).take 512 = (stk.drop 2608).take 512 →
      (∀ i, (i < 144 ∨ 352 ≤ i) → (i < 22608 ∨ 23120 ≤ i) → stk'[i]? = stk[i]?) →
      (ptsTo (ab 0) .full stk' ∗ ptsTo pkPtr dqPk pk ∗ kyberEncSampleRoSep envCtx ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 13 ((b13ArgsK (.var 0)).map (KSymVal.evalVal (mkRowEnv (ab 0) (envCtx.symAddr 7) ((pk.drop 1536).take 32) 0))) regs) :
    (ptsTo (ab 0) .full stk ∗ ptsTo pkPtr dqPk pk ∗ kyberEncSampleRoSep envCtx ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 11 (kyberEncB11Args (ab 0) pkPtr) regs := by
  set env := b11Env envCtx (ab 0) pkPtr dqPk pk
  have hB0 : env.bases 0 = ab 0 := rfl
  have hSym : ∀ s sv, b11SymMap s = some sv → sv.evalVal env = .int .w64 (envCtx.symAddr s) := by
    intro s sv hs
    unfold b11SymMap at hs
    split at hs <;> simp only [Option.some.injEq, reduceCtorEq] at hs
    all_goals (subst hs; simp [KSymVal.evalVal, env, b11Env])
  let m0 : BufMem :=
    [ .init (ab 0) .full stk, .init (envCtx.symAddr 7) .discarded keccakRcAtom.bytes,
      .init pkPtr dqPk pk, .init (envCtx.symAddr 5) .discarded cst16_off2550Atom.bytes,
      .init (envCtx.symAddr 6) .discarded cst16_off2560Atom.bytes, .init (envCtx.symAddr 8) .discarded cst16_off2570Atom.bytes,
      .init (envCtx.symAddr 9) .discarded cst16_off2590Atom.bytes, .init (envCtx.symAddr 10) .discarded cst16_off2580Atom.bytes ]
  let origs0 : List (List (BitVec 8)) :=
    [ stk, keccakRcAtom.bytes, pk, cst16_off2550Atom.bytes,
      cst16_off2560Atom.bytes, cst16_off2570Atom.bytes, cst16_off2590Atom.bytes, cst16_off2580Atom.bytes ]
  have hPack : (ptsTo (ab 0) .full stk ∗ ptsTo pkPtr dqPk pk ∗ kyberEncSampleRoSep envCtx ∗ F) ⊢
      (interpBufMem arm64V4Arch.logic m0 ∗ F) := by
    simp only [m0, interpBufMem_cons_arm64, interpBufCell_init_arm64, interpBufMem_nil_arm64,
      AtomSep.sepConj_emp, kyberEncSampleRoSep]; sep_perm
  have hM0 : FlatKBufsMatch env origs0 b11InitKBufs m0 := by
    refine ⟨rfl, rfl, fun i kbi origi ci hki hoi hci => ?_⟩
    have hAtomMatch : ∀ (idx : Nat) (bs : List (BitVec 8)) (w : BitVec 128),
        env.dq idx = .discarded → bs.length = 16 → word128OfBytesLE bs 0 = w →
        ({ len := 16, full := false, cache16 := [(0, .const w)] } : FlatKBuf).Matches env idx bs (.init (env.bases idx) .discarded bs) := by
      intro idx bs w hDq hL hW
      refine ⟨bs, (by rw [hDq]), (fun h => by cases h), hL, (by dsimp only; omega), ?_, (fun _ _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ => rfl)⟩
      intro o e hLk; rcases (by simpa using lookupNat_mem hLk : o = 0 ∧ e = .const w) with ⟨rfl, rfl⟩
      exact ⟨by dsimp only; omega, by rw [K128.eval, ← hW, AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]⟩
    match i with
    | 0 =>
      dsimp only [b11InitKBufs, origs0, m0] at hki hoi hci; cases hki; cases hoi; cases hci
      refine ⟨stk, rfl, (fun _ => rfl), hSLen, (by decide), (fun _ _ h => by cases h), ?_, (fun _ _ _ h => by cases h), (fun _ _ => rfl)⟩
      intro o e hLk; rcases (by simpa using lookupNat_mem hLk : o = 232 ∧ e = .ptrVal 0 29160) with ⟨rfl, rfl⟩
      exact ⟨by decide, by simpa [K64.eval, env, b11Env] using hPtr232⟩
    | 1 => dsimp only [b11InitKBufs, origs0, m0] at hki hoi hci; cases hki; cases hoi; cases hci; exact flatKBuf_matches_rc rfl rfl
    | 2 =>
      dsimp only [b11InitKBufs, origs0, m0] at hki hoi hci; cases hki; cases hoi; cases hci
      refine ⟨pk, rfl, (fun h => by cases h), hPkLen, (by decide), (fun _ _ h => by cases h), (fun _ _ h => by cases h), ?_, (fun _ _ => rfl)⟩
      intro cB cL cI hEq k h1 h2 _; cases hEq; rw [Nat.zero_add]
      exact (AtomSep.Pure.leBytes128_word128OfBytesLE (xs := pk) (off := 16 * k) (by omega)).symm
    | 3 => dsimp only [b11InitKBufs, origs0, m0] at hki hoi hci; cases hki; cases hoi; cases hci; exact hAtomMatch 3 _ _ rfl (by decide) cst16_off2550_word128
    | 4 => dsimp only [b11InitKBufs, origs0, m0] at hki hoi hci; cases hki; cases hoi; cases hci; exact hAtomMatch 4 _ _ rfl (by decide) cst16_off2560_word128
    | 5 => dsimp only [b11InitKBufs, origs0, m0] at hki hoi hci; cases hki; cases hoi; cases hci; exact hAtomMatch 5 _ _ rfl (by decide) cst16_off2570_word128
    | 6 => dsimp only [b11InitKBufs, origs0, m0] at hki hoi hci; cases hki; cases hoi; cases hci; exact hAtomMatch 6 _ _ rfl (by decide) cst16_off2590_word128
    | 7 => dsimp only [b11InitKBufs, origs0, m0] at hki hoi hci; cases hki; cases hoi; cases hci; exact hAtomMatch 7 _ _ rfl (by decide) cst16_off2580_word128
    | _ + 8 => simp [b11InitKBufs] at hki
  have hChk := b11_full_chk
  cases hBlk : mlkemV5KyberEnc_l1.blocks[11]? with | none => simp [hBlk] at hChk | some blk =>
  simp only [hBlk] at hChk
  cases hS1 : stepCallSplit blk.ops 10 b11ArgsK.reverse b11InitKBufs 4 1
      [.ptr 0 22608, .ptr 0 2608, .k64 (.const 512#64)] (.ptr 0 22608) b11SymMap kencAllocaMap with | none => simp [hS1] at hChk | some p1 =>
  rcases p1 with ⟨se1, kb1⟩; simp only [hS1, Bool.and_eq_true, beq_iff_eq] at hChk; rcases hChk with ⟨rfl, hRest11⟩
  cases hS2 : stepKOps b11SymMap kencAllocaMap (blk.ops.drop 11) se1 b11InitKBufs with | none => simp [hS2] at hRest11 | some p2 =>
  rcases p2 with ⟨se2, kb2s⟩; simp only [hS2] at hRest11
  cases kb2s with | nil => simp at hRest11 | cons kb0' rest' =>
  cases hTerm : blk.term <;> simp only [hTerm, Bool.false_eq_true] at hRest11
  case br tgt argVars =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hRest11
    rcases hRest11 with ⟨⟨⟨⟨⟨rfl, hArgEq⟩, hRestEq⟩, hClob0⟩, hRo16⟩, hRo8⟩
    have hLF0' : kb0'.len = 32992 ∧ kb0'.full = true := (stepKOps_preserves_len_full hS2).2 0 _ _ rfl rfl
    have hMemEqOfRo : ∀ {m' mPrev : BufMem} {s : List (BitVec 8)}, mPrev.tail = m0.tail → m'.length = 8 → m'[0]? = some (.init (ab 0) .full s) →
        (∀ j : Nat, b11InitKBufs[j]?.map FlatKBuf.full = some false → m'[j]? = mPrev[j]?) →
        m' = .init (ab 0) .full s :: m0.tail := fun {m' mPrev s} hTail hL h0 hRo => by
      have hTailAt : ∀ j, 1 ≤ j → mPrev[j]? = m0[j]? := fun j hj => by
        cases mPrev with | nil => simp [m0] at hTail | cons _ tl =>
        cases j with | zero => omega | succ k => simp only [List.tail_cons] at hTail; rw [List.getElem?_cons_succ, hTail]; rfl
      apply List.ext_getElem?; intro j
      match j with
      | 0 => exact h0
      | 1 | 2 | 3 | 4 | 5 | 6 | 7 => exact (hRo _ rfl).trans (hTailAt _ (by omega))
      | k + 8 => rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp [m0])]
    rw [show kyberEncB11Args (ab 0) pkPtr = b11ArgsK.map (KSymVal.evalVal env) by simp [kyberEncB11Args, b11ArgsK, KSymVal.evalVal, env, b11Env]]
    refine Entails.trans hPack (Entails.trans ?_ (arm64WpPromotedBlock_step kyberEncV5_keptPlan_valid))
    rw [evalPromotedBlockStep_keptAllocaPlan hBlk, show blk.ops.map PromotedOp.orig = blk.ops.map PromotedOp.orig ++ [] by simp, ← List.map_reverse]
    refine arm64WpFuncM_stepCallSplit_memcpy_flat hMemcpy (Or.inl rfl) (dstOff := 22608) (by simp [KSymVal.evalVal, hB0])
      hB0 rfl hAlign hNoWrap (by omega) (by omega) (by omega) hSym (kencAllocaMap_ok hB0)
      hS1 hM0 ⟨b11InitKBufs[0], rfl, rfl, rfl⟩ fun m1 stk1 hM1 hRo1 hAt1 hLen1 => ?_
    have hM1Eq := hMemEqOfRo (mPrev := m0) rfl (by rw [← hM1.1]; rfl) hAt1 hRo1
    have hStk1Eq : stk1 = stk := flatKBuf_clob_empty_eq (hM1.2.2 0 _ stk (.init (ab 0) .full stk1) rfl rfl hAt1) rfl
    subst stk1
    set stk1u := updateBytes stk 22608 ((stk.drop 2608).take 512)
    have hM1u : FlatKBufsMatch env (stk1u :: origs0.tail) b11InitKBufs (.init (ab 0) .full stk1u :: m0.tail) := by
      refine ⟨rfl, rfl, fun i kbi origi ci hki hoi hci => ?_⟩
      cases i with
      | zero =>
        simp only [b11InitKBufs, List.getElem?_cons_zero, Option.some.injEq] at hki hoi hci; subst hki; subst hoi; subst hci
        exact flatKBuf_matches_reset_clob_updateBytes (hM1.2.2 0 _ stk (.init (ab 0) .full stk) rfl rfl hAt1) rfl (by simp [hSLen])
          (by rw [List.length_take_of_le (by simp [hSLen])]; decide) (by rw [List.length_take_of_le (by simp [hSLen])]; decide)
      | succ k => exact hM0.2.2 (k + 1) kbi origi ci hki hoi hci
    rw [hM1Eq, List.set_cons_zero]
    refine arm64WpFuncM_of_stepKOps hAlign hSym (kencAllocaMap_ok hB0) hS2 hM1u fun m2 hM2 hRo2 => ?_
    have h0Lt2 : 0 < m2.length := by have := hM2.1; simp at this; omega
    rcases hM2.2.2 0 kb0' stk1u (m2[0]'h0Lt2) rfl rfl (List.getElem?_eq_getElem h0Lt2) with ⟨stk2, hEq2, _, hL2, _, h16_2, h8_2, _, hO2⟩
    have hM2Eq := hMemEqOfRo (mPrev := .init (ab 0) .full stk1u :: m0.tail) rfl (by rw [← hM2.1, List.length_cons, hRestEq]; rfl) (by rw [List.getElem?_eq_getElem h0Lt2, hEq2]; rfl) hRo2
    have hLen2 : stk2.length = 32992 := hL2.trans hLF0'.1
    dsimp only [evalPromotedOps]; rw [hTerm]; dsimp only [evalPromotedTerm]; simp only [arm64WpFuncM_ret]
    rw [envGetList_map_kSymVal_evalVal, hArgEq,
      show (b13ArgsK (.const 0#64)).map (KSymVal.evalVal env) =
        (b13ArgsK (.var 0)).map (KSymVal.evalVal (mkRowEnv (ab 0) (envCtx.symAddr 7) ((pk.drop 1536).take 32) 0)) by
        simp [b13ArgsK, KSymVal.evalVal, K64.eval, env, b11Env, mkRowEnv, kencFlatBases]]
    refine Entails.trans (show (interpBufMem arm64V4Arch.logic m2 ∗ F) ⊢
        (ptsTo (ab 0) .full stk2 ∗ ptsTo pkPtr dqPk pk ∗ kyberEncSampleRoSep envCtx ∗ F) by
      rw [hM2Eq]; simp only [m0, List.tail, interpBufMem_cons_arm64, interpBufCell_init_arm64, interpBufMem_nil_arm64, AtomSep.sepConj_emp, kyberEncSampleRoSep]; sep_perm) ?_
    set rho := (pk.drop 1536).take 32
    have hWRho : ∀ k < 2, word128OfBytesLE pk (16 * (96 + k)) = word128OfBytesLE rho (16 * k) := fun k hk => by
      have hE : leBytes128 (word128OfBytesLE pk (16 * (96 + k))) = leBytes128 (word128OfBytesLE rho (16 * k)) := by
        rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [rho, hPkLen]; omega),
          show rho = (pk.drop 1536).take 32 from rfl, slice_of_slice (by omega), show 16 * (96 + k) = 1536 + 16 * k by omega]
      simpa [AtomSep.Pure.word128OfBytesLE_leBytes128] using congrArg (fun l => word128OfBytesLE l 0) hE
    have hRoOk : StackRoOk (ab 0) rho stk2 := by
      refine ⟨hLen2, fun p hp => ?_, fun p hp => ?_⟩
      · have hLk : ∀ o e, (o, e) ∈ b11ExpectedRo16 → (stk2.drop o).take 16 = leBytes128 (e.eval env) := fun o e hMem =>
          (h16_2 o e (eq_of_beq (List.all_eq_true.mp hRo16 (o, e) hMem))).2
        simp only [roCache16, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hLk 144 (.const 0x00000000000000040000000000000000#128) (by decide)
        · exact hLk 160 (.const 0x000000000000000000000000001f0300#128) (by decide)
        · exact hLk 176 (.const 0x000000000000000000000000001f0200#128) (by decide)
        · exact hLk 192 (.const 0x000000000000000000000000001f0100#128) (by decide)
        · exact hLk 272 (.const 0xffffffffffffffffffffffffff0000ff#128) (by decide)
        · simpa [K128.eval, env, b11Env, mkRowEnv, rhoLane128, hWRho 1 (by decide)] using hLk 288 (.dupHi (.chunk 2 97)) (by decide)
        · simpa [K128.eval, env, b11Env, mkRowEnv, rhoLane128, hWRho 1 (by decide)] using hLk 304 (.dupLo (.chunk 2 97)) (by decide)
        · simpa [K128.eval, env, b11Env, mkRowEnv, rhoLane128, hWRho 0 (by decide)] using hLk 320 (.dupHi (.chunk 2 96)) (by decide)
        · simpa [K128.eval, env, b11Env, mkRowEnv, rhoLane128, hWRho 0 (by decide)] using hLk 336 (.dupLo (.chunk 2 96)) (by decide)
      · have hLk := (h8_2 p.1 p.2 (eq_of_beq (List.all_eq_true.mp hRo8 p hp))).2
        simp only [roCache8, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> exact hLk
    have hLP : ((stk.drop 2608).take 512).length = 512 := List.length_take_of_le (by simp [hSLen])
    have hPresOut : ∀ i, (i < 144 ∨ 352 ≤ i) → (i < 22608 ∨ 23120 ≤ i) → stk2[i]? = stk[i]? := fun i h1 h2 =>
      (hO2 i fun p hp => by have hB := List.all_eq_true.mp hClob0 p hp; simp only [Bool.and_eq_true, Nat.ble_eq] at hB; omega).trans
        (updateBytes_getElem?_outside (by rw [hLP, hSLen]; omega) (by rw [hLP]; exact h2))
    have hCopy : (stk2.drop 22608).take 512 = (stk.drop 2608).take 512 :=
      (list_slice_eq_of_getElem? fun j hj1 hj2 => hO2 j fun p hp => by
        have hB := List.all_eq_true.mp hClob0 p hp; simp only [Bool.and_eq_true, Nat.ble_eq] at hB; omega).trans
        (updateBytes_slice_eq_len hLP (by omega))
    exact hCont stk2 hLen2 hRoOk hCopy hPresOut

/-! ### 7.6 Byte-to-`Poly16` Bridges & Public `kyberEncV5_sample_ok` -/

private theorem pairSlotsBytes_congr {k : Nat} {f g : Nat → BitVec 128 × BitVec 128}
    (h : ∀ i < k, f i = g i) :
    LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs.pairSlotsBytes k f =
      LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs.pairSlotsBytes k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    simp only [LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs.pairSlotsBytes, h 0 (by omega),
      ih (fun i hi => h (i + 1) (by omega))]

private theorem pairSlotsBytes_word128_eq (bs : List (BitVec 8)) (n : Nat) (hLen : 32 * n ≤ bs.length) :
    LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs.pairSlotsBytes n
      (fun c => (word128OfBytesLE bs (32 * c), word128OfBytesLE bs (32 * c + 16))) = bs.take (32 * n) := by
  induction n generalizing bs with
  | zero => simp [LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs.pairSlotsBytes]
  | succ n ih =>
    simp only [LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs.pairSlotsBytes, Nat.mul_zero, Nat.zero_add]
    have hWShift : ∀ off : Nat, off + 48 ≤ bs.length → word128OfBytesLE bs (off + 32) = word128OfBytesLE (bs.drop 32) off := fun off ho => by
      have hE : leBytes128 (word128OfBytesLE bs (off + 32)) = leBytes128 (word128OfBytesLE (bs.drop 32) off) := by
        rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), AtomSep.Pure.leBytes128_word128OfBytesLE (by simp; omega), List.drop_drop, Nat.add_comm]
      simpa [AtomSep.Pure.word128OfBytesLE_leBytes128] using congrArg (fun l => word128OfBytesLE l 0) hE
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      pairSlotsBytes_congr (g := fun c => (word128OfBytesLE (bs.drop 32) (32 * c), word128OfBytesLE (bs.drop 32) (32 * c + 16)))
        (fun i hi => Prod.ext
          (by rw [show 32 * (i + 1) = 32 * i + 32 by omega]; exact hWShift (32 * i) (by omega))
          (by rw [show 32 * (i + 1) + 16 = (32 * i + 16) + 32 by omega]; exact hWShift (32 * i + 16) (by omega))),
      ih (bs.drop 32) (by simp; omega), show 32 * (n + 1) = 32 + 32 * n by omega, List.drop_zero]
    have h32 : bs.take 16 ++ (bs.drop 16).take 16 = bs.take 32 := by
      conv_rhs => rw [← List.take_append_drop 16 (bs.take 32)]; simp [List.take_take, List.drop_take]
    rw [h32]; conv_rhs => rw [← List.take_append_drop 32 (bs.take (32 + 32 * n))]; simp [List.take_take, List.drop_take]

private theorem poly16ToBytes_bytesToPoly16_512 {bs : List (BitVec 8)} (hbs : bs.length = 512) :
    poly16ToBytes (CryptoGames.MLKEM.bytesToPoly16 bs) = bs := by
  unfold poly16ToBytes
  rw [pairSlotsBytes_congr (g := fun c => (word128OfBytesLE bs (32 * c), word128OfBytesLE bs (32 * c + 16))) fun c hc => by
    rw [← LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs.word128_eq_polyVec128 bs ⟨(2 * c) % 32, by omega⟩,
      ← LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs.word128_eq_polyVec128 bs ⟨(2 * c + 1) % 32, by omega⟩]
    simp only [Nat.mod_eq_of_lt (by omega : 2 * c < 32), Nat.mod_eq_of_lt (by omega : 2 * c + 1 < 32),
      show 16 * (2 * c) = 32 * c by omega, show 16 * (2 * c + 1) = 32 * c + 16 by omega],
    pairSlotsBytes_word128_eq bs 16 (by omega)]
  exact List.take_of_length_le (by omega)

/-- Complete ProofLib V5 Phase 2 (`b11..b160 -> b161`) theorem for `neon::kyber_encapsulate`:
    copies `t_hat[3]` to `stack[22608..23120)`, runs the 4×4 `SampleNTT` matrix `A^T` loop
    storing all 16 polynomials in `stack[12880..21072)`, preserves `sretPtr`, `mWords`,
    `ptr29160`, `m`, `H(pk)`, `K_bar`, `coins`, `t_hat[0..2]`, and `tailZero32`, and hands off
    to block `161` with `kyberEncB161Args (ab 0)` and `KyberEncPhase2Stack`. -/
public theorem kyberEncV5_sample_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr pkPtr : BitVec 64} {dqPk : Dfrac}
    {pk rand stack : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hMemset : KyberEncSampleMemsetOk envCtx)
    (hMemcpy : KyberEncSampleMemcpyOk envCtx)
    (hAbAlign : (ab 0).toNat % 16 = 0)
    (hAbNoWrap : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hPkLen : pk.length = 1568)
    (hTerm : Shake128MatrixTerminates ((pk.drop 1536).take 32) 4)
    (hStack11 : KyberEncPhase1Stack (ab 0) sretPtr pk rand stack)
    (hCont : ∀ (stack' : List (BitVec 8)) (aMat16 : Fin 4 → Fin 4 → Poly16),
      KyberEncPhase2Stack (ab 0) sretPtr pk rand aMat16 stack' →
      (ptsTo (ab 0) .full stack' ∗ ptsTo pkPtr dqPk pk ∗ kyberEncSampleRoSep envCtx ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 161 (kyberEncB161Args (ab 0)) regs) :
    (ptsTo (ab 0) .full stack ∗ ptsTo pkPtr dqPk pk ∗ kyberEncSampleRoSep envCtx ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 11 (kyberEncB11Args (ab 0) pkPtr) regs := by
  set rho := (pk.drop 1536).take 32
  have hRhoLen : rho.length = 32 := by simp [rho, hPkLen]
  refine wp_b11_to_b13 hMemcpy hAbAlign hAbNoWrap hPkLen hStack11.len hStack11.ptr29160_eq
    fun stk1 hL1 hRo1 hCopy1 hP1 => ?_
  let F' : SepProp := ptsTo pkPtr dqPk pk ∗ ptsTo (envCtx.symAddr 5) .discarded cst16_off2550Atom.bytes ∗
    ptsTo (envCtx.symAddr 6) .discarded cst16_off2560Atom.bytes ∗ ptsTo (envCtx.symAddr 8) .discarded cst16_off2570Atom.bytes ∗
    ptsTo (envCtx.symAddr 9) .discarded cst16_off2590Atom.bytes ∗ ptsTo (envCtx.symAddr 10) .discarded cst16_off2580Atom.bytes ∗ F
  have hPack2 : ∀ s, (ptsTo (ab 0) .full s ∗ ptsTo pkPtr dqPk pk ∗ kyberEncSampleRoSep envCtx ∗ F) ⊢
      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full s, .init (envCtx.symAddr 7) .discarded keccakRcAtom.bytes] ∗ F') := fun _ => by
    rw [interpBufMem_pair_init]; dsimp only [F', kyberEncSampleRoSep]; sep_perm
  have hUnpack2 : ∀ s, (interpBufMem arm64V4Arch.logic [.init (ab 0) .full s, .init (envCtx.symAddr 7) .discarded keccakRcAtom.bytes] ∗ F') ⊢
      (ptsTo (ab 0) .full s ∗ ptsTo pkPtr dqPk pk ∗ kyberEncSampleRoSep envCtx ∗ F) := fun _ => by
    rw [interpBufMem_pair_init]; dsimp only [F', kyberEncSampleRoSep]; sep_perm
  have hStepB12 : ∀ {r : Nat} {s : List (BitVec 8)}, r < 4 → StackRoOk (ab 0) rho s →
      (r = 3 → (interpBufMem arm64V4Arch.logic [.init (ab 0) .full s, .init (envCtx.symAddr 7) .discarded keccakRcAtom.bytes] ∗ F') ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 161 (kyberEncB161Args (ab 0)) regs) →
      (r < 3 → (interpBufMem arm64V4Arch.logic [.init (ab 0) .full s, .init (envCtx.symAddr 7) .discarded keccakRcAtom.bytes] ∗ F') ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 13 ((b13ArgsK (.var 0)).map (KSymVal.evalVal (mkRowEnv (ab 0) (envCtx.symAddr 7) rho (r + 1)))) regs) →
      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full s, .init (envCtx.symAddr 7) .discarded keccakRcAtom.bytes] ∗ F') ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 12 (b12ArgsK.map (KSymVal.evalVal (mkRowEnv (ab 0) (envCtx.symAddr 7) rho r))) regs :=
    fun {r s} hr hR hD hN =>
      arm64WpPromotedBlock_kept_of_bufReaches kyberEncV5_keptPlan_valid
        (Stop := fun out m' => m' = [.init (ab 0) .full s, .init (envCtx.symAddr 7) .discarded keccakRcAtom.bytes] ∧
          ((r = 3 ∧ out = .jump 161 (kyberEncB161Args (ab 0)) regs) ∨
           (r < 3 ∧ out = .jump 13 ((b13ArgsK (.var 0)).map (KSymVal.evalVal (mkRowEnv (ab 0) (envCtx.symAddr 7) rho (r + 1)))) regs)))
        (bufReaches_b12_step hr hAbAlign hR
          (fun h3 => BufReaches.done _ _ _ _ ⟨rfl, Or.inl ⟨h3, rfl⟩⟩)
          (fun hlt => BufReaches.done _ _ _ _ ⟨rfl, Or.inr ⟨by omega, rfl⟩⟩))
        (fun nb nvs nrs m' hSt => by
          rcases hSt with ⟨rfl, ⟨h3, hJ⟩ | ⟨hlt, hJ⟩⟩ <;> (injection hJ with h1 h2 h3'; subst nb; subst nvs; subst nrs)
          · exact hD h3
          · exact hN hlt)
        (fun _ _ _ hSt => by rcases hSt with ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> cases h)
  -- Inductive 4-row loop (`r = 0, 1, 2, 3`)
  have hRowsLoop : ∀ (rem r : Nat) (s : List (BitVec 8)) (rowH : Fin 4 → Fin 4 → List (BitVec 16)) (rowE : Fin 4 → Nat),
      r + rem = 4 → rem ≥ 1 → StackRoOk (ab 0) rho s →
      (∀ r' : Fin 4, r'.1 < r → ∀ c' : Fin 4,
        RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r'.1 c'.1) (rowE r' + 3))) 256 (rowH r' c') ∧
        (s.drop (12880 + 2048 * r'.1 + 512 * c'.1)).take 512 = (packHalfwordsLE (rowH r' c')).take 512) →
      (∀ s' (rowH' : Fin 4 → Fin 4 → List (BitVec 16)) (rowE' : Fin 4 → Nat),
        s'.length = 32992 →
        (∀ i, ¬ isScratchByte i → (i < 12880 + 2048 * r ∨ 21072 ≤ i) → s'[i]? = s[i]?) →
        (∀ r' c' : Fin 4,
          RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r'.1 c'.1) (rowE' r' + 3))) 256 (rowH' r' c') ∧
          (s'.drop (12880 + 2048 * r'.1 + 512 * c'.1)).take 512 = (packHalfwordsLE (rowH' r' c')).take 512) →
        (interpBufMem arm64V4Arch.logic [.init (ab 0) .full s', .init (envCtx.symAddr 7) .discarded keccakRcAtom.bytes] ∗ F') ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
            post tailPost 161 (kyberEncB161Args (ab 0)) regs) →
      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full s, .init (envCtx.symAddr 7) .discarded keccakRcAtom.bytes] ∗ F') ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 13 ((b13ArgsK (.var 0)).map (KSymVal.evalVal (mkRowEnv (ab 0) (envCtx.symAddr 7) rho r))) regs := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ _ h1; omega
    | succ rem' ih =>
      intro r s rowH rowE hSum _ hRoS hPrev hDone
      refine wp_row_b13_to_b12 hMemset hMemcpy hRhoLen (by omega) hTerm hAbAlign hAbNoWrap hRoS
        fun s1 e1 h0 h1 h2 h3 hL1 hP1 hc0 hc1 hc2 hc3 hM0 hM1 hM2 hM3 => ?_
      let rowH1 : Fin 4 → Fin 4 → List (BitVec 16) := fun r' c' =>
        if r'.1 = r then (match c'.1 with | 0 => h0 | 1 => h1 | 2 => h2 | _ => h3) else rowH r' c'
      let rowE1 : Fin 4 → Nat := fun r' => if r'.1 = r then e1 else rowE r'
      have hInv1 : ∀ r' : Fin 4, r'.1 < r + 1 → ∀ c' : Fin 4,
          RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho r'.1 c'.1) (rowE1 r' + 3))) 256 (rowH1 r' c') ∧
          (s1.drop (12880 + 2048 * r'.1 + 512 * c'.1)).take 512 = (packHalfwordsLE (rowH1 r' c')).take 512 := by
        intro ⟨rv, hrv⟩ hLt ⟨cv, hcv⟩
        dsimp only at hLt
        by_cases hEq : rv = r
        · subst hEq; simp only [rowH1, rowE1, ↓reduceIte]
          have : cv = 0 ∨ cv = 1 ∨ cv = 2 ∨ cv = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl
          · exact ⟨hc0, hM0⟩
          · exact ⟨hc1, hM1⟩
          · exact ⟨hc2, hM2⟩
          · exact ⟨hc3, hM3⟩
        · simp only [rowH1, rowE1, hEq, ↓reduceIte]
          obtain ⟨hCl, hSl⟩ := hPrev ⟨rv, hrv⟩ (by dsimp only; omega) ⟨cv, hcv⟩
          exact ⟨hCl, (list_slice_eq_of_getElem? fun j hj1 hj2 =>
            hP1 j (by unfold isScratchByte; omega) (Or.inl (by omega))).trans hSl⟩
      have hRo1' := stackRoOk_of_pres_outside (by omega) hRoS hL1 hP1
      refine hStepB12 (by omega) hRo1' ?_ ?_
      · intro hr3; exact hDone s1 rowH1 rowE1 hL1 (fun i hi hOut => hP1 i hi (by omega)) (fun r' => hInv1 r' (by omega))
      · intro hrLt
        cases rem' with
        | zero => omega
        | succ rem'' =>
          exact ih (r + 1) s1 rowH1 rowE1 (by omega) (by omega) hRo1' hInv1
            fun s' rowH' rowE' hL' hP' hAll' =>
              hDone s' rowH' rowE' hL' (fun i hi hOut => (hP' i hi (by omega)).trans (hP1 i hi (by omega))) hAll'
  refine Entails.trans (hPack2 stk1) ?_
  refine hRowsLoop 4 0 stk1 (fun _ _ => []) (fun _ => 0) rfl (by decide) hRo1 (fun _ h => by omega)
    fun stkR3 rowH rowE hLR3 hPresRows hAll => ?_
  refine Entails.trans (hUnpack2 stkR3) ?_
  let aMat16 : Fin 4 → Fin 4 → Poly16 := fun r c => CryptoGames.MLKEM.bytesToPoly16 ((packHalfwordsLE (rowH r c)).take 512)
  have hPresAll : ∀ i, ¬ isScratchByte i → (i < 144 ∨ 352 ≤ i) → (i < 12880 ∨ 21072 ≤ i) →
      (i < 22608 ∨ 23120 ≤ i) → stkR3[i]? = stack[i]? := fun i h1 h2 h3 h4 =>
    (hPresRows i h1 (by simpa using h3)).trans (hP1 i h2 h4)
  have hSlPres : ∀ off len,
      (∀ j, off ≤ j → j < off + len → ¬ isScratchByte j ∧ (j < 144 ∨ 352 ≤ j) ∧ (j < 12880 ∨ 21072 ≤ j) ∧ (j < 22608 ∨ 23120 ≤ j)) →
      (stkR3.drop off).take len = (stack.drop off).take len := fun off len h =>
    list_slice_eq_of_getElem? fun j hj1 hj2 => by obtain ⟨a, b, c, d⟩ := h j hj1 hj2; exact hPresAll j a b c d
  refine hCont stkR3 aMat16 ⟨hLR3,
    (hSlPres 8 8 fun j h1 h2 => by unfold isScratchByte; omega).trans hStack11.sretPtr_eq,
    fun p hp => by
      have hBnd : p.1 + 4 ≤ 144 := decide_eq_true_eq.mp (List.all_eq_true.mp (by decide : kyberEncMWordOffs.all (fun p => decide (p.1 + 4 ≤ 144)) = true) p hp)
      exact (hSlPres p.1 4 fun j h1 h2 => by unfold isScratchByte; omega).trans (hStack11.mWords_eq p hp),
    (list_slice_eq_of_getElem? fun j h1 h2 => hPresRows j (by unfold isScratchByte; omega) (Or.inl (by omega))).trans (hRo1.2.2 (232, .ptrVal 0 29160) (by decide)),
    (hSlPres 2480 32 fun j h1 h2 => by unfold isScratchByte; omega).trans hStack11.m_eq,
    (hSlPres 2512 32 fun j h1 h2 => by unfold isScratchByte; omega).trans hStack11.hPk_copy_eq,
    (hSlPres 2544 32 fun j h1 h2 => by unfold isScratchByte; omega).trans hStack11.kBar_eq,
    (hSlPres 2576 32 fun j h1 h2 => by unfold isScratchByte; omega).trans hStack11.coins_eq,
    fun r c => by
      obtain ⟨hCl, hSl⟩ := hAll r c
      rw [poly16ToBytes_bytesToPoly16_512 (by simp [packHalfwordsLE_length, hCl.1.1])]
      exact hSl,
    fun r c => let hP := sampleMatrixPoly_of_clamped256 hRhoLen r.isLt c.isLt (hAll r c).1; ⟨hP.2.2.1, hP.2.2.2⟩,
    (hSlPres 21072 512 fun j h1 h2 => by unfold isScratchByte; omega).trans hStack11.tHat0_eq,
    (hSlPres 21584 512 fun j h1 h2 => by unfold isScratchByte; omega).trans hStack11.tHat1_eq,
    (hSlPres 22096 512 fun j h1 h2 => by unfold isScratchByte; omega).trans hStack11.tHat2_eq,
    ((list_slice_eq_of_getElem? fun j h1 h2 => hPresRows j (by unfold isScratchByte; omega) (Or.inr (by omega))).trans hCopy1).trans hStack11.tHat3_buf_eq,
    (hSlPres 23120 32 fun j h1 h2 => by unfold isScratchByte; omega).trans hStack11.tailZero32_eq,
    (hSlPres 32944 32 fun j h1 h2 => by unfold isScratchByte; omega).trans hStack11.hPk_eq⟩

end LibsignalBinary.Proofs.Crypto.MlKem.KyberEncV5Sample
