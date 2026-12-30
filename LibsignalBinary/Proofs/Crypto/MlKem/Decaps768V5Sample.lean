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
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec -- proof-setup: allow-public-import

import ProofLib.Arm64.Sep.Tactics
import ProofLib.Core.FastExec
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesExt
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5RejKeccak
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute

/-!
# Wave 4C Phase 5 (`b85..b223 -> b224`) of `decapsulate_compressed_key` (ProofLib V5)

Proves the `t2` copy + 3×3 `SampleNTT` matrix `A^T` sampling phase of
`mlkem768::incremental::decapsulate_compressed_key`
(`GeneratedLean.VDec.MlKemV5Decaps768Decomp.mlkemV5Decaps768_l1`) under `keptAllocaPlan 25792`:
1. `b85`: copies `t2` (`[5808..6320) -> [13008..13520)`), reads `rho = dk[2304..2336)` via
   `dkPtr` stored at `stack[2080..2088)`, broadcasts `rho`'s 64-bit lanes and loads rodata
   constants (`sym 21..23`) into local stack slots.
2. `b89..b223` + `b86..b88` (3-row outer loop, `r = 0, 1, 2`):
   - `b89`: zeroes `sampled[0..2]` (`[19296..19320)`) and calls `memset` (`sym 1`) to zero
     the 3 × 544 B rejection scratch `[5808..7440)`.
   - `b90..b118`: 6 inlined 24-round NEON Keccak-f1600 permutations (initial 3-block SHAKE-128
     squeeze for columns 0, 1, 2).
   - `b119..b163`: unpacks the initial 3 × 504 B stream buffers and runs rejection sampling.
   - `b164..b223`: while any column has `< 256` accepted coefficients, squeezes 168 more bytes
     via 2 inlined 24-round NEON Keccak-f1600 permutations (`b170..b173`, `b176..b179`) and
     continues rejection sampling (`b182..b220`).
   - `b86..b88`: packs the 3 × 512 B sampled polynomials for row `r` into
     `[13520 + 1536 * r .. 13520 + 1536 * (r + 1))` (`ptr240 = ab 0 + 13520`).
3. Exits to `b224` with `[.int .w64 zetasPtr, .int .w64 (ab 0 + 25856#64)]`, holding `t_hat[0..2]`
   at `[11984..13520)` and `A^T[0..2]` (`9 × 512` B) at `[13520..18128)` (with `[18128..18160)`
   untouched for `Decaps768V5ReencNoise`'s `b224` copy `[11984..18160) -> [5808..11984)`), and
   preserving every stack byte outside `sampleWritten`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

open scoped ProofLib.Core.FastExec

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768V5Sample

open Arm64.Process (ProcessOutcome)
open AsmCore (leBytes16 leBytes64 leBytes128 word64OfBytesLE)
open AtomSep (Dfrac Entails SepProp emp ptsTo)
open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open CryptoGames.SHA3 (KeccakState keccakF1600 keccakF1600Round keccakRoundConstants)
open CryptoGames.MLKEM
  (Poly Poly16 Shake128MatrixTerminates bytesToPoly16 mlkemQ sampleMatrixWith sampleNtt)
open GeneratedLean.VDec.MlKemV5Decaps768Decomp (mlkemV5Decaps768_l1)
open LibsignalBinary.Generated.Crypto
  (libcrux_ml_kem_cst16_off430Atom libcrux_ml_kem_cst16_off440Atom libcrux_ml_kem_cst16_off450Atom)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim
  (SymVal SymBuf SymBufsMatch keptAllocaPlan stepMlKemOpsFast runBrChain
   bufReaches_br_of_stepMlKemOpsFast bufReaches_condBr_of_stepMlKemOpsFast
   bufReaches_runBrChain bufReaches_keptAllocaPlan
   evalMlKemRaw evalMlKemRaw_sound stepMlKemPure symEnvGet extractVals
   lookupNat disjointRange isDfracFull strictList strictHead
   evalPromotedOps_append_bind)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (memcpyFullV4Spec)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane lane64_dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs
  (poly16ToBytes poly16ToBytes_length)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (dup2x64 lane64_dup2x64)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane64 pack2x64)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4
  (rotl64_2d lane64_rotl64_2d simdUsra2d_simdShl2d_eq_rotl64_2d
   simdUsra2d_simdAdd2d_self_eq_rotl64_2d_1)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs
  (keccakRoundFrom keccakRoundFrom_zero keccakRoundFrom_24 keccakRoundFrom_step
   keccakRcAtom_slice_eq_leBytes64 keccakF1600Round_getD_0 keccakF1600Round_getD_1
   keccakF1600Round_getD_2 keccakF1600Round_getD_3 keccakF1600Round_getD_4
   keccakF1600Round_getD_5 keccakF1600Round_getD_6 keccakF1600Round_getD_7
   keccakF1600Round_getD_8 keccakF1600Round_getD_9 keccakF1600Round_getD_10
   keccakF1600Round_getD_11 keccakF1600Round_getD_12 keccakF1600Round_getD_13
   keccakF1600Round_getD_14 keccakF1600Round_getD_15 keccakF1600Round_getD_16
   keccakF1600Round_getD_17 keccakF1600Round_getD_18 keccakF1600Round_getD_19
   keccakF1600Round_getD_20 keccakF1600Round_getD_21 keccakF1600Round_getD_22
   keccakF1600Round_getD_23 keccakF1600Round_getD_24)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase
  (ext_lane64_all lane64_dualLane_sel selKeccak_round bv64_rot0)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec
  (RejSlotRawInv RejSlotClampedInv clampSampled packHalfwordsLE
   rej12D1 rej12D2 rej12D1W32 rej12D2W32 rej12D1W32_truncate16 rej12D2W32_truncate16
   rej12D1W32_ult_3329 rej12D2W32_ult_3329 parseRej12Triple parseRej12Chunk24
   rejWriteCandidates rejChunkStepPure rejChunksFoldPure rejSlotClampedInv_init)

open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute
  (KParamDesc KExitDesc evalLoopParams evalLoopExitArgs)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine
  (bv64_align16_or ExtVal ExtBuf ExtCfg ExtEnvMatches ExtBufsMatch
   extEnvAllExact extEnvMatches_map_eval extEnvMatches_eq_map_eval
   extBufsMatch_nil extBufsMatch_cons extBufsMatch_cons_elim extBufsMatch_nil_elim
   lookupSlot allDisjoint symMapOfBase allocaMapOfBase symMapOfBase_sound allocaMapOfBase_sound
   stepExtOpsFast stepExtBr stepExtCondBr runExtBrChain
   bufReaches_br_of_stepExtOpsFast bufReaches_condBr_of_stepExtOpsFast
   bufReaches_runExtBrChain_rel arm64WpFuncM_of_stepExtOpsFast
   arm64WpFuncM_call_memcpy_stack arm64WpFuncM_call_memset_stack
   arm64WpPromotedBlock_kept_enter
   updateBytes_length updateBytes_slice_eq updateBytes_slice_disjoint
   updateBytes_getElem?_outside list_slice_eq_of_getElem? slice_of_slice disjointRange_iff
   WriteEntry wlogValid wlogDisjoint lookupWlog applyWritesRev
   applyWritesRev_length applyWritesRev_disjoint applyWritesRev_getElem?_outside
   stepLogOpsFast extValIsExact)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5RejKeccak
  (KeccakLoopCfg checkKeccak24Flat bufReaches_keccak24_of_check
   RVal RejNode buildRejNodesAuto checkRejNodes bufReaches_rejNodes_flat_of_check
   rejWritePend rejCandsFrom_0_eq_parseRej12Chunk24)

/-! ## Section 1: Public Interface -/

public section

/-- V5 `memset` specification overwriting initialized `dstBs` (`sym 1`, `ccId 1`). -/
@[expose] def decaps768SampleMemsetFullV4Spec (ccId : CallConvId) (dstBs : List (BitVec 8)) :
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

/-- External callee assumptions needed by Phase 5 (`b85..b223`):
    `sym 0` = `memcpy` (`ccId 1`) and `sym 1` = `memset` (`ccId 1`). -/
structure Decaps768SampleCallsOk (envCtx : Arm64EnvCtx) : Prop where
  memcpy_ok : ∀ dstBs srcBs : List (BitVec 8),
    envCtx.calls 0 1 (memcpyFullV4Spec 1 .full dstBs srcBs)
  memset_ok : ∀ dstBs : List (BitVec 8),
    envCtx.calls 1 1 (decaps768SampleMemsetFullV4Spec 1 dstBs)

/-- Read-only `.rodata` separation context needed by Phase 5 (`sym 20..23`). -/
@[expose] def decaps768SampleRodataSep (envCtx : Arm64EnvCtx) : SepProp :=
  ptsTo (envCtx.symAddr 20) .discarded keccakRcAtom.bytes ∗
  ptsTo (envCtx.symAddr 21) .discarded libcrux_ml_kem_cst16_off430Atom.bytes ∗
  ptsTo (envCtx.symAddr 22) .discarded libcrux_ml_kem_cst16_off450Atom.bytes ∗
  ptsTo (envCtx.symAddr 23) .discarded libcrux_ml_kem_cst16_off440Atom.bytes

/-- Exact 4 entry arguments `[x22, x25, x28, x29]` at block `85`. -/
@[expose] def decaps768B85Args (ab0 zetasPtr : BitVec 64) : List Val :=
  [ .int .w64 zetasPtr,
    .int .w64 (ab0 + 21096#64),
    .int .w64 (ab0 + 20832#64),
    .int .w64 (ab0 + 25856#64) ]

/-- Exact 2 exit arguments `[x22, x29]` passed from `b88` into block `224`. -/
@[expose] def decaps768B224Args (ab0 zetasPtr : BitVec 64) : List Val :=
  [ .int .w64 zetasPtr,
    .int .w64 (ab0 + 25856#64) ]

/-- Complete set of stack byte offsets within `alloca 0` (`[0, 25792)`) modified by `b85..b223`.
    Every index outside `sampleWritten` is preserved byte-for-byte from `b85` to `b224`
    (including `8..136` `m'`, `136` `sretPtr`, `144..176` SIMD constants, `240..256` saved pointers,
    `576..608` `ReencNoise` SIMD constants, `2384..5808` `ct`/`kGood`/`coins`/`z||ct`,
    `11984..13008` `t0`/`t1`, `18128..18160` zero tail, and `25744..25776` `kRej`). -/
@[expose] def sampleWritten (idx : Nat) : Prop :=
  (184 ≤ idx ∧ idx < 224) ∨
  (232 ≤ idx ∧ idx < 240) ∨
  (256 ≤ idx ∧ idx < 576) ∨
  (608 ≤ idx ∧ idx < 2384) ∨
  (5808 ≤ idx ∧ idx < 7440) ∨
  (13008 ≤ idx ∧ idx < 18128) ∨
  (19296 ≤ idx ∧ idx < 19320) ∨
  (20832 ≤ idx ∧ idx < 21336) ∨
  (22528 ≤ idx ∧ idx < 24040)

/-- Complete post-state invariant on `alloca 0` (`25792` B at `ab 0`) upon entering block `224`.
    Note that `[11984..13520)` holds `t_hat[0..2]` (`t0 ++ t1 ++ t2`) and `[13520..18128)` holds
    the 3×3 matrix `A^T` (`9 × 512` B), with `[18128..18160)` untouched; `Decaps768V5ReencNoise`
    (`b224`) subsequently copies `[11984..18160)` (`6176` B) down to `[5808..11984)` so
    `t_hat` lands at `[5808..7344)` and `A^T` lands at `[7344..11952)`. -/
structure Decaps768SampleStack
    (rho t2Bytes stackIn stackOut : List (BitVec 8))
    (aMat : Fin 3 → Fin 3 → Poly16) : Prop where
  len : stackOut.length = 25792
  t2_eq : (stackOut.drop 13008).take 512 = t2Bytes
  aMat_eq : ∀ (r c : Fin 3),
    (stackOut.drop (13520 + 1536 * r.val + 512 * c.val)).take 512 = poly16ToBytes (aMat r c)
  aMat_size : ∀ (r c : Fin 3), (aMat r c).size = 256
  aMat_bound : ∀ (r c : Fin 3), PolyBounded16 4095 (aMat r c)
  aMat_repr : ∀ (r c : Fin 3),
    PolyRepresents (aMat r c)
      (((sampleMatrixWith sampleNtt 3 rho false).getD r.val #[]).getD c.val CryptoGames.MLKEM.zeroPoly)
  preserved : ∀ idx < 25792, ¬ sampleWritten idx → stackOut[idx]? = stackIn[idx]?

/-- O(1) validity of `keptAllocaPlan 25792` for `mlkemV5Decaps768_l1`. -/
theorem decaps768V5_sample_keptPlan_valid :
    checkMem2Reg mlkemV5Decaps768_l1 (keptAllocaPlan 25792) = true := by
  decide +kernel

end

/-! ## Section 2: Shared Engine Bridges (`MlKemV5RejKeccak` & `MlKemV5SymEngine`) -/

private theorem bv64_align16_or11 {a : BitVec 64} (hAlign : a.toNat % 16 = 0)
    (off : Nat) (hOff : off % 16 = 0) :
    (a + BitVec.ofNat 64 off) ||| 11#64 = a + BitVec.ofNat 64 (off + 11) :=
  bv64_align16_or hAlign hOff (by decide)

private theorem bufCell_read_w128_eq {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off : Nat} {v : BitVec 128}
    (hLen : bs.length ≤ 2 ^ 64) (hOff : off + 16 ≤ bs.length)
    (hSlice : (bs.drop off).take 16 = leBytes128 v) :
    (BufCell.init base dq bs).read (base + BitVec.ofNat 64 off) .w128 = some (.v128 v) := by
  have hDiff : ((base + BitVec.ofNat 64 off) - base).toNat = off := by
    have h1 : (base + BitVec.ofNat 64 off) - base = BitVec.ofNat 64 off := by bv_omega
    rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [BufCell.read, MemW.bytes, hDiff, hLen, hOff, and_self, ↓reduceIte, hSlice]
  exact congrArg some (Val.decodeLE_encodeLE .w128 (v := .v128 v) rfl)

private theorem bufCell_read_w64_eq {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off : Nat} {v : BitVec 64}
    (hLen : bs.length ≤ 2 ^ 64) (hOff : off + 8 ≤ bs.length)
    (hSlice : (bs.drop off).take 8 = leBytes64 v) :
    (BufCell.init base dq bs).read (base + BitVec.ofNat 64 off) .w64 = some (.int .w64 v) := by
  have hDiff : ((base + BitVec.ofNat 64 off) - base).toNat = off := by
    have h1 : (base + BitVec.ofNat 64 off) - base = BitVec.ofNat 64 off := by bv_omega
    rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [BufCell.read, MemW.bytes, hDiff, hLen, hOff, and_self, ↓reduceIte, hSlice]
  exact congrArg some (Val.decodeLE_encodeLE .w64 (v := .int .w64 v) rfl)

private theorem bufCell_write_w128_eq {base : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    (v : BitVec 128) (hLen : bs.length ≤ 2 ^ 64) (hOff : off + 16 ≤ bs.length) :
    (BufCell.init base .full bs).write (base + BitVec.ofNat 64 off) .w128 (.v128 v) =
      some [.init base .full (bs.take off ++ leBytes128 v ++ bs.drop (off + 16))] := by
  have hDiff : ((base + BitVec.ofNat 64 off) - base).toNat = off := by
    have h1 : (base + BitVec.ofNat 64 off) - base = BitVec.ofNat 64 off := by bv_omega
    rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [BufCell.write, MemW.bytes, hDiff, hLen, hOff, and_self, ↓reduceIte,
    Val.encodeLE, updateBytes, AtomSep.Pure.leBytes128_length]

private theorem promoteBlock_empty_ops (b : BlockId) (blk : V4Block) :
    (promoteBlock Mem2RegPlan.empty b blk).ops = blk.ops.map .orig :=
  promoteBlock_ops_empty Mem2RegPlan.empty b blk rfl rfl

/-! ## Section 3: All 8 Keccak-f1600 Loops via `MlKemV5RejKeccak` -/

private inductive KParamSpec where
  | rnd
  | rcPtr
  | sc (idx : Nat)
  | lane (j : Nat)
  deriving DecidableEq

private def KParamSpec.toKParamDesc : KParamSpec → KParamDesc
  | .rnd => .rcOff
  | .rcPtr => .rcBase
  | .sc idx => .pass idx
  | .lane j => .lane j

private def KParamSpec.toKExitDesc : KParamSpec → KExitDesc
  | .rnd => .pass 19
  | .rcPtr => .rcBase
  | .sc idx => .pass idx
  | .lane j => .lane j

private def KParamSpec.evalVal (rcBase : BitVec 64) (r : Nat) (scVals : Nat → Val)
    (s0 s1 : KeccakState) : KParamSpec → Val
  | .rnd => .int .w64 (BitVec.ofNat 64 (8 * r))
  | .rcPtr => .int .w64 rcBase
  | .sc idx => scVals idx
  | .lane j => .v128 (dualLane s0 s1 j)

private def KParamSpec.validLane : KParamSpec → Bool
  | .lane j => j < 25
  | _ => true

private structure KeccakLoopSpec where
  b0 : BlockId
  b1 : BlockId
  b2 : BlockId
  b3 : BlockId
  bExit : BlockId
  inParams : List KParamSpec
  exParams : List KParamSpec
  inSpills : List (Nat × Nat)
  exSpills : List (Nat × Nat)
  writtenOffs : List Nat

private def KeccakLoopSpec.toCfg (spec : KeccakLoopSpec) : KeccakLoopCfg :=
  KeccakLoopCfg.ofSpills
    (spec.inParams.map KParamSpec.toKParamDesc)
    (spec.inSpills.map Prod.swap)
    (spec.exSpills.map Prod.swap)
    spec.writtenOffs
    (spec.exParams.map KParamSpec.toKExitDesc)

private def noDupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && noDupNat xs

private def checkKeccakLoopSpec (fn : V4Fn) (spec : KeccakLoopSpec) : Bool :=
  spec.inParams.all KParamSpec.validLane &&
  spec.exParams.all KParamSpec.validLane &&
  spec.inParams.all (fun | .sc k => k < 20 | _ => true) &&
  spec.exParams.all (fun | .sc k => k < 20 | .rnd => false | _ => true) &&
  spec.inSpills.all (fun p => p.1 < 25 && p.2 + 16 ≤ 25792 && spec.writtenOffs.contains p.2) &&
  spec.exSpills.all (fun p => p.1 < 25 && p.2 + 16 ≤ 25792 && spec.writtenOffs.contains p.2) &&
  noDupNat (spec.inSpills.map Prod.snd) &&
  noDupNat (spec.exSpills.map Prod.snd) &&
  spec.toCfg.slots.map Prod.fst == spec.writtenOffs &&
  checkKeccak24Flat fn spec.b0 spec.bExit 25792 spec.toCfg

private theorem evalLoopParams_of_kParamSpec (ab0 rcBase : BitVec 64)
    (scVals : Nat → Val) (s0 s1 : KeccakState) :
    ∀ ps : List KParamSpec, ps.all (fun | .sc k => k < 20 | _ => true) = true →
      evalLoopParams ab0 s0 s1 rcBase 0#64 ((List.range 20).map scVals)
        (ps.map KParamSpec.toKParamDesc) =
      ps.map (fun p => p.evalVal rcBase 0 scVals s0 s1)
  | [], _ => rfl
  | p :: ps, hAll => by
      simp only [List.all_cons, Bool.and_eq_true] at hAll
      rw [List.map_cons, List.map_cons]
      have hTail := evalLoopParams_of_kParamSpec ab0 rcBase scVals s0 s1 ps hAll.2
      cases p with
      | rnd => simp only [KParamSpec.toKParamDesc, evalLoopParams, KParamSpec.evalVal, hTail]
      | rcPtr => simp only [KParamSpec.toKParamDesc, evalLoopParams, KParamSpec.evalVal, hTail]
      | lane j => simp only [KParamSpec.toKParamDesc, evalLoopParams, KParamSpec.evalVal, hTail]
      | sc k =>
          have hk : k < 20 := by simpa using hAll.1
          simp only [KParamSpec.toKParamDesc, evalLoopParams, KParamSpec.evalVal, hTail,
            List.getD, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some]

private theorem evalLoopExitArgs_of_kParamSpec (ab0 rcBase : BitVec 64)
    (scVals : Nat → Val) (s0 s1 : KeccakState) :
    ∀ ps : List KParamSpec, ps.all (fun | .sc k => k < 20 | .rnd => false | _ => true) = true →
      evalLoopExitArgs ab0 s0 s1 rcBase ((List.range 20).map scVals)
        (ps.map KParamSpec.toKExitDesc) =
      ps.map (fun p => p.evalVal rcBase 24 scVals s0 s1)
  | [], _ => rfl
  | p :: ps, hAll => by
      simp only [List.all_cons, Bool.and_eq_true] at hAll
      rw [List.map_cons, List.map_cons]
      have hTail := evalLoopExitArgs_of_kParamSpec ab0 rcBase scVals s0 s1 ps hAll.2
      cases p with
      | rnd => simp at hAll
      | rcPtr => simp only [KParamSpec.toKExitDesc, evalLoopExitArgs, KParamSpec.evalVal, hTail]
      | lane j => simp only [KParamSpec.toKExitDesc, evalLoopExitArgs, KParamSpec.evalVal, hTail]
      | sc k =>
          have hk : k < 20 := by simpa using hAll.1
          simp only [KParamSpec.toKExitDesc, evalLoopExitArgs, KParamSpec.evalVal, hTail,
            List.getD, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some]

private theorem list_find?_eq_some_of_mem_nodup {l : List (Nat × Nat)} {a b : Nat}
    (hNd : noDupNat (l.map Prod.fst) = true) (hMem : (a, b) ∈ l) :
    l.find? (fun p => p.1 == a) = some (a, b) := by
  induction l with
  | nil => cases hMem
  | cons hd tl ih =>
      rcases hd with ⟨x, y⟩
      simp only [List.map_cons, noDupNat, Bool.and_eq_true, Bool.not_eq_true'] at hNd
      simp only [List.find?_cons]
      rcases List.mem_cons.mp hMem with hEq | hInTl
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; simp
      · have hNe : x ≠ a := by
          intro h; subst h
          have hC : (tl.map Prod.fst).contains x = true :=
            List.contains_iff_mem.mpr (List.mem_map.mpr ⟨(x, b), hInTl, rfl⟩)
          rw [hNd.1] at hC; cases hC
        simp only [beq_eq_false_iff_ne.mpr hNe]
        exact ih hNd.2 hInTl

private theorem bufReaches_keccak24_of_spec {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls rcBase : BitVec 64} {rs : RegEnv}
    {Stop : StepOutcome → BufMem → Prop}
    (spec : KeccakLoopSpec) (hSpec : checkKeccakLoopSpec mlkemV5Decaps768_l1 spec = true)
    (scVals : Nat → Val) (s0 s1 : KeccakState)
    {stackOrig : List (BitVec 8)} (hLen : stackOrig.length = 25792)
    (hSpills : ∀ p ∈ spec.inSpills,
      (stackOrig.drop p.2).take 16 = leBytes128 (dualLane s0 s1 p.1))
    (hCont : ∀ stackOut,
      stackOut.length = 25792 →
      (∀ i, i < 25792 →
        (∀ off ∈ spec.writtenOffs, ¬(off ≤ i ∧ i < off + 16)) →
        stackOut[i]? = stackOrig[i]?) →
      (∀ p ∈ spec.exSpills,
        (stackOut.drop p.2).take 16 = leBytes128 (dualLane (keccakF1600 s0) (keccakF1600 s1) p.1)) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        spec.bExit (spec.exParams.map (fun p => p.evalVal rcBase 24 scVals (keccakF1600 s0) (keccakF1600 s1)))
        rs [.init (ab 0) .full stackOut, .init rcBase .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      spec.b0 (spec.inParams.map (fun p => p.evalVal rcBase 0 scVals s0 s1))
      rs [.init (ab 0) .full stackOrig, .init rcBase .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  unfold checkKeccakLoopSpec at hSpec
  simp only [Bool.and_eq_true, beq_iff_eq] at hSpec
  rcases hSpec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hInSc⟩, hExSc⟩, hInSpAll⟩, hExSpAll⟩, hInNd⟩, hExNd⟩, hSlotsW⟩, hFlat⟩
  rw [← evalLoopParams_of_kParamSpec (ab 0) rcBase scVals s0 s1 spec.inParams hInSc]
  refine bufReaches_keccak24_of_check spec.toCfg hFlat (stkIdx := 0) (rcIdx := 1)
    (by decide) (by decide) hLen ?_ rfl rfl ?_
  · intro p hp k hk
    simp only [KeccakLoopCfg.inSlots, KeccakLoopSpec.toCfg, KeccakLoopCfg.ofSpills,
      List.mem_map] at hp
    rcases hp with ⟨⟨o, inL, outL⟩, ⟨o', ho', hEq⟩, rfl⟩
    cases hEq
    dsimp only at hk
    rw [Option.map_eq_some_iff] at hk
    rcases hk with ⟨⟨o1, l1⟩, hFind, rfl⟩
    have hMemSwap : (o1, l1) ∈ spec.inSpills.map Prod.swap := List.mem_of_find?_eq_some hFind
    have hCond := List.find?_some hFind
    simp only [beq_iff_eq] at hCond; subst hCond
    rw [List.mem_map] at hMemSwap
    rcases hMemSwap with ⟨⟨l2, o2⟩, hMemIn, hSw⟩
    simp only [Prod.swap, Prod.mk.injEq] at hSw; rcases hSw with ⟨rfl, rfl⟩
    have hBnd := List.all_eq_true.mp hInSpAll (l2, o2) hMemIn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hBnd
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o2 < 2 ^ 64)] using hSpills (l2, o2) hMemIn
  · intro stackOut hOutLen hOutSlots hOutPres
    simp only [KeccakLoopSpec.toCfg, KeccakLoopCfg.ofSpills]
    rw [evalLoopExitArgs_of_kParamSpec (ab 0) rcBase scVals (keccakF1600 s0) (keccakF1600 s1) spec.exParams hExSc]
    refine hCont stackOut hOutLen ?_ ?_
    · intro i hi hNotIn
      refine hOutPres i (fun o ho => ?_)
      rw [hSlotsW] at ho
      have h := hNotIn o ho; omega
    · intro p hp
      have hBnd := List.all_eq_true.mp hExSpAll p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hBnd
      have hInAll : p.2 ∈ (spec.writtenOffs ++ (spec.inSpills.map Prod.swap).map Prod.fst ++
          (spec.exSpills.map Prod.swap).map Prod.fst).eraseDups := by
        rw [List.mem_eraseDups]; exact List.mem_append_left _ (List.mem_append_left _ hBnd.2)
      have hExNdSwap : noDupNat ((spec.exSpills.map Prod.swap).map Prod.fst) = true := by
        simpa [List.map_map, Function.comp_def, Prod.swap] using hExNd
      have hFind : (spec.exSpills.map Prod.swap).find? (fun q => q.1 == p.2) = some (p.2, p.1) :=
        list_find?_eq_some_of_mem_nodup hExNdSwap (List.mem_map.mpr ⟨p, hp, rfl⟩)
      have hMemOut : (BitVec.ofNat 64 p.2, some p.1) ∈ spec.toCfg.outSlots := by
        simp only [KeccakLoopCfg.outSlots, KeccakLoopSpec.toCfg, KeccakLoopCfg.ofSpills, List.mem_map]
        exact ⟨(p.2, (spec.inSpills.map Prod.swap).find? (fun q => q.1 == p.2) |>.map Prod.snd, some p.1),
          ⟨p.2, hInAll, by simp [hFind]⟩, rfl⟩
      have hRes := hOutSlots (BitVec.ofNat 64 p.2, some p.1) hMemOut p.1 rfl
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p.2 < 2 ^ 64)] using hRes

private def keccakSpec_b90 : KeccakLoopSpec := {
  b0 := 90, b1 := 91, b2 := 92, b3 := 93, bExit := 94,
  inParams := [.rnd, .sc 1, .sc 2, .sc 3, .sc 4, .sc 5, .sc 6, .lane 0, .sc 8, .sc 9, .sc 10, .lane 18, .lane 13, .lane 10, .lane 22, .sc 15, .rcPtr, .lane 17, .lane 19, .lane 3, .lane 14, .lane 23, .lane 24, .lane 12, .lane 6, .lane 11, .lane 16, .lane 1, .lane 2, .lane 5, .lane 21, .lane 20, .lane 15, .lane 8],
  exParams := [.sc 1, .sc 2, .sc 3, .sc 4, .sc 5, .sc 6, .lane 0, .sc 8, .sc 9, .sc 10, .lane 18, .lane 13, .lane 10, .lane 22, .sc 15, .rcPtr, .lane 17, .lane 19, .lane 3, .lane 14, .lane 23, .lane 24, .lane 12, .lane 6, .lane 11, .lane 16, .lane 1, .lane 2, .lane 5, .lane 21, .lane 20, .lane 15, .lane 8],
  inSpills := [(4, 2336), (7, 1824), (9, 1984)],
  exSpills := [(4, 2336), (7, 1824), (9, 1984)],
  writtenOffs := [1760, 1776, 1824, 1840, 1984, 2304, 2320, 2336, 2352, 2368] }

private def keccakSpec_b95 : KeccakLoopSpec := {
  b0 := 95, b1 := 96, b2 := 97, b3 := 98, bExit := 99,
  inParams := [.rnd, .sc 1, .sc 2, .sc 3, .sc 4, .sc 5, .sc 6, .sc 7, .sc 8, .sc 9, .lane 9, .lane 8, .lane 12, .lane 16, .lane 15, .sc 15, .lane 6, .rcPtr, .lane 19, .lane 0, .lane 3, .lane 7, .lane 10, .lane 23, .lane 5, .lane 1, .lane 11, .lane 21, .lane 2, .lane 18, .lane 24, .lane 20, .lane 17, .lane 13, .lane 22, .lane 14],
  exParams := [.sc 1, .sc 2, .sc 3, .sc 4, .sc 5, .sc 6, .sc 7, .sc 8, .sc 9, .lane 9, .lane 8, .lane 12, .lane 16, .lane 15, .sc 15, .lane 6, .rcPtr, .lane 19, .lane 0, .lane 3, .lane 7, .lane 10, .lane 23, .lane 11, .lane 21, .lane 18, .lane 24, .lane 20, .lane 17, .lane 13, .lane 22, .lane 14],
  inSpills := [(4, 2352)],
  exSpills := [(1, 1568), (2, 1584), (4, 2352), (5, 1552)],
  writtenOffs := [1552, 1568, 1584, 1680, 1696, 1712, 1728, 1744, 2288, 2352, 2368] }

private def keccakSpec_b100 : KeccakLoopSpec := {
  b0 := 100, b1 := 101, b2 := 102, b3 := 103, bExit := 104,
  inParams := [.rnd, .sc 1, .sc 2, .sc 3, .sc 4, .sc 5, .sc 6, .lane 6, .lane 1, .sc 9, .sc 10, .sc 11, .lane 9, .lane 10, .lane 11, .lane 14, .lane 22, .lane 24, .sc 18, .lane 2, .rcPtr, .lane 19, .lane 8, .lane 18, .lane 23, .lane 5, .lane 21, .lane 13, .lane 17, .lane 0, .lane 16, .lane 12, .lane 15, .lane 20],
  exParams := [.sc 1, .sc 2, .sc 3, .sc 4, .sc 5, .sc 6, .lane 6, .lane 1, .sc 9, .sc 10, .sc 11, .lane 9, .lane 10, .lane 11, .lane 14, .lane 22, .lane 24, .sc 18, .lane 2, .rcPtr, .lane 19, .lane 8, .lane 18, .lane 23, .lane 5, .lane 21, .lane 13, .lane 17, .lane 0, .lane 16, .lane 12, .lane 15, .lane 20],
  inSpills := [(3, 1808), (4, 2000), (7, 1792)],
  exSpills := [(1, 1536), (3, 1808), (4, 2000), (7, 1792)],
  writtenOffs := [1536, 1616, 1632, 1648, 1664, 1792, 1808, 2000, 2304, 2320, 2368] }

private def keccakSpec_b105 : KeccakLoopSpec := {
  b0 := 105, b1 := 106, b2 := 107, b3 := 108, bExit := 109,
  inParams := [.rnd, .sc 1, .sc 2, .sc 3, .sc 4, .sc 5, .sc 6, .sc 7, .sc 8, .sc 9, .lane 11, .lane 15, .lane 22, .lane 24, .sc 14, .rcPtr, .lane 19, .lane 6, .lane 8, .lane 23, .lane 4, .lane 5, .lane 9, .lane 21, .lane 14, .lane 18, .lane 20, .lane 17, .lane 3, .lane 0, .lane 16, .lane 12, .lane 13, .lane 10],
  exParams := [.sc 1, .sc 2, .sc 3, .sc 4, .sc 5, .sc 6, .sc 7, .sc 8, .sc 9, .lane 11, .lane 15, .lane 22, .lane 24, .sc 14, .rcPtr, .lane 19, .lane 6, .lane 8, .lane 23, .lane 4, .lane 5, .lane 9, .lane 21, .lane 14, .lane 18, .lane 20, .lane 17, .lane 0, .lane 16, .lane 12, .lane 13, .lane 10],
  inSpills := [(1, 1952), (2, 2144), (7, 2032)],
  exSpills := [(1, 1952), (2, 2144), (3, 2048), (7, 2032)],
  writtenOffs := [1952, 2016, 2032, 2048, 2144, 2208, 2224, 2240, 2320, 2368] }

private def keccakSpec_b110 : KeccakLoopSpec := {
  b0 := 110, b1 := 111, b2 := 112, b3 := 113, bExit := 114,
  inParams := [.rnd, .sc 1, .sc 2, .sc 3, .sc 4, .sc 5, .sc 6, .sc 7, .sc 8, .sc 9, .lane 15, .lane 7, .lane 14, .lane 24, .lane 16, .lane 13, .sc 16, .lane 19, .rcPtr, .lane 0, .lane 22, .lane 8, .lane 18, .lane 6, .lane 20, .lane 5, .lane 1, .lane 11, .lane 2, .lane 21, .lane 17, .lane 10, .lane 12, .lane 23, .lane 9],
  exParams := [.sc 1, .sc 2, .sc 3, .sc 4, .sc 5, .sc 6, .sc 7, .sc 8, .sc 9, .lane 15, .lane 7, .lane 14, .lane 24, .lane 16, .lane 13, .sc 16, .lane 19, .rcPtr, .lane 0, .lane 22, .lane 8, .lane 18, .lane 6, .lane 20, .lane 5, .lane 1, .lane 11, .lane 2, .lane 21, .lane 17, .lane 10, .lane 12, .lane 23, .lane 9],
  inSpills := [(3, 1600), (4, 2080)],
  exSpills := [(3, 1600), (4, 2080)],
  writtenOffs := [1456, 1472, 1488, 1504, 1520, 1600, 2080, 2192, 2256, 2272, 2288] }

private def keccakSpec_b115 : KeccakLoopSpec := {
  b0 := 115, b1 := 116, b2 := 117, b3 := 118, bExit := 119,
  inParams := [.rnd, .sc 1, .sc 2, .sc 3, .sc 4, .sc 5, .sc 6, .sc 7, .sc 8, .sc 9, .lane 0, .lane 12, .lane 24, .lane 10, .sc 14, .rcPtr, .lane 15, .lane 22, .lane 13, .lane 16, .lane 18, .lane 3, .lane 11, .lane 21, .lane 14, .lane 20, .lane 19, .lane 23, .lane 17],
  exParams := [.sc 1, .sc 2, .sc 3, .sc 4, .sc 5, .sc 6, .sc 7, .sc 8, .sc 9, .lane 0, .lane 12, .lane 24, .lane 10, .sc 14, .rcPtr, .lane 15, .lane 22, .lane 13, .lane 16, .lane 18, .lane 3, .lane 11, .lane 21, .lane 14, .lane 20, .lane 19, .lane 23, .lane 17],
  inSpills := [(1, 1872), (2, 2128), (4, 2064), (5, 2160), (6, 1888), (7, 1920), (8, 2176), (9, 2272)],
  exSpills := [(1, 1872), (2, 2128), (4, 2064), (5, 2160), (6, 1888), (7, 1920), (8, 2176), (9, 2272)],
  writtenOffs := [1424, 1440, 1856, 1872, 1888, 1920, 2064, 2128, 2160, 2176, 2192, 2256, 2272, 2288] }

private def keccakSpec_b170 : KeccakLoopSpec := {
  b0 := 170, b1 := 171, b2 := 172, b3 := 173, bExit := 174,
  inParams := [.sc 0, .rnd, .sc 2, .sc 3, .sc 4, .sc 5, .sc 6, .sc 7, .sc 8, .sc 9, .sc 10, .lane 10, .lane 17, .lane 8, .lane 20, .lane 16, .lane 24, .sc 17, .rcPtr, .lane 19, .lane 21, .lane 9, .lane 15, .lane 11, .lane 3, .lane 23, .lane 14, .lane 12, .lane 18, .lane 22, .lane 0, .lane 6, .lane 13, .lane 7, .lane 5, .lane 1],
  exParams := [.sc 0, .sc 2, .sc 3, .sc 4, .sc 5, .sc 6, .sc 7, .sc 8, .sc 9, .sc 10, .lane 10, .lane 17, .lane 8, .lane 20, .lane 16, .lane 24, .sc 17, .rcPtr, .lane 19, .lane 21, .lane 9, .lane 15, .lane 11, .lane 3, .lane 23, .lane 14, .lane 12, .lane 18, .lane 22, .lane 0, .lane 6, .lane 13, .lane 7, .lane 5, .lane 1],
  inSpills := [(2, 2144), (4, 2368)],
  exSpills := [(2, 2144), (4, 2368)],
  writtenOffs := [2096, 2112, 2144, 2208, 2224, 2240, 2304, 2320, 2336, 2368] }

private def keccakSpec_b176 : KeccakLoopSpec := {
  b0 := 176, b1 := 177, b2 := 178, b3 := 179, bExit := 180,
  inParams := [.sc 0, .sc 1, .sc 2, .sc 3, .sc 4, .sc 5, .sc 6, .sc 7, .sc 8, .sc 9, .sc 10, .sc 11, .lane 12, .lane 8, .lane 10, .lane 14, .lane 24, .sc 17, .rnd, .rcPtr, .lane 19, .lane 6, .lane 4, .lane 1, .lane 20, .lane 21, .lane 13, .lane 11, .lane 18, .lane 7, .lane 23, .lane 0, .lane 15, .lane 17, .lane 16, .lane 22, .lane 9],
  exParams := [.sc 0, .sc 1, .sc 2, .sc 3, .sc 4, .sc 5, .sc 6, .sc 7, .sc 8, .sc 9, .sc 10, .sc 11, .lane 12, .lane 8, .lane 10, .lane 14, .lane 24, .sc 17, .rcPtr, .lane 19, .lane 6, .lane 4, .lane 1, .lane 20, .lane 21, .lane 13, .lane 11, .lane 18, .lane 7, .lane 23, .lane 0, .lane 15, .lane 17, .lane 16, .lane 22, .lane 9],
  inSpills := [(2, 2128), (3, 2352), (5, 2160)],
  exSpills := [(2, 2128), (3, 2352), (5, 2160)],
  writtenOffs := [2064, 2080, 2128, 2160, 2176, 2192, 2256, 2272, 2288, 2336, 2352] }

private theorem keccakSpec_b90_ok : checkKeccakLoopSpec mlkemV5Decaps768_l1 keccakSpec_b90 = true := by decide +kernel
private theorem keccakSpec_b95_ok : checkKeccakLoopSpec mlkemV5Decaps768_l1 keccakSpec_b95 = true := by decide +kernel
private theorem keccakSpec_b100_ok : checkKeccakLoopSpec mlkemV5Decaps768_l1 keccakSpec_b100 = true := by decide +kernel
private theorem keccakSpec_b105_ok : checkKeccakLoopSpec mlkemV5Decaps768_l1 keccakSpec_b105 = true := by decide +kernel
private theorem keccakSpec_b110_ok : checkKeccakLoopSpec mlkemV5Decaps768_l1 keccakSpec_b110 = true := by decide +kernel
private theorem keccakSpec_b115_ok : checkKeccakLoopSpec mlkemV5Decaps768_l1 keccakSpec_b115 = true := by decide +kernel
private theorem keccakSpec_b170_ok : checkKeccakLoopSpec mlkemV5Decaps768_l1 keccakSpec_b170 = true := by decide +kernel
private theorem keccakSpec_b176_ok : checkKeccakLoopSpec mlkemV5Decaps768_l1 keccakSpec_b176 = true := by decide +kernel

/-! ## Section 4: Rejection Sampling Ladder via `MlKemV5RejKeccak` -/

private def rejInitEnv (nPass : Nat) : List RVal :=
  (List.range nPass).map .pass ++ [.sampled, .slotPtr, .ldAddr 11, .pass nPass]

private def rejExitEnv (nPass : Nat) : List RVal :=
  (List.range nPass).map .pass ++ [.sampled, .slotPtr, .ldAddr 11, .pass nPass, .acc 0]

private def decapsRejTopoOffs : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 20, 7, 21, 8, 22, 9, 23, 10, 24, 11, 25, 12, 26, 13, 27, 14, 28,
   15, 29, 16, 30, 17, 31, 18, 19, 32, 33]

private def checkDecapsRej (bEntry bExit : BlockId) (nPass : Nat) : Bool :=
  MlKemV5RejKeccak.checkRejLadderWith mlkemV5Decaps768_l1 bEntry bExit
    (rejInitEnv nPass) (rejExitEnv nPass) (decapsRejTopoOffs.map (· + bEntry))

private theorem rejChunkInit_ok : checkDecapsRej 130 127 37 = true := rfl

private theorem rejChunkRefill_ok : checkDecapsRej 187 184 35 = true := rfl

private theorem bufReaches_rejChunk_of_dag {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64} {rs : RegEnv}
    {Stop : StepOutcome → BufMem → Prop} {mTail : BufMem}
    (nPass : Nat) (bEntry bExit : BlockId)
    (hLadder : checkDecapsRej bEntry bExit nPass = true)
    {outOff bufOff s0 rem : Nat} (passVals : List Val) (hPassLen : passVals.length = nPass)
    {chunk24 : List (BitVec 8)} {hws : List (BitVec 16)} {stackOrig : List (BitVec 8)}
    (hOutBnd : outOff + 544 ≤ 25792) (hBufBnd : bufOff + 24 ≤ 25792)
    (hDisj : outOff + 544 ≤ bufOff ∨ bufOff + 24 ≤ outOff) (hs0 : s0 < 256)
    (hLen : stackOrig.length = 25792)
    (hChunk : ∀ o, o < 24 → stackOrig.getD (bufOff + o) 0#8 = chunk24.getD o 0#8)
    (hHws : hws.length = 272)
    (hSlice : (stackOrig.drop outOff).take 544 = packHalfwordsLE hws)
    (hCont : ∀ stackOut,
      stackOut.length = 25792 →
      (∀ i, ¬(outOff ≤ i ∧ i < outOff + 544) → stackOut[i]? = stackOrig[i]?) →
      (stackOut.drop outOff).take 544 =
        packHalfwordsLE (rejWriteCandidates hws s0 (parseRej12Chunk24 chunk24)) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        bExit (passVals ++
          [.int .w64 (BitVec.ofNat 64 s0), .int .w64 (ab 0 + BitVec.ofNat 64 outOff),
           .int .w64 (ab 0 + BitVec.ofNat 64 (bufOff + 11)), .int .w64 (BitVec.ofNat 64 rem),
           .int .w64 (BitVec.ofNat 64 (parseRej12Chunk24 chunk24).length)]) rs
        (.init (ab 0) .full stackOut :: mTail) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      bEntry (passVals ++
        [.int .w64 (BitVec.ofNat 64 s0), .int .w64 (ab 0 + BitVec.ofNat 64 outOff),
         .int .w64 (ab 0 + BitVec.ofNat 64 (bufOff + 11)), .int .w64 (BitVec.ofNat 64 rem)]) rs
      (.init (ab 0) .full stackOrig :: mTail) arm64BufRawSem := by
  let pList := passVals ++ [.int .w64 (BitVec.ofNat 64 rem)]
  have hMapPass : ∀ acc,
      ((List.range nPass).map RVal.pass).map
        (RVal.denote pList s0 (ab 0 + BitVec.ofNat 64 outOff) (ab 0 + BitVec.ofNat 64 bufOff)
          ((stackOrig.drop bufOff).take 24) acc) = passVals := by
    intro acc; apply List.ext_getElem?; intro j
    by_cases hj : j < nPass
    · simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, RVal.denote, pList, List.getD]
      rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]; rfl
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
  have hRemGet : pList.getD nPass (.int .w64 0#64) = .int .w64 (BitVec.ofNat 64 rem) := by
    simp only [pList, List.getD]; rw [List.getElem?_append_right (by omega), hPassLen, Nat.sub_self]; rfl
  have hChunkEq : parseRej12Chunk24 ((stackOrig.drop bufOff).take 24) = parseRej12Chunk24 chunk24 := by
    have hGet : ∀ o < 24, ((stackOrig.drop bufOff).take 24).getD o 0#8 = chunk24.getD o 0#8 := fun o ho => by
      rw [← hChunk o ho]; simp [List.getD, List.getElem?_take_of_lt ho, List.getElem?_drop]
    unfold parseRej12Chunk24
    rw [hGet 0 (by decide), hGet 1 (by decide), hGet 2 (by decide), hGet 3 (by decide),
        hGet 4 (by decide), hGet 5 (by decide), hGet 6 (by decide), hGet 7 (by decide),
        hGet 8 (by decide), hGet 9 (by decide), hGet 10 (by decide), hGet 11 (by decide),
        hGet 12 (by decide), hGet 13 (by decide), hGet 14 (by decide), hGet 15 (by decide),
        hGet 16 (by decide), hGet 17 (by decide), hGet 18 (by decide), hGet 19 (by decide),
        hGet 20 (by decide), hGet 21 (by decide), hGet 22 (by decide), hGet 23 (by decide)]
  have hInEq : (rejInitEnv nPass).map (RVal.denote pList s0 (ab 0 + BitVec.ofNat 64 outOff)
        (ab 0 + BitVec.ofNat 64 bufOff) ((stackOrig.drop bufOff).take 24) 0) =
      passVals ++ [.int .w64 (BitVec.ofNat 64 s0), .int .w64 (ab 0 + BitVec.ofNat 64 outOff),
        .int .w64 (ab 0 + BitVec.ofNat 64 (bufOff + 11)), .int .w64 (BitVec.ofNat 64 rem)] := by
    simp only [rejInitEnv, List.map_append, hMapPass, List.map_cons, List.map_nil,
      RVal.denote, hRemGet, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hExEq : (rejExitEnv nPass).map (RVal.denote pList s0 (ab 0 + BitVec.ofNat 64 outOff)
        (ab 0 + BitVec.ofNat 64 bufOff) ((stackOrig.drop bufOff).take 24)
        (parseRej12Chunk24 ((stackOrig.drop bufOff).take 24)).length) =
      passVals ++ [.int .w64 (BitVec.ofNat 64 s0), .int .w64 (ab 0 + BitVec.ofNat 64 outOff),
        .int .w64 (ab 0 + BitVec.ofNat 64 (bufOff + 11)), .int .w64 (BitVec.ofNat 64 rem),
        .int .w64 (BitVec.ofNat 64 (parseRej12Chunk24 chunk24).length)] := by
    simp only [rejExitEnv, List.map_append, hMapPass, List.map_cons, List.map_nil,
      RVal.denote, hRemGet, hChunkEq, Nat.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold checkDecapsRej at hLadder
  rw [← hInEq]
  refine MlKemV5RejKeccak.bufReaches_rejLadderWith_flat_of_check hLadder hs0
    (stkIdx := 0) hOutBnd hBufBnd hDisj hLen (by decide) hHws hSlice rfl ?_
  intro stackOut hOutLen hOutSl hOutPres
  simp only [List.set_cons_zero] at hOutSl ⊢
  rw [hExEq]; rw [hChunkEq] at hOutSl
  exact hCont stackOut hOutLen (fun i hOut => hOutPres i (by omega)) hOutSl

/-! ### Section 4b: Universal Inner Chunk Loop (`b129/b127/b128 -> b125` & `b186/b184/b185 -> b182`) -/

private def descIdx (top count : Nat) : List VarId := (List.range count).map (fun i => top - i)

private def rejHeadOps : List Op :=
  [ .pure (.const .w64 256#64) [], .pure (.bin .sub .w64) [4, 0], .pure (.const .w64 0#64) [],
    .pure (.cmp .slt .w64) [1, 0], .pure (.cmp .eq .w64) [2, 1],
    .pure (.cmp .uge .w64) [8, 4], .pure (.ovf .subS .w64) [9, 5] ]

private def rejAddOps : List Op := [ .pure (.bin .add .w64) [0, 4] ]

private def rejDecOps : List Op :=
  [ .pure (.const .w64 1#64) [], .pure (.bin .sub .w64) [1, 0], .pure (.const .w64 0#64) [],
    .pure (.cmp .slt .w64) [1, 0], .pure (.cmp .eq .w64) [2, 1], .pure (.cmp .uge .w64) [5, 4],
    .pure (.ovf .subS .w64) [6, 5], .pure (.const .w64 24#64) [], .pure (.bin .add .w64) [9, 0] ]

private def checkRejShell (fn : V4Fn) (nPass : Nat)
    (bHead bEntry bAdd bDec bStore : BlockId) : Bool :=
  match fn.blocks[bHead]?, fn.blocks[bAdd]?, fn.blocks[bDec]? with
  | some blkH, some blkA, some blkD =>
      (blkH.ops == rejHeadOps) &&
      (blkH.term == .condBr 1 bDec (descIdx (nPass + 10) (nPass + 4))
                              bEntry (descIdx (nPass + 10) (nPass + 4))) &&
      (blkA.ops == rejAddOps) &&
      (blkA.term == .br bDec (descIdx (nPass + 5) nPass ++ [0, 4, 3, 2])) &&
      (blkD.ops == rejDecOps) &&
      (blkD.term == .condBr 4 bStore (descIdx (nPass + 12) (nPass + 1))
                              bHead (descIdx (nPass + 12) (nPass + 2) ++ [0, 7]))
  | _, _, _ => false

private theorem rejShellInit_ok :
    checkRejShell mlkemV5Decaps768_l1 37 129 130 127 128 125 = true := by decide +kernel

private theorem rejShellRefill_ok :
    checkRejShell mlkemV5Decaps768_l1 35 186 187 184 185 182 = true := by decide +kernel

private theorem envGetList_descIdx_pass {pref passVals : List Val} {nPass k : Nat}
    (hPL : passVals.length = nPass) (hk : pref.length = k) :
    envGetList (pref ++ passVals.reverse) (descIdx (nPass + k - 1) nPass) = passVals := by
  apply List.ext_getElem?; intro i
  by_cases hi : i < nPass
  · simp only [envGetList, descIdx, List.getElem?_map, List.getElem?_range hi, Option.map_some, envGet, List.getD]
    rw [show nPass + k - 1 - i = k + (nPass - 1 - i) by omega,
      List.getElem?_append_right (by omega), hk, Nat.add_sub_cancel_left,
      List.getElem?_reverse (by omega), hPL, show nPass - 1 - (nPass - 1 - i) = i by omega,
      List.getElem?_eq_getElem (by omega)]; rfl
  · rw [List.getElem?_eq_none (by simp [envGetList, descIdx]; omega), List.getElem?_eq_none (by omega)]

private theorem descIdx_add (top a b : Nat) : descIdx top (a + b) = descIdx top a ++ descIdx (top - a) b := by
  simp only [descIdx, List.range_add, List.map_append, List.map_map]
  congr 1; apply List.map_congr_left; intro x _; exact (Nat.sub_sub top a x).symm

private def rejChunksFrom (buf : List (BitVec 8)) (start : Nat) :
    Nat → Nat → List (BitVec 16) → Nat × List (BitVec 16)
  | 0, s, hws => (s, hws)
  | rem + 1, s, hws =>
      let p := rejChunkStepPure s hws ((buf.drop (24 * start)).take 24)
      rejChunksFrom buf (start + 1) rem p.1 p.2

private theorem rejChunksFrom_zero_eq_fold (buf : List (BitVec 8)) (n s : Nat) (hws : List (BitVec 16)) :
    rejChunksFrom buf 0 n s hws = rejChunksFoldPure buf n s hws := by
  have hGo : ∀ rem start s hws, rejChunksFrom buf start rem s hws =
      ((List.range rem).map (· + start)).foldl
        (fun p i => rejChunkStepPure p.1 p.2 ((buf.drop (24 * i)).take 24)) (s, hws) := by
    intro rem; induction rem with
    | zero => intro _ _ _; rfl
    | succ r ih =>
        intro start s hws
        have hR : (List.range (r + 1)).map (· + start) = start :: (List.range r).map (· + (start + 1)) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.zero_add]; congr 1
          apply List.map_congr_left; intro x _; dsimp only [Function.comp_def]; omega
        rw [hR, List.foldl_cons, rejChunksFrom, ih]
  rw [hGo, show (List.range n).map (· + 0) = List.range n by simp]; rfl

private theorem step_rejHead {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {rs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    {nPass : Nat} {bHead bEntry bDec : BlockId} {blkH : V4Block}
    (hBlkH : mlkemV5Decaps768_l1.blocks[bHead]? = some blkH) (hHOps : blkH.ops = rejHeadOps)
    (hHTerm : blkH.term = .condBr 1 bDec (descIdx (nPass + 10) (nPass + 4))
                                    bEntry (descIdx (nPass + 10) (nPass + 4)))
    {passVals : List Val} (hPL : passVals.length = nPass) {s : Nat} {outPtr bufPtr remVal : BitVec 64}
    {m : BufMem} (hs : s < 2 ^ 64)
    (hCont : BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      (if 256 ≤ s then bDec else bEntry)
      (passVals ++ [.int .w64 (BitVec.ofNat 64 s), .int .w64 outPtr, .int .w64 bufPtr, .int .w64 remVal])
      rs m arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      bHead (passVals ++ [.int .w64 (BitVec.ofNat 64 s), .int .w64 outPtr, .int .w64 bufPtr, .int .w64 remVal])
      rs m arm64BufRawSem := by
  refine BufReaches.step_blk_eq hBlkH (promoteBlock_empty_ops bHead blkH) ?_
  rw [hHOps, hHTerm]
  simp only [rejHeadOps, List.map_cons, List.map_nil, evalPromotedOps, evalPromotedTerm,
    List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    evalCorePureOp, evalBinOp, evalCmpPred, envGet, argAt, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asInt, Val.asBool,
    dite_true, BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs, show (256#64).toNat = 256 by decide]
  have hArgs : ∀ (ovf : Val) (bFlag : Bool), envGetList
      ([ovf, .bool bFlag, .bool ((BitVec.ofNat 64 s - 256#64) == 0#64),
        .bool ((BitVec.ofNat 64 s - 256#64).slt 0#64), .int .w64 0#64,
        .int .w64 (BitVec.ofNat 64 s - 256#64), .int .w64 256#64,
        .int .w64 remVal, .int .w64 bufPtr, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 s)] ++ passVals.reverse)
      (descIdx (nPass + 10) (nPass + 4)) =
      passVals ++ [.int .w64 (BitVec.ofNat 64 s), .int .w64 outPtr, .int .w64 bufPtr, .int .w64 remVal] := by
    intro ovf bFlag
    rw [descIdx_add (nPass + 10) nPass 4,
      show ∀ (e : List Val) (a b : List VarId), envGetList e (a ++ b) = envGetList e a ++ envGetList e b from
        fun _ _ _ => by simp [envGetList, List.map_append]]
    have hP := envGetList_descIdx_pass hPL (pref :=
      [ovf, .bool bFlag, .bool ((BitVec.ofNat 64 s - 256#64) == 0#64),
       .bool ((BitVec.ofNat 64 s - 256#64).slt 0#64), .int .w64 0#64,
       .int .w64 (BitVec.ofNat 64 s - 256#64), .int .w64 256#64,
       .int .w64 remVal, .int .w64 bufPtr, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 s)]) (k := 11) rfl
    rw [show nPass + 11 - 1 = nPass + 10 by omega] at hP
    rw [hP, show nPass + 10 - nPass = 10 by omega]; rfl
  simp only [List.cons_append, List.nil_append] at hArgs
  by_cases h256 : 256 ≤ s
  · simp only [h256, decide_true, ↓reduceIte] at hCont ⊢
    exact .ret (by rw [hArgs]; exact hCont)
  · simp only [h256, decide_false, Bool.false_eq_true, ↓reduceIte] at hCont ⊢
    exact .ret (by rw [hArgs]; exact hCont)

private theorem step_rejAdd {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {rs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    {nPass : Nat} {bAdd bDec : BlockId} {blkA : V4Block}
    (hBlkA : mlkemV5Decaps768_l1.blocks[bAdd]? = some blkA) (hAOps : blkA.ops = rejAddOps)
    (hATerm : blkA.term = .br bDec (descIdx (nPass + 5) nPass ++ [0, 4, 3, 2]))
    {passVals : List Val} (hPL : passVals.length = nPass) {s delta : Nat} {outPtr bufPtr remVal : BitVec 64}
    {m : BufMem}
    (hCont : BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      bDec (passVals ++ [.int .w64 (BitVec.ofNat 64 (s + delta)), .int .w64 outPtr, .int .w64 bufPtr, .int .w64 remVal])
      rs m arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      bAdd (passVals ++ [.int .w64 (BitVec.ofNat 64 s), .int .w64 outPtr, .int .w64 bufPtr, .int .w64 remVal,
        .int .w64 (BitVec.ofNat 64 delta)]) rs m arm64BufRawSem := by
  refine BufReaches.step_blk_eq hBlkA (promoteBlock_empty_ops bAdd blkA) ?_
  rw [hAOps, hATerm]
  simp only [rejAddOps, List.map_cons, List.map_nil, evalPromotedOps, evalPromotedTerm,
    List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    evalCorePureOp, evalBinOp, envGetList, envGet, argAt, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asInt, dite_true]
  have hP := envGetList_descIdx_pass hPL (pref :=
    [.int .w64 (BitVec.ofNat 64 delta + BitVec.ofNat 64 s),
     .int .w64 (BitVec.ofNat 64 delta), .int .w64 remVal, .int .w64 bufPtr,
     .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 s)]) (k := 6) rfl
  rw [show nPass + 6 - 1 = nPass + 5 by omega] at hP
  simp only [List.cons_append, List.nil_append] at hP
  refine .ret ?_
  simp only [List.map_append]
  have hP' : (descIdx (nPass + 5) nPass).map (envGet _) = passVals := hP
  rw [hP', BitVec.add_comm, ← BitVec.ofNat_add]; exact hCont

private theorem step_rejDec {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {rs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    {nPass : Nat} {bHead bDec bStore : BlockId} {blkD : V4Block}
    (hBlkD : mlkemV5Decaps768_l1.blocks[bDec]? = some blkD) (hDOps : blkD.ops = rejDecOps)
    (hDTerm : blkD.term = .condBr 4 bStore (descIdx (nPass + 12) (nPass + 1))
                                    bHead (descIdx (nPass + 12) (nPass + 2) ++ [0, 7]))
    {passVals : List Val} (hPL : passVals.length = nPass) {s1 rem : Nat} {outPtr bufPtr : BitVec 64}
    {m : BufMem} (hRem : rem + 1 < 2 ^ 64)
    (hZero : rem = 0 → BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      bStore (passVals ++ [.int .w64 (BitVec.ofNat 64 s1)]) rs m arm64BufRawSem)
    (hSucc : ∀ rem', rem = rem' + 1 →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        bHead (passVals ++ [.int .w64 (BitVec.ofNat 64 s1), .int .w64 outPtr,
          .int .w64 (bufPtr + 24#64), .int .w64 (BitVec.ofNat 64 (rem' + 1))]) rs m arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      bDec (passVals ++ [.int .w64 (BitVec.ofNat 64 s1), .int .w64 outPtr, .int .w64 bufPtr,
        .int .w64 (BitVec.ofNat 64 (rem + 1))]) rs m arm64BufRawSem := by
  refine BufReaches.step_blk_eq hBlkD (promoteBlock_empty_ops bDec blkD) ?_
  rw [hDOps, hDTerm]
  simp only [rejDecOps, List.map_cons, List.map_nil, evalPromotedOps, evalPromotedTerm,
    List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    evalCorePureOp, evalBinOp, evalCmpPred, envGetList, envGet, argAt, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asInt, Val.asBool, dite_true]
  have hSub : BitVec.ofNat 64 (rem + 1) - 1#64 = BitVec.ofNat 64 rem := by
    rw [BitVec.ofNat_add]; bv_solve
  have hEq0 : ((BitVec.ofNat 64 (rem + 1) - 1#64) == 0#64) = decide (rem = 0) := by
    rw [hSub]; by_cases h0 : rem = 0
    · subst h0; rfl
    · simp only [h0, decide_false, beq_eq_false_iff_ne]
      intro hEq; have hT := congrArg BitVec.toNat hEq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)] at hT; exact h0 hT
  have hP : ∀ (vOvf vUle : Val) (bEq0 : Bool),
      (descIdx (nPass + 12) nPass).map (envGet (
        [.int .w64 (bufPtr + 24#64), .int .w64 24#64, vOvf, vUle, .bool bEq0,
         .bool ((BitVec.ofNat 64 (rem + 1) - 1#64).slt 0#64), .int .w64 0#64,
         .int .w64 (BitVec.ofNat 64 (rem + 1) - 1#64), .int .w64 1#64,
         .int .w64 (BitVec.ofNat 64 (rem + 1)), .int .w64 bufPtr, .int .w64 outPtr,
         .int .w64 (BitVec.ofNat 64 s1)] ++ passVals.reverse)) = passVals := by
    intro vOvf vUle bEq0
    have h := envGetList_descIdx_pass hPL (pref :=
      [.int .w64 (bufPtr + 24#64), .int .w64 24#64, vOvf, vUle, .bool bEq0,
       .bool ((BitVec.ofNat 64 (rem + 1) - 1#64).slt 0#64), .int .w64 0#64,
       .int .w64 (BitVec.ofNat 64 (rem + 1) - 1#64), .int .w64 1#64,
       .int .w64 (BitVec.ofNat 64 (rem + 1)), .int .w64 bufPtr, .int .w64 outPtr,
       .int .w64 (BitVec.ofNat 64 s1)]) (k := 13) rfl
    rw [show nPass + 13 - 1 = nPass + 12 by omega] at h; exact h
  simp only [List.cons_append, List.nil_append] at hP
  cases rem with
  | zero =>
      simp only [hEq0, decide_true, ↓reduceIte]
      refine .ret ?_
      rw [show nPass + 1 = nPass + 1 from rfl, descIdx_add (nPass + 12) nPass 1, List.map_append]
      rw [hP, show nPass + 12 - nPass = 12 by omega]; exact hZero rfl
  | succ rem' =>
      simp only [hEq0, show ¬(rem' + 1 = 0) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine .ret ?_
      rw [show nPass + 2 = nPass + 2 from rfl, descIdx_add (nPass + 12) nPass 2,
        List.append_assoc, List.map_append]
      rw [hP, show nPass + 12 - nPass = 12 by omega]
      rw [show descIdx 12 2 ++ [0, 7] = [12, 11, 0, 7] by rfl]
      simpa only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, envGet, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hSub] using hSucc rem' rfl

private theorem bufReaches_rejInner_of_spec {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64} {rs : RegEnv}
    {Stop : StepOutcome → BufMem → Prop} {mTail : BufMem}
    (nPass nChunks : Nat) (bHead bEntry bAdd bDec bStore : BlockId)
    (hnPos : 0 < nChunks)
    (hDag : checkDecapsRej bEntry bAdd nPass = true)
    (hShell : checkRejShell mlkemV5Decaps768_l1 nPass bHead bEntry bAdd bDec bStore = true)
    {outOff baseBufOff s : Nat} (passVals : List Val) (hPL : passVals.length = nPass)
    {buf : List (BitVec 8)} {hws : List (BitVec 16)} {stackCur : List (BitVec 8)}
    (hOutBnd : outOff + 544 ≤ 25792) (hBufBnd : baseBufOff + 24 * nChunks ≤ 25792)
    (hDisj : outOff + 544 ≤ baseBufOff ∨ baseBufOff + 24 * nChunks ≤ outOff)
    (hs : s ≤ 271) (hLen : stackCur.length = 25792)
    (hBuf : ∀ o, o < 24 * nChunks → stackCur.getD (baseBufOff + o) 0#8 = buf.getD o 0#8)
    (hHws : hws.length = 272)
    (hSlice : (stackCur.drop outOff).take 544 = packHalfwordsLE hws)
    (hCont : ∀ stackOut,
      stackOut.length = 25792 →
      (∀ i, ¬(outOff ≤ i ∧ i < outOff + 544) → stackOut[i]? = stackCur[i]?) →
      (stackOut.drop outOff).take 544 = packHalfwordsLE (rejChunksFoldPure buf nChunks s hws).2 →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        bStore (passVals ++ [.int .w64 (BitVec.ofNat 64 (rejChunksFoldPure buf nChunks s hws).1)]) rs
        (.init (ab 0) .full stackOut :: mTail) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      bHead (passVals ++ [.int .w64 (BitVec.ofNat 64 s), .int .w64 (ab 0 + BitVec.ofNat 64 outOff),
        .int .w64 (ab 0 + BitVec.ofNat 64 (baseBufOff + 11)), .int .w64 (BitVec.ofNat 64 nChunks)]) rs
      (.init (ab 0) .full stackCur :: mTail) arm64BufRawSem := by
  unfold checkRejShell at hShell
  cases hBlkH : mlkemV5Decaps768_l1.blocks[bHead]? with
  | none => simp [hBlkH] at hShell
  | some blkH =>
  cases hBlkA : mlkemV5Decaps768_l1.blocks[bAdd]? with
  | none => simp [hBlkH, hBlkA] at hShell
  | some blkA =>
  cases hBlkD : mlkemV5Decaps768_l1.blocks[bDec]? with
  | none => simp [hBlkH, hBlkA, hBlkD] at hShell
  | some blkD =>
    simp only [hBlkH, hBlkA, hBlkD, Bool.and_eq_true, beq_iff_eq] at hShell
    rcases hShell with ⟨⟨⟨⟨⟨hHOps, hHTerm⟩, hAOps⟩, hATerm⟩, hDOps⟩, hDTerm⟩
    have hOne : ∀ (start rem s : Nat) (hws : List (BitVec 16)) (stack : List (BitVec 8)),
        baseBufOff + 24 * (start + 1) ≤ 25792 →
        (outOff + 544 ≤ baseBufOff + 24 * start ∨ baseBufOff + 24 * (start + 1) ≤ outOff) →
        s ≤ 271 → stack.length = 25792 → hws.length = 272 →
        (∀ o, o < 24 → stack.getD (baseBufOff + 24 * start + o) 0#8 = buf.getD (24 * start + o) 0#8) →
        (stack.drop outOff).take 544 = packHalfwordsLE hws →
        (∀ stack1, let p := rejChunkStepPure s hws ((buf.drop (24 * start)).take 24)
          p.1 ≤ 271 → p.2.length = 272 → stack1.length = 25792 →
          (∀ i, ¬(outOff ≤ i ∧ i < outOff + 544) → stack1[i]? = stack[i]?) →
          (stack1.drop outOff).take 544 = packHalfwordsLE p.2 →
          BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
            bDec (passVals ++ [.int .w64 (BitVec.ofNat 64 p.1), .int .w64 (ab 0 + BitVec.ofNat 64 outOff),
              .int .w64 (ab 0 + BitVec.ofNat 64 (baseBufOff + 24 * start + 11)),
              .int .w64 (BitVec.ofNat 64 (rem + 1))]) rs (.init (ab 0) .full stack1 :: mTail) arm64BufRawSem) →
        BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
          bHead (passVals ++ [.int .w64 (BitVec.ofNat 64 s), .int .w64 (ab 0 + BitVec.ofNat 64 outOff),
            .int .w64 (ab 0 + BitVec.ofNat 64 (baseBufOff + 24 * start + 11)),
            .int .w64 (BitVec.ofNat 64 (rem + 1))]) rs (.init (ab 0) .full stack :: mTail) arm64BufRawSem := by
      intro start rem s hws stack hBB hD hsL hL hH hB hSl hNext
      refine step_rejHead hBlkH hHOps hHTerm hPL (by omega) ?_
      by_cases hsLt : s < 256
      · simp only [show ¬(256 ≤ s) by omega, ↓reduceIte]
        have hCh : ∀ o, o < 24 → stack.getD (baseBufOff + 24 * start + o) 0#8 =
            ((buf.drop (24 * start)).take 24).getD o 0#8 := fun o ho => by
          rw [hB o ho]; simp [List.getD, List.getElem?_take_of_lt ho, List.getElem?_drop]
        refine bufReaches_rejChunk_of_dag nPass bEntry bAdd hDag passVals hPL hOutBnd (by omega)
          (by omega) hsLt hL hCh hH hSl ?_
        intro stack1 hL1 hP1 hSl1
        refine step_rejAdd hBlkA hAOps hATerm hPL ?_
        have hCLe : (parseRej12Chunk24 ((buf.drop (24 * start)).take 24)).length ≤ 16 := by
          rw [← rejCandsFrom_0_eq_parseRej12Chunk24]; exact MlKemV5RejKeccak.rejCandsFrom_length_le _ 0
        have hWrLen : (rejWriteCandidates hws s (parseRej12Chunk24 ((buf.drop (24 * start)).take 24))).length = 272 := by
          rw [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.rejWriteCandidates_length, hH]
        simpa only [rejChunkStepPure, hsLt, ↓reduceIte] using hNext stack1 (by simp [rejChunkStepPure, hsLt]; omega)
          (by simp [rejChunkStepPure, hsLt, hWrLen]) hL1 hP1 (by simp [rejChunkStepPure, hsLt, hSl1])
      · simp only [show 256 ≤ s by omega, ↓reduceIte]
        simpa only [rejChunkStepPure, hsLt, ↓reduceIte] using
          hNext stack (by simp [rejChunkStepPure, hsLt]; omega) (by simp [rejChunkStepPure, hsLt, hH])
            hL (fun _ _ => rfl) (by simp [rejChunkStepPure, hsLt, hSl])
    have hGo : ∀ (rem start s : Nat) (hws : List (BitVec 16)) (stack : List (BitVec 8)),
        baseBufOff + 24 * (start + rem + 1) ≤ 25792 →
        (outOff + 544 ≤ baseBufOff + 24 * start ∨ baseBufOff + 24 * (start + rem + 1) ≤ outOff) →
        s ≤ 271 → stack.length = 25792 → hws.length = 272 →
        (∀ o, o < 24 * (rem + 1) → stack.getD (baseBufOff + 24 * start + o) 0#8 = buf.getD (24 * start + o) 0#8) →
        (stack.drop outOff).take 544 = packHalfwordsLE hws →
        (∀ stackOut, stackOut.length = 25792 →
          (∀ i, ¬(outOff ≤ i ∧ i < outOff + 544) → stackOut[i]? = stack[i]?) →
          (stackOut.drop outOff).take 544 = packHalfwordsLE (rejChunksFrom buf start (rem + 1) s hws).2 →
          BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
            bStore (passVals ++ [.int .w64 (BitVec.ofNat 64 (rejChunksFrom buf start (rem + 1) s hws).1)]) rs
            (.init (ab 0) .full stackOut :: mTail) arm64BufRawSem) →
        BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
          bHead (passVals ++ [.int .w64 (BitVec.ofNat 64 s), .int .w64 (ab 0 + BitVec.ofNat 64 outOff),
            .int .w64 (ab 0 + BitVec.ofNat 64 (baseBufOff + 24 * start + 11)),
            .int .w64 (BitVec.ofNat 64 (rem + 1))]) rs (.init (ab 0) .full stack :: mTail) arm64BufRawSem := by
      intro rem; induction rem with
      | zero =>
          intro start s hws stack hBB hD hsL hL hH hB hSl hC
          refine hOne start 0 s hws stack (by omega) (by omega) hsL hL hH (fun o ho => hB o (by omega)) hSl ?_
          intro stack1; dsimp only; intro _ _ hL1 hP1 hSl1
          refine step_rejDec hBlkD hDOps hDTerm hPL (by omega) (fun _ => hC stack1 hL1 hP1 hSl1) (fun _ h => by omega)
      | succ rem' ih =>
          intro start s hws stack hBB hD hsL hL hH hB hSl hC
          refine hOne start (rem' + 1) s hws stack (by omega) (by omega) hsL hL hH (fun o ho => hB o (by omega)) hSl ?_
          intro stack1; dsimp only; intro hs1 hH1 hL1 hP1 hSl1
          refine step_rejDec hBlkD hDOps hDTerm hPL (by omega) (fun h => by omega) fun rem'' hEq => ?_
          have hR : rem'' = rem' := by omega
          subst rem''
          rw [BitVec.add_assoc, ← BitVec.ofNat_add,
            show baseBufOff + 24 * start + 11 + 24 = baseBufOff + 24 * (start + 1) + 11 by omega]
          have hB1 : ∀ o, o < 24 * (rem' + 1) →
              stack1.getD (baseBufOff + 24 * (start + 1) + o) 0#8 = buf.getD (24 * (start + 1) + o) 0#8 := by
            intro o ho; simp only [List.getD]; rw [hP1 _ (by omega)]
            simpa [show baseBufOff + 24 * (start + 1) + o = baseBufOff + 24 * start + (24 + o) by omega,
              show 24 * (start + 1) + o = 24 * start + (24 + o) by omega] using hB (24 + o) (by omega)
          refine ih (start + 1) _ _ stack1 (by omega) (by omega) hs1 hL1 hH1 hB1 hSl1 ?_
          intro stackOut hLO hPrO hSlO
          exact hC stackOut hLO (fun i hO => (hPrO i hO).trans (hP1 i hO)) hSlO
    cases nChunks with
    | zero => omega
    | succ rem =>
        simpa [rejChunksFrom_zero_eq_fold] using
          hGo rem 0 s hws stackCur (by omega) (by omega) hs hLen hHws (by simpa using hBuf) hSlice
            (by simpa [rejChunksFrom_zero_eq_fold] using hCont)

/-! ## Section 5a: 8-Byte-Aligned Symbolic Buffer Engine (`SymBuf8`) for All 33 Glue/Shell Blocks -/

private theorem leBytes128_eq_append (v : BitVec 128) :
    leBytes128 v = leBytes64 (v.truncate 64) ++ leBytes64 (lane64 v ⟨1, by decide⟩) := by
  unfold leBytes128
  congr 1

private def join2x64 (lo hi : BitVec 64) : BitVec 128 :=
  lo.zeroExtend 128 ||| (hi.zeroExtend 128 <<< 64)

private theorem join2x64_truncate64 (lo hi : BitVec 64) :
    (join2x64 lo hi).truncate 64 = lo := by
  apply BitVec.eq_of_getElem_eq; intro i hi'
  simp only [join2x64, BitVec.truncate, BitVec.getElem_setWidth, 
    ]
  have hlt : i < 64 := hi'
  have hlt128 : i < 128 := by omega
  have hnot : ¬(64 ≤ i) := by omega
  simp [hlt, hlt128]

private theorem lane64_join2x64_hi (lo hi : BitVec 64) :
    lane64 (join2x64 lo hi) ⟨1, by decide⟩ = hi := by
  apply BitVec.eq_of_getElem_eq; intro i hi'
  simp only [lane64, join2x64]
  have h1 : 64 + i < 128 := by omega
  have h2 : ¬(64 + i < 64) := by omega
  have h3 : 64 ≤ 64 + i := by omega
  have h4 : 64 + i - 64 = i := by omega
  simp [h1, h2, h3, h4, hi']

private theorem leBytes128_join2x64 (lo hi : BitVec 64) :
    leBytes128 (join2x64 lo hi) = leBytes64 lo ++ leBytes64 hi := by
  rw [leBytes128_eq_append, join2x64_truncate64, lane64_join2x64_hi]


section Section5

open CryptoGames.SHA3 (keccakAbsorb keccakExtractRate keccakPermuteN shake128BlockAt unpackLane64)
open CryptoGames.MLKEM (parseRej12Candidates shake128FirstBlocks)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
  (simdZip1_2d simdZip2_2d simdFneg2d lane64_simdZip1_2d lane64_simdZip2_2d lane64_simdFneg2d)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs
  (shake128InitState shake128InitState_getD keccakAbsorb_shake128_seed34
   keccakExtractRate_21_eq shake128BlockAt_eq_extract)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec
  (shake128BlockAt_length shake128FirstBlocks_three
   shake128FirstBlocks_succ shake128FirstBlocks_length keccakPermuteN_succ_right
   parseRej12Candidates_shake128FirstBlocks_succ
   sampleNttAt sampleNttClassical sampleNttClassical_eq_sampleNttAt
   extra_lt_of_lt256 Shake128MatrixTerminates_seed_len32
   packHalfwordsLE_replicate_zero bytesToPoly16_packHalfwordsLE)

private theorem lane64_join2x64_lo (lo hi : BitVec 64) :
    lane64 (join2x64 lo hi) 0 = lo := by
  apply BitVec.eq_of_getElem_eq; intro i hi'
  simp [lane64, join2x64, hi', show i < 128 by omega]

private theorem lane64_join2x64_1 (lo hi : BitVec 64) :
    lane64 (join2x64 lo hi) 1 = hi :=
  lane64_join2x64_hi lo hi

private theorem dup2x64_eq_join2x64 (x : BitVec 64) :
    dup2x64 x = join2x64 x x := by
  apply ext_lane64_all; intro ⟨i, hi⟩
  match i with
  | 0 => exact (lane64_dup2x64 x 0).trans (lane64_join2x64_lo x x).symm
  | 1 => exact (lane64_dup2x64 x 1).trans (lane64_join2x64_1 x x).symm

private theorem dualLane_eq_join2x64 (s0 s1 : KeccakState) (k : Nat) :
    dualLane s0 s1 k = join2x64 (s0.getD k 0#64) (s1.getD k 0#64) := by
  apply ext_lane64_all; intro ⟨i, hi⟩
  match i with
  | 0 => exact (lane64_dualLane s0 s1 k 0).trans (lane64_join2x64_lo _ _).symm
  | 1 => exact (lane64_dualLane s0 s1 k 1).trans (lane64_join2x64_1 _ _).symm

private theorem simdZip1_2d_join2x64 (a0 a1 b0 b1 : BitVec 64) :
    simdZip1_2d (join2x64 a0 a1) (join2x64 b0 b1) = join2x64 a0 b0 := by
  apply ext_lane64_all; intro ⟨i, hi⟩
  match i with
  | 0 => simp [lane64_simdZip1_2d, lane64_join2x64_lo]
  | 1 => simp [lane64_simdZip1_2d, lane64_join2x64_lo, lane64_join2x64_1]

private theorem simdZip2_2d_join2x64 (a0 a1 b0 b1 : BitVec 64) :
    simdZip2_2d (join2x64 a0 a1) (join2x64 b0 b1) = join2x64 a1 b1 := by
  apply ext_lane64_all; intro ⟨i, hi⟩
  match i with
  | 0 => simp [lane64_simdZip2_2d, lane64_join2x64_lo, lane64_join2x64_1]
  | 1 => simp [lane64_simdZip2_2d, lane64_join2x64_1]

private theorem zeroExtend128_eq_join2x64 (x : BitVec 64) :
    x.zeroExtend 128 = join2x64 x 0#64 := by
  apply ext_lane64_all; intro ⟨i, hi⟩
  match i with
  | 0 =>
      change lane64 (x.zeroExtend 128) 0 = lane64 (join2x64 x 0#64) 0
      rw [lane64_join2x64_lo]
      apply BitVec.eq_of_getElem_eq; intro j hj
      simp [lane64, hj, show j < 128 by omega]
  | 1 =>
      change lane64 (x.zeroExtend 128) 1 = lane64 (join2x64 x 0#64) 1
      rw [lane64_join2x64_1]
      apply BitVec.eq_of_getElem_eq; intro j hj
      simp [lane64, show 64 + j < 128 by omega]


private def rangeInSampleWritten (a l : Nat) : Bool :=
  (Nat.ble 184 a && Nat.ble (a + l) 224) ||
  (Nat.ble 232 a && Nat.ble (a + l) 240) ||
  (Nat.ble 256 a && Nat.ble (a + l) 576) ||
  (Nat.ble 608 a && Nat.ble (a + l) 2384) ||
  (Nat.ble 5808 a && Nat.ble (a + l) 7440) ||
  (Nat.ble 13008 a && Nat.ble (a + l) 18128) ||
  (Nat.ble 19296 a && Nat.ble (a + l) 19320) ||
  (Nat.ble 20832 a && Nat.ble (a + l) 21336) ||
  (Nat.ble 22528 a && Nat.ble (a + l) 24040)

private def rangesInSampleWritten (rs : List (Nat × Nat)) : Bool :=
  rs.all (fun p => rangeInSampleWritten p.1 p.2)


private theorem bv64_uge255_and_ne255_iff {w : BitVec 64} (hw : w.toNat ≤ 512) :
    (decide (255 ≤ w.toNat) && !(w - 255#64 == 0#64)) = decide (256 ≤ w.toNat) := by
  have hEq : (w - 255#64 == 0#64) = decide (w.toNat = 255) := by
    by_cases h : w.toNat = 255
    · have hw255 : w = 255#64 := BitVec.eq_of_toNat_eq (by simpa using h)
      subst hw255; decide
    · have hne : w - 255#64 ≠ 0#64 := by
        intro hc
        have := congrArg BitVec.toNat hc
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
        omega
      simp [h, hne]
  rw [hEq]
  by_cases h256 : 256 ≤ w.toNat <;> by_cases h255 : w.toNat = 255 <;> simp [h256, h255] <;> omega

private theorem bv64_select_clamp {w : BitVec 64} (hw : w.toNat ≤ 512) :
    (if decide (256 ≤ w.toNat) = true then 256#64 else w) =
      BitVec.ofNat 64 (clampSampled w.toNat) := by
  unfold clampSampled
  by_cases h : 256 ≤ w.toNat
  · simp [h, show 255 < w.toNat by omega]
  · simp [h, show ¬(255 < w.toNat) by omega]


private def cst430Val : BitVec 128 := 0xffffffffffffffffffffffffff0000ff#128
private def cst440Val : BitVec 128 := 0x000000000000000000000000001f0100#128
private def cst450Val : BitVec 128 := 0x000000000000000000000000001f0200#128

private theorem cst430Atom_bytes_eq :
    libcrux_ml_kem_cst16_off430Atom.bytes = leBytes128 cst430Val := by decide +kernel
private theorem cst440Atom_bytes_eq :
    libcrux_ml_kem_cst16_off440Atom.bytes = leBytes128 cst440Val := by decide +kernel
private theorem cst450Atom_bytes_eq :
    libcrux_ml_kem_cst16_off450Atom.bytes = leBytes128 cst450Val := by decide +kernel

private theorem leBytes64_eq_unpackLane64 (w : BitVec 64) :
    leBytes64 w = unpackLane64 w := by
  apply List.ext_getElem?; intro j
  by_cases hj : j < 8
  · have h8 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [leBytes64, unpackLane64, List.getElem?_cons_zero, List.getElem?_cons_succ,
         Option.some.injEq]; bv_solve)
  · rw [List.getElem?_eq_none (by simp [AtomSep.Pure.leBytes64_length]; omega),
        List.getElem?_eq_none (by simp [unpackLane64]; omega)]

private theorem slice168_of_words21 {bs : List (BitVec 8)} {off : Nat} {st : KeccakState}
    (hFit : off + 168 ≤ bs.length)
    (hW : ∀ i < 21, (bs.drop (off + 8 * i)).take 8 = leBytes64 (st.getD i 0#64)) :
    (bs.drop off).take 168 = keccakExtractRate 21 st := by
  have hTake168 : (bs.drop off).take 168 =
      ((List.range 21).map (fun i => (bs.drop (off + 8 * i)).take 8)).flatten := by
    have hGen : ∀ n, off + 8 * n ≤ bs.length →
        (bs.drop off).take (8 * n) =
          ((List.range n).map (fun i => (bs.drop (off + 8 * i)).take 8)).flatten := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ k ih =>
          intro hF
          rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
            List.flatten_singleton, ← ih (by omega)]
          apply List.ext_getElem?; intro j
          by_cases hj1 : j < 8 * k
          · rw [List.getElem?_append_left (by simp; omega)]
            simp [List.getElem?_take_of_lt hj1, List.getElem?_take_of_lt (by omega : j < 8 * (k + 1)),
              List.getElem?_drop]
          · by_cases hj2 : j < 8 * (k + 1)
            · rw [List.getElem?_append_right (by simp; omega)]
              simp [List.getElem?_take_of_lt (by omega : j - 8 * k < 8),
                List.getElem?_take_of_lt hj2, List.getElem?_drop,
                Nat.min_eq_left (by omega : 8 * k ≤ bs.length - off),
                show off + 8 * k + (j - 8 * k) = off + j by omega]
            · rw [List.getElem?_eq_none (by simp; omega),
                  List.getElem?_eq_none (by simp; omega)]
    exact hGen 21 hFit
  rw [hTake168, keccakExtractRate_21_eq]
  have hMap : (List.range 21).map (fun i => (bs.drop (off + 8 * i)).take 8) =
      (List.range 21).map (fun i => unpackLane64 (st.getD i 0#64)) := by
    apply List.map_congr_left
    intro i hi
    simp only [List.mem_range] at hi
    rw [hW i hi, leBytes64_eq_unpackLane64]
  rw [hMap]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_singleton,
    List.flatten_append, List.flatten_singleton, List.append_assoc]

/-- Permanent stack constants established by `b85` and preserved across all 3 SampleNTT rows. -/
private structure RowConstsStack (ab0 : BitVec 64) (rho stack : List (BitVec 8)) : Prop where
  len : stack.length = 25792
  c184 : (stack.drop 184).take 8 = leBytes64 (ab0 + 23832#64)
  c192 : (stack.drop 192).take 16 = leBytes128 cst450Val
  c208 : (stack.drop 208).take 16 = leBytes128 cst440Val
  c232 : (stack.drop 232).take 8 = leBytes64 (ab0 + 22539#64)
  c240 : (stack.drop 240).take 8 = leBytes64 (ab0 + 13520#64)
  c248 : (stack.drop 248).take 8 = leBytes64 (ab0 + 22792#64)
  c496 : (stack.drop 496).take 16 = leBytes128 cst430Val
  c512 : (stack.drop 512).take 16 = leBytes128 (dup2x64 (word64OfBytesLE rho 24))
  c528 : (stack.drop 528).take 16 = leBytes128 (dup2x64 (word64OfBytesLE rho 16))
  c544 : (stack.drop 544).take 16 = leBytes128 (dup2x64 (word64OfBytesLE rho 8))
  c560 : (stack.drop 560).take 16 = leBytes128 (dup2x64 (word64OfBytesLE rho 0))


private theorem rowConstsStack_of_preserved {ab0 : BitVec 64} {rho s1 s2 : List (BitVec 8)}
    (hRC : RowConstsStack ab0 rho s1) (hLen : s2.length = 25792)
    (hPres : ∀ i,
      (184 ≤ i ∧ i < 224) ∨ (232 ≤ i ∧ i < 256) ∨ (496 ≤ i ∧ i < 576) →
      s2[i]? = s1[i]?) :
    RowConstsStack ab0 rho s2 := by
  have hSlice : ∀ off l,
      (∀ j < l, (184 ≤ off + j ∧ off + j < 224) ∨ (232 ≤ off + j ∧ off + j < 256) ∨
        (496 ≤ off + j ∧ off + j < 576)) →
      (s2.drop off).take l = (s1.drop off).take l := by
    intro off l hIn
    apply List.ext_getElem?; intro j
    by_cases hj : j < l
    · simp only [List.getElem?_take_of_lt hj, List.getElem?_drop]
      exact hPres (off + j) (hIn j hj)
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  exact {
    len := hLen,
    c184 := by rw [hSlice 184 8 (by omega), hRC.c184],
    c192 := by rw [hSlice 192 16 (by omega), hRC.c192],
    c208 := by rw [hSlice 208 16 (by omega), hRC.c208],
    c232 := by rw [hSlice 232 8 (by omega), hRC.c232],
    c240 := by rw [hSlice 240 8 (by omega), hRC.c240],
    c248 := by rw [hSlice 248 8 (by omega), hRC.c248],
    c496 := by rw [hSlice 496 16 (by omega), hRC.c496],
    c512 := by rw [hSlice 512 16 (by omega), hRC.c512],
    c528 := by rw [hSlice 528 16 (by omega), hRC.c528],
    c544 := by rw [hSlice 544 16 (by omega), hRC.c544],
    c560 := by rw [hSlice 560 16 (by omega), hRC.c560] }

private def decaps768B89ExtArgs (zetasPtr : BitVec 64) (r : Nat) (rcEv : ExtVal := .ptr 1 0) : List ExtVal :=
  [ .val (.int .w64 (BitVec.ofNat 64 r)), .val (.int .w64 544#64), .val (.int .w64 zetasPtr),
    .ptr 0 20843, .ptr 0 21096, .ptr 0 20832, .ptr 0 25856,
    .val (.int .w64 256#64), .ptr 0 19296, .ptr 0 5808, rcEv ]

private def decaps768B89Args (ab0 rcBase zetasPtr : BitVec 64) (r : Nat) : List Val :=
  (decaps768B89ExtArgs zetasPtr r).map (ExtVal.eval (fun | 0 => ab0 | 1 => rcBase | _ => 0#64))

private def rowConstsSlots (rho : List (BitVec 8)) : List (Nat × MemW × ExtVal) :=
  [ (184, .w64, .ptr 0 23832), (232, .w64, .ptr 0 22539),
    (240, .w64, .ptr 0 13520), (248, .w64, .ptr 0 22792),
    (192, .w128, .val (.v128 cst450Val)), (208, .w128, .val (.v128 cst440Val)),
    (496, .w128, .val (.v128 cst430Val)),
    (512, .w128, .val (.v128 (dup2x64 (word64OfBytesLE rho 24)))),
    (528, .w128, .val (.v128 (dup2x64 (word64OfBytesLE rho 16)))),
    (544, .w128, .val (.v128 (dup2x64 (word64OfBytesLE rho 8)))),
    (560, .w128, .val (.v128 (dup2x64 (word64OfBytesLE rho 0)))) ]

private theorem envGetList_extMap (bases : Nat → BitVec 64) (senv : List ExtVal) (vs : List VarId) :
    envGetList (senv.map (ExtVal.eval bases)) vs =
      (vs.map (MlKemV5SymEngine.extEnvGet senv)).map (ExtVal.eval bases) := by
  simp only [envGetList, List.map_map]
  apply List.map_congr_left
  intro v _; simp only [Function.comp, envGet, MlKemV5SymEngine.extEnvGet, List.getD, List.getElem?_map]
  cases senv[v]? <;> rfl

private theorem extBuf_get_slot_ptr64 {bases : Nat → BitVec 64} {eb : ExtBuf} {base : BitVec 64}
    {dq : Dfrac} {bs : List (BitVec 8)} {off b pOff : Nat} {v : BitVec 64}
    (hM : eb.Matches bases (.init base dq bs))
    (hLk : lookupSlot off .w64 eb.slots = some (.ptr b pOff))
    (hv : bases b + BitVec.ofNat 64 pOff = v) :
    (bs.drop off).take 8 = leBytes64 v := by
  subst hv
  have ⟨hFit, hEv⟩ := hM.get_slot hLk
  simp only [ExtVal.Matches] at hEv
  have hEnc := congrArg (Val.encodeLE .w64) hEv
  rw [Val.encodeLE_decodeLE .w64 (by simp; omega)] at hEnc
  exact hEnc

private theorem extBuf_eq_const_of_no_clob {bases : Nat → BitVec 64} {eb : ExtBuf}
    {base : BitVec 64} {dq : Dfrac} {orig out : List (BitVec 8)}
    (hM : eb.Matches bases (.init base dq out))
    (hCb : eb.constBytes = some orig) (hClob : eb.clobbered = [])
    (hLen : orig.length = eb.len) : out = orig := by
  have hSl := hM.get_untouched (qOff := 0) (qLen := eb.len) hCb (by simp [hClob, allDisjoint])
  rcases hM with ⟨_, hEq, hL, _⟩; cases hEq
  rw [List.drop_zero, List.drop_zero, List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at hSl
  exact hSl

private theorem extBuf_pres_of_disj {bases : Nat → BitVec 64} {eb : ExtBuf}
    {base : BitVec 64} {dq : Dfrac} {orig out : List (BitVec 8)}
    (hM : eb.Matches bases (.init base dq out))
    (hCb : eb.constBytes = some orig) (hOrigLen : orig.length = eb.len)
    {i : Nat} (hDisj : i < eb.len → allDisjoint eb.clobbered i 1 = true) :
    out[i]? = orig[i]? := by
  by_cases hi : i < eb.len
  · have hSl := hM.get_untouched (qOff := i) (qLen := 1) hCb (hDisj hi)
    have h1 := congrArg (fun l => l[0]?) hSl
    simpa [List.getElem?_take_of_lt, List.getElem?_drop] using h1
  · rcases hM with ⟨_, hEq, hL, _⟩; cases hEq
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

private theorem allDisjoint_of_rangesInSampleWritten {clob : List (Nat × Nat)}
    (hSW : rangesInSampleWritten clob = true) {i : Nat} (hNot : ¬ sampleWritten i) :
    allDisjoint clob i 1 = true := by
  simp only [allDisjoint, List.all_eq_true]
  intro p hp
  have hP := List.all_eq_true.mp hSW p hp
  simp only [rangeInSampleWritten, disjointRange, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hP ⊢
  unfold sampleWritten at hNot
  rcases hP with ((((((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;>
    omega

private theorem allDisjoint_single_of_range {clob : List (Nat × Nat)} {off len i : Nat}
    (hDisj : allDisjoint clob off len = true) (hlo : off ≤ i) (hhi : i < off + len) :
    allDisjoint clob i 1 = true := by
  simp only [allDisjoint, List.all_eq_true] at hDisj ⊢
  intro p hp
  have hP := hDisj p hp
  simp only [disjointRange, Bool.or_eq_true, Nat.ble_eq] at hP ⊢
  omega

private theorem rowConstsSlots_matches {bases : Nat → BitVec 64} {ab0 : BitVec 64}
    {rho stack : List (BitVec 8)}
    (hB0 : bases 0 = ab0) (hRC : RowConstsStack ab0 rho stack)
    (extra : List (Nat × MemW × ExtVal))
    (hExtra : ∀ off w ev, (off, w, ev) ∈ extra →
      off + w.bytes ≤ stack.length ∧ ev.Matches bases (Val.decodeLE w ((stack.drop off).take w.bytes))) :
    ExtBuf.Matches bases
      { base := ab0, len := 25792, dq := .full, constBytes := some stack, readConst := false,
        slots := extra ++ rowConstsSlots rho }
      (.init ab0 .full stack) := by
  refine ⟨stack, rfl, hRC.len, (show 25792 ≤ 2 ^ 64 by decide), fun _ _ _ h _ => by cases h; rfl,
    fun _ _ h _ _ => by simp at h, ?_⟩
  intro off w ev hMem; dsimp only; rw [← hRC.len]
  simp only [List.mem_append] at hMem
  rcases hMem with hE | hR
  · exact hExtra off w ev hE
  · have hS64 : ∀ o v, o + 8 ≤ 25792 → (stack.drop o).take 8 = leBytes64 v →
        o + (MemW.w64).bytes ≤ stack.length ∧
        (ExtVal.val (.int .w64 v)).Matches bases (Val.decodeLE .w64 ((stack.drop o).take 8)) := by
      intro o v hFit hSl; refine ⟨by rw [hRC.len]; exact hFit, ?_⟩; rw [hSl]
      change Val.decodeLE .w64 (Val.encodeLE .w64 (.int .w64 v)) = _; rw [Val.decodeLE_encodeLE .w64 rfl]
    have hP64 : ∀ o pOff, o + 8 ≤ 25792 → (stack.drop o).take 8 = leBytes64 (ab0 + BitVec.ofNat 64 pOff) →
        o + (MemW.w64).bytes ≤ stack.length ∧
        (ExtVal.ptr 0 pOff).Matches bases (Val.decodeLE .w64 ((stack.drop o).take 8)) := by
      intro o pOff hFit hSl; refine ⟨by rw [hRC.len]; exact hFit, ?_⟩; rw [hSl, ExtVal.Matches, hB0]
      change Val.decodeLE .w64 (Val.encodeLE .w64 (.int .w64 (ab0 + BitVec.ofNat 64 pOff))) = _
      rw [Val.decodeLE_encodeLE .w64 rfl]
    have hS128 : ∀ o v, o + 16 ≤ 25792 → (stack.drop o).take 16 = leBytes128 v →
        o + (MemW.w128).bytes ≤ stack.length ∧
        (ExtVal.val (.v128 v)).Matches bases (Val.decodeLE .w128 ((stack.drop o).take 16)) := by
      intro o v hFit hSl; refine ⟨by rw [hRC.len]; exact hFit, ?_⟩; rw [hSl]
      change Val.decodeLE .w128 (Val.encodeLE .w128 (.v128 v)) = _; rw [Val.decodeLE_encodeLE .w128 rfl]
    simp only [rowConstsSlots, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hR
    rcases hR with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                   ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                   ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact hP64 184 23832 (by decide) hRC.c184
    · exact hP64 232 22539 (by decide) hRC.c232
    · exact hP64 240 13520 (by decide) hRC.c240
    · exact hP64 248 22792 (by decide) hRC.c248
    · exact hS128 192 _ (by decide) hRC.c192
    · exact hS128 208 _ (by decide) hRC.c208
    · exact hS128 496 _ (by decide) hRC.c496
    · exact hS128 512 _ (by decide) hRC.c512
    · exact hS128 528 _ (by decide) hRC.c528
    · exact hS128 544 _ (by decide) hRC.c544
    · exact hS128 560 _ (by decide) hRC.c560

private theorem step_b85_abstract {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp}
    {dkPtr zetasPtr : BitVec 64} {dqDk : Dfrac}
    {dkBs t2Bytes stackIn : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hCalls : Decaps768SampleCallsOk envCtx)
    (hAbAlign : (ab 0).toNat % 16 = 0) (hAbNoWrap : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hDkLen : dkBs.length = 2400) (hStackLen : stackIn.length = 25792)
    (h240 : (stackIn.drop 240).take 8 = leBytes64 (ab 0 + 13520#64))
    (h248 : (stackIn.drop 248).take 8 = leBytes64 (ab 0 + 22792#64))
    (h2080 : (stackIn.drop 2080).take 8 = leBytes64 dkPtr)
    (hT2 : (stackIn.drop 5808).take 512 = t2Bytes)
    {blk85 : V4Block} {av : List VarId} {senv1 senv2 : List ExtVal}
    {ebSt2 ebDk2 eb430' eb450' eb440' : ExtBuf}
    (hBlk : mlkemV5Decaps768_l1.blocks[85]? = some blk85)
    (hOpsEq : blk85.ops = blk85.ops.take 13 ++ [Op.call 0 1 [2, 5, 9]] ++ blk85.ops.drop 14)
    (hTerm : blk85.term = .br 89 av)
    (hSt1 : stepExtOpsFast {}
      (symMapOfBase (fun | 20 => some (.ptr 5 0) | 21 => some (.ptr 2 0) | 22 => some (.ptr 3 0) | 23 => some (.ptr 4 0) | _ => none))
      (allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none))
      (blk85.ops.take 13) [.ptr 0 25856, .ptr 0 20832, .ptr 0 21096, .val (.int .w64 zetasPtr)] [] =
      some (senv1, []))
    (hEx1 : extEnvAllExact senv1 = true)
    (hCallArgs : [2, 5, 9].map (MlKemV5SymEngine.extEnvGet senv1) = [.ptr 0 13008, .ptr 0 5808, .val (.int .w64 512#64)])
    (hSt2 : stepExtOpsFast {}
      (symMapOfBase (fun | 20 => some (.ptr 5 0) | 21 => some (.ptr 2 0) | 22 => some (.ptr 3 0) | 23 => some (.ptr 4 0) | _ => none))
      (allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none))
      (blk85.ops.drop 14) (.ptr 0 13008 :: senv1)
      [{ base := ab 0, len := 25792, dq := .full,
         constBytes := some (updateBytes stackIn 13008 ((stackIn.drop 5808).take 512)), readConst := false,
         slots := [(2080, .w64, .ptr 1 0), (240, .w64, .ptr 0 13520), (248, .w64, .ptr 0 22792)] },
       { base := dkPtr, len := 2400, dq := dqDk, constBytes := some dkBs, readConst := false,
         slots := [(2304, .w128, .val (.v128 (join2x64 (word64OfBytesLE ((dkBs.drop 2304).take 32) 0) (word64OfBytesLE ((dkBs.drop 2304).take 32) 8)))),
                   (2320, .w128, .val (.v128 (join2x64 (word64OfBytesLE ((dkBs.drop 2304).take 32) 16) (word64OfBytesLE ((dkBs.drop 2304).take 32) 24))))] },
       { base := envCtx.symAddr 21, len := 16, dq := .discarded,
         constBytes := some libcrux_ml_kem_cst16_off430Atom.bytes, readConst := false,
         slots := [(0, .w128, .val (.v128 cst430Val))] },
       { base := envCtx.symAddr 22, len := 16, dq := .discarded,
         constBytes := some libcrux_ml_kem_cst16_off450Atom.bytes, readConst := false,
         slots := [(0, .w128, .val (.v128 cst450Val))] },
       { base := envCtx.symAddr 23, len := 16, dq := .discarded,
         constBytes := some libcrux_ml_kem_cst16_off440Atom.bytes, readConst := false,
         slots := [(0, .w128, .val (.v128 cst440Val))] }] =
      some (senv2, [ebSt2, ebDk2, eb430', eb450', eb440']))
    (hEx2 : extEnvAllExact senv2 = true)
    (hAv : av.map (MlKemV5SymEngine.extEnvGet senv2) = decaps768B89ExtArgs zetasPtr 0 (.ptr 5 0))
    (hSt2Base : ebSt2.base = ab 0) (hSt2Dq : ebSt2.dq = .full) (hSt2Len : ebSt2.len = 25792)
    (hSt2Cb : ebSt2.constBytes = some (updateBytes stackIn 13008 ((stackIn.drop 5808).take 512)))
    (hS184 : lookupSlot 184 .w64 ebSt2.slots = some (.ptr 0 23832))
    (hS192 : lookupSlot 192 .w128 ebSt2.slots = some (.val (.v128 cst450Val)))
    (hS208 : lookupSlot 208 .w128 ebSt2.slots = some (.val (.v128 cst440Val)))
    (hS232 : lookupSlot 232 .w64 ebSt2.slots = some (.ptr 0 22539))
    (hS240 : lookupSlot 240 .w64 ebSt2.slots = some (.ptr 0 13520))
    (hS248 : lookupSlot 248 .w64 ebSt2.slots = some (.ptr 0 22792))
    (hS496 : lookupSlot 496 .w128 ebSt2.slots = some (.val (.v128 cst430Val)))
    (hS512 : lookupSlot 512 .w128 ebSt2.slots = some (.val (.v128 (dup2x64 (lane64 (join2x64 (word64OfBytesLE ((dkBs.drop 2304).take 32) 16) (word64OfBytesLE ((dkBs.drop 2304).take 32) 24)) 1)))))
    (hS528 : lookupSlot 528 .w128 ebSt2.slots = some (.val (.v128 (dup2x64 (lane64 (join2x64 (word64OfBytesLE ((dkBs.drop 2304).take 32) 16) (word64OfBytesLE ((dkBs.drop 2304).take 32) 24)) 0)))))
    (hS544 : lookupSlot 544 .w128 ebSt2.slots = some (.val (.v128 (dup2x64 (lane64 (join2x64 (word64OfBytesLE ((dkBs.drop 2304).take 32) 0) (word64OfBytesLE ((dkBs.drop 2304).take 32) 8)) 1)))))
    (hS560 : lookupSlot 560 .w128 ebSt2.slots = some (.val (.v128 (dup2x64 (lane64 (join2x64 (word64OfBytesLE ((dkBs.drop 2304).take 32) 0) (word64OfBytesLE ((dkBs.drop 2304).take 32) 8)) 0)))))
    (hSt2T2 : allDisjoint ebSt2.clobbered 13008 512 = true)
    (hSt2SW : rangesInSampleWritten ebSt2.clobbered = true)
    (hRoEq : ebDk2.base = dkPtr ∧ ebDk2.dq = dqDk ∧ ebDk2.len = 2400 ∧ ebDk2.constBytes = some dkBs ∧ ebDk2.clobbered = [] ∧
      eb430'.base = envCtx.symAddr 21 ∧ eb430'.dq = .discarded ∧ eb430'.len = 16 ∧
      eb430'.constBytes = some libcrux_ml_kem_cst16_off430Atom.bytes ∧ eb430'.clobbered = [] ∧
      eb450'.base = envCtx.symAddr 22 ∧ eb450'.dq = .discarded ∧ eb450'.len = 16 ∧
      eb450'.constBytes = some libcrux_ml_kem_cst16_off450Atom.bytes ∧ eb450'.clobbered = [] ∧
      eb440'.base = envCtx.symAddr 23 ∧ eb440'.dq = .discarded ∧ eb440'.len = 16 ∧
      eb440'.constBytes = some libcrux_ml_kem_cst16_off440Atom.bytes ∧ eb440'.clobbered = [])
    (hCont : ∀ stackOut,
      RowConstsStack (ab 0) ((dkBs.drop 2304).take 32) stackOut →
      (stackOut.drop 13008).take 512 = t2Bytes →
      (∀ i < 25792, ¬ sampleWritten i → stackOut[i]? = stackIn[i]?) →
      (ptsTo (ab 0) .full stackOut ∗ ptsTo dkPtr dqDk dkBs ∗ decaps768SampleRodataSep envCtx ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost
          89 (decaps768B89Args (ab 0) (envCtx.symAddr 20) zetasPtr 0) regs) :
    (ptsTo (ab 0) .full stackIn ∗ ptsTo dkPtr dqDk dkBs ∗ decaps768SampleRodataSep envCtx ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost
        85 (decaps768B85Args (ab 0) zetasPtr) regs := by
  let rho := (dkBs.drop 2304).take 32
  have hRhoLen : rho.length = 32 := by simp [rho, hDkLen]
  let bases : Nat → BitVec 64 := fun
    | 0 => ab 0 | 1 => dkPtr | 2 => envCtx.symAddr 21 | 3 => envCtx.symAddr 22
    | 4 => envCtx.symAddr 23 | 5 => envCtx.symAddr 20 | _ => 0#64
  let symMap := symMapOfBase (fun | 20 => some (.ptr 5 0) | 21 => some (.ptr 2 0) | 22 => some (.ptr 3 0) | 23 => some (.ptr 4 0) | _ => none)
  let allMap := allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none)
  have hSym : ∀ s a ev, symMap s a = some ev → ev.Matches bases (.int .w64 (envCtx.symAddr s + BitVec.ofInt 64 a)) :=
    symMapOfBase_sound (fun s ev h => by split at h <;> cases h <;> simp [ExtVal.Matches, bases])
  have hAll : ∀ sl o ev, allMap sl o = some ev → ev.Matches bases (.int .w64 (ab sl + BitVec.ofInt 64 o)) :=
    allocaMapOfBase_sound (fun sl ev h => by cases sl with | zero => cases h; simp [ExtVal.Matches, bases] | succ _ => cases h)
  refine arm64WpPromotedBlock_kept_enter decaps768V5_sample_keptPlan_valid hBlk ?_
  rw [hOpsEq]; simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc]
  have hArgsRev : (decaps768B85Args (ab 0) zetasPtr).reverse =
      ([ExtVal.ptr 0 25856, .ptr 0 20832, .ptr 0 21096, .val (.int .w64 zetasPtr)]).map (ExtVal.eval bases) := rfl
  rw [hArgsRev]
  refine Entails.trans (show _ ⊢ interpBufMem arm64V4Arch.logic [] ∗ _ by
    simp only [interpBufMem_arm64_nil]; sep_perm) ?_
  refine arm64WpFuncM_of_stepExtOpsFast (bases := bases) (fun _ => hAbAlign)
    (fun _ _ h => by simp at h) hSym hAll rfl hEx1 hSt1 (extBufsMatch_nil _) ?_
  intro m1 hM1; have := extBufsMatch_nil_elim hM1; subst this
  simp only [interpBufMem_arm64_nil, evalPromotedOps, List.cons_append, List.nil_append]
  have hCArgs : envGetList (senv1.map (ExtVal.eval bases)) [2, 5, 9] =
      [.int .w64 (ab 0 + 13008#64), .int .w64 (ab 0 + 5808#64), .int .w64 512#64] := by
    rw [envGetList_extMap, hCallArgs]; rfl
  rw [hCArgs]
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0) .full stackIn ∗
      (ptsTo dkPtr dqDk dkBs ∗ decaps768SampleRodataSep envCtx ∗ F)) ?_
  refine arm64WpFuncM_call_memcpy_stack (hCalls.memcpy_ok ((stackIn.drop 13008).take 512) ((stackIn.drop 5808).take 512))
    (by omega) (by omega) (by omega) (by omega) (Or.inr (by decide)) ?_
  let stack1 := updateBytes stackIn 13008 ((stackIn.drop 5808).take 512)
  have hS1Len : stack1.length = 25792 := by
    rw [updateBytes_length (by simp [hStackLen])]; exact hStackLen
  have hS1Out : ∀ i, ¬(13008 ≤ i ∧ i < 13520) → stack1[i]? = stackIn[i]? := fun i hO =>
    updateBytes_getElem?_outside (by simp [hStackLen]) (by simp [hStackLen]; omega)
  have hS1T2 : (stack1.drop 13008).take 512 = t2Bytes := by
    have h := updateBytes_slice_eq (bs := stackIn) (patch := (stackIn.drop 5808).take 512) (off := 13008) (by simp [hStackLen])
    simp only [List.length_take, List.length_drop, hStackLen, Nat.min_eq_left (by decide : 512 ≤ 25792 - 5808)] at h
    rw [← hT2]; exact h
  have hS1Sl8 : ∀ off, off + 8 ≤ 13008 → (stack1.drop off).take 8 = (stackIn.drop off).take 8 := fun off hOff =>
    list_slice_eq_of_getElem? (fun j h1 h2 => hS1Out j (by omega))
  have hDkSl : ∀ off k0 k1, off = 2304 + 8 * k0 → k1 = k0 + 1 → k1 < 4 →
      (dkBs.drop off).take 16 = leBytes128 (join2x64 (word64OfBytesLE rho (8 * k0)) (word64OfBytesLE rho (8 * k1))) := by
    intro off k0 k1 hOff hK1 hLt
    rw [leBytes128_join2x64,
      AtomSep.Pure.leBytes64_word64OfBytesLE (xs := rho) (off := 8 * k0) (by omega),
      AtomSep.Pure.leBytes64_word64OfBytesLE (xs := rho) (off := 8 * k1) (by omega)]
    apply List.ext_getElem?; intro j
    by_cases hj1 : j < 8
    · rw [List.getElem?_append_left (by simp [hRhoLen]; omega)]
      simp [rho, List.getElem?_take_of_lt hj1, List.getElem?_take_of_lt (by omega : j < 16),
        List.getElem?_take_of_lt (by omega : 8 * k0 + j < 32), List.getElem?_drop, hOff, Nat.add_assoc]
    · by_cases hj2 : j < 16
      · rw [List.getElem?_append_right (by simp [hRhoLen]; omega)]
        have hL8 : ((rho.drop (8 * k0)).take 8).length = 8 := by simp [hRhoLen]; omega
        rw [hL8]
        simp [rho, List.getElem?_take_of_lt (by omega : j - 8 < 8), List.getElem?_take_of_lt hj2,
          List.getElem?_take_of_lt (by omega : 8 * (k0 + 1) + (j - 8) < 32), List.getElem?_drop, hOff, hK1,
          show 2304 + 8 * k0 + j = 2304 + (8 * (k0 + 1) + (j - 8)) by omega]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp [hRhoLen]; omega)]
  have hRoM : ∀ a bs v, bs = leBytes128 v →
      ExtBuf.Matches bases
        { base := a, len := 16, dq := .discarded, constBytes := some bs, readConst := false,
          slots := [(0, .w128, .val (.v128 v))] } (.init a .discarded bs) := by
    intro a bs v hEq; subst hEq
    refine ⟨_, rfl, AtomSep.Pure.leBytes128_length v, (show 16 ≤ 2 ^ 64 by decide),
      (fun _ _ _ h _ => by cases h; rfl), (fun _ _ h _ _ => by cases h), ?_⟩
    intro off w ev hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
    rcases hMem with ⟨rfl, rfl, rfl⟩
    refine ⟨show 0 + 16 ≤ 16 by decide, ?_⟩
    rw [List.drop_zero, List.take_of_length_le (by rw [AtomSep.Pure.leBytes128_length])]
    change Val.decodeLE .w128 (Val.encodeLE .w128 (.v128 v)) = _; rw [Val.decodeLE_encodeLE .w128 rfl]
  have hSt1M : ExtBuf.Matches bases
      { base := ab 0, len := 25792, dq := .full, constBytes := some stack1, readConst := false,
        slots := [(2080, .w64, .ptr 1 0), (240, .w64, .ptr 0 13520), (248, .w64, .ptr 0 22792)] }
      (.init (ab 0) .full stack1) := by
    refine ⟨stack1, rfl, hS1Len, (show 25792 ≤ 2 ^ 64 by decide),
      (fun _ _ _ h _ => by cases h; rfl), (fun _ _ h _ _ => by cases h), ?_⟩
    intro off w ev hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
    rcases hMem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨show 2080 + 8 ≤ 25792 by decide, ?_⟩; rw [hS1Sl8 2080 (by decide), h2080, ExtVal.Matches]
      change Val.decodeLE .w64 (Val.encodeLE .w64 (.int .w64 dkPtr)) = _
      rw [Val.decodeLE_encodeLE .w64 rfl]; simp [bases]
    · refine ⟨show 240 + 8 ≤ 25792 by decide, ?_⟩; rw [hS1Sl8 240 (by decide), h240, ExtVal.Matches]
      change Val.decodeLE .w64 (Val.encodeLE .w64 (.int .w64 (ab 0 + 13520#64))) = _
      rw [Val.decodeLE_encodeLE .w64 rfl]; simp [bases]
    · refine ⟨show 248 + 8 ≤ 25792 by decide, ?_⟩; rw [hS1Sl8 248 (by decide), h248, ExtVal.Matches]
      change Val.decodeLE .w64 (Val.encodeLE .w64 (.int .w64 (ab 0 + 22792#64))) = _
      rw [Val.decodeLE_encodeLE .w64 rfl]; simp [bases]
  have hDkM : ExtBuf.Matches bases
      { base := dkPtr, len := 2400, dq := dqDk, constBytes := some dkBs, readConst := false,
        slots := [(2304, .w128, .val (.v128 (join2x64 (word64OfBytesLE rho 0) (word64OfBytesLE rho 8)))),
                  (2320, .w128, .val (.v128 (join2x64 (word64OfBytesLE rho 16) (word64OfBytesLE rho 24))))] }
      (.init dkPtr dqDk dkBs) := by
    refine ⟨dkBs, rfl, hDkLen, (show 2400 ≤ 2 ^ 64 by decide),
      (fun _ _ _ h _ => by cases h; rfl), (fun _ _ h _ _ => by cases h), ?_⟩
    intro off w ev hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
    rcases hMem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨show 2304 + 16 ≤ 2400 by decide, ?_⟩; rw [hDkSl 2304 0 1 rfl rfl (by decide)]
      change Val.decodeLE .w128 (Val.encodeLE .w128 (.v128 _)) = _; rw [Val.decodeLE_encodeLE .w128 rfl]
    · refine ⟨show 2320 + 16 ≤ 2400 by decide, ?_⟩; rw [hDkSl 2320 2 3 rfl rfl (by decide)]
      change Val.decodeLE .w128 (Val.encodeLE .w128 (.v128 _)) = _; rw [Val.decodeLE_encodeLE .w128 rfl]
  have hMatch1 := extBufsMatch_cons hSt1M (extBufsMatch_cons hDkM
    (extBufsMatch_cons (hRoM (envCtx.symAddr 21) _ _ cst430Atom_bytes_eq)
      (extBufsMatch_cons (hRoM (envCtx.symAddr 22) _ _ cst450Atom_bytes_eq)
        (extBufsMatch_cons (hRoM (envCtx.symAddr 23) _ _ cst440Atom_bytes_eq) (extBufsMatch_nil _)))))
  refine Entails.trans (show _ ⊢ interpBufMem arm64V4Arch.logic
      [.init (ab 0) .full stack1, .init dkPtr dqDk dkBs,
       .init (envCtx.symAddr 21) .discarded libcrux_ml_kem_cst16_off430Atom.bytes,
       .init (envCtx.symAddr 22) .discarded libcrux_ml_kem_cst16_off450Atom.bytes,
       .init (envCtx.symAddr 23) .discarded libcrux_ml_kem_cst16_off440Atom.bytes] ∗
      (ptsTo (envCtx.symAddr 20) .discarded keccakRcAtom.bytes ∗ F) by
    dsimp only [decaps768SampleRodataSep]; simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm) ?_
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
  rw [show Val.int .w64 (ab 0 + 13008#64) = (ExtVal.ptr 0 13008).eval bases from rfl, ← List.map_cons]
  have hDropApp : (blk85.ops.drop 14).map PromotedOp.orig = (blk85.ops.drop 14).map PromotedOp.orig ++ [] := by simp
  rw [hDropApp]
  have hEx1' : extEnvAllExact (.ptr 0 13008 :: senv1) = true := by
    simp [extEnvAllExact, MlKemV5SymEngine.extValIsExact, hEx1]
  refine arm64WpFuncM_of_stepExtOpsFast (bases := bases) (fun _ => hAbAlign)
    (fun i eb h => by match i with | 0 | 1 | 2 | 3 | 4 => cases h; rfl | _ + 5 => simp at h)
    hSym hAll hEx1' hEx2 hSt2 hMatch1 ?_
  intro m2 hM2
  rcases extBufsMatch_cons_elim hM2 with ⟨c0, r0, rfl, hM0, hR0⟩
  rcases extBufsMatch_cons_elim hR0 with ⟨c1, r1, rfl, hM1', hR1⟩
  rcases extBufsMatch_cons_elim hR1 with ⟨c2, r2, rfl, hM2', hR2⟩
  rcases extBufsMatch_cons_elim hR2 with ⟨c3, r3, rfl, hM3', hR3⟩
  rcases extBufsMatch_cons_elim hR3 with ⟨c4, r4, rfl, hM4', hR4⟩
  have := extBufsMatch_nil_elim hR4; subst this
  rcases hRoEq with ⟨hDkB, hDkDq, hDkL, hDkCb, hDkCl, h430B, h430Dq, h430L, h430Cb, h430Cl,
    h450B, h450Dq, h450L, h450Cb, h450Cl, h440B, h440Dq, h440L, h440Cb, h440Cl⟩
  have hM0Copy := hM0
  have hM1Copy := hM1'; have hM2Copy := hM2'; have hM3Copy := hM3'; have hM4Copy := hM4'
  rcases hM0 with ⟨stackOut, hEq0, hOutLen, _, _, _, _⟩
  rcases hM1' with ⟨bsDk, hEq1, _, _, _, _, _⟩
  rcases hM2' with ⟨bs430, hEq2, _, _, _, _, _⟩
  rcases hM3' with ⟨bs450, hEq3, _, _, _, _, _⟩
  rcases hM4' with ⟨bs440, hEq4, _, _, _, _, _⟩
  rw [hSt2Base, hSt2Dq] at hEq0; subst hEq0; rw [hSt2Len] at hOutLen
  rw [hDkB, hDkDq] at hEq1; subst hEq1
  rw [h430B, h430Dq] at hEq2; subst hEq2
  rw [h450B, h450Dq] at hEq3; subst hEq3
  rw [h440B, h440Dq] at hEq4; subst hEq4
  have hEqDk : bsDk = dkBs := extBuf_eq_const_of_no_clob hM1Copy hDkCb hDkCl (by omega)
  have hEq430 : bs430 = libcrux_ml_kem_cst16_off430Atom.bytes :=
    extBuf_eq_const_of_no_clob hM2Copy h430Cb h430Cl (by rw [cst430Atom_bytes_eq, AtomSep.Pure.leBytes128_length, h430L])
  have hEq450 : bs450 = libcrux_ml_kem_cst16_off450Atom.bytes :=
    extBuf_eq_const_of_no_clob hM3Copy h450Cb h450Cl (by rw [cst450Atom_bytes_eq, AtomSep.Pure.leBytes128_length, h450L])
  have hEq440 : bs440 = libcrux_ml_kem_cst16_off440Atom.bytes :=
    extBuf_eq_const_of_no_clob hM4Copy h440Cb h440Cl (by rw [cst440Atom_bytes_eq, AtomSep.Pure.leBytes128_length, h440L])
  subst hEqDk hEq430 hEq450 hEq440
  have hRCOut : RowConstsStack (ab 0) rho stackOut := {
    len := hOutLen
    c184 := extBuf_get_slot_ptr64 hM0Copy hS184 rfl
    c192 := (hM0Copy.get_slot128 hS192).2
    c208 := (hM0Copy.get_slot128 hS208).2
    c232 := extBuf_get_slot_ptr64 hM0Copy hS232 rfl
    c240 := extBuf_get_slot_ptr64 hM0Copy hS240 rfl
    c248 := extBuf_get_slot_ptr64 hM0Copy hS248 rfl
    c496 := (hM0Copy.get_slot128 hS496).2
    c512 := by have h := (hM0Copy.get_slot128 hS512).2; rw [lane64_join2x64_1] at h; exact h
    c528 := by have h := (hM0Copy.get_slot128 hS528).2; rw [lane64_join2x64_lo] at h; exact h
    c544 := by have h := (hM0Copy.get_slot128 hS544).2; rw [lane64_join2x64_1] at h; exact h
    c560 := by have h := (hM0Copy.get_slot128 hS560).2; rw [lane64_join2x64_lo] at h; exact h }
  have hT2Out : (stackOut.drop 13008).take 512 = t2Bytes := by
    rw [← hS1T2]
    exact list_slice_eq_of_getElem? (fun j h1 h2 =>
      extBuf_pres_of_disj hM0Copy hSt2Cb (by rw [hSt2Len]; exact hS1Len) (fun _ => allDisjoint_single_of_range hSt2T2 h1 h2))
  have hPresOut : ∀ i < 25792, ¬ sampleWritten i → stackOut[i]? = stackIn[i]? := fun i hi hNot =>
    (extBuf_pres_of_disj hM0Copy hSt2Cb (by rw [hSt2Len]; exact hS1Len) (fun _ =>
      allDisjoint_of_rangesInSampleWritten hSt2SW hNot)).trans
      (hS1Out i (fun h => hNot (by unfold sampleWritten; omega)))
  simp only [evalPromotedOps, hTerm, evalPromotedTerm, arm64WpFuncM_ret]
  have hAvEval : envGetList (senv2.map (ExtVal.eval bases)) av =
      decaps768B89Args (ab 0) (envCtx.symAddr 20) zetasPtr 0 := by
    rw [envGetList_extMap, hAv]; rfl
  rw [hAvEval]
  refine Entails.trans ?_ (hCont stackOut hRCOut hT2Out hPresOut)
  dsimp only [decaps768SampleRodataSep]
  simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm

private theorem step_b85 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp}
    {dkPtr zetasPtr : BitVec 64} {dqDk : Dfrac}
    {dkBs t2Bytes stackIn : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hCalls : Decaps768SampleCallsOk envCtx)
    (hAbAlign : (ab 0).toNat % 16 = 0) (hAbNoWrap : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hDkLen : dkBs.length = 2400) (hStackLen : stackIn.length = 25792)
    (h240 : (stackIn.drop 240).take 8 = leBytes64 (ab 0 + 13520#64))
    (h248 : (stackIn.drop 248).take 8 = leBytes64 (ab 0 + 22792#64))
    (h2080 : (stackIn.drop 2080).take 8 = leBytes64 dkPtr)
    (hT2 : (stackIn.drop 5808).take 512 = t2Bytes)
    (hCont : ∀ stackOut,
      RowConstsStack (ab 0) ((dkBs.drop 2304).take 32) stackOut →
      (stackOut.drop 13008).take 512 = t2Bytes →
      (∀ i < 25792, ¬ sampleWritten i → stackOut[i]? = stackIn[i]?) →
      (ptsTo (ab 0) .full stackOut ∗ ptsTo dkPtr dqDk dkBs ∗ decaps768SampleRodataSep envCtx ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost
          89 (decaps768B89Args (ab 0) (envCtx.symAddr 20) zetasPtr 0) regs) :
    (ptsTo (ab 0) .full stackIn ∗ ptsTo dkPtr dqDk dkBs ∗ decaps768SampleRodataSep envCtx ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost
        85 (decaps768B85Args (ab 0) zetasPtr) regs := by
  refine step_b85_abstract hCalls hAbAlign hAbNoWrap hDkLen hStackLen h240 h248 h2080 hT2
    rfl (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    hCont


private def shakeInitLane4 (r c0 c1 : Nat) : BitVec 128 :=
  join2x64
    ((BitVec.ofNat 8 r).zeroExtend 64 ||| ((BitVec.ofNat 8 c0).zeroExtend 64 <<< 8) ||| 0x00000000001f0000#64)
    ((BitVec.ofNat 8 r).zeroExtend 64 ||| ((BitVec.ofNat 8 c1).zeroExtend 64 <<< 8) ||| 0x00000000001f0000#64)


private def b90ExtArgs (zetasPtr : BitVec 64) (rho : List (BitVec 8)) (r : Nat) : List ExtVal :=
  let laneEv : Nat → ExtVal := fun l =>
    if l < 4 then .val (.v128 (dup2x64 (word64OfBytesLE rho (8 * l))))
    else if l == 4 then .val (.v128 (shakeInitLane4 r 0 1))
    else if l == 20 then .val (.v128 (join2x64 0x8000000000000000#64 0x8000000000000000#64))
    else .val (.v128 0#128)
  let scEv : Nat → ExtVal := fun
    | 1 => .val (.int .w64 544#64) | 2 => .val (.int .w64 zetasPtr)
    | 3 => .ptr 0 20843 | 4 => .ptr 0 21096 | 5 => .ptr 0 20832 | 6 => .ptr 0 25856
    | 8 => .val (.int .w64 (BitVec.ofNat 64 r)) | 9 => .val (.int .w64 256#64)
    | 10 => .ptr 0 19296 | 15 => .ptr 0 5808 | _ => .val (.int .w64 0#64)
  keccakSpec_b90.inParams.map fun
    | .rcPtr => .ptr 1 0
    | .rnd => .val (.int .w64 0#64)
    | .sc k => scEv k
    | .lane l => laneEv l

private def b90InArgs (ab0 rcBase zetasPtr : BitVec 64) (rho : List (BitVec 8)) (r : Nat) : List Val :=
  (b90ExtArgs zetasPtr rho r).map (ExtVal.eval (fun | 0 => ab0 | 1 => rcBase | _ => 0#64))

private theorem step_b89_abstract {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp}
    {zetasPtr : BitVec 64} {rho stackIn : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (r : Nat) (hCalls : Decaps768SampleCallsOk envCtx)
    (hAbAlign : (ab 0).toNat % 16 = 0) (hAbNoWrap : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hRC : RowConstsStack (ab 0) rho stackIn)
    {blk89 : V4Block} {av : List VarId} {senv1 senv2 : List ExtVal} {eb1 : ExtBuf}
    {eb2 : List (BitVec 8) → ExtBuf}
    (hBlk : mlkemV5Decaps768_l1.blocks[89]? = some blk89)
    (hOpsEq : blk89.ops = blk89.ops.take 17 ++ [Op.call 1 1 [7, 9, 5]] ++ blk89.ops.drop 18)
    (hTerm : blk89.term = .br 90 av)
    (hSt1 : stepExtOpsFast {} (symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none))
      (allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none)) (blk89.ops.take 17)
      (decaps768B89ExtArgs zetasPtr r).reverse
      [{ base := ab 0, len := 25792, dq := .full, constBytes := some stackIn, readConst := false,
         slots := [] ++ rowConstsSlots rho }] = some (senv1, [eb1]))
    (hEx1 : extEnvAllExact senv1 = true)
    (hCallArgs : [7, 9, 5].map (MlKemV5SymEngine.extEnvGet senv1) =
      [.ptr 0 5808, .val (.int .w64 0#64), .val (.int .w64 1632#64)])
    (hEb1Base : eb1.base = ab 0) (hEb1Dq : eb1.dq = .full) (hEb1Len : eb1.len = 25792)
    (hEb1Cb : eb1.constBytes = some stackIn)
    (hEb1Z01 : lookupSlot 19296 .w128 eb1.slots = some (.val (.v128 0#128)))
    (hEb1Z2 : lookupSlot 19312 .w64 eb1.slots = some (.val (.int .w64 0#64)))
    (hEb1RC : allDisjoint eb1.clobbered 0 608 = true)
    (hEb1A : allDisjoint eb1.clobbered 13008 5120 = true)
    (hEb1SW : rangesInSampleWritten eb1.clobbered = true)
    (hSt2 : ∀ stack2, stepExtOpsFast {} (symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none))
      (allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none)) (blk89.ops.drop 18)
      (.ptr 0 5808 :: senv1)
      [{ base := ab 0, len := 25792, dq := .full, constBytes := some stack2, readConst := false,
         slots := [(19296, .w128, .val (.v128 0#128)), (19312, .w64, .val (.int .w64 0#64))] ++ rowConstsSlots rho }] =
      some (senv2, [eb2 stack2]))
    (hEx2 : extEnvAllExact senv2 = true)
    (hAv : av.map (MlKemV5SymEngine.extEnvGet senv2) = b90ExtArgs zetasPtr rho r)
    (hEb2Base : ∀ s2, (eb2 s2).base = ab 0) (hEb2Dq : ∀ s2, (eb2 s2).dq = .full)
    (hEb2Len : ∀ s2, (eb2 s2).len = 25792) (hEb2Cb : ∀ s2, (eb2 s2).constBytes = some s2)
    (hEb2Z01 : ∀ s2, lookupSlot 19296 .w128 (eb2 s2).slots = some (.val (.v128 0#128)))
    (hEb2Z2 : ∀ s2, lookupSlot 19312 .w64 (eb2 s2).slots = some (.val (.int .w64 0#64)))
    (hEb2_2336 : ∀ s2, lookupSlot 2336 .w128 (eb2 s2).slots = some (.val (.v128 (shakeInitLane4 r 0 1))))
    (hEb2_1824 : ∀ s2, lookupSlot 1824 .w128 (eb2 s2).slots = some (.val (.v128 0#128)))
    (hEb2_1984 : ∀ s2, lookupSlot 1984 .w128 (eb2 s2).slots = some (.val (.v128 0#128)))
    (hEb2_2288 : ∀ s2, lookupSlot 2288 .w128 (eb2 s2).slots = some (.val (.v128 (BitVec.ofNat 128 r))))
    (hEb2RC : ∀ s2, allDisjoint (eb2 s2).clobbered 0 608 = true)
    (hEb2Zero : ∀ s2, allDisjoint (eb2 s2).clobbered 5808 1632 = true)
    (hEb2A : ∀ s2, allDisjoint (eb2 s2).clobbered 13008 5120 = true)
    (hEb2SW : ∀ s2, rangesInSampleWritten (eb2 s2).clobbered = true)
    (hCont : ∀ stackOut,
      RowConstsStack (ab 0) rho stackOut →
      (stackOut.drop 19296).take 8 = leBytes64 0#64 →
      (stackOut.drop 19304).take 8 = leBytes64 0#64 →
      (stackOut.drop 19312).take 8 = leBytes64 0#64 →
      (stackOut.drop 2336).take 16 = leBytes128 (shakeInitLane4 r 0 1) →
      (stackOut.drop 1824).take 16 = leBytes128 0#128 →
      (stackOut.drop 1984).take 16 = leBytes128 0#128 →
      (stackOut.drop 2288).take 16 = leBytes128 (BitVec.ofNat 128 r) →
      (stackOut.drop 5808).take 1632 = List.replicate 1632 0#8 →
      (∀ i, 13008 ≤ i → i < 18128 → stackOut[i]? = stackIn[i]?) →
      (∀ i < 25792, ¬ sampleWritten i → stackOut[i]? = stackIn[i]?) →
      (ptsTo (ab 0) .full stackOut ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost
          90 (b90InArgs (ab 0) (envCtx.symAddr 20) zetasPtr rho r) regs) :
    (ptsTo (ab 0) .full stackIn ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost
        89 (decaps768B89Args (ab 0) (envCtx.symAddr 20) zetasPtr r) regs := by
  let bases : Nat → BitVec 64 := fun | 0 => ab 0 | 1 => envCtx.symAddr 20 | _ => 0#64
  let symMap := symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none)
  let allMap := allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none)
  have hSym : ∀ s a ev, symMap s a = some ev → ev.Matches bases (.int .w64 (envCtx.symAddr s + BitVec.ofInt 64 a)) :=
    symMapOfBase_sound (fun s ev h => by split at h <;> cases h; simp [ExtVal.Matches, bases])
  have hAll : ∀ sl o ev, allMap sl o = some ev → ev.Matches bases (.int .w64 (ab sl + BitVec.ofInt 64 o)) :=
    allocaMapOfBase_sound (fun sl ev h => by cases sl with | zero => cases h; simp [ExtVal.Matches, bases] | succ _ => cases h)
  refine arm64WpPromotedBlock_kept_enter decaps768V5_sample_keptPlan_valid hBlk ?_
  rw [hOpsEq]; simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc]
  have hArgsRev : (decaps768B89Args (ab 0) (envCtx.symAddr 20) zetasPtr r).reverse =
      (decaps768B89ExtArgs zetasPtr r).reverse.map (ExtVal.eval bases) := by
    simp [decaps768B89Args, List.map_reverse, bases]
  rw [hArgsRev]
  refine Entails.trans (show _ ⊢ interpBufMem arm64V4Arch.logic [.init (ab 0) .full stackIn] ∗ F by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm) ?_
  have hM0 := rowConstsSlots_matches (bases := bases) rfl hRC [] (fun _ _ _ h => by cases h)
  have hEx0 : extEnvAllExact (decaps768B89ExtArgs zetasPtr r).reverse = true := by
    simp [decaps768B89ExtArgs, extEnvAllExact, MlKemV5SymEngine.extValIsExact]
  refine arm64WpFuncM_of_stepExtOpsFast (bases := bases) (fun _ => hAbAlign)
    (fun i eb h => by match i with | 0 => cases h; rfl | _ + 1 => simp at h)
    hSym hAll hEx0 hEx1 hSt1 (extBufsMatch_cons hM0 (extBufsMatch_nil _)) ?_
  intro m1 hM1
  rcases extBufsMatch_cons_elim hM1 with ⟨c1, r1, rfl, hMc1, hMr1⟩
  have := extBufsMatch_nil_elim hMr1; subst this
  have hMc1Copy := hMc1
  rcases hMc1 with ⟨stack1, hEq1, hLen1, _, _, _, _⟩
  rw [hEb1Base, hEb1Dq] at hEq1; subst hEq1; rw [hEb1Len] at hLen1
  have hP1A : ∀ i, 13008 ≤ i → i < 18128 → stack1[i]? = stackIn[i]? := fun i h1 h2 =>
    extBuf_pres_of_disj hMc1Copy hEb1Cb (by rw [hEb1Len]; exact hRC.len) (fun _ => allDisjoint_single_of_range hEb1A h1 h2)
  have hP1SW : ∀ i < 25792, ¬ sampleWritten i → stack1[i]? = stackIn[i]? := fun i _ hNot =>
    extBuf_pres_of_disj hMc1Copy hEb1Cb (by rw [hEb1Len]; exact hRC.len) (fun _ => allDisjoint_of_rangesInSampleWritten hEb1SW hNot)
  have hRC1 : RowConstsStack (ab 0) rho stack1 :=
    rowConstsStack_of_preserved hRC hLen1 (fun i hi =>
      extBuf_pres_of_disj hMc1Copy hEb1Cb (by rw [hEb1Len]; exact hRC.len)
        (fun _ => allDisjoint_single_of_range hEb1RC (by omega) (by omega)))
  have hZ1_01 := (hMc1Copy.get_slot128 hEb1Z01).2
  have hZ1_2 := (hMc1Copy.get_slot64 hEb1Z2).2
  simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, evalPromotedOps, List.cons_append, List.nil_append]
  have hCArgs : envGetList (senv1.map (ExtVal.eval bases)) [7, 9, 5] =
      [.int .w64 (ab 0 + 5808#64), .int .w64 0#64, .int .w64 1632#64] := by
    rw [envGetList_extMap, hCallArgs]; rfl
  rw [hCArgs]
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0) .full stack1 ∗ F) ?_
  refine arm64WpFuncM_call_memset_stack (hCalls.memset_ok ((stack1.drop 5808).take 1632))
    (by omega) (by omega) (by omega) ?_
  let stack2 := updateBytes stack1 5808 (List.replicate 1632 0#8)
  have hLen2 : stack2.length = 25792 := by
    rw [updateBytes_length (by rw [List.length_replicate, hLen1]; omega)]; exact hLen1
  have hS2Out : ∀ i, ¬(5808 ≤ i ∧ i < 7440) → stack2[i]? = stack1[i]? := fun i hO =>
    updateBytes_getElem?_outside (by rw [List.length_replicate, hLen1]; omega)
      (by rw [List.length_replicate]; omega)
  have hS2Zero : (stack2.drop 5808).take 1632 = List.replicate 1632 0#8 := by
    have h := updateBytes_slice_eq (bs := stack1) (patch := List.replicate 1632 0#8) (off := 5808)
      (by rw [List.length_replicate, hLen1]; omega)
    rw [List.length_replicate] at h; exact h
  have hRC2 : RowConstsStack (ab 0) rho stack2 :=
    rowConstsStack_of_preserved hRC1 hLen2 (fun i hi => hS2Out i (by omega))
  have hM2In := rowConstsSlots_matches (bases := bases) rfl hRC2
    [(19296, .w128, .val (.v128 0#128)), (19312, .w64, .val (.int .w64 0#64))] (by
    intro off w ev hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
    rcases hMem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨by rw [hLen2]; decide, ?_⟩
      rw [list_slice_eq_of_getElem? (fun j h1 h2 => hS2Out j (by omega)), hZ1_01]
      exact Val.decodeLE_encodeLE .w128 rfl
    · refine ⟨by rw [hLen2]; decide, ?_⟩
      rw [list_slice_eq_of_getElem? (fun j h1 h2 => hS2Out j (by omega)), hZ1_2]
      exact Val.decodeLE_encodeLE .w64 rfl)
  refine Entails.trans (show _ ⊢ interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack2] ∗ F by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm) ?_
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
  rw [show Val.int .w64 (ab 0 + 5808#64) = (ExtVal.ptr 0 5808).eval bases from rfl, ← List.map_cons]
  have hDropApp : (blk89.ops.drop 18).map PromotedOp.orig = (blk89.ops.drop 18).map PromotedOp.orig ++ [] := by simp
  rw [hDropApp]
  have hEx1' : extEnvAllExact (.ptr 0 5808 :: senv1) = true := by
    simp [extEnvAllExact, MlKemV5SymEngine.extValIsExact, hEx1]
  refine arm64WpFuncM_of_stepExtOpsFast (bases := bases) (fun _ => hAbAlign)
    (fun i eb h => by match i with | 0 => cases h; rfl | _ + 1 => simp at h)
    hSym hAll hEx1' hEx2 (hSt2 stack2) (extBufsMatch_cons hM2In (extBufsMatch_nil _)) ?_
  intro m2 hM2
  rcases extBufsMatch_cons_elim hM2 with ⟨c2, r2, rfl, hMc2, hMr2⟩
  have := extBufsMatch_nil_elim hMr2; subst this
  have hMc2Copy := hMc2
  rcases hMc2 with ⟨stackOut, hEq2, hOutLen, _, _, _, _⟩
  rw [hEb2Base stack2, hEb2Dq stack2] at hEq2; subst hEq2; rw [hEb2Len stack2] at hOutLen
  have hRCOut : RowConstsStack (ab 0) rho stackOut :=
    rowConstsStack_of_preserved hRC2 hOutLen (fun i hi =>
      extBuf_pres_of_disj hMc2Copy (hEb2Cb stack2) (by rw [hEb2Len stack2]; exact hLen2)
        (fun _ => allDisjoint_single_of_range (hEb2RC stack2) (by omega) (by omega)))
  have hOutZero : (stackOut.drop 5808).take 1632 = List.replicate 1632 0#8 := by
    rw [← hS2Zero]
    exact list_slice_eq_of_getElem? (fun j h1 h2 =>
      extBuf_pres_of_disj hMc2Copy (hEb2Cb stack2) (by rw [hEb2Len stack2]; exact hLen2)
        (fun _ => allDisjoint_single_of_range (hEb2Zero stack2) h1 h2))
  have hOutA : ∀ i, 13008 ≤ i → i < 18128 → stackOut[i]? = stackIn[i]? := fun i h1 h2 =>
    (extBuf_pres_of_disj hMc2Copy (hEb2Cb stack2) (by rw [hEb2Len stack2]; exact hLen2)
      (fun _ => allDisjoint_single_of_range (hEb2A stack2) h1 h2)).trans
      ((hS2Out i (by omega)).trans (hP1A i h1 h2))
  have hOutSW : ∀ i < 25792, ¬ sampleWritten i → stackOut[i]? = stackIn[i]? := fun i hi hNot =>
    (extBuf_pres_of_disj hMc2Copy (hEb2Cb stack2) (by rw [hEb2Len stack2]; exact hLen2)
      (fun _ => allDisjoint_of_rangesInSampleWritten (hEb2SW stack2) hNot)).trans
      ((hS2Out i (fun h => hNot (by unfold sampleWritten; omega))).trans (hP1SW i hi hNot))
  have hOutZ01 : (stackOut.drop 19296).take 16 = leBytes128 0#128 := (hMc2Copy.get_slot128 (hEb2Z01 stack2)).2
  have hOutZ0 : (stackOut.drop 19296).take 8 = leBytes64 0#64 := by
    have h := MlKemV5SymEngine.slice_of_slice (bs := stackOut) (o1 := 19296) (l1 := 16) (o2 := 0) (l2 := 8) (by decide)
    rw [Nat.add_zero] at h; rw [← h, hOutZ01]; decide
  have hOutZ1 : (stackOut.drop 19304).take 8 = leBytes64 0#64 := by
    have h := MlKemV5SymEngine.slice_of_slice (bs := stackOut) (o1 := 19296) (l1 := 16) (o2 := 8) (l2 := 8) (by decide)
    rw [← h, hOutZ01]; decide
  simp only [evalPromotedOps, hTerm, evalPromotedTerm, arm64WpFuncM_ret]
  have hAvEval : envGetList (senv2.map (ExtVal.eval bases)) av =
      b90InArgs (ab 0) (envCtx.symAddr 20) zetasPtr rho r := by
    rw [envGetList_extMap, hAv]; rfl
  rw [hAvEval]
  refine Entails.trans ?_ (hCont stackOut hRCOut
    hOutZ0 hOutZ1 (hMc2Copy.get_slot64 (hEb2Z2 stack2)).2
    (hMc2Copy.get_slot128 (hEb2_2336 stack2)).2
    (hMc2Copy.get_slot128 (hEb2_1824 stack2)).2
    (hMc2Copy.get_slot128 (hEb2_1984 stack2)).2
    (hMc2Copy.get_slot128 (hEb2_2288 stack2)).2
    hOutZero hOutA hOutSW)
  simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm

private theorem step_b89 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp}
    {zetasPtr : BitVec 64} {rho stackIn : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    {r : Nat} (hr : r < 3)
    (hCalls : Decaps768SampleCallsOk envCtx)
    (hAbAlign : (ab 0).toNat % 16 = 0) (hAbNoWrap : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hRC : RowConstsStack (ab 0) rho stackIn)
    (hCont : ∀ stackOut,
      RowConstsStack (ab 0) rho stackOut →
      (stackOut.drop 19296).take 8 = leBytes64 0#64 →
      (stackOut.drop 19304).take 8 = leBytes64 0#64 →
      (stackOut.drop 19312).take 8 = leBytes64 0#64 →
      (stackOut.drop 2336).take 16 = leBytes128 (shakeInitLane4 r 0 1) →
      (stackOut.drop 1824).take 16 = leBytes128 0#128 →
      (stackOut.drop 1984).take 16 = leBytes128 0#128 →
      (stackOut.drop 2288).take 16 = leBytes128 (BitVec.ofNat 128 r) →
      (stackOut.drop 5808).take 1632 = List.replicate 1632 0#8 →
      (∀ i, 13008 ≤ i → i < 18128 → stackOut[i]? = stackIn[i]?) →
      (∀ i < 25792, ¬ sampleWritten i → stackOut[i]? = stackIn[i]?) →
      (ptsTo (ab 0) .full stackOut ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost
          90 (b90InArgs (ab 0) (envCtx.symAddr 20) zetasPtr rho r) regs) :
    (ptsTo (ab 0) .full stackIn ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost
        89 (decaps768B89Args (ab 0) (envCtx.symAddr 20) zetasPtr r) regs := by
  have hR3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hR3 with rfl | rfl | rfl <;>
    exact step_b89_abstract _ hCalls hAbAlign hAbNoWrap hRC
      rfl (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun _ => rfl) rfl (by simp only [b90ExtArgs, keccakSpec_b90, List.map, MlKemV5SymEngine.extEnvGet,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, BitVec.or_self]; rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hCont

/-- The 23 16-byte stack spill slots live across `b169` (`A` lanes: 6 slots; `B` lanes: 17 slots). -/
private def b169ASpills : List (Nat × Nat) :=
  [(1232, 20), (1296, 16), (1312, 17), (1376, 15), (1392, 6), (2144, 2)]

private def b169BSpills : List (Nat × Nat) :=
  [(1424, 21), (1440, 22), (1584, 15), (1600, 10), (1680, 16), (1696, 11), (1744, 13),
   (1856, 17), (1888, 6), (2064, 4), (2080, 19), (2128, 2), (2176, 8), (2192, 14),
   (2256, 24), (2272, 9), (2352, 3)]

/-- The 5 extra 16-byte stack spill slots live from `b126` into `b164..b167`. -/
private def b164ExtraASpills : List (Nat × Nat) :=
  [(1408, 21), (2016, 22), (2304, 23), (2320, 24)]

private def b164ExtraBSpills : List (Nat × Nat) :=
  [(2288, 23)]


private def LiveSpillsStack (st0 st1 st2 : KeccakState) (extra : Bool) (stack : List (BitVec 8)) : Prop :=
  (∀ p ∈ b169ASpills, (stack.drop p.1).take 16 = leBytes128 (dualLane st0 st1 p.2)) ∧
  (∀ p ∈ b169BSpills, (stack.drop p.1).take 16 = leBytes128 (dualLane st2 st2 p.2)) ∧
  (extra = true →
    (∀ p ∈ b164ExtraASpills, (stack.drop p.1).take 16 = leBytes128 (dualLane st0 st1 p.2)) ∧
    (∀ p ∈ b164ExtraBSpills, (stack.drop p.1).take 16 = leBytes128 (dualLane st2 st2 p.2)))


private theorem slice504_of_three_168 {bs s0 s1 s2 : List (BitVec 8)} {off : Nat}
    (hFit : off + 504 ≤ bs.length)
    (h0 : (bs.drop off).take 168 = s0)
    (h1 : (bs.drop (off + 168)).take 168 = s1)
    (h2 : (bs.drop (off + 336)).take 168 = s2) :
    (bs.drop off).take 504 = s0 ++ s1 ++ s2 := by
  have hL0 : s0.length = 168 := by rw [← h0]; simp; omega
  have hL1 : s1.length = 168 := by rw [← h1]; simp; omega
  have hL2 : s2.length = 168 := by rw [← h2]; simp; omega
  rw [← h0, ← h1, ← h2]
  apply List.ext_getElem?; intro j
  by_cases hj1 : j < 168
  · rw [List.append_assoc, List.getElem?_append_left (by simp; omega)]
    simp [List.getElem?_take_of_lt hj1, List.getElem?_take_of_lt (by omega : j < 504), List.getElem?_drop]
  · by_cases hj2 : j < 336
    · rw [List.append_assoc, List.getElem?_append_right (by simp; omega),
        List.getElem?_append_left (by simp; omega)]
      have hLen0 : ((bs.drop off).take 168).length = 168 := by simp; omega
      rw [hLen0]
      simp [List.getElem?_take_of_lt (by omega : j - 168 < 168),
        List.getElem?_take_of_lt (by omega : j < 504), List.getElem?_drop,
        show off + 168 + (j - 168) = off + j by omega]
    · by_cases hj3 : j < 504
      · rw [List.append_assoc, List.getElem?_append_right (by simp; omega),
          List.getElem?_append_right (by simp; omega)]
        have hLen0 : ((bs.drop off).take 168).length = 168 := by simp; omega
        have hLen1 : ((bs.drop (off + 168)).take 168).length = 168 := by simp; omega
        rw [hLen0, hLen1]
        simp [List.getElem?_take_of_lt (by omega : j - 168 - 168 < 168),
          List.getElem?_take_of_lt hj3, List.getElem?_drop,
          show off + 336 + (j - 168 - 168) = off + j by omega]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

private def rowKeccakState (rho : List (BitVec 8)) (r c k : Nat) : KeccakState :=
  CryptoGames.SHA3.keccakPermuteN k
    (CryptoGames.SHA3.keccakAbsorb 21 0x1f#8 (rho ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 c]))

private theorem rowKeccakState_0 {rho : List (BitVec 8)} (hrho : rho.length = 32) (r c : Nat) :
    rowKeccakState rho r c 0 =
      keccakF1600 (SampleNttLoopDefs.shake128InitState rho (BitVec.ofNat 8 r) (BitVec.ofNat 8 c)) := by
  simp [rowKeccakState, CryptoGames.SHA3.keccakPermuteN,
    SampleNttLoopDefs.keccakAbsorb_shake128_seed34 hrho]

private theorem rowKeccakState_succ (rho : List (BitVec 8)) (r c k : Nat) :
    rowKeccakState rho r c (k + 1) = keccakF1600 (rowKeccakState rho r c k) := by
  unfold rowKeccakState
  exact LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.keccakPermuteN_succ_right _ _

private def b126ExtArgs (zetasPtr : BitVec 64) (r col : Nat)
    (stA0 stA1 stB : KeccakState) : List ExtVal :=
  [ .val (.int .w64 (BitVec.ofNat 64 (r + 1))), .val (.int .w64 (BitVec.ofNat 64 col)),
    .val (.int .w64 544#64), .val (.int .w64 zetasPtr),
    .ptr 0 20843, .ptr 0 21096, .ptr 0 20832, .ptr 0 25856,
    .val (.v128 (dualLane stB stB 1)), .val (.v128 (dualLane stB stB 7)),
    .ptr 0 (22539 + 504 * col), .val (.int .w64 (BitVec.ofNat 64 r)),
    .val (.int .w64 256#64), .ptr 0 19296,
    .val (.v128 (dualLane stB stB 12)), .val (.v128 (dualLane stA0 stA1 14)),
    .val (.v128 (dualLane stA0 stA1 8)), .val (.v128 (dualLane stA0 stA1 3)),
    .val (.v128 (dualLane stA0 stA1 12)), .ptr 0 5808,
    .val (.v128 (dualLane stB stB 5)), .ptr 1 0,
    .val (.v128 (dualLane stB stB 18)), .val (.v128 (dualLane stB stB 0)),
    .val (.v128 (dualLane stA0 stA1 10)), .val (.v128 (dualLane stA0 stA1 9)),
    .val (.v128 (dualLane stA0 stA1 11)), .val (.v128 (dualLane stA0 stA1 4)),
    .val (.v128 (dualLane stA0 stA1 18)), .val (.v128 (dualLane stA0 stA1 19)),
    .val (.v128 (dualLane stA0 stA1 0)), .val (.v128 (dualLane stB stB 20)),
    .val (.v128 (dualLane stA0 stA1 13)), .val (.v128 (dualLane stA0 stA1 7)),
    .val (.v128 (dualLane stA0 stA1 5)), .val (.v128 (dualLane stA0 stA1 1)) ]

private def b164ExtArgs (zetasPtr : BitVec 64) (r : Nat)
    (stA0 stA1 stB : KeccakState) : List ExtVal :=
  [ .val (.int .w64 (BitVec.ofNat 64 (r + 1))), .val (.int .w64 544#64), .val (.int .w64 zetasPtr),
    .ptr 0 20843, .ptr 0 21096, .ptr 0 20832, .ptr 0 25856,
    .val (.v128 (dualLane stB stB 1)), .val (.v128 (dualLane stB stB 7)),
    .val (.int .w64 (BitVec.ofNat 64 r)), .val (.int .w64 256#64), .ptr 0 19296,
    .val (.v128 (dualLane stB stB 12)), .val (.v128 (dualLane stA0 stA1 14)),
    .val (.v128 (dualLane stA0 stA1 8)), .val (.v128 (dualLane stA0 stA1 3)),
    .val (.v128 (dualLane stA0 stA1 12)), .ptr 0 5808,
    .val (.v128 (dualLane stB stB 5)), .ptr 1 0,
    .val (.v128 (dualLane stB stB 18)), .val (.v128 (dualLane stB stB 0)),
    .val (.v128 (dualLane stA0 stA1 10)), .val (.v128 (dualLane stA0 stA1 9)),
    .val (.v128 (dualLane stA0 stA1 11)), .val (.v128 (dualLane stA0 stA1 4)),
    .val (.v128 (dualLane stA0 stA1 18)), .val (.v128 (dualLane stA0 stA1 19)),
    .val (.v128 (dualLane stA0 stA1 0)), .val (.v128 (dualLane stB stB 20)),
    .val (.v128 (dualLane stA0 stA1 13)), .val (.v128 (dualLane stA0 stA1 7)),
    .val (.v128 (dualLane stA0 stA1 5)), .val (.v128 (dualLane stA0 stA1 1)) ]

private def b183ExtArgs (zetasPtr : BitVec 64) (r col : Nat) (stB : KeccakState) : List ExtVal :=
  [ .val (.int .w64 (BitVec.ofNat 64 (r + 1))), .ptr 0 (20843 + 168 * col),
    .val (.int .w64 544#64), .val (.int .w64 zetasPtr),
    .ptr 0 20843, .ptr 0 21096, .ptr 0 20832, .ptr 0 25856,
    .val (.v128 (dualLane stB stB 9)), .val (.v128 (dualLane stB stB 1)),
    .val (.int .w64 (BitVec.ofNat 64 r)), .val (.int .w64 256#64), .ptr 0 19296,
    .val (.v128 (dualLane stB stB 12)), .val (.v128 (dualLane stB stB 6)),
    .val (.v128 (dualLane stB stB 14)), .val (.v128 (dualLane stB stB 24)),
    .ptr 0 5808, .val (.int .w64 (BitVec.ofNat 64 col)),
    .val (.v128 (dualLane stB stB 5)), .ptr 1 0,
    .val (.v128 (dualLane stB stB 4)), .val (.v128 (dualLane stB stB 20)),
    .val (.v128 (dualLane stB stB 21)), .val (.v128 (dualLane stB stB 13)),
    .val (.v128 (dualLane stB stB 11)), .val (.v128 (dualLane stB stB 18)),
    .val (.v128 (dualLane stB stB 7)), .val (.v128 (dualLane stB stB 23)),
    .val (.v128 (dualLane stB stB 0)), .val (.v128 (dualLane stB stB 17)),
    .val (.v128 (dualLane stB stB 16)), .val (.v128 (dualLane stB stB 22)),
    .val (.v128 (dualLane stB stB 8)) ]

private def b221ExtArgs (zetasPtr : BitVec 64) (r : Nat) (stB : KeccakState) : List ExtVal :=
  [ .val (.int .w64 (BitVec.ofNat 64 (r + 1))), .val (.int .w64 544#64), .val (.int .w64 zetasPtr),
    .ptr 0 20843, .ptr 0 21096, .ptr 0 20832, .ptr 0 25856,
    .val (.v128 (dualLane stB stB 9)), .val (.v128 (dualLane stB stB 1)),
    .val (.int .w64 (BitVec.ofNat 64 r)), .val (.int .w64 256#64), .ptr 0 19296,
    .val (.v128 (dualLane stB stB 12)), .val (.v128 (dualLane stB stB 6)),
    .val (.v128 (dualLane stB stB 14)), .val (.v128 (dualLane stB stB 24)),
    .ptr 0 5808, .val (.v128 (dualLane stB stB 5)), .ptr 1 0,
    .val (.v128 (dualLane stB stB 4)), .val (.v128 (dualLane stB stB 20)),
    .val (.v128 (dualLane stB stB 21)), .val (.v128 (dualLane stB stB 13)),
    .val (.v128 (dualLane stB stB 11)), .val (.v128 (dualLane stB stB 18)),
    .val (.v128 (dualLane stB stB 7)), .val (.v128 (dualLane stB stB 23)),
    .val (.v128 (dualLane stB stB 0)), .val (.v128 (dualLane stB stB 17)),
    .val (.v128 (dualLane stB stB 16)), .val (.v128 (dualLane stB stB 22)),
    .val (.v128 (dualLane stB stB 8)) ]

/-- Unified single-column rejection loop driver (`b126..b125` init AND `b183..b182` refill) over `ExtBuf`. -/

private def b169ExtArgs (zetasPtr : BitVec 64) (r : Nat)
    (stA0 stA1 stB : KeccakState) : List ExtVal :=
  [ .val (.int .w64 (BitVec.ofNat 64 (r + 1))), .val (.int .w64 544#64), .val (.int .w64 zetasPtr),
    .ptr 0 20843, .ptr 0 21096, .ptr 0 20832, .ptr 0 25856,
    .val (.v128 (dualLane stA0 stA1 24)), .val (.v128 (dualLane stB stB 1)), .val (.v128 (dualLane stB stB 7)),
    .val (.int .w64 (BitVec.ofNat 64 r)), .val (.int .w64 256#64), .ptr 0 19296,
    .val (.v128 (dualLane stB stB 12)), .val (.v128 (dualLane stA0 stA1 14)), .val (.v128 (dualLane stA0 stA1 8)),
    .val (.v128 (dualLane stA0 stA1 3)), .val (.v128 (dualLane stA0 stA1 22)), .val (.v128 (dualLane stA0 stA1 12)),
    .ptr 0 5808, .val (.v128 (dualLane stB stB 5)), .ptr 1 0, .val (.v128 (dualLane stB stB 18)),
    .val (.v128 (dualLane stA0 stA1 21)), .val (.v128 (dualLane stB stB 0)),
    .val (.v128 (dualLane stA0 stA1 10)), .val (.v128 (dualLane stA0 stA1 9)), .val (.v128 (dualLane stA0 stA1 11)),
    .val (.v128 (dualLane stA0 stA1 23)), .val (.v128 (dualLane stA0 stA1 4)), .val (.v128 (dualLane stA0 stA1 18)),
    .val (.v128 (dualLane stA0 stA1 19)), .val (.v128 (dualLane stB stB 23)), .val (.v128 (dualLane stA0 stA1 0)),
    .val (.v128 (dualLane stB stB 20)), .val (.v128 (dualLane stA0 stA1 13)), .val (.v128 (dualLane stA0 stA1 7)),
    .val (.v128 (dualLane stA0 stA1 5)), .val (.v128 (dualLane stA0 stA1 1)) ]

private def b86ExtArgs (zetasPtr : BitVec 64) (r : Nat) : List ExtVal :=
  [ .val (.int .w64 (BitVec.ofNat 64 (r + 1))), .val (.int .w64 544#64), .val (.int .w64 zetasPtr),
    .ptr 0 20843, .ptr 0 21096, .ptr 0 20832, .ptr 0 25856,
    .val (.int .w64 (BitVec.ofNat 64 r)), .val (.int .w64 256#64),
    .ptr 0 19296, .ptr 0 5808, .ptr 1 0 ]


private def b126InArgs (ab0 rcBase zetasPtr : BitVec 64) (r col : Nat) (stA3_0 stA3_1 stB3 : KeccakState) : List Val :=
  (b126ExtArgs zetasPtr r col stA3_0 stA3_1 stB3).map (ExtVal.eval (fun | 0 => ab0 | 1 => rcBase | _ => 0#64))

private def b164InArgs (ab0 rcBase zetasPtr : BitVec 64) (r : Nat) (stA0 stA1 stB : KeccakState) : List Val :=
  (b164ExtArgs zetasPtr r stA0 stA1 stB).map (ExtVal.eval (fun | 0 => ab0 | 1 => rcBase | _ => 0#64))

private def b169InArgs (ab0 rcBase zetasPtr : BitVec 64) (r : Nat) (stA0 stA1 stB : KeccakState) : List Val :=
  (b169ExtArgs zetasPtr r stA0 stA1 stB).map (ExtVal.eval (fun | 0 => ab0 | 1 => rcBase | _ => 0#64))

private def b86InArgs (ab0 rcBase zetasPtr : BitVec 64) (r : Nat) : List Val :=
  (b86ExtArgs zetasPtr r).map (ExtVal.eval (fun | 0 => ab0 | 1 => rcBase | _ => 0#64))

private def b183InArgs (ab0 rcBase zetasPtr : BitVec 64) (r col : Nat) (stB : KeccakState) : List Val :=
  (b183ExtArgs zetasPtr r col stB).map (ExtVal.eval (fun | 0 => ab0 | 1 => rcBase | _ => 0#64))

private def b221InArgs (ab0 rcBase zetasPtr : BitVec 64) (r : Nat) (stB : KeccakState) : List Val :=
  (b221ExtArgs zetasPtr r stB).map (ExtVal.eval (fun | 0 => ab0 | 1 => rcBase | _ => 0#64))

private theorem forall_of_map_eq {α β : Type} {f g : α → β} {xs : List α}
    (h : xs.map f = xs.map g) : ∀ x ∈ xs, f x = g x := by
  induction xs with
  | nil => intro _ hx; cases hx
  | cons a rest ih =>
      simp only [List.map_cons, List.cons.injEq] at h
      intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
      · exact h.1
      · exact ih h.2 x hx'

private def copyChunk16Fn (stack : List (BitVec 8)) (k : Nat) : BitVec 128 :=
  match Val.decodeLE .w128 ((stack.drop (16 * k)).take 16) with
  | .v128 v => v
  | _ => 0#128

private theorem copyChunk16Fn_spec {stack : List (BitVec 8)} {k : Nat} (hLt : 16 * k + 16 ≤ stack.length) :
    (stack.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (copyChunk16Fn stack k)) := by
  have hL : ((stack.drop (16 * k)).take 16).length = 16 := by simp; omega
  have hE := Val.encodeLE_decodeLE .w128 hL
  unfold copyChunk16Fn
  cases hD : Val.decodeLE .w128 ((stack.drop (16 * k)).take 16) with
  | v128 v => rw [hD] at hE; exact hE.symm
  | int _ _ | bool _ =>
      have hTy := Val.decodeLE_ty .w128 ((stack.drop (16 * k)).take 16)
      rw [hD] at hTy; cases hTy

private def spillsChunk16 (spills : List (Nat × Nat)) (s0 s1 : KeccakState) (stack : List (BitVec 8)) (k : Nat) : BitVec 128 :=
  match spills.find? (fun p => p.1 == 16 * k) with
  | some p => dualLane s0 s1 p.2
  | none => copyChunk16Fn stack k

private theorem spillsChunk16_spec {spills : List (Nat × Nat)} {s0 s1 : KeccakState} {stack : List (BitVec 8)}
    (hSp : ∀ p ∈ spills, (stack.drop p.1).take 16 = leBytes128 (dualLane s0 s1 p.2))
    {k : Nat} (hLt : 16 * k + 16 ≤ stack.length) :
    (stack.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (spillsChunk16 spills s0 s1 stack k)) := by
  unfold spillsChunk16
  cases hF : spills.find? (fun p => p.1 == 16 * k) with
  | none => exact copyChunk16Fn_spec hLt
  | some p =>
      have hMem := List.mem_of_find?_eq_some hF
      have hEq := List.find?_some hF
      simp only [beq_iff_eq] at hEq
      rw [← hEq]; exact hSp p hMem


private theorem rowConstsStack_of_pres_lt608 {ab0 : BitVec 64} {rho stackIn stackOut : List (BitVec 8)}
    (hRC : RowConstsStack ab0 rho stackIn) (hLen : stackOut.length = 25792)
    (hPres : ∀ i, i < 608 → stackOut[i]? = stackIn[i]?) :
    RowConstsStack ab0 rho stackOut := by
  have hSl : ∀ off len, off + len ≤ 608 → (stackOut.drop off).take len = (stackIn.drop off).take len := by
    intro off len hHi; apply List.ext_getElem?; intro j
    by_cases hj : j < len
    · simp only [List.getElem?_take_of_lt hj, List.getElem?_drop]
      exact hPres (off + j) (by omega)
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  exact {
    len := hLen
    c184 := (hSl 184 8 (by decide)).trans hRC.c184
    c192 := (hSl 192 16 (by decide)).trans hRC.c192
    c208 := (hSl 208 16 (by decide)).trans hRC.c208
    c232 := (hSl 232 8 (by decide)).trans hRC.c232
    c240 := (hSl 240 8 (by decide)).trans hRC.c240
    c248 := (hSl 248 8 (by decide)).trans hRC.c248
    c496 := (hSl 496 16 (by decide)).trans hRC.c496
    c512 := (hSl 512 16 (by decide)).trans hRC.c512
    c528 := (hSl 528 16 (by decide)).trans hRC.c528
    c544 := (hSl 544 16 (by decide)).trans hRC.c544
    c560 := (hSl 560 16 (by decide)).trans hRC.c560
  }


private theorem dualLane_truncate64 (s0 s1 : KeccakState) (l : Nat) :
    (dualLane s0 s1 l).truncate 64 = s0.getD l 0#64 := by
  rw [dualLane_eq_join2x64, join2x64_truncate64]

private theorem lane64_dualLane_0 (s0 s1 : KeccakState) (l : Nat) :
    lane64 (dualLane s0 s1 l) 0 = s0.getD l 0#64 := by
  rw [dualLane_eq_join2x64, lane64_join2x64_lo]

private theorem lane64_dualLane_1 (s0 s1 : KeccakState) (l : Nat) :
    lane64 (dualLane s0 s1 l) 1 = s1.getD l 0#64 := by
  rw [dualLane_eq_join2x64, lane64_join2x64_1]

private theorem dup2x64_lane64_dualLane_0 (s0 s1 : KeccakState) (l : Nat) :
    dup2x64 (lane64 (dualLane s0 s1 l) 0) = dualLane s0 s0 l := by
  rw [lane64_dualLane_0, dup2x64_eq_join2x64, ← dualLane_eq_join2x64]

private theorem dup2x64_lane64_dualLane_1 (s0 s1 : KeccakState) (l : Nat) :
    dup2x64 (lane64 (dualLane s0 s1 l) 1) = dualLane s1 s1 l := by
  rw [lane64_dualLane_1, dup2x64_eq_join2x64, ← dualLane_eq_join2x64]

private theorem simdZip1_2d_dualLane (s0 s1 : KeccakState) (a b : Nat) :
    simdZip1_2d (dualLane s0 s1 a) (dualLane s0 s1 b) = join2x64 (s0.getD a 0#64) (s0.getD b 0#64) := by
  rw [dualLane_eq_join2x64, dualLane_eq_join2x64, simdZip1_2d_join2x64]

private theorem simdZip2_2d_dualLane (s0 s1 : KeccakState) (a b : Nat) :
    simdZip2_2d (dualLane s0 s1 a) (dualLane s0 s1 b) = join2x64 (s1.getD a 0#64) (s1.getD b 0#64) := by
  rw [dualLane_eq_join2x64, dualLane_eq_join2x64, simdZip2_2d_join2x64]

private theorem zeroExtend128_lane64_dualLane_1 (s0 s1 : KeccakState) (l : Nat) :
    (lane64 (dualLane s0 s1 l) 1).zeroExtend 128 = join2x64 (s1.getD l 0#64) 0#64 := by
  rw [lane64_dualLane_1, zeroExtend128_eq_join2x64]

private structure DChunk8 (α : Type) where
  a0 : α
  a1 : α
  a2 : α
  a3 : α
  a4 : α
  a5 : α
  a6 : α
  a7 : α

private def DChunk8.get {α : Type} (c : DChunk8 α) (k : Nat) : α :=
  match k with
  | 0 => c.a0 | 1 => c.a1 | 2 => c.a2 | 3 => c.a3
  | 4 => c.a4 | 5 => c.a5 | 6 => c.a6 | _ => c.a7

private def dChunksToList {α : Type} : List (DChunk8 α) → List α
  | [] => []
  | c :: rest => c.a0 :: c.a1 :: c.a2 :: c.a3 :: c.a4 :: c.a5 :: c.a6 :: c.a7 :: dChunksToList rest

private def dChunksGetD {α : Type} (dflt : α) : List (DChunk8 α) → Nat → Nat → α
  | [], _, _ => dflt
  | c :: _, 0, m => c.get m
  | _ :: rest, q + 1, m => dChunksGetD dflt rest q m

private theorem dChunksGetD_eq {α : Type} (dflt : α) :
    ∀ (cs : List (DChunk8 α)) (j : Nat),
      dChunksGetD dflt cs (Nat.div j 8) (Nat.mod j 8) = (dChunksToList cs).getD j dflt
  | [], j => by simp [dChunksGetD, dChunksToList]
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
        rw [hDiv, hMod]
        exact dChunksGetD_eq dflt rest k

private inductive DChunkEnv (α : Type) where
  | c0 (r : List (DChunk8 α))
  | c1 (a0 : α) (r : List (DChunk8 α))
  | c2 (a0 a1 : α) (r : List (DChunk8 α))
  | c3 (a0 a1 a2 : α) (r : List (DChunk8 α))
  | c4 (a0 a1 a2 a3 : α) (r : List (DChunk8 α))
  | c5 (a0 a1 a2 a3 a4 : α) (r : List (DChunk8 α))
  | c6 (a0 a1 a2 a3 a4 a5 : α) (r : List (DChunk8 α))
  | c7 (a0 a1 a2 a3 a4 a5 a6 : α) (r : List (DChunk8 α))

private def DChunkEnv.push {α : Type} (e : DChunkEnv α) (v : α) : DChunkEnv α :=
  match e with
  | .c0 r => .c1 v r
  | .c1 a0 r => .c2 v a0 r
  | .c2 a0 a1 r => .c3 v a0 a1 r
  | .c3 a0 a1 a2 r => .c4 v a0 a1 a2 r
  | .c4 a0 a1 a2 a3 r => .c5 v a0 a1 a2 a3 r
  | .c5 a0 a1 a2 a3 a4 r => .c6 v a0 a1 a2 a3 a4 r
  | .c6 a0 a1 a2 a3 a4 a5 r => .c7 v a0 a1 a2 a3 a4 a5 r
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => .c0 (⟨v, a0, a1, a2, a3, a4, a5, a6⟩ :: r)

private def DChunkEnv.pushList {α : Type} (e : DChunkEnv α) : List α → DChunkEnv α
  | [] => e
  | v :: vs => pushList (e.push v) vs

private def DChunkEnv.ofArgs {α : Type} (args : List α) : DChunkEnv α :=
  (DChunkEnv.c0 []).pushList args

private def DChunkEnv.getD {α : Type} (e : DChunkEnv α) (i : Nat) (dflt : α) : α :=
  match e with
  | .c0 r => dChunksGetD dflt r (Nat.div i 8) (Nat.mod i 8)
  | .c1 a0 r => match i with | 0 => a0 | j + 1 => dChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c2 a0 a1 r => match i with | 0 => a0 | 1 => a1 | j + 2 => dChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c3 a0 a1 a2 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | j + 3 => dChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c4 a0 a1 a2 a3 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | j + 4 => dChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c5 a0 a1 a2 a3 a4 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | j + 5 => dChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c6 a0 a1 a2 a3 a4 a5 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | j + 6 => dChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | j + 7 => dChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)

private def DChunkEnv.toList {α : Type} : DChunkEnv α → List α
  | .c0 r => dChunksToList r
  | .c1 a0 r => a0 :: dChunksToList r
  | .c2 a0 a1 r => a0 :: a1 :: dChunksToList r
  | .c3 a0 a1 a2 r => a0 :: a1 :: a2 :: dChunksToList r
  | .c4 a0 a1 a2 a3 r => a0 :: a1 :: a2 :: a3 :: dChunksToList r
  | .c5 a0 a1 a2 a3 a4 r => a0 :: a1 :: a2 :: a3 :: a4 :: dChunksToList r
  | .c6 a0 a1 a2 a3 a4 a5 r => a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: dChunksToList r
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: dChunksToList r

private theorem DChunkEnv.toList_push {α : Type} (e : DChunkEnv α) (v : α) :
    (e.push v).toList = v :: e.toList := by
  cases e <;> rfl

private theorem DChunkEnv.toList_pushList {α : Type} :
    ∀ (e : DChunkEnv α) (vs : List α), (e.pushList vs).toList = vs.reverse ++ e.toList
  | _, [] => rfl
  | e, v :: vs => by simp [DChunkEnv.pushList, toList_pushList, toList_push]

private theorem DChunkEnv.toList_ofArgs {α : Type} (args : List α) :
    (DChunkEnv.ofArgs args).toList = args.reverse := by
  simpa [DChunkEnv.ofArgs, DChunkEnv.toList, dChunksToList] using
    DChunkEnv.toList_pushList (DChunkEnv.c0 []) args

private theorem DChunkEnv.getD_eq {α : Type} (e : DChunkEnv α) (i : Nat) (dflt : α) :
    e.getD i dflt = e.toList.getD i dflt := by
  cases e <;> dsimp only [DChunkEnv.getD, DChunkEnv.toList]
  · exact dChunksGetD_eq dflt _ i
  · rcases i with _ | j <;> first | rfl | exact dChunksGetD_eq dflt _ j
  · rcases i with _ | _ | j <;> first | rfl | exact dChunksGetD_eq dflt _ j
  · rcases i with _ | _ | _ | j <;> first | rfl | exact dChunksGetD_eq dflt _ j
  · rcases i with _ | _ | _ | _ | j <;> first | rfl | exact dChunksGetD_eq dflt _ j
  · rcases i with _ | _ | _ | _ | _ | j <;> first | rfl | exact dChunksGetD_eq dflt _ j
  · rcases i with _ | _ | _ | _ | _ | _ | j <;> first | rfl | exact dChunksGetD_eq dflt _ j
  · rcases i with _ | _ | _ | _ | _ | _ | _ | j <;> first | rfl | exact dChunksGetD_eq dflt _ j

private def extEnvGetFE (fe : DChunkEnv ExtVal) (v : VarId) : ExtVal :=
  fe.getD v (.val (.int .w64 0#64))

private theorem extEnvGetFE_eq {fe : DChunkEnv ExtVal} {senv : List ExtVal}
    (hE : fe.toList = senv) (v : VarId) : extEnvGetFE fe v = MlKemV5SymEngine.extEnvGet senv v := by
  rw [← hE]; exact fe.getD_eq v (.val (.int .w64 0#64))

private def strictDFE {β : Type} (fe : DChunkEnv ExtVal) (k : DChunkEnv ExtVal → β) : β :=
  match fe with
  | .c0 r => k (.c0 r) | .c1 a0 r => k (.c1 a0 r)
  | .c2 a0 a1 r => k (.c2 a0 a1 r) | .c3 a0 a1 a2 r => k (.c3 a0 a1 a2 r)
  | .c4 a0 a1 a2 a3 r => k (.c4 a0 a1 a2 a3 r) | .c5 a0 a1 a2 a3 a4 r => k (.c5 a0 a1 a2 a3 a4 r)
  | .c6 a0 a1 a2 a3 a4 a5 r => k (.c6 a0 a1 a2 a3 a4 a5 r)
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => k (.c7 a0 a1 a2 a3 a4 a5 a6 r)

private theorem strictDFE_eq {β : Type} (fe : DChunkEnv ExtVal) (k : DChunkEnv ExtVal → β) :
    strictDFE fe k = k fe := by
  cases fe <;> rfl

private theorem dForceTrie_eq {α β : Type} (t : MlKemV5SymEngine.NatTrie α) (k : MlKemV5SymEngine.NatTrie α → β) :
    MlKemV5RejKeccak.forceTrie t k = k t := by
  cases t <;> rfl

private def dMemWEq : MemW → MemW → Bool
  | .w8, .w8 | .w16, .w16 | .w32, .w32 | .w64, .w64 | .w128, .w128 => true
  | _, _ => false

private theorem d_land7_eq_mod8 (n : Nat) : Nat.land n 7 = n % 8 :=
  Nat.and_two_pow_sub_one_eq_mod n 3

private theorem d_shr3_eq_div8 (n : Nat) : Nat.shiftRight n 3 = n / 8 :=
  Nat.shiftRight_eq_div_pow n 3

private theorem d_or_ble_false {a b c d : Nat} (h1 : ¬ a ≤ b) (h2 : ¬ c ≤ d) :
    (Nat.ble a b || Nat.ble c d) = false := by
  cases ha : Nat.ble a b <;> cases hc : Nat.ble c d <;> simp_all [Nat.ble_eq] <;> omega

private def dWlogAllAligned8 : List WriteEntry → Bool
  | [] => true
  | e :: rest => Nat.beq (Nat.land e.off 7) 0 && (dMemWEq e.w .w64 || dMemWEq e.w .w128) && dWlogAllAligned8 rest

private def dWlogTrieInsert (e : WriteEntry)
    (t : MlKemV5SymEngine.NatTrie WriteEntry) : MlKemV5SymEngine.NatTrie WriteEntry :=
  let k := Nat.shiftRight e.off 3
  match e.w with
  | .w64 => t.set k (some e)
  | .w128 => (t.set k (some e)).set (Nat.shiftRight (e.off + 8) 3) (some e)
  | _ => t

private def dWlogToTrie : List WriteEntry → MlKemV5SymEngine.NatTrie WriteEntry
  | [] => .empty
  | e :: rest => dWlogTrieInsert e (dWlogToTrie rest)

private def dLookupWlogTrie (off : Nat) (w : MemW)
    (wt : MlKemV5SymEngine.NatTrie WriteEntry) : Option ExtVal :=
  match w with
  | .w64 =>
      match wt.get? (Nat.shiftRight off 3) with
      | some e => if Nat.beq e.off off && dMemWEq e.w .w64 && MlKemV5SymEngine.extValMatchesWidth .w64 e.sval then some e.sval else none
      | none => none
  | .w128 =>
      match wt.get? (Nat.shiftRight off 3), wt.get? (Nat.shiftRight (off + 8) 3) with
      | some e1, some e2 =>
          if Nat.beq e1.off off && Nat.beq e2.off off && dMemWEq e1.w .w128 && dMemWEq e2.w .w128 &&
             MlKemV5SymEngine.extValMatchesWidth .w128 e1.sval then some e1.sval else none
      | _, _ => none
  | _ => none

private def dLoadWlogTrie (off : Nat) (w : MemW) (rd0 : MemW → Nat → Option ExtVal)
    (wt : MlKemV5SymEngine.NatTrie WriteEntry) : Option ExtVal :=
  match w with
  | .w64 =>
      match wt.get? (Nat.shiftRight off 3) with
      | some e => if Nat.beq e.off off && dMemWEq e.w .w64 && MlKemV5SymEngine.extValMatchesWidth .w64 e.sval then some e.sval else none
      | none => (rd0 .w64 off).bind fun ev => if extValIsExact ev then some ev else none
  | .w128 =>
      match wt.get? (Nat.shiftRight off 3), wt.get? (Nat.shiftRight (off + 8) 3) with
      | none, none => (rd0 .w128 off).bind fun ev => if extValIsExact ev then some ev else none
      | some e1, some e2 =>
          if Nat.beq e1.off off && Nat.beq e2.off off && dMemWEq e1.w .w128 && dMemWEq e2.w .w128 &&
             MlKemV5SymEngine.extValMatchesWidth .w128 e1.sval then some e1.sval else none
      | _, _ => none
  | _ => none

private def dLoadWlogSpec (off : Nat) (w : MemW) (rd0 : MemW → Nat → Option ExtVal)
    (wlog : List WriteEntry) : Option ExtVal :=
  match lookupWlog off w wlog with
  | some ev => some ev
  | none =>
      if wlogDisjoint off w.bytes wlog then
        (rd0 w off).bind fun ev => if extValIsExact ev then some ev else none
      else none

private theorem dWlogDisjoint_cons (off len : Nat) (e : WriteEntry) (rest : List WriteEntry) :
    wlogDisjoint off len (e :: rest) = (disjointRange off len e.off e.w.bytes && wlogDisjoint off len rest) := rfl

private theorem dLoadWlogTrie_eq (off : Nat) (hOff : off % 8 = 0) (w : MemW)
    (hW0 : w = .w64 ∨ w = .w128) (rd0 : MemW → Nat → Option ExtVal) :
    ∀ (wlog : List WriteEntry), dWlogAllAligned8 wlog = true →
      dLoadWlogTrie off w rd0 (dWlogToTrie wlog) = dLoadWlogSpec off w rd0 wlog
  | [], _ => by
      rcases hW0 with rfl | rfl <;>
        simp [dLoadWlogTrie, dWlogToTrie, MlKemV5SymEngine.NatTrie.get?, dLoadWlogSpec, lookupWlog, wlogDisjoint]
  | e :: rest, hAl => by
      simp only [dWlogAllAligned8, Bool.and_eq_true, Nat.beq_eq, d_land7_eq_mod8] at hAl
      rcases hAl with ⟨⟨hEOff, hEW⟩, hRest⟩
      have ih := dLoadWlogTrie_eq off hOff w hW0 rd0 rest hRest
      rcases hW0 with rfl | rfl
      · unfold dLoadWlogTrie dLoadWlogSpec dWlogToTrie dWlogTrieInsert lookupWlog
        rw [dWlogDisjoint_cons]
        cases hW : e.w with
        | w64 =>
            simp only [MlKemV5SymEngine.NatTrie.get?_set, d_shr3_eq_div8, MemW.bytes, dMemWEq, disjointRange]
            by_cases hEq : e.off = off
            · have hDiv : off / 8 = e.off / 8 := by omega
              have hNoD : (Nat.ble (off + 8) e.off || Nat.ble (e.off + 8) off) = false := d_or_ble_false (by omega) (by omega)
              cases hMW : MlKemV5SymEngine.extValMatchesWidth .w64 e.sval <;> simp [hW, hDiv, hEq, hMW]
            · have hNeDiv : off / 8 ≠ e.off / 8 := by omega
              have hDisj : (Nat.ble (off + 8) e.off || Nat.ble (e.off + 8) off) = true := by simp only [Bool.or_eq_true, Nat.ble_eq]; omega
              have hBeqF : Nat.beq e.off off = false := by cases hB : Nat.beq e.off off with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true hB) hEq
              simp only [hNeDiv, ↓reduceIte, hBeqF, Bool.false_and, Bool.false_eq_true, hDisj, Bool.true_and]
              simpa only [dLoadWlogTrie, dLoadWlogSpec, d_shr3_eq_div8, MemW.bytes, dMemWEq] using ih
        | w128 =>
            simp only [MlKemV5SymEngine.NatTrie.get?_set, d_shr3_eq_div8, MemW.bytes, dMemWEq, disjointRange]
            by_cases h1 : e.off = off
            · have hNe : off / 8 ≠ (e.off + 8) / 8 := by omega
              have hDiv : off / 8 = e.off / 8 := by omega
              have hNoD : (Nat.ble (off + 8) e.off || Nat.ble (e.off + 16) off) = false := d_or_ble_false (by omega) (by omega)
              simp [hW, hDiv, h1]
            · by_cases h2 : e.off + 8 = off
              · have hDiv : off / 8 = (e.off + 8) / 8 := by omega
                have hNoD : (Nat.ble (off + 8) e.off || Nat.ble (e.off + 16) off) = false := d_or_ble_false (by omega) (by omega)
                simp [hW, hDiv, hNoD]
              · have hNeA : off / 8 ≠ (e.off + 8) / 8 := by omega
                have hNeB : off / 8 ≠ e.off / 8 := by omega
                have hDisj : (Nat.ble (off + 8) e.off || Nat.ble (e.off + 16) off) = true := by simp only [Bool.or_eq_true, Nat.ble_eq]; omega
                have hBeqF : Nat.beq e.off off = false := by cases hB : Nat.beq e.off off with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true hB) h1
                simp only [hNeA, hNeB, ↓reduceIte, hBeqF, Bool.false_and, Bool.false_eq_true, hDisj, Bool.true_and]
                simpa only [dLoadWlogTrie, dLoadWlogSpec, d_shr3_eq_div8, MemW.bytes, dMemWEq] using ih
        | w8 | w16 | w32 => simp [hW, dMemWEq] at hEW
      · unfold dLoadWlogTrie dLoadWlogSpec dWlogToTrie dWlogTrieInsert lookupWlog
        rw [dWlogDisjoint_cons]
        cases hW : e.w with
        | w64 =>
            simp only [MlKemV5SymEngine.NatTrie.get?_set, d_shr3_eq_div8, MemW.bytes, dMemWEq, disjointRange]
            by_cases h1 : e.off = off
            · have hDiv : off / 8 = e.off / 8 := by omega
              have hNe : (off + 8) / 8 ≠ e.off / 8 := by omega
              have hNoD : (Nat.ble (off + 16) e.off || Nat.ble (e.off + 8) off) = false := d_or_ble_false (by omega) (by omega)
              simp only [hDiv, hNe, ↓reduceIte, hNoD, Bool.false_and, Bool.false_eq_true]
              cases (dWlogToTrie rest).get? ((off + 8) / 8) <;> simp [hW]
            · by_cases h2 : e.off = off + 8
              · have hDiv : (off + 8) / 8 = e.off / 8 := by omega
                have hNe : off / 8 ≠ e.off / 8 := by omega
                have hNoD : (Nat.ble (off + 16) e.off || Nat.ble (e.off + 8) off) = false := d_or_ble_false (by omega) (by omega)
                have hBeqF : Nat.beq e.off off = false := by cases hB : Nat.beq e.off off with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true hB) h1
                simp only [hNe, hDiv, ↓reduceIte, hNoD, hBeqF, Bool.false_and, Bool.false_eq_true]
                cases (dWlogToTrie rest).get? (off / 8) <;> simp [hW, hBeqF]
              · have hNeA : off / 8 ≠ e.off / 8 := by omega
                have hNeB : (off + 8) / 8 ≠ e.off / 8 := by omega
                have hDisj : (Nat.ble (off + 16) e.off || Nat.ble (e.off + 8) off) = true := by simp only [Bool.or_eq_true, Nat.ble_eq]; omega
                have hBeqF : Nat.beq e.off off = false := by cases hB : Nat.beq e.off off with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true hB) h1
                simp only [hNeA, hNeB, ↓reduceIte, hBeqF, Bool.false_and, Bool.false_eq_true, hDisj, Bool.true_and]
                simpa only [dLoadWlogTrie, dLoadWlogSpec, d_shr3_eq_div8, MemW.bytes, dMemWEq] using ih
        | w128 =>
            simp only [MlKemV5SymEngine.NatTrie.get?_set, d_shr3_eq_div8, MemW.bytes, dMemWEq, disjointRange]
            by_cases h1 : e.off = off
            · have hNe : off / 8 ≠ (e.off + 8) / 8 := by omega
              have hDiv1 : off / 8 = e.off / 8 := by omega
              have hDiv2 : (off + 8) / 8 = (e.off + 8) / 8 := by omega
              have hNoD : (Nat.ble (off + 16) e.off || Nat.ble (e.off + 16) off) = false := d_or_ble_false (by omega) (by omega)
              cases hMW : MlKemV5SymEngine.extValMatchesWidth .w128 e.sval <;> simp [hW, hDiv1, hDiv2, h1, hMW]
            · by_cases h2 : e.off + 8 = off
              · have hDiv : off / 8 = (e.off + 8) / 8 := by omega
                have hNoD : (Nat.ble (off + 16) e.off || Nat.ble (e.off + 16) off) = false := d_or_ble_false (by omega) (by omega)
                have hBeqF : Nat.beq e.off off = false := by cases hB : Nat.beq e.off off with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true hB) h1
                simp only [hDiv, ↓reduceIte, hBeqF, Bool.false_and, Bool.false_eq_true, hNoD]
                cases (if (off + 8) / 8 = (e.off + 8) / 8 then some e
                       else if (off + 8) / 8 = e.off / 8 then some e else (dWlogToTrie rest).get? ((off + 8) / 8)) <;> simp [hBeqF]
              · by_cases h3 : e.off = off + 8
                · have hNoD : (Nat.ble (off + 16) e.off || Nat.ble (e.off + 16) off) = false := d_or_ble_false (by omega) (by omega)
                  have hNe1 : off / 8 ≠ (e.off + 8) / 8 := by omega
                  have hNe2 : off / 8 ≠ e.off / 8 := by omega
                  have hNe3 : (off + 8) / 8 ≠ (e.off + 8) / 8 := by omega
                  have hDiv4 : (off + 8) / 8 = e.off / 8 := by omega
                  have hBeqF : Nat.beq e.off off = false := by cases hB : Nat.beq e.off off with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true hB) h1
                  simp only [hNe1, hNe2, hDiv4, ↓reduceIte, hBeqF, Bool.false_and, Bool.false_eq_true, hNoD]
                  cases (dWlogToTrie rest).get? (off / 8) <;> simp [hBeqF]
                · have hNeA : off / 8 ≠ (e.off + 8) / 8 := by omega
                  have hNeB : off / 8 ≠ e.off / 8 := by omega
                  have hNeC : (off + 8) / 8 ≠ (e.off + 8) / 8 := by omega
                  have hNeD : (off + 8) / 8 ≠ e.off / 8 := by omega
                  have hDisj : (Nat.ble (off + 16) e.off || Nat.ble (e.off + 16) off) = true := by simp only [Bool.or_eq_true, Nat.ble_eq]; omega
                  have hBeqF : Nat.beq e.off off = false := by cases hB : Nat.beq e.off off with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true hB) h1
                  simp only [hNeA, hNeB, hNeC, hNeD, ↓reduceIte, hBeqF, Bool.false_and, Bool.false_eq_true, hDisj, Bool.true_and]
                  simpa only [dLoadWlogTrie, dLoadWlogSpec, d_shr3_eq_div8, MemW.bytes, dMemWEq] using ih
        | w8 | w16 | w32 => simp [hW, dMemWEq] at hEW

private theorem dLookupWlogTrie_eq (off : Nat) (hOff : off % 8 = 0) (w : MemW)
    (hW0 : w = .w64 ∨ w = .w128) (wlog : List WriteEntry) (hAl : dWlogAllAligned8 wlog = true) :
    dLookupWlogTrie off w (dWlogToTrie wlog) = lookupWlog off w wlog := by
  have h := dLoadWlogTrie_eq off hOff w hW0 (fun _ _ => none) wlog hAl
  have h1 : dLoadWlogTrie off w (fun _ _ => none) (dWlogToTrie wlog) = dLookupWlogTrie off w (dWlogToTrie wlog) := by
    rcases hW0 with rfl | rfl <;> unfold dLoadWlogTrie dLookupWlogTrie
    · cases (dWlogToTrie wlog).get? (Nat.shiftRight off 3) <;> rfl
    · cases (dWlogToTrie wlog).get? (Nat.shiftRight off 3) <;>
        cases (dWlogToTrie wlog).get? (Nat.shiftRight (off + 8) 3) <;> rfl
  have h2 : dLoadWlogSpec off w (fun _ _ => none) wlog = lookupWlog off w wlog := by
    unfold dLoadWlogSpec; cases lookupWlog off w wlog <;> simp
  rw [← h1, h, h2]

private def stepLogOpFE (ecfg : ExtCfg) (stackLen : Nat)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (rd : Nat → MemW → Nat → Option ExtVal)
    (op : Op) (fe : DChunkEnv ExtVal) (wlog : List WriteEntry) :
    Option (DChunkEnv ExtVal × List WriteEntry) :=
  match op with
  | .pure p argVars =>
      match MlKemV5SymEngine.stepExtPure { ecfg with allowAny := false } symMap allocaMap p (argVars.map (extEnvGetFE fe)) with
      | some ev => if extValIsExact ev then some (fe.push ev, wlog) else none
      | none => none
  | .isaRaw id argVars =>
      match argVars with
      | [v1, v2] =>
          if Nat.beq id 835 && Nat.beq v1 v2 then
            match extEnvGetFE fe v1 with
            | .val (.v128 x) => some (fe.push (.val (.v128 x)), wlog)
            | _ =>
              (MlKemV5SymEngine.extractExtVals (argVars.map (extEnvGetFE fe))).bind fun vals =>
                (evalMlKemRaw id vals).map fun outs => (fe.pushList (outs.map .val), wlog)
          else
            (MlKemV5SymEngine.extractExtVals (argVars.map (extEnvGetFE fe))).bind fun vals =>
              (evalMlKemRaw id vals).map fun outs => (fe.pushList (outs.map .val), wlog)
      | _ =>
          (MlKemV5SymEngine.extractExtVals (argVars.map (extEnvGetFE fe))).bind fun vals =>
            (evalMlKemRaw id vals).map fun outs => (fe.pushList (outs.map .val), wlog)
  | .load w addrVar =>
      match extEnvGetFE fe addrVar with
      | .ptr 0 off =>
          match lookupWlog off w wlog with
          | some ev => some (fe.push ev, wlog)
          | none =>
              if wlogDisjoint off w.bytes wlog then
                (rd 0 w off).bind fun ev => if extValIsExact ev then some (fe.push ev, wlog) else none
              else none
      | .ptr bi off =>
          (rd bi w off).bind fun ev => if extValIsExact ev then some (fe.push ev, wlog) else none
      | _ => none
  | .store w addrVar valVar =>
      match extEnvGetFE fe addrVar with
      | .ptr 0 off =>
          let sv := extEnvGetFE fe valVar
          if Nat.ble (off + w.bytes) stackLen && extValIsExact sv then
            some (fe, { off := off, w := w, sval := sv } :: wlog)
          else none
      | _ => none
  | _ => none

private theorem stepLogOpFE_eq {ecfg : ExtCfg} {stackLen : Nat}
    {symMap : SymId → Int → Option ExtVal} {allocaMap : AllocaId → Int → Option ExtVal}
    {rd : Nat → MemW → Nat → Option ExtVal} {op : Op} {fe : DChunkEnv ExtVal}
    {senv : List ExtVal} {wlog : List WriteEntry} (hE : fe.toList = senv) :
    match stepLogOpFE ecfg stackLen symMap allocaMap rd op fe wlog,
          MlKemV5SymEngine.stepLogOp ecfg stackLen symMap allocaMap rd op senv wlog with
    | none, none => True
    | some (fe', wl1), some (senv', wl2) => fe'.toList = senv' ∧ wl1 = wl2
    | _, _ => False := by
  have hMap : ∀ vs : List VarId, vs.map (extEnvGetFE fe) = vs.map (MlKemV5SymEngine.extEnvGet senv) := fun vs =>
    List.map_congr_left fun v _ => extEnvGetFE_eq hE v
  cases op with
  | pure p argVars =>
      simp only [stepLogOpFE, MlKemV5SymEngine.stepLogOp, hMap]
      cases MlKemV5SymEngine.stepExtPure { ecfg with allowAny := false } symMap allocaMap p
          (argVars.map (MlKemV5SymEngine.extEnvGet senv)) with
      | none => trivial
      | some ev =>
          cases hEx : extValIsExact ev <;> simp [hEx, DChunkEnv.toList_push, hE]
  | isaRaw id argVars =>
      have hFallback :
          match (MlKemV5SymEngine.extractExtVals (argVars.map (extEnvGetFE fe))).bind fun vals =>
                  (evalMlKemRaw id vals).map fun outs => (fe.pushList (outs.map .val), wlog),
                MlKemV5SymEngine.stepLogOp ecfg stackLen symMap allocaMap rd (.isaRaw id argVars) senv wlog with
          | none, none => True
          | some (fe', wl1), some (senv', wl2) => fe'.toList = senv' ∧ wl1 = wl2
          | _, _ => False := by
        simp only [MlKemV5SymEngine.stepLogOp, hMap]
        cases MlKemV5SymEngine.extractExtVals (argVars.map (MlKemV5SymEngine.extEnvGet senv)) with
        | none => trivial
        | some vals =>
            simp only [Option.bind_some]
            cases evalMlKemRaw id vals with
            | none => trivial
            | some outs =>
                simp [DChunkEnv.toList_pushList, hE, List.map_reverse]
      rcases argVars with _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩
      · exact hFallback
      · exact hFallback
      · dsimp only [stepLogOpFE]
        by_cases hCond : (Nat.beq id 835 && Nat.beq v1 v2) = true
        · simp only [hCond, ↓reduceIte]
          simp only [Bool.and_eq_true, Nat.beq_eq] at hCond; rcases hCond with ⟨rfl, rfl⟩
          cases hG : extEnvGetFE fe v1 with
          | val v =>
              cases v with
              | v128 x =>
                  have hG' : MlKemV5SymEngine.extEnvGet senv v1 = .val (.v128 x) := by rw [← extEnvGetFE_eq hE v1, hG]
                  simp only [MlKemV5SymEngine.stepLogOp, List.map, hG', MlKemV5SymEngine.extractExtVals, Option.map_some, Option.bind_some]
                  rw [show evalMlKemRaw 835 [.v128 x, .v128 x] = some [.v128 (x ||| x)] from rfl]
                  simp [BitVec.or_self, DChunkEnv.toList_push, hE]
              | _ => exact hFallback
          | _ => exact hFallback
        · simp only [hCond]; exact hFallback
      · exact hFallback
  | load w addrVar =>
      simp only [stepLogOpFE, MlKemV5SymEngine.stepLogOp, extEnvGetFE_eq hE]
      cases MlKemV5SymEngine.extEnvGet senv addrVar with
      | ptr bi off =>
          cases bi with
          | zero =>
              cases hLk : lookupWlog off w wlog with
              | some ev => simp [hLk, DChunkEnv.toList_push, hE]
              | none =>
                  simp only [hLk]
                  cases hD : wlogDisjoint off w.bytes wlog with
                  | false => simp
                  | true =>
                      simp only [↓reduceIte]
                      cases hR : rd 0 w off with
                      | none => simp
                      | some ev => cases hEx : extValIsExact ev <;> simp [hEx, DChunkEnv.toList_push, hE]
          | succ bi' =>
              cases hR : rd (bi' + 1) w off with
              | none => simp [hR]
              | some ev => cases hEx : extValIsExact ev <;> simp [hR, hEx, DChunkEnv.toList_push, hE]
      | _ => trivial
  | store w addrVar valVar =>
      simp only [stepLogOpFE, MlKemV5SymEngine.stepLogOp, extEnvGetFE_eq hE]
      cases MlKemV5SymEngine.extEnvGet senv addrVar with
      | ptr bi off =>
          cases bi with
          | zero =>
              cases hOk : (Nat.ble (off + w.bytes) stackLen && extValIsExact (MlKemV5SymEngine.extEnvGet senv valVar)) <;>
                simp [hOk, hE]
          | succ _ => trivial
      | _ => trivial
  | _ => trivial

private def stepLogOpsFE (ecfg : ExtCfg) (stackLen : Nat)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (rd : Nat → MemW → Nat → Option ExtVal) :
    List Op → DChunkEnv ExtVal → List WriteEntry → Option (DChunkEnv ExtVal × List WriteEntry)
  | [], fe, wlog => some (fe, wlog)
  | op :: rest, fe, wlog =>
      match stepLogOpFE ecfg stackLen symMap allocaMap rd op fe wlog with
      | none => none
      | some (fe', wlog') =>
          strictDFE fe' fun fe'' => MlKemV5SymEngine.strictWlog wlog' fun wlog'' =>
            stepLogOpsFE ecfg stackLen symMap allocaMap rd rest fe'' wlog''

private theorem stepLogOpsFE_eq {ecfg : ExtCfg} {stackLen : Nat}
    {symMap : SymId → Int → Option ExtVal} {allocaMap : AllocaId → Int → Option ExtVal}
    {rd : Nat → MemW → Nat → Option ExtVal} :
    ∀ (ops : List Op) {fe : DChunkEnv ExtVal} {senv : List ExtVal} {wlog : List WriteEntry},
      fe.toList = senv →
      match stepLogOpsFE ecfg stackLen symMap allocaMap rd ops fe wlog,
            MlKemV5SymEngine.stepLogOps ecfg stackLen symMap allocaMap rd ops senv wlog with
      | none, none => True
      | some (fe', wl1), some (senv', wl2) => fe'.toList = senv' ∧ wl1 = wl2
      | _, _ => False
  | [], _, _, _, hE => ⟨hE, rfl⟩
  | op :: rest, fe, senv, wlog, hE => by
      simp only [stepLogOpsFE, MlKemV5SymEngine.stepLogOps]
      have h1 := stepLogOpFE_eq (ecfg := ecfg) (stackLen := stackLen) (symMap := symMap)
        (allocaMap := allocaMap) (rd := rd) (op := op) (wlog := wlog) hE
      cases hA : stepLogOpFE ecfg stackLen symMap allocaMap rd op fe wlog <;>
        cases hB : MlKemV5SymEngine.stepLogOp ecfg stackLen symMap allocaMap rd op senv wlog <;>
        simp only [hA, hB] at h1
      · trivial
      · rename_i p1 p2; rcases p1 with ⟨fe1, wl1⟩; rcases p2 with ⟨senv1, wl2⟩
        rcases h1 with ⟨hE1, rfl⟩
        simp only [strictDFE_eq, MlKemV5SymEngine.strictWlog_eq, Option.bind_some]
        exact stepLogOpsFE_eq rest hE1

private def stepLogOpFET (ecfg : ExtCfg) (stackLen : Nat)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (rd : Nat → MemW → Nat → Option ExtVal)
    (op : Op) (fe : DChunkEnv ExtVal) (wlog : List WriteEntry)
    (wt : MlKemV5SymEngine.NatTrie WriteEntry) (al : Bool) :
    Option (DChunkEnv ExtVal × List WriteEntry × MlKemV5SymEngine.NatTrie WriteEntry × Bool) :=
  match op with
  | .load w addrVar =>
      match extEnvGetFE fe addrVar with
      | .ptr 0 off =>
          let res :=
            if al && Nat.beq (Nat.land off 7) 0 && (dMemWEq w .w64 || dMemWEq w .w128) then
              dLoadWlogTrie off w (rd 0) wt
            else dLoadWlogSpec off w (rd 0) wlog
          res.map fun ev => (fe.push ev, wlog, wt, al)
      | .ptr bi off =>
          (rd bi w off).bind fun ev => if extValIsExact ev then some (fe.push ev, wlog, wt, al) else none
      | _ => none
  | .store w addrVar valVar =>
      match extEnvGetFE fe addrVar with
      | .ptr 0 off =>
          let sv := extEnvGetFE fe valVar
          if Nat.ble (off + w.bytes) stackLen && extValIsExact sv then
            let entry : WriteEntry := { off := off, w := w, sval := sv }
            let al' := al && Nat.beq (Nat.land off 7) 0 && (dMemWEq w .w64 || dMemWEq w .w128)
            let wt' := if al' then dWlogTrieInsert entry wt else .empty
            some (fe, entry :: wlog, wt', al')
          else none
      | _ => none
  | _ => (stepLogOpFE ecfg stackLen symMap allocaMap rd op fe wlog).map fun (fe', wl') => (fe', wl', wt, al)

private theorem stepLogOpFET_eq {ecfg : ExtCfg} {stackLen : Nat}
    {symMap : SymId → Int → Option ExtVal} {allocaMap : AllocaId → Int → Option ExtVal}
    {rd : Nat → MemW → Nat → Option ExtVal} {op : Op} {fe : DChunkEnv ExtVal}
    {wlog : List WriteEntry} {wt : MlKemV5SymEngine.NatTrie WriteEntry} {al : Bool}
    (hAl : al = dWlogAllAligned8 wlog) (hWt : al = true → wt = dWlogToTrie wlog) :
    match stepLogOpFET ecfg stackLen symMap allocaMap rd op fe wlog wt al,
          stepLogOpFE ecfg stackLen symMap allocaMap rd op fe wlog with
    | none, none => True
    | some (fe1, wl1, wt1, al1), some (fe2, wl2) =>
        fe1 = fe2 ∧ wl1 = wl2 ∧ al1 = dWlogAllAligned8 wl1 ∧ (al1 = true → wt1 = dWlogToTrie wl1)
    | _, _ => False := by
  subst hAl
  cases op with
  | load w addrVar =>
      cases hG : extEnvGetFE fe addrVar with
      | ptr bi off =>
          cases bi with
          | zero =>
              simp only [stepLogOpFET, stepLogOpFE, hG]
              have hEq : (if dWlogAllAligned8 wlog && Nat.beq (Nat.land off 7) 0 && (dMemWEq w .w64 || dMemWEq w .w128) then
                    dLoadWlogTrie off w (rd 0) wt else dLoadWlogSpec off w (rd 0) wlog) =
                  dLoadWlogSpec off w (rd 0) wlog := by
                split
                · rename_i hC
                  simp only [Bool.and_eq_true, Nat.beq_eq, d_land7_eq_mod8, Bool.or_eq_true] at hC
                  have hWOr : w = .w64 ∨ w = .w128 := by cases w <;> simp [dMemWEq] at hC ⊢
                  rw [hWt hC.1.1]; exact dLoadWlogTrie_eq off hC.1.2 w hWOr (rd 0) wlog hC.1.1
                · rfl
              rw [hEq]
              unfold dLoadWlogSpec
              cases lookupWlog off w wlog with
              | some ev => simp; exact hWt
              | none =>
                  cases wlogDisjoint off w.bytes wlog with
                  | false => simp
                  | true =>
                      simp only [↓reduceIte]
                      cases rd 0 w off with
                      | none => simp
                      | some ev => cases hEx : extValIsExact ev with
                        | false => simp [hEx]
                        | true => simp [hEx]; exact hWt
          | succ bi' =>
              simp only [stepLogOpFET, stepLogOpFE, hG]
              cases rd (bi' + 1) w off with
              | none => simp
              | some ev => cases hEx : extValIsExact ev with
                | false => simp [hEx]
                | true => simp [hEx]; exact hWt
      | _ => simp only [stepLogOpFET, stepLogOpFE, hG]
  | store w addrVar valVar =>
      simp only [stepLogOpFET, stepLogOpFE]
      cases extEnvGetFE fe addrVar with
      | ptr bi off =>
          cases bi with
          | zero =>
              cases hOk : (Nat.ble (off + w.bytes) stackLen && extValIsExact (extEnvGetFE fe valVar)) with
              | false => simp [hOk]
              | true =>
                  simp only [hOk, ↓reduceIte]
                  refine ⟨trivial, trivial, by simp [dWlogAllAligned8, Bool.and_comm, Bool.and_left_comm, Bool.and_assoc], ?_⟩
                  intro hAl'
                  simp only [hAl', ↓reduceIte]
                  simp only [Bool.and_eq_true] at hAl'
                  rw [hWt hAl'.1.1]; rfl
          | succ _ => trivial
      | _ => trivial
  | pure p argVars =>
      simp only [stepLogOpFET, stepLogOpFE]
      cases MlKemV5SymEngine.stepExtPure { ecfg with allowAny := false } symMap allocaMap p (argVars.map (extEnvGetFE fe)) with
      | none => trivial
      | some ev => cases hEx : extValIsExact ev with
        | false => simp [hEx]
        | true => simp [hEx]; exact hWt
  | isaRaw id argVars =>
      have hFb : ∀ h : Option (DChunkEnv ExtVal × List WriteEntry),
          (∀ fe1 wl1, h = some (fe1, wl1) → wl1 = wlog) →
          match h.map (fun (fe', wl') => (fe', wl', wt, dWlogAllAligned8 wlog)), h with
          | none, none => True
          | some (fe1, wl1, wt1, al1), some (fe2, wl2) =>
              fe1 = fe2 ∧ wl1 = wl2 ∧ al1 = dWlogAllAligned8 wl1 ∧ (al1 = true → wt1 = dWlogToTrie wl1)
          | _, _ => False := by
        intro h hW; cases h with
        | none => trivial
        | some p => rcases p with ⟨fe1, wl1⟩; have := hW fe1 wl1 rfl; subst this; exact ⟨rfl, rfl, rfl, hWt⟩
      refine hFb _ fun fe1 wl1 h => ?_
      have hSub : ∀ (_ : True),
          ((MlKemV5SymEngine.extractExtVals (argVars.map (extEnvGetFE fe))).bind fun vals =>
            (evalMlKemRaw id vals).map fun outs => (fe.pushList (outs.map .val), wlog)) = some (fe1, wl1) →
          wl1 = wlog := by
        intro _ h0
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h0
        rcases h0 with ⟨_, _, _, _, _, rfl⟩; rfl
      unfold stepLogOpFE at h
      match argVars with
      | [v1, v2] =>
          dsimp only at h
          split at h
          · cases hG : extEnvGetFE fe v1 with
            | val v => cases v with
              | v128 x => rw [hG] at h; cases h; rfl
              | _ => rw [hG] at h; exact hSub trivial h
            | _ => rw [hG] at h; exact hSub trivial h
          · exact hSub trivial h
      | [] | [_] | _ :: _ :: _ :: _ => exact hSub trivial h
  | _ => trivial

private def stepLogOpsFET (ecfg : ExtCfg) (stackLen : Nat)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (rd : Nat → MemW → Nat → Option ExtVal) :
    List Op → DChunkEnv ExtVal → List WriteEntry → MlKemV5SymEngine.NatTrie WriteEntry → Bool →
    Option (DChunkEnv ExtVal × List WriteEntry × MlKemV5SymEngine.NatTrie WriteEntry × Bool)
  | [], fe, wlog, wt, al => some (fe, wlog, wt, al)
  | op :: rest, fe, wlog, wt, al =>
      match stepLogOpFET ecfg stackLen symMap allocaMap rd op fe wlog wt al with
      | none => none
      | some (fe', wlog', wt', al') =>
          match op with
          | .store _ _ _ =>
              MlKemV5RejKeccak.forceTrie wt' fun wt'' =>
                stepLogOpsFET ecfg stackLen symMap allocaMap rd rest fe' wlog' wt'' al'
          | _ =>
              strictDFE fe' fun fe'' =>
                stepLogOpsFET ecfg stackLen symMap allocaMap rd rest fe'' wlog' wt' al'

private theorem stepLogOpsFET_eq {ecfg : ExtCfg} {stackLen : Nat}
    {symMap : SymId → Int → Option ExtVal} {allocaMap : AllocaId → Int → Option ExtVal}
    {rd : Nat → MemW → Nat → Option ExtVal} :
    ∀ (ops : List Op) {fe : DChunkEnv ExtVal} {wlog : List WriteEntry}
      {wt : MlKemV5SymEngine.NatTrie WriteEntry} {al : Bool},
      al = dWlogAllAligned8 wlog → (al = true → wt = dWlogToTrie wlog) →
      match stepLogOpsFET ecfg stackLen symMap allocaMap rd ops fe wlog wt al,
            stepLogOpsFE ecfg stackLen symMap allocaMap rd ops fe wlog with
      | none, none => True
      | some (fe1, wl1, wt1, al1), some (fe2, wl2) =>
          fe1 = fe2 ∧ wl1 = wl2 ∧ al1 = dWlogAllAligned8 wl1 ∧ (al1 = true → wt1 = dWlogToTrie wl1)
      | _, _ => False
  | [], _, _, _, _, hAl, hWt => ⟨rfl, rfl, hAl, hWt⟩
  | op :: rest, fe, wlog, wt, al, hAl, hWt => by
      simp only [stepLogOpsFET, stepLogOpsFE]
      have h1 := stepLogOpFET_eq (ecfg := ecfg) (stackLen := stackLen) (symMap := symMap)
        (allocaMap := allocaMap) (rd := rd) (op := op) (fe := fe) hAl hWt
      cases hA : stepLogOpFET ecfg stackLen symMap allocaMap rd op fe wlog wt al <;>
        cases hB : stepLogOpFE ecfg stackLen symMap allocaMap rd op fe wlog <;>
        simp only [hA, hB] at h1
      · trivial
      · rename_i p1 p2; rcases p1 with ⟨fe1, wl1, wt1, al1⟩; rcases p2 with ⟨fe2, wl2⟩
        rcases h1 with ⟨rfl, rfl, hAl1, hWt1⟩
        cases op <;> simp only [strictDFE_eq, dForceTrie_eq, MlKemV5SymEngine.strictWlog_eq] <;>
          exact stepLogOpsFET_eq rest hAl1 hWt1

private def stepLogBr (ecfg : ExtCfg) (stackLen : Nat)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (rd : Nat → MemW → Nat → Option ExtVal) (blk : V4Block)
    (sargs : List ExtVal) (wlog : List WriteEntry) :
    Option (BlockId × List ExtVal × List WriteEntry) :=
  match blk.term with
  | .br nextBlk argVars =>
      match stepLogOpsFE ecfg stackLen symMap allocaMap rd blk.ops (DChunkEnv.ofArgs sargs) wlog with
      | none => none
      | some (fe', wlog') =>
          some (nextBlk, argVars.map (extEnvGetFE fe'), wlog')
  | _ => none

private def stepLogBrT (ecfg : ExtCfg) (stackLen : Nat)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (rd : Nat → MemW → Nat → Option ExtVal) (blk : V4Block)
    (sargs : List ExtVal) (wlog : List WriteEntry)
    (wt : MlKemV5SymEngine.NatTrie WriteEntry) (al : Bool) :
    Option (BlockId × List ExtVal × List WriteEntry × MlKemV5SymEngine.NatTrie WriteEntry × Bool) :=
  match blk.term with
  | .br nb na =>
      match stepLogOpsFET ecfg stackLen symMap allocaMap rd blk.ops (DChunkEnv.ofArgs sargs) wlog wt al with
      | none => none
      | some (fe', wlog', wt', al') => some (nb, na.map (extEnvGetFE fe'), wlog', wt', al')
  | _ => none

private theorem stepLogBrT_eq {ecfg : ExtCfg} {stackLen : Nat}
    {symMap : SymId → Int → Option ExtVal} {allocaMap : AllocaId → Int → Option ExtVal}
    {rd : Nat → MemW → Nat → Option ExtVal} {blk : V4Block}
    {sargs : List ExtVal} {wlog : List WriteEntry}
    {wt : MlKemV5SymEngine.NatTrie WriteEntry} {al : Bool}
    (hAl : al = dWlogAllAligned8 wlog) (hWt : al = true → wt = dWlogToTrie wlog) :
    match stepLogBrT ecfg stackLen symMap allocaMap rd blk sargs wlog wt al,
          stepLogBr ecfg stackLen symMap allocaMap rd blk sargs wlog with
    | none, none => True
    | some (b1, s1, wl1, wt1, al1), some (b2, s2, wl2) =>
        b1 = b2 ∧ s1 = s2 ∧ wl1 = wl2 ∧ al1 = dWlogAllAligned8 wl1 ∧ (al1 = true → wt1 = dWlogToTrie wl1)
    | _, _ => False := by
  unfold stepLogBrT stepLogBr
  cases blk.term with
  | br nb na =>
      have hOps := stepLogOpsFET_eq (ecfg := ecfg) (stackLen := stackLen) (symMap := symMap)
        (allocaMap := allocaMap) (rd := rd) blk.ops (fe := DChunkEnv.ofArgs sargs) hAl hWt
      cases hA : stepLogOpsFET ecfg stackLen symMap allocaMap rd blk.ops (DChunkEnv.ofArgs sargs) wlog wt al <;>
        cases hB : stepLogOpsFE ecfg stackLen symMap allocaMap rd blk.ops (DChunkEnv.ofArgs sargs) wlog <;>
        simp only [hA, hB] at hOps
      · trivial
      · rename_i p1 p2; rcases p1 with ⟨fe1, wl1, wt1, al1⟩; rcases p2 with ⟨fe2, wl2⟩
        rcases hOps with ⟨rfl, rfl, hAl1, hWt1⟩
        exact ⟨rfl, rfl, rfl, hAl1, hWt1⟩
  | _ => trivial

private theorem bufReaches_br_of_stepLogBr {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64} {rs : RegEnv}
    {Stop : StepOutcome → BufMem → Prop}
    {ecfg : ExtCfg} {bases : Nat → BitVec 64} {stackLen : Nat}
    {symMap : SymId → Int → Option ExtVal} {allocaMap : AllocaId → Int → Option ExtVal}
    {rd : Nat → MemW → Nat → Option ExtVal}
    {b nextBlk : BlockId} {blk : V4Block} {sargs nextSArgs : List ExtVal}
    {wlog wlog' : List WriteEntry} {stack0 : List (BitVec 8)} {mTail : BufMem}
    (hBlk : mlkemV5Decaps768_l1.blocks[b]? = some blk)
    (hAlign : ecfg.align0 = true → (bases 0).toNat % 16 = 0)
    (hLen0 : stack0.length = stackLen) (hBnd0 : stackLen ≤ 2 ^ 64)
    (hSym : ∀ s addend ev, symMap s addend = some ev → ev.Matches bases (.int .w64 (symAddr s + BitVec.ofInt 64 addend)))
    (hAlloca : ∀ slot off ev, allocaMap slot off = some ev → ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)))
    (hRd0 : ∀ w off ev, rd 0 w off = some ev → off + w.bytes ≤ stackLen ∧ Val.decodeLE w ((stack0.drop off).take w.bytes) = ev.eval bases)
    (hRdTail : ∀ bi w off ev, rd (bi + 1) w off = some ev → ∃ c, mTail[bi]? = some c ∧ c.read (bases (bi + 1) + BitVec.ofNat 64 off) w = some (ev.eval bases))
    (hEx : extEnvAllExact sargs.reverse = true)
    (hVal0 : wlogValid stackLen wlog = true)
    (hStep : stepLogBr ecfg stackLen symMap allocaMap rd blk sargs wlog = some (nextBlk, nextSArgs, wlog'))
    (hCont : wlogValid stackLen wlog' = true →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        nextBlk (nextSArgs.map (ExtVal.eval bases)) rs
        (.init (bases 0) .full (applyWritesRev bases stack0 wlog') :: mTail) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      b (sargs.map (ExtVal.eval bases)) rs
      (.init (bases 0) .full (applyWritesRev bases stack0 wlog) :: mTail) arm64BufRawSem := by
  unfold stepLogBr at hStep
  cases hTerm : blk.term with
  | br nb argVars =>
      rw [hTerm] at hStep
      cases hOpsFE : stepLogOpsFE ecfg stackLen symMap allocaMap rd blk.ops (DChunkEnv.ofArgs sargs) wlog with
      | none => simp [hOpsFE] at hStep
      | some p =>
          rcases p with ⟨fe', wlog''⟩
          simp only [hOpsFE, Option.some.injEq, Prod.mk.injEq] at hStep
          rcases hStep with ⟨rfl, rfl, rfl⟩
          have hEqOps := stepLogOpsFE_eq (ecfg := ecfg) (stackLen := stackLen) (symMap := symMap)
            (allocaMap := allocaMap) (rd := rd) blk.ops (DChunkEnv.toList_ofArgs sargs) (wlog := wlog)
          rw [hOpsFE] at hEqOps
          cases hOps : MlKemV5SymEngine.stepLogOps ecfg stackLen symMap allocaMap rd blk.ops sargs.reverse wlog with
          | none => rw [hOps] at hEqOps; exact False.elim hEqOps
          | some p2 =>
              rcases p2 with ⟨senv', wlog2⟩
              rw [hOps] at hEqOps; rcases hEqOps with ⟨hE', rfl⟩
              have hOpsFast : stepLogOpsFast ecfg stackLen symMap allocaMap rd blk.ops sargs.reverse wlog = some (senv', wlog'') := by
                rw [MlKemV5SymEngine.stepLogOpsFast_eq]; exact hOps
              have hMapEq : argVars.map (extEnvGetFE fe') = argVars.map (MlKemV5SymEngine.extEnvGet senv') :=
                List.map_congr_left fun v _ => extEnvGetFE_eq hE' v
              rw [hMapEq] at hCont
              refine BufReaches.step_blk_eq hBlk (promoteBlock_empty_ops b blk) ?_
              rw [hTerm, ← List.map_reverse, ← List.append_nil (blk.ops.map PromotedOp.orig)]
              refine MlKemV5SymEngine.bufFuncMReaches_of_stepLogOpsFast hAlign hLen0 hBnd0 hSym hAlloca
                hRd0 hRdTail hEx hVal0 hOpsFast ?_
              intro hVal'
              simp only [evalPromotedOps, evalPromotedTerm]
              rw [envGetList_extMap]
              exact .ret (hCont hVal')
  | condBr _ _ _ _ _ | ret _ | switch _ _ _ | tailCall _ _ | tailCallInd _ _ | unreachable => simp [hTerm] at hStep

private theorem applyWritesRev_lookupWlog (bases : Nat → BitVec 64) (bs : List (BitVec 8))
    {off : Nat} {w : MemW} {ev : ExtVal} :
    ∀ {wlog : List WriteEntry},
      wlogValid bs.length wlog = true →
      lookupWlog off w wlog = some ev →
      off + w.bytes ≤ bs.length ∧ extValIsExact ev = true ∧
      ((applyWritesRev bases bs wlog).drop off).take w.bytes = Val.encodeLE w (ev.eval bases)
  | [], _, h => by cases h
  | e :: rest, hVal, h => by
      simp only [wlogValid, List.all_cons, Bool.and_eq_true, Nat.ble_eq] at hVal
      rcases hVal with ⟨⟨hEnd, hExact⟩, hRestVal⟩
      have hRestLen := applyWritesRev_length bases bs rest hRestVal
      have hEncLen : (Val.encodeLE e.w (e.sval.eval bases)).length = e.w.bytes := Val.encodeLE_length _ _
      simp only [lookupWlog] at h
      split at h
      · rename_i hMatch
        simp only [Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hMatch
        rcases hMatch with ⟨⟨rfl, rfl⟩, _⟩
        refine ⟨hEnd, hExact, ?_⟩
        simp only [applyWritesRev]
        have hUp := updateBytes_slice_eq (bs := applyWritesRev bases bs rest) (off := e.off)
          (patch := Val.encodeLE e.w (e.sval.eval bases)) (by rw [hRestLen, hEncLen]; exact hEnd)
        rwa [hEncLen] at hUp
      · split at h
        · rename_i _ hDisj
          have ⟨hF, hEx, hSl⟩ := applyWritesRev_lookupWlog bases bs hRestVal h
          refine ⟨hF, hEx, ?_⟩
          simp only [applyWritesRev]
          rw [MlKemV5SymEngine.disjointRange_iff] at hDisj
          have hDisj' : off + w.bytes ≤ e.off ∨ e.off + (Val.encodeLE e.w (e.sval.eval bases)).length ≤ off := by
            rw [hEncLen]; exact hDisj
          rw [updateBytes_slice_disjoint (by rw [hRestLen, hEncLen]; exact hEnd) hDisj', hSl]
        · cases h

private theorem applyWritesRev_slot128 {bases : Nat → BitVec 64} {bs : List (BitVec 8)}
    {wlog : List WriteEntry} {off : Nat} {v : BitVec 128}
    (hVal : wlogValid bs.length wlog = true)
    (hLk : lookupWlog off .w128 wlog = some (.val (.v128 v))) :
    ((applyWritesRev bases bs wlog).drop off).take 16 = leBytes128 v :=
  (applyWritesRev_lookupWlog bases bs hVal hLk).2.2

private theorem applyWritesRev_slot64 {bases : Nat → BitVec 64} {bs : List (BitVec 8)}
    {wlog : List WriteEntry} {off : Nat} {v : BitVec 64}
    (hVal : wlogValid bs.length wlog = true)
    (hLk : lookupWlog off .w64 wlog = some (.val (.int .w64 v))) :
    ((applyWritesRev bases bs wlog).drop off).take 8 = leBytes64 v :=
  (applyWritesRev_lookupWlog bases bs hVal hLk).2.2

private theorem applyWritesRev_slot128_lo {bases : Nat → BitVec 64} {bs : List (BitVec 8)}
    {wlog : List WriteEntry} {off : Nat} {v : BitVec 128}
    (hVal : wlogValid bs.length wlog = true)
    (hLk : lookupWlog off .w128 wlog = some (.val (.v128 v))) :
    ((applyWritesRev bases bs wlog).drop off).take 8 = leBytes64 (v.truncate 64) := by
  have h16 := applyWritesRev_slot128 (bases := bases) hVal hLk
  have hS := slice_of_slice (bs := applyWritesRev bases bs wlog) (o1 := off) (l1 := 16) (o2 := 0) (l2 := 8) (by decide)
  rw [Nat.add_zero] at hS; rw [← hS, h16, List.drop_zero]
  conv_lhs => rw [show v = join2x64 (v.truncate 64) (lane64 v 1) by unfold join2x64 lane64; bv_solve]
  rw [leBytes128_join2x64, List.take_append_of_le_length (by simp [AtomSep.Pure.leBytes64_length])]
  simp

private theorem applyWritesRev_slot128_hi {bases : Nat → BitVec 64} {bs : List (BitVec 8)}
    {wlog : List WriteEntry} {off : Nat} {v : BitVec 128}
    (hVal : wlogValid bs.length wlog = true)
    (hLk : lookupWlog off .w128 wlog = some (.val (.v128 v))) :
    ((applyWritesRev bases bs wlog).drop (off + 8)).take 8 = leBytes64 (lane64 v 1) := by
  have h16 := applyWritesRev_slot128 (bases := bases) hVal hLk
  have hS := slice_of_slice (bs := applyWritesRev bases bs wlog) (o1 := off) (l1 := 16) (o2 := 8) (l2 := 8) (by decide)
  rw [← hS, h16]
  conv_lhs => rw [show v = join2x64 (v.truncate 64) (lane64 v 1) by unfold join2x64 lane64; bv_solve]
  rw [leBytes128_join2x64, List.drop_append, AtomSep.Pure.leBytes64_length, Nat.sub_self, List.drop_zero,
    List.drop_of_length_le (by rw [AtomSep.Pure.leBytes64_length]), List.nil_append,
    List.take_of_length_le (by rw [AtomSep.Pure.leBytes64_length])]


private def wlogInSampleWritten (wlog : List WriteEntry) : Bool :=
  wlog.all (fun e => rangeInSampleWritten e.off e.w.bytes)

private theorem wlogDisjoint_single_of_range {wlog : List WriteEntry} {off len i : Nat}
    (h : wlogDisjoint off len wlog = true) (h1 : off ≤ i) (h2 : i < off + len) :
    wlogDisjoint i 1 wlog = true := by
  simp only [wlogDisjoint, List.all_eq_true] at h ⊢
  intro e he
  have hE := h e he
  rw [MlKemV5SymEngine.disjointRange_iff] at hE ⊢; omega

private theorem wlogDisjoint_of_inSampleWritten {wlog : List WriteEntry}
    (h : wlogInSampleWritten wlog = true) {i : Nat} (hNot : ¬ sampleWritten i) :
    wlogDisjoint i 1 wlog = true := by
  simp only [wlogInSampleWritten, wlogDisjoint, List.all_eq_true] at h ⊢
  intro e he
  have hE := h e he
  simp only [rangeInSampleWritten, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hE
  rw [MlKemV5SymEngine.disjointRange_iff]
  by_contra hC
  exact hNot (by unfold sampleWritten; rcases hE with (((((((h1 | h1) | h1) | h1) | h1) | h1) | h1) | h1) | h1 <;> omega)

private def KParamSpec.toExtVal (rnd : Nat) (scExt : Nat → ExtVal) (s0 s1 : KeccakState) : KParamSpec → ExtVal
  | .rnd => .val (.int .w64 (BitVec.ofNat 64 (8 * rnd)))
  | .rcPtr => .ptr 1 0
  | .sc idx => scExt idx
  | .lane l => .val (.v128 (dualLane s0 s1 l))

private theorem KParamSpec.toExtVal_eval {bases : Nat → BitVec 64} {rcBase : BitVec 64}
    (hB1 : bases 1 = rcBase) (rnd : Nat) (scExt : Nat → ExtVal) (s0 s1 : KeccakState) (p : KParamSpec) :
    (p.toExtVal rnd scExt s0 s1).eval bases =
      p.evalVal rcBase rnd (fun k => (scExt k).eval bases) s0 s1 := by
  cases p with
  | rnd => simp [KParamSpec.toExtVal, KParamSpec.evalVal, ExtVal.eval]
  | rcPtr => simp [KParamSpec.toExtVal, KParamSpec.evalVal, ExtVal.eval, hB1]
  | sc idx => simp [KParamSpec.toExtVal, KParamSpec.evalVal]
  | lane l => simp [KParamSpec.toExtVal, KParamSpec.evalVal, ExtVal.eval]

private def rdSpills128 (spills : List (Nat × Nat)) (s0 s1 : KeccakState)
    (bi : Nat) (w : MemW) (off : Nat) : Option ExtVal :=
  if bi == 0 && w == .w128 then
    (spills.find? (fun p => p.1 == off)).map (fun p => .val (.v128 (dualLane s0 s1 p.2)))
  else none

private def rdSpills128Two (spA spB : List (Nat × Nat)) (sA0 sA1 sB0 sB1 : KeccakState)
    (bi : Nat) (w : MemW) (off : Nat) : Option ExtVal :=
  match rdSpills128 spA sA0 sA1 bi w off with
  | some v => some v
  | none => rdSpills128 spB sB0 sB1 bi w off

private theorem rdSpills128_sound {bases : Nat → BitVec 64} {spills : List (Nat × Nat)}
    {s0 s1 : KeccakState} {stack : List (BitVec 8)}
    (hBnd : ∀ p ∈ spills, p.1 + 16 ≤ 25792)
    (hSp : ∀ p ∈ spills, (stack.drop p.1).take 16 = leBytes128 (dualLane s0 s1 p.2))
    {w : MemW} {off : Nat} {ev : ExtVal}
    (hRd : rdSpills128 spills s0 s1 0 w off = some ev) :
    off + w.bytes ≤ 25792 ∧ Val.decodeLE w ((stack.drop off).take w.bytes) = ev.eval bases := by
  unfold rdSpills128 at hRd
  cases w <;> simp only [beq_self_eq_true, Bool.true_and, reduceCtorEq, ↓reduceIte,
    Option.map_eq_some_iff] at hRd
  rcases hRd with ⟨p, hFind, rfl⟩
  have hMem := List.mem_of_find?_eq_some hFind
  have hEq := List.find?_some hFind; simp only [beq_iff_eq] at hEq
  subst hEq
  refine ⟨hBnd p hMem, ?_⟩
  rw [hSp p hMem]
  change Val.decodeLE .w128 (Val.encodeLE .w128 (.v128 _)) = _
  exact Val.decodeLE_encodeLE .w128 rfl

private theorem rdSpills128Two_sound {bases : Nat → BitVec 64} {spA spB : List (Nat × Nat)}
    {sA0 sA1 sB0 sB1 : KeccakState} {stack : List (BitVec 8)}
    (hBndA : ∀ p ∈ spA, p.1 + 16 ≤ 25792) (hSpA : ∀ p ∈ spA, (stack.drop p.1).take 16 = leBytes128 (dualLane sA0 sA1 p.2))
    (hBndB : ∀ p ∈ spB, p.1 + 16 ≤ 25792) (hSpB : ∀ p ∈ spB, (stack.drop p.1).take 16 = leBytes128 (dualLane sB0 sB1 p.2))
    {w : MemW} {off : Nat} {ev : ExtVal}
    (hRd : rdSpills128Two spA spB sA0 sA1 sB0 sB1 0 w off = some ev) :
    off + w.bytes ≤ 25792 ∧ Val.decodeLE w ((stack.drop off).take w.bytes) = ev.eval bases := by
  unfold rdSpills128Two at hRd
  cases hA : rdSpills128 spA sA0 sA1 0 w off with
  | some v => rw [hA] at hRd; cases hRd; exact rdSpills128_sound hBndA hSpA hA
  | none => rw [hA] at hRd; exact rdSpills128_sound hBndB hSpB hRd


private theorem slice168_of_pairs10_wlog {bases : Nat → BitVec 64} {bs : List (BitVec 8)}
    {wlog : List WriteEntry} {baseOff : Nat} {st : KeccakState}
    (hLen : bs.length = 25792) (hFit : baseOff + 168 ≤ 25792)
    (hVal : wlogValid 25792 wlog = true)
    (hPairs : (List.range 10).map (fun k => lookupWlog (baseOff + 16 * k) .w128 wlog) =
      (List.range 10).map (fun k => some (.val (.v128 (join2x64 (st.getD (2 * k) 0#64) (st.getD (2 * k + 1) 0#64))))))
    (hLast : lookupWlog (baseOff + 160) .w64 wlog = some (.val (.int .w64 (st.getD 20 0#64)))) :
    ((applyWritesRev bases bs wlog).drop baseOff).take 168 = CryptoGames.SHA3.keccakExtractRate 21 st := by
  have hVal' : wlogValid bs.length wlog = true := by rw [hLen]; exact hVal
  have hOutLen := applyWritesRev_length bases bs wlog hVal'
  have hAll := forall_of_map_eq hPairs
  refine slice168_of_words21 (by omega) ?_
  intro l hl
  by_cases h20 : l = 20
  · subst h20; exact applyWritesRev_slot64 hVal' hLast
  · have hk : l / 2 < 10 := by omega
    have hP := hAll (l / 2) (List.mem_range.mpr hk)
    by_cases hEven : l % 2 = 0
    · have hOff : baseOff + 8 * l = baseOff + 16 * (l / 2) := by omega
      have hL : 2 * (l / 2) = l := by omega
      rw [hOff, applyWritesRev_slot128_lo hVal' hP, join2x64_truncate64, hL]
    · have hOff : baseOff + 8 * l = baseOff + 16 * (l / 2) + 8 := by omega
      have hL : 2 * (l / 2) + 1 = l := by omega
      rw [hOff, applyWritesRev_slot128_hi hVal' hP, lane64_join2x64_1, hL]

private theorem slice168_of_zip1_wlog {bases : Nat → BitVec 64} {bs : List (BitVec 8)}
    {wlog : List WriteEntry} {baseOff : Nat} {s0 s1 : KeccakState}
    (hLen : bs.length = 25792) (hFit : baseOff + 168 ≤ 25792)
    (hVal : wlogValid 25792 wlog = true)
    (hPairs : (List.range 10).map (fun k => lookupWlog (baseOff + 16 * k) .w128 wlog) =
      (List.range 10).map (fun k => some (.val (.v128 (simdZip1_2d (dualLane s0 s1 (2 * k)) (dualLane s0 s1 (2 * k + 1)))))))
    (hLast : lookupWlog (baseOff + 160) .w64 wlog = some (.val (.int .w64 ((dualLane s0 s1 20).truncate 64)))) :
    ((applyWritesRev bases bs wlog).drop baseOff).take 168 = CryptoGames.SHA3.keccakExtractRate 21 s0 := by
  simp only [simdZip1_2d_dualLane] at hPairs
  simp only [dualLane_truncate64] at hLast
  exact slice168_of_pairs10_wlog hLen hFit hVal hPairs hLast

private theorem slice168_of_zip2_wlog {bases : Nat → BitVec 64} {bs : List (BitVec 8)}
    {wlog : List WriteEntry} {baseOff : Nat} {s0 s1 : KeccakState}
    (hLen : bs.length = 25792) (hFit : baseOff + 168 ≤ 25792)
    (hVal : wlogValid 25792 wlog = true)
    (hPairs : (List.range 10).map (fun k => lookupWlog (baseOff + 16 * k) .w128 wlog) =
      (List.range 10).map (fun k => some (.val (.v128 (simdZip2_2d (dualLane s0 s1 (2 * k)) (dualLane s0 s1 (2 * k + 1)))))))
    (hLast : lookupWlog (baseOff + 160) .w64 wlog = some (.val (.int .w64 (lane64 (dualLane s0 s1 20) 1)))) :
    ((applyWritesRev bases bs wlog).drop baseOff).take 168 = CryptoGames.SHA3.keccakExtractRate 21 s1 := by
  simp only [simdZip2_2d_dualLane] at hPairs
  simp only [lane64_dualLane_1] at hLast
  exact slice168_of_pairs10_wlog hLen hFit hVal hPairs hLast


private theorem slice168_of_zip2_zext_wlog {bases : Nat → BitVec 64} {bs : List (BitVec 8)}
    {wlog : List WriteEntry} {baseOff : Nat} {s0 s1 : KeccakState}
    (hLen : bs.length = 25792) (hFit : baseOff + 168 ≤ 25792)
    (hVal : wlogValid 25792 wlog = true)
    (hPairs : (List.range 10).map (fun k => lookupWlog (baseOff + 16 * k) .w128 wlog) =
      (List.range 10).map (fun k => some (.val (.v128 (simdZip2_2d (dualLane s0 s1 (2 * k)) (dualLane s0 s1 (2 * k + 1)))))))
    (hLast : lookupWlog (baseOff + 160) .w64 wlog = some (.val (.int .w64 (((lane64 (dualLane s0 s1 20) 1).zeroExtend 128).truncate 64)))) :
    ((applyWritesRev bases bs wlog).drop baseOff).take 168 = CryptoGames.SHA3.keccakExtractRate 21 s1 := by
  rw [show ((lane64 (dualLane s0 s1 20) 1).zeroExtend 128).truncate 64 = lane64 (dualLane s0 s1 20) 1 by bv_solve] at hLast
  exact slice168_of_zip2_wlog hLen hFit hVal hPairs hLast

private def rdPairs128 (spills : List (Nat × Nat)) (st : KeccakState)
    (bi : Nat) (w : MemW) (off : Nat) : Option ExtVal :=
  if bi == 0 && w == .w128 then
    (spills.find? (fun p => p.1 == off)).map (fun p => .val (.v128 (join2x64 (st.getD p.2 0#64) (st.getD (p.2 + 1) 0#64))))
  else none

private theorem rdPairs128_sound {bases : Nat → BitVec 64} {spills : List (Nat × Nat)}
    {st : KeccakState} {stack : List (BitVec 8)}
    (hBnd : ∀ p ∈ spills, p.1 + 16 ≤ 25792)
    (hSp : ∀ p ∈ spills, (stack.drop p.1).take 16 = leBytes128 (join2x64 (st.getD p.2 0#64) (st.getD (p.2 + 1) 0#64)))
    {w : MemW} {off : Nat} {ev : ExtVal}
    (hRd : rdPairs128 spills st 0 w off = some ev) :
    off + w.bytes ≤ 25792 ∧ Val.decodeLE w ((stack.drop off).take w.bytes) = ev.eval bases := by
  unfold rdPairs128 at hRd
  cases w <;> simp only [beq_self_eq_true, Bool.true_and, reduceCtorEq, ↓reduceIte,
    Option.map_eq_some_iff] at hRd
  rcases hRd with ⟨p, hFind, rfl⟩
  have hMem := List.mem_of_find?_eq_some hFind
  have hEq := List.find?_some hFind; simp only [beq_iff_eq] at hEq
  subst hEq
  refine ⟨hBnd p hMem, ?_⟩
  rw [hSp p hMem]
  change Val.decodeLE .w128 (Val.encodeLE .w128 (.v128 _)) = _
  exact Val.decodeLE_encodeLE .w128 rfl


private def runLogBrChain (ecfg : ExtCfg) (stackLen : Nat)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (rd : Nat → MemW → Nat → Option ExtVal) :
    Nat → BlockId → List ExtVal → List WriteEntry → Option (BlockId × List ExtVal × List WriteEntry)
  | 0, b, sargs, wlog => some (b, sargs, wlog)
  | n + 1, b, sargs, wlog =>
      match mlkemV5Decaps768_l1.blocks[b]? with
      | none => none
      | some blk =>
          match stepLogBr ecfg stackLen symMap allocaMap rd blk sargs wlog with
          | none => none
          | some (nb, ns, nw) =>
              if extEnvAllExact ns.reverse then
                runLogBrChain ecfg stackLen symMap allocaMap rd n nb ns nw
              else none

private def runLogBrChainT (ecfg : ExtCfg) (stackLen : Nat)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (rd : Nat → MemW → Nat → Option ExtVal) :
    Nat → BlockId → List ExtVal → List WriteEntry → MlKemV5SymEngine.NatTrie WriteEntry → Bool →
    Option (BlockId × List ExtVal × List WriteEntry × MlKemV5SymEngine.NatTrie WriteEntry × Bool)
  | 0, b, sargs, wlog, wt, al => some (b, sargs, wlog, wt, al)
  | n + 1, b, sargs, wlog, wt, al =>
      match mlkemV5Decaps768_l1.blocks[b]? with
      | none => none
      | some blk =>
          match stepLogBrT ecfg stackLen symMap allocaMap rd blk sargs wlog wt al with
          | none => none
          | some (nb, ns, nw, wt', al') =>
              if extEnvAllExact ns.reverse then
                runLogBrChainT ecfg stackLen symMap allocaMap rd n nb ns nw wt' al'
              else none

private theorem runLogBrChainT_eq {ecfg : ExtCfg} {stackLen : Nat}
    {symMap : SymId → Int → Option ExtVal} {allocaMap : AllocaId → Int → Option ExtVal}
    {rd : Nat → MemW → Nat → Option ExtVal} :
    ∀ (n : Nat) (b : BlockId) (sargs : List ExtVal) (wlog : List WriteEntry)
      (wt : MlKemV5SymEngine.NatTrie WriteEntry) (al : Bool),
      al = dWlogAllAligned8 wlog → (al = true → wt = dWlogToTrie wlog) →
      match runLogBrChainT ecfg stackLen symMap allocaMap rd n b sargs wlog wt al,
            runLogBrChain ecfg stackLen symMap allocaMap rd n b sargs wlog with
      | none, none => True
      | some (b1, s1, wl1, wt1, al1), some (b2, s2, wl2) =>
          b1 = b2 ∧ s1 = s2 ∧ wl1 = wl2 ∧ al1 = dWlogAllAligned8 wl1 ∧ (al1 = true → wt1 = dWlogToTrie wl1)
      | _, _ => False
  | 0, _, _, _, _, _, hAl, hWt => ⟨rfl, rfl, rfl, hAl, hWt⟩
  | n + 1, b, sargs, wlog, wt, al, hAl, hWt => by
      simp only [runLogBrChainT, runLogBrChain]
      cases mlkemV5Decaps768_l1.blocks[b]? with
      | none => trivial
      | some blk =>
          dsimp only
          have hBr := stepLogBrT_eq (ecfg := ecfg) (stackLen := stackLen) (symMap := symMap)
            (allocaMap := allocaMap) (rd := rd) (blk := blk) (sargs := sargs) hAl hWt
          cases hA : stepLogBrT ecfg stackLen symMap allocaMap rd blk sargs wlog wt al <;>
            cases hB : stepLogBr ecfg stackLen symMap allocaMap rd blk sargs wlog <;>
            simp only [hA, hB] at hBr
          · trivial
          · rename_i p1 p2; rcases p1 with ⟨nb1, ns1, nw1, wt1, al1⟩; rcases p2 with ⟨nb2, ns2, nw2⟩
            rcases hBr with ⟨rfl, rfl, rfl, hAl1, hWt1⟩
            cases hEx : extEnvAllExact ns1.reverse with
            | false => simp [hEx]
            | true => simp only [hEx, ↓reduceIte]; exact runLogBrChainT_eq n nb1 ns1 nw1 wt1 al1 hAl1 hWt1

private theorem bufReaches_runLogBrChain {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64} {rs : RegEnv}
    {Stop : StepOutcome → BufMem → Prop}
    {ecfg : ExtCfg} {bases : Nat → BitVec 64} {stackLen : Nat}
    {symMap : SymId → Int → Option ExtVal} {allocaMap : AllocaId → Int → Option ExtVal}
    {rd : Nat → MemW → Nat → Option ExtVal}
    {stack0 : List (BitVec 8)} {mTail : BufMem}
    (hAlign : ecfg.align0 = true → (bases 0).toNat % 16 = 0)
    (hLen0 : stack0.length = stackLen) (hBnd0 : stackLen ≤ 2 ^ 64)
    (hSym : ∀ s addend ev, symMap s addend = some ev → ev.Matches bases (.int .w64 (symAddr s + BitVec.ofInt 64 addend)))
    (hAlloca : ∀ slot off ev, allocaMap slot off = some ev → ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)))
    (hRd0 : ∀ w off ev, rd 0 w off = some ev → off + w.bytes ≤ stackLen ∧ Val.decodeLE w ((stack0.drop off).take w.bytes) = ev.eval bases)
    (hRdTail : ∀ bi w off ev, rd (bi + 1) w off = some ev → ∃ c, mTail[bi]? = some c ∧ c.read (bases (bi + 1) + BitVec.ofNat 64 off) w = some (ev.eval bases)) :
    ∀ (n : Nat) {b bEnd : BlockId} {sargs sargsEnd : List ExtVal} {wlog wlogEnd : List WriteEntry},
      extEnvAllExact sargs.reverse = true →
      wlogValid stackLen wlog = true →
      runLogBrChain ecfg stackLen symMap allocaMap rd n b sargs wlog = some (bEnd, sargsEnd, wlogEnd) →
      (wlogValid stackLen wlogEnd = true →
        BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
          bEnd (sargsEnd.map (ExtVal.eval bases)) rs
          (.init (bases 0) .full (applyWritesRev bases stack0 wlogEnd) :: mTail) arm64BufRawSem) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        b (sargs.map (ExtVal.eval bases)) rs
        (.init (bases 0) .full (applyWritesRev bases stack0 wlog) :: mTail) arm64BufRawSem
  | 0, _, _, _, _, _, _, _, hVal0, hRun, hCont => by
      simp only [runLogBrChain, Option.some.injEq, Prod.mk.injEq] at hRun
      rcases hRun with ⟨rfl, rfl, rfl⟩; exact hCont hVal0
  | n + 1, b, bEnd, sargs, sargsEnd, wlog, wlogEnd, hEx, hVal0, hRun, hCont => by
      simp only [runLogBrChain] at hRun
      cases hBlk : mlkemV5Decaps768_l1.blocks[b]? with
      | none => simp [hBlk] at hRun
      | some blk =>
          cases hSt : stepLogBr ecfg stackLen symMap allocaMap rd blk sargs wlog with
          | none => simp [hBlk, hSt] at hRun
          | some p =>
              rcases p with ⟨nb, ns, nw⟩
              simp only [hBlk, hSt] at hRun
              split at hRun
              · rename_i hExNext
                refine bufReaches_br_of_stepLogBr hBlk hAlign hLen0 hBnd0 hSym hAlloca hRd0 hRdTail
                  hEx hVal0 hSt ?_
                intro hValMid
                exact bufReaches_runLogBrChain hAlign hLen0 hBnd0 hSym hAlloca hRd0 hRdTail
                  n hExNext hValMid hRun hCont
              · cases hRun

private theorem runLogBrChain_eval_extract {α : Type}
    {ecfg : ExtCfg} {stackLen : Nat}
    {symMap : SymId → Int → Option ExtVal} {allocaMap : AllocaId → Int → Option ExtVal}
    {rd : Nat → MemW → Nat → Option ExtVal}
    {n : Nat} {b bEnd : BlockId} {sargs : List ExtVal} {wlog : List WriteEntry}
    {f : List ExtVal → List WriteEntry → α} {res : α}
    (h : (match runLogBrChain ecfg stackLen symMap allocaMap rd n b sargs wlog with
          | some (b', s', w') => if Nat.beq b' bEnd then some (f s' w') else none
          | none => none) = some res) :
    ∃ s' w', runLogBrChain ecfg stackLen symMap allocaMap rd n b sargs wlog = some (bEnd, s', w') ∧
      f s' w' = res := by
  cases hR : runLogBrChain ecfg stackLen symMap allocaMap rd n b sargs wlog with
  | none => simp [hR] at h
  | some p =>
    rcases p with ⟨b', s', w'⟩
    simp only [hR] at h
    cases hEq : Nat.beq b' bEnd with
    | false => simp [hEq] at h
    | true =>
      simp only [hEq, ↓reduceIte, Option.some.injEq] at h
      have hb : b' = bEnd := Nat.beq_eq.mp hEq
      subst hb
      exact ⟨s', w', rfl, h⟩

private def lookupWlogOrRd128 (rd : Nat → MemW → Nat → Option ExtVal)
    (wlog : List WriteEntry) (off : Nat) : Option (BitVec 128) :=
  match lookupWlog off .w128 wlog with
  | some (.val (.v128 v)) => some v
  | _ =>
    if wlogDisjoint off 16 wlog then
      match rd 0 .w128 off with
      | some (.val (.v128 v)) => some v
      | _ => none
    else none

private theorem applyWritesRev_lookupWlogOrRd128 {bases : Nat → BitVec 64} {bs : List (BitVec 8)}
    {rd : Nat → MemW → Nat → Option ExtVal} {wlog : List WriteEntry} {off : Nat} {v : BitVec 128}
    (hLen : bs.length = 25792)
    (hRd0 : ∀ w off ev, rd 0 w off = some ev → off + w.bytes ≤ 25792 ∧ Val.decodeLE w ((bs.drop off).take w.bytes) = ev.eval bases)
    (hVal : wlogValid 25792 wlog = true)
    (hLk : lookupWlogOrRd128 rd wlog off = some v) :
    ((applyWritesRev bases bs wlog).drop off).take 16 = leBytes128 v := by
  have hVal' : wlogValid bs.length wlog = true := by rw [hLen]; exact hVal
  have hFallback : (if wlogDisjoint off 16 wlog then
      match rd 0 .w128 off with
      | some (.val (.v128 v)) => some v
      | _ => none
    else none) = some v → ((applyWritesRev bases bs wlog).drop off).take 16 = leBytes128 v := by
    intro hF
    split at hF
    · rename_i hDisj
      cases hR : rd 0 .w128 off with
      | none => simp [hR] at hF
      | some ev =>
          rw [hR] at hF
          cases ev with
          | val vv =>
              cases vv with
              | v128 v' =>
                  simp only [Option.some.injEq] at hF; subst hF
                  rw [applyWritesRev_disjoint bases bs wlog hVal' hDisj]
                  have ⟨hFit, hDec⟩ := hRd0 .w128 off (.val (.v128 v')) hR
                  have hL : ((bs.drop off).take 16).length = 16 := by
                    simp; have : (MemW.w128).bytes = 16 := rfl; omega
                  have hEnc := Val.encodeLE_decodeLE .w128 hL
                  rw [hDec] at hEnc; exact hEnc.symm
              | int _ _ | bool _ => cases hF
          | _ => cases hF
    · cases hF
  unfold lookupWlogOrRd128 at hLk
  cases hS : lookupWlog off .w128 wlog with
  | none => rw [hS] at hLk; exact hFallback hLk
  | some ev =>
      rw [hS] at hLk
      cases ev with
      | val vv =>
          cases vv with
          | v128 v' => simp only [Option.some.injEq] at hLk; subst hLk; exact applyWritesRev_slot128 hVal' hS
          | int _ _ | bool _ => exact hFallback hLk
      | _ => exact hFallback hLk

private def rdOr (r1 r2 : Nat → MemW → Nat → Option ExtVal)
    (bi : Nat) (w : MemW) (off : Nat) : Option ExtVal :=
  match r1 bi w off with | some v => some v | none => r2 bi w off

private theorem rdOr_sound {bases : Nat → BitVec 64} {stack : List (BitVec 8)}
    {r1 r2 : Nat → MemW → Nat → Option ExtVal}
    (h1 : ∀ w off ev, r1 0 w off = some ev → off + w.bytes ≤ 25792 ∧ Val.decodeLE w ((stack.drop off).take w.bytes) = ev.eval bases)
    (h2 : ∀ w off ev, r2 0 w off = some ev → off + w.bytes ≤ 25792 ∧ Val.decodeLE w ((stack.drop off).take w.bytes) = ev.eval bases)
    {w : MemW} {off : Nat} {ev : ExtVal} (hRd : rdOr r1 r2 0 w off = some ev) :
    off + w.bytes ≤ 25792 ∧ Val.decodeLE w ((stack.drop off).take w.bytes) = ev.eval bases := by
  unfold rdOr at hRd
  cases h : r1 0 w off with
  | some v => rw [h] at hRd; cases hRd; exact h1 w off ev h
  | none => rw [h] at hRd; exact h2 w off ev hRd

private theorem rdOr_tail {r1 r2 : Nat → MemW → Nat → Option ExtVal}
    (h1 : ∀ bi w off ev, r1 (bi + 1) w off = some ev → False)
    (h2 : ∀ bi w off ev, r2 (bi + 1) w off = some ev → False)
    {bi : Nat} {w : MemW} {off : Nat} {ev : ExtVal} (hRd : rdOr r1 r2 (bi + 1) w off = some ev) : False := by
  unfold rdOr at hRd
  cases h : r1 (bi + 1) w off with
  | some v => exact h1 bi w off v h
  | none => rw [h] at hRd; exact h2 bi w off ev hRd

private def rdSpillsList : List (List (Nat × Nat) × KeccakState × KeccakState) →
    Nat → MemW → Nat → Option ExtVal
  | [], _, _, _ => none
  | (sp, s0, s1) :: rest, bi, w, off => rdOr (rdSpills128 sp s0 s1) (rdSpillsList rest) bi w off

private theorem rdSpillsList_sound {bases : Nat → BitVec 64} {stack : List (BitVec 8)} :
    ∀ {es : List (List (Nat × Nat) × KeccakState × KeccakState)},
      (∀ e ∈ es, (∀ p ∈ e.1, p.1 + 16 ≤ 25792) ∧
        ∀ p ∈ e.1, (stack.drop p.1).take 16 = leBytes128 (dualLane e.2.1 e.2.2 p.2)) →
      ∀ {w off ev}, rdSpillsList es 0 w off = some ev →
        off + w.bytes ≤ 25792 ∧ Val.decodeLE w ((stack.drop off).take w.bytes) = ev.eval bases
  | [], _, _, _, _, h => by cases h
  | (sp, s0, s1) :: rest, hAll, _, _, _, h => by
      have hHead := hAll (sp, s0, s1) (List.mem_cons_self ..)
      exact rdOr_sound (fun _ _ _ h1 => rdSpills128_sound hHead.1 hHead.2 h1)
        (fun _ _ _ h2 => rdSpillsList_sound (fun e he => hAll e (List.mem_cons_of_mem _ he)) h2) h

private theorem rdSpillsList_tail :
    ∀ {es : List (List (Nat × Nat) × KeccakState × KeccakState)} {bi w off ev},
      rdSpillsList es (bi + 1) w off = some ev → False
  | [], _, _, _, _, h => by cases h
  | (sp, s0, s1) :: rest, _, _, _, _, h =>
      rdOr_tail (fun _ _ _ _ h1 => by unfold rdSpills128 at h1; simp at h1)
        (fun _ _ _ _ h2 => rdSpillsList_tail h2) h

private def rdSpillsTrieInsert (sp : List (Nat × Nat)) (s0 s1 : KeccakState)
    (t : MlKemV5SymEngine.NatTrie (Nat × BitVec 128)) : MlKemV5SymEngine.NatTrie (Nat × BitVec 128) :=
  sp.foldr (fun p acc => acc.set (Nat.shiftRight p.1 3) (some (p.1, dualLane s0 s1 p.2))) t

private def rdSpillsListTrie : List (List (Nat × Nat) × KeccakState × KeccakState) →
    MlKemV5SymEngine.NatTrie (Nat × BitVec 128)
  | [] => .empty
  | (sp, s0, s1) :: rest => rdSpillsTrieInsert sp s0 s1 (rdSpillsListTrie rest)

private def rdOfSpillsTrie (t : MlKemV5SymEngine.NatTrie (Nat × BitVec 128)) (bi : Nat) (w : MemW) (off : Nat) : Option ExtVal :=
  match bi, w with
  | 0, .w128 =>
      match t.get? (Nat.shiftRight off 3) with
      | some (o, v) => if Nat.beq o off then some (.val (.v128 v)) else none
      | none => none
  | _, _ => none

private theorem rdSpillsTrieInsert_get? {sp : List (Nat × Nat)} {s0 s1 : KeccakState}
    {t : MlKemV5SymEngine.NatTrie (Nat × BitVec 128)} {k : Nat} {ov : Nat × BitVec 128}
    (h : (rdSpillsTrieInsert sp s0 s1 t).get? k = some ov) :
    (∃ p ∈ sp, ov = (p.1, dualLane s0 s1 p.2)) ∨ t.get? k = some ov := by
  induction sp with
  | nil => exact Or.inr h
  | cons p rest ih =>
      simp only [rdSpillsTrieInsert, List.foldr_cons, MlKemV5SymEngine.NatTrie.get?_set] at h
      split at h
      · cases h; exact Or.inl ⟨p, List.mem_cons_self, rfl⟩
      · rcases ih h with ⟨q, hq, hEq⟩ | hT
        · exact Or.inl ⟨q, List.mem_cons_of_mem _ hq, hEq⟩
        · exact Or.inr hT

private theorem rdSpillsListTrie_get? :
    ∀ {es : List (List (Nat × Nat) × KeccakState × KeccakState)} {k : Nat} {ov : Nat × BitVec 128},
      (rdSpillsListTrie es).get? k = some ov →
      ∃ e ∈ es, ∃ p ∈ e.1, ov = (p.1, dualLane e.2.1 e.2.2 p.2)
  | [], _, _, h => by simp [rdSpillsListTrie, MlKemV5SymEngine.NatTrie.get?] at h
  | (sp, s0, s1) :: rest, _, _, h => by
      rcases rdSpillsTrieInsert_get? h with ⟨p, hp, hEq⟩ | hR
      · exact ⟨(sp, s0, s1), List.mem_cons_self, p, hp, hEq⟩
      · rcases rdSpillsListTrie_get? hR with ⟨e, he, p, hp, hEq⟩
        exact ⟨e, List.mem_cons_of_mem _ he, p, hp, hEq⟩

private theorem rdOfSpillsTrie_sound {bases : Nat → BitVec 64} {stack : List (BitVec 8)}
    {es : List (List (Nat × Nat) × KeccakState × KeccakState)}
    (hAll : ∀ e ∈ es, (∀ p ∈ e.1, p.1 + 16 ≤ 25792) ∧
      ∀ p ∈ e.1, (stack.drop p.1).take 16 = leBytes128 (dualLane e.2.1 e.2.2 p.2))
    {w : MemW} {off : Nat} {ev : ExtVal}
    (h : rdOfSpillsTrie (rdSpillsListTrie es) 0 w off = some ev) :
    off + w.bytes ≤ 25792 ∧ Val.decodeLE w ((stack.drop off).take w.bytes) = ev.eval bases := by
  cases w with
  | w128 =>
      simp only [rdOfSpillsTrie] at h
      cases hG : (rdSpillsListTrie es).get? (Nat.shiftRight off 3) with
      | none => rw [hG] at h; cases h
      | some ov =>
          rcases ov with ⟨o, v⟩
          rw [hG] at h; dsimp only at h
          split at h
          · rename_i hBeq; cases h
            have hO : o = off := Nat.eq_of_beq_eq_true hBeq
            subst hO
            rcases rdSpillsListTrie_get? hG with ⟨e, he, p, hp, hEq⟩
            cases hEq
            have ⟨hBnd, hSp⟩ := hAll e he
            refine ⟨hBnd p hp, ?_⟩
            rw [hSp p hp]
            change Val.decodeLE .w128 (Val.encodeLE .w128 (.v128 _)) = _
            exact Val.decodeLE_encodeLE .w128 rfl
          · cases h
  | w8 | w16 | w32 | w64 => cases h

private theorem rdOfSpillsTrie_tail (t : MlKemV5SymEngine.NatTrie (Nat × BitVec 128))
    {bi : Nat} {w : MemW} {off : Nat} {ev : ExtVal} (h : rdOfSpillsTrie t (bi + 1) w off = some ev) : False := by
  cases h

private def dLookupWlogOrRd128Trie (rd : Nat → MemW → Nat → Option ExtVal)
    (wt : MlKemV5SymEngine.NatTrie WriteEntry) (off : Nat) : Option (BitVec 128) :=
  match dLoadWlogTrie off .w128 (rd 0) wt with
  | some (.val (.v128 v)) => some v
  | _ => none

private theorem wlogDisjoint_eq_false_of_lookupWlog_some {off : Nat} {w : MemW} {ev : ExtVal} :
    ∀ {wlog : List WriteEntry}, lookupWlog off w wlog = some ev → wlogDisjoint off w.bytes wlog = false
  | [], h => by cases h
  | e :: rest, h => by
      simp only [lookupWlog] at h
      split at h
      · rename_i hC
        simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hC
        cases hDR : disjointRange off w.bytes e.off e.w.bytes with
        | false => simp only [wlogDisjoint, List.all_cons, hDR, Bool.false_and]
        | true =>
            exfalso; rw [hC.1.1, hC.1.2] at hDR
            simp only [disjointRange, Bool.or_eq_true, Nat.ble_eq] at hDR
            cases w <;> simp [MemW.bytes] at hDR
      · split at h
        · rename_i hD
          simp only [wlogDisjoint, List.all_cons, hD, Bool.true_and]
          exact wlogDisjoint_eq_false_of_lookupWlog_some h
        · cases h

private theorem dLookupWlogOrRd128Trie_eq (rd : Nat → MemW → Nat → Option ExtVal)
    (wlog : List WriteEntry) (hAl : dWlogAllAligned8 wlog = true)
    (off : Nat) (hOff : off % 8 = 0)
    (hRdEx : ∀ v, rd 0 .w128 off = some v → extValIsExact v = true) :
    dLookupWlogOrRd128Trie rd (dWlogToTrie wlog) off = lookupWlogOrRd128 rd wlog off := by
  unfold dLookupWlogOrRd128Trie lookupWlogOrRd128
  rw [dLoadWlogTrie_eq off hOff .w128 (Or.inr rfl) (rd 0) wlog hAl]
  unfold dLoadWlogSpec
  cases hLk : lookupWlog off .w128 wlog with
  | some ev =>
      have hDisjF := wlogDisjoint_eq_false_of_lookupWlog_some hLk
      simp only [MemW.bytes] at hDisjF
      cases ev with
      | val v => cases v <;> simp [hDisjF]
      | _ => simp [hDisjF]
  | none =>
      cases hD : wlogDisjoint off 16 wlog with
      | false => simp
      | true =>
          simp only [↓reduceIte]
          cases hR : rd 0 .w128 off with
          | none => rfl
          | some ev =>
              simp only [Option.bind_some, hRdEx ev hR, ↓reduceIte]

private def rdRowConsts (rho : List (BitVec 8)) (rOpt : Option Nat)
    (bi : Nat) (w : MemW) (off : Nat) : Option ExtVal :=
  if bi == 0 then
    match w, off with
    | .w64, 184 => some (.ptr 0 23832)
    | .w64, 232 => some (.ptr 0 22539)
    | .w64, 240 => some (.ptr 0 13520)
    | .w64, 248 => some (.ptr 0 22792)
    | .w128, 192 => some (.val (.v128 cst450Val))
    | .w128, 208 => some (.val (.v128 cst440Val))
    | .w128, 496 => some (.val (.v128 cst430Val))
    | .w128, 512 => some (.val (.v128 (dup2x64 (word64OfBytesLE rho 24))))
    | .w128, 528 => some (.val (.v128 (dup2x64 (word64OfBytesLE rho 16))))
    | .w128, 544 => some (.val (.v128 (dup2x64 (word64OfBytesLE rho 8))))
    | .w128, 560 => some (.val (.v128 (dup2x64 (word64OfBytesLE rho 0))))
    | .w128, 2288 => rOpt.map (fun r => .val (.v128 (BitVec.ofNat 128 r)))
    | _, _ => none
  else none

private theorem rdRowConsts_sound {bases : Nat → BitVec 64} {ab0 : BitVec 64}
    {rho stack : List (BitVec 8)} {rOpt : Option Nat}
    (hB0 : bases 0 = ab0) (hRC : RowConstsStack ab0 rho stack)
    (h2288 : ∀ r, rOpt = some r → (stack.drop 2288).take 16 = leBytes128 (BitVec.ofNat 128 r))
    {w : MemW} {off : Nat} {ev : ExtVal} (hRd : rdRowConsts rho rOpt 0 w off = some ev) :
    off + w.bytes ≤ 25792 ∧ Val.decodeLE w ((stack.drop off).take w.bytes) = ev.eval bases := by
  have hP64 : ∀ o pOff, o + 8 ≤ 25792 → pOff ≠ 0 → (stack.drop o).take 8 = leBytes64 (ab0 + BitVec.ofNat 64 pOff) →
      o + (MemW.w64).bytes ≤ 25792 ∧ Val.decodeLE .w64 ((stack.drop o).take 8) = (ExtVal.ptr 0 pOff).eval bases := by
    intro o pOff hFit hNe hSl; refine ⟨hFit, ?_⟩
    cases pOff with
    | zero => exact absurd rfl hNe
    | succ k =>
        rw [hSl]; simp only [ExtVal.eval, hB0]
        change Val.decodeLE .w64 (Val.encodeLE .w64 (.int .w64 _)) = _; exact Val.decodeLE_encodeLE .w64 rfl
  have hV128 : ∀ o v, o + 16 ≤ 25792 → (stack.drop o).take 16 = leBytes128 v →
      o + (MemW.w128).bytes ≤ 25792 ∧ Val.decodeLE .w128 ((stack.drop o).take 16) = (ExtVal.val (.v128 v)).eval bases := by
    intro o v hFit hSl; refine ⟨hFit, ?_⟩; rw [hSl, ExtVal.eval]
    change Val.decodeLE .w128 (Val.encodeLE .w128 (.v128 v)) = _; exact Val.decodeLE_encodeLE .w128 rfl
  unfold rdRowConsts at hRd; simp only [beq_self_eq_true, ↓reduceIte] at hRd
  split at hRd <;> simp only [Option.some.injEq, Option.map_eq_some_iff, reduceCtorEq] at hRd
  · subst hRd; exact hP64 184 23832 (by decide) (by decide) hRC.c184
  · subst hRd; exact hP64 232 22539 (by decide) (by decide) hRC.c232
  · subst hRd; exact hP64 240 13520 (by decide) (by decide) hRC.c240
  · subst hRd; exact hP64 248 22792 (by decide) (by decide) hRC.c248
  · subst hRd; exact hV128 192 cst450Val (by decide) hRC.c192
  · subst hRd; exact hV128 208 cst440Val (by decide) hRC.c208
  · subst hRd; exact hV128 496 cst430Val (by decide) hRC.c496
  · subst hRd; exact hV128 512 _ (by decide) hRC.c512
  · subst hRd; exact hV128 528 _ (by decide) hRC.c528
  · subst hRd; exact hV128 544 _ (by decide) hRC.c544
  · subst hRd; exact hV128 560 _ (by decide) hRC.c560
  · rcases hRd with ⟨r, hr, rfl⟩; exact hV128 2288 _ (by decide) (h2288 r hr)

private def wlogDisjointRC (wlog : List WriteEntry) : Bool :=
  wlogDisjoint 184 40 wlog && wlogDisjoint 232 24 wlog && wlogDisjoint 496 80 wlog

private theorem applyWritesRev_rc_preserved {bases : Nat → BitVec 64} {ab0 : BitVec 64}
    {rho bs : List (BitVec 8)} {wlog : List WriteEntry}
    (hRC : RowConstsStack ab0 rho bs) (hVal : wlogValid 25792 wlog = true)
    (hDRC : wlogDisjointRC wlog = true) :
    RowConstsStack ab0 rho (applyWritesRev bases bs wlog) := by
  have hVal' : wlogValid bs.length wlog = true := by rw [hRC.len]; exact hVal
  simp only [wlogDisjointRC, Bool.and_eq_true] at hDRC
  refine rowConstsStack_of_preserved hRC (by rw [applyWritesRev_length bases bs wlog hVal', hRC.len]) fun i hi => ?_
  refine applyWritesRev_getElem?_outside bases bs wlog hVal' ?_
  rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact wlogDisjoint_single_of_range hDRC.1.1 h1 h2
  · exact wlogDisjoint_single_of_range hDRC.1.2 h1 h2
  · exact wlogDisjoint_single_of_range hDRC.2 h1 h2

private theorem dualLane_shake128InitState (rho : List (BitVec 8)) (r c0 c1 l : Nat) :
    dualLane (shake128InitState rho (BitVec.ofNat 8 r) (BitVec.ofNat 8 c0))
             (shake128InitState rho (BitVec.ofNat 8 r) (BitVec.ofNat 8 c1)) l =
      if l < 4 then dup2x64 (word64OfBytesLE rho (8 * l))
      else if l == 4 then shakeInitLane4 r c0 c1
      else if l == 20 then join2x64 0x8000000000000000#64 0x8000000000000000#64
      else 0#128 := by
  by_cases hl : l < 25
  · rw [dualLane_eq_join2x64, shake128InitState_getD rho _ _ hl, shake128InitState_getD rho _ _ hl]
    by_cases h4 : l < 4
    · simp [h4, dup2x64_eq_join2x64]
    · by_cases he4 : l = 4
      · subst he4; simp [shakeInitLane4]
      · by_cases he20 : l = 20
        · subst he20; simp
        · simp [h4, he4, he20, join2x64]
  · have hSz : ∀ b, (shake128InitState rho (BitVec.ofNat 8 r) b).size = 25 := fun _ => by simp [shake128InitState]
    simp only [dualLane_eq_join2x64, Array.getD, hSz, show ¬(l < 25) by omega, ↓reduceDIte,
      show ¬(l < 4) by omega, show (l == 4) = false by simp; omega,
      show (l == 20) = false by simp; omega, ↓reduceIte, Bool.false_eq_true]; rfl

private def b90ScExt (zetasPtr : BitVec 64) (r : Nat) : Nat → ExtVal
  | 1 => .val (.int .w64 544#64) | 2 => .val (.int .w64 zetasPtr)
  | 3 => .ptr 0 20843 | 4 => .ptr 0 21096 | 5 => .ptr 0 20832 | 6 => .ptr 0 25856
  | 8 => .val (.int .w64 (BitVec.ofNat 64 r)) | 9 => .val (.int .w64 256#64)
  | 10 => .ptr 0 19296 | 15 => .ptr 0 5808 | _ => .val (.int .w64 0#64)

private def initScExt (iR i256 i19296 i5808 : Nat) (zetasPtr : BitVec 64) (r : Nat) (k : Nat) : ExtVal :=
  if k == 1 then .val (.int .w64 544#64)
  else if k == 2 then .val (.int .w64 zetasPtr)
  else if k == 3 then .ptr 0 20843
  else if k == 4 then .ptr 0 21096
  else if k == 5 then .ptr 0 20832
  else if k == 6 then .ptr 0 25856
  else if k == iR then .val (.int .w64 (BitVec.ofNat 64 r))
  else if k == i256 then .val (.int .w64 256#64)
  else if k == i19296 then .ptr 0 19296
  else if k == i5808 then .ptr 0 5808
  else .any

private def initA1Spills : List (Nat × Nat) :=
  [(992, 0), (1008, 15), (1024, 20), (1040, 10), (1056, 16), (1072, 17), (1088, 12), (1104, 13),
   (1120, 1), (1136, 5), (1152, 11), (1168, 6), (1184, 2), (1200, 18), (1216, 3), (1760, 8),
   (1776, 14), (1824, 7), (1840, 19), (1984, 9), (2336, 4)]

private def initA1ExtraSpills : List (Nat × Nat) :=
  [(1408, 21), (2016, 22), (2304, 23), (2320, 24)]

private def initB1Spills : List (Nat × Nat) :=
  [(800, 20), (816, 0), (832, 15), (848, 10), (864, 16), (880, 17), (896, 11), (912, 12),
   (928, 6), (944, 7), (960, 3), (976, 9), (1552, 5), (1568, 1), (1584, 2), (1680, 18),
   (1696, 19), (1712, 13), (1728, 8), (1744, 14), (2352, 4)]

private def initB1ExtraSpills : List (Nat × Nat) :=
  [(1424, 21), (1440, 22), (2256, 24), (2288, 23)]

private def initA2Spills : List (Nat × Nat) :=
  [(480, 20), (608, 0), (624, 10), (640, 5), (656, 15), (672, 6), (688, 16), (704, 11),
   (720, 2), (736, 12), (752, 18), (768, 8), (784, 13), (1536, 1), (1616, 17), (1632, 19),
   (1648, 9), (1664, 14), (1792, 7), (1808, 3), (2000, 4)]

private def initA3Spills : List (Nat × Nat) :=
  [(1232, 20), (1248, 0), (1264, 10), (1280, 5), (1296, 16), (1312, 17), (1328, 11), (1344, 12),
   (1360, 13), (1376, 15), (1392, 6), (1408, 21), (1952, 1), (2016, 22), (2032, 7), (2048, 3),
   (2096, 8), (2112, 9), (2144, 2), (2208, 18), (2224, 19), (2240, 14), (2304, 23), (2320, 24),
   (2368, 4)]

private def initB2Spills : List (Nat × Nat) :=
  [(256, 20), (272, 0), (288, 10), (304, 15), (320, 5), (336, 1), (352, 16), (368, 6),
   (384, 11), (400, 12), (416, 2), (432, 7), (448, 18), (464, 13), (1456, 17), (1472, 8),
   (1488, 19), (1504, 9), (1520, 14), (1600, 3), (2080, 4)]

private theorem step_init_log_abstract
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    {rho stackIn : List (BitVec 8)}
    (specIn specOut : KeccakLoopSpec) (scIn scOut : Nat → ExtVal)
    (sIn0 sIn1 sOut0 sOut1 : KeccakState)
    (rd : Nat → MemW → Nat → Option ExtVal)
    (saveSpills presSpills : List (Nat × Nat))
    (hAbAlign : (ab 0).toNat % 16 = 0) (hRC : RowConstsStack (ab 0) rho stackIn)
    (hRd0 : ∀ w off ev, rd 0 w off = some ev →
      off + w.bytes ≤ 25792 ∧ Val.decodeLE w ((stackIn.drop off).take w.bytes) =
        ev.eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64))
    (hRdTail : ∀ bi w off ev, rd (bi + 1) w off = some ev → False)
    (hExIn : extEnvAllExact (specIn.exParams.map (·.toExtVal 24 scIn sIn0 sIn1)).reverse = true)
    {sNext : List ExtVal} {wlog : List WriteEntry}
    (hRun : runLogBrChain {} 25792
      (symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none))
      (allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none))
      rd 1 specIn.bExit (specIn.exParams.map (·.toExtVal 24 scIn sIn0 sIn1)) [] =
      some (specOut.b0, sNext, wlog))
    (hSNext : sNext = specOut.inParams.map (·.toExtVal 0 scOut sOut0 sOut1))
    (hDisj :
      (wlogDisjointRC wlog && wlogDisjoint 5808 1632 wlog &&
       wlogDisjoint 13008 5120 wlog && wlogDisjoint 19296 24 wlog &&
       presSpills.all (fun p => wlogDisjoint p.1 16 wlog) &&
       wlogInSampleWritten wlog) = true)
    (hSaveSp :
      saveSpills.map (fun p => lookupWlogOrRd128 rd wlog p.1) =
        saveSpills.map (fun p => some (dualLane sIn0 sIn1 p.2)))
    (hInSp :
      specOut.inSpills.map (fun p => lookupWlogOrRd128 rd wlog p.2) =
        specOut.inSpills.map (fun p => some (dualLane sOut0 sOut1 p.1)))
    (hCont : ∀ stackOut,
      RowConstsStack (ab 0) rho stackOut →
      (∀ p ∈ saveSpills, (stackOut.drop p.1).take 16 = leBytes128 (dualLane sIn0 sIn1 p.2)) →
      (∀ p ∈ specOut.inSpills, (stackOut.drop p.2).take 16 = leBytes128 (dualLane sOut0 sOut1 p.1)) →
      (∀ p ∈ presSpills, (stackOut.drop p.1).take 16 = (stackIn.drop p.1).take 16) →
      (∀ i, 5808 ≤ i → i < 7440 → stackOut[i]? = stackIn[i]?) →
      (∀ i, 13008 ≤ i → i < 18128 → stackOut[i]? = stackIn[i]?) →
      (∀ i, 19296 ≤ i → i < 19320 → stackOut[i]? = stackIn[i]?) →
      (∀ i < 25792, ¬ sampleWritten i → stackOut[i]? = stackIn[i]?) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        specOut.b0 (specOut.inParams.map (fun p => p.evalVal (symAddr 20) 0 (fun k => (scOut k).eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64)) sOut0 sOut1))
        rs [.init (ab 0) .full stackOut, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      specIn.bExit (specIn.exParams.map (fun p => p.evalVal (symAddr 20) 24 (fun k => (scIn k).eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64)) sIn0 sIn1))
      rs [.init (ab 0) .full stackIn, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64
  have hSym : ∀ s a ev, (symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none)) s a = some ev →
      ev.Matches bases (.int .w64 (symAddr s + BitVec.ofInt 64 a)) :=
    symMapOfBase_sound (fun s ev h => by split at h <;> cases h; simp [ExtVal.Matches, bases])
  have hAll : ∀ sl o ev, (allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none)) sl o = some ev →
      ev.Matches bases (.int .w64 (ab sl + BitVec.ofInt 64 o)) :=
    allocaMapOfBase_sound (fun sl ev h => by cases sl with | zero => cases h; simp [ExtVal.Matches, bases] | succ _ => cases h)
  have hInMap : specIn.exParams.map (fun p => p.evalVal (symAddr 20) 24 (fun k => (scIn k).eval bases) sIn0 sIn1) =
      (specIn.exParams.map (·.toExtVal 24 scIn sIn0 sIn1)).map (ExtVal.eval bases) := by
    rw [List.map_map]; congr 1; funext p; exact (KParamSpec.toExtVal_eval (bases := bases) rfl 24 scIn sIn0 sIn1 p).symm
  simp only [Bool.and_eq_true] at hDisj
  rcases hDisj with ⟨⟨⟨⟨⟨hDRC, hD5808⟩, hDA⟩, hDCnt⟩, hDPres⟩, hDSW⟩
  rw [hInMap]
  refine bufReaches_runLogBrChain (bases := bases) (stack0 := stackIn) (wlog := [])
    (mTail := [.init (symAddr 20) .discarded keccakRcAtom.bytes])
    (fun _ => hAbAlign) hRC.len (by decide) hSym hAll hRd0
    (fun bi w off ev h => absurd h (hRdTail bi w off ev)) 1 hExIn rfl hRun ?_
  intro hVal'
  have hValLen : wlogValid stackIn.length wlog = true := by rw [hRC.len]; exact hVal'
  rw [hSNext, List.map_map]
  have hOutMap : (ExtVal.eval bases ∘ KParamSpec.toExtVal 0 scOut sOut0 sOut1) =
      (fun p => p.evalVal (symAddr 20) 0 (fun k => (scOut k).eval bases) sOut0 sOut1) := by
    funext p; exact KParamSpec.toExtVal_eval (bases := bases) rfl 0 scOut sOut0 sOut1 p
  rw [hOutMap]
  refine hCont (applyWritesRev bases stackIn wlog)
    (applyWritesRev_rc_preserved hRC hVal' hDRC)
    (fun p hp => applyWritesRev_lookupWlogOrRd128 hRC.len hRd0 hVal' (forall_of_map_eq hSaveSp p hp))
    (fun p hp => applyWritesRev_lookupWlogOrRd128 hRC.len hRd0 hVal' (forall_of_map_eq hInSp p hp))
    (fun p hp => applyWritesRev_disjoint bases stackIn wlog hValLen (List.all_eq_true.mp hDPres p hp))
    (fun i h1 h2 => applyWritesRev_getElem?_outside bases stackIn wlog hValLen (wlogDisjoint_single_of_range hD5808 h1 h2))
    (fun i h1 h2 => applyWritesRev_getElem?_outside bases stackIn wlog hValLen (wlogDisjoint_single_of_range hDA h1 h2))
    (fun i h1 h2 => applyWritesRev_getElem?_outside bases stackIn wlog hValLen (wlogDisjoint_single_of_range hDCnt h1 h2))
    (fun i _ hNot => applyWritesRev_getElem?_outside bases stackIn wlog hValLen (wlogDisjoint_of_inSampleWritten hDSW hNot))

private theorem step_init_b119_abstract
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    {zetasPtr : BitVec 64} {rho stackIn : List (BitVec 8)} {r : Nat}
    {stA1_0 stA1_1 stB1 stA2_0 stA2_1 stA3_0 stA3_1 stB2 stB3 : KeccakState}
    (rd : Nat → MemW → Nat → Option ExtVal)
    (hAbAlign : (ab 0).toNat % 16 = 0) (hRC : RowConstsStack (ab 0) rho stackIn)
    (hRd0 : ∀ w off ev, rd 0 w off = some ev →
      off + w.bytes ≤ 25792 ∧ Val.decodeLE w ((stackIn.drop off).take w.bytes) =
        ev.eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64))
    (hRdTail : ∀ bi w off ev, rd (bi + 1) w off = some ev → False)
    (hA3Sp : ∀ p ∈ initA3Spills, (stackIn.drop p.1).take 16 = leBytes128 (dualLane stA3_0 stA3_1 p.2))
    {s126 : List ExtVal} {wlog : List WriteEntry}
    (hRun : runLogBrChain {} 25792
      (symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none))
      (allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none))
      rd 6 119 (keccakSpec_b115.exParams.map (·.toExtVal 24 (initScExt 7 8 9 14 zetasPtr r) stB3 stB3)) [] =
      some (126, s126, wlog))
    (hS126 : s126 = b126ExtArgs zetasPtr r 0 stA3_0 stA3_1 stB3)
    (hDisj :
      (wlogDisjointRC wlog && wlogDisjoint 5808 1632 wlog &&
       wlogDisjoint 13008 5120 wlog && wlogDisjoint 19296 24 wlog &&
       b169ASpills.all (fun p => wlogDisjoint p.1 16 wlog) &&
       b164ExtraASpills.all (fun p => wlogDisjoint p.1 16 wlog) &&
       wlogInSampleWritten wlog) = true)
    (hBSp :
      b169BSpills.map (fun p => lookupWlogOrRd128 rd wlog p.1) =
        b169BSpills.map (fun p => some (dualLane stB3 stB3 p.2)) ∧
      b164ExtraBSpills.map (fun p => lookupWlogOrRd128 rd wlog p.1) =
        b164ExtraBSpills.map (fun p => some (dualLane stB3 stB3 p.2)))
    (hR0 :
      ((List.range 10).map (fun k => lookupWlog (22528 + 16 * k) .w128 wlog) =
        (List.range 10).map (fun k => some (.val (.v128 (simdZip1_2d (dualLane stA1_0 stA1_1 (2 * k)) (dualLane stA1_0 stA1_1 (2 * k + 1)))))) ∧
       lookupWlog 22688 .w64 wlog = some (.val (.int .w64 ((dualLane stA1_0 stA1_1 20).truncate 64)))) ∧
      ((List.range 10).map (fun k => lookupWlog (22696 + 16 * k) .w128 wlog) =
        (List.range 10).map (fun k => some (.val (.v128 (simdZip1_2d (dualLane stA2_0 stA2_1 (2 * k)) (dualLane stA2_0 stA2_1 (2 * k + 1)))))) ∧
       lookupWlog 22856 .w64 wlog = some (.val (.int .w64 ((dualLane stA2_0 stA2_1 20).truncate 64)))) ∧
      ((List.range 10).map (fun k => lookupWlog (22864 + 16 * k) .w128 wlog) =
        (List.range 10).map (fun k => some (.val (.v128 (simdZip1_2d (dualLane stA3_0 stA3_1 (2 * k)) (dualLane stA3_0 stA3_1 (2 * k + 1)))))) ∧
       lookupWlog 23024 .w64 wlog = some (.val (.int .w64 ((dualLane stA3_0 stA3_1 20).truncate 64)))))
    (hR1 :
      ((List.range 10).map (fun k => lookupWlog (23032 + 16 * k) .w128 wlog) =
        (List.range 10).map (fun k => some (.val (.v128 (simdZip2_2d (dualLane stA1_0 stA1_1 (2 * k)) (dualLane stA1_0 stA1_1 (2 * k + 1)))))) ∧
       lookupWlog 23192 .w64 wlog = some (.val (.int .w64 (((lane64 (dualLane stA1_0 stA1_1 20) 1).zeroExtend 128).truncate 64)))) ∧
      ((List.range 10).map (fun k => lookupWlog (23200 + 16 * k) .w128 wlog) =
        (List.range 10).map (fun k => some (.val (.v128 (simdZip2_2d (dualLane stA2_0 stA2_1 (2 * k)) (dualLane stA2_0 stA2_1 (2 * k + 1)))))) ∧
       lookupWlog 23360 .w64 wlog = some (.val (.int .w64 (((lane64 (dualLane stA2_0 stA2_1 20) 1).zeroExtend 128).truncate 64)))) ∧
      ((List.range 10).map (fun k => lookupWlog (23368 + 16 * k) .w128 wlog) =
        (List.range 10).map (fun k => some (.val (.v128 (simdZip2_2d (dualLane stA3_0 stA3_1 (2 * k)) (dualLane stA3_0 stA3_1 (2 * k + 1)))))) ∧
       lookupWlog 23528 .w64 wlog = some (.val (.int .w64 (((lane64 (dualLane stA3_0 stA3_1 20) 1).zeroExtend 128).truncate 64)))))
    (hR2 :
      ((List.range 10).map (fun k => lookupWlog (23536 + 16 * k) .w128 wlog) =
        (List.range 10).map (fun k => some (.val (.v128 (simdZip1_2d (dualLane stB1 stB1 (2 * k)) (dualLane stB1 stB1 (2 * k + 1)))))) ∧
       lookupWlog 23696 .w64 wlog = some (.val (.int .w64 ((dualLane stB1 stB1 20).truncate 64)))) ∧
      ((List.range 10).map (fun k => lookupWlog (23704 + 16 * k) .w128 wlog) =
        (List.range 10).map (fun k => some (.val (.v128 (simdZip1_2d (dualLane stB2 stB2 (2 * k)) (dualLane stB2 stB2 (2 * k + 1)))))) ∧
       lookupWlog 23864 .w64 wlog = some (.val (.int .w64 ((dualLane stB2 stB2 20).truncate 64)))) ∧
      ((List.range 10).map (fun k => lookupWlog (23872 + 16 * k) .w128 wlog) =
        (List.range 10).map (fun k => some (.val (.v128 (simdZip1_2d (dualLane stB3 stB3 (2 * k)) (dualLane stB3 stB3 (2 * k + 1)))))) ∧
       lookupWlog 24032 .w64 wlog = some (.val (.int .w64 ((dualLane stB3 stB3 20).truncate 64)))))
    (hCont : ∀ stackOut,
      RowConstsStack (ab 0) rho stackOut →
      LiveSpillsStack stA3_0 stA3_1 stB3 true stackOut →
      (stackOut.drop 22528).take 504 =
        keccakExtractRate 21 stA1_0 ++ keccakExtractRate 21 stA2_0 ++ keccakExtractRate 21 stA3_0 →
      (stackOut.drop 23032).take 504 =
        keccakExtractRate 21 stA1_1 ++ keccakExtractRate 21 stA2_1 ++ keccakExtractRate 21 stA3_1 →
      (stackOut.drop 23536).take 504 =
        keccakExtractRate 21 stB1 ++ keccakExtractRate 21 stB2 ++ keccakExtractRate 21 stB3 →
      (∀ i, 5808 ≤ i → i < 7440 → stackOut[i]? = stackIn[i]?) →
      (∀ i, 13008 ≤ i → i < 18128 → stackOut[i]? = stackIn[i]?) →
      (∀ i, 19296 ≤ i → i < 19320 → stackOut[i]? = stackIn[i]?) →
      (∀ i < 25792, ¬ sampleWritten i → stackOut[i]? = stackIn[i]?) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        126 (b126InArgs (ab 0) (symAddr 20) zetasPtr r 0 stA3_0 stA3_1 stB3)
        rs [.init (ab 0) .full stackOut, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      119 (keccakSpec_b115.exParams.map (fun p => p.evalVal (symAddr 20) 24 (fun k => (initScExt 7 8 9 14 zetasPtr r k).eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64)) stB3 stB3))
      rs [.init (ab 0) .full stackIn, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64
  have hSym : ∀ s a ev, (symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none)) s a = some ev →
      ev.Matches bases (.int .w64 (symAddr s + BitVec.ofInt 64 a)) :=
    symMapOfBase_sound (fun s ev h => by split at h <;> cases h; simp [ExtVal.Matches, bases])
  have hAll : ∀ sl o ev, (allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none)) sl o = some ev →
      ev.Matches bases (.int .w64 (ab sl + BitVec.ofInt 64 o)) :=
    allocaMapOfBase_sound (fun sl ev h => by cases sl with | zero => cases h; simp [ExtVal.Matches, bases] | succ _ => cases h)
  have hInMap : keccakSpec_b115.exParams.map (fun p => p.evalVal (symAddr 20) 24 (fun k => (initScExt 7 8 9 14 zetasPtr r k).eval bases) stB3 stB3) =
      (keccakSpec_b115.exParams.map (·.toExtVal 24 (initScExt 7 8 9 14 zetasPtr r) stB3 stB3)).map (ExtVal.eval bases) := by
    rw [List.map_map]; congr 1; funext p; exact (KParamSpec.toExtVal_eval (bases := bases) rfl 24 _ stB3 stB3 p).symm
  have hEx119 : extEnvAllExact (keccakSpec_b115.exParams.map (·.toExtVal 24 (initScExt 7 8 9 14 zetasPtr r) stB3 stB3)).reverse = true := by
    simp [keccakSpec_b115, KParamSpec.toExtVal, initScExt, extEnvAllExact, extValIsExact]
  simp only [Bool.and_eq_true] at hDisj
  rcases hDisj with ⟨⟨⟨⟨⟨⟨hDRC, hD5808⟩, hDA⟩, hDCnt⟩, hDA1⟩, hDA2⟩, hDSW⟩
  rw [hInMap]
  refine bufReaches_runLogBrChain (bases := bases) (stack0 := stackIn) (wlog := [])
    (mTail := [.init (symAddr 20) .discarded keccakRcAtom.bytes])
    (fun _ => hAbAlign) hRC.len (by decide) hSym hAll hRd0
    (fun bi w off ev h => absurd h (hRdTail bi w off ev)) 6 hEx119 rfl hRun ?_
  intro hVal'
  have hValLen : wlogValid stackIn.length wlog = true := by rw [hRC.len]; exact hVal'
  have hOutLen : (applyWritesRev bases stackIn wlog).length = 25792 := by
    rw [applyWritesRev_length bases stackIn wlog hValLen, hRC.len]
  rw [hS126]
  have hSubA1 : ∀ p ∈ b169ASpills, p ∈ initA3Spills := by decide
  have hSubA2 : ∀ p ∈ b164ExtraASpills, p ∈ initA3Spills := by decide
  refine hCont (applyWritesRev bases stackIn wlog)
    (applyWritesRev_rc_preserved hRC hVal' hDRC)
    ⟨fun p hp => by
      rw [applyWritesRev_disjoint bases stackIn wlog hValLen (List.all_eq_true.mp hDA1 p hp)]
      exact hA3Sp p (hSubA1 p hp),
     fun p hp => applyWritesRev_lookupWlogOrRd128 hRC.len hRd0 hVal' (forall_of_map_eq hBSp.1 p hp),
     fun _ => ⟨fun p hp => by
       rw [applyWritesRev_disjoint bases stackIn wlog hValLen (List.all_eq_true.mp hDA2 p hp)]
       exact hA3Sp p (hSubA2 p hp),
       fun p hp => applyWritesRev_lookupWlogOrRd128 hRC.len hRd0 hVal' (forall_of_map_eq hBSp.2 p hp)⟩⟩
    (slice504_of_three_168 (by omega)
      (slice168_of_zip1_wlog hRC.len (by decide) hVal' hR0.1.1 hR0.1.2)
      (slice168_of_zip1_wlog hRC.len (by decide) hVal' hR0.2.1.1 hR0.2.1.2)
      (slice168_of_zip1_wlog hRC.len (by decide) hVal' hR0.2.2.1 hR0.2.2.2))
    (slice504_of_three_168 (by omega)
      (slice168_of_zip2_zext_wlog hRC.len (by decide) hVal' hR1.1.1 hR1.1.2)
      (slice168_of_zip2_zext_wlog hRC.len (by decide) hVal' hR1.2.1.1 hR1.2.1.2)
      (slice168_of_zip2_zext_wlog hRC.len (by decide) hVal' hR1.2.2.1 hR1.2.2.2))
    (slice504_of_three_168 (by omega)
      (slice168_of_zip1_wlog hRC.len (by decide) hVal' hR2.1.1 hR2.1.2)
      (slice168_of_zip1_wlog hRC.len (by decide) hVal' hR2.2.1.1 hR2.2.1.2)
      (slice168_of_zip1_wlog hRC.len (by decide) hVal' hR2.2.2.1 hR2.2.2.2))
    (fun i h1 h2 => applyWritesRev_getElem?_outside bases stackIn wlog hValLen (wlogDisjoint_single_of_range hD5808 h1 h2))
    (fun i h1 h2 => applyWritesRev_getElem?_outside bases stackIn wlog hValLen (wlogDisjoint_single_of_range hDA h1 h2))
    (fun i h1 h2 => applyWritesRev_getElem?_outside bases stackIn wlog hValLen (wlogDisjoint_single_of_range hDCnt h1 h2))
    (fun i _ hNot => applyWritesRev_getElem?_outside bases stackIn wlog hValLen (wlogDisjoint_of_inSampleWritten hDSW hNot))

private theorem keccak_pres_rc {ab0 : BitVec 64} {rho sIn sOut : List (BitVec 8)}
    {offs : List Nat}
    (hRC : RowConstsStack ab0 rho sIn) (hLen : sOut.length = 25792)
    (hPres : ∀ i, i < 25792 → (∀ o ∈ offs, ¬(o ≤ i ∧ i < o + 16)) → sOut[i]? = sIn[i]?)
    (hDisj : offs.all (fun o => disjointRange o 16 184 40 && disjointRange o 16 232 24 && disjointRange o 16 496 80) = true) :
    RowConstsStack ab0 rho sOut := by
  refine rowConstsStack_of_preserved hRC hLen fun i hi => hPres i (by rcases hi with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega) fun o ho => ?_
  have hO := List.all_eq_true.mp hDisj o ho
  simp only [Bool.and_eq_true, MlKemV5SymEngine.disjointRange_iff] at hO
  rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

private theorem keccak_pres_spills {sIn sOut : List (BitVec 8)} {offs : List Nat}
    {spills : List (Nat × Nat)} {s0 s1 : KeccakState}
    (hSp : ∀ p ∈ spills, (sIn.drop p.1).take 16 = leBytes128 (dualLane s0 s1 p.2))
    (hPres : ∀ i, i < 25792 → (∀ o ∈ offs, ¬(o ≤ i ∧ i < o + 16)) → sOut[i]? = sIn[i]?)
    (hBnd : spills.all (fun p => Nat.ble (p.1 + 16) 25792) = true)
    (hDisj : spills.all (fun p => offs.all (fun o => disjointRange o 16 p.1 16)) = true) :
    ∀ p ∈ spills, (sOut.drop p.1).take 16 = leBytes128 (dualLane s0 s1 p.2) := by
  intro p hp
  have hB := Nat.ble_eq.mp (List.all_eq_true.mp hBnd p hp)
  have hP := List.all_eq_true.mp hDisj p hp
  rw [list_slice_eq_of_getElem? (fun j h1 h2 => hPres j (by omega) fun o ho => by
    have hO := List.all_eq_true.mp hP o ho
    rw [MlKemV5SymEngine.disjointRange_iff] at hO; omega)]
  exact hSp p hp

private theorem keccak_pres_range {sIn sOut : List (BitVec 8)} {offs : List Nat} {a l : Nat}
    (hPres : ∀ i, i < 25792 → (∀ o ∈ offs, ¬(o ≤ i ∧ i < o + 16)) → sOut[i]? = sIn[i]?)
    (hFit : a + l ≤ 25792)
    (hDisj : offs.all (fun o => disjointRange o 16 a l) = true) :
    ∀ i, a ≤ i → i < a + l → sOut[i]? = sIn[i]? := by
  intro i h1 h2; refine hPres i (by omega) fun o ho => ?_
  have hO := List.all_eq_true.mp hDisj o ho
  rw [MlKemV5SymEngine.disjointRange_iff] at hO; omega

private theorem keccak_pres_not_sw {sIn sOut : List (BitVec 8)} {offs : List Nat}
    (hPres : ∀ i, i < 25792 → (∀ o ∈ offs, ¬(o ≤ i ∧ i < o + 16)) → sOut[i]? = sIn[i]?)
    (hSW : offs.all (fun o => rangeInSampleWritten o 16) = true) :
    ∀ i, i < 25792 → ¬ sampleWritten i → sOut[i]? = sIn[i]? := by
  intro i hi hNot; refine hPres i hi fun o ho hIn => hNot ?_
  have hO := List.all_eq_true.mp hSW o ho
  simp only [rangeInSampleWritten, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hO
  unfold sampleWritten
  rcases hO with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) <;> omega

private theorem step_init_b94
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    {zetasPtr : BitVec 64} {rho s94 : List (BitVec 8)} {r : Nat}
    {stA1_0 stA1_1 : KeccakState}
    (hr : r < 3) (hAbAlign : (ab 0).toNat % 16 = 0)
    (hRC94 : RowConstsStack (ab 0) rho s94)
    (h2288_94 : (s94.drop 2288).take 16 = leBytes128 (BitVec.ofNat 128 r))
    (hEx90 : ∀ p ∈ keccakSpec_b90.exSpills, (s94.drop p.2).take 16 = leBytes128 (dualLane stA1_0 stA1_1 p.1))
    (hCont : ∀ sOut,
      RowConstsStack (ab 0) rho sOut →
      (∀ p ∈ initA1Spills ++ initA1ExtraSpills, (sOut.drop p.1).take 16 = leBytes128 (dualLane stA1_0 stA1_1 p.2)) →
      (∀ p ∈ keccakSpec_b95.inSpills, (sOut.drop p.2).take 16 = leBytes128 (dualLane (shake128InitState rho (BitVec.ofNat 8 r) 2#8) (shake128InitState rho (BitVec.ofNat 8 r) 2#8) p.1)) →
      (∀ i, 5808 ≤ i → i < 7440 → sOut[i]? = s94[i]?) →
      (∀ i, 13008 ≤ i → i < 18128 → sOut[i]? = s94[i]?) →
      (∀ i, 19296 ≤ i → i < 19320 → sOut[i]? = s94[i]?) →
      (∀ i < 25792, ¬ sampleWritten i → sOut[i]? = s94[i]?) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        95 (keccakSpec_b95.inParams.map (fun p => p.evalVal (symAddr 20) 0
          (fun k => (initScExt 7 8 9 15 zetasPtr r k).eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64))
          (shake128InitState rho (BitVec.ofNat 8 r) 2#8) (shake128InitState rho (BitVec.ofNat 8 r) 2#8)))
        rs [.init (ab 0) .full sOut, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      94 (keccakSpec_b90.exParams.map (fun p => p.evalVal (symAddr 20) 24
        (fun k => (b90ScExt zetasPtr r k).eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64)) stA1_0 stA1_1))
      rs [.init (ab 0) .full s94, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr3 with rfl | rfl | rfl <;> (
    refine step_init_log_abstract keccakSpec_b90 keccakSpec_b95 (b90ScExt zetasPtr _) (initScExt 7 8 9 15 zetasPtr _)
      stA1_0 stA1_1 (shake128InitState rho (BitVec.ofNat 8 _) 2#8) (shake128InitState rho (BitVec.ofNat 8 _) 2#8)
      (rdOr (rdSpills128 (keccakSpec_b90.exSpills.map Prod.swap) stA1_0 stA1_1) (rdRowConsts rho (some _)))
      (initA1Spills ++ initA1ExtraSpills) [] hAbAlign hRC94
      (fun _ _ _ h => rdOr_sound (bases := fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64)
        (fun _ _ _ h1 => rdSpills128_sound (by decide) (fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact hEx90 q hq) h1)
        (fun _ _ _ h2 => rdRowConsts_sound (bases := fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64) rfl hRC94 (fun r' hr' => by cases hr'; exact h2288_94) h2) h)
      (fun _ _ _ _ h => rdOr_tail (fun _ _ _ _ h1 => by unfold rdSpills128 at h1; simp at h1)
        (fun _ _ _ _ h2 => by unfold rdRowConsts at h2; simp at h2) h)
      (by simp [keccakSpec_b90, KParamSpec.toExtVal, b90ScExt, extEnvAllExact, extValIsExact])
      rfl ?_ rfl rfl ?_ (fun sOut h1 h2 h3 _ h5 h6 h7 h8 => hCont sOut h1 h2 h3 h5 h6 h7 h8)
    · simp only [keccakSpec_b95, KParamSpec.toExtVal, initScExt, List.map, 
        
        dualLane_shake128InitState]; rfl
    · simp only [keccakSpec_b95, List.map, dualLane_shake128InitState]; rfl)

private theorem step_init_b99
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    {zetasPtr : BitVec 64} {rho s99 : List (BitVec 8)} {r : Nat}
    {stA1_0 stA1_1 stB1 : KeccakState}
    (hAbAlign : (ab 0).toNat % 16 = 0) (hRC99 : RowConstsStack (ab 0) rho s99)
    (hEx95 : ∀ p ∈ keccakSpec_b95.exSpills, (s99.drop p.2).take 16 = leBytes128 (dualLane stB1 stB1 p.1))
    (hA1_99 : ∀ p ∈ initA1Spills, (s99.drop p.1).take 16 = leBytes128 (dualLane stA1_0 stA1_1 p.2))
    (hA1E_99 : ∀ p ∈ initA1ExtraSpills, (s99.drop p.1).take 16 = leBytes128 (dualLane stA1_0 stA1_1 p.2))
    (hCont : ∀ sOut,
      RowConstsStack (ab 0) rho sOut →
      (∀ p ∈ initB1Spills ++ initB1ExtraSpills, (sOut.drop p.1).take 16 = leBytes128 (dualLane stB1 stB1 p.2)) →
      (∀ p ∈ keccakSpec_b100.inSpills, (sOut.drop p.2).take 16 = leBytes128 (dualLane stA1_0 stA1_1 p.1)) →
      (∀ p ∈ initA1Spills, (sOut.drop p.1).take 16 = (s99.drop p.1).take 16) →
      (∀ i, 5808 ≤ i → i < 7440 → sOut[i]? = s99[i]?) →
      (∀ i, 13008 ≤ i → i < 18128 → sOut[i]? = s99[i]?) →
      (∀ i, 19296 ≤ i → i < 19320 → sOut[i]? = s99[i]?) →
      (∀ i < 25792, ¬ sampleWritten i → sOut[i]? = s99[i]?) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        100 (keccakSpec_b100.inParams.map (fun p => p.evalVal (symAddr 20) 0
          (fun k => (initScExt 9 10 11 18 zetasPtr r k).eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64)) stA1_0 stA1_1))
        rs [.init (ab 0) .full sOut, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      99 (keccakSpec_b95.exParams.map (fun p => p.evalVal (symAddr 20) 24
        (fun k => (initScExt 7 8 9 15 zetasPtr r k).eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64)) stB1 stB1))
      rs [.init (ab 0) .full s99, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  let rd99 := rdOr (rdSpillsList [(keccakSpec_b95.exSpills.map Prod.swap, stB1, stB1),
    (initA1Spills, stA1_0, stA1_1), (initA1ExtraSpills, stA1_0, stA1_1)]) (rdRowConsts rho none)
  refine step_init_log_abstract keccakSpec_b95 keccakSpec_b100
    (initScExt 7 8 9 15 zetasPtr r) (initScExt 9 10 11 18 zetasPtr r)
    stB1 stB1 stA1_0 stA1_1 rd99 (initB1Spills ++ initB1ExtraSpills) initA1Spills
    hAbAlign hRC99
    (fun _ _ _ h => rdOr_sound (bases := fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64)
      (fun _ _ _ h1 => rdSpillsList_sound (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> dsimp only
      · exact ⟨by decide, fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact hEx95 q hq⟩
      · exact ⟨by decide, hA1_99⟩
      · exact ⟨by decide, hA1E_99⟩) h1)
      (fun _ _ _ h2 => rdRowConsts_sound (bases := fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64) rfl hRC99 (fun _ h => by cases h) h2) h)
    (fun _ _ _ _ h => rdOr_tail (fun _ _ _ _ h1 => rdSpillsList_tail h1)
      (fun _ _ _ _ h2 => by unfold rdRowConsts at h2; simp at h2) h)
    (by simp [keccakSpec_b95, KParamSpec.toExtVal, initScExt, extEnvAllExact, extValIsExact])
    rfl ?_ rfl rfl rfl hCont
  simp only [keccakSpec_b100, KParamSpec.toExtVal, initScExt, List.map, 
    ]; rfl

private theorem step_init_b104
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    {zetasPtr : BitVec 64} {rho s104 : List (BitVec 8)} {r : Nat}
    {stA2_0 stA2_1 : KeccakState}
    (hAbAlign : (ab 0).toNat % 16 = 0) (hRC104 : RowConstsStack (ab 0) rho s104)
    (hEx100 : ∀ p ∈ keccakSpec_b100.exSpills, (s104.drop p.2).take 16 = leBytes128 (dualLane stA2_0 stA2_1 p.1))
    (hCont : ∀ sOut,
      RowConstsStack (ab 0) rho sOut →
      (∀ p ∈ initA2Spills, (sOut.drop p.1).take 16 = leBytes128 (dualLane stA2_0 stA2_1 p.2)) →
      (∀ p ∈ keccakSpec_b105.inSpills, (sOut.drop p.2).take 16 = leBytes128 (dualLane stA2_0 stA2_1 p.1)) →
      (∀ p ∈ initA1Spills ++ initB1Spills ++ initB1ExtraSpills, (sOut.drop p.1).take 16 = (s104.drop p.1).take 16) →
      (∀ i, 5808 ≤ i → i < 7440 → sOut[i]? = s104[i]?) →
      (∀ i, 13008 ≤ i → i < 18128 → sOut[i]? = s104[i]?) →
      (∀ i, 19296 ≤ i → i < 19320 → sOut[i]? = s104[i]?) →
      (∀ i < 25792, ¬ sampleWritten i → sOut[i]? = s104[i]?) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        105 (keccakSpec_b105.inParams.map (fun p => p.evalVal (symAddr 20) 0
          (fun k => (initScExt 7 8 9 14 zetasPtr r k).eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64)) stA2_0 stA2_1))
        rs [.init (ab 0) .full sOut, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      104 (keccakSpec_b100.exParams.map (fun p => p.evalVal (symAddr 20) 24
        (fun k => (initScExt 9 10 11 18 zetasPtr r k).eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64)) stA2_0 stA2_1))
      rs [.init (ab 0) .full s104, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  let rd104 := rdSpills128 (keccakSpec_b100.exSpills.map Prod.swap) stA2_0 stA2_1
  refine step_init_log_abstract keccakSpec_b100 keccakSpec_b105
    (initScExt 9 10 11 18 zetasPtr r) (initScExt 7 8 9 14 zetasPtr r)
    stA2_0 stA2_1 stA2_0 stA2_1 rd104 initA2Spills (initA1Spills ++ initB1Spills ++ initB1ExtraSpills)
    hAbAlign hRC104
    (fun _ _ _ h => rdSpills128_sound (by decide) (fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact hEx100 q hq) h)
    (fun _ _ _ _ h => by unfold rd104 rdSpills128 at h; simp at h)
    (by simp [keccakSpec_b100, KParamSpec.toExtVal, initScExt, extEnvAllExact, extValIsExact])
    rfl ?_ rfl ?_ ?_ hCont
  · simp only [keccakSpec_b105, KParamSpec.toExtVal, initScExt, List.map, 
      
      ]; rfl
  · simp only []; rfl
  · simp only []; rfl

private theorem step_init_b109
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    {zetasPtr : BitVec 64} {rho s109 : List (BitVec 8)} {r : Nat}
    {stB1 stA3_0 stA3_1 : KeccakState}
    (hAbAlign : (ab 0).toNat % 16 = 0) (hRC109 : RowConstsStack (ab 0) rho s109)
    (hEx105 : ∀ p ∈ keccakSpec_b105.exSpills, (s109.drop p.2).take 16 = leBytes128 (dualLane stA3_0 stA3_1 p.1))
    (hB1_109 : ∀ p ∈ initB1Spills, (s109.drop p.1).take 16 = leBytes128 (dualLane stB1 stB1 p.2))
    (hB1E_109 : ∀ p ∈ initB1ExtraSpills, (s109.drop p.1).take 16 = leBytes128 (dualLane stB1 stB1 p.2))
    (hCont : ∀ sOut,
      RowConstsStack (ab 0) rho sOut →
      (∀ p ∈ initA3Spills, (sOut.drop p.1).take 16 = leBytes128 (dualLane stA3_0 stA3_1 p.2)) →
      (∀ p ∈ keccakSpec_b110.inSpills, (sOut.drop p.2).take 16 = leBytes128 (dualLane stB1 stB1 p.1)) →
      (∀ p ∈ initA1Spills ++ initB1Spills ++ initA2Spills, (sOut.drop p.1).take 16 = (s109.drop p.1).take 16) →
      (∀ i, 5808 ≤ i → i < 7440 → sOut[i]? = s109[i]?) →
      (∀ i, 13008 ≤ i → i < 18128 → sOut[i]? = s109[i]?) →
      (∀ i, 19296 ≤ i → i < 19320 → sOut[i]? = s109[i]?) →
      (∀ i < 25792, ¬ sampleWritten i → sOut[i]? = s109[i]?) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        110 (keccakSpec_b110.inParams.map (fun p => p.evalVal (symAddr 20) 0
          (fun k => (initScExt 7 8 9 16 zetasPtr r k).eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64)) stB1 stB1))
        rs [.init (ab 0) .full sOut, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      109 (keccakSpec_b105.exParams.map (fun p => p.evalVal (symAddr 20) 24
        (fun k => (initScExt 7 8 9 14 zetasPtr r k).eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64)) stA3_0 stA3_1))
      rs [.init (ab 0) .full s109, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  let rd109 := rdSpillsList [(keccakSpec_b105.exSpills.map Prod.swap, stA3_0, stA3_1),
    (initB1Spills, stB1, stB1), (initB1ExtraSpills, stB1, stB1)]
  refine step_init_log_abstract keccakSpec_b105 keccakSpec_b110
    (initScExt 7 8 9 14 zetasPtr r) (initScExt 7 8 9 16 zetasPtr r)
    stA3_0 stA3_1 stB1 stB1 rd109 initA3Spills (initA1Spills ++ initB1Spills ++ initA2Spills)
    hAbAlign hRC109
    (fun _ _ _ h => rdSpillsList_sound (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> dsimp only
      · exact ⟨by decide, fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact hEx105 q hq⟩
      · exact ⟨by decide, hB1_109⟩
      · exact ⟨by decide, hB1E_109⟩) h)
    (fun _ _ _ _ h => rdSpillsList_tail h)
    (by simp [keccakSpec_b105, KParamSpec.toExtVal, initScExt, extEnvAllExact, extValIsExact])
    rfl ?_ rfl rfl rfl hCont
  simp only [keccakSpec_b110, KParamSpec.toExtVal, initScExt, List.map, 
    ]; rfl

private theorem step_init_b114
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    {zetasPtr : BitVec 64} {rho s114 : List (BitVec 8)} {r : Nat}
    {stB2 : KeccakState}
    (hAbAlign : (ab 0).toNat % 16 = 0) (hRC114 : RowConstsStack (ab 0) rho s114)
    (hEx110 : ∀ p ∈ keccakSpec_b110.exSpills, (s114.drop p.2).take 16 = leBytes128 (dualLane stB2 stB2 p.1))
    (hCont : ∀ sOut,
      RowConstsStack (ab 0) rho sOut →
      (∀ p ∈ initB2Spills, (sOut.drop p.1).take 16 = leBytes128 (dualLane stB2 stB2 p.2)) →
      (∀ p ∈ keccakSpec_b115.inSpills, (sOut.drop p.2).take 16 = leBytes128 (dualLane stB2 stB2 p.1)) →
      (∀ p ∈ initA1Spills ++ initB1Spills ++ initA2Spills ++ initA3Spills, (sOut.drop p.1).take 16 = (s114.drop p.1).take 16) →
      (∀ i, 5808 ≤ i → i < 7440 → sOut[i]? = s114[i]?) →
      (∀ i, 13008 ≤ i → i < 18128 → sOut[i]? = s114[i]?) →
      (∀ i, 19296 ≤ i → i < 19320 → sOut[i]? = s114[i]?) →
      (∀ i < 25792, ¬ sampleWritten i → sOut[i]? = s114[i]?) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        115 (keccakSpec_b115.inParams.map (fun p => p.evalVal (symAddr 20) 0
          (fun k => (initScExt 7 8 9 14 zetasPtr r k).eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64)) stB2 stB2))
        rs [.init (ab 0) .full sOut, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      114 (keccakSpec_b110.exParams.map (fun p => p.evalVal (symAddr 20) 24
        (fun k => (initScExt 7 8 9 16 zetasPtr r k).eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64)) stB2 stB2))
      rs [.init (ab 0) .full s114, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  let rd114 := rdSpills128 (keccakSpec_b110.exSpills.map Prod.swap) stB2 stB2
  refine step_init_log_abstract keccakSpec_b110 keccakSpec_b115
    (initScExt 7 8 9 16 zetasPtr r) (initScExt 7 8 9 14 zetasPtr r)
    stB2 stB2 stB2 stB2 rd114 initB2Spills (initA1Spills ++ initB1Spills ++ initA2Spills ++ initA3Spills)
    hAbAlign hRC114
    (fun _ _ _ h => rdSpills128_sound (by decide) (fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact hEx110 q hq) h)
    (fun _ _ _ _ h => by unfold rd114 rdSpills128 at h; simp at h)
    (by simp [keccakSpec_b110, KParamSpec.toExtVal, initScExt, extEnvAllExact, extValIsExact])
    rfl ?_ rfl ?_ ?_ hCont
  · simp only [keccakSpec_b115, KParamSpec.toExtVal, initScExt, List.map, 
      
      ]; rfl
  · simp only []; rfl
  · simp only []; rfl

private def b115ExSpillsSwap : List (Nat × Nat) :=
  [(1872, 1), (2128, 2), (2064, 4), (2160, 5), (1888, 6), (1920, 7), (2176, 8), (2272, 9)]

set_option maxHeartbeats 1600000 in
private theorem step_init_b119
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    {zetasPtr : BitVec 64} {rho s119 : List (BitVec 8)} {r : Nat}
    {stA1_0 stA1_1 stB1 stA2_0 stA2_1 stA3_0 stA3_1 stB2 stB3 : KeccakState}
    (hAbAlign : (ab 0).toNat % 16 = 0) (hRC119 : RowConstsStack (ab 0) rho s119)
    (hEx115 : ∀ p ∈ keccakSpec_b115.exSpills, (s119.drop p.2).take 16 = leBytes128 (dualLane stB3 stB3 p.1))
    (hA1_119 : ∀ p ∈ initA1Spills, (s119.drop p.1).take 16 = leBytes128 (dualLane stA1_0 stA1_1 p.2))
    (hB1_119 : ∀ p ∈ initB1Spills, (s119.drop p.1).take 16 = leBytes128 (dualLane stB1 stB1 p.2))
    (hA2_119 : ∀ p ∈ initA2Spills, (s119.drop p.1).take 16 = leBytes128 (dualLane stA2_0 stA2_1 p.2))
    (hB2_119 : ∀ p ∈ initB2Spills, (s119.drop p.1).take 16 = leBytes128 (dualLane stB2 stB2 p.2))
    (hA3_119 : ∀ p ∈ initA3Spills, (s119.drop p.1).take 16 = leBytes128 (dualLane stA3_0 stA3_1 p.2))
    (hCont : ∀ stackOut,
      RowConstsStack (ab 0) rho stackOut →
      LiveSpillsStack stA3_0 stA3_1 stB3 true stackOut →
      (stackOut.drop 22528).take 504 =
        keccakExtractRate 21 stA1_0 ++ keccakExtractRate 21 stA2_0 ++ keccakExtractRate 21 stA3_0 →
      (stackOut.drop 23032).take 504 =
        keccakExtractRate 21 stA1_1 ++ keccakExtractRate 21 stA2_1 ++ keccakExtractRate 21 stA3_1 →
      (stackOut.drop 23536).take 504 =
        keccakExtractRate 21 stB1 ++ keccakExtractRate 21 stB2 ++ keccakExtractRate 21 stB3 →
      (∀ i, 5808 ≤ i → i < 7440 → stackOut[i]? = s119[i]?) →
      (∀ i, 13008 ≤ i → i < 18128 → stackOut[i]? = s119[i]?) →
      (∀ i, 19296 ≤ i → i < 19320 → stackOut[i]? = s119[i]?) →
      (∀ i < 25792, ¬ sampleWritten i → stackOut[i]? = s119[i]?) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        126 (b126InArgs (ab 0) (symAddr 20) zetasPtr r 0 stA3_0 stA3_1 stB3)
        rs [.init (ab 0) .full stackOut, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      119 (keccakSpec_b115.exParams.map (fun p => p.evalVal (symAddr 20) 24
        (fun k => (initScExt 7 8 9 14 zetasPtr r k).eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64)) stB3 stB3))
      rs [.init (ab 0) .full s119, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  let spList119 := [
    (b115ExSpillsSwap, stB3, stB3),
    (initA1Spills, stA1_0, stA1_1), (initB1Spills, stB1, stB1),
    (initA2Spills, stA2_0, stA2_1), (initB2Spills, stB2, stB2),
    (initA3Spills, stA3_0, stA3_1)]
  let rd119 := rdOr (rdOfSpillsTrie (rdSpillsListTrie spList119)) (rdRowConsts rho none)
  have hEval :
      (MlKemV5RejKeccak.forceTrie (rdSpillsListTrie spList119) fun tr119 =>
        let rdF := rdOr (rdOfSpillsTrie tr119) (rdRowConsts rho none)
        match runLogBrChainT {} 25792
          (symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none))
          (allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none))
          rdF 6 119 (keccakSpec_b115.exParams.map (·.toExtVal 24 (initScExt 7 8 9 14 zetasPtr r) stB3 stB3)) [] .empty true with
        | some (b', s126, wlog, wt, al) =>
          if Nat.beq b' 126 && al then
            some (s126,
              (wlogDisjointRC wlog && wlogDisjoint 5808 1632 wlog &&
               wlogDisjoint 13008 5120 wlog && wlogDisjoint 19296 24 wlog &&
               b169ASpills.all (fun p => wlogDisjoint p.1 16 wlog) &&
               b164ExtraASpills.all (fun p => wlogDisjoint p.1 16 wlog) &&
               wlogInSampleWritten wlog),
              b169BSpills.map (fun p => dLookupWlogOrRd128Trie rdF wt p.1),
              b164ExtraBSpills.map (fun p => dLookupWlogOrRd128Trie rdF wt p.1),
              (List.range 10).map (fun k => dLookupWlogTrie (22528 + 16 * k) .w128 wt),
              dLookupWlogTrie 22688 .w64 wt,
              (List.range 10).map (fun k => dLookupWlogTrie (22696 + 16 * k) .w128 wt),
              dLookupWlogTrie 22856 .w64 wt,
              (List.range 10).map (fun k => dLookupWlogTrie (22864 + 16 * k) .w128 wt),
              dLookupWlogTrie 23024 .w64 wt,
              (List.range 10).map (fun k => dLookupWlogTrie (23032 + 16 * k) .w128 wt),
              dLookupWlogTrie 23192 .w64 wt,
              (List.range 10).map (fun k => dLookupWlogTrie (23200 + 16 * k) .w128 wt),
              dLookupWlogTrie 23360 .w64 wt,
              (List.range 10).map (fun k => dLookupWlogTrie (23368 + 16 * k) .w128 wt),
              dLookupWlogTrie 23528 .w64 wt,
              (List.range 10).map (fun k => dLookupWlogTrie (23536 + 16 * k) .w128 wt),
              dLookupWlogTrie 23696 .w64 wt,
              (List.range 10).map (fun k => dLookupWlogTrie (23704 + 16 * k) .w128 wt),
              dLookupWlogTrie 23864 .w64 wt,
              (List.range 10).map (fun k => dLookupWlogTrie (23872 + 16 * k) .w128 wt),
              dLookupWlogTrie 24032 .w64 wt)
          else none
        | none => none) =
      some (b126ExtArgs zetasPtr r 0 stA3_0 stA3_1 stB3, true,
        b169BSpills.map (fun p => some (dualLane stB3 stB3 p.2)),
        b164ExtraBSpills.map (fun p => some (dualLane stB3 stB3 p.2)),
        (List.range 10).map (fun k => some (.val (.v128 (simdZip1_2d (dualLane stA1_0 stA1_1 (2 * k)) (dualLane stA1_0 stA1_1 (2 * k + 1)))))),
        some (.val (.int .w64 ((dualLane stA1_0 stA1_1 20).truncate 64))),
        (List.range 10).map (fun k => some (.val (.v128 (simdZip1_2d (dualLane stA2_0 stA2_1 (2 * k)) (dualLane stA2_0 stA2_1 (2 * k + 1)))))),
        some (.val (.int .w64 ((dualLane stA2_0 stA2_1 20).truncate 64))),
        (List.range 10).map (fun k => some (.val (.v128 (simdZip1_2d (dualLane stA3_0 stA3_1 (2 * k)) (dualLane stA3_0 stA3_1 (2 * k + 1)))))),
        some (.val (.int .w64 ((dualLane stA3_0 stA3_1 20).truncate 64))),
        (List.range 10).map (fun k => some (.val (.v128 (simdZip2_2d (dualLane stA1_0 stA1_1 (2 * k)) (dualLane stA1_0 stA1_1 (2 * k + 1)))))),
        some (.val (.int .w64 (((lane64 (dualLane stA1_0 stA1_1 20) 1).zeroExtend 128).truncate 64))),
        (List.range 10).map (fun k => some (.val (.v128 (simdZip2_2d (dualLane stA2_0 stA2_1 (2 * k)) (dualLane stA2_0 stA2_1 (2 * k + 1)))))),
        some (.val (.int .w64 (((lane64 (dualLane stA2_0 stA2_1 20) 1).zeroExtend 128).truncate 64))),
        (List.range 10).map (fun k => some (.val (.v128 (simdZip2_2d (dualLane stA3_0 stA3_1 (2 * k)) (dualLane stA3_0 stA3_1 (2 * k + 1)))))),
        some (.val (.int .w64 (((lane64 (dualLane stA3_0 stA3_1 20) 1).zeroExtend 128).truncate 64))),
        (List.range 10).map (fun k => some (.val (.v128 (simdZip1_2d (dualLane stB1 stB1 (2 * k)) (dualLane stB1 stB1 (2 * k + 1)))))),
        some (.val (.int .w64 ((dualLane stB1 stB1 20).truncate 64))),
        (List.range 10).map (fun k => some (.val (.v128 (simdZip1_2d (dualLane stB2 stB2 (2 * k)) (dualLane stB2 stB2 (2 * k + 1)))))),
        some (.val (.int .w64 ((dualLane stB2 stB2 20).truncate 64))),
        (List.range 10).map (fun k => some (.val (.v128 (simdZip1_2d (dualLane stB3 stB3 (2 * k)) (dualLane stB3 stB3 (2 * k + 1)))))),
        some (.val (.int .w64 ((dualLane stB3 stB3 20).truncate 64)))) := by
    conv_rhs =>
      simp only [b126ExtArgs, BitVec.ofNat_add]
    rfl_kernel
  rw [dForceTrie_eq] at hEval
  dsimp only at hEval
  cases hRunT : runLogBrChainT {} 25792
      (symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none))
      (allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none))
      rd119 6 119 (keccakSpec_b115.exParams.map (·.toExtVal 24 (initScExt 7 8 9 14 zetasPtr r) stB3 stB3)) [] .empty true with
  | none => rw [hRunT] at hEval; cases hEval
  | some p =>
    rcases p with ⟨b', s126, wlog, wt, al⟩
    rw [hRunT] at hEval; dsimp only at hEval
    split at hEval
    · rename_i hCond
      simp only [Bool.and_eq_true, Nat.beq_eq] at hCond
      rcases hCond with ⟨rfl, rfl⟩
      have hEqRun := runLogBrChainT_eq (ecfg := {}) (stackLen := 25792)
        (symMap := symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none))
        (allocaMap := allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none))
        (rd := rd119) 6 119 (keccakSpec_b115.exParams.map (·.toExtVal 24 (initScExt 7 8 9 14 zetasPtr r) stB3 stB3))
        [] .empty true rfl (fun _ => rfl)
      rw [hRunT] at hEqRun
      cases hRun : runLogBrChain {} 25792
          (symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none))
          (allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none))
          rd119 6 119 (keccakSpec_b115.exParams.map (·.toExtVal 24 (initScExt 7 8 9 14 zetasPtr r) stB3 stB3)) [] with
      | none => rw [hRun] at hEqRun; exact False.elim hEqRun
      | some p2 =>
      rcases p2 with ⟨b2', s2', wl2'⟩
      rw [hRun] at hEqRun
      rcases hEqRun with ⟨rfl, rfl, rfl, hAl, hWt⟩
      have hAlT : dWlogAllAligned8 wlog = true := hAl.symm
      have hWtEq : wt = dWlogToTrie wlog := hWt rfl
      subst hWtEq
      have hRd119Ex : ∀ off v, rd119 0 .w128 off = some v → extValIsExact v = true := by
        intro off v hR
        unfold rd119 rdOr at hR
        cases h1 : rdOfSpillsTrie (rdSpillsListTrie spList119) 0 .w128 off with
        | some v1 =>
            rw [h1] at hR; cases hR
            simp only [rdOfSpillsTrie] at h1
            cases hG : (rdSpillsListTrie spList119).get? (Nat.shiftRight off 3) with
            | none => rw [hG] at h1; cases h1
            | some ov => rw [hG] at h1; dsimp only at h1; split at h1 <;> cases h1; rfl
        | none =>
            rw [h1] at hR; simp only [rdRowConsts, beq_self_eq_true, ↓reduceIte, Option.map_none] at hR
            split at hR <;> cases hR <;> rfl
      simp only [Option.some.injEq, Prod.mk.injEq] at hEval
      rcases hEval with ⟨hS126, hDisj, hSp1, hSp2, hR0a, hR0b, hR0c, hR0d, hR0e, hR0f,
        hR1a, hR1b, hR1c, hR1d, hR1e, hR1f, hR2a, hR2b, hR2c, hR2d, hR2e, hR2f⟩
      have hSp1' : b169BSpills.map (fun p => lookupWlogOrRd128 rd119 wlog p.1) = b169BSpills.map (fun p => some (dualLane stB3 stB3 p.2)) := by
        rw [← hSp1]; exact List.map_congr_left fun p hp =>
          (dLookupWlogOrRd128Trie_eq rd119 wlog hAlT p.1 (by revert p hp; decide) (hRd119Ex p.1)).symm
      have hSp2' : b164ExtraBSpills.map (fun p => lookupWlogOrRd128 rd119 wlog p.1) = b164ExtraBSpills.map (fun p => some (dualLane stB3 stB3 p.2)) := by
        rw [← hSp2]; exact List.map_congr_left fun p hp =>
          (dLookupWlogOrRd128Trie_eq rd119 wlog hAlT p.1 (by revert p hp; decide) (hRd119Ex p.1)).symm
      have hConv10 : ∀ base, base % 8 = 0 →
          (List.range 10).map (fun k => dLookupWlogTrie (base + 16 * k) .w128 (dWlogToTrie wlog)) =
          (List.range 10).map (fun k => lookupWlog (base + 16 * k) .w128 wlog) := fun base hb =>
        List.map_congr_left fun k _ => dLookupWlogTrie_eq (base + 16 * k) (by omega) .w128 (Or.inr rfl) wlog hAlT
      rw [hConv10 22528 (by decide)] at hR0a
      rw [dLookupWlogTrie_eq 22688 (by decide) .w64 (Or.inl rfl) wlog hAlT] at hR0b
      rw [hConv10 22696 (by decide)] at hR0c
      rw [dLookupWlogTrie_eq 22856 (by decide) .w64 (Or.inl rfl) wlog hAlT] at hR0d
      rw [hConv10 22864 (by decide)] at hR0e
      rw [dLookupWlogTrie_eq 23024 (by decide) .w64 (Or.inl rfl) wlog hAlT] at hR0f
      rw [hConv10 23032 (by decide)] at hR1a
      rw [dLookupWlogTrie_eq 23192 (by decide) .w64 (Or.inl rfl) wlog hAlT] at hR1b
      rw [hConv10 23200 (by decide)] at hR1c
      rw [dLookupWlogTrie_eq 23360 (by decide) .w64 (Or.inl rfl) wlog hAlT] at hR1d
      rw [hConv10 23368 (by decide)] at hR1e
      rw [dLookupWlogTrie_eq 23528 (by decide) .w64 (Or.inl rfl) wlog hAlT] at hR1f
      rw [hConv10 23536 (by decide)] at hR2a
      rw [dLookupWlogTrie_eq 23696 (by decide) .w64 (Or.inl rfl) wlog hAlT] at hR2b
      rw [hConv10 23704 (by decide)] at hR2c
      rw [dLookupWlogTrie_eq 23864 (by decide) .w64 (Or.inl rfl) wlog hAlT] at hR2d
      rw [hConv10 23872 (by decide)] at hR2e
      rw [dLookupWlogTrie_eq 24032 (by decide) .w64 (Or.inl rfl) wlog hAlT] at hR2f
      exact step_init_b119_abstract (stA1_0 := stA1_0) (stA1_1 := stA1_1) (stB1 := stB1)
        (stA2_0 := stA2_0) (stA2_1 := stA2_1) (stA3_0 := stA3_0) (stA3_1 := stA3_1)
        (stB2 := stB2) (stB3 := stB3) rd119 hAbAlign hRC119
        (fun _ _ _ h => rdOr_sound (bases := fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64)
          (fun _ _ _ h1 => rdOfSpillsTrie_sound (fun e he => by
          simp only [spList119, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
          · exact ⟨by decide, fun p hp => hEx115 (p.2, p.1) (by revert p hp; decide)⟩
          · exact ⟨by decide, hA1_119⟩
          · exact ⟨by decide, hB1_119⟩
          · exact ⟨by decide, hA2_119⟩
          · exact ⟨by decide, hB2_119⟩
          · exact ⟨by decide, hA3_119⟩) h1)
          (fun _ _ _ h2 => rdRowConsts_sound (bases := fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64) rfl hRC119 (fun _ h => by cases h) h2) h)
        (fun _ _ _ _ h => rdOr_tail (fun _ _ _ _ h1 => rdOfSpillsTrie_tail _ h1)
          (fun _ _ _ _ h2 => by unfold rdRowConsts at h2; simp at h2) h)
        hA3_119 hRun hS126 hDisj ⟨hSp1', hSp2'⟩ ⟨⟨hR0a, hR0b⟩, ⟨hR0c, hR0d⟩, ⟨hR0e, hR0f⟩⟩
        ⟨⟨hR1a, hR1b⟩, ⟨hR1c, hR1d⟩, ⟨hR1e, hR1f⟩⟩ ⟨⟨hR2a, hR2b⟩, ⟨hR2c, hR2d⟩, ⟨hR2e, hR2f⟩⟩ hCont
    · cases hEval

private theorem step_init_squeeze
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    {zetasPtr : BitVec 64} {rho stackIn : List (BitVec 8)} {r : Nat}
    (hr : r < 3) (hrho : rho.length = 32)
    (hAbAlign : (ab 0).toNat % 16 = 0)
    (hRC : RowConstsStack (ab 0) rho stackIn)
    (hZ0 : (stackIn.drop 19296).take 8 = leBytes64 0#64)
    (hZ1 : (stackIn.drop 19304).take 8 = leBytes64 0#64)
    (hZ2 : (stackIn.drop 19312).take 8 = leBytes64 0#64)
    (h2336 : (stackIn.drop 2336).take 16 = leBytes128 (shakeInitLane4 r 0 1))
    (h1824 : (stackIn.drop 1824).take 16 = leBytes128 0#128)
    (h1984 : (stackIn.drop 1984).take 16 = leBytes128 0#128)
    (h2288 : (stackIn.drop 2288).take 16 = leBytes128 (BitVec.ofNat 128 r))
    (hZero : (stackIn.drop 5808).take 1632 = List.replicate 1632 0#8)
    (hCont : ∀ stackOut,
      RowConstsStack (ab 0) rho stackOut →
      (stackOut.drop 19296).take 8 = leBytes64 0#64 →
      (stackOut.drop 19304).take 8 = leBytes64 0#64 →
      (stackOut.drop 19312).take 8 = leBytes64 0#64 →
      LiveSpillsStack (rowKeccakState rho r 0 2) (rowKeccakState rho r 1 2)
        (rowKeccakState rho r 2 2) true stackOut →
      (stackOut.drop 22528).take 504 =
        CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) 3 →
      (stackOut.drop 23032).take 504 =
        CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) 3 →
      (stackOut.drop 23536).take 504 =
        CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) 3 →
      (stackOut.drop 5808).take 1632 = List.replicate 1632 0#8 →
      (∀ i, 13008 ≤ i → i < 18128 → stackOut[i]? = stackIn[i]?) →
      (∀ i < 25792, ¬ sampleWritten i → stackOut[i]? = stackIn[i]?) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        126 (b126InArgs (ab 0) (symAddr 20) zetasPtr r 0
          (rowKeccakState rho r 0 2) (rowKeccakState rho r 1 2) (rowKeccakState rho r 2 2))
        rs [.init (ab 0) .full stackOut, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      90 (b90InArgs (ab 0) (symAddr 20) zetasPtr rho r)
      rs [.init (ab 0) .full stackIn, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64
  let initA0 := shake128InitState rho (BitVec.ofNat 8 r) 0#8
  let initA1 := shake128InitState rho (BitVec.ofNat 8 r) 1#8
  let initB := shake128InitState rho (BitVec.ofNat 8 r) 2#8
  let stA1_0 := rowKeccakState rho r 0 0
  let stA1_1 := rowKeccakState rho r 1 0
  let stB1 := rowKeccakState rho r 2 0
  let stA2_0 := rowKeccakState rho r 0 1
  let stA2_1 := rowKeccakState rho r 1 1
  let stA3_0 := rowKeccakState rho r 0 2
  let stA3_1 := rowKeccakState rho r 1 2
  let stB2 := rowKeccakState rho r 2 1
  let stB3 := rowKeccakState rho r 2 2
  have hB90Args : b90InArgs (ab 0) (symAddr 20) zetasPtr rho r =
      keccakSpec_b90.inParams.map (fun p => p.evalVal (symAddr 20) 0 (fun k => (b90ScExt zetasPtr r k).eval bases) initA0 initA1) := by
    unfold b90InArgs b90ExtArgs
    rw [List.map_map]; apply List.map_congr_left; intro p hp
    cases p with
    | rnd => rfl
    | rcPtr => simp [KParamSpec.evalVal, ExtVal.eval]
    | sc k => rfl
    | lane l =>
        dsimp only [Function.comp_def, initA0, initA1]
        simp only [KParamSpec.evalVal, dualLane_shake128InitState]
        split_ifs <;> rfl
  rw [hB90Args]
  -- 1. Keccak b90..b93 -> b94
  refine bufReaches_keccak24_of_spec keccakSpec_b90 keccakSpec_b90_ok _ initA0 initA1 hRC.len ?_ ?_
  · intro p hp
    simp only [keccakSpec_b90, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rw [dualLane_shake128InitState]; exact h2336
    · rw [dualLane_shake128InitState]; exact h1824
    · rw [dualLane_shake128InitState]; exact h1984
  intro s94 hL94 hP90 hEx90
  rw [show keccakF1600 initA0 = stA1_0 from (rowKeccakState_0 hrho r 0).symm,
      show keccakF1600 initA1 = stA1_1 from (rowKeccakState_0 hrho r 1).symm] at hEx90 ⊢
  have hRC94 := keccak_pres_rc hRC hL94 hP90 (by decide)
  have h2288_94 : (s94.drop 2288).take 16 = leBytes128 (BitVec.ofNat 128 r) := by
    rw [list_slice_eq_of_getElem? (keccak_pres_range hP90 (a := 2288) (l := 16) (by decide) (by decide))]; exact h2288
  have hP90_5808 := keccak_pres_range hP90 (a := 5808) (l := 1632) (by decide) (by decide)
  have hP90_A := keccak_pres_range hP90 (a := 13008) (l := 5120) (by decide) (by decide)
  have hP90_Cnt := keccak_pres_range hP90 (a := 19296) (l := 24) (by decide) (by decide)
  have hP90_SW := keccak_pres_not_sw hP90 (by decide)
  -- 2. Glue b94 -> b95
  refine step_init_b94 hr hAbAlign hRC94 h2288_94 hEx90 ?_
  intro s95 hRC95 hSpA1_95 hIn95 hP94_5808 hP94_A hP94_Cnt hP94_SW
  have hA1_95 : ∀ p ∈ initA1Spills, (s95.drop p.1).take 16 = leBytes128 (dualLane stA1_0 stA1_1 p.2) :=
    fun p hp => hSpA1_95 p (List.mem_append_left _ hp)
  have hA1E_95 : ∀ p ∈ initA1ExtraSpills, (s95.drop p.1).take 16 = leBytes128 (dualLane stA1_0 stA1_1 p.2) :=
    fun p hp => hSpA1_95 p (List.mem_append_right _ hp)
  -- 3. Keccak b95..b98 -> b99
  refine bufReaches_keccak24_of_spec keccakSpec_b95 keccakSpec_b95_ok _ initB initB hRC95.len hIn95 ?_
  intro s99 hL99 hP95 hEx95
  rw [show keccakF1600 initB = stB1 from (rowKeccakState_0 hrho r 2).symm] at hEx95 ⊢
  have hRC99 := keccak_pres_rc hRC95 hL99 hP95 (by decide)
  have hA1_99 := keccak_pres_spills hA1_95 hP95 (by decide) (by decide)
  have hA1E_99 := keccak_pres_spills hA1E_95 hP95 (by decide) (by decide)
  have hP95_5808 := keccak_pres_range hP95 (a := 5808) (l := 1632) (by decide) (by decide)
  have hP95_A := keccak_pres_range hP95 (a := 13008) (l := 5120) (by decide) (by decide)
  have hP95_Cnt := keccak_pres_range hP95 (a := 19296) (l := 24) (by decide) (by decide)
  have hP95_SW := keccak_pres_not_sw hP95 (by decide)
  -- 4. Glue b99 -> b100
  refine step_init_b99 hAbAlign hRC99 hEx95 hA1_99 hA1E_99 ?_
  intro s100 hRC100 hSpB1_100 hIn100 hPA1_99 hP99_5808 hP99_A hP99_Cnt hP99_SW
  have hA1_100 : ∀ p ∈ initA1Spills, (s100.drop p.1).take 16 = leBytes128 (dualLane stA1_0 stA1_1 p.2) :=
    fun p hp => (hPA1_99 p hp).trans (hA1_99 p hp)
  have hB1_100 : ∀ p ∈ initB1Spills, (s100.drop p.1).take 16 = leBytes128 (dualLane stB1 stB1 p.2) :=
    fun p hp => hSpB1_100 p (List.mem_append_left _ hp)
  have hB1E_100 : ∀ p ∈ initB1ExtraSpills, (s100.drop p.1).take 16 = leBytes128 (dualLane stB1 stB1 p.2) :=
    fun p hp => hSpB1_100 p (List.mem_append_right _ hp)
  -- 5. Keccak b100..b103 -> b104
  refine bufReaches_keccak24_of_spec keccakSpec_b100 keccakSpec_b100_ok _ stA1_0 stA1_1 hRC100.len hIn100 ?_
  intro s104 hL104 hP100 hEx100
  rw [show keccakF1600 stA1_0 = stA2_0 from (rowKeccakState_succ rho r 0 0).symm,
      show keccakF1600 stA1_1 = stA2_1 from (rowKeccakState_succ rho r 1 0).symm] at hEx100 ⊢
  have hRC104 := keccak_pres_rc hRC100 hL104 hP100 (by decide)
  have hA1_104 := keccak_pres_spills hA1_100 hP100 (by decide) (by decide)
  have hB1_104 := keccak_pres_spills hB1_100 hP100 (by decide) (by decide)
  have hB1E_104 := keccak_pres_spills hB1E_100 hP100 (by decide) (by decide)
  have hP100_5808 := keccak_pres_range hP100 (a := 5808) (l := 1632) (by decide) (by decide)
  have hP100_A := keccak_pres_range hP100 (a := 13008) (l := 5120) (by decide) (by decide)
  have hP100_Cnt := keccak_pres_range hP100 (a := 19296) (l := 24) (by decide) (by decide)
  have hP100_SW := keccak_pres_not_sw hP100 (by decide)
  -- 6. Glue b104 -> b105
  refine step_init_b104 hAbAlign hRC104 hEx100 ?_
  intro s105 hRC105 hA2_105 hIn105 hP104_Sp hP104_5808 hP104_A hP104_Cnt hP104_SW
  have hA1_105 : ∀ p ∈ initA1Spills, (s105.drop p.1).take 16 = leBytes128 (dualLane stA1_0 stA1_1 p.2) :=
    fun p hp => (hP104_Sp p (List.mem_append_left _ (List.mem_append_left _ hp))).trans (hA1_104 p hp)
  have hB1_105 : ∀ p ∈ initB1Spills, (s105.drop p.1).take 16 = leBytes128 (dualLane stB1 stB1 p.2) :=
    fun p hp => (hP104_Sp p (List.mem_append_left _ (List.mem_append_right _ hp))).trans (hB1_104 p hp)
  have hB1E_105 : ∀ p ∈ initB1ExtraSpills, (s105.drop p.1).take 16 = leBytes128 (dualLane stB1 stB1 p.2) :=
    fun p hp => (hP104_Sp p (List.mem_append_right _ hp)).trans (hB1E_104 p hp)
  -- 7. Keccak b105..b108 -> b109
  refine bufReaches_keccak24_of_spec keccakSpec_b105 keccakSpec_b105_ok _ stA2_0 stA2_1 hRC105.len hIn105 ?_
  intro s109 hL109 hP105 hEx105
  rw [show keccakF1600 stA2_0 = stA3_0 from (rowKeccakState_succ rho r 0 1).symm,
      show keccakF1600 stA2_1 = stA3_1 from (rowKeccakState_succ rho r 1 1).symm] at hEx105 ⊢
  have hRC109 := keccak_pres_rc hRC105 hL109 hP105 (by decide)
  have hA1_109 := keccak_pres_spills hA1_105 hP105 (by decide) (by decide)
  have hB1_109 := keccak_pres_spills hB1_105 hP105 (by decide) (by decide)
  have hB1E_109 := keccak_pres_spills hB1E_105 hP105 (by decide) (by decide)
  have hA2_109 := keccak_pres_spills hA2_105 hP105 (by decide) (by decide)
  have hP105_5808 := keccak_pres_range hP105 (a := 5808) (l := 1632) (by decide) (by decide)
  have hP105_A := keccak_pres_range hP105 (a := 13008) (l := 5120) (by decide) (by decide)
  have hP105_Cnt := keccak_pres_range hP105 (a := 19296) (l := 24) (by decide) (by decide)
  have hP105_SW := keccak_pres_not_sw hP105 (by decide)
  -- 8. Glue b109 -> b110
  refine step_init_b109 hAbAlign hRC109 hEx105 hB1_109 hB1E_109 ?_
  intro s110 hRC110 hA3_110 hIn110 hP109_Sp hP109_5808 hP109_A hP109_Cnt hP109_SW
  have hA1_110 : ∀ p ∈ initA1Spills, (s110.drop p.1).take 16 = leBytes128 (dualLane stA1_0 stA1_1 p.2) :=
    fun p hp => (hP109_Sp p (List.mem_append_left _ (List.mem_append_left _ hp))).trans (hA1_109 p hp)
  have hB1_110 : ∀ p ∈ initB1Spills, (s110.drop p.1).take 16 = leBytes128 (dualLane stB1 stB1 p.2) :=
    fun p hp => (hP109_Sp p (List.mem_append_left _ (List.mem_append_right _ hp))).trans (hB1_109 p hp)
  have hA2_110 : ∀ p ∈ initA2Spills, (s110.drop p.1).take 16 = leBytes128 (dualLane stA2_0 stA2_1 p.2) :=
    fun p hp => (hP109_Sp p (List.mem_append_right _ hp)).trans (hA2_109 p hp)
  -- 9. Keccak b110..b113 -> b114
  refine bufReaches_keccak24_of_spec keccakSpec_b110 keccakSpec_b110_ok _ stB1 stB1 hRC110.len hIn110 ?_
  intro s114 hL114 hP110 hEx110
  rw [show keccakF1600 stB1 = stB2 from (rowKeccakState_succ rho r 2 0).symm] at hEx110 ⊢
  have hRC114 := keccak_pres_rc hRC110 hL114 hP110 (by decide)
  have hA1_114 := keccak_pres_spills hA1_110 hP110 (by decide) (by decide)
  have hB1_114 := keccak_pres_spills hB1_110 hP110 (by decide) (by decide)
  have hA2_114 := keccak_pres_spills hA2_110 hP110 (by decide) (by decide)
  have hA3_114 := keccak_pres_spills hA3_110 hP110 (by decide) (by decide)
  have hP110_5808 := keccak_pres_range hP110 (a := 5808) (l := 1632) (by decide) (by decide)
  have hP110_A := keccak_pres_range hP110 (a := 13008) (l := 5120) (by decide) (by decide)
  have hP110_Cnt := keccak_pres_range hP110 (a := 19296) (l := 24) (by decide) (by decide)
  have hP110_SW := keccak_pres_not_sw hP110 (by decide)
  -- 10. Glue b114 -> b115
  refine step_init_b114 hAbAlign hRC114 hEx110 ?_
  intro s115 hRC115 hB2_115 hIn115 hP114_Sp hP114_5808 hP114_A hP114_Cnt hP114_SW
  have hA1_115 : ∀ p ∈ initA1Spills, (s115.drop p.1).take 16 = leBytes128 (dualLane stA1_0 stA1_1 p.2) :=
    fun p hp => (hP114_Sp p (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hp)))).trans (hA1_114 p hp)
  have hB1_115 : ∀ p ∈ initB1Spills, (s115.drop p.1).take 16 = leBytes128 (dualLane stB1 stB1 p.2) :=
    fun p hp => (hP114_Sp p (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hp)))).trans (hB1_114 p hp)
  have hA2_115 : ∀ p ∈ initA2Spills, (s115.drop p.1).take 16 = leBytes128 (dualLane stA2_0 stA2_1 p.2) :=
    fun p hp => (hP114_Sp p (List.mem_append_left _ (List.mem_append_right _ hp))).trans (hA2_114 p hp)
  have hA3_115 : ∀ p ∈ initA3Spills, (s115.drop p.1).take 16 = leBytes128 (dualLane stA3_0 stA3_1 p.2) :=
    fun p hp => (hP114_Sp p (List.mem_append_right _ hp)).trans (hA3_114 p hp)
  -- 11. Keccak b115..b118 -> b119
  refine bufReaches_keccak24_of_spec keccakSpec_b115 keccakSpec_b115_ok _ stB2 stB2 hRC115.len hIn115 ?_
  intro s119 hL119 hP115 hEx115
  rw [show keccakF1600 stB2 = stB3 from (rowKeccakState_succ rho r 2 1).symm] at hEx115 ⊢
  have hRC119 := keccak_pres_rc hRC115 hL119 hP115 (by decide)
  have hA1_119 := keccak_pres_spills hA1_115 hP115 (by decide) (by decide)
  have hB1_119 := keccak_pres_spills hB1_115 hP115 (by decide) (by decide)
  have hA2_119 := keccak_pres_spills hA2_115 hP115 (by decide) (by decide)
  have hA3_119 := keccak_pres_spills hA3_115 hP115 (by decide) (by decide)
  have hB2_119 := keccak_pres_spills hB2_115 hP115 (by decide) (by decide)
  have hP115_5808 := keccak_pres_range hP115 (a := 5808) (l := 1632) (by decide) (by decide)
  have hP115_A := keccak_pres_range hP115 (a := 13008) (l := 5120) (by decide) (by decide)
  have hP115_Cnt := keccak_pres_range hP115 (a := 19296) (l := 24) (by decide) (by decide)
  have hP115_SW := keccak_pres_not_sw hP115 (by decide)
  -- 12. Glue b119..b124 -> b126
  refine step_init_b119 hAbAlign hRC119 hEx115 hA1_119 hB1_119 hA2_119 hB2_119 hA3_119 ?_
  intro s126 hRC126 hLS126 hRate0 hRate1 hRate2 hP119_5808 hP119_A hP119_Cnt hP119_SW
  have hChain5808 : ∀ i, 5808 ≤ i → i < 7440 → s126[i]? = stackIn[i]? := fun i h1 h2 =>
    (hP119_5808 i h1 h2).trans ((hP115_5808 i h1 h2).trans ((hP114_5808 i h1 h2).trans
    ((hP110_5808 i h1 h2).trans ((hP109_5808 i h1 h2).trans ((hP105_5808 i h1 h2).trans
    ((hP104_5808 i h1 h2).trans ((hP100_5808 i h1 h2).trans ((hP99_5808 i h1 h2).trans
    ((hP95_5808 i h1 h2).trans ((hP94_5808 i h1 h2).trans (hP90_5808 i h1 h2)))))))))))
  have hChainA : ∀ i, 13008 ≤ i → i < 18128 → s126[i]? = stackIn[i]? := fun i h1 h2 =>
    (hP119_A i h1 h2).trans ((hP115_A i h1 h2).trans ((hP114_A i h1 h2).trans
    ((hP110_A i h1 h2).trans ((hP109_A i h1 h2).trans ((hP105_A i h1 h2).trans
    ((hP104_A i h1 h2).trans ((hP100_A i h1 h2).trans ((hP99_A i h1 h2).trans
    ((hP95_A i h1 h2).trans ((hP94_A i h1 h2).trans (hP90_A i h1 h2)))))))))))
  have hChainCnt : ∀ i, 19296 ≤ i → i < 19320 → s126[i]? = stackIn[i]? := fun i h1 h2 =>
    (hP119_Cnt i h1 h2).trans ((hP115_Cnt i h1 h2).trans ((hP114_Cnt i h1 h2).trans
    ((hP110_Cnt i h1 h2).trans ((hP109_Cnt i h1 h2).trans ((hP105_Cnt i h1 h2).trans
    ((hP104_Cnt i h1 h2).trans ((hP100_Cnt i h1 h2).trans ((hP99_Cnt i h1 h2).trans
    ((hP95_Cnt i h1 h2).trans ((hP94_Cnt i h1 h2).trans (hP90_Cnt i h1 h2)))))))))))
  have hChainSW : ∀ i < 25792, ¬ sampleWritten i → s126[i]? = stackIn[i]? := fun i hi hNot =>
    (hP119_SW i hi hNot).trans ((hP115_SW i hi hNot).trans ((hP114_SW i hi hNot).trans
    ((hP110_SW i hi hNot).trans ((hP109_SW i hi hNot).trans ((hP105_SW i hi hNot).trans
    ((hP104_SW i hi hNot).trans ((hP100_SW i hi hNot).trans ((hP99_SW i hi hNot).trans
    ((hP95_SW i hi hNot).trans ((hP94_SW i hi hNot).trans (hP90_SW i hi hNot)))))))))))
  exact hCont s126 hRC126
    ((list_slice_eq_of_getElem? (fun j h1 h2 => hChainCnt j (by omega) (by omega))).trans hZ0)
    ((list_slice_eq_of_getElem? (fun j h1 h2 => hChainCnt j (by omega) (by omega))).trans hZ1)
    ((list_slice_eq_of_getElem? (fun j h1 h2 => hChainCnt j (by omega) (by omega))).trans hZ2)
    hLS126
    (hRate0.trans (shake128FirstBlocks_three _).symm)
    (hRate1.trans (shake128FirstBlocks_three _).symm)
    (hRate2.trans (shake128FirstBlocks_three _).symm)
    ((list_slice_eq_of_getElem? (fun j h1 h2 => hChain5808 j h1 h2)).trans hZero)
    hChainA hChainSW

private theorem bufFuncMReaches_append_right {α : Type} {raw : BufRawSem}
    (extra : BufMem) :
    ∀ {m : BufMem} {prog : FuncM α} {Q : α → BufMem → Prop},
      BufFuncMReaches m prog Q raw →
      BufFuncMReaches (m ++ extra) prog (fun a m' => ∃ m1, m' = m1 ++ extra ∧ Q a m1) raw := by
  intro m prog Q h
  induction h with
  | ret hQ => exact .ret ⟨_, rfl, hQ⟩
  | assert hC _ ih => exact .assert hC ih
  | undef _ ih => exact .undef (fun v hv => ih v hv)
  | isaRaw hTab _ ih => exact .isaRaw hTab (fun outs hRel hLen => ih outs hRel hLen)
  | @load_at m0 idx c w addr v k Q' hCell hRd _ ih =>
      have hLen : idx < m0.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hCell; cases hCell
      have hCell' : (m0 ++ extra)[idx]? = some c := by rw [List.getElem?_append_left hLen]; exact hCell
      exact .load_at (idx := idx) hCell' hRd ih
  | @load_uninit_at m0 idx base addr len uoff w k Q' hCell hAddr hBound hRange _ ih =>
      have hLen : idx < m0.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hCell; cases hCell
      have hCell' : (m0 ++ extra)[idx]? = some (.uninit base len) := by
        rw [List.getElem?_append_left hLen]; exact hCell
      refine .load_uninit_at (idx := idx) hCell' hAddr hBound hRange fun bs hBs => ?_
      have hRep : BufMem.replaceAt (m0 ++ extra) idx (BufCell.uninitMaterialize base len uoff w bs) =
          BufMem.replaceAt m0 idx (BufCell.uninitMaterialize base len uoff w bs) ++ extra := by
        simp [BufMem.replaceAt, List.take_append_of_le_length (Nat.le_of_lt hLen),
          List.drop_append_of_le_length (show idx + 1 ≤ m0.length by omega), List.append_assoc]
      rw [hRep]; exact ih bs hBs
  | @store_at m0 idx c w addr v cs' k Q' hCell hWr _ ih =>
      have hLen : idx < m0.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hCell; cases hCell
      have hCell' : (m0 ++ extra)[idx]? = some c := by rw [List.getElem?_append_left hLen]; exact hCell
      have hRep : BufMem.replaceAt (m0 ++ extra) idx cs' = BufMem.replaceAt m0 idx cs' ++ extra := by
        simp [BufMem.replaceAt, List.take_append_of_le_length (Nat.le_of_lt hLen),
          List.drop_append_of_le_length (show idx + 1 ≤ m0.length by omega), List.append_assoc]
      exact .store_at (idx := idx) hCell' hWr (by rw [hRep]; exact ih)

private theorem bufReaches_trans {pfn : PromotedFn} {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64} {raw : BufRawSem}
    {Stop1 Stop2 : StepOutcome → BufMem → Prop}
    {b : BlockId} {vs : List Val} {rs : RegEnv} {m : BufMem}
    (h1 : BufReaches pfn symAddr ab tls Stop1 b vs rs m raw)
    (h2 : ∀ out m', Stop1 out m' →
      match out with
      | .ret vals nrs => Stop2 (.ret vals nrs) m'
      | .jump nb nvs nrs => BufReaches pfn symAddr ab tls Stop2 nb nvs nrs m' raw) :
    BufReaches pfn symAddr ab tls Stop2 b vs rs m raw := by
  induction h1 with
  | done b vs rs m hS => exact h2 (.jump b vs rs) m hS
  | stepMid b vs rs m Mid hStep hRet _ ih =>
      refine .stepMid b vs rs m Mid hStep ?_ ?_
      · intro vals nrs m' hMid; exact h2 (.ret vals nrs) m' (hRet vals nrs m' hMid)
      · intro nb nvs nrs m' hMid; exact ih nb nvs nrs m' hMid

private theorem bufReaches_append_right {pfn : PromotedFn} {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64} {raw : BufRawSem}
    (extra : BufMem) {Stop : StepOutcome → BufMem → Prop}
    {b : BlockId} {vs : List Val} {rs : RegEnv} {m : BufMem}
    (h : BufReaches pfn symAddr ab tls Stop b vs rs m raw) :
    BufReaches pfn symAddr ab tls
      (fun out m' => ∃ m1, m' = m1 ++ extra ∧ Stop out m1) b vs rs (m ++ extra) raw := by
  induction h with
  | done b vs rs m hS => exact .done b vs rs _ ⟨m, rfl, hS⟩
  | stepMid b vs rs m Mid hStep hRet _ ih =>
      refine .stepMid b vs rs _ (fun out m' => ∃ m1, m' = m1 ++ extra ∧ Mid out m1)
        (bufFuncMReaches_append_right extra hStep) ?_ ?_
      · intro vals nrs m' ⟨m1, hm1, hMid⟩; exact ⟨m1, hm1, hRet vals nrs m1 hMid⟩
      · intro nb nvs nrs m' ⟨m1, hm1, hMid⟩; rw [hm1]; exact ih nb nvs nrs m1 hMid

private theorem step_rejCol_ext
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    (bOuter bStore bHead bEntry bAdd bDec bDone : BlockId)
    (nPass nChunks bufBase bufStride col cIn : Nat)
    (hcol : col < 3) (hnPos : 0 < nChunks) (hcIn : cIn ≤ 256)
    (hBufDisj : 5808 + 544 * col + 544 ≤ bufBase + bufStride * col ∨
                bufBase + bufStride * col + 24 * nChunks ≤ 5808 + 544 * col)
    (hBufFit : bufBase + bufStride * col + 24 * nChunks ≤ 25792)
    (hDag : checkDecapsRej bEntry bAdd nPass = true)
    (hShell : checkRejShell mlkemV5Decaps768_l1 nPass bHead bEntry bAdd bDec bStore = true)
    {hws : List (BitVec 16)} {buf stackIn : List (BitVec 8)}
    (hHwsLen : hws.length = 272) (hAbAlign : (ab 0).toNat % 16 = 0)
    (hStackLen : stackIn.length = 25792) (_hBufLen : buf.length = 24 * nChunks)
    (hBufSl : (stackIn.drop (bufBase + bufStride * col)).take (24 * nChunks) = buf)
    (hCntIn : (stackIn.drop (19296 + 8 * col)).take 8 = leBytes64 (BitVec.ofNat 64 cIn))
    (hOutIn : (stackIn.drop (5808 + 544 * col)).take 544 = packHalfwordsLE hws)
    {blkO blkS : V4Block}
    (hBlkO : mlkemV5Decaps768_l1.blocks[bOuter]? = some blkO)
    (hBlkS : mlkemV5Decaps768_l1.blocks[bStore]? = some blkS)
    {inSArgs headSArgs tSArgs eSArgs : List ExtVal}
    (hInEx : extEnvAllExact inSArgs = true)
    (hStepO : stepExtBr {} (symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none))
      (allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none)) blkO inSArgs
      [{ base := ab 0, len := 25792, dq := .full, constBytes := some stackIn, readConst := false,
         slots := [(19296 + 8 * col, .w64, .val (.int .w64 (BitVec.ofNat 64 cIn)))] }] =
      some (bHead, headSArgs,
        [{ base := ab 0, len := 25792, dq := .full, constBytes := some stackIn, readConst := false,
           slots := [(19296 + 8 * col, .w64, .val (.int .w64 (BitVec.ofNat 64 cIn)))] }]))
    (hHeadEq : headSArgs = headSArgs.take nPass ++ [.val (.int .w64 (BitVec.ofNat 64 cIn)),
      .ptr 0 (5808 + 544 * col), .ptr 0 (bufBase + bufStride * col + 11),
      .val (.int .w64 (BitVec.ofNat 64 nChunks))])
    (hPassLen : (headSArgs.take nPass).length = nPass)
    (hPassEx : extEnvAllExact (headSArgs.take nPass) = true)
    (hStepS : ∀ stackMid, stepExtCondBr {} (symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none))
      (allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none)) blkS
      (headSArgs.take nPass ++ [.val (.int .w64 (BitVec.ofNat 64 (rejChunksFoldPure buf nChunks cIn hws).1))])
      [{ base := ab 0, len := 25792, dq := .full, constBytes := some stackMid, readConst := false }] =
      some (.val (.bool (decide (col = 2))), bDone, tSArgs, bOuter, eSArgs,
        [{ base := ab 0, len := 25792, dq := .full, constBytes := some stackMid, readConst := false,
           slots := [(19296 + 8 * col, .w64, .val (.int .w64 (BitVec.ofNat 64 (rejChunksFoldPure buf nChunks cIn hws).1)))],
           clobbered := [(19296 + 8 * col, 8)] }]))
    (hExT : extEnvAllExact tSArgs = true) (hExE : extEnvAllExact eSArgs = true)
    (hCont : ∀ stackOut,
      stackOut.length = 25792 →
      (∀ i, ¬(5808 + 544 * col ≤ i ∧ i < 5808 + 544 * col + 544) →
            ¬(19296 + 8 * col ≤ i ∧ i < 19296 + 8 * col + 8) → stackOut[i]? = stackIn[i]?) →
      let res := rejChunksFoldPure buf nChunks cIn hws
      (stackOut.drop (5808 + 544 * col)).take 544 = packHalfwordsLE res.2 →
      (stackOut.drop (19296 + 8 * col)).take 8 = leBytes64 (BitVec.ofNat 64 res.1) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        (if col = 2 then bDone else bOuter)
        (if col = 2 then tSArgs.map (ExtVal.eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64))
                    else eSArgs.map (ExtVal.eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64)))
        rs [.init (ab 0) .full stackOut, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      bOuter (inSArgs.map (ExtVal.eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64)))
      rs [.init (ab 0) .full stackIn, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64
  have hSym : ∀ s a ev, (symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none)) s a = some ev →
      ev.Matches bases (.int .w64 (symAddr s + BitVec.ofInt 64 a)) :=
    symMapOfBase_sound (fun s ev h => by split at h <;> cases h; simp [ExtVal.Matches, bases])
  have hAll : ∀ sl o ev, (allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none)) sl o = some ev →
      ev.Matches bases (.int .w64 (ab sl + BitVec.ofInt 64 o)) :=
    allocaMapOfBase_sound (fun sl ev h => by cases sl with | zero => cases h; simp [ExtVal.Matches, bases] | succ _ => cases h)
  have hEb0 : ExtBuf.Matches bases
      { base := ab 0, len := 25792, dq := .full, constBytes := some stackIn, readConst := false,
        slots := [(19296 + 8 * col, .w64, .val (.int .w64 (BitVec.ofNat 64 cIn)))] }
      (.init (ab 0) .full stackIn) := by
    refine ⟨stackIn, rfl, hStackLen, (show 25792 ≤ 2 ^ 64 by decide), fun _ _ _ h _ => by cases h; rfl,
      fun _ _ h _ _ => by simp at h, ?_⟩
    intro off w ev hMem; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
    rcases hMem with ⟨rfl, rfl, rfl⟩
    refine ⟨by change 19296 + 8 * col + 8 ≤ 25792; omega, ?_⟩; rw [hCntIn]
    change Val.decodeLE .w64 (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 cIn))) = _
    rw [Val.decodeLE_encodeLE .w64 rfl]
  have hExAppend : ∀ (xs ys : List ExtVal), extEnvAllExact (xs ++ ys) = (extEnvAllExact xs && extEnvAllExact ys) := by
    intro xs ys; induction xs with
    | nil => simp [extEnvAllExact]
    | cons x xs ih => simp [extEnvAllExact, ih, Bool.and_assoc]
  have hHeadEx : extEnvAllExact headSArgs = true := by
    rw [hHeadEq, hExAppend, hPassEx]; rfl
  let rcCell : BufCell := .init (symAddr 20) .discarded keccakRcAtom.bytes
  let Stop1 : StepOutcome → BufMem → Prop := fun out m1 =>
    ∃ stackOut, out = .jump (if col = 2 then bDone else bOuter)
        (if col = 2 then tSArgs.map (ExtVal.eval bases) else eSArgs.map (ExtVal.eval bases)) rs ∧
      m1 = [.init (ab 0) .full stackOut] ∧ stackOut.length = 25792 ∧
      (∀ i, ¬(5808 + 544 * col ≤ i ∧ i < 5808 + 544 * col + 544) →
            ¬(19296 + 8 * col ≤ i ∧ i < 19296 + 8 * col + 8) → stackOut[i]? = stackIn[i]?) ∧
      (stackOut.drop (5808 + 544 * col)).take 544 = packHalfwordsLE (rejChunksFoldPure buf nChunks cIn hws).2 ∧
      (stackOut.drop (19296 + 8 * col)).take 8 = leBytes64 (BitVec.ofNat 64 (rejChunksFoldPure buf nChunks cIn hws).1)
  refine bufReaches_trans (bufReaches_append_right [rcCell] (m := [.init (ab 0) .full stackIn]) (Stop := Stop1) ?_) ?_
  · refine bufReaches_br_of_stepExtOpsFast (bases := bases) hBlkO (fun _ => hAbAlign)
      (fun i eb h => by match i with | 0 => cases h; rfl | _ + 1 => simp at h)
      hSym hAll hInEx hHeadEx hStepO (extBufsMatch_cons hEb0 (extBufsMatch_nil _)) ?_
    intro m1 hM1
    rcases extBufsMatch_cons_elim hM1 with ⟨c1, r1, rfl, hMc1, hMr1⟩
    have := extBufsMatch_nil_elim hMr1; subst this
    rcases hMc1 with ⟨bs1, rfl, hL1, _, hConst1, _, _⟩
    dsimp only at hL1
    have hBs1Eq : bs1 = stackIn := by
      have hSl := hConst1 stackIn 0 25792 rfl (by simp [allDisjoint])
      rw [List.drop_zero, List.drop_zero, List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at hSl
      exact hSl
    subst bs1
    rw [hHeadEq, List.map_append]
    have hPtrEval : ∀ o, o ≠ 0 → (ExtVal.ptr 0 o).eval bases = .int .w64 (ab 0 + BitVec.ofNat 64 o) := by
      intro o ho; cases o with | zero => exact absurd rfl ho | succ _ => simp [ExtVal.eval, bases]
    simp only [List.map_cons, List.map_nil]
    rw [hPtrEval (5808 + 544 * col) (by omega), hPtrEval (bufBase + bufStride * col + 11) (by omega)]
    simp only [ExtVal.eval]
    have hBufGet : ∀ o, o < 24 * nChunks →
        stackIn.getD (bufBase + bufStride * col + o) 0#8 = buf.getD o 0#8 := fun o ho => by
      have h := congrArg (fun l => l.getD o 0#8) hBufSl
      simpa only [List.getD, List.getElem?_take_of_lt ho, List.getElem?_drop] using h
    refine bufReaches_rejInner_of_spec (mTail := []) nPass nChunks bHead bEntry bAdd bDec bStore hnPos
      hDag hShell (s := cIn) ((headSArgs.take nPass).map (ExtVal.eval bases)) (by rw [List.length_map, hPassLen])
      (by omega) hBufFit hBufDisj (by omega) hStackLen hBufGet hHwsLen hOutIn ?_
    intro stackMid hMidLen hMidPres hMidSl
    have hStoreArgs : (headSArgs.take nPass).map (ExtVal.eval bases) ++
        [.int .w64 (BitVec.ofNat 64 (rejChunksFoldPure buf nChunks cIn hws).1)] =
        (headSArgs.take nPass ++ [ExtVal.val (.int .w64 (BitVec.ofNat 64 (rejChunksFoldPure buf nChunks cIn hws).1))]).map
          (ExtVal.eval bases) := by simp [ExtVal.eval]
    rw [hStoreArgs]
    have hStoreEx : extEnvAllExact (headSArgs.take nPass ++
        [.val (.int .w64 (BitVec.ofNat 64 (rejChunksFoldPure buf nChunks cIn hws).1))]) = true := by
      rw [hExAppend, hPassEx]; rfl
    have hEbMid : ExtBuf.Matches bases
        { base := ab 0, len := 25792, dq := .full, constBytes := some stackMid, readConst := false }
        (.init (ab 0) .full stackMid) :=
      ⟨stackMid, rfl, hMidLen, (show 25792 ≤ 2 ^ 64 by decide), fun _ _ _ h _ => by cases h; rfl,
       fun _ _ h _ _ => by simp at h, fun _ _ _ h => by simp at h⟩
    refine bufReaches_condBr_of_stepExtOpsFast (bases := bases) (cond := decide (col = 2)) hBlkS
      (fun _ => hAbAlign) (fun i eb h => by match i with | 0 => cases h; rfl | _ + 1 => simp at h)
      hSym hAll hStoreEx hExT hExE (hStepS stackMid) rfl rfl
      (extBufsMatch_cons hEbMid (extBufsMatch_nil _)) ?_
    intro mOut hMOut
    rcases extBufsMatch_cons_elim hMOut with ⟨cOut, rOut, rfl, hMcOut, hMrOut⟩
    have := extBufsMatch_nil_elim hMrOut; subst this
    have hMcOutCopy := hMcOut
    rcases hMcOut with ⟨stackOut, rfl, hOutLen, _, hConstOut, _, _⟩
    dsimp only at hOutLen
    have hPresOut : ∀ i, ¬(19296 + 8 * col ≤ i ∧ i < 19296 + 8 * col + 8) → stackOut[i]? = stackMid[i]? := by
      intro i hO
      by_cases hi : i < 25792
      · have hSl := hConstOut stackMid i 1 rfl
          (by simp only [allDisjoint, List.all_cons, List.all_nil, Bool.and_true,
            disjointRange, Bool.or_eq_true, Nat.ble_eq]; omega)
        have h1 := congrArg (fun l => l[0]?) hSl
        simpa [List.getElem?_take_of_lt, List.getElem?_drop] using h1
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    have hCntOut : (stackOut.drop (19296 + 8 * col)).take 8 =
        leBytes64 (BitVec.ofNat 64 (rejChunksFoldPure buf nChunks cIn hws).1) :=
      (hMcOutCopy.get_slot64 (by simp [lookupSlot])).2
    have hSlOut : (stackOut.drop (5808 + 544 * col)).take 544 =
        packHalfwordsLE (rejChunksFoldPure buf nChunks cIn hws).2 := by
      rw [← hMidSl]; exact list_slice_eq_of_getElem? (fun j h1 h2 => hPresOut j (by omega))
    have hPresAll : ∀ i, ¬(5808 + 544 * col ≤ i ∧ i < 5808 + 544 * col + 544) →
        ¬(19296 + 8 * col ≤ i ∧ i < 19296 + 8 * col + 8) → stackOut[i]? = stackIn[i]? :=
      fun i h1 h2 => (hPresOut i h2).trans (hMidPres i h1)
    by_cases hC2 : col = 2
    · subst hC2; simp only [Stop1, decide_true, ↓reduceIte]
      exact .done _ _ _ _ ⟨stackOut, rfl, rfl, hOutLen, hPresAll, hSlOut, hCntOut⟩
    · simp only [Stop1, hC2, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact .done _ _ _ _ ⟨stackOut, rfl, rfl, hOutLen, hPresAll, hSlOut, hCntOut⟩
  · intro out m' ⟨m1, hM', stackOut, hJ, hM1, hOL, hOP, hOSl, hOCnt⟩
    subst hM' hJ hM1
    exact hCont stackOut hOL hOP hOSl hOCnt

private theorem rej_init_raw_inv {seed : List (BitVec 8)}
    (hLen : (CryptoGames.MLKEM.shake128FirstBlocks seed 3).length = 504) :
    let res := rejChunksFoldPure (CryptoGames.MLKEM.shake128FirstBlocks seed 3) 21 0 (List.replicate 272 0#16)
    RejSlotRawInv (CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks seed 3))
      res.1 res.2 := by
  have hStep := rejSlotClampedInv_init.1.step_chunks (CryptoGames.MLKEM.shake128FirstBlocks seed 3) 21 (by omega)
  dsimp only at hStep
  rw [List.nil_append, show 24 * 21 = 504 by decide, List.take_of_length_le (by omega)] at hStep
  exact hStep

private theorem step_rejCol_init
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    {zetasPtr : BitVec 64} {stA3_0 stA3_1 stB3 : KeccakState}
    {buf stackIn : List (BitVec 8)} {r col : Nat}
    (_hr : r < 3) (hcol : col < 3)
    (hAbAlign : (ab 0).toNat % 16 = 0)
    (hStackLen : stackIn.length = 25792) (hBufLen : buf.length = 504)
    (hBufSl : (stackIn.drop (22528 + 504 * col)).take 504 = buf)
    (hCnt0 : (stackIn.drop (19296 + 8 * col)).take 8 = leBytes64 0#64)
    (hOut0 : (stackIn.drop (5808 + 544 * col)).take 544 = packHalfwordsLE (List.replicate 272 0#16))
    (hCont : ∀ stackOut,
      stackOut.length = 25792 →
      (∀ i, ¬(5808 + 544 * col ≤ i ∧ i < 5808 + 544 * col + 544) →
            ¬(19296 + 8 * col ≤ i ∧ i < 19296 + 8 * col + 8) → stackOut[i]? = stackIn[i]?) →
      let res := rejChunksFoldPure buf 21 0 (List.replicate 272 0#16)
      (stackOut.drop (5808 + 544 * col)).take 544 = packHalfwordsLE res.2 →
      (stackOut.drop (19296 + 8 * col)).take 8 = leBytes64 (BitVec.ofNat 64 res.1) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        (if col = 2 then 164 else 126)
        (if col = 2 then b164InArgs (ab 0) (symAddr 20) zetasPtr r stA3_0 stA3_1 stB3
                    else b126InArgs (ab 0) (symAddr 20) zetasPtr r (col + 1) stA3_0 stA3_1 stB3)
        rs [.init (ab 0) .full stackOut, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      126 (b126InArgs (ab 0) (symAddr 20) zetasPtr r col stA3_0 stA3_1 stB3)
      rs [.init (ab 0) .full stackIn, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  have hB126Eq : ∀ c, b126InArgs (ab 0) (symAddr 20) zetasPtr r c stA3_0 stA3_1 stB3 =
      (b126ExtArgs zetasPtr r c stA3_0 stA3_1 stB3).map (ExtVal.eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64)) :=
    fun _ => rfl
  have hB164Eq : b164InArgs (ab 0) (symAddr 20) zetasPtr r stA3_0 stA3_1 stB3 =
      (b164ExtArgs zetasPtr r stA3_0 stA3_1 stB3).map (ExtVal.eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64)) :=
    rfl
  rw [hB126Eq col]
  have hC3 : col = 0 ∨ col = 1 ∨ col = 2 := by omega
  rcases hC3 with rfl | rfl | rfl <;>
    refine step_rejCol_ext 126 125 129 130 127 128 164 37 21 22528 504 _ 0
      (by decide) (by decide) (by decide) (Or.inl (by decide)) (by decide)
      rejChunkInit_ok rejShellInit_ok (by simp) hAbAlign hStackLen hBufLen hBufSl hCnt0 hOut0
      rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl rfl
      (fun stackOut hOL hOP hOSl hOCnt => by
        have h := hCont stackOut hOL hOP hOSl hOCnt
        simp only [show ((0 : Nat) = 2) = False by decide, show ((1 : Nat) = 2) = False by decide,
          ↓reduceIte, hB126Eq, hB164Eq] at h ⊢
        exact h)

private theorem step_rej3_init
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    {zetasPtr : BitVec 64} {rho stackIn : List (BitVec 8)} {r : Nat}
    (hr : r < 3) (hAbAlign : (ab 0).toNat % 16 = 0)
    (hRC : RowConstsStack (ab 0) rho stackIn)
    (hZ0 : (stackIn.drop 19296).take 8 = leBytes64 0#64)
    (hZ1 : (stackIn.drop 19304).take 8 = leBytes64 0#64)
    (hZ2 : (stackIn.drop 19312).take 8 = leBytes64 0#64)
    (hLS : LiveSpillsStack (rowKeccakState rho r 0 2) (rowKeccakState rho r 1 2)
      (rowKeccakState rho r 2 2) true stackIn)
    (hBuf0 : (stackIn.drop 22528).take 504 = CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) 3)
    (hBuf1 : (stackIn.drop 23032).take 504 = CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) 3)
    (hBuf2 : (stackIn.drop 23536).take 504 = CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) 3)
    (hZero : (stackIn.drop 5808).take 1632 = List.replicate 1632 0#8)
    (hCont : ∀ stackOut (s0 s1 s2 : Nat) (hws0 hws1 hws2 : List (BitVec 16)),
      RowConstsStack (ab 0) rho stackOut →
      LiveSpillsStack (rowKeccakState rho r 0 2) (rowKeccakState rho r 1 2)
        (rowKeccakState rho r 2 2) true stackOut →
      RejSlotRawInv (CryptoGames.MLKEM.parseRej12Candidates
        (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) 3)) s0 hws0 →
      RejSlotRawInv (CryptoGames.MLKEM.parseRej12Candidates
        (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) 3)) s1 hws1 →
      RejSlotRawInv (CryptoGames.MLKEM.parseRej12Candidates
        (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) 3)) s2 hws2 →
      (stackOut.drop 5808).take 544 = packHalfwordsLE hws0 →
      (stackOut.drop 6352).take 544 = packHalfwordsLE hws1 →
      (stackOut.drop 6896).take 544 = packHalfwordsLE hws2 →
      (stackOut.drop 19296).take 8 = leBytes64 (BitVec.ofNat 64 s0) →
      (stackOut.drop 19304).take 8 = leBytes64 (BitVec.ofNat 64 s1) →
      (stackOut.drop 19312).take 8 = leBytes64 (BitVec.ofNat 64 s2) →
      (∀ i, 13008 ≤ i → i < 18128 → stackOut[i]? = stackIn[i]?) →
      (∀ i < 25792, ¬ sampleWritten i → stackOut[i]? = stackIn[i]?) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        164 (b164InArgs (ab 0) (symAddr 20) zetasPtr r
          (rowKeccakState rho r 0 2) (rowKeccakState rho r 1 2) (rowKeccakState rho r 2 2))
        rs [.init (ab 0) .full stackOut, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      126 (b126InArgs (ab 0) (symAddr 20) zetasPtr r 0
        (rowKeccakState rho r 0 2) (rowKeccakState rho r 1 2) (rowKeccakState rho r 2 2))
      rs [.init (ab 0) .full stackIn, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  have hZeroCol : ∀ c < 3, (stackIn.drop (5808 + 544 * c)).take 544 = packHalfwordsLE (List.replicate 272 0#16) := by
    intro c hc; rw [packHalfwordsLE_replicate_zero]
    have h := MlKemV5SymEngine.slice_of_slice (bs := stackIn) (o1 := 5808) (l1 := 1632) (o2 := 544 * c) (l2 := 544) (by omega)
    rw [← h, hZero, List.drop_replicate, List.take_replicate, show 2 * 272 = 544 by decide, Nat.min_eq_left (by omega)]
  have hL0 : (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) 3).length = 504 := by
    rw [shake128FirstBlocks_length]
  have hL1 : (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) 3).length = 504 := by
    rw [shake128FirstBlocks_length]
  have hL2 : (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) 3).length = 504 := by
    rw [shake128FirstBlocks_length]
  refine step_rejCol_init (col := 0) hr (by decide) hAbAlign hRC.len hL0 (by simpa using hBuf0)
    (by simpa using hZ0) (by simpa using hZeroCol 0 (by decide)) ?_
  intro s1 hLS1 hP1; dsimp only; intro hSl0 hC0
  simp only [show ((0 : Nat) = 2) = False by decide, ↓reduceIte, show (0 : Nat) + 1 = 1 by decide]
  refine step_rejCol_init (col := 1) hr (by decide) hAbAlign hLS1 hL1
    (by rw [list_slice_eq_of_getElem? (fun j h1 h2 => hP1 j (by omega) (by omega))]; exact hBuf1)
    (by rw [list_slice_eq_of_getElem? (fun j h1 h2 => hP1 j (by omega) (by omega))]; exact hZ1)
    (by rw [list_slice_eq_of_getElem? (fun j h1 h2 => hP1 j (by omega) (by omega))]; exact hZeroCol 1 (by decide)) ?_
  intro s2 hLS2 hP2; dsimp only; intro hSl1 hC1
  simp only [show ((1 : Nat) = 2) = False by decide, ↓reduceIte, show (1 : Nat) + 1 = 2 by decide]
  refine step_rejCol_init (col := 2) hr (by decide) hAbAlign hLS2 hL2
    (by rw [list_slice_eq_of_getElem? (fun j h1 h2 => (hP2 j (by omega) (by omega)).trans (hP1 j (by omega) (by omega)))]; exact hBuf2)
    (by rw [list_slice_eq_of_getElem? (fun j h1 h2 => (hP2 j (by omega) (by omega)).trans (hP1 j (by omega) (by omega)))]; exact hZ2)
    (by rw [list_slice_eq_of_getElem? (fun j h1 h2 => (hP2 j (by omega) (by omega)).trans (hP1 j (by omega) (by omega)))]; exact hZeroCol 2 (by decide)) ?_
  intro s3 hLS3 hP3; dsimp only; intro hSl2 hC2; simp only [↓reduceIte]
  have hPAll : ∀ i, ¬(5808 ≤ i ∧ i < 7440) → ¬(19296 ≤ i ∧ i < 19320) → s3[i]? = stackIn[i]? :=
    fun i h1 h2 => (hP3 i (by omega) (by omega)).trans ((hP2 i (by omega) (by omega)).trans (hP1 i (by omega) (by omega)))
  have hLSOut : LiveSpillsStack (rowKeccakState rho r 0 2) (rowKeccakState rho r 1 2)
      (rowKeccakState rho r 2 2) true s3 := by
    refine ⟨fun p hp => ?_, fun p hp => ?_, fun _ => ⟨fun p hp => ?_, fun p hp => ?_⟩⟩
    · have : p.1 + 16 ≤ 2400 := by revert p hp; decide
      rw [list_slice_eq_of_getElem? (fun j h1 h2 => hPAll j (by omega) (by omega))]; exact hLS.1 p hp
    · have : p.1 + 16 ≤ 2400 := by revert p hp; decide
      rw [list_slice_eq_of_getElem? (fun j h1 h2 => hPAll j (by omega) (by omega))]; exact hLS.2.1 p hp
    · have : p.1 + 16 ≤ 2400 := by revert p hp; decide
      rw [list_slice_eq_of_getElem? (fun j h1 h2 => hPAll j (by omega) (by omega))]; exact (hLS.2.2 rfl).1 p hp
    · have : p.1 + 16 ≤ 2400 := by revert p hp; decide
      rw [list_slice_eq_of_getElem? (fun j h1 h2 => hPAll j (by omega) (by omega))]; exact (hLS.2.2 rfl).2 p hp
  let res0 := rejChunksFoldPure (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) 3) 21 0 (List.replicate 272 0#16)
  let res1 := rejChunksFoldPure (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) 3) 21 0 (List.replicate 272 0#16)
  let res2 := rejChunksFoldPure (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) 3) 21 0 (List.replicate 272 0#16)
  exact hCont s3 res0.1 res1.1 res2.1 res0.2 res1.2 res2.2
    (rowConstsStack_of_preserved hRC hLS3 (fun i hi => hPAll i (by omega) (by omega))) hLSOut
    (rej_init_raw_inv hL0) (rej_init_raw_inv hL1) (rej_init_raw_inv hL2)
    (by rw [list_slice_eq_of_getElem? (fun j h1 h2 => (hP3 j (by omega) (by omega)).trans (hP2 j (by omega) (by omega)))]; exact hSl0)
    (by rw [list_slice_eq_of_getElem? (fun j h1 h2 => hP3 j (by omega) (by omega))]; exact hSl1)
    hSl2
    (by rw [list_slice_eq_of_getElem? (fun j h1 h2 => (hP3 j (by omega) (by omega)).trans (hP2 j (by omega) (by omega)))]; exact hC0)
    (by rw [list_slice_eq_of_getElem? (fun j h1 h2 => hP3 j (by omega) (by omega))]; exact hC1)
    hC2
    (fun i h1 h2 => hPAll i (by omega) (by omega))
    (fun i _ hNot => hPAll i (fun h => hNot (by unfold sampleWritten; omega)) (fun h => hNot (by unfold sampleWritten; omega)))


private def takeUntilSelect : List Op → List Op × List Op
  | [] => ([], [])
  | op :: rest =>
      match op with
      | .pure (.select (.int .w64)) _ => ([op], rest)
      | _ => let p := takeUntilSelect rest; (op :: p.1, p.2)

private theorem takeUntilSelect_append : ∀ ops, (takeUntilSelect ops).1 ++ (takeUntilSelect ops).2 = ops
  | [] => rfl
  | op :: rest => by
      cases op with
      | pure p args =>
          cases p with
          | select ty =>
              cases ty with
              | int w => cases w <;> simp [takeUntilSelect, takeUntilSelect_append rest]
              | _ => simp [takeUntilSelect, takeUntilSelect_append rest]
          | _ => simp [takeUntilSelect, takeUntilSelect_append rest]
      | _ => simp [takeUntilSelect, takeUntilSelect_append rest]

private theorem stepExtOpsFast_append {ecfg : ExtCfg}
    {symMap : SymId → Int → Option ExtVal} {allMap : AllocaId → Int → Option ExtVal}
    {ops1 ops2 : List Op} {senv senv1 senv1' senv2 : List ExtVal} {ebufs ebufs1 ebufs2 : List ExtBuf}
    (h1 : stepExtOpsFast ecfg symMap allMap ops1 senv ebufs = some (senv1, ebufs1))
    (hEq : senv1 = senv1')
    (h2 : stepExtOpsFast ecfg symMap allMap ops2 senv1' ebufs1 = some (senv2, ebufs2)) :
    stepExtOpsFast ecfg symMap allMap (ops1 ++ ops2) senv ebufs = some (senv2, ebufs2) := by
  induction ops1 generalizing senv ebufs with
  | nil => cases h1; subst hEq; exact h2
  | cons op rest ih =>
      simp only [List.cons_append, stepExtOpsFast] at h1 ⊢
      cases hOp : MlKemV5SymEngine.stepExtOp ecfg symMap allMap op senv ebufs with
      | none => simp [hOp] at h1
      | some p =>
          rcases p with ⟨sm, ebm⟩
          simp only [hOp] at h1 ⊢
          cases op <;> simp only [MlKemV5SymEngine.strictExtBufs_eq, MlKemV5SymEngine.strictExtHead_eq] at h1 ⊢ <;>
            exact ih h1

private theorem stepExtCondBr_clamp3 {ecfg : ExtCfg}
    {symMap : SymId → Int → Option ExtVal} {allMap : AllocaId → Int → Option ExtVal}
    {blk : V4Block} {senv t1 t2 t3 s4 : List ExtVal} {v1 v1' v2 v2' v3 v3' : ExtVal}
    {eb0 eb1 eb2 eb3 eb4 : List ExtBuf}
    {cv : VarId} {tb eb : BlockId} {tav fav : List VarId}
    (hTerm : blk.term = .condBr cv tb tav eb fav)
    (h1 : stepExtOpsFast ecfg symMap allMap (takeUntilSelect blk.ops).1 senv eb0 = some (v1 :: t1, eb1))
    (hEq1 : v1 = v1')
    (h2 : stepExtOpsFast ecfg symMap allMap (takeUntilSelect (takeUntilSelect blk.ops).2).1 (v1' :: t1) eb1 = some (v2 :: t2, eb2))
    (hEq2 : v2 = v2')
    (h3 : stepExtOpsFast ecfg symMap allMap
      (takeUntilSelect (takeUntilSelect (takeUntilSelect blk.ops).2).2).1 (v2' :: t2) eb2 = some (v3 :: t3, eb3))
    (hEq3 : v3 = v3')
    (h4 : stepExtOpsFast ecfg symMap allMap
      (takeUntilSelect (takeUntilSelect (takeUntilSelect blk.ops).2).2).2 (v3' :: t3) eb3 = some (s4, eb4)) :
    stepExtCondBr ecfg symMap allMap blk senv.reverse eb0 =
      some (MlKemV5SymEngine.extEnvGet s4 cv, tb, tav.map (MlKemV5SymEngine.extEnvGet s4),
            eb, fav.map (MlKemV5SymEngine.extEnvGet s4), eb4) := by
  have hOps : (takeUntilSelect blk.ops).1 ++
      ((takeUntilSelect (takeUntilSelect blk.ops).2).1 ++
       ((takeUntilSelect (takeUntilSelect (takeUntilSelect blk.ops).2).2).1 ++
        (takeUntilSelect (takeUntilSelect (takeUntilSelect blk.ops).2).2).2)) = blk.ops := by
    rw [takeUntilSelect_append, takeUntilSelect_append, takeUntilSelect_append]
  have hAll := stepExtOpsFast_append h1 (congrArg (· :: t1) hEq1)
    (stepExtOpsFast_append h2 (congrArg (· :: t2) hEq2) (stepExtOpsFast_append h3 (congrArg (· :: t3) hEq3) h4))
  rw [hOps] at hAll
  simp only [stepExtCondBr, hTerm, List.reverse_reverse, hAll,
    MlKemV5SymEngine.strictExtVal_eq, MlKemV5SymEngine.strictExtValList_eq, MlKemV5SymEngine.strictExtBufs_eq]

private theorem clampSelect_eq {s : Nat} (hs : s ≤ 512) :
    evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.select (.int .w64))
      [evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 .boolAnd
        [evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 .boolNot
          [evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.cmp .eq .w64)
            [evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.bin .sub .w64)
              [.int .w64 (BitVec.ofNat 64 s), evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.const .w64 255#64) []],
             evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.const .w64 0#64) []]],
         evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.cmp .uge .w64)
          [.int .w64 (BitVec.ofNat 64 s), evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.const .w64 255#64) []]],
       evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.const .w64 256#64) [],
       .int .w64 (BitVec.ofNat 64 s)] =
    .int .w64 (BitVec.ofNat 64 (clampSampled s)) ∧
    evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.select (.int .w64))
      [evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 .boolAnd
        [evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.cmp .uge .w64)
          [.int .w64 (BitVec.ofNat 64 s), evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.const .w64 255#64) []],
         evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 .boolNot
          [evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.cmp .eq .w64)
            [evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.bin .sub .w64)
              [.int .w64 (BitVec.ofNat 64 s), evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.const .w64 255#64) []],
             evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.const .w64 0#64) []]]],
       evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.const .w64 256#64) [],
       .int .w64 (BitVec.ofNat 64 s)] =
    .int .w64 (BitVec.ofNat 64 (clampSampled s)) := by
  have hToNat : (BitVec.ofNat 64 s).toNat = s := by simp; omega
  have hUge : (255#64).ule (BitVec.ofNat 64 s) = decide (255 ≤ (BitVec.ofNat 64 s).toNat) := by simp [BitVec.ule]
  have h1 := bv64_uge255_and_ne255_iff (w := BitVec.ofNat 64 s) (by omega)
  have h2 := bv64_select_clamp (w := BitVec.ofNat 64 s) (by omega)
  constructor
  · simp only [evalCorePureOp, evalBinOp, evalCmpPred, Val.asInt, Val.asBool, argAt, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, dite_true, hUge]
    rw [Bool.and_comm, h1]
    cases hc : decide (256 ≤ (BitVec.ofNat 64 s).toNat) <;>
      simp only [hc, ↓reduceIte, Bool.false_eq_true, Val.ty] at h2 ⊢ <;>
      rw [h2, hToNat]
  · simp only [evalCorePureOp, evalBinOp, evalCmpPred, Val.asInt, Val.asBool, argAt, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, dite_true, hUge]
    rw [h1]
    cases hc : decide (256 ≤ (BitVec.ofNat 64 s).toNat) <;>
      simp only [hc, ↓reduceIte, Bool.false_eq_true, Val.ty] at h2 ⊢ <;>
      rw [h2, hToNat]

private theorem clampCond_lt256_eq {s : Nat} (hs : s ≤ 512) :
    (!decide (256 ≤ (BitVec.ofNat 64 s).toNat)) = decide (s < 256) := by
  have hToNat : (BitVec.ofNat 64 s).toNat = s := by simp; omega
  rw [hToNat]; by_cases h : 256 ≤ s <;> simp [h, show (s < 256 ↔ ¬(256 ≤ s)) by omega]

private def rangesIn19296 (rs : List (Nat × Nat)) : Bool :=
  rs.all (fun p => Nat.ble 19296 p.1 && Nat.ble (p.1 + p.2) 19320)

private theorem allDisjoint_of_rangesIn19296 {rs : List (Nat × Nat)}
    (h : rangesIn19296 rs = true) {i : Nat} (hOut : ¬(19296 ≤ i ∧ i < 19320)) :
    allDisjoint rs i 1 = true := by
  simp only [allDisjoint, List.all_eq_true]
  intro p hp
  have hP := List.all_eq_true.mp h p hp
  simp only [disjointRange, Bool.or_eq_true, Nat.ble_eq, Bool.and_eq_true] at hP ⊢
  omega

private theorem step_clamp_init_abstract
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    {zetasPtr : BitVec 64} {stA0 stA1 stB : KeccakState} {stackIn : List (BitVec 8)} {r s0 s1 s2 : Nat}
    (hAbAlign : (ab 0).toNat % 16 = 0)
    (hStackLen : stackIn.length = 25792)
    (hLS : LiveSpillsStack stA0 stA1 stB true stackIn)
    (hs0Le : s0 ≤ 512) (hs1Le : s1 ≤ 512) (hs2Le : s2 ≤ 512)
    (hCnt0 : (stackIn.drop 19296).take 8 = leBytes64 (BitVec.ofNat 64 s0))
    (hCnt1 : (stackIn.drop 19304).take 8 = leBytes64 (BitVec.ofNat 64 s1))
    (hCnt2 : (stackIn.drop 19312).take 8 = leBytes64 (BitVec.ofNat 64 s2))
    {blk164 blk165 blk166 blk167 blk168 : V4Block}
    (hB164 : mlkemV5Decaps768_l1.blocks[164]? = some blk164)
    (hB165 : mlkemV5Decaps768_l1.blocks[165]? = some blk165)
    (hB166 : mlkemV5Decaps768_l1.blocks[166]? = some blk166)
    (hB167 : mlkemV5Decaps768_l1.blocks[167]? = some blk167)
    (hB168 : mlkemV5Decaps768_l1.blocks[168]? = some blk168)
    {cv164 cv165 cv168 : ExtVal}
    {tav164 fav164 tav165 fav165 av166 av167 tav168 fav168 : List ExtVal}
    {eb164 : ExtBuf}
    (hSt164 : stepExtCondBr {} (symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none))
      (allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none)) blk164
      (b164ExtArgs zetasPtr r stA0 stA1 stB)
      [{ base := ab 0, len := 25792, dq := .full, constBytes := some stackIn, readConst := false,
         slots := [(19296, .w64, .val (.int .w64 (BitVec.ofNat 64 s0))),
                   (19304, .w64, .val (.int .w64 (BitVec.ofNat 64 s1))),
                   (19312, .w64, .val (.int .w64 (BitVec.ofNat 64 s2)))] ++
                  (b164ExtraASpills.map fun p => (p.1, .w128, .val (.v128 (dualLane stA0 stA1 p.2)))) ++
                  (b164ExtraBSpills.map fun p => (p.1, .w128, .val (.v128 (dualLane stB stB p.2)))) }] =
      some (cv164, 167, tav164, 165, fav164, [eb164]))
    (hSt167 : stepExtBr {} (symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none))
      (allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none)) blk167 tav164 [eb164] = some (169, av167, [eb164]))
    (hSt165 : stepExtCondBr {} (symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none))
      (allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none)) blk165 fav164 [eb164] =
      some (cv165, 168, tav165, 166, fav165, [eb164]))
    (hSt166 : stepExtBr {} (symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none))
      (allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none)) blk166 fav165 [eb164] = some (169, av166, [eb164]))
    (hSt168 : stepExtCondBr {} (symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none))
      (allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none)) blk168 tav165 [eb164] =
      some (cv168, 86, tav168, 169, fav168, [eb164]))
    (hEx : extEnvAllExact tav164 = true ∧ extEnvAllExact fav164 = true ∧
      extEnvAllExact av167 = true ∧ extEnvAllExact tav165 = true ∧ extEnvAllExact fav165 = true ∧
      extEnvAllExact av166 = true ∧ extEnvAllExact tav168 = true ∧ extEnvAllExact fav168 = true ∧
      MlKemV5SymEngine.extValIsExact cv164 = true ∧ MlKemV5SymEngine.extValIsExact cv165 = true ∧
      MlKemV5SymEngine.extValIsExact cv168 = true)
    (hArgs : av167 = b169ExtArgs zetasPtr r stA0 stA1 stB ∧
      av166 = b169ExtArgs zetasPtr r stA0 stA1 stB ∧
      fav168 = b169ExtArgs zetasPtr r stA0 stA1 stB ∧
      tav168 = b86ExtArgs zetasPtr r)
    (hConds :
      (s2 ≤ 512 → cv164.eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64) = .bool (decide (s2 < 256))) ∧
      (s1 ≤ 512 → cv165.eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64) = .bool (decide (256 ≤ s1))) ∧
      (s0 ≤ 512 → cv168.eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64) = .bool (decide (256 ≤ s0))))
    (hEb164 : eb164.base = ab 0 ∧ eb164.dq = .full ∧ eb164.len = 25792 ∧
      eb164.constBytes = some stackIn ∧ rangesIn19296 eb164.clobbered = true ∧
      lookupSlot 19296 .w64 eb164.slots = some (.val (.int .w64 (BitVec.ofNat 64 (clampSampled s0)))) ∧
      lookupSlot 19304 .w64 eb164.slots = some (.val (.int .w64 (BitVec.ofNat 64 (clampSampled s1)))) ∧
      lookupSlot 19312 .w64 eb164.slots = some (.val (.int .w64 (BitVec.ofNat 64 (clampSampled s2)))))
    (hContDone : ∀ stackOut,
      stackOut.length = 25792 →
      (∀ i, ¬(19296 ≤ i ∧ i < 19320) → stackOut[i]? = stackIn[i]?) →
      256 ≤ s0 → 256 ≤ s1 → 256 ≤ s2 →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        86 (b86InArgs (ab 0) (symAddr 20) zetasPtr r)
        rs [.init (ab 0) .full stackOut, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem)
    (hContMore : ∀ stackOut,
      stackOut.length = 25792 →
      (∀ i, ¬(19296 ≤ i ∧ i < 19320) → stackOut[i]? = stackIn[i]?) →
      (s0 < 256 ∨ s1 < 256 ∨ s2 < 256) →
      (stackOut.drop 19296).take 8 = leBytes64 (BitVec.ofNat 64 (clampSampled s0)) →
      (stackOut.drop 19304).take 8 = leBytes64 (BitVec.ofNat 64 (clampSampled s1)) →
      (stackOut.drop 19312).take 8 = leBytes64 (BitVec.ofNat 64 (clampSampled s2)) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        169 (b169InArgs (ab 0) (symAddr 20) zetasPtr r stA0 stA1 stB)
        rs [.init (ab 0) .full stackOut, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      164 (b164InArgs (ab 0) (symAddr 20) zetasPtr r stA0 stA1 stB)
      rs [.init (ab 0) .full stackIn, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64
  have hSym : ∀ s a ev, (symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none)) s a = some ev →
      ev.Matches bases (.int .w64 (symAddr s + BitVec.ofInt 64 a)) :=
    symMapOfBase_sound (fun s ev h => by split at h <;> cases h; simp [ExtVal.Matches, bases])
  have hAll : ∀ sl o ev, (allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none)) sl o = some ev →
      ev.Matches bases (.int .w64 (ab sl + BitVec.ofInt 64 o)) :=
    allocaMapOfBase_sound (fun sl ev h => by cases sl with | zero => cases h; simp [ExtVal.Matches, bases] | succ _ => cases h)
  have hB164Eq : b164InArgs (ab 0) (symAddr 20) zetasPtr r stA0 stA1 stB =
      (b164ExtArgs zetasPtr r stA0 stA1 stB).map (ExtVal.eval bases) := by
    rfl
  have hB169Eq : b169InArgs (ab 0) (symAddr 20) zetasPtr r stA0 stA1 stB =
      (b169ExtArgs zetasPtr r stA0 stA1 stB).map (ExtVal.eval bases) := rfl
  have hB86Eq : b86InArgs (ab 0) (symAddr 20) zetasPtr r = (b86ExtArgs zetasPtr r).map (ExtVal.eval bases) := by
    simp [b86InArgs, b86ExtArgs, ExtVal.eval, bases]
  have hInEx : extEnvAllExact (b164ExtArgs zetasPtr r stA0 stA1 stB) = true := by
    simp [b164ExtArgs, extEnvAllExact, MlKemV5SymEngine.extValIsExact]
  have hEb0 : ExtBuf.Matches bases
      { base := ab 0, len := 25792, dq := .full, constBytes := some stackIn, readConst := false,
        slots := [(19296, .w64, .val (.int .w64 (BitVec.ofNat 64 s0))),
                  (19304, .w64, .val (.int .w64 (BitVec.ofNat 64 s1))),
                  (19312, .w64, .val (.int .w64 (BitVec.ofNat 64 s2)))] ++
                 (b164ExtraASpills.map fun p => (p.1, .w128, .val (.v128 (dualLane stA0 stA1 p.2)))) ++
                 (b164ExtraBSpills.map fun p => (p.1, .w128, .val (.v128 (dualLane stB stB p.2)))) }
      (.init (ab 0) .full stackIn) := by
    refine ⟨stackIn, rfl, hStackLen, (show 25792 ≤ 2 ^ 64 by decide),
      (fun _ _ _ h _ => by cases h; rfl), (fun _ _ h _ _ => by cases h), ?_⟩
    intro off w ev hMem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, List.mem_map] at hMem
    rcases hMem with ((⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) | ⟨p, hp, rfl, rfl, rfl⟩) | ⟨p, hp, rfl, rfl, rfl⟩
    · refine ⟨show 19296 + 8 ≤ 25792 by decide, ?_⟩; rw [hCnt0]
      change Val.decodeLE .w64 (Val.encodeLE .w64 (.int .w64 _)) = _; exact Val.decodeLE_encodeLE .w64 rfl
    · refine ⟨show 19304 + 8 ≤ 25792 by decide, ?_⟩; rw [hCnt1]
      change Val.decodeLE .w64 (Val.encodeLE .w64 (.int .w64 _)) = _; exact Val.decodeLE_encodeLE .w64 rfl
    · refine ⟨show 19312 + 8 ≤ 25792 by decide, ?_⟩; rw [hCnt2]
      change Val.decodeLE .w64 (Val.encodeLE .w64 (.int .w64 _)) = _; exact Val.decodeLE_encodeLE .w64 rfl
    · have hFit : p.1 + 16 ≤ 25792 := by revert p hp; decide
      refine ⟨hFit, ?_⟩; rw [(hLS.2.2 rfl).1 p hp]
      change Val.decodeLE .w128 (Val.encodeLE .w128 (.v128 _)) = _; exact Val.decodeLE_encodeLE .w128 rfl
    · have hFit : p.1 + 16 ≤ 25792 := by revert p hp; decide
      refine ⟨hFit, ?_⟩; rw [(hLS.2.2 rfl).2 p hp]
      change Val.decodeLE .w128 (Val.encodeLE .w128 (.v128 _)) = _; exact Val.decodeLE_encodeLE .w128 rfl
  rcases hEx with ⟨hExT164, hExF164, hEx167, hExT165, hExF165, hEx166, hExT168, hExF168, hExCv164, hExCv165, hExCv168⟩
  rcases hArgs with ⟨hAv167, hAv166, hFav168, hTav168⟩
  rcases hConds with ⟨hC164, hC165, hC168⟩
  rcases hEb164 with ⟨h164B, h164Dq, h164L, h164Cb, h164Cl, hSl0, hSl1, hSl2⟩
  let rcCell : BufCell := .init (symAddr 20) .discarded keccakRcAtom.bytes
  let Stop1 : StepOutcome → BufMem → Prop := fun out m1 =>
    ∃ stackOut, m1 = [.init (ab 0) .full stackOut] ∧ stackOut.length = 25792 ∧
      (∀ i, ¬(19296 ≤ i ∧ i < 19320) → stackOut[i]? = stackIn[i]?) ∧
      ((out = .jump 86 (b86InArgs (ab 0) (symAddr 20) zetasPtr r) rs ∧ 256 ≤ s0 ∧ 256 ≤ s1 ∧ 256 ≤ s2) ∨
       (out = .jump 169 (b169InArgs (ab 0) (symAddr 20) zetasPtr r stA0 stA1 stB) rs ∧
        (s0 < 256 ∨ s1 < 256 ∨ s2 < 256) ∧
        (stackOut.drop 19296).take 8 = leBytes64 (BitVec.ofNat 64 (clampSampled s0)) ∧
        (stackOut.drop 19304).take 8 = leBytes64 (BitVec.ofNat 64 (clampSampled s1)) ∧
        (stackOut.drop 19312).take 8 = leBytes64 (BitVec.ofNat 64 (clampSampled s2))))
  have hFinishMore : ∀ (m : BufMem), (s0 < 256 ∨ s1 < 256 ∨ s2 < 256) → ExtBufsMatch bases [eb164] m →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop1 169
        (b169InArgs (ab 0) (symAddr 20) zetasPtr r stA0 stA1 stB) rs m arm64BufRawSem := by
    intro m hLt hM
    rcases extBufsMatch_cons_elim hM with ⟨cOut, rOut, rfl, hMc, hMr⟩
    have := extBufsMatch_nil_elim hMr; subst this
    have hMcCopy := hMc
    rcases hMc with ⟨stackOut, hEq, hOL, _, _, _, _⟩
    rw [h164B, h164Dq] at hEq; subst hEq; rw [h164L] at hOL
    exact .done _ _ _ _ ⟨stackOut, rfl, hOL,
      fun i hO => extBuf_pres_of_disj hMcCopy h164Cb (by rw [h164L]; exact hStackLen) (fun _ => allDisjoint_of_rangesIn19296 h164Cl hO),
      Or.inr ⟨rfl, hLt, (hMcCopy.get_slot64 hSl0).2, (hMcCopy.get_slot64 hSl1).2, (hMcCopy.get_slot64 hSl2).2⟩⟩
  rw [hB164Eq]
  refine bufReaches_trans (bufReaches_append_right [rcCell] (m := [.init (ab 0) .full stackIn]) (Stop := Stop1) ?_) ?_
  · refine bufReaches_condBr_of_stepExtOpsFast (bases := bases) (cond := decide (s2 < 256)) hB164
      (fun _ => hAbAlign) (fun i eb h => by match i with | 0 => cases h; rfl | _ + 1 => simp at h)
      hSym hAll hInEx hExT164 hExF164 hSt164 hExCv164 (hC164 hs2Le) (extBufsMatch_cons hEb0 (extBufsMatch_nil _)) ?_
    intro m164 hM164
    by_cases hs2 : s2 < 256
    · simp only [hs2, decide_true, ↓reduceIte]
      refine bufReaches_br_of_stepExtOpsFast (bases := bases) hB167 (fun _ => hAbAlign)
        (fun i eb h => by match i with | 0 => cases h; exact h164B | _ + 1 => simp at h)
        hSym hAll hExT164 hEx167 hSt167 hM164 ?_
      intro m167 hM167; rw [hAv167, ← hB169Eq]; exact hFinishMore m167 (Or.inr (Or.inr hs2)) hM167
    · simp only [hs2, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine bufReaches_condBr_of_stepExtOpsFast (bases := bases) (cond := decide (256 ≤ s1)) hB165
        (fun _ => hAbAlign) (fun i eb h => by match i with | 0 => cases h; exact h164B | _ + 1 => simp at h)
        hSym hAll hExF164 hExT165 hExF165 hSt165 hExCv165 (hC165 hs1Le) hM164 ?_
      intro m165 hM165
      by_cases hs1 : 256 ≤ s1
      · simp only [hs1, decide_true, ↓reduceIte]
        refine bufReaches_condBr_of_stepExtOpsFast (bases := bases) (cond := decide (256 ≤ s0)) hB168
          (fun _ => hAbAlign) (fun i eb h => by match i with | 0 => cases h; exact h164B | _ + 1 => simp at h)
          hSym hAll hExT165 hExT168 hExF168 hSt168 hExCv168 (hC168 hs0Le) hM165 ?_
        intro m168 hM168
        by_cases hs0 : 256 ≤ s0
        · simp only [hs0, decide_true, ↓reduceIte]; rw [hTav168, ← hB86Eq]
          rcases extBufsMatch_cons_elim hM168 with ⟨cOut, rOut, rfl, hMc, hMr⟩
          have := extBufsMatch_nil_elim hMr; subst this
          have hMcCopy := hMc
          rcases hMc with ⟨stackOut, hEq, hOL, _, _, _, _⟩
          rw [h164B, h164Dq] at hEq; subst hEq; rw [h164L] at hOL
          exact .done _ _ _ _ ⟨stackOut, rfl, hOL,
            fun i hO => extBuf_pres_of_disj hMcCopy h164Cb (by rw [h164L]; exact hStackLen) (fun _ => allDisjoint_of_rangesIn19296 h164Cl hO),
            Or.inl ⟨rfl, hs0, hs1, by omega⟩⟩
        · simp only [hs0, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [hFav168, ← hB169Eq]
          exact hFinishMore m168 (Or.inl (by omega)) hM168
      · simp only [hs1, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine bufReaches_br_of_stepExtOpsFast (bases := bases) hB166 (fun _ => hAbAlign)
          (fun i eb h => by match i with | 0 => cases h; exact h164B | _ + 1 => simp at h)
          hSym hAll hExF165 hEx166 hSt166 hM165 ?_
        intro m166 hM166; rw [hAv166, ← hB169Eq]; exact hFinishMore m166 (Or.inr (Or.inl (by omega))) hM166
  · intro out m' ⟨m1, hM', stackOut, hM1, hOL, hOP, hBranch⟩
    subst hM' hM1
    rcases hBranch with ⟨rfl, hs0, hs1, hs2⟩ | ⟨rfl, hLt, hC0, hC1, hC2⟩
    · exact hContDone stackOut hOL hOP hs0 hs1 hs2
    · exact hContMore stackOut hOL hOP hLt hC0 hC1 hC2

private theorem step_clamp_init
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    {zetasPtr : BitVec 64} {rho stackIn : List (BitVec 8)} {r : Nat}
    {s0 s1 s2 : Nat} {hws0 hws1 hws2 : List (BitVec 16)}
    (_hr : r < 3)
    (hAbAlign : (ab 0).toNat % 16 = 0)
    (hRC : RowConstsStack (ab 0) rho stackIn)
    (hLS : LiveSpillsStack (rowKeccakState rho r 0 2) (rowKeccakState rho r 1 2)
      (rowKeccakState rho r 2 2) true stackIn)
    (hInv0 : RejSlotRawInv (CryptoGames.MLKEM.parseRej12Candidates
      (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) 3)) s0 hws0)
    (hInv1 : RejSlotRawInv (CryptoGames.MLKEM.parseRej12Candidates
      (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) 3)) s1 hws1)
    (hInv2 : RejSlotRawInv (CryptoGames.MLKEM.parseRej12Candidates
      (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) 3)) s2 hws2)
    (hCnt0 : (stackIn.drop 19296).take 8 = leBytes64 (BitVec.ofNat 64 s0))
    (hCnt1 : (stackIn.drop 19304).take 8 = leBytes64 (BitVec.ofNat 64 s1))
    (hCnt2 : (stackIn.drop 19312).take 8 = leBytes64 (BitVec.ofNat 64 s2))
    (hContDone : ∀ stackOut,
      stackOut.length = 25792 →
      (∀ i, ¬(19296 ≤ i ∧ i < 19320) → stackOut[i]? = stackIn[i]?) →
      RejSlotClampedInv (CryptoGames.MLKEM.parseRej12Candidates
        (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) 3)) 256 hws0 →
      RejSlotClampedInv (CryptoGames.MLKEM.parseRej12Candidates
        (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) 3)) 256 hws1 →
      RejSlotClampedInv (CryptoGames.MLKEM.parseRej12Candidates
        (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) 3)) 256 hws2 →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        86 (b86InArgs (ab 0) (symAddr 20) zetasPtr r)
        rs [.init (ab 0) .full stackOut, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem)
    (hContMore : ∀ stackOut,
      stackOut.length = 25792 →
      (∀ i, ¬(19296 ≤ i ∧ i < 19320) → stackOut[i]? = stackIn[i]?) →
      (clampSampled s0 < 256 ∨ clampSampled s1 < 256 ∨ clampSampled s2 < 256) →
      RejSlotClampedInv (CryptoGames.MLKEM.parseRej12Candidates
        (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) 3)) (clampSampled s0) hws0 →
      RejSlotClampedInv (CryptoGames.MLKEM.parseRej12Candidates
        (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) 3)) (clampSampled s1) hws1 →
      RejSlotClampedInv (CryptoGames.MLKEM.parseRej12Candidates
        (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) 3)) (clampSampled s2) hws2 →
      (stackOut.drop 19296).take 8 = leBytes64 (BitVec.ofNat 64 (clampSampled s0)) →
      (stackOut.drop 19304).take 8 = leBytes64 (BitVec.ofNat 64 (clampSampled s1)) →
      (stackOut.drop 19312).take 8 = leBytes64 (BitVec.ofNat 64 (clampSampled s2)) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        169 (b169InArgs (ab 0) (symAddr 20) zetasPtr r
          (rowKeccakState rho r 0 2) (rowKeccakState rho r 1 2) (rowKeccakState rho r 2 2))
        rs [.init (ab 0) .full stackOut, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      164 (b164InArgs (ab 0) (symAddr 20) zetasPtr r
        (rowKeccakState rho r 0 2) (rowKeccakState rho r 1 2) (rowKeccakState rho r 2 2))
      rs [.init (ab 0) .full stackIn, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  have hCl0 := hInv0.clamp; have hCl1 := hInv1.clamp; have hCl2 := hInv2.clamp
  have hs0Le : s0 ≤ 512 := by rcases hInv0.2.1 with ⟨h1, _⟩ | ⟨_, h2, _⟩ <;> omega
  have hs1Le : s1 ≤ 512 := by rcases hInv1.2.1 with ⟨h1, _⟩ | ⟨_, h2, _⟩ <;> omega
  have hs2Le : s2 ≤ 512 := by rcases hInv2.2.1 with ⟨h1, _⟩ | ⟨_, h2, _⟩ <;> omega
  have hSt164 := stepExtCondBr_clamp3 (ecfg := {})
    (symMap := symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none))
    (allMap := allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none))
    (blk := mlkemV5Decaps768_l1.blocks[164]?.get (by decide))
    (senv := (b164ExtArgs zetasPtr r (rowKeccakState rho r 0 2) (rowKeccakState rho r 1 2) (rowKeccakState rho r 2 2)).reverse)
    (eb0 := [{ base := ab 0, len := 25792, dq := .full, constBytes := some stackIn, readConst := false,
               slots := [(19296, .w64, .val (.int .w64 (BitVec.ofNat 64 s0))),
                         (19304, .w64, .val (.int .w64 (BitVec.ofNat 64 s1))),
                         (19312, .w64, .val (.int .w64 (BitVec.ofNat 64 s2)))] ++
                        (b164ExtraASpills.map fun p => (p.1, .w128, .val (.v128 (dualLane (rowKeccakState rho r 0 2) (rowKeccakState rho r 1 2) p.2)))) ++
                        (b164ExtraBSpills.map fun p => (p.1, .w128, .val (.v128 (dualLane (rowKeccakState rho r 2 2) (rowKeccakState rho r 2 2) p.2)))) }])
    rfl rfl (congrArg ExtVal.val (clampSelect_eq hs0Le).2)
    rfl (congrArg ExtVal.val (clampSelect_eq hs1Le).2)
    rfl (congrArg ExtVal.val (clampSelect_eq hs2Le).2)
    rfl
  rw [List.reverse_reverse] at hSt164
  refine step_clamp_init_abstract hAbAlign hRC.len hLS hs0Le hs1Le hs2Le hCnt0 hCnt1 hCnt2
    rfl rfl rfl rfl rfl hSt164 rfl rfl rfl rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl⟩
    ⟨?_, ?_, ?_⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (fun stackOut hOL hOP hs0 hs1 hs2 => by
      have hEq0 : clampSampled s0 = 256 := by unfold clampSampled; split <;> omega
      have hEq1 : clampSampled s1 = 256 := by unfold clampSampled; split <;> omega
      have hEq2 : clampSampled s2 = 256 := by unfold clampSampled; split <;> omega
      rw [hEq0] at hCl0; rw [hEq1] at hCl1; rw [hEq2] at hCl2
      exact hContDone stackOut hOL hOP hCl0 hCl1 hCl2)
    (fun stackOut hOL hOP hLt hC0 hC1 hC2 => by
      have hLtCl : clampSampled s0 < 256 ∨ clampSampled s1 < 256 ∨ clampSampled s2 < 256 := by
        unfold clampSampled; rcases hLt with h | h | h
        · left; split <;> omega
        · right; left; split <;> omega
        · right; right; split <;> omega
      exact hContMore stackOut hOL hOP hLtCl hCl0 hCl1 hCl2 hC0 hC1 hC2)
  · intro hs2
    simp only [ExtVal.eval, MlKemV5SymEngine.extEnvGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, evalCorePureOp, evalCmpPred, Val.asInt, Val.asBool, dite_true, BitVec.ule]
    rw [show (256#64).toNat = 256 from rfl, clampCond_lt256_eq hs2]
  · intro hs1
    simp only [ExtVal.eval, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, evalCorePureOp, evalCmpPred, Val.asInt, dite_true, BitVec.ule]
    have hToNat : (BitVec.ofNat 64 s1).toNat = s1 := by simp; omega
    rw [show (256#64).toNat = 256 from rfl, hToNat]
  · intro hs0
    have hToNat : (BitVec.ofNat 64 s0).toNat = s0 := by simp; omega
    simp only [ExtVal.eval, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, evalCorePureOp, evalBinOp, evalCmpPred, Val.asInt, Val.asBool, dite_true, BitVec.ule]
    have h1 := bv64_uge255_and_ne255_iff (w := BitVec.ofNat 64 s0) (by omega)
    rw [show (255#64).toNat = 255 from rfl, h1, hToNat]


/-- The 5 `B` spill slots written by `b176..b180` (subset of `b169BSpills`). -/
private def b180BSpills : List (Nat × Nat) :=
  [(1584, 15), (1600, 10), (2080, 19), (2128, 2), (2352, 3)]

/-- The remaining 12 `B` spill slots of `b169BSpills`, written by `b221`. -/
private def b221BSpills : List (Nat × Nat) :=
  [(1424, 21), (1440, 22), (1680, 16), (1696, 11), (1744, 13), (1856, 17),
   (1888, 6), (2064, 4), (2176, 8), (2192, 14), (2256, 24), (2272, 9)]

/-- The 19 `A` spill slots written by `b170..b174` and reloaded by `b221`. -/
private def b221ASpills : List (Nat × Nat) :=
  [(1248, 0), (1264, 10), (1280, 5), (1328, 11), (1344, 12), (1360, 13), (1408, 21),
   (1952, 1), (2016, 22), (2032, 7), (2048, 3), (2096, 8), (2112, 9), (2208, 18),
   (2224, 19), (2240, 14), (2304, 23), (2320, 24), (2368, 4)]

private def RefillMidSpillsStack (st0 st1 st2 : KeccakState) (stack : List (BitVec 8)) : Prop :=
  (∀ p ∈ b169ASpills, (stack.drop p.1).take 16 = leBytes128 (dualLane st0 st1 p.2)) ∧
  (∀ p ∈ b221ASpills, (stack.drop p.1).take 16 = leBytes128 (dualLane st0 st1 p.2)) ∧
  (∀ p ∈ b180BSpills, (stack.drop p.1).take 16 = leBytes128 (dualLane st2 st2 p.2))

private theorem b169BSpills_mem_split {p : Nat × Nat} (hp : p ∈ b169BSpills) :
    p ∈ b180BSpills ∨ p ∈ b221BSpills := by
  revert p; decide


private def b170ExtraBSpills : List (Nat × Nat) :=
  [(1920, 7), (1872, 1), (2160, 5), (1552, 20), (2288, 23), (1728, 18), (1712, 12), (1568, 0)]

private def b174BSpills : List (Nat × Nat) :=
  b170ExtraBSpills ++ b169BSpills

private theorem step_refill_b169_abstract
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    {zetasPtr : BitVec 64} {stackIn : List (BitVec 8)} {r : Nat}
    {stA0 stA1 stB : KeccakState}
    (hAbAlign : (ab 0).toNat % 16 = 0)
    (hLen : stackIn.length = 25792)
    (hLS : LiveSpillsStack stA0 stA1 stB false stackIn)
    {blk169 : V4Block} (hB169 : mlkemV5Decaps768_l1.blocks[169]? = some blk169)
    {s170 : List ExtVal} {wlog170 : List WriteEntry} (sc170 : Nat → ExtVal)
    (hSt169 : stepLogBr {} 25792
      (symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none))
      (allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none))
      (rdSpills128Two b169ASpills b169BSpills stA0 stA1 stB stB)
      blk169 (b169ExtArgs zetasPtr r stA0 stA1 stB) [] = some (170, s170, wlog170))
    (hS170 : s170 = keccakSpec_b170.inParams.map (·.toExtVal 0 sc170 stA0 stA1))
    (hW170 :
      (wlogDisjoint 0 608 wlog170 && wlogDisjoint 5808 1632 wlog170 &&
       wlogDisjoint 13008 5120 wlog170 && wlogDisjoint 19296 24 wlog170 &&
       wlogInSampleWritten wlog170 &&
       b169BSpills.all (fun p => wlogDisjoint p.1 16 wlog170) &&
       wlogDisjoint 2144 16 wlog170) = true ∧
      lookupWlog 2368 .w128 wlog170 = some (.val (.v128 (dualLane stA0 stA1 4))) ∧
      b170ExtraBSpills.map (fun p => lookupWlog p.1 .w128 wlog170) =
        b170ExtraBSpills.map (fun p => some (.val (.v128 (dualLane stB stB p.2)))))
    (hCont : ∀ stack170,
      stack170.length = 25792 →
      (∀ p ∈ keccakSpec_b170.inSpills, (stack170.drop p.2).take 16 = leBytes128 (dualLane stA0 stA1 p.1)) →
      (∀ p ∈ b174BSpills, (stack170.drop p.1).take 16 = leBytes128 (dualLane stB stB p.2)) →
      (∀ i < 608, stack170[i]? = stackIn[i]?) →
      (∀ i, 5808 ≤ i → i < 7440 → stack170[i]? = stackIn[i]?) →
      (∀ i, 13008 ≤ i → i < 18128 → stack170[i]? = stackIn[i]?) →
      (∀ i, 19296 ≤ i → i < 19320 → stack170[i]? = stackIn[i]?) →
      (∀ i < 25792, ¬ sampleWritten i → stack170[i]? = stackIn[i]?) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        170 (keccakSpec_b170.inParams.map (fun p => p.evalVal (symAddr 20) 0 (fun k => (sc170 k).eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64)) stA0 stA1))
        rs [.init (ab 0) .full stack170, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      169 (b169InArgs (ab 0) (symAddr 20) zetasPtr r stA0 stA1 stB)
      rs [.init (ab 0) .full stackIn, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64
  have hSym : ∀ s a ev, (symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none)) s a = some ev →
      ev.Matches bases (.int .w64 (symAddr s + BitVec.ofInt 64 a)) :=
    symMapOfBase_sound (fun s ev h => by split at h <;> cases h; simp [ExtVal.Matches, bases])
  have hAll : ∀ sl o ev, (allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none)) sl o = some ev →
      ev.Matches bases (.int .w64 (ab sl + BitVec.ofInt 64 o)) :=
    allocaMapOfBase_sound (fun sl ev h => by cases sl with | zero => cases h; simp [ExtVal.Matches, bases] | succ _ => cases h)
  have hB169Eq : b169InArgs (ab 0) (symAddr 20) zetasPtr r stA0 stA1 stB =
      (b169ExtArgs zetasPtr r stA0 stA1 stB).map (ExtVal.eval bases) := rfl
  have hEx169 : extEnvAllExact (b169ExtArgs zetasPtr r stA0 stA1 stB).reverse = true := by
    simp [b169ExtArgs, extEnvAllExact, MlKemV5SymEngine.extValIsExact]
  rcases hW170 with ⟨hDisjAll, hSp2368, hExtraB⟩
  simp only [Bool.and_eq_true] at hDisjAll
  rcases hDisjAll with ⟨⟨⟨⟨⟨⟨hD608, hD5808⟩, hDA⟩, hDCnt⟩, hDSW⟩, hDBSp⟩, hD2144⟩
  rw [hB169Eq]
  refine bufReaches_br_of_stepLogBr (bases := bases) (stack0 := stackIn) (wlog := [])
    (mTail := [.init (symAddr 20) .discarded keccakRcAtom.bytes])
    hB169 (fun _ => hAbAlign) hLen (by decide) hSym hAll
    (fun w off ev h => rdSpills128Two_sound (by decide) hLS.1 (by decide) hLS.2.1 h)
    (fun bi w off ev h => by unfold rdSpills128Two rdSpills128 at h; simp at h)
    hEx169 rfl hSt169 ?_
  intro hVal'
  have hValLen : wlogValid stackIn.length wlog170 = true := by rw [hLen]; exact hVal'
  rw [hS170, List.map_map]
  have hMap : (ExtVal.eval bases ∘ KParamSpec.toExtVal 0 sc170 stA0 stA1) =
      (fun p => p.evalVal (symAddr 20) 0 (fun k => (sc170 k).eval bases) stA0 stA1) := by
    funext p; exact KParamSpec.toExtVal_eval rfl 0 sc170 stA0 stA1 p
  rw [hMap]
  refine hCont (applyWritesRev bases stackIn wlog170)
    (by rw [applyWritesRev_length bases stackIn wlog170 hValLen, hLen]) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [keccakSpec_b170, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [applyWritesRev_disjoint bases stackIn wlog170 hValLen hD2144]
      exact hLS.1 (2144, 2) (by decide)
    · exact applyWritesRev_slot128 hValLen hSp2368
  · intro p hp
    simp only [b174BSpills, List.mem_append] at hp
    rcases hp with hEx | hOld
    · exact applyWritesRev_slot128 hValLen (forall_of_map_eq hExtraB p hEx)
    · rw [applyWritesRev_disjoint bases stackIn wlog170 hValLen (List.all_eq_true.mp hDBSp p hOld)]
      exact hLS.2.1 p hOld
  · intro i hi; exact applyWritesRev_getElem?_outside bases stackIn wlog170 hValLen (wlogDisjoint_single_of_range hD608 (by omega) hi)
  · intro i h1 h2; exact applyWritesRev_getElem?_outside bases stackIn wlog170 hValLen (wlogDisjoint_single_of_range hD5808 h1 h2)
  · intro i h1 h2; exact applyWritesRev_getElem?_outside bases stackIn wlog170 hValLen (wlogDisjoint_single_of_range hDA h1 h2)
  · intro i h1 h2; exact applyWritesRev_getElem?_outside bases stackIn wlog170 hValLen (wlogDisjoint_single_of_range hDCnt h1 h2)
  · intro i _ hNot; exact applyWritesRev_getElem?_outside bases stackIn wlog170 hValLen (wlogDisjoint_of_inSampleWritten hDSW hNot)

private def b170ScExt (zetasPtr : BitVec 64) (r : Nat) : Nat → ExtVal
  | 0 => .val (.int .w64 (BitVec.ofNat 64 (r + 1)))
  | 2 => .val (.int .w64 544#64)
  | 3 => .val (.int .w64 zetasPtr)
  | 4 => .ptr 0 20843 | 5 => .ptr 0 21096 | 6 => .ptr 0 20832 | 7 => .ptr 0 25856
  | 8 => .val (.int .w64 (BitVec.ofNat 64 r))
  | 9 => .val (.int .w64 256#64)
  | 10 => .ptr 0 19296
  | 17 => .ptr 0 5808
  | _ => .any

private theorem step_refill_b169
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    {zetasPtr : BitVec 64} {stackIn : List (BitVec 8)} {r : Nat}
    {stA0 stA1 stB : KeccakState}
    (hAbAlign : (ab 0).toNat % 16 = 0) (hLen : stackIn.length = 25792)
    (hLS : LiveSpillsStack stA0 stA1 stB false stackIn)
    (hCont : ∀ stack170,
      stack170.length = 25792 →
      (∀ p ∈ keccakSpec_b170.inSpills, (stack170.drop p.2).take 16 = leBytes128 (dualLane stA0 stA1 p.1)) →
      (∀ p ∈ b174BSpills, (stack170.drop p.1).take 16 = leBytes128 (dualLane stB stB p.2)) →
      (∀ i < 608, stack170[i]? = stackIn[i]?) →
      (∀ i, 5808 ≤ i → i < 7440 → stack170[i]? = stackIn[i]?) →
      (∀ i, 13008 ≤ i → i < 18128 → stack170[i]? = stackIn[i]?) →
      (∀ i, 19296 ≤ i → i < 19320 → stack170[i]? = stackIn[i]?) →
      (∀ i < 25792, ¬ sampleWritten i → stack170[i]? = stackIn[i]?) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        170 (keccakSpec_b170.inParams.map (fun p => p.evalVal (symAddr 20) 0 (fun k => (b170ScExt zetasPtr r k).eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64)) stA0 stA1))
        rs [.init (ab 0) .full stack170, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      169 (b169InArgs (ab 0) (symAddr 20) zetasPtr r stA0 stA1 stB)
      rs [.init (ab 0) .full stackIn, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem :=
  step_refill_b169_abstract hAbAlign hLen hLS (sc170 := b170ScExt zetasPtr r)
    rfl rfl
    (by simp only [keccakSpec_b170, KParamSpec.toExtVal, b170ScExt, List.map, 
          ]; rfl)
    ⟨rfl, rfl, rfl⟩ hCont

private def b175RateA0Spills : List (Nat × Nat) :=
  [(1632, 0), (1616, 2), (1536, 4), (1520, 6), (1504, 8),
   (1488, 10), (1472, 12), (1456, 14), (1216, 16), (1200, 18)]

private def b175RateA1Spills : List (Nat × Nat) :=
  [(2000, 0), (1984, 2), (1840, 4), (1824, 6), (1808, 8),
   (1792, 10), (1776, 12), (1760, 14), (1664, 16), (1648, 18)]


private def rdB180 (stA0' stA1' stB' : KeccakState) (bi : Nat) (w : MemW) (off : Nat) : Option ExtVal :=
  match rdSpills128 (keccakSpec_b176.exSpills.map Prod.swap) stB' stB' bi w off with
  | some v => some v
  | none =>
    match rdPairs128 b175RateA0Spills stA0' bi w off with
    | some v => some v
    | none => rdPairs128 b175RateA1Spills stA1' bi w off

private def b176ScExt (zetasPtr : BitVec 64) (r : Nat) (stA0' stA1' : KeccakState) : Nat → ExtVal
  | 0 => .val (.int .w64 (BitVec.ofNat 64 (r + 1)))
  | 1 => .val (.int .w64 (stA1'.getD 20 0#64))
  | 2 => .val (.int .w64 544#64)
  | 3 => .val (.int .w64 zetasPtr)
  | 4 => .ptr 0 20843 | 5 => .ptr 0 21096 | 6 => .ptr 0 20832 | 7 => .ptr 0 25856
  | 8 => .val (.int .w64 (stA0'.getD 20 0#64))
  | 9 => .val (.int .w64 (BitVec.ofNat 64 r))
  | 10 => .val (.int .w64 256#64)
  | 11 => .ptr 0 19296
  | 17 => .ptr 0 5808
  | _ => .any

private theorem step_refill_b174_b175_abstract
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    {zetasPtr : BitVec 64} {stackIn : List (BitVec 8)} {r : Nat}
    {stA0' stA1' stB : KeccakState}
    (hAbAlign : (ab 0).toNat % 16 = 0)
    (hLen : stackIn.length = 25792)
    (hExSp170 : ∀ p ∈ keccakSpec_b170.exSpills, (stackIn.drop p.2).take 16 = leBytes128 (dualLane stA0' stA1' p.1))
    (hBSp : ∀ p ∈ b174BSpills, (stackIn.drop p.1).take 16 = leBytes128 (dualLane stB stB p.2))
    {s176 : List ExtVal} {wlog176 : List WriteEntry}
    (hRun : runLogBrChain {} 25792
      (symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none))
      (allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none))
      (rdSpills128Two (keccakSpec_b170.exSpills.map Prod.swap) b174BSpills stA0' stA1' stB stB)
      2 174 (keccakSpec_b170.exParams.map (·.toExtVal 24 (b170ScExt zetasPtr r) stA0' stA1')) [] =
      some (176, s176, wlog176))
    (hS176 : s176 = keccakSpec_b176.inParams.map (·.toExtVal 0 (b176ScExt zetasPtr r stA0' stA1') stB stB))
    (hDisj :
      (wlogDisjoint 0 608 wlog176 && wlogDisjoint 5808 1632 wlog176 &&
       wlogDisjoint 13008 5120 wlog176 && wlogDisjoint 19296 24 wlog176 &&
       wlogInSampleWritten wlog176) = true)
    (hSpills :
      b169ASpills.map (fun p => lookupWlogOrRd128 (rdSpills128Two (keccakSpec_b170.exSpills.map Prod.swap) b174BSpills stA0' stA1' stB stB) wlog176 p.1) =
        b169ASpills.map (fun p => some (dualLane stA0' stA1' p.2)) ∧
      b221ASpills.map (fun p => lookupWlogOrRd128 (rdSpills128Two (keccakSpec_b170.exSpills.map Prod.swap) b174BSpills stA0' stA1' stB stB) wlog176 p.1) =
        b221ASpills.map (fun p => some (dualLane stA0' stA1' p.2)) ∧
      keccakSpec_b176.inSpills.map (fun p => lookupWlogOrRd128 (rdSpills128Two (keccakSpec_b170.exSpills.map Prod.swap) b174BSpills stA0' stA1' stB stB) wlog176 p.2) =
        keccakSpec_b176.inSpills.map (fun p => some (dualLane stB stB p.1)))
    (hRateSpills :
      b175RateA0Spills.map (fun p => lookupWlog p.1 .w128 wlog176) =
        b175RateA0Spills.map (fun p => some (.val (.v128 (simdZip1_2d (dualLane stA0' stA1' p.2) (dualLane stA0' stA1' (p.2 + 1)))))) ∧
      b175RateA1Spills.map (fun p => lookupWlog p.1 .w128 wlog176) =
        b175RateA1Spills.map (fun p => some (.val (.v128 (simdZip2_2d (dualLane stA0' stA1' p.2) (dualLane stA0' stA1' (p.2 + 1)))))))
    (hCont : ∀ stack176,
      stack176.length = 25792 →
      (∀ p ∈ b169ASpills, (stack176.drop p.1).take 16 = leBytes128 (dualLane stA0' stA1' p.2)) →
      (∀ p ∈ b221ASpills, (stack176.drop p.1).take 16 = leBytes128 (dualLane stA0' stA1' p.2)) →
      (∀ p ∈ keccakSpec_b176.inSpills, (stack176.drop p.2).take 16 = leBytes128 (dualLane stB stB p.1)) →
      (∀ p ∈ b175RateA0Spills, (stack176.drop p.1).take 16 = leBytes128 (join2x64 (stA0'.getD p.2 0#64) (stA0'.getD (p.2 + 1) 0#64))) →
      (∀ p ∈ b175RateA1Spills, (stack176.drop p.1).take 16 = leBytes128 (join2x64 (stA1'.getD p.2 0#64) (stA1'.getD (p.2 + 1) 0#64))) →
      (∀ i < 608, stack176[i]? = stackIn[i]?) →
      (∀ i, 5808 ≤ i → i < 7440 → stack176[i]? = stackIn[i]?) →
      (∀ i, 13008 ≤ i → i < 18128 → stack176[i]? = stackIn[i]?) →
      (∀ i, 19296 ≤ i → i < 19320 → stack176[i]? = stackIn[i]?) →
      (∀ i < 25792, ¬ sampleWritten i → stack176[i]? = stackIn[i]?) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        176 (keccakSpec_b176.inParams.map (fun p => p.evalVal (symAddr 20) 0 (fun k => (b176ScExt zetasPtr r stA0' stA1' k).eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64)) stB stB))
        rs [.init (ab 0) .full stack176, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      174 (keccakSpec_b170.exParams.map (fun p => p.evalVal (symAddr 20) 24 (fun k => (b170ScExt zetasPtr r k).eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64)) stA0' stA1'))
      rs [.init (ab 0) .full stackIn, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64
  have hSym : ∀ s a ev, (symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none)) s a = some ev →
      ev.Matches bases (.int .w64 (symAddr s + BitVec.ofInt 64 a)) :=
    symMapOfBase_sound (fun s ev h => by split at h <;> cases h; simp [ExtVal.Matches, bases])
  have hAll : ∀ sl o ev, (allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none)) sl o = some ev →
      ev.Matches bases (.int .w64 (ab sl + BitVec.ofInt 64 o)) :=
    allocaMapOfBase_sound (fun sl ev h => by cases sl with | zero => cases h; simp [ExtVal.Matches, bases] | succ _ => cases h)
  have hInMap : keccakSpec_b170.exParams.map (fun p => p.evalVal (symAddr 20) 24 (fun k => (b170ScExt zetasPtr r k).eval bases) stA0' stA1') =
      (keccakSpec_b170.exParams.map (·.toExtVal 24 (b170ScExt zetasPtr r) stA0' stA1')).map (ExtVal.eval bases) := by
    rw [List.map_map]; congr 1; funext p; exact (KParamSpec.toExtVal_eval (bases := bases) rfl 24 _ stA0' stA1' p).symm
  have hEx174 : extEnvAllExact (keccakSpec_b170.exParams.map (·.toExtVal 24 (b170ScExt zetasPtr r) stA0' stA1')).reverse = true := by
    simp [keccakSpec_b170, KParamSpec.toExtVal, b170ScExt, extEnvAllExact, extValIsExact]
  have hRd0 : ∀ w off ev, rdSpills128Two (keccakSpec_b170.exSpills.map Prod.swap) b174BSpills stA0' stA1' stB stB 0 w off = some ev →
      off + w.bytes ≤ 25792 ∧ Val.decodeLE w ((stackIn.drop off).take w.bytes) = ev.eval bases :=
    fun w off ev h => rdSpills128Two_sound (by decide) (fun p hp => by
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact hExSp170 q hq) (by decide) hBSp h
  simp only [Bool.and_eq_true] at hDisj
  rcases hDisj with ⟨⟨⟨⟨hD608, hD5808⟩, hDA⟩, hDCnt⟩, hDSW⟩
  rcases hSpills with ⟨hSpA1, hSpA2, hSp176⟩
  rcases hRateSpills with ⟨hRA0, hRA1⟩
  rw [hInMap]
  refine bufReaches_runLogBrChain (bases := bases) (stack0 := stackIn) (wlog := [])
    (mTail := [.init (symAddr 20) .discarded keccakRcAtom.bytes])
    (fun _ => hAbAlign) hLen (by decide) hSym hAll hRd0
    (fun bi w off ev h => by unfold rdSpills128Two rdSpills128 at h; simp at h)
    2 hEx174 rfl hRun ?_
  intro hVal'
  have hValLen : wlogValid stackIn.length wlog176 = true := by rw [hLen]; exact hVal'
  rw [hS176, List.map_map]
  have hOutMap : (ExtVal.eval bases ∘ KParamSpec.toExtVal 0 (b176ScExt zetasPtr r stA0' stA1') stB stB) =
      (fun p => p.evalVal (symAddr 20) 0 (fun k => (b176ScExt zetasPtr r stA0' stA1' k).eval bases) stB stB) := by
    funext p; exact KParamSpec.toExtVal_eval rfl 0 _ stB stB p
  rw [hOutMap]
  refine hCont (applyWritesRev bases stackIn wlog176)
    (by rw [applyWritesRev_length bases stackIn wlog176 hValLen, hLen])
    (fun p hp => applyWritesRev_lookupWlogOrRd128 hLen hRd0 hVal' (forall_of_map_eq hSpA1 p hp))
    (fun p hp => applyWritesRev_lookupWlogOrRd128 hLen hRd0 hVal' (forall_of_map_eq hSpA2 p hp))
    (fun p hp => applyWritesRev_lookupWlogOrRd128 hLen hRd0 hVal' (forall_of_map_eq hSp176 p hp))
    (fun p hp => by
      have h := applyWritesRev_slot128 (bases := bases) hValLen (forall_of_map_eq hRA0 p hp)
      rwa [simdZip1_2d_dualLane] at h)
    (fun p hp => by
      have h := applyWritesRev_slot128 (bases := bases) hValLen (forall_of_map_eq hRA1 p hp)
      rwa [simdZip2_2d_dualLane] at h)
    (fun i hi => applyWritesRev_getElem?_outside bases stackIn wlog176 hValLen (wlogDisjoint_single_of_range hD608 (by omega) hi))
    (fun i h1 h2 => applyWritesRev_getElem?_outside bases stackIn wlog176 hValLen (wlogDisjoint_single_of_range hD5808 h1 h2))
    (fun i h1 h2 => applyWritesRev_getElem?_outside bases stackIn wlog176 hValLen (wlogDisjoint_single_of_range hDA h1 h2))
    (fun i h1 h2 => applyWritesRev_getElem?_outside bases stackIn wlog176 hValLen (wlogDisjoint_single_of_range hDCnt h1 h2))
    (fun i _ hNot => applyWritesRev_getElem?_outside bases stackIn wlog176 hValLen (wlogDisjoint_of_inSampleWritten hDSW hNot))

private theorem step_refill_b174_b175
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    {zetasPtr : BitVec 64} {stackIn : List (BitVec 8)} {r : Nat}
    {stA0' stA1' stB : KeccakState}
    (hAbAlign : (ab 0).toNat % 16 = 0) (hLen : stackIn.length = 25792)
    (hExSp170 : ∀ p ∈ keccakSpec_b170.exSpills, (stackIn.drop p.2).take 16 = leBytes128 (dualLane stA0' stA1' p.1))
    (hBSp : ∀ p ∈ b174BSpills, (stackIn.drop p.1).take 16 = leBytes128 (dualLane stB stB p.2))
    (hCont : ∀ stack176,
      stack176.length = 25792 →
      (∀ p ∈ b169ASpills, (stack176.drop p.1).take 16 = leBytes128 (dualLane stA0' stA1' p.2)) →
      (∀ p ∈ b221ASpills, (stack176.drop p.1).take 16 = leBytes128 (dualLane stA0' stA1' p.2)) →
      (∀ p ∈ keccakSpec_b176.inSpills, (stack176.drop p.2).take 16 = leBytes128 (dualLane stB stB p.1)) →
      (∀ p ∈ b175RateA0Spills, (stack176.drop p.1).take 16 = leBytes128 (join2x64 (stA0'.getD p.2 0#64) (stA0'.getD (p.2 + 1) 0#64))) →
      (∀ p ∈ b175RateA1Spills, (stack176.drop p.1).take 16 = leBytes128 (join2x64 (stA1'.getD p.2 0#64) (stA1'.getD (p.2 + 1) 0#64))) →
      (∀ i < 608, stack176[i]? = stackIn[i]?) →
      (∀ i, 5808 ≤ i → i < 7440 → stack176[i]? = stackIn[i]?) →
      (∀ i, 13008 ≤ i → i < 18128 → stack176[i]? = stackIn[i]?) →
      (∀ i, 19296 ≤ i → i < 19320 → stack176[i]? = stackIn[i]?) →
      (∀ i < 25792, ¬ sampleWritten i → stack176[i]? = stackIn[i]?) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        176 (keccakSpec_b176.inParams.map (fun p => p.evalVal (symAddr 20) 0 (fun k => (b176ScExt zetasPtr r stA0' stA1' k).eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64)) stB stB))
        rs [.init (ab 0) .full stack176, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      174 (keccakSpec_b170.exParams.map (fun p => p.evalVal (symAddr 20) 24 (fun k => (b170ScExt zetasPtr r k).eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64)) stA0' stA1'))
      rs [.init (ab 0) .full stackIn, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  let rd174 := rdSpills128Two (keccakSpec_b170.exSpills.map Prod.swap) b174BSpills stA0' stA1' stB stB
  let b176ScRaw : Nat → ExtVal := fun k =>
    match k with
    | 1 => .val (.int .w64 (lane64 (dualLane stA0' stA1' 20) 1))
    | 8 => .val (.int .w64 ((dualLane stA0' stA1' 20).truncate 64))
    | _ => b176ScExt zetasPtr r stA0' stA1' k
  have hEval :
      (match runLogBrChain {} 25792
        (symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none))
        (allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none))
        rd174 2 174 (keccakSpec_b170.exParams.map (·.toExtVal 24 (b170ScExt zetasPtr r) stA0' stA1')) [] with
      | some (b', s176, wlog176) =>
        if Nat.beq b' 176 then
          some (s176,
            (wlogDisjoint 0 608 wlog176 && wlogDisjoint 5808 1632 wlog176 &&
             wlogDisjoint 13008 5120 wlog176 && wlogDisjoint 19296 24 wlog176 &&
             wlogInSampleWritten wlog176),
            b169ASpills.map (fun p => lookupWlogOrRd128 rd174 wlog176 p.1),
            b221ASpills.map (fun p => lookupWlogOrRd128 rd174 wlog176 p.1),
            keccakSpec_b176.inSpills.map (fun p => lookupWlogOrRd128 rd174 wlog176 p.2),
            b175RateA0Spills.map (fun p => lookupWlog p.1 .w128 wlog176),
            b175RateA1Spills.map (fun p => lookupWlog p.1 .w128 wlog176))
        else none
      | none => none) =
      some (keccakSpec_b176.inParams.map (·.toExtVal 0 b176ScRaw stB stB), true,
        b169ASpills.map (fun p => some (dualLane stA0' stA1' p.2)),
        b221ASpills.map (fun p => some (dualLane stA0' stA1' p.2)),
        keccakSpec_b176.inSpills.map (fun p => some (dualLane stB stB p.1)),
        b175RateA0Spills.map (fun p => some (.val (.v128 (simdZip1_2d (dualLane stA0' stA1' p.2) (dualLane stA0' stA1' (p.2 + 1)))))),
        b175RateA1Spills.map (fun p => some (.val (.v128 (simdZip2_2d (dualLane stA0' stA1' p.2) (dualLane stA0' stA1' (p.2 + 1))))))) := by
    rfl_kernel
  cases hRun : runLogBrChain {} 25792
      (symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none))
      (allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none))
      rd174 2 174 (keccakSpec_b170.exParams.map (·.toExtVal 24 (b170ScExt zetasPtr r) stA0' stA1')) [] with
  | none => rw [hRun] at hEval; cases hEval
  | some p =>
    rcases p with ⟨b', s176, wlog176⟩
    rw [hRun] at hEval; dsimp only at hEval
    split at hEval
    · rename_i hBeq; have hB176 := Nat.eq_of_beq_eq_true hBeq; subst hB176
      simp only [Option.some.injEq, Prod.mk.injEq] at hEval
      rcases hEval with ⟨hS176Raw, hDisj, hSp1, hSp2, hSp3, hR0, hR1⟩
      have hS176 : s176 = keccakSpec_b176.inParams.map (·.toExtVal 0 (b176ScExt zetasPtr r stA0' stA1') stB stB) := by
        rw [hS176Raw]
        simp only [keccakSpec_b176, KParamSpec.toExtVal, b176ScRaw, b176ScExt, List.map,
          dualLane_truncate64, lane64_dualLane_1]
      exact step_refill_b174_b175_abstract hAbAlign hLen hExSp170 hBSp hRun hS176 hDisj ⟨hSp1, hSp2, hSp3⟩ ⟨hR0, hR1⟩ hCont
    · cases hEval

private theorem step_refill_b180_b181_abstract
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    {zetasPtr : BitVec 64} {stackIn : List (BitVec 8)} {r : Nat}
    {stA0' stA1' stB' : KeccakState}
    (hAbAlign : (ab 0).toNat % 16 = 0)
    (hLen : stackIn.length = 25792)
    (hExSp176 : ∀ p ∈ keccakSpec_b176.exSpills, (stackIn.drop p.2).take 16 = leBytes128 (dualLane stB' stB' p.1))
    (hRA0In : ∀ p ∈ b175RateA0Spills, (stackIn.drop p.1).take 16 = leBytes128 (join2x64 (stA0'.getD p.2 0#64) (stA0'.getD (p.2 + 1) 0#64)))
    (hRA1In : ∀ p ∈ b175RateA1Spills, (stackIn.drop p.1).take 16 = leBytes128 (join2x64 (stA1'.getD p.2 0#64) (stA1'.getD (p.2 + 1) 0#64)))
    {s183 : List ExtVal} {wlog183 : List WriteEntry}
    (hRun : runLogBrChain {} 25792
      (symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none))
      (allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none))
      (rdB180 stA0' stA1' stB')
      2 180 (keccakSpec_b176.exParams.map (·.toExtVal 24 (b176ScExt zetasPtr r stA0' stA1') stB' stB')) [] =
      some (183, s183, wlog183))
    (hS183 : s183 = b183ExtArgs zetasPtr r 0 stB')
    (hDisj :
      (wlogDisjoint 0 608 wlog183 && wlogDisjoint 5808 1632 wlog183 &&
       wlogDisjoint 13008 5120 wlog183 && wlogDisjoint 19296 24 wlog183 &&
       b169ASpills.all (fun p => wlogDisjoint p.1 16 wlog183) &&
       b221ASpills.all (fun p => wlogDisjoint p.1 16 wlog183) &&
       wlogInSampleWritten wlog183) = true)
    (hBSp :
      b180BSpills.map (fun p => lookupWlogOrRd128 (rdB180 stA0' stA1' stB') wlog183 p.1) =
        b180BSpills.map (fun p => some (dualLane stB' stB' p.2)))
    (hRate0 :
      (List.range 10).map (fun k => lookupWlog (20832 + 16 * k) .w128 wlog183) =
        (List.range 10).map (fun k => some (.val (.v128 (join2x64 (stA0'.getD (2 * k) 0#64) (stA0'.getD (2 * k + 1) 0#64))))) ∧
      lookupWlog 20992 .w64 wlog183 = some (.val (.int .w64 (stA0'.getD 20 0#64))))
    (hRate1 :
      (List.range 10).map (fun k => lookupWlog (21000 + 16 * k) .w128 wlog183) =
        (List.range 10).map (fun k => some (.val (.v128 (join2x64 (stA1'.getD (2 * k) 0#64) (stA1'.getD (2 * k + 1) 0#64))))) ∧
      lookupWlog 21160 .w64 wlog183 = some (.val (.int .w64 (stA1'.getD 20 0#64))))
    (hRate2 :
      (List.range 10).map (fun k => lookupWlog (21168 + 16 * k) .w128 wlog183) =
        (List.range 10).map (fun k => some (.val (.v128 (simdZip1_2d (dualLane stB' stB' (2 * k)) (dualLane stB' stB' (2 * k + 1)))))) ∧
      lookupWlog 21328 .w64 wlog183 = some (.val (.int .w64 ((dualLane stB' stB' 20).truncate 64))))
    (hCont : ∀ stack183,
      stack183.length = 25792 →
      (∀ p ∈ b180BSpills, (stack183.drop p.1).take 16 = leBytes128 (dualLane stB' stB' p.2)) →
      (stack183.drop 20832).take 168 = CryptoGames.SHA3.keccakExtractRate 21 stA0' →
      (stack183.drop 21000).take 168 = CryptoGames.SHA3.keccakExtractRate 21 stA1' →
      (stack183.drop 21168).take 168 = CryptoGames.SHA3.keccakExtractRate 21 stB' →
      (∀ p ∈ b169ASpills, (stack183.drop p.1).take 16 = (stackIn.drop p.1).take 16) →
      (∀ p ∈ b221ASpills, (stack183.drop p.1).take 16 = (stackIn.drop p.1).take 16) →
      (∀ i < 608, stack183[i]? = stackIn[i]?) →
      (∀ i, 5808 ≤ i → i < 7440 → stack183[i]? = stackIn[i]?) →
      (∀ i, 13008 ≤ i → i < 18128 → stack183[i]? = stackIn[i]?) →
      (∀ i, 19296 ≤ i → i < 19320 → stack183[i]? = stackIn[i]?) →
      (∀ i < 25792, ¬ sampleWritten i → stack183[i]? = stackIn[i]?) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        183 (b183InArgs (ab 0) (symAddr 20) zetasPtr r 0 stB')
        rs [.init (ab 0) .full stack183, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      180 (keccakSpec_b176.exParams.map (fun p => p.evalVal (symAddr 20) 24 (fun k => (b176ScExt zetasPtr r stA0' stA1' k).eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64)) stB' stB'))
      rs [.init (ab 0) .full stackIn, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64
  have hSym : ∀ s a ev, (symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none)) s a = some ev →
      ev.Matches bases (.int .w64 (symAddr s + BitVec.ofInt 64 a)) :=
    symMapOfBase_sound (fun s ev h => by split at h <;> cases h; simp [ExtVal.Matches, bases])
  have hAll : ∀ sl o ev, (allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none)) sl o = some ev →
      ev.Matches bases (.int .w64 (ab sl + BitVec.ofInt 64 o)) :=
    allocaMapOfBase_sound (fun sl ev h => by cases sl with | zero => cases h; simp [ExtVal.Matches, bases] | succ _ => cases h)
  have hInMap : keccakSpec_b176.exParams.map (fun p => p.evalVal (symAddr 20) 24 (fun k => (b176ScExt zetasPtr r stA0' stA1' k).eval bases) stB' stB') =
      (keccakSpec_b176.exParams.map (·.toExtVal 24 (b176ScExt zetasPtr r stA0' stA1') stB' stB')).map (ExtVal.eval bases) := by
    rw [List.map_map]; congr 1; funext p; exact (KParamSpec.toExtVal_eval (bases := bases) rfl 24 _ stB' stB' p).symm
  have hB183Eq : b183InArgs (ab 0) (symAddr 20) zetasPtr r 0 stB' =
      (b183ExtArgs zetasPtr r 0 stB').map (ExtVal.eval bases) := by
    simp [b183InArgs, b183ExtArgs, ExtVal.eval, bases]
  have hEx180 : extEnvAllExact (keccakSpec_b176.exParams.map (·.toExtVal 24 (b176ScExt zetasPtr r stA0' stA1') stB' stB')).reverse = true := by
    simp [keccakSpec_b176, KParamSpec.toExtVal, b176ScExt, extEnvAllExact, extValIsExact]
  have hRd0 : ∀ w off ev, rdB180 stA0' stA1' stB' 0 w off = some ev →
      off + w.bytes ≤ 25792 ∧ Val.decodeLE w ((stackIn.drop off).take w.bytes) = ev.eval bases := by
    intro w off ev h; unfold rdB180 at h
    cases h1 : rdSpills128 (keccakSpec_b176.exSpills.map Prod.swap) stB' stB' 0 w off with
    | some v => rw [h1] at h; cases h
                exact rdSpills128_sound (by decide) (fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact hExSp176 q hq) h1
    | none =>
      rw [h1] at h
      cases h2 : rdPairs128 b175RateA0Spills stA0' 0 w off with
      | some v => rw [h2] at h; cases h; exact rdPairs128_sound (by decide) hRA0In h2
      | none => rw [h2] at h; exact rdPairs128_sound (by decide) hRA1In h
  simp only [Bool.and_eq_true] at hDisj
  rcases hDisj with ⟨⟨⟨⟨⟨⟨hD608, hD5808⟩, hDA⟩, hDCnt⟩, hDA1⟩, hDA2⟩, hDSW⟩
  rw [hInMap]
  refine bufReaches_runLogBrChain (bases := bases) (stack0 := stackIn) (wlog := [])
    (mTail := [.init (symAddr 20) .discarded keccakRcAtom.bytes])
    (fun _ => hAbAlign) hLen (by decide) hSym hAll hRd0
    (fun bi w off ev h => by unfold rdB180 rdSpills128 rdPairs128 at h; simp at h)
    2 hEx180 rfl hRun ?_
  intro hVal'
  have hValLen : wlogValid stackIn.length wlog183 = true := by rw [hLen]; exact hVal'
  rw [hS183, ← hB183Eq]
  refine hCont (applyWritesRev bases stackIn wlog183)
    (by rw [applyWritesRev_length bases stackIn wlog183 hValLen, hLen])
    (fun p hp => applyWritesRev_lookupWlogOrRd128 hLen hRd0 hVal' (forall_of_map_eq hBSp p hp))
    (slice168_of_pairs10_wlog hLen (by decide) hVal' hRate0.1 hRate0.2)
    (slice168_of_pairs10_wlog hLen (by decide) hVal' hRate1.1 hRate1.2)
    (slice168_of_zip1_wlog hLen (by decide) hVal' hRate2.1 hRate2.2)
    (fun p hp => applyWritesRev_disjoint bases stackIn wlog183 hValLen (List.all_eq_true.mp hDA1 p hp))
    (fun p hp => applyWritesRev_disjoint bases stackIn wlog183 hValLen (List.all_eq_true.mp hDA2 p hp))
    (fun i hi => applyWritesRev_getElem?_outside bases stackIn wlog183 hValLen (wlogDisjoint_single_of_range hD608 (by omega) hi))
    (fun i h1 h2 => applyWritesRev_getElem?_outside bases stackIn wlog183 hValLen (wlogDisjoint_single_of_range hD5808 h1 h2))
    (fun i h1 h2 => applyWritesRev_getElem?_outside bases stackIn wlog183 hValLen (wlogDisjoint_single_of_range hDA h1 h2))
    (fun i h1 h2 => applyWritesRev_getElem?_outside bases stackIn wlog183 hValLen (wlogDisjoint_single_of_range hDCnt h1 h2))
    (fun i _ hNot => applyWritesRev_getElem?_outside bases stackIn wlog183 hValLen (wlogDisjoint_of_inSampleWritten hDSW hNot))

private theorem step_refill_b180_b181
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    {zetasPtr : BitVec 64} {stackIn : List (BitVec 8)} {r : Nat}
    {stA0' stA1' stB' : KeccakState}
    (hAbAlign : (ab 0).toNat % 16 = 0) (hLen : stackIn.length = 25792)
    (hExSp176 : ∀ p ∈ keccakSpec_b176.exSpills, (stackIn.drop p.2).take 16 = leBytes128 (dualLane stB' stB' p.1))
    (hRA0In : ∀ p ∈ b175RateA0Spills, (stackIn.drop p.1).take 16 = leBytes128 (join2x64 (stA0'.getD p.2 0#64) (stA0'.getD (p.2 + 1) 0#64)))
    (hRA1In : ∀ p ∈ b175RateA1Spills, (stackIn.drop p.1).take 16 = leBytes128 (join2x64 (stA1'.getD p.2 0#64) (stA1'.getD (p.2 + 1) 0#64)))
    (hCont : ∀ stack183,
      stack183.length = 25792 →
      (∀ p ∈ b180BSpills, (stack183.drop p.1).take 16 = leBytes128 (dualLane stB' stB' p.2)) →
      (stack183.drop 20832).take 168 = CryptoGames.SHA3.keccakExtractRate 21 stA0' →
      (stack183.drop 21000).take 168 = CryptoGames.SHA3.keccakExtractRate 21 stA1' →
      (stack183.drop 21168).take 168 = CryptoGames.SHA3.keccakExtractRate 21 stB' →
      (∀ p ∈ b169ASpills, (stack183.drop p.1).take 16 = (stackIn.drop p.1).take 16) →
      (∀ p ∈ b221ASpills, (stack183.drop p.1).take 16 = (stackIn.drop p.1).take 16) →
      (∀ i < 608, stack183[i]? = stackIn[i]?) →
      (∀ i, 5808 ≤ i → i < 7440 → stack183[i]? = stackIn[i]?) →
      (∀ i, 13008 ≤ i → i < 18128 → stack183[i]? = stackIn[i]?) →
      (∀ i, 19296 ≤ i → i < 19320 → stack183[i]? = stackIn[i]?) →
      (∀ i < 25792, ¬ sampleWritten i → stack183[i]? = stackIn[i]?) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        183 (b183InArgs (ab 0) (symAddr 20) zetasPtr r 0 stB')
        rs [.init (ab 0) .full stack183, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      180 (keccakSpec_b176.exParams.map (fun p => p.evalVal (symAddr 20) 24 (fun k => (b176ScExt zetasPtr r stA0' stA1' k).eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64)) stB' stB'))
      rs [.init (ab 0) .full stackIn, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  let rd180 := rdB180 stA0' stA1' stB'
  have hEval :
      (match runLogBrChain {} 25792
        (symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none))
        (allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none))
        rd180 2 180 (keccakSpec_b176.exParams.map (·.toExtVal 24 (b176ScExt zetasPtr r stA0' stA1') stB' stB')) [] with
      | some (b', s183, wlog183) =>
        if Nat.beq b' 183 then
          some (s183,
            (wlogDisjoint 0 608 wlog183 && wlogDisjoint 5808 1632 wlog183 &&
             wlogDisjoint 13008 5120 wlog183 && wlogDisjoint 19296 24 wlog183 &&
             b169ASpills.all (fun p => wlogDisjoint p.1 16 wlog183) &&
             b221ASpills.all (fun p => wlogDisjoint p.1 16 wlog183) &&
             wlogInSampleWritten wlog183),
            b180BSpills.map (fun p => lookupWlogOrRd128 rd180 wlog183 p.1),
            (List.range 10).map (fun k => lookupWlog (20832 + 16 * k) .w128 wlog183),
            lookupWlog 20992 .w64 wlog183,
            (List.range 10).map (fun k => lookupWlog (21000 + 16 * k) .w128 wlog183),
            lookupWlog 21160 .w64 wlog183,
            (List.range 10).map (fun k => lookupWlog (21168 + 16 * k) .w128 wlog183),
            lookupWlog 21328 .w64 wlog183)
        else none
      | none => none) =
      some (b183ExtArgs zetasPtr r 0 stB', true,
        b180BSpills.map (fun p => some (dualLane stB' stB' p.2)),
        (List.range 10).map (fun k => some (.val (.v128 (join2x64 (stA0'.getD (2 * k) 0#64) (stA0'.getD (2 * k + 1) 0#64))))),
        some (.val (.int .w64 (stA0'.getD 20 0#64))),
        (List.range 10).map (fun k => some (.val (.v128 (join2x64 (stA1'.getD (2 * k) 0#64) (stA1'.getD (2 * k + 1) 0#64))))),
        some (.val (.int .w64 (stA1'.getD 20 0#64))),
        (List.range 10).map (fun k => some (.val (.v128 (simdZip1_2d (dualLane stB' stB' (2 * k)) (dualLane stB' stB' (2 * k + 1)))))),
        some (.val (.int .w64 ((dualLane stB' stB' 20).truncate 64)))) := by rfl_kernel
  cases hRun : runLogBrChain {} 25792
      (symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none))
      (allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none))
      rd180 2 180 (keccakSpec_b176.exParams.map (·.toExtVal 24 (b176ScExt zetasPtr r stA0' stA1') stB' stB')) [] with
  | none => rw [hRun] at hEval; cases hEval
  | some p =>
    rcases p with ⟨b', s183, wlog183⟩
    rw [hRun] at hEval; dsimp only at hEval
    split at hEval
    · rename_i hBeq; have hB183 := Nat.eq_of_beq_eq_true hBeq; subst hB183
      simp only [Option.some.injEq, Prod.mk.injEq] at hEval
      rcases hEval with ⟨hS183, hDisj, hBSp, hR0a, hR0b, hR1a, hR1b, hR2a, hR2b⟩
      exact step_refill_b180_b181_abstract hAbAlign hLen hExSp176 hRA0In hRA1In hRun hS183 hDisj hBSp ⟨hR0a, hR0b⟩ ⟨hR1a, hR1b⟩ ⟨hR2a, hR2b⟩ hCont
    · cases hEval

private theorem step_refill_squeeze
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    {zetasPtr : BitVec 64} {rho stackIn : List (BitVec 8)} {r extra : Nat}
    (_hr : r < 3)
    (hAbAlign : (ab 0).toNat % 16 = 0)
    (hRC : RowConstsStack (ab 0) rho stackIn)
    (hLS : LiveSpillsStack (rowKeccakState rho r 0 (extra + 2))
      (rowKeccakState rho r 1 (extra + 2)) (rowKeccakState rho r 2 (extra + 2)) false stackIn)
    (hCont : ∀ stackOut,
      RowConstsStack (ab 0) rho stackOut →
      RefillMidSpillsStack (rowKeccakState rho r 0 (extra + 3))
        (rowKeccakState rho r 1 (extra + 3)) (rowKeccakState rho r 2 (extra + 3)) stackOut →
      (stackOut.drop 20832).take 168 =
        CryptoGames.SHA3.shake128BlockAt (rho ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3) →
      (stackOut.drop 21000).take 168 =
        CryptoGames.SHA3.shake128BlockAt (rho ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3) →
      (stackOut.drop 21168).take 168 =
        CryptoGames.SHA3.shake128BlockAt (rho ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3) →
      (∀ i, 5808 ≤ i → i < 7440 → stackOut[i]? = stackIn[i]?) →
      (∀ i, 13008 ≤ i → i < 18128 → stackOut[i]? = stackIn[i]?) →
      (∀ i, 19296 ≤ i → i < 19320 → stackOut[i]? = stackIn[i]?) →
      (∀ i < 25792, ¬ sampleWritten i → stackOut[i]? = stackIn[i]?) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        183 (b183InArgs (ab 0) (symAddr 20) zetasPtr r 0 (rowKeccakState rho r 2 (extra + 3)))
        rs [.init (ab 0) .full stackOut, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      169 (b169InArgs (ab 0) (symAddr 20) zetasPtr r
        (rowKeccakState rho r 0 (extra + 2))
        (rowKeccakState rho r 1 (extra + 2))
        (rowKeccakState rho r 2 (extra + 2)))
      rs [.init (ab 0) .full stackIn, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  have hR0 : rowKeccakState rho r 0 (extra + 3) = keccakF1600 (rowKeccakState rho r 0 (extra + 2)) :=
    rowKeccakState_succ rho r 0 (extra + 2)
  have hR1 : rowKeccakState rho r 1 (extra + 3) = keccakF1600 (rowKeccakState rho r 1 (extra + 2)) :=
    rowKeccakState_succ rho r 1 (extra + 2)
  have hR2 : rowKeccakState rho r 2 (extra + 3) = keccakF1600 (rowKeccakState rho r 2 (extra + 2)) :=
    rowKeccakState_succ rho r 2 (extra + 2)
  refine step_refill_b169 hAbAlign hRC.len hLS ?_
  intro s170 hL170 hIn170 hBSp170 hP608_1 hP5808_1 hPA_1 hPCnt_1 hPSW_1
  refine bufReaches_keccak24_of_spec keccakSpec_b170 keccakSpec_b170_ok _ _ _ hL170 hIn170 ?_
  intro s174 hL174 hPres174 hExSp174
  have hBSp174 : ∀ p ∈ b174BSpills, (s174.drop p.1).take 16 = leBytes128 (dualLane (rowKeccakState rho r 2 (extra + 2)) (rowKeccakState rho r 2 (extra + 2)) p.2) := by
    intro p hp
    have hD : ∀ off ∈ keccakSpec_b170.writtenOffs, p.1 + 16 ≤ off ∨ off + 16 ≤ p.1 := by revert p hp; decide
    have hFit : p.1 + 16 ≤ 25792 := by revert p hp; decide
    rw [list_slice_eq_of_getElem? (fun j h1 h2 => hPres174 j (by omega) (fun o ho => by have := hD o ho; omega))]
    exact hBSp170 p hp
  have hOut174 : ∀ off len, (∀ o ∈ keccakSpec_b170.writtenOffs, off + len ≤ o ∨ o + 16 ≤ off) →
      ∀ i, off ≤ i → i < off + len → s174[i]? = s170[i]? := by
    intro off len hD i h1 h2
    by_cases hi : i < 25792
    · exact hPres174 i hi (fun o ho => by have := hD o ho; omega)
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have hSW174 : ∀ i < 25792, ¬ sampleWritten i → s174[i]? = s170[i]? := by
    intro i hi hNot
    refine hPres174 i hi (fun o ho hIn => hNot ?_)
    have hO : 608 ≤ o ∧ o + 16 ≤ 2384 := by clear hIn; revert o ho; decide
    unfold sampleWritten; omega
  rw [← hR0, ← hR1] at hExSp174 ⊢
  refine step_refill_b174_b175 hAbAlign hL174 hExSp174 hBSp174 ?_
  intro s176 hL176 hASp1_176 hASp2_176 hIn176 hRA0_176 hRA1_176 hP608_2 hP5808_2 hPA_2 hPCnt_2 hPSW_2
  refine bufReaches_keccak24_of_spec keccakSpec_b176 keccakSpec_b176_ok _ _ _ hL176 hIn176 ?_
  intro s180 hL180 hPres180 hExSp180
  have hOut180 : ∀ off len, (∀ o ∈ keccakSpec_b176.writtenOffs, off + len ≤ o ∨ o + 16 ≤ off) →
      ∀ i, off ≤ i → i < off + len → s180[i]? = s176[i]? := by
    intro off len hD i h1 h2
    by_cases hi : i < 25792
    · exact hPres180 i hi (fun o ho => by have := hD o ho; omega)
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have hSW180 : ∀ i < 25792, ¬ sampleWritten i → s180[i]? = s176[i]? := by
    intro i hi hNot
    refine hPres180 i hi (fun o ho hIn => hNot ?_)
    have hO : 608 ≤ o ∧ o + 16 ≤ 2384 := by clear hIn; revert o ho; decide
    unfold sampleWritten; omega
  have hSl180 : ∀ off len, off + len ≤ 25792 →
      (∀ o ∈ keccakSpec_b176.writtenOffs, off + len ≤ o ∨ o + 16 ≤ off) →
      (s180.drop off).take len = (s176.drop off).take len := by
    intro off len _ hD; exact list_slice_eq_of_getElem? (hOut180 off len hD)
  have hRA0_180 : ∀ p ∈ b175RateA0Spills,
      (s180.drop p.1).take 16 = leBytes128 (join2x64 ((rowKeccakState rho r 0 (extra + 3)).getD p.2 0#64) ((rowKeccakState rho r 0 (extra + 3)).getD (p.2 + 1) 0#64)) := by
    intro p hp
    rw [hSl180 p.1 16 (by revert p hp; decide) (by revert p hp; decide)]
    exact hRA0_176 p hp
  have hRA1_180 : ∀ p ∈ b175RateA1Spills,
      (s180.drop p.1).take 16 = leBytes128 (join2x64 ((rowKeccakState rho r 1 (extra + 3)).getD p.2 0#64) ((rowKeccakState rho r 1 (extra + 3)).getD (p.2 + 1) 0#64)) := by
    intro p hp
    rw [hSl180 p.1 16 (by revert p hp; decide) (by revert p hp; decide)]
    exact hRA1_176 p hp
  rw [← hR2] at hExSp180 ⊢
  refine step_refill_b180_b181 hAbAlign hL180 hExSp180 hRA0_180 hRA1_180 ?_
  intro s183 hL183 hBSp_183 hRate0_183 hRate1_183 hRate2_183 hPA1_183 hPA2_183 hP608_3 hP5808_3 hPA_3 hPCnt_3 hPSW_3
  have hMidSp : RefillMidSpillsStack (rowKeccakState rho r 0 (extra + 3))
      (rowKeccakState rho r 1 (extra + 3)) (rowKeccakState rho r 2 (extra + 3)) s183 := by
    refine ⟨fun p hp => ?_, fun p hp => ?_, hBSp_183⟩
    · rw [hPA1_183 p hp, hSl180 p.1 16 (by revert p hp; decide) (by revert p hp; decide)]
      exact hASp1_176 p hp
    · rw [hPA2_183 p hp, hSl180 p.1 16 (by revert p hp; decide) (by revert p hp; decide)]
      exact hASp2_176 p hp
  refine hCont s183
    (rowConstsStack_of_pres_lt608 hRC hL183 (fun i hi =>
      (hP608_3 i hi).trans ((hOut180 0 608 (by decide) i (by omega) hi).trans
        ((hP608_2 i hi).trans ((hOut174 0 608 (by decide) i (by omega) hi).trans (hP608_1 i hi))))))
    hMidSp
    (by rw [SampleNttLoopDefs.shake128BlockAt_eq_extract]; exact hRate0_183)
    (by rw [SampleNttLoopDefs.shake128BlockAt_eq_extract]; exact hRate1_183)
    (by rw [SampleNttLoopDefs.shake128BlockAt_eq_extract]; exact hRate2_183)
    (fun i h1 h2 => (hP5808_3 i h1 h2).trans ((hOut180 5808 1632 (by decide) i h1 h2).trans
      ((hP5808_2 i h1 h2).trans ((hOut174 5808 1632 (by decide) i h1 h2).trans (hP5808_1 i h1 h2)))))
    (fun i h1 h2 => (hPA_3 i h1 h2).trans ((hOut180 13008 5120 (by decide) i h1 h2).trans
      ((hPA_2 i h1 h2).trans ((hOut174 13008 5120 (by decide) i h1 h2).trans (hPA_1 i h1 h2)))))
    (fun i h1 h2 => (hPCnt_3 i h1 h2).trans ((hOut180 19296 24 (by decide) i h1 h2).trans
      ((hPCnt_2 i h1 h2).trans ((hOut174 19296 24 (by decide) i h1 h2).trans (hPCnt_1 i h1 h2)))))
    (fun i hi hNot => (hPSW_3 i hi hNot).trans ((hSW180 i hi hNot).trans
      ((hPSW_2 i hi hNot).trans ((hSW174 i hi hNot).trans (hPSW_1 i hi hNot)))))

private theorem rej_refill_raw_inv {seed : List (BitVec 8)} {extra cIn : Nat}
    {hws : List (BitVec 16)}
    (hInv : RejSlotClampedInv (CryptoGames.MLKEM.parseRej12Candidates
      (CryptoGames.MLKEM.shake128FirstBlocks seed (extra + 3))) cIn hws) :
    let res := rejChunksFoldPure (CryptoGames.SHA3.shake128BlockAt seed (extra + 3)) 7 cIn hws
    RejSlotRawInv (CryptoGames.MLKEM.parseRej12Candidates
      (CryptoGames.MLKEM.shake128FirstBlocks seed (extra + 4))) res.1 res.2 := by
  have hLen := shake128BlockAt_length seed (extra + 3)
  have hStep := hInv.1.step_chunks (CryptoGames.SHA3.shake128BlockAt seed (extra + 3)) 7 (by omega)
  dsimp only at hStep
  rw [show 24 * 7 = 168 by decide, List.take_of_length_le (by omega),
    ← parseRej12Candidates_shake128FirstBlocks_succ] at hStep
  exact hStep

private theorem step_rejCol_refill
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    {zetasPtr : BitVec 64} {stB : KeccakState}
    {buf stackIn : List (BitVec 8)} {r col cIn : Nat} {hws : List (BitVec 16)}
    (_hr : r < 3) (hcol : col < 3) (hcIn : cIn ≤ 256) (hHwsLen : hws.length = 272)
    (hAbAlign : (ab 0).toNat % 16 = 0)
    (hStackLen : stackIn.length = 25792) (hBufLen : buf.length = 168)
    (hBufSl : (stackIn.drop (20832 + 168 * col)).take 168 = buf)
    (hCntIn : (stackIn.drop (19296 + 8 * col)).take 8 = leBytes64 (BitVec.ofNat 64 cIn))
    (hOutIn : (stackIn.drop (5808 + 544 * col)).take 544 = packHalfwordsLE hws)
    (hCont : ∀ stackOut,
      stackOut.length = 25792 →
      (∀ i, ¬(5808 + 544 * col ≤ i ∧ i < 5808 + 544 * col + 544) →
            ¬(19296 + 8 * col ≤ i ∧ i < 19296 + 8 * col + 8) → stackOut[i]? = stackIn[i]?) →
      let res := rejChunksFoldPure buf 7 cIn hws
      (stackOut.drop (5808 + 544 * col)).take 544 = packHalfwordsLE res.2 →
      (stackOut.drop (19296 + 8 * col)).take 8 = leBytes64 (BitVec.ofNat 64 res.1) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        (if col = 2 then 221 else 183)
        (if col = 2 then b221InArgs (ab 0) (symAddr 20) zetasPtr r stB
                    else b183InArgs (ab 0) (symAddr 20) zetasPtr r (col + 1) stB)
        rs [.init (ab 0) .full stackOut, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      183 (b183InArgs (ab 0) (symAddr 20) zetasPtr r col stB)
      rs [.init (ab 0) .full stackIn, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  have hB183Eq : ∀ c, b183InArgs (ab 0) (symAddr 20) zetasPtr r c stB =
      (b183ExtArgs zetasPtr r c stB).map (ExtVal.eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64)) := by
    intro c; simp [b183InArgs, b183ExtArgs, ExtVal.eval]
  have hB221Eq : b221InArgs (ab 0) (symAddr 20) zetasPtr r stB =
      (b221ExtArgs zetasPtr r stB).map (ExtVal.eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64)) := by
    simp [b221InArgs, b221ExtArgs, ExtVal.eval]
  rw [hB183Eq col]
  have hC3 : col = 0 ∨ col = 1 ∨ col = 2 := by omega
  rcases hC3 with rfl | rfl | rfl <;>
    refine step_rejCol_ext 183 182 186 187 184 185 221 35 7 20832 168 _ cIn
      (by decide) (by decide) hcIn (Or.inl (by decide)) (by decide)
      rejChunkRefill_ok rejShellRefill_ok hHwsLen hAbAlign hStackLen hBufLen hBufSl hCntIn hOutIn
      rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl rfl
      (fun stackOut hOL hOP hOSl hOCnt => by
        have h := hCont stackOut hOL hOP hOSl hOCnt
        simp only [show ((0 : Nat) = 2) = False by decide, show ((1 : Nat) = 2) = False by decide,
          ↓reduceIte, hB183Eq, hB221Eq] at h ⊢
        exact h)

private theorem step_rej3_refill
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    {zetasPtr : BitVec 64} {rho stackIn : List (BitVec 8)} {r extra c0 c1 c2 : Nat}
    {hws0 hws1 hws2 : List (BitVec 16)}
    (hr : r < 3) (hAbAlign : (ab 0).toNat % 16 = 0)
    (hRC : RowConstsStack (ab 0) rho stackIn)
    (hMS : RefillMidSpillsStack (rowKeccakState rho r 0 (extra + 3))
      (rowKeccakState rho r 1 (extra + 3)) (rowKeccakState rho r 2 (extra + 3)) stackIn)
    (hBuf0 : (stackIn.drop 20832).take 168 = CryptoGames.SHA3.shake128BlockAt (rho ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3))
    (hBuf1 : (stackIn.drop 21000).take 168 = CryptoGames.SHA3.shake128BlockAt (rho ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3))
    (hBuf2 : (stackIn.drop 21168).take 168 = CryptoGames.SHA3.shake128BlockAt (rho ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3))
    (hInv0 : RejSlotClampedInv (CryptoGames.MLKEM.parseRej12Candidates
      (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3))) c0 hws0)
    (hInv1 : RejSlotClampedInv (CryptoGames.MLKEM.parseRej12Candidates
      (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3))) c1 hws1)
    (hInv2 : RejSlotClampedInv (CryptoGames.MLKEM.parseRej12Candidates
      (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3))) c2 hws2)
    (hCnt0 : (stackIn.drop 19296).take 8 = leBytes64 (BitVec.ofNat 64 c0))
    (hCnt1 : (stackIn.drop 19304).take 8 = leBytes64 (BitVec.ofNat 64 c1))
    (hCnt2 : (stackIn.drop 19312).take 8 = leBytes64 (BitVec.ofNat 64 c2))
    (hOut0 : (stackIn.drop 5808).take 544 = packHalfwordsLE hws0)
    (hOut1 : (stackIn.drop 6352).take 544 = packHalfwordsLE hws1)
    (hOut2 : (stackIn.drop 6896).take 544 = packHalfwordsLE hws2)
    (hCont : ∀ stackOut (s0 s1 s2 : Nat) (hws0' hws1' hws2' : List (BitVec 16)),
      RowConstsStack (ab 0) rho stackOut →
      RefillMidSpillsStack (rowKeccakState rho r 0 (extra + 3))
        (rowKeccakState rho r 1 (extra + 3)) (rowKeccakState rho r 2 (extra + 3)) stackOut →
      RejSlotRawInv (CryptoGames.MLKEM.parseRej12Candidates
        (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) (extra + 4))) s0 hws0' →
      RejSlotRawInv (CryptoGames.MLKEM.parseRej12Candidates
        (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) (extra + 4))) s1 hws1' →
      RejSlotRawInv (CryptoGames.MLKEM.parseRej12Candidates
        (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) (extra + 4))) s2 hws2' →
      (stackOut.drop 5808).take 544 = packHalfwordsLE hws0' →
      (stackOut.drop 6352).take 544 = packHalfwordsLE hws1' →
      (stackOut.drop 6896).take 544 = packHalfwordsLE hws2' →
      (stackOut.drop 19296).take 8 = leBytes64 (BitVec.ofNat 64 s0) →
      (stackOut.drop 19304).take 8 = leBytes64 (BitVec.ofNat 64 s1) →
      (stackOut.drop 19312).take 8 = leBytes64 (BitVec.ofNat 64 s2) →
      (∀ i, 13008 ≤ i → i < 18128 → stackOut[i]? = stackIn[i]?) →
      (∀ i < 25792, ¬ sampleWritten i → stackOut[i]? = stackIn[i]?) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        221 (b221InArgs (ab 0) (symAddr 20) zetasPtr r (rowKeccakState rho r 2 (extra + 3)))
        rs [.init (ab 0) .full stackOut, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      183 (b183InArgs (ab 0) (symAddr 20) zetasPtr r 0 (rowKeccakState rho r 2 (extra + 3)))
      rs [.init (ab 0) .full stackIn, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  have hL0 := shake128BlockAt_length (rho ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3)
  have hL1 := shake128BlockAt_length (rho ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3)
  have hL2 := shake128BlockAt_length (rho ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3)
  refine step_rejCol_refill (col := 0) hr (by decide) hInv0.sampled_le_256 hInv0.1.1 hAbAlign hRC.len
    hL0 (by simpa using hBuf0) (by simpa using hCnt0) (by simpa using hOut0) ?_
  intro s1 hLS1 hP1; dsimp only; intro hSl0 hC0
  simp only [show ((0 : Nat) = 2) = False by decide, ↓reduceIte, show (0 : Nat) + 1 = 1 by decide]
  refine step_rejCol_refill (col := 1) hr (by decide) hInv1.sampled_le_256 hInv1.1.1 hAbAlign hLS1
    hL1 (by rw [list_slice_eq_of_getElem? (fun j h1 h2 => hP1 j (by omega) (by omega))]; exact hBuf1)
    (by rw [list_slice_eq_of_getElem? (fun j h1 h2 => hP1 j (by omega) (by omega))]; exact hCnt1)
    (by rw [list_slice_eq_of_getElem? (fun j h1 h2 => hP1 j (by omega) (by omega))]; exact hOut1) ?_
  intro s2 hLS2 hP2; dsimp only; intro hSl1 hC1
  simp only [show ((1 : Nat) = 2) = False by decide, ↓reduceIte, show (1 : Nat) + 1 = 2 by decide]
  refine step_rejCol_refill (col := 2) hr (by decide) hInv2.sampled_le_256 hInv2.1.1 hAbAlign hLS2
    hL2 (by rw [list_slice_eq_of_getElem? (fun j h1 h2 => (hP2 j (by omega) (by omega)).trans (hP1 j (by omega) (by omega)))]; exact hBuf2)
    (by rw [list_slice_eq_of_getElem? (fun j h1 h2 => (hP2 j (by omega) (by omega)).trans (hP1 j (by omega) (by omega)))]; exact hCnt2)
    (by rw [list_slice_eq_of_getElem? (fun j h1 h2 => (hP2 j (by omega) (by omega)).trans (hP1 j (by omega) (by omega)))]; exact hOut2) ?_
  intro s3 hLS3 hP3; dsimp only; intro hSl2 hC2; simp only [↓reduceIte]
  have hPAll : ∀ i, ¬(5808 ≤ i ∧ i < 7440) → ¬(19296 ≤ i ∧ i < 19320) → s3[i]? = stackIn[i]? :=
    fun i h1 h2 => (hP3 i (by omega) (by omega)).trans ((hP2 i (by omega) (by omega)).trans (hP1 i (by omega) (by omega)))
  have hMSOut : RefillMidSpillsStack (rowKeccakState rho r 0 (extra + 3))
      (rowKeccakState rho r 1 (extra + 3)) (rowKeccakState rho r 2 (extra + 3)) s3 := by
    refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
    · have : p.1 + 16 ≤ 2400 := by revert p hp; decide
      rw [list_slice_eq_of_getElem? (fun j h1 h2 => hPAll j (by omega) (by omega))]; exact hMS.1 p hp
    · have : p.1 + 16 ≤ 2400 := by revert p hp; decide
      rw [list_slice_eq_of_getElem? (fun j h1 h2 => hPAll j (by omega) (by omega))]; exact hMS.2.1 p hp
    · have : p.1 + 16 ≤ 2400 := by revert p hp; decide
      rw [list_slice_eq_of_getElem? (fun j h1 h2 => hPAll j (by omega) (by omega))]; exact hMS.2.2 p hp
  let res0 := rejChunksFoldPure (CryptoGames.SHA3.shake128BlockAt (rho ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3)) 7 c0 hws0
  let res1 := rejChunksFoldPure (CryptoGames.SHA3.shake128BlockAt (rho ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3)) 7 c1 hws1
  let res2 := rejChunksFoldPure (CryptoGames.SHA3.shake128BlockAt (rho ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3)) 7 c2 hws2
  exact hCont s3 res0.1 res1.1 res2.1 res0.2 res1.2 res2.2
    (rowConstsStack_of_pres_lt608 hRC hLS3 (fun i hi => hPAll i (by omega) (by omega))) hMSOut
    (rej_refill_raw_inv hInv0) (rej_refill_raw_inv hInv1) (rej_refill_raw_inv hInv2)
    (by rw [list_slice_eq_of_getElem? (fun j h1 h2 => (hP3 j (by omega) (by omega)).trans (hP2 j (by omega) (by omega)))]; exact hSl0)
    (by rw [list_slice_eq_of_getElem? (fun j h1 h2 => hP3 j (by omega) (by omega))]; exact hSl1)
    hSl2
    (by rw [list_slice_eq_of_getElem? (fun j h1 h2 => (hP3 j (by omega) (by omega)).trans (hP2 j (by omega) (by omega)))]; exact hC0)
    (by rw [list_slice_eq_of_getElem? (fun j h1 h2 => hP3 j (by omega) (by omega))]; exact hC1)
    hC2
    (fun i h1 h2 => hPAll i (by omega) (by omega))
    (fun i _ hNot => hPAll i (fun h => hNot (by unfold sampleWritten; omega)) (fun h => hNot (by unfold sampleWritten; omega)))


private theorem step_clamp_refill_abstract
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    {zetasPtr : BitVec 64} {stA0 stA1 stB : KeccakState} {rho stackIn : List (BitVec 8)} {r s0 s1 s2 : Nat}
    (hAbAlign : (ab 0).toNat % 16 = 0)
    (hRC : RowConstsStack (ab 0) rho stackIn)
    (hMS : RefillMidSpillsStack stA0 stA1 stB stackIn)
    (hs0Le : s0 ≤ 512) (hs1Le : s1 ≤ 512) (hs2Le : s2 ≤ 512)
    (hCnt0 : (stackIn.drop 19296).take 8 = leBytes64 (BitVec.ofNat 64 s0))
    (hCnt1 : (stackIn.drop 19304).take 8 = leBytes64 (BitVec.ofNat 64 s1))
    (hCnt2 : (stackIn.drop 19312).take 8 = leBytes64 (BitVec.ofNat 64 s2))
    {blk221 blk222 blk223 blk168 : V4Block}
    (hB221 : mlkemV5Decaps768_l1.blocks[221]? = some blk221)
    (hB222 : mlkemV5Decaps768_l1.blocks[222]? = some blk222)
    (hB223 : mlkemV5Decaps768_l1.blocks[223]? = some blk223)
    (hB168 : mlkemV5Decaps768_l1.blocks[168]? = some blk168)
    {cv221 cv222 cv168 : ExtVal}
    {tav221 fav221 tav222 fav222 av223 tav168 fav168 : List ExtVal}
    {eb221 : ExtBuf}
    (hSt221 : stepExtCondBr {} (symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none))
      (allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none)) blk221
      (b221ExtArgs zetasPtr r stB)
      [{ base := ab 0, len := 25792, dq := .full, constBytes := some stackIn, readConst := false,
         chunk16 := some (spillsChunk16 b221ASpills stA0 stA1 stackIn),
         slots := [(19296, .w64, .val (.int .w64 (BitVec.ofNat 64 s0))),
                   (19304, .w64, .val (.int .w64 (BitVec.ofNat 64 s1))),
                   (19312, .w64, .val (.int .w64 (BitVec.ofNat 64 s2)))] }] =
      some (cv221, 169, tav221, 222, fav221, [eb221]))
    (hSt222 : stepExtCondBr {} (symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none))
      (allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none)) blk222 fav221 [eb221] =
      some (cv222, 168, tav222, 223, fav222, [eb221]))
    (hSt223 : stepExtBr {} (symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none))
      (allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none)) blk223 fav222 [eb221] =
      some (169, av223, [eb221]))
    (hSt168 : stepExtCondBr {} (symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none))
      (allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none)) blk168 tav222 [eb221] =
      some (cv168, 86, tav168, 169, fav168, [eb221]))
    (hCvEx : MlKemV5SymEngine.extValIsExact cv221 = true ∧
      MlKemV5SymEngine.extValIsExact cv222 = true ∧
      MlKemV5SymEngine.extValIsExact cv168 = true)
    (hArgs : tav221 = b169ExtArgs zetasPtr r stA0 stA1 stB ∧
      av223 = b169ExtArgs zetasPtr r stA0 stA1 stB ∧
      fav168 = b169ExtArgs zetasPtr r stA0 stA1 stB ∧
      tav168 = b86ExtArgs zetasPtr r)
    (hConds :
      (s2 ≤ 512 → cv221.eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64) = .bool (decide (s2 < 256))) ∧
      (s1 ≤ 512 → cv222.eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64) = .bool (decide (256 ≤ s1))) ∧
      (s0 ≤ 512 → cv168.eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64) = .bool (decide (256 ≤ s0))))
    (hEb221 : eb221.base = ab 0 ∧ eb221.dq = .full ∧ eb221.len = 25792 ∧ eb221.constBytes = some stackIn ∧
      lookupSlot 19296 .w64 eb221.slots = some (.val (.int .w64 (BitVec.ofNat 64 (clampSampled s0)))) ∧
      lookupSlot 19304 .w64 eb221.slots = some (.val (.int .w64 (BitVec.ofNat 64 (clampSampled s1)))) ∧
      lookupSlot 19312 .w64 eb221.slots = some (.val (.int .w64 (BitVec.ofNat 64 (clampSampled s2)))) ∧
      (b169ASpills.all (fun p => allDisjoint eb221.clobbered p.1 16) &&
       b180BSpills.all (fun p => allDisjoint eb221.clobbered p.1 16) &&
       allDisjoint eb221.clobbered 0 608 &&
       allDisjoint eb221.clobbered 5808 1632 &&
       allDisjoint eb221.clobbered 13008 5120 &&
       rangesInSampleWritten eb221.clobbered) = true)
    (hB221Spills : b221BSpills.map (fun p => lookupSlot p.1 .w128 eb221.slots) =
      b221BSpills.map (fun p => some (.val (.v128 (dualLane stB stB p.2)))))
    (hContDone : ∀ stackOut,
      RowConstsStack (ab 0) rho stackOut →
      (∀ i, 5808 ≤ i → i < 7440 → stackOut[i]? = stackIn[i]?) →
      (∀ i, 13008 ≤ i → i < 18128 → stackOut[i]? = stackIn[i]?) →
      (∀ i < 25792, ¬ sampleWritten i → stackOut[i]? = stackIn[i]?) →
      256 ≤ s0 → 256 ≤ s1 → 256 ≤ s2 →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        86 (b86InArgs (ab 0) (symAddr 20) zetasPtr r)
        rs [.init (ab 0) .full stackOut, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem)
    (hContMore : ∀ stackOut,
      RowConstsStack (ab 0) rho stackOut →
      LiveSpillsStack stA0 stA1 stB false stackOut →
      (∀ i, 5808 ≤ i → i < 7440 → stackOut[i]? = stackIn[i]?) →
      (∀ i, 13008 ≤ i → i < 18128 → stackOut[i]? = stackIn[i]?) →
      (∀ i < 25792, ¬ sampleWritten i → stackOut[i]? = stackIn[i]?) →
      (s0 < 256 ∨ s1 < 256 ∨ s2 < 256) →
      (stackOut.drop 19296).take 8 = leBytes64 (BitVec.ofNat 64 (clampSampled s0)) →
      (stackOut.drop 19304).take 8 = leBytes64 (BitVec.ofNat 64 (clampSampled s1)) →
      (stackOut.drop 19312).take 8 = leBytes64 (BitVec.ofNat 64 (clampSampled s2)) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        169 (b169InArgs (ab 0) (symAddr 20) zetasPtr r stA0 stA1 stB)
        rs [.init (ab 0) .full stackOut, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      221 (b221InArgs (ab 0) (symAddr 20) zetasPtr r stB)
      rs [.init (ab 0) .full stackIn, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64
  have hSym : ∀ s a ev, (symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none)) s a = some ev →
      ev.Matches bases (.int .w64 (symAddr s + BitVec.ofInt 64 a)) :=
    symMapOfBase_sound (fun s ev h => by split at h <;> cases h; simp [ExtVal.Matches, bases])
  have hAll : ∀ sl o ev, (allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none)) sl o = some ev →
      ev.Matches bases (.int .w64 (ab sl + BitVec.ofInt 64 o)) :=
    allocaMapOfBase_sound (fun sl ev h => by cases sl with | zero => cases h; simp [ExtVal.Matches, bases] | succ _ => cases h)
  have hB221Eq : b221InArgs (ab 0) (symAddr 20) zetasPtr r stB = (b221ExtArgs zetasPtr r stB).map (ExtVal.eval bases) := by
    simp [b221InArgs, b221ExtArgs, ExtVal.eval, bases]
  have hB169Eq : b169InArgs (ab 0) (symAddr 20) zetasPtr r stA0 stA1 stB =
      (b169ExtArgs zetasPtr r stA0 stA1 stB).map (ExtVal.eval bases) := rfl
  have hB86Eq : b86InArgs (ab 0) (symAddr 20) zetasPtr r = (b86ExtArgs zetasPtr r).map (ExtVal.eval bases) := by
    simp [b86InArgs, b86ExtArgs, ExtVal.eval, bases]
  have hInEx : extEnvAllExact (b221ExtArgs zetasPtr r stB) = true := by
    simp [b221ExtArgs, extEnvAllExact, MlKemV5SymEngine.extValIsExact]
  have hEb0 : ExtBuf.Matches bases
      { base := ab 0, len := 25792, dq := .full, constBytes := some stackIn, readConst := false,
        chunk16 := some (spillsChunk16 b221ASpills stA0 stA1 stackIn),
        slots := [(19296, .w64, .val (.int .w64 (BitVec.ofNat 64 s0))),
                  (19304, .w64, .val (.int .w64 (BitVec.ofNat 64 s1))),
                  (19312, .w64, .val (.int .w64 (BitVec.ofNat 64 s2)))] }
      (.init (ab 0) .full stackIn) := by
    refine ⟨stackIn, rfl, hRC.len, (show 25792 ≤ 2 ^ 64 by decide),
      (fun _ _ _ h _ => by cases h; rfl),
      (fun _ k h hLt _ => by cases h; exact spillsChunk16_spec hMS.2.1 (by rw [hRC.len]; exact hLt)), ?_⟩
    intro off w ev hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
    rcases hMem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨show 19296 + 8 ≤ 25792 by decide, ?_⟩; rw [hCnt0]
      change Val.decodeLE .w64 (Val.encodeLE .w64 (.int .w64 _)) = _; exact Val.decodeLE_encodeLE .w64 rfl
    · refine ⟨show 19304 + 8 ≤ 25792 by decide, ?_⟩; rw [hCnt1]
      change Val.decodeLE .w64 (Val.encodeLE .w64 (.int .w64 _)) = _; exact Val.decodeLE_encodeLE .w64 rfl
    · refine ⟨show 19312 + 8 ≤ 25792 by decide, ?_⟩; rw [hCnt2]
      change Val.decodeLE .w64 (Val.encodeLE .w64 (.int .w64 _)) = _; exact Val.decodeLE_encodeLE .w64 rfl
  have hEx169 : extEnvAllExact (b169ExtArgs zetasPtr r stA0 stA1 stB) = true := by
    simp [b169ExtArgs, extEnvAllExact, MlKemV5SymEngine.extValIsExact]
  have hEx86 : extEnvAllExact (b86ExtArgs zetasPtr r) = true := by
    simp [b86ExtArgs, extEnvAllExact, MlKemV5SymEngine.extValIsExact]
  rcases hCvEx with ⟨hExCv221, hExCv222, hExCv168⟩
  rcases hArgs with ⟨hTav221, hAv223, hFav168, hTav168⟩
  rcases hConds with ⟨hC221, hC222, hC168⟩
  rcases hEb221 with ⟨h221B, h221Dq, h221L, h221Cb, hSl0, hSl1, hSl2, hDisjAll⟩
  simp only [Bool.and_eq_true] at hDisjAll
  rcases hDisjAll with ⟨⟨⟨⟨⟨hD169A, hD180B⟩, hDRC⟩, hD5808⟩, hDA⟩, hDSW⟩
  have hB221Spills' := forall_of_map_eq hB221Spills
  let rcCell : BufCell := .init (symAddr 20) .discarded keccakRcAtom.bytes
  let Stop1 : StepOutcome → BufMem → Prop := fun out m1 =>
    ∃ stackOut, m1 = [.init (ab 0) .full stackOut] ∧
      RowConstsStack (ab 0) rho stackOut ∧
      (∀ i, 5808 ≤ i → i < 7440 → stackOut[i]? = stackIn[i]?) ∧
      (∀ i, 13008 ≤ i → i < 18128 → stackOut[i]? = stackIn[i]?) ∧
      (∀ i < 25792, ¬ sampleWritten i → stackOut[i]? = stackIn[i]?) ∧
      ((out = .jump 86 (b86InArgs (ab 0) (symAddr 20) zetasPtr r) rs ∧ 256 ≤ s0 ∧ 256 ≤ s1 ∧ 256 ≤ s2) ∨
       (out = .jump 169 (b169InArgs (ab 0) (symAddr 20) zetasPtr r stA0 stA1 stB) rs ∧
        LiveSpillsStack stA0 stA1 stB false stackOut ∧
        (s0 < 256 ∨ s1 < 256 ∨ s2 < 256) ∧
        (stackOut.drop 19296).take 8 = leBytes64 (BitVec.ofNat 64 (clampSampled s0)) ∧
        (stackOut.drop 19304).take 8 = leBytes64 (BitVec.ofNat 64 (clampSampled s1)) ∧
        (stackOut.drop 19312).take 8 = leBytes64 (BitVec.ofNat 64 (clampSampled s2))))
  have hExtractCommon : ∀ (m : BufMem), ExtBufsMatch bases [eb221] m →
      ∃ stackOut, m = [.init (ab 0) .full stackOut] ∧
        RowConstsStack (ab 0) rho stackOut ∧
        LiveSpillsStack stA0 stA1 stB false stackOut ∧
        (∀ i, 5808 ≤ i → i < 7440 → stackOut[i]? = stackIn[i]?) ∧
        (∀ i, 13008 ≤ i → i < 18128 → stackOut[i]? = stackIn[i]?) ∧
        (∀ i < 25792, ¬ sampleWritten i → stackOut[i]? = stackIn[i]?) ∧
        (stackOut.drop 19296).take 8 = leBytes64 (BitVec.ofNat 64 (clampSampled s0)) ∧
        (stackOut.drop 19304).take 8 = leBytes64 (BitVec.ofNat 64 (clampSampled s1)) ∧
        (stackOut.drop 19312).take 8 = leBytes64 (BitVec.ofNat 64 (clampSampled s2)) := by
    intro m hM
    rcases extBufsMatch_cons_elim hM with ⟨cOut, rOut, rfl, hMc, hMr⟩
    have := extBufsMatch_nil_elim hMr; subst this
    have hMcCopy := hMc
    rcases hMc with ⟨stackOut, hEq, hOL, _, _, _, _⟩
    rw [h221B, h221Dq] at hEq; subst hEq; rw [h221L] at hOL
    have hLSOut : LiveSpillsStack stA0 stA1 stB false stackOut := by
      refine ⟨fun p hp => ?_, fun p hp => ?_, fun h => by cases h⟩
      · have hD := List.all_eq_true.mp hD169A p hp
        rw [list_slice_eq_of_getElem? (fun j h1 h2 =>
          extBuf_pres_of_disj hMcCopy h221Cb (by rw [h221L]; exact hRC.len) (fun _ => allDisjoint_single_of_range hD h1 h2))]
        exact hMS.1 p hp
      · rcases b169BSpills_mem_split hp with h180 | h221
        · have hD := List.all_eq_true.mp hD180B p h180
          rw [list_slice_eq_of_getElem? (fun j h1 h2 =>
            extBuf_pres_of_disj hMcCopy h221Cb (by rw [h221L]; exact hRC.len) (fun _ => allDisjoint_single_of_range hD h1 h2))]
          exact hMS.2.2 p h180
        · exact (hMcCopy.get_slot128 (hB221Spills' p h221)).2
    exact ⟨stackOut, rfl,
      rowConstsStack_of_pres_lt608 hRC hOL (fun i hi =>
        extBuf_pres_of_disj hMcCopy h221Cb (by rw [h221L]; exact hRC.len) (fun _ => allDisjoint_single_of_range hDRC (by omega) hi)),
      hLSOut,
      fun i h1 h2 => extBuf_pres_of_disj hMcCopy h221Cb (by rw [h221L]; exact hRC.len) (fun _ => allDisjoint_single_of_range hD5808 h1 h2),
      fun i h1 h2 => extBuf_pres_of_disj hMcCopy h221Cb (by rw [h221L]; exact hRC.len) (fun _ => allDisjoint_single_of_range hDA h1 h2),
      fun i _ hNot => extBuf_pres_of_disj hMcCopy h221Cb (by rw [h221L]; exact hRC.len) (fun _ => allDisjoint_of_rangesInSampleWritten hDSW hNot),
      (hMcCopy.get_slot64 hSl0).2, (hMcCopy.get_slot64 hSl1).2, (hMcCopy.get_slot64 hSl2).2⟩
  have hCondOf : ∀ {cv : ExtVal} {cond : Bool}, MlKemV5SymEngine.extValIsExact cv = true →
      cv.eval bases = .bool cond → ∀ v, cv.Matches bases v → v = .bool cond := by
    intro cv cond hEx hEv v hM; rw [← hEv, ExtVal.eq_eval_of_matches hEx hM]
  have hArgsEq : ∀ {sargs : List ExtVal} {args : List Val},
      extEnvAllExact sargs = true → ExtEnvMatches bases sargs args → args = sargs.map (ExtVal.eval bases) := by
    intro sargs args hEx hM; exact MlKemV5SymEngine.extEnvMatches_eq_map_eval hEx hM
  rw [hB221Eq]
  refine bufReaches_trans (bufReaches_append_right [rcCell] (m := [.init (ab 0) .full stackIn]) (Stop := Stop1) ?_) ?_
  · refine MlKemV5SymEngine.bufReaches_condBr_of_stepExtOpsFast_rel (bases := bases) (cond := decide (s2 < 256)) hB221
      (fun _ => hAbAlign) (fun i eb h => by match i with | 0 => cases h; rfl | _ + 1 => simp at h)
      hSym hAll hSt221 (hCondOf hExCv221 (hC221 hs2Le))
      (MlKemV5SymEngine.extEnvMatches_map_eval hInEx) (extBufsMatch_cons hEb0 (extBufsMatch_nil _)) ?_
    intro tArgs221 fArgs221 m221 hT221 hF221 hM221
    by_cases hs2 : s2 < 256
    · simp only [hs2, decide_true, ↓reduceIte]
      rw [hTav221] at hT221; rw [hArgsEq hEx169 hT221, ← hB169Eq]
      rcases hExtractCommon m221 hM221 with ⟨stackOut, rfl, hRCO, hLSO, hP5, hPA, hPSW, hC0, hC1, hC2⟩
      exact .done _ _ _ _ ⟨stackOut, rfl, hRCO, hP5, hPA, hPSW, Or.inr ⟨rfl, hLSO, Or.inr (Or.inr hs2), hC0, hC1, hC2⟩⟩
    · simp only [hs2, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine MlKemV5SymEngine.bufReaches_condBr_of_stepExtOpsFast_rel (bases := bases) (cond := decide (256 ≤ s1)) hB222
        (fun _ => hAbAlign) (fun i eb h => by match i with | 0 => cases h; exact h221B | _ + 1 => simp at h)
        hSym hAll hSt222 (hCondOf hExCv222 (hC222 hs1Le)) hF221 hM221 ?_
      intro tArgs222 fArgs222 m222 hT222 hF222 hM222
      by_cases hs1 : 256 ≤ s1
      · simp only [hs1, decide_true, ↓reduceIte]
        refine MlKemV5SymEngine.bufReaches_condBr_of_stepExtOpsFast_rel (bases := bases) (cond := decide (256 ≤ s0)) hB168
          (fun _ => hAbAlign) (fun i eb h => by match i with | 0 => cases h; exact h221B | _ + 1 => simp at h)
          hSym hAll hSt168 (hCondOf hExCv168 (hC168 hs0Le)) hT222 hM222 ?_
        intro tArgs168 fArgs168 m168 hT168 hF168 hM168
        rcases hExtractCommon m168 hM168 with ⟨stackOut, rfl, hRCO, hLSO, hP5, hPA, hPSW, hC0, hC1, hC2⟩
        by_cases hs0 : 256 ≤ s0
        · simp only [hs0, decide_true, ↓reduceIte]
          rw [hTav168] at hT168; rw [hArgsEq hEx86 hT168, ← hB86Eq]
          exact .done _ _ _ _ ⟨stackOut, rfl, hRCO, hP5, hPA, hPSW, Or.inl ⟨rfl, hs0, hs1, by omega⟩⟩
        · simp only [hs0, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [hFav168] at hF168; rw [hArgsEq hEx169 hF168, ← hB169Eq]
          exact .done _ _ _ _ ⟨stackOut, rfl, hRCO, hP5, hPA, hPSW, Or.inr ⟨rfl, hLSO, Or.inl (by omega), hC0, hC1, hC2⟩⟩
      · simp only [hs1, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine MlKemV5SymEngine.bufReaches_br_of_stepExtOpsFast_rel (bases := bases) hB223 (fun _ => hAbAlign)
          (fun i eb h => by match i with | 0 => cases h; exact h221B | _ + 1 => simp at h)
          hSym hAll hSt223 hF222 hM222 ?_
        intro a223 m223 hA223 hM223
        rw [hAv223] at hA223; rw [hArgsEq hEx169 hA223, ← hB169Eq]
        rcases hExtractCommon m223 hM223 with ⟨stackOut, rfl, hRCO, hLSO, hP5, hPA, hPSW, hC0, hC1, hC2⟩
        exact .done _ _ _ _ ⟨stackOut, rfl, hRCO, hP5, hPA, hPSW, Or.inr ⟨rfl, hLSO, Or.inr (Or.inl (by omega)), hC0, hC1, hC2⟩⟩
  · intro out m' ⟨m1, hM', stackOut, hM1, hRCO, hP5, hPA, hPSW, hBranch⟩
    subst hM' hM1
    rcases hBranch with ⟨rfl, hs0, hs1, hs2⟩ | ⟨rfl, hLSO, hLt, hC0, hC1, hC2⟩
    · exact hContDone stackOut hRCO hP5 hPA hPSW hs0 hs1 hs2
    · exact hContMore stackOut hRCO hLSO hP5 hPA hPSW hLt hC0 hC1 hC2

private theorem step_clamp_refill
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    {zetasPtr : BitVec 64} {rho stackIn : List (BitVec 8)} {r extra s0 s1 s2 : Nat}
    {hws0 hws1 hws2 : List (BitVec 16)}
    (_hr : r < 3)
    (hAbAlign : (ab 0).toNat % 16 = 0)
    (hRC : RowConstsStack (ab 0) rho stackIn)
    (hMS : RefillMidSpillsStack (rowKeccakState rho r 0 (extra + 3))
      (rowKeccakState rho r 1 (extra + 3)) (rowKeccakState rho r 2 (extra + 3)) stackIn)
    (hInv0 : RejSlotRawInv (CryptoGames.MLKEM.parseRej12Candidates
      (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) (extra + 4))) s0 hws0)
    (hInv1 : RejSlotRawInv (CryptoGames.MLKEM.parseRej12Candidates
      (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) (extra + 4))) s1 hws1)
    (hInv2 : RejSlotRawInv (CryptoGames.MLKEM.parseRej12Candidates
      (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) (extra + 4))) s2 hws2)
    (hCnt0 : (stackIn.drop 19296).take 8 = leBytes64 (BitVec.ofNat 64 s0))
    (hCnt1 : (stackIn.drop 19304).take 8 = leBytes64 (BitVec.ofNat 64 s1))
    (hCnt2 : (stackIn.drop 19312).take 8 = leBytes64 (BitVec.ofNat 64 s2))
    (hContDone : ∀ stackOut,
      RowConstsStack (ab 0) rho stackOut →
      (∀ i, 5808 ≤ i → i < 7440 → stackOut[i]? = stackIn[i]?) →
      (∀ i, 13008 ≤ i → i < 18128 → stackOut[i]? = stackIn[i]?) →
      (∀ i < 25792, ¬ sampleWritten i → stackOut[i]? = stackIn[i]?) →
      RejSlotClampedInv (CryptoGames.MLKEM.parseRej12Candidates
        (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) (extra + 4))) 256 hws0 →
      RejSlotClampedInv (CryptoGames.MLKEM.parseRej12Candidates
        (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) (extra + 4))) 256 hws1 →
      RejSlotClampedInv (CryptoGames.MLKEM.parseRej12Candidates
        (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) (extra + 4))) 256 hws2 →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        86 (b86InArgs (ab 0) (symAddr 20) zetasPtr r)
        rs [.init (ab 0) .full stackOut, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem)
    (hContMore : ∀ stackOut,
      RowConstsStack (ab 0) rho stackOut →
      LiveSpillsStack (rowKeccakState rho r 0 (extra + 3))
        (rowKeccakState rho r 1 (extra + 3)) (rowKeccakState rho r 2 (extra + 3)) false stackOut →
      (∀ i, 5808 ≤ i → i < 7440 → stackOut[i]? = stackIn[i]?) →
      (∀ i, 13008 ≤ i → i < 18128 → stackOut[i]? = stackIn[i]?) →
      (∀ i < 25792, ¬ sampleWritten i → stackOut[i]? = stackIn[i]?) →
      (clampSampled s0 < 256 ∨ clampSampled s1 < 256 ∨ clampSampled s2 < 256) →
      RejSlotClampedInv (CryptoGames.MLKEM.parseRej12Candidates
        (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) (extra + 4))) (clampSampled s0) hws0 →
      RejSlotClampedInv (CryptoGames.MLKEM.parseRej12Candidates
        (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) (extra + 4))) (clampSampled s1) hws1 →
      RejSlotClampedInv (CryptoGames.MLKEM.parseRej12Candidates
        (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) (extra + 4))) (clampSampled s2) hws2 →
      (stackOut.drop 19296).take 8 = leBytes64 (BitVec.ofNat 64 (clampSampled s0)) →
      (stackOut.drop 19304).take 8 = leBytes64 (BitVec.ofNat 64 (clampSampled s1)) →
      (stackOut.drop 19312).take 8 = leBytes64 (BitVec.ofNat 64 (clampSampled s2)) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        169 (b169InArgs (ab 0) (symAddr 20) zetasPtr r
          (rowKeccakState rho r 0 (extra + 3)) (rowKeccakState rho r 1 (extra + 3)) (rowKeccakState rho r 2 (extra + 3)))
        rs [.init (ab 0) .full stackOut, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      221 (b221InArgs (ab 0) (symAddr 20) zetasPtr r (rowKeccakState rho r 2 (extra + 3)))
      rs [.init (ab 0) .full stackIn, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  generalize rowKeccakState rho r 0 (extra + 3) = st0 at hMS hContMore ⊢
  generalize rowKeccakState rho r 1 (extra + 3) = st1 at hMS hContMore ⊢
  generalize rowKeccakState rho r 2 (extra + 3) = st2 at hMS hContMore ⊢
  have hCl0 := hInv0.clamp; have hCl1 := hInv1.clamp; have hCl2 := hInv2.clamp
  have hs0Le : s0 ≤ 512 := by rcases hInv0.2.1 with ⟨h1, _⟩ | ⟨_, h2, _⟩ <;> omega
  have hs1Le : s1 ≤ 512 := by rcases hInv1.2.1 with ⟨h1, _⟩ | ⟨_, h2, _⟩ <;> omega
  have hs2Le : s2 ≤ 512 := by rcases hInv2.2.1 with ⟨h1, _⟩ | ⟨_, h2, _⟩ <;> omega
  have hSt221 := stepExtCondBr_clamp3 (ecfg := {})
    (symMap := symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none))
    (allMap := allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none))
    (blk := mlkemV5Decaps768_l1.blocks[221]?.get (by decide))
    (senv := (b221ExtArgs zetasPtr r st2).reverse)
    (eb0 := [{ base := ab 0, len := 25792, dq := .full, constBytes := some stackIn, readConst := false,
               chunk16 := some (spillsChunk16 b221ASpills st0 st1 stackIn),
               slots := [(19296, .w64, .val (.int .w64 (BitVec.ofNat 64 s0))),
                         (19304, .w64, .val (.int .w64 (BitVec.ofNat 64 s1))),
                         (19312, .w64, .val (.int .w64 (BitVec.ofNat 64 s2)))] }])
    rfl rfl (congrArg ExtVal.val (clampSelect_eq hs0Le).2)
    rfl (congrArg ExtVal.val (clampSelect_eq hs1Le).2)
    rfl (congrArg ExtVal.val (clampSelect_eq hs2Le).2)
    rfl
  rw [List.reverse_reverse] at hSt221
  refine step_clamp_refill_abstract hAbAlign hRC hMS hs0Le hs1Le hs2Le hCnt0 hCnt1 hCnt2
    rfl rfl rfl rfl hSt221 rfl rfl rfl
    ⟨rfl, rfl, rfl⟩
    ⟨by simp only [b169ExtArgs, spillsChunk16, b221ASpills, List.find?, List.map, MlKemV5SymEngine.extEnvGet,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, BitVec.or_self]; rfl,
     by simp only [b169ExtArgs, spillsChunk16, b221ASpills, List.find?, BitVec.or_self]; rfl,
     by simp only [b169ExtArgs, spillsChunk16, b221ASpills, List.find?, BitVec.or_self]; rfl,
     rfl⟩
    ⟨?_, ?_, ?_⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by simp only [b221BSpills, List.map, lookupSlot, BitVec.or_self]; rfl)
    (fun stackOut hRCO hP5 hPA hPSW hs0 hs1 hs2 => by
      have hEq0 : clampSampled s0 = 256 := by unfold clampSampled; split <;> omega
      have hEq1 : clampSampled s1 = 256 := by unfold clampSampled; split <;> omega
      have hEq2 : clampSampled s2 = 256 := by unfold clampSampled; split <;> omega
      rw [hEq0] at hCl0; rw [hEq1] at hCl1; rw [hEq2] at hCl2
      exact hContDone stackOut hRCO hP5 hPA hPSW hCl0 hCl1 hCl2)
    (fun stackOut hRCO hLSO hP5 hPA hPSW hLt hC0 hC1 hC2 => by
      have hLtCl : clampSampled s0 < 256 ∨ clampSampled s1 < 256 ∨ clampSampled s2 < 256 := by
        unfold clampSampled; rcases hLt with h | h | h
        · left; split <;> omega
        · right; left; split <;> omega
        · right; right; split <;> omega
      exact hContMore stackOut hRCO hLSO hP5 hPA hPSW hLtCl hCl0 hCl1 hCl2 hC0 hC1 hC2)
  · intro hs2
    simp only [ExtVal.eval, MlKemV5SymEngine.extEnvGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, evalCorePureOp, evalCmpPred, Val.asInt, Val.asBool, dite_true, BitVec.ule]
    rw [show (256#64).toNat = 256 from rfl, clampCond_lt256_eq hs2]
  · intro hs1
    simp only [ExtVal.eval, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, evalCorePureOp, evalCmpPred, Val.asInt, dite_true, BitVec.ule]
    have hToNat : (BitVec.ofNat 64 s1).toNat = s1 := by simp; omega
    rw [show (256#64).toNat = 256 from rfl, hToNat]
  · intro hs0
    have hToNat : (BitVec.ofNat 64 s0).toNat = s0 := by simp; omega
    simp only [ExtVal.eval, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, evalCorePureOp, evalBinOp, evalCmpPred, Val.asInt, Val.asBool, dite_true, BitVec.ule]
    have h1 := bv64_uge255_and_ne255_iff (w := BitVec.ofNat 64 s0) (by omega)
    rw [show (255#64).toNat = 255 from rfl, h1, hToNat]

private theorem step_refill_loop_aux
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    {zetasPtr : BitVec 64} {rho : List (BitVec 8)} {r w : Nat}
    (hr : r < 3)
    (hAbAlign : (ab 0).toNat % 16 = 0)
    (hW0 : 256 ≤ (CryptoGames.MLKEM.parseRej12Candidates
      (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) (w + 3))).length)
    (hW1 : 256 ≤ (CryptoGames.MLKEM.parseRej12Candidates
      (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) (w + 3))).length)
    (hW2 : 256 ≤ (CryptoGames.MLKEM.parseRej12Candidates
      (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) (w + 3))).length) :
    ∀ fuel extra (stackIn : List (BitVec 8)) (c0 c1 c2 : Nat) (hws0 hws1 hws2 : List (BitVec 16)),
      extra + fuel = w →
      RowConstsStack (ab 0) rho stackIn →
      LiveSpillsStack (rowKeccakState rho r 0 (extra + 2))
        (rowKeccakState rho r 1 (extra + 2)) (rowKeccakState rho r 2 (extra + 2)) false stackIn →
      (c0 < 256 ∨ c1 < 256 ∨ c2 < 256) →
      RejSlotClampedInv (CryptoGames.MLKEM.parseRej12Candidates
        (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3))) c0 hws0 →
      RejSlotClampedInv (CryptoGames.MLKEM.parseRej12Candidates
        (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3))) c1 hws1 →
      RejSlotClampedInv (CryptoGames.MLKEM.parseRej12Candidates
        (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3))) c2 hws2 →
      (stackIn.drop 5808).take 544 = packHalfwordsLE hws0 →
      (stackIn.drop 6352).take 544 = packHalfwordsLE hws1 →
      (stackIn.drop 6896).take 544 = packHalfwordsLE hws2 →
      (stackIn.drop 19296).take 8 = leBytes64 (BitVec.ofNat 64 c0) →
      (stackIn.drop 19304).take 8 = leBytes64 (BitVec.ofNat 64 c1) →
      (stackIn.drop 19312).take 8 = leBytes64 (BitVec.ofNat 64 c2) →
      (∀ stackOut (extraOut : Nat) (hws0' hws1' hws2' : List (BitVec 16)),
        RowConstsStack (ab 0) rho stackOut →
        RejSlotClampedInv (CryptoGames.MLKEM.parseRej12Candidates
          (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) (extraOut + 3))) 256 hws0' →
        RejSlotClampedInv (CryptoGames.MLKEM.parseRej12Candidates
          (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) (extraOut + 3))) 256 hws1' →
        RejSlotClampedInv (CryptoGames.MLKEM.parseRej12Candidates
          (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) (extraOut + 3))) 256 hws2' →
        (stackOut.drop 5808).take 544 = packHalfwordsLE hws0' →
        (stackOut.drop 6352).take 544 = packHalfwordsLE hws1' →
        (stackOut.drop 6896).take 544 = packHalfwordsLE hws2' →
        (∀ i, 13008 ≤ i → i < 18128 → stackOut[i]? = stackIn[i]?) →
        (∀ i < 25792, ¬ sampleWritten i → stackOut[i]? = stackIn[i]?) →
        BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
          86 (b86InArgs (ab 0) (symAddr 20) zetasPtr r)
          rs [.init (ab 0) .full stackOut, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        169 (b169InArgs (ab 0) (symAddr 20) zetasPtr r
          (rowKeccakState rho r 0 (extra + 2))
          (rowKeccakState rho r 1 (extra + 2))
          (rowKeccakState rho r 2 (extra + 2)))
        rs [.init (ab 0) .full stackIn, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  intro fuel
  induction fuel with
  | zero =>
      intro extra stackIn c0 c1 c2 hws0 hws1 hws2 hEq _ _ hMore hI0 hI1 hI2 _ _ _ _ _ _ _
      have hExW : extra = w := by omega
      subst hExW
      exfalso
      rcases hMore with h0 | h1 | h2
      · exact absurd (hI0.lt256_iff.mp h0) (by omega)
      · exact absurd (hI1.lt256_iff.mp h1) (by omega)
      · exact absurd (hI2.lt256_iff.mp h2) (by omega)
  | succ fuel' ih =>
      intro extra stackIn c0 c1 c2 hws0 hws1 hws2 hEq hRC hLS _ hI0 hI1 hI2
        hOut0 hOut1 hOut2 hCnt0 hCnt1 hCnt2 hCont
      have hSlPres : ∀ {sA sB : List (BitVec 8)} {off len : Nat},
          (∀ j < len, sB[off + j]? = sA[off + j]?) →
          (sB.drop off).take len = (sA.drop off).take len := by
        intro sA sB off len hP; apply List.ext_getElem?; intro j
        by_cases hj : j < len
        · simp only [List.getElem?_take_of_lt hj, List.getElem?_drop]; exact hP j hj
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
      refine step_refill_squeeze hr hAbAlign hRC hLS ?_
      intro s1 hRC1 hMS1 hR0 hR1 hR2 hP58_1 hPA_1 hPCnt_1 hPSW_1
      refine step_rej3_refill hr hAbAlign hRC1 hMS1 hR0 hR1 hR2 hI0 hI1 hI2
        (by rw [hSlPres (fun j hj => hPCnt_1 _ (by omega) (by omega))]; exact hCnt0)
        (by rw [hSlPres (fun j hj => hPCnt_1 _ (by omega) (by omega))]; exact hCnt1)
        (by rw [hSlPres (fun j hj => hPCnt_1 _ (by omega) (by omega))]; exact hCnt2)
        (by rw [hSlPres (fun j hj => hP58_1 _ (by omega) (by omega))]; exact hOut0)
        (by rw [hSlPres (fun j hj => hP58_1 _ (by omega) (by omega))]; exact hOut1)
        (by rw [hSlPres (fun j hj => hP58_1 _ (by omega) (by omega))]; exact hOut2) ?_
      intro s2 raw0 raw1 raw2 hws0' hws1' hws2' hRC2 hMS2 hRaw0 hRaw1 hRaw2
        hOut0_2 hOut1_2 hOut2_2 hCnt0_2 hCnt1_2 hCnt2_2 hPA_2 hPSW_2
      refine step_clamp_refill hr hAbAlign hRC2 hMS2 hRaw0 hRaw1 hRaw2 hCnt0_2 hCnt1_2 hCnt2_2 ?_ ?_
      · intro s3 hRC3 hP58_3 hPA_3 hPSW_3 hCl0 hCl1 hCl2
        exact hCont s3 (extra + 1) hws0' hws1' hws2' hRC3 hCl0 hCl1 hCl2
          (by rw [hSlPres (fun j hj => hP58_3 _ (by omega) (by omega))]; exact hOut0_2)
          (by rw [hSlPres (fun j hj => hP58_3 _ (by omega) (by omega))]; exact hOut1_2)
          (by rw [hSlPres (fun j hj => hP58_3 _ (by omega) (by omega))]; exact hOut2_2)
          (fun i h1 h2 => (hPA_3 i h1 h2).trans ((hPA_2 i h1 h2).trans (hPA_1 i h1 h2)))
          (fun i hi hNot => (hPSW_3 i hi hNot).trans ((hPSW_2 i hi hNot).trans (hPSW_1 i hi hNot)))
      · intro s3 hRC3 hLS3 hP58_3 hPA_3 hPSW_3 hMore3 hCl0 hCl1 hCl2 hCnt0_3 hCnt1_3 hCnt2_3
        refine ih (extra + 1) s3 (clampSampled raw0) (clampSampled raw1) (clampSampled raw2)
          hws0' hws1' hws2' (by omega) hRC3 hLS3 hMore3 hCl0 hCl1 hCl2
          (by rw [hSlPres (fun j hj => hP58_3 _ (by omega) (by omega))]; exact hOut0_2)
          (by rw [hSlPres (fun j hj => hP58_3 _ (by omega) (by omega))]; exact hOut1_2)
          (by rw [hSlPres (fun j hj => hP58_3 _ (by omega) (by omega))]; exact hOut2_2)
          hCnt0_3 hCnt1_3 hCnt2_3 ?_
        intro stackOut extraOut hws0'' hws1'' hws2'' hRCO hCl0O hCl1O hCl2O hO0 hO1 hO2 hPAO hPSWO
        exact hCont stackOut extraOut hws0'' hws1'' hws2'' hRCO hCl0O hCl1O hCl2O hO0 hO1 hO2
          (fun i h1 h2 => (hPAO i h1 h2).trans ((hPA_3 i h1 h2).trans ((hPA_2 i h1 h2).trans (hPA_1 i h1 h2))))
          (fun i hi hNot => (hPSWO i hi hNot).trans ((hPSW_3 i hi hNot).trans ((hPSW_2 i hi hNot).trans (hPSW_1 i hi hNot))))

private def extRowSymMap : SymId → Int → Option ExtVal :=
  symMapOfBase (fun | 20 => some (.ptr 1 0) | _ => none)

private def extRowAllocaMap : AllocaId → Int → Option ExtVal :=
  allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none)

private def copySrcChunk (c j : Nat) : Nat := (5808 + 544 * c) / 16 + j

private def copyOutSlotsOk (dstBase : Nat) (f : Nat → BitVec 128) (eb : ExtBuf) : Prop :=
  ∀ c < 3, ∀ j < 32,
    lookupSlot (dstBase + 512 * c + 16 * j) .w128 eb.slots =
      some (.val (.v128 (f (copySrcChunk c j))))

private theorem slice512_of_chunks32 {sIn sOut : List (BitVec 8)} {srcOff dstOff : Nat}
    (_hSrcFit : srcOff + 512 ≤ sIn.length) (_hDstFit : dstOff + 512 ≤ sOut.length)
    (hCh : ∀ j < 32, (sOut.drop (dstOff + 16 * j)).take 16 = (sIn.drop (srcOff + 16 * j)).take 16) :
    (sOut.drop dstOff).take 512 = (sIn.drop srcOff).take 512 := by
  apply List.ext_getElem?; intro k
  by_cases hk : k < 512
  · simp only [List.getElem?_take_of_lt hk, List.getElem?_drop]
    have h1 := congrArg (fun l => l[k % 16]?) (hCh (k / 16) (by omega))
    simp only [List.getElem?_take_of_lt (by omega : k % 16 < 16), List.getElem?_drop,
      show dstOff + 16 * (k / 16) + k % 16 = dstOff + k by omega,
      show srcOff + 16 * (k / 16) + k % 16 = srcOff + k by omega] at h1
    exact h1
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

private theorem step_row_copy_case {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {rs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    {zetasPtr : BitVec 64} {rho stackIn : List (BitVec 8)} (r : Nat) (hr : r < 3)
    (hAbAlign : (ab 0).toNat % 16 = 0) (hRC : RowConstsStack (ab 0) rho stackIn)
    {sargs87 sargs88 : List ExtVal} {eb87 eb88 ebOut : ExtBuf} {cv : ExtVal} {tSArgs eSArgs : List ExtVal}
    {blk86 blk87 blk88 : V4Block}
    (hBlk86 : mlkemV5Decaps768_l1.blocks[86]? = some blk86)
    (hBlk87 : mlkemV5Decaps768_l1.blocks[87]? = some blk87)
    (hBlk88 : mlkemV5Decaps768_l1.blocks[88]? = some blk88)
    (hB86 : stepExtBr {} extRowSymMap extRowAllocaMap blk86 (b86ExtArgs zetasPtr r)
      [{ base := ab 0, len := 25792, dq := .full, constBytes := some stackIn, readConst := false,
         chunk16 := some (copyChunk16Fn stackIn), slots := [(240, .w64, .ptr 0 13520)] }] =
      some (87, sargs87, [eb87]))
    (hB87 : stepExtBr {} extRowSymMap extRowAllocaMap blk87 sargs87 [eb87] =
      some (88, sargs88, [eb88]))
    (hB88 : stepExtCondBr {} extRowSymMap extRowAllocaMap blk88 sargs88 [eb88] =
      some (cv, 224, tSArgs, 89, eSArgs, [ebOut]))
    (hBase87 : eb87.base = ab 0) (hBase88 : eb88.base = ab 0) (hBaseOut : ebOut.base = ab 0)
    (hLenOut : ebOut.len = 25792) (hDqOut : ebOut.dq = .full) (hCbOut : ebOut.constBytes = some stackIn)
    (hEx87 : extEnvAllExact sargs87 = true) (hEx88 : extEnvAllExact sargs88 = true)
    (hExT : extEnvAllExact tSArgs = true) (hExE : extEnvAllExact eSArgs = true)
    (hCond : cv = .val (.bool (decide (r = 2))))
    (hNext : (if r = 2 then tSArgs else eSArgs).map (ExtVal.eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64)) =
      if r = 2 then decaps768B224Args (ab 0) zetasPtr
      else decaps768B89Args (ab 0) (symAddr 20) zetasPtr (r + 1))
    (hSlots : copyOutSlotsOk (13520 + 1536 * r) (copyChunk16Fn stackIn) ebOut)
    (hClob : ebOut.clobbered.all (fun p =>
      Nat.ble (13520 + 1536 * r) p.1 && Nat.ble (p.1 + p.2) (13520 + 1536 * (r + 1))) = true)
    (hCont : ∀ stackOut,
      RowConstsStack (ab 0) rho stackOut →
      (∀ c < 3, (stackOut.drop (13520 + 1536 * r + 512 * c)).take 512 =
        (stackIn.drop (5808 + 544 * c)).take 512) →
      (∀ i, ¬(13520 + 1536 * r ≤ i ∧ i < 13520 + 1536 * (r + 1)) → stackOut[i]? = stackIn[i]?) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        (if r = 2 then 224 else 89)
        (if r = 2 then decaps768B224Args (ab 0) zetasPtr
                  else decaps768B89Args (ab 0) (symAddr 20) zetasPtr (r + 1))
        rs [.init (ab 0) .full stackOut, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      86 (b86InArgs (ab 0) (symAddr 20) zetasPtr r)
      rs [.init (ab 0) .full stackIn, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64
  have hSym : ∀ s a ev, extRowSymMap s a = some ev →
      ev.Matches bases (.int .w64 (symAddr s + BitVec.ofInt 64 a)) :=
    symMapOfBase_sound (fun s ev h => by unfold extRowSymMap at *; split at h <;> cases h; simp [ExtVal.Matches, bases])
  have hAll : ∀ sl o ev, extRowAllocaMap sl o = some ev →
      ev.Matches bases (.int .w64 (ab sl + BitVec.ofInt 64 o)) :=
    allocaMapOfBase_sound (fun sl ev h => by cases sl with | zero => cases h; simp [ExtVal.Matches, bases] | succ _ => cases h)
  have hEb0 : ExtBuf.Matches bases
      { base := ab 0, len := 25792, dq := .full, constBytes := some stackIn, readConst := false,
        chunk16 := some (copyChunk16Fn stackIn), slots := [(240, .w64, .ptr 0 13520)] }
      (.init (ab 0) .full stackIn) := by
    refine ⟨stackIn, rfl, hRC.len, (show 25792 ≤ 2 ^ 64 by decide), fun _ _ _ h _ => by cases h; rfl,
      fun _ k h hLt _ => by cases h; have := hRC.len; exact copyChunk16Fn_spec (by dsimp at hLt; omega), ?_⟩
    intro off w ev hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
    rcases hMem with ⟨rfl, rfl, rfl⟩
    refine ⟨by show 240 + 8 ≤ 25792; decide, ?_⟩
    rw [hRC.c240]; change Val.decodeLE .w64 (Val.encodeLE .w64 (.int .w64 (ab 0 + 13520#64))) = _
    exact Val.decodeLE_encodeLE .w64 rfl
  have hB86Eq : b86InArgs (ab 0) (symAddr 20) zetasPtr r = (b86ExtArgs zetasPtr r).map (ExtVal.eval bases) := by
    simp [b86InArgs, b86ExtArgs, ExtVal.eval, bases]
  let Stop1 : StepOutcome → BufMem → Prop := fun out m1 =>
    ∃ stackOut, out = .jump (if r = 2 then 224 else 89)
        (if r = 2 then decaps768B224Args (ab 0) zetasPtr
                  else decaps768B89Args (ab 0) (symAddr 20) zetasPtr (r + 1)) rs ∧
      m1 = [.init (ab 0) .full stackOut] ∧
      RowConstsStack (ab 0) rho stackOut ∧
      (∀ c < 3, (stackOut.drop (13520 + 1536 * r + 512 * c)).take 512 =
        (stackIn.drop (5808 + 544 * c)).take 512) ∧
      (∀ i, ¬(13520 + 1536 * r ≤ i ∧ i < 13520 + 1536 * (r + 1)) → stackOut[i]? = stackIn[i]?)
  refine bufReaches_trans (bufReaches_append_right [.init (symAddr 20) .discarded keccakRcAtom.bytes]
      (m := [.init (ab 0) .full stackIn]) (Stop := Stop1) ?_) ?_
  · rw [hB86Eq]
    refine bufReaches_br_of_stepExtOpsFast (bases := bases) hBlk86 (fun _ => hAbAlign)
      (fun i eb h => by match i with | 0 => cases h; rfl | _ + 1 => simp at h)
      hSym hAll (by simp [b86ExtArgs, extEnvAllExact, extValIsExact]) hEx87 hB86 (extBufsMatch_cons hEb0 (extBufsMatch_nil _)) ?_
    intro m87 hM87
    refine bufReaches_br_of_stepExtOpsFast (bases := bases) hBlk87 (fun _ => hAbAlign)
      (fun i eb h => by match i with | 0 => cases h; exact hBase87 | _ + 1 => simp at h)
      hSym hAll hEx87 hEx88 hB87 hM87 ?_
    intro m88 hM88
    refine bufReaches_condBr_of_stepExtOpsFast (bases := bases) (cond := decide (r = 2)) hBlk88
      (fun _ => hAbAlign) (fun i eb h => by match i with | 0 => cases h; exact hBase88 | _ + 1 => simp at h)
      hSym hAll hEx88 hExT hExE hB88 (by rw [hCond]; rfl) (by rw [hCond]; rfl) hM88 ?_
    intro mOut hMOut
    rcases extBufsMatch_cons_elim hMOut with ⟨cOut, restOut, rfl, hMcOut, hMrOut⟩
    have := extBufsMatch_nil_elim hMrOut; subst this
    rcases hMcOut with ⟨stackOut, hEqC, hOutLen, _, hConstOut, _, hSlotsOut⟩
    rw [hBaseOut, hDqOut] at hEqC; subst hEqC
    rw [hLenOut] at hOutLen
    have hInLen := hRC.len
    have hPresOut : ∀ i, ¬(13520 + 1536 * r ≤ i ∧ i < 13520 + 1536 * (r + 1)) → stackOut[i]? = stackIn[i]? := by
      intro i hOut
      by_cases hi : i < 25792
      · have hDisj : allDisjoint ebOut.clobbered i 1 = true := by
          simp only [allDisjoint, List.all_eq_true]
          intro p hp
          have hB := List.all_eq_true.mp hClob p hp
          simp only [Bool.and_eq_true, Nat.ble_eq] at hB
          simp only [disjointRange, Bool.or_eq_true, Nat.ble_eq]; omega
        have hSl := hConstOut stackIn i 1 hCbOut hDisj
        have h1 := congrArg (fun l => l[0]?) hSl
        simpa [List.getElem?_take_of_lt, List.getElem?_drop] using h1
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    have hRCOut := rowConstsStack_of_pres_lt608 hRC hOutLen (fun i hi => hPresOut i (by omega))
    have hRows : ∀ c < 3, (stackOut.drop (13520 + 1536 * r + 512 * c)).take 512 =
        (stackIn.drop (5808 + 544 * c)).take 512 := by
      intro c hc
      refine slice512_of_chunks32 (by omega) (by omega) fun j hj => ?_
      have hLk := hSlots c hc j hj
      have ⟨_, hDec⟩ := hSlotsOut _ _ _ (MlKemV5SymEngine.lookupSlot_mem hLk)
      have hSlLen : ((stackOut.drop (13520 + 1536 * r + 512 * c + 16 * j)).take 16).length = 16 := by simp; omega
      have hEq16 := (Val.encodeLE_decodeLE .w128 hSlLen).symm.trans (congrArg (Val.encodeLE .w128) hDec)
      rw [hEq16, ← copyChunk16Fn_spec (by simp [copySrcChunk]; omega)]
      simp only [copySrcChunk, show 16 * ((5808 + 544 * c) / 16 + j) = 5808 + 544 * c + 16 * j by omega]
    by_cases hr2 : r = 2
    · subst hr2; simp only [Stop1, decide_true, ↓reduceIte] at hNext ⊢; rw [hNext]
      exact .done _ _ _ _ ⟨stackOut, rfl, rfl, hRCOut, hRows, hPresOut⟩
    · simp only [Stop1, hr2, decide_false, Bool.false_eq_true, ↓reduceIte] at hNext ⊢; rw [hNext]
      exact .done _ _ _ _ ⟨stackOut, rfl, rfl, hRCOut, hRows, hPresOut⟩
  · intro out m' ⟨m1, hM', stackOut, hJ, hM1, hRCO, hRows, hPres⟩
    subst hM' hJ hM1
    exact hCont stackOut hRCO hRows hPres

private def conjRange (P : Nat → Prop) : Nat → Prop
  | 0 => True
  | n + 1 => P n ∧ conjRange P n

private theorem forall_lt_of_conjRange {P : Nat → Prop} : ∀ n, conjRange P n → ∀ j < n, P j
  | 0, _, _, hj => by omega
  | n + 1, ⟨hN, hR⟩, j, hj => by
      by_cases hEq : j = n
      · subst hEq; exact hN
      · exact forall_lt_of_conjRange n hR j (by omega)

private def stepLogCondBr (ecfg : ExtCfg) (stackLen : Nat)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (rd : Nat → MemW → Nat → Option ExtVal) (blk : V4Block)
    (sargs : List ExtVal) (wlog : List WriteEntry) :
    Option (ExtVal × BlockId × List ExtVal × BlockId × List ExtVal × List WriteEntry) :=
  match blk.term with
  | .condBr cv tb ta eb ea =>
      match stepLogOpsFE ecfg stackLen symMap allocaMap rd blk.ops (DChunkEnv.ofArgs sargs) wlog with
      | none => none
      | some (fe', wlog') =>
          some (extEnvGetFE fe' cv, tb, ta.map (extEnvGetFE fe'), eb, ea.map (extEnvGetFE fe'), wlog')
  | _ => none

private theorem bufReaches_condBr_of_stepLogCondBr {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64} {rs : RegEnv}
    {Stop : StepOutcome → BufMem → Prop}
    {ecfg : ExtCfg} {bases : Nat → BitVec 64} {stackLen : Nat}
    {symMap : SymId → Int → Option ExtVal} {allocaMap : AllocaId → Int → Option ExtVal}
    {rd : Nat → MemW → Nat → Option ExtVal}
    {b tb eb : BlockId} {blk : V4Block} {sargs tSArgs eSArgs : List ExtVal} {cv : ExtVal}
    {wlog wlog' : List WriteEntry} {stack0 : List (BitVec 8)} {mTail : BufMem} {cond : Bool}
    (hBlk : mlkemV5Decaps768_l1.blocks[b]? = some blk)
    (hAlign : ecfg.align0 = true → (bases 0).toNat % 16 = 0)
    (hLen0 : stack0.length = stackLen) (hBnd0 : stackLen ≤ 2 ^ 64)
    (hSym : ∀ s addend ev, symMap s addend = some ev → ev.Matches bases (.int .w64 (symAddr s + BitVec.ofInt 64 addend)))
    (hAlloca : ∀ slot off ev, allocaMap slot off = some ev → ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)))
    (hRd0 : ∀ w off ev, rd 0 w off = some ev → off + w.bytes ≤ stackLen ∧ Val.decodeLE w ((stack0.drop off).take w.bytes) = ev.eval bases)
    (hRdTail : ∀ bi w off ev, rd (bi + 1) w off = some ev → ∃ c, mTail[bi]? = some c ∧ c.read (bases (bi + 1) + BitVec.ofNat 64 off) w = some (ev.eval bases))
    (hEx : extEnvAllExact sargs.reverse = true)
    (hVal0 : wlogValid stackLen wlog = true)
    (hStep : stepLogCondBr ecfg stackLen symMap allocaMap rd blk sargs wlog = some (cv, tb, tSArgs, eb, eSArgs, wlog'))
    (hCond : cv.eval bases = .bool cond)
    (hCont : wlogValid stackLen wlog' = true →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        (if cond then tb else eb) ((if cond then tSArgs else eSArgs).map (ExtVal.eval bases)) rs
        (.init (bases 0) .full (applyWritesRev bases stack0 wlog') :: mTail) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      b (sargs.map (ExtVal.eval bases)) rs
      (.init (bases 0) .full (applyWritesRev bases stack0 wlog) :: mTail) arm64BufRawSem := by
  unfold stepLogCondBr at hStep
  cases hTerm : blk.term with
  | condBr cVar tBlk tVars eBlk eVars =>
      rw [hTerm] at hStep
      cases hOpsFE : stepLogOpsFE ecfg stackLen symMap allocaMap rd blk.ops (DChunkEnv.ofArgs sargs) wlog with
      | none => simp [hOpsFE] at hStep
      | some p =>
          rcases p with ⟨fe', wlog''⟩
          simp only [hOpsFE, Option.some.injEq, Prod.mk.injEq] at hStep
          rcases hStep with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          have hEqOps := stepLogOpsFE_eq (ecfg := ecfg) (stackLen := stackLen) (symMap := symMap)
            (allocaMap := allocaMap) (rd := rd) blk.ops (DChunkEnv.toList_ofArgs sargs) (wlog := wlog)
          rw [hOpsFE] at hEqOps
          cases hOps : MlKemV5SymEngine.stepLogOps ecfg stackLen symMap allocaMap rd blk.ops sargs.reverse wlog with
          | none => rw [hOps] at hEqOps; exact False.elim hEqOps
          | some p2 =>
              rcases p2 with ⟨senv', wlog2⟩
              rw [hOps] at hEqOps; rcases hEqOps with ⟨hE', rfl⟩
              have hOpsFast : stepLogOpsFast ecfg stackLen symMap allocaMap rd blk.ops sargs.reverse wlog = some (senv', wlog'') := by
                rw [MlKemV5SymEngine.stepLogOpsFast_eq]; exact hOps
              have hCvEq : extEnvGetFE fe' cVar = MlKemV5SymEngine.extEnvGet senv' cVar := extEnvGetFE_eq hE' cVar
              have hMapT : tVars.map (extEnvGetFE fe') = tVars.map (MlKemV5SymEngine.extEnvGet senv') :=
                List.map_congr_left fun v _ => extEnvGetFE_eq hE' v
              have hMapE : eVars.map (extEnvGetFE fe') = eVars.map (MlKemV5SymEngine.extEnvGet senv') :=
                List.map_congr_left fun v _ => extEnvGetFE_eq hE' v
              rw [hCvEq] at hCond
              rw [hMapT, hMapE] at hCont
              refine BufReaches.step_blk_eq hBlk (promoteBlock_empty_ops b blk) ?_
              rw [hTerm, ← List.map_reverse, ← List.append_nil (blk.ops.map PromotedOp.orig)]
              refine MlKemV5SymEngine.bufFuncMReaches_of_stepLogOpsFast hAlign hLen0 hBnd0 hSym hAlloca
                hRd0 hRdTail hEx hVal0 hOpsFast ?_
              intro hVal'
              simp only [evalPromotedOps, evalPromotedTerm]
              have hEnvC : envGet (senv'.map (ExtVal.eval bases)) cVar = .bool cond := by
                have hMap : envGetList (senv'.map (ExtVal.eval bases)) [cVar] =
                    ([cVar].map (MlKemV5SymEngine.extEnvGet senv')).map (ExtVal.eval bases) :=
                  envGetList_extMap ..
                simp only [envGetList, List.map, List.cons.injEq, and_true] at hMap
                rw [hMap, hCond]
              rw [hEnvC]
              cases cond <;> simp only [Bool.false_eq_true, ↓reduceIte, envGetList_extMap] <;>
                exact .ret (by simpa using hCont hVal')
  | br _ _ | ret _ | switch _ _ _ | tailCall _ _ | tailCallInd _ _ | unreachable => simp [hTerm] at hStep

private def rdRowCopy (stackIn : List (BitVec 8)) (bi : Nat) (w : MemW) (off : Nat) : Option ExtVal :=
  match bi, w with
  | 0, .w64 => if Nat.beq off 240 then some (.ptr 0 13520) else none
  | 0, .w128 =>
      if Nat.ble 5808 off && Nat.ble (off + 16) 7440 && Nat.beq (Nat.land off 15) 0 then
        some (.val (.v128 (copyChunk16Fn stackIn (Nat.shiftRight off 4))))
      else none
  | _, _ => none

private theorem rdRowCopy_sound {ab0 rcBase : BitVec 64} {rho stackIn : List (BitVec 8)}
    (hRC : RowConstsStack ab0 rho stackIn) :
    ∀ w off ev, rdRowCopy stackIn 0 w off = some ev →
      off + w.bytes ≤ 25792 ∧ Val.decodeLE w ((stackIn.drop off).take w.bytes) =
        ev.eval (fun | 0 => ab0 | 1 => rcBase | _ => 0#64) := by
  intro w off ev h
  cases w with
  | w64 =>
      simp only [rdRowCopy] at h
      split at h
      · rename_i hBeq
        have h240 : off = 240 := Nat.eq_of_beq_eq_true hBeq
        subst h240; cases h
        refine ⟨by decide, ?_⟩
        rw [hRC.c240]; change Val.decodeLE .w64 (Val.encodeLE .w64 (.int .w64 (ab0 + 13520#64))) = _
        exact Val.decodeLE_encodeLE .w64 rfl
      · cases h
  | w128 =>
      simp only [rdRowCopy] at h
      split at h
      · rename_i hC
        cases h
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq,
          show Nat.land off 15 = off % 16 from Nat.and_two_pow_sub_one_eq_mod off 4] at hC
        have hShr : Nat.shiftRight off 4 = off / 16 := Nat.shiftRight_eq_div_pow off 4
        have hLen := hRC.len
        refine ⟨by simp [MemW.bytes]; omega, ?_⟩
        have hSpec := copyChunk16Fn_spec (stack := stackIn) (k := off / 16) (by omega)
        rw [show 16 * (off / 16) = off by omega] at hSpec
        rw [hShr, hSpec]
        exact Val.decodeLE_encodeLE .w128 rfl
      · cases h
  | w8 | w16 | w32 => cases h

private def stepLogCondBrT (ecfg : ExtCfg) (stackLen : Nat)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (rd : Nat → MemW → Nat → Option ExtVal) (blk : V4Block)
    (sargs : List ExtVal) (wlog : List WriteEntry)
    (wt : MlKemV5SymEngine.NatTrie WriteEntry) (al : Bool) :
    Option (ExtVal × BlockId × List ExtVal × BlockId × List ExtVal × List WriteEntry × MlKemV5SymEngine.NatTrie WriteEntry × Bool) :=
  match blk.term with
  | .condBr cv tb ta eb ea =>
      match stepLogOpsFET ecfg stackLen symMap allocaMap rd blk.ops (DChunkEnv.ofArgs sargs) wlog wt al with
      | none => none
      | some (fe', wlog', wt', al') =>
          some (extEnvGetFE fe' cv, tb, ta.map (extEnvGetFE fe'), eb, ea.map (extEnvGetFE fe'), wlog', wt', al')
  | _ => none

private theorem stepLogCondBrT_eq {ecfg : ExtCfg} {stackLen : Nat}
    {symMap : SymId → Int → Option ExtVal} {allocaMap : AllocaId → Int → Option ExtVal}
    {rd : Nat → MemW → Nat → Option ExtVal} {blk : V4Block}
    {sargs : List ExtVal} {wlog : List WriteEntry}
    {wt : MlKemV5SymEngine.NatTrie WriteEntry} {al : Bool}
    (hAl : al = dWlogAllAligned8 wlog) (hWt : al = true → wt = dWlogToTrie wlog) :
    match stepLogCondBrT ecfg stackLen symMap allocaMap rd blk sargs wlog wt al,
          stepLogCondBr ecfg stackLen symMap allocaMap rd blk sargs wlog with
    | none, none => True
    | some (cv1, tb1, ts1, eb1, es1, wl1, wt1, al1), some (cv2, tb2, ts2, eb2, es2, wl2) =>
        cv1 = cv2 ∧ tb1 = tb2 ∧ ts1 = ts2 ∧ eb1 = eb2 ∧ es1 = es2 ∧ wl1 = wl2 ∧
        al1 = dWlogAllAligned8 wl1 ∧ (al1 = true → wt1 = dWlogToTrie wl1)
    | _, _ => False := by
  unfold stepLogCondBrT stepLogCondBr
  cases blk.term with
  | condBr cv tb ta eb ea =>
      have hOps := stepLogOpsFET_eq (ecfg := ecfg) (stackLen := stackLen) (symMap := symMap)
        (allocaMap := allocaMap) (rd := rd) blk.ops (fe := DChunkEnv.ofArgs sargs) hAl hWt
      cases hA : stepLogOpsFET ecfg stackLen symMap allocaMap rd blk.ops (DChunkEnv.ofArgs sargs) wlog wt al <;>
        cases hB : stepLogOpsFE ecfg stackLen symMap allocaMap rd blk.ops (DChunkEnv.ofArgs sargs) wlog <;>
        simp only [hA, hB] at hOps
      · trivial
      · rename_i p1 p2; rcases p1 with ⟨fe1, wl1, wt1, al1⟩; rcases p2 with ⟨fe2, wl2⟩
        rcases hOps with ⟨rfl, rfl, hAl1, hWt1⟩
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hAl1, hWt1⟩
  | _ => trivial

private def evalRowCopy (zetasPtr : BitVec 64) (r : Nat) (stackIn : List (BitVec 8)) :=
  let rd := rdRowCopy stackIn
  match mlkemV5Decaps768_l1.blocks[86]?, mlkemV5Decaps768_l1.blocks[87]?, mlkemV5Decaps768_l1.blocks[88]? with
  | some blk86, some blk87, some blk88 =>
      match stepLogBrT {} 25792 extRowSymMap extRowAllocaMap rd blk86 (b86ExtArgs zetasPtr r) [] .empty true with
      | some (87, s87, wl87, wt87, al87) =>
          match stepLogBrT {} 25792 extRowSymMap extRowAllocaMap rd blk87 s87 wl87 wt87 al87 with
          | some (88, s88, wl88, wt88, al88) =>
              match stepLogCondBrT {} 25792 extRowSymMap extRowAllocaMap rd blk88 s88 wl88 wt88 al88 with
              | some (cv, 224, tSArgs, 89, eSArgs, wlOut, wtOut, alOut) =>
                  if alOut then
                    some (extEnvAllExact s87.reverse, extEnvAllExact s88.reverse,
                      cv, (if r = 2 then tSArgs else eSArgs),
                      wlOut.all (fun e =>
                        Nat.beq (Nat.land e.off 15) 0 && (e.w == MemW.w128) &&
                        Nat.ble (13520 + 1536 * r) e.off && Nat.ble (e.off + 16) (13520 + 1536 * (r + 1))),
                      (List.range 3).map fun c =>
                        (List.range 32).map fun j => dLookupWlogTrie (13520 + 1536 * r + 512 * c + 16 * j) .w128 wtOut)
                  else none
              | _ => none
          | _ => none
      | _ => none
  | _, _, _ => none

private theorem step_row_copy_of_eval {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {rs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    {zetasPtr : BitVec 64} {rho stackIn : List (BitVec 8)} (r : Nat) (hr : r < 3)
    (hAbAlign : (ab 0).toNat % 16 = 0) (hRC : RowConstsStack (ab 0) rho stackIn)
    {nextSArgs : List ExtVal}
    (hEval : evalRowCopy zetasPtr r stackIn =
      some (true, true, .val (.bool (decide (r = 2))), nextSArgs, true,
        (List.range 3).map fun c =>
          (List.range 32).map fun j =>
            some (.val (.v128 (copyChunk16Fn stackIn (copySrcChunk c j))))))
    (hNext : nextSArgs.map (ExtVal.eval (fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64)) =
      if r = 2 then decaps768B224Args (ab 0) zetasPtr
      else decaps768B89Args (ab 0) (symAddr 20) zetasPtr (r + 1))
    (hCont : ∀ stackOut,
      RowConstsStack (ab 0) rho stackOut →
      (∀ c < 3, (stackOut.drop (13520 + 1536 * r + 512 * c)).take 512 =
        (stackIn.drop (5808 + 544 * c)).take 512) →
      (∀ i, ¬(13520 + 1536 * r ≤ i ∧ i < 13520 + 1536 * (r + 1)) → stackOut[i]? = stackIn[i]?) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        (if r = 2 then 224 else 89)
        (if r = 2 then decaps768B224Args (ab 0) zetasPtr
                  else decaps768B89Args (ab 0) (symAddr 20) zetasPtr (r + 1))
        rs [.init (ab 0) .full stackOut, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      86 (b86InArgs (ab 0) (symAddr 20) zetasPtr r)
      rs [.init (ab 0) .full stackIn, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  unfold evalRowCopy at hEval
  cases h86 : mlkemV5Decaps768_l1.blocks[86]? with
  | none => simp [h86] at hEval
  | some blk86 =>
  cases h87 : mlkemV5Decaps768_l1.blocks[87]? with
  | none => simp [h86, h87] at hEval
  | some blk87 =>
  cases h88 : mlkemV5Decaps768_l1.blocks[88]? with
  | none => simp [h86, h87, h88] at hEval
  | some blk88 =>
  simp only [h86, h87, h88] at hEval
  cases hS86T : stepLogBrT {} 25792 extRowSymMap extRowAllocaMap (rdRowCopy stackIn) blk86 (b86ExtArgs zetasPtr r) [] .empty true with
  | none => simp [hS86T] at hEval
  | some p86 =>
  rcases p86 with ⟨b86', s87, wl87, wt87, al87⟩
  by_cases hb87 : b86' = 87
  · subst hb87
    simp only [hS86T] at hEval
    have hEq86 := stepLogBrT_eq (ecfg := {}) (stackLen := 25792) (symMap := extRowSymMap)
      (allocaMap := extRowAllocaMap) (rd := rdRowCopy stackIn) (blk := blk86)
      (sargs := b86ExtArgs zetasPtr r) (wlog := []) (wt := .empty) (al := true) rfl (fun _ => rfl)
    rw [hS86T] at hEq86
    cases hS86 : stepLogBr {} 25792 extRowSymMap extRowAllocaMap (rdRowCopy stackIn) blk86 (b86ExtArgs zetasPtr r) [] with
    | none => rw [hS86] at hEq86; exact False.elim hEq86
    | some q86 =>
    rcases q86 with ⟨_, _, _⟩; rw [hS86] at hEq86; rcases hEq86 with ⟨rfl, rfl, rfl, hAl87, hWt87⟩
    cases hS87T : stepLogBrT {} 25792 extRowSymMap extRowAllocaMap (rdRowCopy stackIn) blk87 s87 wl87 wt87 al87 with
    | none => simp [hS87T] at hEval
    | some p87 =>
    rcases p87 with ⟨b87', s88, wl88, wt88, al88⟩
    by_cases hb88 : b87' = 88
    · subst hb88
      simp only [hS87T] at hEval
      have hEq87 := stepLogBrT_eq (ecfg := {}) (stackLen := 25792) (symMap := extRowSymMap)
        (allocaMap := extRowAllocaMap) (rd := rdRowCopy stackIn) (blk := blk87)
        (sargs := s87) hAl87 hWt87
      rw [hS87T] at hEq87
      cases hS87 : stepLogBr {} 25792 extRowSymMap extRowAllocaMap (rdRowCopy stackIn) blk87 s87 wl87 with
      | none => rw [hS87] at hEq87; exact False.elim hEq87
      | some q87 =>
      rcases q87 with ⟨_, _, _⟩; rw [hS87] at hEq87; rcases hEq87 with ⟨rfl, rfl, rfl, hAl88, hWt88⟩
      cases hS88T : stepLogCondBrT {} 25792 extRowSymMap extRowAllocaMap (rdRowCopy stackIn) blk88 s88 wl88 wt88 al88 with
      | none => simp [hS88T] at hEval
      | some p88 =>
      rcases p88 with ⟨cv, bT, tSArgs, bE, eSArgs, wlOut, wtOut, alOut⟩
      by_cases hbT : bT = 224
      · subst hbT
        by_cases hbE : bE = 89
        · subst hbE
          simp only [hS88T] at hEval
          have hEq88 := stepLogCondBrT_eq (ecfg := {}) (stackLen := 25792) (symMap := extRowSymMap)
            (allocaMap := extRowAllocaMap) (rd := rdRowCopy stackIn) (blk := blk88)
            (sargs := s88) hAl88 hWt88
          rw [hS88T] at hEq88
          cases hS88 : stepLogCondBr {} 25792 extRowSymMap extRowAllocaMap (rdRowCopy stackIn) blk88 s88 wl88 with
          | none => rw [hS88] at hEq88; exact False.elim hEq88
          | some q88 =>
          rcases q88 with ⟨_, _, _, _, _, _⟩; rw [hS88] at hEq88
          rcases hEq88 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, hAlOut, hWtOut⟩
          split at hEval; swap; · cases hEval
          rename_i hAlOutT
          have hWtOutEq : wtOut = dWlogToTrie wlOut := hWtOut hAlOutT
          subst hWtOutEq
          have hAlOutW : dWlogAllAligned8 wlOut = true := hAlOut.symm.trans hAlOutT
          simp only [Option.some.injEq, Prod.mk.injEq] at hEval
          rcases hEval with ⟨hEx87, hEx88, hCond, hNextRaw, hAllWr, hSlotsEq⟩
          let bases : Nat → BitVec 64 := fun | 0 => ab 0 | 1 => symAddr 20 | _ => 0#64
          have hSym : ∀ s a ev, extRowSymMap s a = some ev →
              ev.Matches bases (.int .w64 (symAddr s + BitVec.ofInt 64 a)) :=
            symMapOfBase_sound (fun s ev h => by unfold extRowSymMap at *; split at h <;> cases h; simp [ExtVal.Matches, bases])
          have hAll : ∀ sl o ev, extRowAllocaMap sl o = some ev →
              ev.Matches bases (.int .w64 (ab sl + BitVec.ofInt 64 o)) :=
            allocaMapOfBase_sound (fun sl ev h => by cases sl with | zero => cases h; simp [ExtVal.Matches, bases] | succ _ => cases h)
          have hRd0 := rdRowCopy_sound (ab0 := ab 0) (rcBase := symAddr 20) hRC
          have hRdTail : ∀ bi w off ev, rdRowCopy stackIn (bi + 1) w off = some ev →
              ∃ c, ([BufCell.init (symAddr 20) .discarded keccakRcAtom.bytes])[bi]? = some c ∧
                c.read (bases (bi + 1) + BitVec.ofNat 64 off) w = some (ev.eval bases) :=
            fun _ _ _ _ h => by cases h
          have hB86Eq' : b86InArgs (ab 0) (symAddr 20) zetasPtr r = (b86ExtArgs zetasPtr r).map (ExtVal.eval bases) := by
            simp [b86InArgs, b86ExtArgs, ExtVal.eval, bases]
          rw [hB86Eq']
          refine bufReaches_br_of_stepLogBr (bases := bases) (stack0 := stackIn) (wlog := [])
            (mTail := [.init (symAddr 20) .discarded keccakRcAtom.bytes])
            h86 (fun _ => hAbAlign) hRC.len (by decide) hSym hAll hRd0 hRdTail
            (by simp [b86ExtArgs, extEnvAllExact, extValIsExact]) rfl hS86 ?_
          intro hVal87
          refine bufReaches_br_of_stepLogBr (bases := bases) (stack0 := stackIn)
            (mTail := [.init (symAddr 20) .discarded keccakRcAtom.bytes])
            h87 (fun _ => hAbAlign) hRC.len (by decide) hSym hAll hRd0 hRdTail
            hEx87 hVal87 hS87 ?_
          intro hVal88
          refine bufReaches_condBr_of_stepLogCondBr (bases := bases) (stack0 := stackIn)
            (mTail := [.init (symAddr 20) .discarded keccakRcAtom.bytes]) (cond := decide (r = 2))
            h88 (fun _ => hAbAlign) hRC.len (by decide) hSym hAll hRd0 hRdTail
            hEx88 hVal88 hS88 (by rw [hCond]; rfl) ?_
          intro hValOut
          have hValLen : wlogValid stackIn.length wlOut = true := by rw [hRC.len]; exact hValOut
          have hOutLen : (applyWritesRev bases stackIn wlOut).length = 25792 := by
            rw [applyWritesRev_length bases stackIn wlOut hValLen, hRC.len]
          have hPresOut : ∀ i, ¬(13520 + 1536 * r ≤ i ∧ i < 13520 + 1536 * (r + 1)) →
              (applyWritesRev bases stackIn wlOut)[i]? = stackIn[i]? := by
            intro i hOut
            apply applyWritesRev_getElem?_outside bases stackIn wlOut hValLen
            simp only [wlogDisjoint, List.all_eq_true]
            intro e he
            have hE := List.all_eq_true.mp hAllWr e he
            simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hE
            rw [hE.1.1.2]
            simp only [disjointRange, MemW.bytes, Bool.or_eq_true, Nat.ble_eq]; omega
          have hRCOut := rowConstsStack_of_pres_lt608 hRC hOutLen (fun i hi => hPresOut i (by omega))
          have hRows : ∀ c < 3, ((applyWritesRev bases stackIn wlOut).drop (13520 + 1536 * r + 512 * c)).take 512 =
              (stackIn.drop (5808 + 544 * c)).take 512 := by
            intro c hc
            have hcRow := forall_of_map_eq hSlotsEq c (List.mem_range.mpr hc)
            have hInLen := hRC.len
            refine slice512_of_chunks32 (by omega) (by omega) fun j hj => ?_
            have hTr := forall_of_map_eq hcRow j (List.mem_range.mpr hj)
            have hLk : lookupWlog (13520 + 1536 * r + 512 * c + 16 * j) .w128 wlOut =
                some (.val (.v128 (copyChunk16Fn stackIn (copySrcChunk c j)))) := by
              rw [← dLookupWlogTrie_eq (13520 + 1536 * r + 512 * c + 16 * j) (by omega) .w128 (Or.inr rfl) wlOut hAlOutW]
              exact hTr
            have hSl := applyWritesRev_slot128 (bases := bases) hValLen hLk
            rw [hSl]
            change Val.encodeLE .w128 (.v128 (copyChunk16Fn stackIn (copySrcChunk c j))) = _
            have hSpec := copyChunk16Fn_spec (stack := stackIn) (k := copySrcChunk c j) (by simp [copySrcChunk]; omega)
            rw [← hSpec]
            simp only [copySrcChunk, show 16 * ((5808 + 544 * c) / 16 + j) = 5808 + 544 * c + 16 * j by omega]
          by_cases hr2 : r = 2
          · simp only [hr2, ↓reduceIte] at hNextRaw hNext
            simp only [hr2, decide_true, ↓reduceIte]
            rw [hNextRaw, hNext]
            simpa only [hr2, ↓reduceIte, bases] using hCont _ hRCOut hRows hPresOut
          · simp only [hr2, ↓reduceIte] at hNextRaw hNext
            simp only [hr2, decide_false, Bool.false_eq_true, ↓reduceIte]
            rw [hNextRaw, hNext]
            simpa only [hr2, ↓reduceIte, bases] using hCont _ hRCOut hRows hPresOut
        · simp [hS88T, hbE] at hEval
      · simp [hS88T, hbT] at hEval
    · simp [hS87T, hb88] at hEval
  · simp [hS86T, hb87] at hEval

private def rowCopyNextSArgs (zetasPtr : BitVec 64) (r : Nat) : List ExtVal :=
  if r = 2 then [.val (.int .w64 zetasPtr), .ptr 0 25856]
  else decaps768B89ExtArgs zetasPtr (r + 1)

section
set_option maxRecDepth 8192
private theorem evalRowCopy_ok (zetasPtr : BitVec 64) (r : Nat) (hr : r < 3) (stackIn : List (BitVec 8)) :
    evalRowCopy zetasPtr r stackIn =
      some (true, true, .val (.bool (decide (r = 2))), rowCopyNextSArgs zetasPtr r, true,
        (List.range 3).map fun c =>
          (List.range 32).map fun j =>
            some (.val (.v128 (copyChunk16Fn stackIn (copySrcChunk c j))))) := by
  have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr3 with rfl | rfl | rfl <;> (change _ = _; rfl_kernel)
end

private theorem step_row_copy
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    {zetasPtr : BitVec 64} {rho stackIn : List (BitVec 8)} {r : Nat}
    (hr : r < 3)
    (hAbAlign : (ab 0).toNat % 16 = 0)
    (hRC : RowConstsStack (ab 0) rho stackIn)
    (hCont : ∀ stackOut,
      RowConstsStack (ab 0) rho stackOut →
      (∀ c < 3, (stackOut.drop (13520 + 1536 * r + 512 * c)).take 512 =
        (stackIn.drop (5808 + 544 * c)).take 512) →
      (∀ i, ¬(13520 + 1536 * r ≤ i ∧ i < 13520 + 1536 * (r + 1)) → stackOut[i]? = stackIn[i]?) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        (if r = 2 then 224 else 89)
        (if r = 2 then decaps768B224Args (ab 0) zetasPtr
                  else decaps768B89Args (ab 0) (symAddr 20) zetasPtr (r + 1))
        rs [.init (ab 0) .full stackOut, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      86 (b86InArgs (ab 0) (symAddr 20) zetasPtr r)
      rs [.init (ab 0) .full stackIn, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  refine step_row_copy_of_eval r hr hAbAlign hRC (evalRowCopy_ok zetasPtr r hr stackIn) ?_ hCont
  by_cases hr2 : r = 2
  · subst hr2; simp [rowCopyNextSArgs, decaps768B224Args, ExtVal.eval]
  · simp [rowCopyNextSArgs, hr2, decaps768B89Args]


end Section5

/-! ## Section 6: Row Composition, `Poly16` Spec Bridge, & Exported Theorem `decaps768V5_sample_ok` -/

section Section6

private theorem parseRej12Candidates_lt_q (bs : List (BitVec 8)) :
    ∀ x ∈ CryptoGames.MLKEM.parseRej12Candidates bs, x < 3329 := by
  intro x hx
  simp only [CryptoGames.MLKEM.parseRej12Candidates, List.mem_flatten, List.mem_map,
    List.mem_range] at hx
  rcases hx with ⟨_, ⟨t, _, rfl⟩, hx⟩
  simp only [List.mem_append] at hx
  rcases hx with h1 | h2
  · split at h1 <;> simp_all [mlkemQ]
  · split at h2 <;> simp_all [mlkemQ]

private theorem sampleNtt_eq_sampleNttAt {seed34 : List (BitVec 8)} {extra : Nat}
    (hge : 256 ≤ (CryptoGames.MLKEM.parseRej12Candidates
      (CryptoGames.MLKEM.shake128FirstBlocks seed34 (extra + 3))).length) :
    sampleNtt seed34 =
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.sampleNttAt seed34 extra := by
  refine LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.sampler_eq_sampleNttAt ?_ hge
  intro s h
  simp only [sampleNtt, h, ↓reduceDIte,
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.sampleNttAt]

private theorem sampleMatrixWith_getD_3_false {rho : List (BitVec 8)} (hrho : rho.length = 32)
    {r c : Nat} (hr : r < 3) (hc : c < 3) :
    ((sampleMatrixWith sampleNtt 3 rho false).getD r #[]).getD c CryptoGames.MLKEM.zeroPoly =
      sampleNtt (rho ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 c]) := by
  unfold sampleMatrixWith
  simp [Array.getD, List.take_of_length_le (by omega : rho.length ≤ 32), hr, hc]

private theorem samplePoly_of_clamped256 {rho : List (BitVec 8)} {r c extra : Nat}
    {hws : List (BitVec 16)}
    (hrho : rho.length = 32) (hr : r < 3) (hc : c < 3)
    (hCl : RejSlotClampedInv (CryptoGames.MLKEM.parseRej12Candidates
      (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 c]) (extra + 3)))
      256 hws) :
    let p := bytesToPoly16 ((packHalfwordsLE hws).take 512)
    poly16ToBytes p = (packHalfwordsLE hws).take 512 ∧
    p.size = 256 ∧
    PolyBounded16 4095 p ∧
    PolyRepresents p (((sampleMatrixWith sampleNtt 3 rho false).getD r #[]).getD c CryptoGames.MLKEM.zeroPoly) := by
  let seed34 := rho ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 c]
  let cands := CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks seed34 (extra + 3))
  let p := bytesToPoly16 ((packHalfwordsLE hws).take 512)
  have hBytesLen : ((packHalfwordsLE hws).take 512).length = 512 := by
    simp [hCl.1.1]
  have hSer : poly16ToBytes p = (packHalfwordsLE hws).take 512 :=
    Decaps768Defs.poly16ToBytes_bytesToPoly16 hBytesLen
  have hPeq : p = (cands.take 256).toArray.map (BitVec.ofNat 16) :=
    hCl.bytesToPoly16_take512 rfl
  have hCandsGe : 256 ≤ cands.length := hCl.eq256_iff.mp rfl
  have hSize : p.size = 256 := by
    rw [hPeq]; simp; omega
  have hEntry : ∀ (i : Nat) (hi : i < 256),
      p.getD i 0#16 = BitVec.ofNat 16 (cands[i]'(by omega)) ∧
      (((sampleMatrixWith sampleNtt 3 rho false).getD r #[]).getD c CryptoGames.MLKEM.zeroPoly).getD i 0 =
        cands[i]'(by omega) ∧
      cands[i]'(by omega) < 3329 := by
    intro i hi
    have hPget : p.getD i 0#16 = BitVec.ofNat 16 (cands[i]'(by omega)) := by
      rw [hPeq, Array.getD_eq_getD_getElem?, Array.getElem?_map, List.getElem?_toArray,
        List.getElem?_take_of_lt hi, List.getElem?_eq_getElem (by omega : i < cands.length),
        Option.map_some, Option.getD_some]
    have hFget : (((sampleMatrixWith sampleNtt 3 rho false).getD r #[]).getD c CryptoGames.MLKEM.zeroPoly).getD i 0 =
        cands[i]'(by omega) := by
      rw [sampleMatrixWith_getD_3_false hrho hr hc, sampleNtt_eq_sampleNttAt hCandsGe]
      change ((cands.take 256).toArray).getD i 0 = cands[i]'(by omega)
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_take_of_lt hi,
        List.getElem?_eq_getElem (by omega : i < cands.length), Option.getD_some]
    have hLt : cands[i]'(by omega) < 3329 :=
      parseRej12Candidates_lt_q _ _ (List.getElem_mem (l := cands) (by omega))
    exact ⟨hPget, hFget, hLt⟩
  have hToInt : ∀ n < 3329, (BitVec.ofNat 16 n).toInt = (n : Int) := by
    intro n hn
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 16),
      show 2 * n < 2 ^ 16 by omega, ↓reduceIte]
  refine ⟨hSer, hSize, ⟨hSize, ?_⟩, ⟨hSize, ?_⟩⟩
  · intro i hi
    rcases hEntry i hi with ⟨hPget, _, hLt⟩
    rw [hPget, hToInt _ hLt]; omega
  · intro i hi
    rcases hEntry i hi with ⟨hPget, hFget, hLt⟩
    rw [hPget, hFget, hToInt _ hLt]

private theorem step_row_body
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    {zetasPtr : BitVec 64} {rho stackIn : List (BitVec 8)} {r : Nat}
    (hr : r < 3) (hrho : rho.length = 32)
    (hTerm : Shake128MatrixTerminates rho 3)
    (hAbAlign : (ab 0).toNat % 16 = 0)
    (hRC : RowConstsStack (ab 0) rho stackIn)
    (hZ0 : (stackIn.drop 19296).take 8 = leBytes64 0#64)
    (hZ1 : (stackIn.drop 19304).take 8 = leBytes64 0#64)
    (hZ2 : (stackIn.drop 19312).take 8 = leBytes64 0#64)
    (h2336 : (stackIn.drop 2336).take 16 = leBytes128 (shakeInitLane4 r 0 1))
    (h1824 : (stackIn.drop 1824).take 16 = leBytes128 0#128)
    (h1984 : (stackIn.drop 1984).take 16 = leBytes128 0#128)
    (h2288 : (stackIn.drop 2288).take 16 = leBytes128 (BitVec.ofNat 128 r))
    (hZero : (stackIn.drop 5808).take 1632 = List.replicate 1632 0#8)
    (hCont : ∀ (stackOut : List (BitVec 8)) (aRow : Fin 3 → Poly16),
      RowConstsStack (ab 0) rho stackOut →
      (∀ c : Fin 3, (stackOut.drop (13520 + 1536 * r + 512 * c.val)).take 512 = poly16ToBytes (aRow c)) →
      (∀ c : Fin 3, (aRow c).size = 256 ∧ PolyBounded16 4095 (aRow c) ∧
        PolyRepresents (aRow c)
          (((sampleMatrixWith sampleNtt 3 rho false).getD r #[]).getD c.val CryptoGames.MLKEM.zeroPoly)) →
      (∀ i, 13008 ≤ i → i < 13520 + 1536 * r → stackOut[i]? = stackIn[i]?) →
      (∀ i < 25792, ¬ sampleWritten i → stackOut[i]? = stackIn[i]?) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        (if r = 2 then 224 else 89)
        (if r = 2 then decaps768B224Args (ab 0) zetasPtr
                  else decaps768B89Args (ab 0) (symAddr 20) zetasPtr (r + 1))
        rs [.init (ab 0) .full stackOut, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      90
      (b90InArgs (ab 0) (symAddr 20) zetasPtr rho r)
      rs [.init (ab 0) .full stackIn, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  have hSlPres : ∀ {sA sB : List (BitVec 8)} {off len : Nat},
      (∀ j < len, sB[off + j]? = sA[off + j]?) →
      (sB.drop off).take len = (sA.drop off).take len := by
    intro sA sB off len hP; apply List.ext_getElem?; intro j
    by_cases hj : j < len
    · simp only [List.getElem?_take_of_lt hj, List.getElem?_drop]; exact hP j hj
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  have hFinish : ∀ (stack86 : List (BitVec 8)) (extraOut : Nat) (hws0 hws1 hws2 : List (BitVec 16)),
      RowConstsStack (ab 0) rho stack86 →
      RejSlotClampedInv (CryptoGames.MLKEM.parseRej12Candidates
        (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) (extraOut + 3))) 256 hws0 →
      RejSlotClampedInv (CryptoGames.MLKEM.parseRej12Candidates
        (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) (extraOut + 3))) 256 hws1 →
      RejSlotClampedInv (CryptoGames.MLKEM.parseRej12Candidates
        (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) (extraOut + 3))) 256 hws2 →
      (stack86.drop 5808).take 544 = packHalfwordsLE hws0 →
      (stack86.drop 6352).take 544 = packHalfwordsLE hws1 →
      (stack86.drop 6896).take 544 = packHalfwordsLE hws2 →
      (∀ i, 13008 ≤ i → i < 18128 → stack86[i]? = stackIn[i]?) →
      (∀ i < 25792, ¬ sampleWritten i → stack86[i]? = stackIn[i]?) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        86 (b86InArgs (ab 0) (symAddr 20) zetasPtr r)
        rs [.init (ab 0) .full stack86, .init (symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
    intro stack86 extraOut hws0 hws1 hws2 hRC86 hCl0 hCl1 hCl2 hO0 hO1 hO2 hPA86 hPSW86
    refine step_row_copy hr hAbAlign hRC86 ?_
    intro stackOut hRCOut hRowsEq hPresOut
    have hP0 := samplePoly_of_clamped256 hrho hr (by decide : 0 < 3) hCl0
    have hP1 := samplePoly_of_clamped256 hrho hr (by decide : 1 < 3) hCl1
    have hP2 := samplePoly_of_clamped256 hrho hr (by decide : 2 < 3) hCl2
    let p0 := bytesToPoly16 ((packHalfwordsLE hws0).take 512)
    let p1 := bytesToPoly16 ((packHalfwordsLE hws1).take 512)
    let p2 := bytesToPoly16 ((packHalfwordsLE hws2).take 512)
    let aRow : Fin 3 → Poly16 := fun c =>
      match c.val with
      | 0 => p0
      | 1 => p1
      | _ => p2
    have hTake512 : ∀ {s : List (BitVec 8)} {off : Nat} {hw : List (BitVec 16)},
        (s.drop off).take 544 = packHalfwordsLE hw →
        (s.drop off).take 512 = (packHalfwordsLE hw).take 512 := by
      intro s off hw h; rw [← h, List.take_take]; rfl
    refine hCont stackOut aRow hRCOut ?_ ?_ ?_ ?_
    · intro ⟨c, hc⟩
      match c with
      | 0 => rw [hRowsEq 0 (by decide)]; exact (hTake512 hO0).trans hP0.1.symm
      | 1 => rw [hRowsEq 1 (by decide)]; exact (hTake512 hO1).trans hP1.1.symm
      | 2 => rw [hRowsEq 2 (by decide)]; exact (hTake512 hO2).trans hP2.1.symm
    · intro ⟨c, hc⟩
      match c with
      | 0 => exact ⟨hP0.2.1, hP0.2.2.1, hP0.2.2.2⟩
      | 1 => exact ⟨hP1.2.1, hP1.2.2.1, hP1.2.2.2⟩
      | 2 => exact ⟨hP2.2.1, hP2.2.2.1, hP2.2.2.2⟩
    · intro i h1 h2
      exact (hPresOut i (by omega)).trans (hPA86 i h1 (by omega))
    · intro i hi hNot
      exact (hPresOut i (fun h => hNot (by unfold sampleWritten; omega))).trans (hPSW86 i hi hNot)
  refine step_init_squeeze hr hrho hAbAlign hRC hZ0 hZ1 hZ2 h2336 h1824 h1984 h2288 hZero ?_
  intro s1 hRC1 hZ0_1 hZ1_1 hZ2_1 hLS1 hBuf0 hBuf1 hBuf2 hZero1 hPA1 hPSW1
  refine step_rej3_init hr hAbAlign hRC1 hZ0_1 hZ1_1 hZ2_1 hLS1 hBuf0 hBuf1 hBuf2 hZero1 ?_
  intro s2 raw0 raw1 raw2 hws0 hws1 hws2 hRC2 hLS2 hRaw0 hRaw1 hRaw2
    hO0_2 hO1_2 hO2_2 hCnt0_2 hCnt1_2 hCnt2_2 hPA2 hPSW2
  refine step_clamp_init hr hAbAlign hRC2 hLS2 hRaw0 hRaw1 hRaw2 hCnt0_2 hCnt1_2 hCnt2_2 ?_ ?_
  · intro s3 hLen3 hPres3 hCl0 hCl1 hCl2
    have hRC3 := rowConstsStack_of_pres_lt608 hRC2 hLen3 (fun i hi => hPres3 i (by omega))
    exact hFinish s3 0 hws0 hws1 hws2 hRC3 hCl0 hCl1 hCl2
      (by rw [hSlPres (fun j hj => hPres3 _ (by omega))]; exact hO0_2)
      (by rw [hSlPres (fun j hj => hPres3 _ (by omega))]; exact hO1_2)
      (by rw [hSlPres (fun j hj => hPres3 _ (by omega))]; exact hO2_2)
      (fun i h1 h2 => (hPres3 i (by omega)).trans ((hPA2 i h1 h2).trans (hPA1 i h1 h2)))
      (fun i hi hNot => (hPres3 i (fun h => hNot (by unfold sampleWritten; omega))).trans
        ((hPSW2 i hi hNot).trans (hPSW1 i hi hNot)))
  · intro s3 hLen3 hPres3 hMore hCl0 hCl1 hCl2 hCnt0_3 hCnt1_3 hCnt2_3
    have hRC3 := rowConstsStack_of_pres_lt608 hRC2 hLen3 (fun i hi => hPres3 i (by omega))
    have hLS3 : LiveSpillsStack (rowKeccakState rho r 0 2) (rowKeccakState rho r 1 2)
        (rowKeccakState rho r 2 2) false s3 := by
      refine ⟨?_, ?_, fun h => by cases h⟩
      · intro p hp
        have hpHi : p.1 + 16 ≤ 2400 := by revert p hp; decide
        rw [hSlPres (fun j hj => hPres3 (p.1 + j) (by omega))]; exact hLS2.1 p hp
      · intro p hp
        have hpHi : p.1 + 16 ≤ 2400 := by revert p hp; decide
        rw [hSlPres (fun j hj => hPres3 (p.1 + j) (by omega))]; exact hLS2.2.1 p hp
    have hT0 := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.Shake128MatrixTerminates_seed_len32 hTerm hrho hr (by decide : 0 < 3)
    have hT1 := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.Shake128MatrixTerminates_seed_len32 hTerm hrho hr (by decide : 1 < 3)
    have hT2 := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.Shake128MatrixTerminates_seed_len32 hTerm hrho hr (by decide : 2 < 3)
    rcases hT0 with ⟨w0, hw0⟩
    rcases hT1 with ⟨w1, hw1⟩
    rcases hT2 with ⟨w2, hw2⟩
    let w := max w0 (max w1 w2)
    have hW0 : 256 ≤ (CryptoGames.MLKEM.parseRej12Candidates
        (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) (w + 3))).length :=
      le_trans hw0 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Candidates_shake128_mono (by omega))
    have hW1 : 256 ≤ (CryptoGames.MLKEM.parseRej12Candidates
        (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) (w + 3))).length :=
      le_trans hw1 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Candidates_shake128_mono (by omega))
    have hW2 : 256 ≤ (CryptoGames.MLKEM.parseRej12Candidates
        (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) (w + 3))).length :=
      le_trans hw2 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Candidates_shake128_mono (by omega))
    refine step_refill_loop_aux hr hAbAlign hW0 hW1 hW2 w 0 s3
      (clampSampled raw0) (clampSampled raw1) (clampSampled raw2) hws0 hws1 hws2
      (by omega) hRC3 hLS3 hMore hCl0 hCl1 hCl2
      (by rw [hSlPres (fun j hj => hPres3 _ (by omega))]; exact hO0_2)
      (by rw [hSlPres (fun j hj => hPres3 _ (by omega))]; exact hO1_2)
      (by rw [hSlPres (fun j hj => hPres3 _ (by omega))]; exact hO2_2)
      hCnt0_3 hCnt1_3 hCnt2_3 ?_
    intro stack86 extraOut hws0' hws1' hws2' hRC86 hCl0' hCl1' hCl2' hO0' hO1' hO2' hPA86 hPSW86
    exact hFinish stack86 extraOut hws0' hws1' hws2' hRC86 hCl0' hCl1' hCl2' hO0' hO1' hO2'
      (fun i h1 h2 => (hPA86 i h1 h2).trans ((hPres3 i (by omega)).trans ((hPA2 i h1 h2).trans (hPA1 i h1 h2))))
      (fun i hi hNot => (hPSW86 i hi hNot).trans ((hPres3 i (fun h => hNot (by unfold sampleWritten; omega))).trans
        ((hPSW2 i hi hNot).trans (hPSW1 i hi hNot))))

private theorem step_row {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp}
    {zetasPtr : BitVec 64} {rho stackIn : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    {r : Nat} (hr : r < 3) (hrho : rho.length = 32)
    (hCalls : Decaps768SampleCallsOk envCtx)
    (hTerm : Shake128MatrixTerminates rho 3)
    (hAbAlign : (ab 0).toNat % 16 = 0)
    (hAbNoWrap : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hRC : RowConstsStack (ab 0) rho stackIn)
    (hCont : ∀ (stackOut : List (BitVec 8)) (aRow : Fin 3 → Poly16),
      RowConstsStack (ab 0) rho stackOut →
      (∀ c : Fin 3, (stackOut.drop (13520 + 1536 * r + 512 * c.val)).take 512 = poly16ToBytes (aRow c)) →
      (∀ c : Fin 3, (aRow c).size = 256 ∧ PolyBounded16 4095 (aRow c) ∧
        PolyRepresents (aRow c)
          (((sampleMatrixWith sampleNtt 3 rho false).getD r #[]).getD c.val CryptoGames.MLKEM.zeroPoly)) →
      (∀ i, 13008 ≤ i → i < 13520 + 1536 * r → stackOut[i]? = stackIn[i]?) →
      (∀ i < 25792, ¬ sampleWritten i → stackOut[i]? = stackIn[i]?) →
      (ptsTo (ab 0) .full stackOut ∗ decaps768SampleRodataSep envCtx ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost
          (if r = 2 then 224 else 89)
          (if r = 2 then decaps768B224Args (ab 0) zetasPtr
                    else decaps768B89Args (ab 0) (envCtx.symAddr 20) zetasPtr (r + 1))
          regs) :
    (ptsTo (ab 0) .full stackIn ∗ decaps768SampleRodataSep envCtx ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost
        89 (decaps768B89Args (ab 0) (envCtx.symAddr 20) zetasPtr r) regs := by
  refine step_b89 hr hCalls hAbAlign hAbNoWrap hRC (F := decaps768SampleRodataSep envCtx ∗ F) ?_
  intro s1 hRC1 hZ0 hZ1 hZ2 h2336 h1824 h1984 h2288 hZero hPA1 hPSW1
  let Frest : SepProp :=
    ptsTo (envCtx.symAddr 21) .discarded libcrux_ml_kem_cst16_off430Atom.bytes ∗
    ptsTo (envCtx.symAddr 22) .discarded libcrux_ml_kem_cst16_off450Atom.bytes ∗
    ptsTo (envCtx.symAddr 23) .discarded libcrux_ml_kem_cst16_off440Atom.bytes ∗ F
  let StopRow : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ (stackOut : List (BitVec 8)) (aRow : Fin 3 → Poly16),
      out = .jump (if r = 2 then 224 else 89)
        (if r = 2 then decaps768B224Args (ab 0) zetasPtr
                  else decaps768B89Args (ab 0) (envCtx.symAddr 20) zetasPtr (r + 1)) regs ∧
      m' = [.init (ab 0) .full stackOut, .init (envCtx.symAddr 20) .discarded keccakRcAtom.bytes] ∧
      RowConstsStack (ab 0) rho stackOut ∧
      (∀ c : Fin 3, (stackOut.drop (13520 + 1536 * r + 512 * c.val)).take 512 = poly16ToBytes (aRow c)) ∧
      (∀ c : Fin 3, (aRow c).size = 256 ∧ PolyBounded16 4095 (aRow c) ∧
        PolyRepresents (aRow c)
          (((sampleMatrixWith sampleNtt 3 rho false).getD r #[]).getD c.val CryptoGames.MLKEM.zeroPoly)) ∧
      (∀ i, 13008 ≤ i → i < 13520 + 1536 * r → stackOut[i]? = s1[i]?) ∧
      (∀ i < 25792, ¬ sampleWritten i → stackOut[i]? = s1[i]?)
  have hReach0 : BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
      StopRow 90
      (b90InArgs (ab 0) (envCtx.symAddr 20) zetasPtr rho r)
      regs [.init (ab 0) .full s1, .init (envCtx.symAddr 20) .discarded keccakRcAtom.bytes] arm64BufRawSem :=
    step_row_body hr hrho hTerm hAbAlign hRC1 hZ0 hZ1 hZ2 h2336 h1824 h1984 h2288 hZero
      (fun stackOut aRow hRCO hRowEq hPoly hPA hPSW =>
        .done _ _ _ _ ⟨stackOut, aRow, rfl, rfl, hRCO, hRowEq, hPoly, hPA, hPSW⟩)
  have hReach := bufReaches_keptAllocaPlan (sz := 25792) hReach0
  have hUnpack :
      (ptsTo (ab 0) .full s1 ∗ decaps768SampleRodataSep envCtx ∗ F) ⊢
      (interpBufMem arm64V4Arch.logic
        [.init (ab 0) .full s1, .init (envCtx.symAddr 20) .discarded keccakRcAtom.bytes] ∗ Frest) := by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, decaps768SampleRodataSep, Frest]
    sep_perm
  refine Entails.trans hUnpack
    (arm64WpPromotedBlock_of_bufReaches decaps768V5_sample_keptPlan_valid hReach ?_ ?_)
  · intro nb nvs nrs m' hS
    rcases hS with ⟨stackOut, aRow, hJ, rfl, hRCO, hRowEq, hPoly, hPA, hPSW⟩
    cases hJ
    have hRepack :
        (interpBufMem arm64V4Arch.logic
          [.init (ab 0) .full stackOut, .init (envCtx.symAddr 20) .discarded keccakRcAtom.bytes] ∗ Frest) ⊢
        (ptsTo (ab 0) .full stackOut ∗ decaps768SampleRodataSep envCtx ∗ F) := by
      simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, decaps768SampleRodataSep, Frest]
      sep_perm
    exact Entails.trans hRepack
      (hCont stackOut aRow hRCO hRowEq hPoly
        (fun i h1 h2 => (hPA i h1 h2).trans (hPA1 i h1 (by omega)))
        (fun i hi hNot => (hPSW i hi hNot).trans (hPSW1 i hi hNot)))
  · intro vals nrs m' hS
    rcases hS with ⟨_, _, hJ, _⟩; cases hJ


end Section6

public section

/-- End-to-end Wave 4C Phase 5 (`b85..b223 -> b224`) specification for
    `mlkem768::incremental::decapsulate_compressed_key` under `keptAllocaPlan 25792`:
    copies `t2` from `[5808..6320)` to `[13008..13520)`, reads `rho = dk[2304..2336)`,
    samples the 3×3 matrix `A^T` (`sampleMatrixWith sampleNtt 3 rho false`) into `[13520..18128)`
    via inlined NEON Keccak-f1600 + rejection sampling, preserves every byte outside `sampleWritten`,
    and hands off to block `224` with `decaps768B224Args (ab 0) zetasPtr`. -/
theorem decaps768V5_sample_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp}
    {dkPtr zetasPtr : BitVec 64} {dqDk : Dfrac}
    {dkBs t2Bytes stackIn : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hCalls : Decaps768SampleCallsOk envCtx)
    (hAbAlign : (ab 0).toNat % 16 = 0)
    (hAbNoWrap : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hDkLen : dkBs.length = 2400)
    (hTerm : Shake128MatrixTerminates ((dkBs.drop 2304).take 32) 3)
    (hStackLen : stackIn.length = 25792)
    (h240 : (stackIn.drop 240).take 8 = leBytes64 (ab 0 + 13520#64))
    (h248 : (stackIn.drop 248).take 8 = leBytes64 (ab 0 + 22792#64))
    (h2080 : (stackIn.drop 2080).take 8 = leBytes64 dkPtr)
    (hT2 : (stackIn.drop 5808).take 512 = t2Bytes)
    (hCont : ∀ (stackOut : List (BitVec 8)) (aMat : Fin 3 → Fin 3 → Poly16),
      Decaps768SampleStack ((dkBs.drop 2304).take 32) t2Bytes stackIn stackOut aMat →
      (ptsTo (ab 0) .full stackOut ∗ ptsTo dkPtr dqDk dkBs ∗ decaps768SampleRodataSep envCtx ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost
          224 (decaps768B224Args (ab 0) zetasPtr) regs) :
    (ptsTo (ab 0) .full stackIn ∗ ptsTo dkPtr dqDk dkBs ∗ decaps768SampleRodataSep envCtx ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post tailPost
        85 (decaps768B85Args (ab 0) zetasPtr) regs := by
  let rho := (dkBs.drop 2304).take 32
  have hRhoLen : rho.length = 32 := by simp [rho, hDkLen]
  have hSlPres : ∀ {sA sB : List (BitVec 8)} {off len : Nat},
      (∀ j < len, sB[off + j]? = sA[off + j]?) →
      (sB.drop off).take len = (sA.drop off).take len := by
    intro sA sB off len hP; apply List.ext_getElem?; intro j
    by_cases hj : j < len
    · simp only [List.getElem?_take_of_lt hj, List.getElem?_drop]; exact hP j hj
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  refine step_b85 hCalls hAbAlign hAbNoWrap hDkLen hStackLen h240 h248 h2080 hT2 ?_
  intro s0 hRC0 hT2_0 hPSW0
  have hPerm0 :
      (ptsTo (ab 0) .full s0 ∗ ptsTo dkPtr dqDk dkBs ∗ decaps768SampleRodataSep envCtx ∗ F) ⊢
      (ptsTo (ab 0) .full s0 ∗ decaps768SampleRodataSep envCtx ∗ (ptsTo dkPtr dqDk dkBs ∗ F)) := by
    sep_perm
  refine Entails.trans hPerm0 ?_
  refine step_row (r := 0) (by decide) hRhoLen hCalls hTerm hAbAlign hAbNoWrap hRC0 ?_
  intro s1 aRow0 hRC1 hRow0Eq hPoly0 hPA1 hPSW1
  simp only [show ((0 : Nat) = 2) = False by decide, ↓reduceIte, show (0 : Nat) + 1 = 1 by decide]
  refine step_row (r := 1) (by decide) hRhoLen hCalls hTerm hAbAlign hAbNoWrap hRC1 ?_
  intro s2 aRow1 hRC2 hRow1Eq hPoly1 hPA2 hPSW2
  simp only [show ((1 : Nat) = 2) = False by decide, ↓reduceIte, show (1 : Nat) + 1 = 2 by decide]
  refine step_row (r := 2) (by decide) hRhoLen hCalls hTerm hAbAlign hAbNoWrap hRC2 ?_
  intro s3 aRow2 hRC3 hRow2Eq hPoly2 hPA3 hPSW3
  simp only [↓reduceIte]
  let aMat : Fin 3 → Fin 3 → Poly16 := fun r c =>
    match r.val with
    | 0 => aRow0 c
    | 1 => aRow1 c
    | _ => aRow2 c
  have hPost : Decaps768SampleStack rho t2Bytes stackIn s3 aMat := by
    refine {
      len := hRC3.len
      t2_eq := ?_
      aMat_eq := ?_
      aMat_size := ?_
      aMat_bound := ?_
      aMat_repr := ?_
      preserved := ?_
    }
    · rw [hSlPres (fun j hj => (hPA3 _ (by omega) (by omega)).trans
        ((hPA2 _ (by omega) (by omega)).trans (hPA1 _ (by omega) (by omega))))]
      exact hT2_0
    · intro ⟨r, hr⟩ c
      have hc := c.isLt
      match r with
      | 0 =>
          rw [hSlPres (off := 13520 + 1536 * 0 + 512 * c.val) (len := 512)
            (fun j hj => (hPA3 _ (by omega) (by omega)).trans (hPA2 _ (by omega) (by omega)))]
          exact hRow0Eq c
      | 1 =>
          rw [hSlPres (off := 13520 + 1536 * 1 + 512 * c.val) (len := 512)
            (fun j hj => hPA3 _ (by omega) (by omega))]
          exact hRow1Eq c
      | 2 =>
          exact hRow2Eq c
    · intro ⟨r, hr⟩ c
      match r with
      | 0 => exact (hPoly0 c).1
      | 1 => exact (hPoly1 c).1
      | 2 => exact (hPoly2 c).1
    · intro ⟨r, hr⟩ c
      match r with
      | 0 => exact (hPoly0 c).2.1
      | 1 => exact (hPoly1 c).2.1
      | 2 => exact (hPoly2 c).2.1
    · intro ⟨r, hr⟩ c
      match r with
      | 0 => exact (hPoly0 c).2.2
      | 1 => exact (hPoly1 c).2.2
      | 2 => exact (hPoly2 c).2.2
    · intro idx hIdx hNot
      exact (hPSW3 idx hIdx hNot).trans ((hPSW2 idx hIdx hNot).trans
        ((hPSW1 idx hIdx hNot).trans (hPSW0 idx hIdx hNot)))
  have hPerm3 :
      (ptsTo (ab 0) .full s3 ∗ decaps768SampleRodataSep envCtx ∗ (ptsTo dkPtr dqDk dkBs ∗ F)) ⊢
      (ptsTo (ab 0) .full s3 ∗ ptsTo dkPtr dqDk dkBs ∗ decaps768SampleRodataSep envCtx ∗ F) := by
    sep_perm
  exact Entails.trans hPerm3 (hCont s3 aMat hPost)

end

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768V5Sample
