/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.Core.IR
public import ProofLib.Core.V5.Tier1.Mem2Reg
public import ProofLib.Arm64.V5.Arm64Bridge
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import GeneratedLean.VDec.MlKemV5KyberDecDecompShards.Meta -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem

import ProofLib.Arm64.Sep.Tactics
import ProofLib.Core.BV.Solve
import ProofLib.Core.FastExec
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEvalAux
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridges
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesExt
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5RejKeccak

/-!
# ProofLib V5 Machine Proof — `kyber_decapsulate` Phase 5 (`b88..b237` → `b238`: `SampleNTT`)

Proves Phase 5 (`b88..b237` → `b238`) of `mlkemV5KyberDec_l1` under `keptAllocaPlan 34800`:
- `b88`: copies `t_hat[3]` from `stack[4288..4800)` to `stack[24288..24800)`, loads `ρ` from
  `skPtr + 3072`, and stages `.rodata` shuffle/domain constants (`sym 17..22`).
- `b89..b237`: outer 4-row loop computing all 16 entries of the `4 × 4` matrix `A^T`
  (`sampleMatrixWith sampleNtt 4 ρ false`) via 8 inlined NEON 2-way `Keccak-f[1600]` 24-round
  permutation loops (`K1..K8`) and 2 inlined 16-candidate rejection-sampling ladders (`R1`, `R2`),
  storing the 16 polynomials into `stack[14560..22752)`.
- Preserves byte-for-byte every untouched stack slice outside `kyberDecSampleWritten`, handing off
  to block `238` with `kyberDecB238Args (ab 0)` and `KyberDecSampleStack`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

open scoped ProofLib.Core.FastExec

open AtomSep (Dfrac Entails SepProp bupd emp ptsTo sepConj)
open CryptoGames.MLKEM (Poly16 Shake128MatrixTerminates Shake128SeedTerminates bytesToPoly16 mlkemQ parseRej12Candidates sampleMatrixWith sampleNtt shake128FirstBlocks zeroPoly)
open CryptoGames.SHA3 (KeccakState keccakAbsorb keccakExtractRate keccakF1600 keccakF1600Round keccakPermuteN keccakRoundConstants shake128BlockAt)
open GeneratedLean.VDec.MlKemV5KyberDecDecomp (mlkemV5KyberDec_l1)
open LibsignalBinary.Generated.Crypto (cst16_off2180Atom cst16_off2190Atom cst16_off21a0Atom cst16_off21b0Atom cst16_off21c0Atom)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (poly16ToBytes poly16ToBytes_bytesToPoly16)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (memcpyFullV4Spec)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (dualLane keccakRcAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (Mat4Represents)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak (extractRate21_eq_lanes hw_lane20_fneg hw_lane4_pair01 hw_lane4_pair23 hw_lane_zero hw_rho_lane0 hw_rho_lane1 hw_rho_lane2 hw_rho_lane3 shake128Seed)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (bufReaches_keptAllocaPlan evalPromotedOps_append_bind isDfracFull keptAllocaPlan lookupNat)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute (KExitDesc KParamDesc evalLoopExitArgs evalLoopParams)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5RejKeccak (RVal RejNode bufReaches_keccak24_of_check bufReaches_rejNodes_flat_of_check checkKeccak24Flat checkRejNodes expandRejNode list_take_drop_eq_of_getElem? rejCandsFrom_0_eq_parseRej12Chunk24 rejWritePend simRejOps)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine (ExtBuf ExtBufsMatch ExtCfg ExtEnvMatches ExtVal allDisjoint allocaMapOfBase allocaMapOfBase_sound arm64WpFuncM_of_stepExtOpsFast_rel arm64WpPromotedBlock_kept_enter arm64WpPromotedBlock_kept_of_bufReaches bufReaches_br_of_stepExtOpsFast_rel bufReaches_condBr_of_stepExtOpsFast_rel bufReaches_runExtBrChain_rel bv64_add_ofNat_add bv64_add_toNat_le disjointRange_iff dropOverlapSlots extBases extBufLoad extBufStore extBufsMatch_cons extBufsMatch_cons_elim extBufsMatch_nil extBufsMatch_nil_elim extEnvGet extEnvGet_matches extEnvMatches_eq_map_eval extEnvMatches_map_eval extValMatchesWidth lookupSlot ptsTo_split_two_disjoint runExtBrChain stepExtBr stepExtCondBr stepExtOp stepExtOps stepExtOpsFast stepExtOpsFast_eq strictExtBufs_eq strictExtValList_eq symMapOfBase symMapOfBase_sound updateBytes_length)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridges (arm64RawSimdEval_orr16b arm64RawSimdEval_zip1_2d arm64RawSimdEval_zip2_2d buf_step_mlkem_simd1)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesExt (arm64RawSimdEval_bit16b arm64RawSimdEval_bsl16b arm64RawSimdEval_dup2d_0 arm64RawSimdEval_dup2d_1 arm64RawSimdEval_dupScalar_d1 arm64RawSimdEval_fmovXFromD arm64RawSimdEval_fneg2d arm64RawSimdEval_umov64_1 arm64RawSimdEval_v128ToScalar_w64 buf_step_isaRaw_add2d buf_step_isaRaw_simdReplicate_2d)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4 (arm64RawSimdEval_ins8_0 arm64RawSimdEval_shl2d arm64RawSimdEval_usra2d lane64_rotl64_2d rotl64_2d simdUsra2d_simdAdd2d_self_eq_rotl64_2d_1 simdUsra2d_simdShl2d_eq_rotl64_2d)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (cst16_off2180_word128 cst16_off2190_word128 cst16_off21a0_word128 cst16_off21b0_word128 cst16_off21c0_word128 keccakRcAtom_bytes_len)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (dup2x64 lane64_dup2x64 simdFneg2d simdIns8 simdZip1_2d simdZip2_2d)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs (bv64_eight_mul_succ keccakF1600Round_getD_0 keccakF1600Round_getD_1 keccakF1600Round_getD_10 keccakF1600Round_getD_11 keccakF1600Round_getD_12 keccakF1600Round_getD_13 keccakF1600Round_getD_14 keccakF1600Round_getD_15 keccakF1600Round_getD_16 keccakF1600Round_getD_17 keccakF1600Round_getD_18 keccakF1600Round_getD_19 keccakF1600Round_getD_2 keccakF1600Round_getD_20 keccakF1600Round_getD_21 keccakF1600Round_getD_22 keccakF1600Round_getD_23 keccakF1600Round_getD_24 keccakF1600Round_getD_3 keccakF1600Round_getD_4 keccakF1600Round_getD_5 keccakF1600Round_getD_6 keccakF1600Round_getD_7 keccakF1600Round_getD_8 keccakF1600Round_getD_9 keccakRcAtom_slice_eq_leBytes64 keccakRoundFrom keccakRoundFrom_24 keccakRoundFrom_step keccakRoundFrom_zero writeSlice_packHalfwordsLE)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (lane64_and lane64_xor simdAdd2d simdShl2d)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEvalAux (ext_lane64)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane64)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (RejSlotClampedInv RejSlotRawInv Shake128MatrixTerminates_seed_len32 clampSampled packHalfwordsLE packHalfwordsLE_length packHalfwordsLE_replicate_zero parseRej12Candidates_shake128FirstBlocks_succ parseRej12Candidates_shake128_mono parseRej12Chunk24 parseRej12Chunk24_length_le_16 parseRej12Triple rej12D1 rej12D1W32 rej12D1W32_toNat rej12D1W32_truncate16 rej12D1_lt_4096 rej12D2 rej12D2W32 rej12D2W32_toNat rej12D2W32_truncate16 rej12D2_lt_4096 rejChunkStepPure rejChunksFoldPure rejSlotClampedInv_init rejWriteCandidates shake128BlockAt_length shake128FirstBlocks_length)

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecV5Sample

open _root_.Arm64 _root_.Arm64.Process
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5

public section

/-! ## Section 1: Public Interface (`b88..b237` → `b238`) -/

/-- V5 `memset` full-ownership specification (`sym 0`, `ccId 1`), definitionally equal to
    `KyberDecV5HashDeser.kyberDecHashMemsetFullV4Spec`. -/
@[expose] def kyberDecSampleMemsetFullV4Spec (ccId : CallConvId) (dstBs : List (BitVec 8)) :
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

/-- External callee contracts needed by Phase 5 (`b88..b237`):
    `sym 0` = `memset` (`ccId 1`, sizes `712` and `2176`),
    `sym 2` = `memcpy` (`ccId 1`, full-ownership sizes `512` and `520`). -/
structure KyberDecSampleCallsOk (envCtx : Arm64EnvCtx) : Prop where
  memset_ok : ∀ dstBs : List (BitVec 8),
    envCtx.calls 0 1 (kyberDecSampleMemsetFullV4Spec 1 dstBs)
  memcpy_full_ok : ∀ dstBs srcBs : List (BitVec 8),
    envCtx.calls 2 1 (memcpyFullV4Spec 1 .full dstBs srcBs)

/-- Read-only `.rodata` atoms accessed in `kyber_decapsulate` Phase 5 (`sym 17..22`). -/
@[expose] def kyberDecSampleRoSep (envCtx : Arm64EnvCtx) : SepProp :=
  ptsTo (envCtx.symAddr 17) .discarded cst16_off2180Atom.bytes ∗
  ptsTo (envCtx.symAddr 18) .discarded cst16_off2190Atom.bytes ∗
  ptsTo (envCtx.symAddr 19) .discarded keccakRcAtom.bytes ∗
  ptsTo (envCtx.symAddr 20) .discarded cst16_off21a0Atom.bytes ∗
  ptsTo (envCtx.symAddr 21) .discarded cst16_off21c0Atom.bytes ∗
  ptsTo (envCtx.symAddr 22) .discarded cst16_off21b0Atom.bytes

/-- Exact 3 entry arguments `[x20, x26, x29]` passed from `b87` into block `88`
    (definitionally equal to `KyberDecV5HashDeser.kyberDecB88Args`). -/
@[expose] def kyberDecB88Args (ab0 : BitVec 64) : List Val :=
  [ .int .w64 (ab0 + 28760#64),
    .int .w64 (ab0 + 28496#64),
    .int .w64 (ab0 + 34864#64) ]

/-- Exact 2 exit arguments `[x26, x29]` passed from `b89` into block `238`. -/
@[expose] def kyberDecB238Args (ab0 : BitVec 64) : List Val :=
  [ .int .w64 (ab0 + 28496#64),
    .int .w64 (ab0 + 34864#64) ]

/-- Complete set of byte offsets within `alloca 0` (`[0, 34800)`) modified by `b88..b237`.
    Every index outside `kyberDecSampleWritten` is preserved byte-for-byte from `b88` to `b238`
    (preserving `mSpill`, `sretPtr`, `ctPtr`, `ro2150`, `ro2140`, `ptr264`, `ro2130`, `ro2120`,
    `gIn`, `kGood`, `coins`, `jIn`, `t_hat[0..2]`, `tailZero32`, and `kRej`). -/
@[expose] def kyberDecSampleWritten (idx : Nat) : Prop :=
  (176 ≤ idx ∧ idx < 264) ∨
  (272 ≤ idx ∧ idx < 384) ∨
  (416 ≤ idx ∧ idx < 2560) ∨
  (4288 ≤ idx ∧ idx < 6464) ∨
  (14560 ≤ idx ∧ idx < 22752) ∨
  (24288 ≤ idx ∧ idx < 24800) ∨
  (26448 ≤ idx ∧ idx < 26480) ∨
  (28496 ≤ idx ∧ idx < 32592)

/-- Complete post-state invariant on `alloca 0` (`34800` B at `ab 0`) upon entering block `238`
    after Phase 5 (`memcpy t_hat[3]` + `SampleNTT` 4×4 matrix `A^T`). -/
structure KyberDecSampleStack
    (rho t3Bytes stackIn stackOut : List (BitVec 8))
    (aMat16 : Fin 4 → Fin 4 → Poly16) : Prop where
  len : stackOut.length = 34800
  aMat_eq : ∀ r c : Fin 4,
    (stackOut.drop (14560 + 2048 * r.1 + 512 * c.1)).take 512 = poly16ToBytes (aMat16 r c)
  aMat_rep : Mat4Represents aMat16 (sampleMatrixWith sampleNtt 4 rho false)
  tHat3_eq : (stackOut.drop 24288).take 512 = t3Bytes
  preserved : ∀ idx < 34800, ¬ kyberDecSampleWritten idx → stackOut[idx]? = stackIn[idx]?

/-- O(1) validity of `keptAllocaPlan 34800` for `mlkemV5KyberDec_l1`. -/
theorem kyberDecV5_sample_keptPlan_valid :
    checkMem2Reg mlkemV5KyberDec_l1 (keptAllocaPlan 34800) = true := by
  have hA : mlkemV5KyberDec_l1.allocas = [{ size := 34800, align := 16 }] := rfl
  simp only [checkMem2Reg, checkPlanValid, checkPlanLayout, checkEntryAbs, keptAllocaPlan, hA]
  decide

end

/-! ## Section 2: Shared Keccak-f[1600] 24-Round Checker (`K1`–`K8`, via `MlKemV5RejKeccak`) -/

private theorem updateBytes_length' (bs rep : List (BitVec 8)) (off : Nat)
    (hFit : off + rep.length ≤ bs.length) :
    (updateBytes bs off rep).length = bs.length :=
  updateBytes_length hFit

private theorem updateBytes_slice_eq (bs rep : List (BitVec 8)) (off : Nat)
    (hFit : off + rep.length ≤ bs.length) :
    ((updateBytes bs off rep).drop off).take rep.length = rep :=
  MlKemV5SymEngine.updateBytes_slice_eq hFit

private theorem updateBytes_getElem?_outside (bs rep : List (BitVec 8)) (off idx : Nat)
    (hFit : off + rep.length ≤ bs.length) (hOut : idx < off ∨ off + rep.length ≤ idx) :
    (updateBytes bs off rep)[idx]? = bs[idx]? :=
  MlKemV5SymEngine.updateBytes_getElem?_outside hFit hOut

private theorem slice_eq_of_getElem?_eq' {xs ys : List (BitVec 8)} {off len : Nat}
    (hEq : ∀ k < len, xs[off + k]? = ys[off + k]?) :
    (xs.drop off).take len = (ys.drop off).take len :=
  list_take_drop_eq_of_getElem? hEq

private theorem val_decodeLE_encodeLE_w128 (v : BitVec 128) :
    Val.decodeLE .w128 (Val.encodeLE .w128 (.v128 v)) = .v128 v := by
  simp [Val.decodeLE_encodeLE, Val.ty]

private inductive KParamSpec where
  | cnt | rcPtr | sc (i : Nat) | lane (l : Nat)
  deriving BEq, DecidableEq

private def KParamSpec.toParamDesc : KParamSpec → KParamDesc
  | .cnt => .rcOff
  | .rcPtr => .rcBase
  | .sc i => .pass i
  | .lane l => .lane l

private def KParamSpec.toExitDesc : KParamSpec → KExitDesc
  | .cnt => .pass 99
  | .rcPtr => .rcBase
  | .sc i => .pass i
  | .lane l => .lane l

private def KParamSpec.eval (sc : Nat → Val) (rcPtr cnt : BitVec 64) (s0 s1 : KeccakState) :
    KParamSpec → Val
  | .cnt => .int .w64 cnt
  | .rcPtr => .int .w64 rcPtr
  | .sc i => sc i
  | .lane l => .v128 (dualLane s0 s1 l)

private structure KeccakLoopCfg where
  head : BlockId
  body : List BlockId
  tail : BlockId
  exitBlk : BlockId
  inParams : List KParamSpec
  inSpills : List (Nat × Nat)
  exitParams : List KParamSpec
  exitSpills : List (Nat × Nat)
  writtenOffs : List Nat

private def KeccakLoopCfg.toShared (cfg : KeccakLoopCfg) : MlKemV5RejKeccak.KeccakLoopCfg :=
  MlKemV5RejKeccak.KeccakLoopCfg.ofSpills
    (cfg.inParams.map KParamSpec.toParamDesc) cfg.inSpills cfg.exitSpills cfg.writtenOffs
    (cfg.exitParams.map KParamSpec.toExitDesc)

private def checkKeccakLoop (fn : V4Fn) (cfg : KeccakLoopCfg) : Bool :=
  let shared := cfg.toShared
  cfg.inParams.all (fun | .sc i => Nat.blt i 16 | _ => true) &&
  cfg.exitParams.all (fun | .cnt => false | .sc i => Nat.blt i 16 | _ => true) &&
  cfg.inSpills.all (fun p => cfg.writtenOffs.contains p.1) &&
  cfg.exitSpills.all (fun p => cfg.writtenOffs.contains p.1 &&
    shared.outSlots.contains (BitVec.ofNat 64 p.1, some p.2)) &&
  shared.slots.all (fun s => Nat.blt s.1 34800 && cfg.writtenOffs.contains s.1) &&
  checkKeccak24Flat fn cfg.head cfg.exitBlk 34800 shared

private theorem evalLoopParams_of_kParamSpec (ab0 rcPtr cnt : BitVec 64) (s0 s1 : KeccakState)
    (sc : Nat → Val) :
    ∀ ps : List KParamSpec,
      ps.all (fun | .sc i => Nat.blt i 16 | _ => true) = true →
      evalLoopParams ab0 s0 s1 rcPtr cnt ((List.range 16).map sc) (ps.map KParamSpec.toParamDesc) =
        ps.map (KParamSpec.eval sc rcPtr cnt s0 s1)
  | [], _ => rfl
  | p :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases p with
    | cnt => simp [KParamSpec.toParamDesc, evalLoopParams, KParamSpec.eval, evalLoopParams_of_kParamSpec _ _ _ _ _ _ rest h.2]
    | rcPtr => simp [KParamSpec.toParamDesc, evalLoopParams, KParamSpec.eval, evalLoopParams_of_kParamSpec _ _ _ _ _ _ rest h.2]
    | lane l => simp [KParamSpec.toParamDesc, evalLoopParams, KParamSpec.eval, evalLoopParams_of_kParamSpec _ _ _ _ _ _ rest h.2]
    | sc i =>
      have hi : i < 16 := Nat.blt_eq.mp h.1
      simp only [List.map_cons, KParamSpec.toParamDesc, evalLoopParams, KParamSpec.eval,
        evalLoopParams_of_kParamSpec _ _ _ _ _ _ rest h.2, List.getD,
        List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]

private theorem evalLoopExitArgs_of_kParamSpec (ab0 rcPtr cnt : BitVec 64) (s0 s1 : KeccakState)
    (sc : Nat → Val) :
    ∀ ps : List KParamSpec,
      ps.all (fun | .cnt => false | .sc i => Nat.blt i 16 | _ => true) = true →
      evalLoopExitArgs ab0 s0 s1 rcPtr ((List.range 16).map sc) (ps.map KParamSpec.toExitDesc) =
        ps.map (KParamSpec.eval sc rcPtr cnt s0 s1)
  | [], _ => rfl
  | p :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases p with
    | cnt => cases h.1
    | rcPtr => simp [KParamSpec.toExitDesc, evalLoopExitArgs, KParamSpec.eval, evalLoopExitArgs_of_kParamSpec ab0 rcPtr cnt s0 s1 sc rest h.2]
    | lane l => simp [KParamSpec.toExitDesc, evalLoopExitArgs, KParamSpec.eval, evalLoopExitArgs_of_kParamSpec ab0 rcPtr cnt s0 s1 sc rest h.2]
    | sc i =>
      have hi : i < 16 := Nat.blt_eq.mp h.1
      simp only [List.map_cons, KParamSpec.toExitDesc, evalLoopExitArgs, KParamSpec.eval,
        evalLoopExitArgs_of_kParamSpec ab0 rcPtr cnt s0 s1 sc rest h.2, List.getD,
        List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]

private theorem step_keccak24_of_check {fn : V4Fn} {cfg : KeccakLoopCfg}
    (hCheck : checkKeccakLoop fn cfg = true)
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {sc : Nat → Val} {rcPtr : BitVec 64}
    {s0 s1 : KeccakState} {rs : RegEnv} {stack : List (BitVec 8)}
    (hLen : stack.length = 34800)
    (hSpills : ∀ p ∈ cfg.inSpills,
      (stack.drop p.1).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0 s1 p.2)))
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 34800 →
      (∀ idx < 34800, (∀ off ∈ cfg.writtenOffs, idx < off ∨ off + 16 ≤ idx) →
        stack'[idx]? = stack[idx]?) →
      (∀ p ∈ cfg.exitSpills,
        (stack'.drop p.1).take 16 =
          Val.encodeLE .w128 (.v128 (dualLane (keccakF1600 s0) (keccakF1600 s1) p.2))) →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop cfg.exitBlk
        (cfg.exitParams.map (KParamSpec.eval sc rcPtr 192#64 (keccakF1600 s0) (keccakF1600 s1))) rs
        [.init (ab 0) .full stack', .init rcPtr .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop cfg.head
      (cfg.inParams.map (KParamSpec.eval sc rcPtr 0#64 s0 s1)) rs
      [.init (ab 0) .full stack, .init rcPtr .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  unfold checkKeccakLoop at hCheck
  simp only [Bool.and_eq_true, List.all_eq_true] at hCheck
  rcases hCheck with ⟨⟨⟨⟨⟨hInP, hExP⟩, _⟩, hExSp⟩, hSl⟩, hFlat⟩
  have hInEq := evalLoopParams_of_kParamSpec (ab 0) rcPtr 0#64 s0 s1 sc cfg.inParams (List.all_eq_true.mpr hInP)
  have hExEq := evalLoopExitArgs_of_kParamSpec (ab 0) rcPtr 192#64 (keccakF1600 s0) (keccakF1600 s1) sc cfg.exitParams (List.all_eq_true.mpr hExP)
  rw [← hInEq]
  refine bufReaches_keccak24_of_check cfg.toShared hFlat (stkIdx := 0) (rcIdx := 1)
    (by decide) (by omega) hLen ?_ rfl rfl ?_
  · intro p hp k hk
    simp only [MlKemV5RejKeccak.KeccakLoopCfg.inSlots, List.mem_map] at hp
    rcases hp with ⟨⟨o, inL, outL⟩, hMem, rfl⟩
    dsimp only at hk
    have hSlO := hSl (o, inL, outL) hMem
    have hOLt : o < 34800 := Nat.blt_eq.mp hSlO.1
    have hToNat : (BitVec.ofNat 64 o).toNat = o := by
      simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [hToNat]
    simp only [KeccakLoopCfg.toShared, MlKemV5RejKeccak.KeccakLoopCfg.ofSpills, List.mem_map] at hMem
    rcases hMem with ⟨o', _, hEq⟩
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, hInL, _⟩
    rw [← hInL] at hk
    simp only [Option.map_eq_some_iff] at hk
    rcases hk with ⟨⟨o2, l2⟩, hFind, rfl⟩
    have hMemIn := List.mem_of_find?_eq_some hFind
    have hEqO : o2 = o' := by
      have hP := List.find?_some hFind
      exact beq_iff_eq.mp hP
    subst hEqO
    exact hSpills (o2, l2) hMemIn
  · intro stack' hLen' hOutSlots hPres'
    change BufReaches _ _ _ _ _ _ (evalLoopExitArgs _ _ _ _ _ (cfg.exitParams.map KParamSpec.toExitDesc)) _ _ _
    rw [hExEq]
    refine hCont stack' hLen' ?_ ?_
    · intro idx _ hNotWr
      exact hPres' idx fun o ho => by
        simp only [List.mem_map] at ho
        rcases ho with ⟨⟨o', inL, outL⟩, hMem, rfl⟩
        exact hNotWr o' (List.contains_iff_mem.mp (hSl (o', inL, outL) hMem).2)
    · intro p hp
      have hInfo := hExSp p hp
      have hMemOut : (BitVec.ofNat 64 p.1, some p.2) ∈ cfg.toShared.outSlots :=
        List.contains_iff_mem.mp hInfo.2
      have hOut := hOutSlots (BitVec.ofNat 64 p.1, some p.2) hMemOut p.2 rfl
      have hP1 : p.1 < 34800 := by
        have hWr : p.1 ∈ cfg.writtenOffs := List.contains_iff_mem.mp hInfo.1
        have hInAll : p.1 ∈ (cfg.writtenOffs ++ cfg.inSpills.map Prod.fst ++ cfg.exitSpills.map Prod.fst).eraseDups :=
          List.mem_eraseDups.mpr (List.mem_append_left _ (List.mem_append_left _ hWr))
        have hIn : p.1 ∈ cfg.toShared.slots.map Prod.fst := by
          simp only [KeccakLoopCfg.toShared, MlKemV5RejKeccak.KeccakLoopCfg.ofSpills, List.map_map, Function.comp_def]
          simpa using hInAll
        simp only [List.mem_map] at hIn
        rcases hIn with ⟨s, hs, hEq⟩
        have hLtS := Nat.blt_eq.mp (hSl s hs).1
        omega
      have hToNat : (BitVec.ofNat 64 p.1).toNat = p.1 := by
        simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      rw [hToNat] at hOut
      exact hOut

/-! ### Instantiation of all 8 Keccak-f[1600] 24-round loops (`K1`–`K8`) -/

private def k1Cfg : KeccakLoopCfg where
  head := 91
  body := [92, 93]
  tail := 94
  exitBlk := 95
  inParams := [.cnt, .rcPtr, .sc 2, .sc 3, .sc 4, .sc 5, .sc 6, .lane 0, .sc 8, .sc 9, .sc 10,
    .sc 11, .lane 22, .lane 3, .lane 19, .lane 9, .lane 8, .lane 23, .lane 11, .lane 6, .lane 1,
    .lane 20, .lane 18, .lane 2, .lane 24, .lane 10, .lane 13, .lane 5, .lane 12, .lane 21,
    .lane 17, .lane 16, .lane 15, .lane 4, .lane 14]
  inSpills := [(1744, 7)]
  exitParams := [.rcPtr, .sc 2, .sc 3, .sc 4, .sc 5, .sc 6, .lane 0, .sc 8, .sc 9, .sc 10, .sc 11,
    .lane 22, .lane 19, .lane 9, .lane 8, .lane 23, .lane 11, .lane 6, .lane 20, .lane 18, .lane 24,
    .lane 10, .lane 13, .lane 5, .lane 12, .lane 21, .lane 17, .lane 16, .lane 15, .lane 4, .lane 14]
  exitSpills := [(1616, 1), (1632, 2), (1744, 7), (2176, 3)]
  writtenOffs := [1616, 1632, 1648, 1664, 1744, 1760, 1776, 1792, 2176, 2544]

private def k2Cfg : KeccakLoopCfg where
  head := 96
  body := [97]
  tail := 98
  exitBlk := 99
  inParams := [.cnt, .rcPtr, .sc 2, .sc 3, .sc 4, .sc 5, .sc 6, .sc 7, .sc 8, .sc 9, .sc 10,
    .lane 3, .lane 17, .lane 0, .lane 18, .lane 14, .lane 20, .lane 19, .lane 23, .lane 6, .lane 1,
    .lane 15, .lane 13, .lane 16, .lane 5, .lane 8, .lane 24, .lane 21, .lane 2, .lane 12, .lane 22,
    .lane 11, .lane 10]
  inSpills := [(1568, 7), (1600, 9), (1984, 4)]
  exitParams := [.rcPtr, .sc 2, .sc 3, .sc 4, .sc 5, .sc 6, .sc 7, .sc 8, .sc 9, .sc 10,
    .lane 3, .lane 17, .lane 0, .lane 18, .lane 14, .lane 20, .lane 19, .lane 23, .lane 6, .lane 15,
    .lane 13, .lane 16, .lane 5, .lane 8, .lane 24, .lane 21, .lane 2, .lane 12, .lane 22, .lane 11,
    .lane 10]
  exitSpills := [(1552, 1), (1568, 7), (1600, 9), (1984, 4)]
  writtenOffs := [1552, 1568, 1584, 1600, 1712, 1728, 1984, 2128, 2448, 2544]

private def k3Cfg : KeccakLoopCfg where
  head := 100
  body := [101, 102]
  tail := 103
  exitBlk := 104
  inParams := [.cnt, .rcPtr, .sc 2, .sc 3, .sc 4, .sc 5, .sc 6, .sc 7, .sc 8, .sc 9, .sc 10,
    .lane 8, .lane 1, .lane 19, .lane 2, .lane 18, .lane 15, .lane 14, .lane 23, .lane 24, .lane 5,
    .lane 6, .lane 20, .lane 16, .lane 11, .lane 7, .lane 10, .lane 9, .lane 22, .lane 21, .lane 12,
    .lane 3, .lane 17, .lane 0, .lane 13]
  inSpills := [(1696, 4)]
  exitParams := [.rcPtr, .sc 2, .sc 3, .sc 4, .sc 5, .sc 6, .sc 7, .sc 8, .sc 9, .sc 10,
    .lane 8, .lane 1, .lane 19, .lane 2, .lane 18, .lane 15, .lane 14, .lane 23, .lane 24, .lane 5,
    .lane 6, .lane 20, .lane 16, .lane 11, .lane 7, .lane 10, .lane 9, .lane 22, .lane 21, .lane 12,
    .lane 3, .lane 17, .lane 0, .lane 13]
  exitSpills := [(1360, 1), (1376, 2), (1392, 3), (1696, 4)]
  writtenOffs := [1360, 1376, 1392, 1408, 1424, 1520, 1536, 1696, 2160, 2480, 2544]

private def k4Cfg : KeccakLoopCfg where
  head := 105
  body := [106, 107]
  tail := 108
  exitBlk := 109
  inParams := [.cnt, .rcPtr, .sc 2, .sc 3, .sc 4, .sc 5, .sc 6, .sc 7, .sc 8, .sc 9, .sc 10,
    .lane 1, .lane 3, .lane 0, .lane 2, .lane 11, .lane 10, .lane 14, .lane 23, .lane 24, .lane 5,
    .lane 7, .lane 4, .lane 12, .lane 16, .lane 19, .lane 8, .lane 18, .lane 9, .lane 22, .lane 21,
    .lane 20, .lane 15, .lane 17, .lane 6, .lane 13]
  inSpills := []
  exitParams := [.rcPtr, .sc 2, .sc 3, .sc 4, .sc 5, .sc 6, .sc 7, .sc 8, .sc 9, .sc 10,
    .lane 1, .lane 0, .lane 11, .lane 10, .lane 14, .lane 23, .lane 24, .lane 7, .lane 12, .lane 16,
    .lane 19, .lane 8, .lane 18, .lane 9, .lane 22, .lane 21, .lane 20, .lane 15, .lane 17, .lane 13]
  exitSpills := [(1824, 5), (1904, 6), (2464, 3), (2528, 2), (2544, 4)]
  writtenOffs := [1824, 1888, 1904, 1920, 1936, 1952, 2160, 2432, 2464, 2480, 2496, 2512, 2528, 2544]

private def k5Cfg : KeccakLoopCfg where
  head := 110
  body := [111, 112]
  tail := 113
  exitBlk := 114
  inParams := [.cnt, .rcPtr, .sc 2, .sc 3, .sc 4, .sc 5, .sc 6, .sc 7, .sc 8, .sc 9, .sc 10,
    .lane 14, .lane 7, .lane 12, .lane 24, .lane 19, .lane 5, .lane 6, .lane 21, .lane 13, .lane 23,
    .lane 10, .lane 16, .lane 22, .lane 2, .lane 18, .lane 17, .lane 20, .lane 15, .lane 11,
    .lane 0, .lane 1]
  inSpills := [(2064, 9), (1680, 3), (1968, 8), (2096, 4)]
  exitParams := [.rcPtr, .sc 2, .sc 3, .sc 4, .sc 5, .sc 6, .sc 7, .sc 8, .sc 9, .sc 10,
    .lane 14, .lane 7, .lane 12, .lane 24, .lane 19, .lane 5, .lane 6, .lane 21, .lane 13, .lane 23,
    .lane 10, .lane 16, .lane 22, .lane 2, .lane 18, .lane 17, .lane 20, .lane 15, .lane 11,
    .lane 0, .lane 1]
  exitSpills := [(1344, 1), (1680, 3), (1968, 8), (2064, 9), (2096, 4)]
  writtenOffs := [1344, 1440, 1456, 1472, 1488, 1504, 1680, 1968, 2064, 2096, 2448, 2496, 2512]

private def k6Cfg : KeccakLoopCfg where
  head := 115
  body := [116, 117]
  tail := 118
  exitBlk := 119
  inParams := [.cnt, .rcPtr, .sc 2, .sc 3, .sc 4, .sc 5, .sc 6, .lane 9, .lane 16,
    .sc 9, .sc 10, .sc 11, .sc 12, .lane 8, .lane 0, .lane 22, .lane 1, .lane 17, .lane 14,
    .lane 2, .lane 10, .lane 24, .lane 18, .lane 23, .lane 19, .lane 20, .lane 11, .lane 21]
  inSpills := [(2400, 6), (2032, 7), (1856, 12), (2336, 3), (2368, 13), (2512, 4), (2000, 15),
    (2352, 5)]
  exitParams := [.rcPtr, .sc 2, .sc 3, .sc 4, .sc 5, .sc 6, .lane 9, .lane 16,
    .sc 9, .sc 10, .sc 11, .sc 12, .lane 8, .lane 0, .lane 22, .lane 1, .lane 17, .lane 14,
    .lane 2, .lane 10, .lane 24, .lane 18, .lane 23, .lane 19, .lane 20, .lane 11, .lane 21]
  exitSpills := [(1856, 12), (2000, 15), (2032, 7), (2336, 3), (2352, 5), (2368, 13), (2400, 6),
    (2512, 4)]
  writtenOffs := [1840, 1856, 1872, 2000, 2016, 2032, 2048, 2128, 2336, 2352, 2368, 2384, 2400,
    2416, 2448, 2496, 2512]

private def k7Cfg : KeccakLoopCfg where
  head := 174
  body := [175, 176]
  tail := 177
  exitBlk := 178
  inParams := [.sc 0, .cnt, .rcPtr, .sc 3, .sc 4, .sc 5, .sc 6, .sc 7, .lane 0, .lane 4,
    .sc 10, .sc 11, .sc 12, .sc 13, .lane 5, .lane 10, .lane 1, .lane 23, .lane 20, .lane 3,
    .lane 16, .lane 17, .lane 14, .lane 7, .lane 19, .lane 22, .lane 11, .lane 12, .lane 21,
    .lane 8, .lane 6, .lane 18, .lane 9, .lane 24, .lane 13, .lane 2]
  inSpills := [(2208, 15)]
  exitParams := [.sc 0, .rcPtr, .sc 3, .sc 4, .sc 5, .sc 6, .sc 7, .lane 0, .lane 4,
    .sc 10, .sc 11, .sc 12, .sc 13, .lane 5, .lane 10, .lane 1, .lane 23, .lane 20, .lane 3,
    .lane 16, .lane 17, .lane 14, .lane 7, .lane 19, .lane 22, .lane 11, .lane 12, .lane 21,
    .lane 8, .lane 6, .lane 18, .lane 9, .lane 24, .lane 13, .lane 2]
  exitSpills := [(2208, 15), (2224, 1), (2528, 2), (2544, 4)]
  writtenOffs := [2176, 2208, 2224, 2272, 2288, 2304, 2320, 2432, 2464, 2480, 2528, 2544]

private def k8Cfg : KeccakLoopCfg where
  head := 180
  body := [181, 182]
  tail := 183
  exitBlk := 184
  inParams := [.sc 0, .sc 1, .sc 2, .cnt, .rcPtr, .sc 5, .sc 6, .sc 7, .sc 8, .sc 9, .sc 10,
    .sc 11, .sc 12, .sc 13, .lane 14, .lane 17, .lane 8, .lane 16, .lane 20, .lane 12, .lane 22,
    .lane 15, .lane 19, .lane 13, .lane 24, .lane 0, .lane 21, .lane 23, .lane 11, .lane 6,
    .lane 18, .lane 7]
  inSpills := [(2256, 1), (2192, 2), (2336, 3), (2496, 9), (2352, 5), (2240, 10), (2512, 4)]
  exitParams := [.sc 0, .sc 1, .sc 2, .rcPtr, .sc 5, .sc 6, .sc 7, .sc 8, .sc 9, .sc 10,
    .sc 11, .sc 12, .sc 13, .lane 14, .lane 17, .lane 8, .lane 16, .lane 20, .lane 12, .lane 22,
    .lane 15, .lane 19, .lane 13, .lane 24, .lane 0, .lane 21, .lane 23, .lane 11, .lane 6,
    .lane 18, .lane 7]
  exitSpills := [(2192, 2), (2240, 10), (2256, 1), (2336, 3), (2352, 5), (2496, 9), (2512, 4)]
  writtenOffs := [2176, 2192, 2240, 2256, 2336, 2352, 2368, 2384, 2400, 2416, 2448, 2496, 2512]

private theorem k1_check : checkKeccakLoop mlkemV5KyberDec_l1 k1Cfg = true := by decide
private theorem k2_check : checkKeccakLoop mlkemV5KyberDec_l1 k2Cfg = true := by decide
private theorem k3_check : checkKeccakLoop mlkemV5KyberDec_l1 k3Cfg = true := by decide
private theorem k4_check : checkKeccakLoop mlkemV5KyberDec_l1 k4Cfg = true := by decide
private theorem k5_check : checkKeccakLoop mlkemV5KyberDec_l1 k5Cfg = true := by decide
private theorem k6_check : checkKeccakLoop mlkemV5KyberDec_l1 k6Cfg = true := by decide
private theorem k7_check : checkKeccakLoop mlkemV5KyberDec_l1 k7Cfg = true := by decide
private theorem k8_check : checkKeccakLoop mlkemV5KyberDec_l1 k8Cfg = true := by decide

/-! ## Section 3: Shared 16-Candidate Rejection-Sampling Ladder Prover (`R1`, `R2`, via `MlKemV5RejKeccak`) -/

private def mkRejInitEnv (ninv curIdx hwsIdx sampledIdx : Nat) : List RVal :=
  (List.range ninv).map fun i =>
    if i == curIdx then .ldAddr 11
    else if i == hwsIdx then .slotPtr
    else if i == sampledIdx then .sampled
    else .pass i

private def kyberDecRej1TopoOffs : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 20, 7, 21, 8, 22, 9, 23, 10, 24, 11, 25, 12, 26, 13, 27, 14, 28,
   15, 29, 16, 30, 17, 31, 18, 19, 32, 33]

private def kyberDecRej2TopoOffs : List Nat :=
  [0, 1, 18, 2, 19, 3, 4, 20, 5, 21, 6, 22, 7, 23, 8, 24, 9, 25, 10, 26, 11, 27, 12, 28,
   13, 29, 14, 30, 15, 31, 16, 17, 32, 33]

private def checkRejCfg (fn : V4Fn) (exitBid ninv curIdx hwsIdx sampledIdx entryBid : Nat) : Bool :=
  let initEnv := mkRejInitEnv ninv curIdx hwsIdx sampledIdx
  let topoOffs := if Nat.beq entryBid 191 then kyberDecRej2TopoOffs else kyberDecRej1TopoOffs
  (curIdx != hwsIdx) && (curIdx != sampledIdx) && (hwsIdx != sampledIdx) &&
  MlKemV5RejKeccak.checkRejLadderWith fn entryBid exitBid initEnv (initEnv ++ [.acc 0])
    (topoOffs.map (· + entryBid))

private theorem map_denote_mkRejInitEnv
    (invVals : List Val) (ab0 : BitVec 64) (chunkOff hwsOff sampled acc ninv curIdx hwsIdx sampledIdx : Nat)
    (chunk : List (BitVec 8))
    (hLen : invVals.length = ninv)
    (hNe1 : curIdx ≠ hwsIdx) (hNe2 : curIdx ≠ sampledIdx) (hNe3 : hwsIdx ≠ sampledIdx)
    (hCur : invVals.getD curIdx (.int .w64 0#64) = .int .w64 (ab0 + BitVec.ofNat 64 (chunkOff + 11)))
    (hHws : invVals.getD hwsIdx (.int .w64 0#64) = .int .w64 (ab0 + BitVec.ofNat 64 hwsOff))
    (hSamp : invVals.getD sampledIdx (.int .w64 0#64) = .int .w64 (BitVec.ofNat 64 sampled)) :
    (mkRejInitEnv ninv curIdx hwsIdx sampledIdx).map
      (RVal.denote invVals sampled (ab0 + BitVec.ofNat 64 hwsOff) (ab0 + BitVec.ofNat 64 chunkOff) chunk acc) =
      invVals := by
  apply List.ext_getElem?
  intro i
  simp only [mkRejInitEnv, List.map_map, List.getElem?_map]
  by_cases hi : i < ninv
  · rw [List.getElem?_range hi]
    have hi' : i < invVals.length := by omega
    rw [List.getElem?_eq_getElem hi']
    simp only [Option.map_some, Option.some.injEq, Function.comp_def]
    by_cases h1 : i = curIdx
    · subst h1
      simp only [beq_self_eq_true, ↓reduceIte, RVal.denote, bv64_add_ofNat_add]
      have hG : invVals.getD i (.int .w64 0#64) = invVals[i] := by
        simp [List.getD, List.getElem?_eq_getElem hi']
      rw [← hG, hCur]
    · simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : i = hwsIdx
      · subst h2
        simp only [beq_self_eq_true, ↓reduceIte, RVal.denote]
        have hG : invVals.getD i (.int .w64 0#64) = invVals[i] := by
          simp [List.getD, List.getElem?_eq_getElem hi']
        rw [← hG, hHws]
      · simp only [beq_eq_false_iff_ne.mpr h2, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : i = sampledIdx
        · subst h3
          simp only [beq_self_eq_true, ↓reduceIte, RVal.denote]
          have hG : invVals.getD i (.int .w64 0#64) = invVals[i] := by
            simp [List.getD, List.getElem?_eq_getElem hi']
          rw [← hG, hSamp]
        · simp only [beq_eq_false_iff_ne.mpr h3, Bool.false_eq_true, ↓reduceIte, RVal.denote,
            List.getD, List.getElem?_eq_getElem hi', Option.getD_some]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]; rfl

private theorem step_rejChunk_of_check {fn : V4Fn}
    {exitBid ninv curIdx hwsIdx sampledIdx entryBid : Nat}
    (hCheck : checkRejCfg fn exitBid ninv curIdx hwsIdx sampledIdx entryBid = true)
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {extra : BufMem}
    {invVals : List Val} {chunkOff hwsOff sampled : Nat}
    {chunk : List (BitVec 8)} {hws : List (BitVec 16)} {stack : List (BitVec 8)}
    (hInvLen : invVals.length = ninv)
    (hLen : stack.length = 34800)
    (hChunkFit : chunkOff + 24 ≤ 34800) (hHwsFit : hwsOff + 544 ≤ 34800)
    (hDisj : chunkOff + 24 ≤ hwsOff ∨ hwsOff + 544 ≤ chunkOff)
    (hChunkSl : (stack.drop chunkOff).take 24 = chunk)
    (hHwsLen : hws.length = 272)
    (hHwsSl : (stack.drop hwsOff).take 544 = packHalfwordsLE hws)
    (hCurInv : invVals.getD curIdx (.int .w64 0#64) = .int .w64 (ab 0 + BitVec.ofNat 64 (chunkOff + 11)))
    (hHwsInv : invVals.getD hwsIdx (.int .w64 0#64) = .int .w64 (ab 0 + BitVec.ofNat 64 hwsOff))
    (hSampInv : invVals.getD sampledIdx (.int .w64 0#64) = .int .w64 (BitVec.ofNat 64 sampled))
    (hSampLt : sampled < 256)
    (hCont : ∀ stackOut : List (BitVec 8),
      stackOut.length = 34800 →
      (stackOut.drop hwsOff).take 544 =
        packHalfwordsLE (rejWriteCandidates hws sampled (parseRej12Chunk24 chunk)) →
      (∀ idx < 34800, (idx < hwsOff ∨ hwsOff + 544 ≤ idx) → stackOut[idx]? = stack[idx]?) →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop exitBid
        (invVals ++ [.int .w64 (BitVec.ofNat 64 (parseRej12Chunk24 chunk).length)]) rs
        (.init (ab 0) .full stackOut :: extra) arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop entryBid invVals rs
      (.init (ab 0) .full stack :: extra) arm64BufRawSem := by
  unfold checkRejCfg at hCheck
  simp only [Bool.and_eq_true, bne_iff_ne] at hCheck
  rcases hCheck with ⟨⟨⟨hNe1, hNe2⟩, hNe3⟩, hLadder⟩
  have hInitEq := map_denote_mkRejInitEnv invVals (ab 0) chunkOff hwsOff sampled 0 ninv
    curIdx hwsIdx sampledIdx chunk hInvLen hNe1 hNe2 hNe3 hCurInv hHwsInv hSampInv
  have hExitEq := map_denote_mkRejInitEnv invVals (ab 0) chunkOff hwsOff sampled
    (parseRej12Chunk24 chunk).length ninv curIdx hwsIdx sampledIdx chunk hInvLen hNe1 hNe2 hNe3
    hCurInv hHwsInv hSampInv
  rw [← hChunkSl] at hInitEq hExitEq
  rw [← hInitEq]
  refine MlKemV5RejKeccak.bufReaches_rejLadderWith_flat_of_check hLadder hSampLt
    (stkIdx := 0) (slotOff := hwsOff) (rateOff := chunkOff) (stkLen := 34800)
    hHwsFit hChunkFit (by omega) hLen (by omega) hHwsLen hHwsSl rfl ?_
  intro stackOut hLenOut hSlotOut hPresOut
  simp only [List.map_append, List.map_cons, List.map_nil, RVal.denote, Nat.add_zero,
    List.set_cons_zero] at hSlotOut ⊢
  rw [hExitEq, hChunkSl]
  rw [hChunkSl] at hSlotOut
  exact hCont stackOut hLenOut hSlotOut (fun idx _ hOut => hPresOut idx hOut)

private theorem r1_ladder_check :
    checkRejCfg mlkemV5KyberDec_l1 129 32 29 28 17 132 = true := by rfl_kernel

private theorem r2_ladder_check :
    checkRejCfg mlkemV5KyberDec_l1 188 33 31 30 15 191 = true := by rfl_kernel

/-! ### Section 3d: `R1` (`b128..b127 -> b166`) & `R2` (`b187..b186 -> b225`) Loop Wrappers -/

private theorem rejChunksFoldPure_zero (buf : List (BitVec 8)) (sampled : Nat) (hws : List (BitVec 16)) :
    rejChunksFoldPure buf 0 sampled hws = (sampled, hws) := rfl

private theorem rejChunksFoldPure_succ (buf : List (BitVec 8)) (n sampled : Nat) (hws : List (BitVec 16)) :
    rejChunksFoldPure buf (n + 1) sampled hws =
      let res1 := rejChunkStepPure sampled hws (buf.take 24)
      rejChunksFoldPure (buf.drop 24) n res1.1 res1.2 := by
  unfold rejChunksFoldPure
  rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  simp only [Nat.mul_zero, List.drop_zero]
  refine congrArg (fun f => List.foldl f _ _) (funext fun p => funext fun i => ?_)
  simp only [List.drop_drop, show 24 * (i + 1) = 24 + 24 * i by omega]

private theorem rejChunkStepPure_sampled_le (sampled : Nat) (hws : List (BitVec 16))
    (chunk : List (BitVec 8)) (hLe : sampled ≤ 271) :
    (rejChunkStepPure sampled hws chunk).1 ≤ 271 := by
  unfold rejChunkStepPure
  split
  · dsimp only; have hC := parseRej12Chunk24_length_le_16 chunk; omega
  · exact hLe

private theorem rejChunkStepPure_hws_length (sampled : Nat) (hws : List (BitVec 16))
    (chunk : List (BitVec 8)) :
    (rejChunkStepPure sampled hws chunk).2.length = hws.length := by
  unfold rejChunkStepPure; split <;> simp

private theorem rejChunksFoldPure_sampled_le (buf : List (BitVec 8)) (n sampled : Nat)
    (hws : List (BitVec 16)) (hLe : sampled ≤ 271) :
    (rejChunksFoldPure buf n sampled hws).1 ≤ 271 := by
  induction n generalizing buf sampled hws with
  | zero => exact hLe
  | succ n ih =>
    rw [rejChunksFoldPure_succ]
    exact ih _ _ _ (rejChunkStepPure_sampled_le sampled hws _ hLe)

private theorem rejChunksFoldPure_hws_length (buf : List (BitVec 8)) (n sampled : Nat)
    (hws : List (BitVec 16)) :
    (rejChunksFoldPure buf n sampled hws).2.length = hws.length := by
  induction n generalizing buf sampled hws with
  | zero => rfl
  | succ n ih =>
    rw [rejChunksFoldPure_succ]
    exact (ih _ _ _).trans (rejChunkStepPure_hws_length sampled hws _)

private theorem val_encodeLE_w64_eq_leBytes64 (v : BitVec 64) :
    Val.encodeLE .w64 (.int .w64 v) = leBytes64 v := rfl

/-! ## Section 4: Tracked 8/16-Byte Symbolic Evaluator & Glue Segments -/

/-! ### Section 4a: `MlKemV5SymEngine` Compatibility Adapter (`stepLogOpsLoc`, `runLogBrChain`) -/

private theorem val_encodeLE_w128_eq_split64 (v : BitVec 128) :
    Val.encodeLE .w128 (.v128 v) =
      Val.encodeLE .w64 (.int .w64 (lane64 v 0)) ++ Val.encodeLE .w64 (.int .w64 (lane64 v 1)) := by
  unfold Val.encodeLE lane64 leBytes128 leBytes64 Val.as128 Val.as64
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_solve

private theorem val_encodeLE_w64_length (v : BitVec 64) :
    (Val.encodeLE .w64 (.int .w64 v)).length = 8 := rfl

private theorem val_decodeLE_encodeLE_w64 (v : BitVec 64) :
    Val.decodeLE .w64 (Val.encodeLE .w64 (.int .w64 v)) = .int .w64 v := by
  simp [Val.decodeLE_encodeLE, Val.ty]

private abbrev TVal := ExtVal
private def extCfgAny : ExtCfg := { align0 := false, allowAny := true }
private def extCfgAlignAny : ExtCfg := { align0 := true, allowAny := true }
private def emptySymMap : SymId → Int → Option ExtVal := fun _ _ => none
private def emptyAllocaMap : AllocaId → Int → Option ExtVal := fun _ _ => none

private def mkC16 (xs : List (Nat × BitVec 128)) : List (Nat × MemW × ExtVal) :=
  xs.map fun p => (p.1, .w128, .val (.v128 p.2))

private def lookup16 (slots : List (Nat × MemW × ExtVal)) (off : Nat) : Option (BitVec 128) :=
  match lookupSlot off .w128 slots with
  | some (.val (.v128 v)) => some v
  | _ => none

private def clobTo8 : List (Nat × Nat) → List Nat
  | [] => []
  | (o, n) :: rest =>
    if n == 8 then o :: clobTo8 rest
    else if n == 16 then (o + 8) :: o :: clobTo8 rest
    else (List.range n).map (o + ·) ++ clobTo8 rest

private theorem clobTo8_append : ∀ l1 l2 : List (Nat × Nat), clobTo8 (l1 ++ l2) = clobTo8 l1 ++ clobTo8 l2
  | [], _ => rfl
  | (o, n) :: rest, l2 => by
      simp only [List.cons_append, clobTo8, clobTo8_append rest l2]
      split_ifs <;> simp [List.append_assoc]

private theorem clobTo8_disjoint : ∀ (clob : List (Nat × Nat)) {idx : Nat},
    (∀ off ∈ clobTo8 clob, idx < off ∨ off + 8 ≤ idx) →
    allDisjoint clob idx 1 = true
  | [], _, _ => rfl
  | (o, n) :: rest, idx, h => by
      simp only [allDisjoint, List.all_cons, Bool.and_eq_true, disjointRange_iff]
      simp only [clobTo8] at h
      by_cases h8 : n = 8
      · subst h8; simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons] at h
        refine ⟨by have := h o (Or.inl rfl); omega,
          clobTo8_disjoint rest fun off ho => h off (Or.inr ho)⟩
      · simp only [beq_eq_false_iff_ne.mpr h8, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h16 : n = 16
        · subst h16; simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons] at h
          refine ⟨by have h1 := h (o + 8) (Or.inl rfl); have h2 := h o (Or.inr (Or.inl rfl)); omega,
            clobTo8_disjoint rest fun off ho => h off (Or.inr (Or.inr ho))⟩
        · simp only [beq_eq_false_iff_ne.mpr h16, Bool.false_eq_true, ↓reduceIte,
            List.mem_append, List.mem_map, List.mem_range] at h
          refine ⟨?_, clobTo8_disjoint rest fun off ho => h off (Or.inr ho)⟩
          by_contra hNot
          have hk : idx - o < n := by omega
          have hBad := h idx (Or.inl ⟨idx - o, hk, by omega⟩)
          omega

private theorem extBuf_matches_lookup16 {bases : Nat → BitVec 64} {eb : ExtBuf}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hM : eb.Matches bases (.init base dq bs)) {off : Nat} {v : BitVec 128}
    (hLk : lookup16 eb.slots off = some v) :
    True ∧ off + 16 ≤ eb.len ∧ (bs.drop off).take 16 = Val.encodeLE .w128 (.v128 v) := by
  unfold lookup16 at hLk
  cases hS : lookupSlot off .w128 eb.slots with
  | none => rw [hS] at hLk; cases hLk
  | some ev =>
    rw [hS] at hLk
    cases ev with
    | val vl =>
      cases vl with
      | v128 v' =>
        simp only [Option.some.injEq] at hLk; subst hLk
        have hG := hM.get_slot128 hS
        rcases hM with ⟨_, hEq, hLen, _, _, _, _⟩; cases hEq
        exact ⟨trivial, by omega, hG.2⟩
      | _ => cases hLk
    | _ => cases hLk

private def evalGlueRaw (id : RawId) (ins : List Val) : Option (List Val) :=
  match id with
  | 0x0107 => match ins with | [.v128 v] => some [.int .w64 (v.truncate 64)] | _ => none
  | 0x0111 => match ins with | [.v128 vn] => some [.int .w64 (vn.truncate 64)] | _ => none
  | 0x0343 => match ins with | [.v128 vn, .v128 vm] => some [.v128 (vn ||| vm)] | _ => none
  | 0x03a3 => match ins with | [.v128 vd, .v128 vn, .v128 vm] => some [.v128 (((vn ^^^ vm) &&& vd) ^^^ vm)] | _ => none
  | 0x03c3 => match ins with | [.v128 vd, .v128 vn, .v128 vm] => some [.v128 (vd ^^^ ((vd ^^^ vn) &&& vm))] | _ => none
  | 0x05ef => match ins with | [.v128 vn] => some [.v128 (simdFneg2d vn)] | _ => none
  | 0x083b => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdZip1_2d vn vm)] | _ => none
  | 0x083f => match ins with | [.v128 vn, .v128 vm] => some [.v128 (simdZip2_2d vn vm)] | _ => none
  | 0x08b8 => match ins with | [.v128 vn] => some [.v128 ((lane64 vn 1).zeroExtend 128)] | _ => none
  | 0x1413 => match ins with | [.v128 vd, .int .w64 xn] => some [.v128 (simdIns8 vd 0 (xn.truncate 8))] | _ => none
  | 0x1480 => match ins with | [.v128 vn] => some [.v128 (dup2x64 (lane64 vn 0))] | _ => none
  | 0x1580 => match ins with | [.v128 vn] => some [.v128 (dup2x64 (lane64 vn 1))] | _ => none
  | 0x1587 => match ins with | [.v128 vn] => some [.int .w64 (lane64 vn 1)] | _ => none
  | _ => none

private theorem evalGlueRaw_eq_evalMlKemRaw (id : RawId) (ins outs : List Val)
    (h : evalGlueRaw id ins = some outs) : MlKemV5BufSim.evalMlKemRaw id ins = some outs := by
  unfold evalGlueRaw at h
  split at h
  all_goals try cases h
  all_goals (split at h <;> cases h; rfl)


/-! #### Fast O(1)-store Write-Log Chain Stepper (via `MlKemV5SymEngine.stepLogOpsFast`) -/

private theorem lookupNat_mem' {α : Type} : ∀ {xs : List (Nat × α)} {k : Nat} {v : α},
    lookupNat xs k = some v → (k, v) ∈ xs
  | [], _, _, h => by cases h
  | (k', v') :: rest, k, v, h => by
    simp only [lookupNat] at h
    split at h
    · rename_i hEq; cases h; rw [Nat.eq_of_beq_eq_true hEq]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookupNat_mem' h)

private def kdListToTrie {α : Type} : List (Nat × α) → MlKemV5SymEngine.NatTrie (Nat × α)
  | [] => .empty
  | p :: rest => (kdListToTrie rest).set (Nat.shiftRight p.1 3) (some p)

private theorem kdListToTrie_mem {α : Type} :
    ∀ {xs : List (Nat × α)} {k : Nat} {p : Nat × α},
      (kdListToTrie xs).get? k = some p → p ∈ xs
  | [], _, _, h => by simp [kdListToTrie, MlKemV5SymEngine.NatTrie.get?] at h
  | x :: rest, k, p, h => by
    simp only [kdListToTrie, MlKemV5SymEngine.NatTrie.get?_set] at h
    split at h
    · cases h; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (kdListToTrie_mem h)

private def mkLogRd (c16 : List (Nat × BitVec 128)) (c8 : List (Nat × ExtVal) := []) :
    Nat → MemW → Nat → Option ExtVal
  | 0 =>
    MlKemV5RejKeccak.forceTrie (kdListToTrie c16) fun t16 =>
      MlKemV5RejKeccak.forceTrie (kdListToTrie c8) fun t8 =>
        fun w off =>
          match w with
          | .w128 =>
            match t16.get? (Nat.shiftRight off 3) with
            | some (o, v) => if Nat.beq o off then some (.val (.v128 v)) else none
            | none => none
          | .w64 =>
            match t8.get? (Nat.shiftRight off 3) with
            | some (o, ev) => if Nat.beq o off then some ev else none
            | none => none
          | _ => none
  | _ + 1 => fun _ _ => none

private theorem kdForceTrie_eq {α β : Type} (t : MlKemV5SymEngine.NatTrie α) (k : MlKemV5SymEngine.NatTrie α → β) :
    MlKemV5RejKeccak.forceTrie t k = k t := by
  cases t <;> rfl

private theorem mkLogRd_sound {bases : Nat → BitVec 64} {stack : List (BitVec 8)}
    {c16 : List (Nat × BitVec 128)} {c8 : List (Nat × ExtVal)}
    (h16 : ∀ p ∈ c16, p.1 + 16 ≤ 34800 ∧ (stack.drop p.1).take 16 = Val.encodeLE .w128 (.v128 p.2))
    (h8 : ∀ p ∈ c8, p.1 + 8 ≤ 34800 ∧
      ∃ w : BitVec 64, p.2.eval bases = .int .w64 w ∧ (stack.drop p.1).take 8 = Val.encodeLE .w64 (.int .w64 w)) :
    ∀ w off ev, mkLogRd c16 c8 0 w off = some ev →
      off + w.bytes ≤ 34800 ∧ Val.decodeLE w ((stack.drop off).take w.bytes) = ev.eval bases := by
  intro w off ev h
  unfold mkLogRd at h
  rw [kdForceTrie_eq, kdForceTrie_eq] at h
  cases w with
  | w128 =>
    dsimp only at h
    cases hG : (kdListToTrie c16).get? (Nat.shiftRight off 3) with
    | none => rw [hG] at h; cases h
    | some p =>
      rcases p with ⟨o, v⟩
      rw [hG] at h; dsimp only at h
      split at h
      · rename_i hEq
        have hO : o = off := Nat.eq_of_beq_eq_true hEq
        cases h; subst hO
        obtain ⟨hFit, hSl⟩ := h16 (o, v) (kdListToTrie_mem hG)
        exact ⟨hFit, by rw [hSl]; exact Val.decodeLE_encodeLE (w := .w128) (v := .v128 v) rfl⟩
      · cases h
  | w64 =>
    dsimp only at h
    cases hG : (kdListToTrie c8).get? (Nat.shiftRight off 3) with
    | none => rw [hG] at h; cases h
    | some p =>
      rcases p with ⟨o, ev'⟩
      rw [hG] at h; dsimp only at h
      split at h
      · rename_i hEq
        have hO : o = off := Nat.eq_of_beq_eq_true hEq
        cases h; subst hO
        obtain ⟨hFit, wv, hEv, hSl⟩ := h8 (o, ev) (kdListToTrie_mem hG)
        exact ⟨hFit, by rw [hSl, hEv]; exact val_decodeLE_encodeLE_w64 wv⟩
      · cases h
  | _ => cases h

private theorem mkLogRd_nil_mem {c16 : List (Nat × BitVec 128)} {w : MemW} {off : Nat} {ev : ExtVal}
    (h : mkLogRd c16 [] 0 w off = some ev) :
    w = .w128 ∧ ∃ v, (off, v) ∈ c16 ∧ ev = .val (.v128 v) := by
  unfold mkLogRd at h
  rw [kdForceTrie_eq, kdForceTrie_eq] at h
  cases w with
  | w128 =>
    dsimp only at h
    cases hG : (kdListToTrie c16).get? (Nat.shiftRight off 3) with
    | none => rw [hG] at h; cases h
    | some p =>
      rcases p with ⟨o, v⟩; rw [hG] at h; dsimp only at h
      split at h
      · rename_i hEq; have hO := Nat.eq_of_beq_eq_true hEq; cases h; subst hO
        exact ⟨rfl, v, kdListToTrie_mem hG, rfl⟩
      · cases h
  | w64 => simp [kdListToTrie, MlKemV5SymEngine.NatTrie.get?] at h
  | _ => cases h

private def lookupWlog16Go (off off16 : Nat) : List MlKemV5SymEngine.WriteEntry → Option (BitVec 128)
  | [] => none
  | e :: rest =>
    match e.w with
    | .w128 =>
      if Nat.beq e.off off then
        match e.sval with | .val (.v128 v) => some v | _ => none
      else if Nat.ble off16 e.off || Nat.ble (e.off + 16) off then lookupWlog16Go off off16 rest
      else none
    | _ =>
      if Nat.ble off16 e.off || Nat.ble (e.off + e.w.bytes) off then lookupWlog16Go off off16 rest
      else none

private def lookupWlog16 (wlog : List MlKemV5SymEngine.WriteEntry) (off : Nat) : Option (BitVec 128) :=
  lookupWlog16Go off (off + 16) wlog

private theorem lookupWlog16Go_eq (off : Nat) :
    ∀ wlog : List MlKemV5SymEngine.WriteEntry,
      lookupWlog16Go off (off + 16) wlog =
        match MlKemV5SymEngine.lookupWlog off .w128 wlog with
        | some (.val (.v128 v)) => some v
        | _ => none
  | [] => rfl
  | e :: rest => by
    unfold lookupWlog16Go MlKemV5SymEngine.lookupWlog
    cases hW : e.w with
    | w128 =>
      simp only [MemW.bytes, beq_self_eq_true, Bool.and_true, MlKemV5BufSim.disjointRange]
      by_cases hOff : Nat.beq e.off off = true
      · have hEq : e.off = off := Nat.eq_of_beq_eq_true hOff
        have hNotD : (Nat.ble (off + 16) e.off || Nat.ble (e.off + 16) off) = false := by
          rw [hEq, Bool.or_self]; exact Bool.eq_false_iff.mpr fun h => by rw [Nat.ble_eq] at h; omega
        simp only [hOff, Bool.true_and, ↓reduceIte]
        cases hSv : e.sval with
        | val vl => cases vl <;> simp [extValMatchesWidth, hNotD]
        | _ => simp [extValMatchesWidth, hNotD]
      · simp only [hOff, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        by_cases hD : (Nat.ble (off + 16) e.off || Nat.ble (e.off + 16) off) = true
        · simp only [hD, ↓reduceIte]; exact lookupWlog16Go_eq off rest
        · simp only [hD, Bool.false_eq_true, ↓reduceIte]
    | w8 | w16 | w32 | w64 =>
      simp only [MemW.bytes, MlKemV5BufSim.disjointRange]
      have hNe : (e.w == MemW.w128) = false := by rw [hW]; rfl
      simp only [hW] at hNe
      simp only [hNe, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      by_cases hD : (Nat.ble (off + 16) e.off || Nat.ble (e.off + e.w.bytes) off) = true
      · simp only [hW, MemW.bytes] at hD; simp only [hD, ↓reduceIte]; exact lookupWlog16Go_eq off rest
      · simp only [hW, MemW.bytes] at hD; simp only [hD, Bool.false_eq_true, ↓reduceIte]

private def lookupWlog8Go (off off8 : Nat) : List MlKemV5SymEngine.WriteEntry → Option ExtVal
  | [] => none
  | e :: rest =>
    match e.w with
    | .w64 =>
      if Nat.beq e.off off then
        if extValMatchesWidth .w64 e.sval then some e.sval else none
      else if Nat.ble off8 e.off || Nat.ble (e.off + 8) off then lookupWlog8Go off off8 rest else none
    | .w128 =>
      if Nat.beq e.off off then
        match e.sval with | .val (.v128 v) => some (.val (.int .w64 (lane64 v 0))) | _ => none
      else if Nat.beq (e.off + 8) off then
        match e.sval with | .val (.v128 v) => some (.val (.int .w64 (lane64 v 1))) | _ => none
      else if Nat.ble off8 e.off || Nat.ble (e.off + 16) off then lookupWlog8Go off off8 rest else none
    | _ => if Nat.ble off8 e.off || Nat.ble (e.off + e.w.bytes) off then lookupWlog8Go off off8 rest else none

private def lookupWlog8 (wlog : List MlKemV5SymEngine.WriteEntry) (off : Nat) : Option ExtVal :=
  lookupWlog8Go off (off + 8) wlog

private theorem applyWritesRev_append (bases : Nat → BitVec 64) (bs : List (BitVec 8))
    (wl1 : List MlKemV5SymEngine.WriteEntry) :
    ∀ wl2 : List MlKemV5SymEngine.WriteEntry,
      MlKemV5SymEngine.applyWritesRev bases (MlKemV5SymEngine.applyWritesRev bases bs wl1) wl2 =
        MlKemV5SymEngine.applyWritesRev bases bs (wl2 ++ wl1)
  | [] => rfl
  | e :: rest => by simp only [List.cons_append, MlKemV5SymEngine.applyWritesRev, applyWritesRev_append]

private theorem wlogValid_append (n : Nat) (wl1 wl2 : List MlKemV5SymEngine.WriteEntry) :
    MlKemV5SymEngine.wlogValid n (wl1 ++ wl2) =
      (MlKemV5SymEngine.wlogValid n wl1 && MlKemV5SymEngine.wlogValid n wl2) := by
  simp [MlKemV5SymEngine.wlogValid, List.all_append]

private def wlogWritten8 (wlog : List MlKemV5SymEngine.WriteEntry) : List Nat :=
  clobTo8 (wlog.map fun e => (e.off, e.w.bytes))

private theorem wlogDisjoint_of_written8 (wlog : List MlKemV5SymEngine.WriteEntry) {idx : Nat}
    (h : ∀ off ∈ wlogWritten8 wlog, idx < off ∨ off + 8 ≤ idx) :
    MlKemV5SymEngine.wlogDisjoint idx 1 wlog = true := by
  unfold wlogWritten8 at h
  have hD := clobTo8_disjoint (wlog.map fun e => (e.off, e.w.bytes)) h
  clear h
  induction wlog with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, allDisjoint, List.all_cons, Bool.and_eq_true] at hD
    simp only [MlKemV5SymEngine.wlogDisjoint, List.all_cons, Bool.and_eq_true]
    exact ⟨hD.1, ih hD.2⟩

private theorem lookupWlog_decode (bases : Nat → BitVec 64) (bs : List (BitVec 8)) {off : Nat} {w : MemW} {ev : ExtVal} :
    ∀ {wlog : List MlKemV5SymEngine.WriteEntry},
      MlKemV5SymEngine.wlogValid bs.length wlog = true →
      MlKemV5SymEngine.lookupWlog off w wlog = some ev →
      off + w.bytes ≤ bs.length ∧ extValMatchesWidth w ev = true ∧
      Val.decodeLE w (((MlKemV5SymEngine.applyWritesRev bases bs wlog).drop off).take w.bytes) = ev.eval bases
  | [], _, h => by cases h
  | e :: rest, hVal, h => by
    simp only [MlKemV5SymEngine.wlogValid, List.all_cons, Bool.and_eq_true, Nat.ble_eq] at hVal
    have hRestLen := MlKemV5SymEngine.applyWritesRev_length bases bs rest hVal.2
    simp only [MlKemV5SymEngine.lookupWlog] at h; split at h
    · rename_i hCond; simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hCond
      rcases hCond with ⟨⟨rfl, rfl⟩, hMW⟩; cases h
      refine ⟨hVal.1.1, hMW, ?_⟩; simp only [MlKemV5SymEngine.applyWritesRev]
      have hPLen : (Val.encodeLE e.w (e.sval.eval bases)).length = e.w.bytes := Val.encodeLE_length _ _
      rw [← hPLen, updateBytes_slice_eq (MlKemV5SymEngine.applyWritesRev bases bs rest)
            (Val.encodeLE e.w (e.sval.eval bases)) e.off (by rw [hPLen, hRestLen]; exact hVal.1.1)]
      refine Val.decodeLE_encodeLE e.w ?_
      cases hSv : e.sval with
      | val vl =>
        cases vl with
        | int iw _ => cases iw <;> cases hW : e.w <;> simp_all [extValMatchesWidth, Val.ty, ExtVal.eval, MemW.toTy]
        | v128 _ | bool _ => cases hW : e.w <;> simp_all [extValMatchesWidth, Val.ty, ExtVal.eval, MemW.toTy]
      | ptr _ o => cases o <;> cases hW : e.w <;> simp_all [extValMatchesWidth, Val.ty, ExtVal.eval, MemW.toTy]
      | ptrPage _ _ | ptrPageOff _ _ => cases hW : e.w <;> simp_all [extValMatchesWidth, Val.ty, ExtVal.eval, MemW.toTy]
      | any => simp_all [extValMatchesWidth]
    · split at h
      · rename_i _ hDisj
        have ⟨hLe, hMW, hDec⟩ := lookupWlog_decode bases bs hVal.2 h
        have hD := (disjointRange_iff off w.bytes e.off e.w.bytes).mp hDisj
        refine ⟨hLe, hMW, ?_⟩; simp only [MlKemV5SymEngine.applyWritesRev]
        have hEqSl : ((updateBytes (MlKemV5SymEngine.applyWritesRev bases bs rest) e.off
              (Val.encodeLE e.w (e.sval.eval bases))).drop off).take w.bytes =
            ((MlKemV5SymEngine.applyWritesRev bases bs rest).drop off).take w.bytes :=
          slice_eq_of_getElem?_eq' fun k hk =>
            updateBytes_getElem?_outside _ _ e.off (off + k)
              (by rw [Val.encodeLE_length, hRestLen]; exact hVal.1.1)
              (by rw [Val.encodeLE_length]; omega)
        rw [hEqSl]; exact hDec
      · cases h

private theorem wlog_get16 {bases : Nat → BitVec 64} {bs : List (BitVec 8)} {wlog : List MlKemV5SymEngine.WriteEntry}
    (hVal : MlKemV5SymEngine.wlogValid bs.length wlog = true) {off : Nat} {v : BitVec 128}
    (hLk : lookupWlog16 wlog off = some v) :
    off + 16 ≤ bs.length ∧
    ((MlKemV5SymEngine.applyWritesRev bases bs wlog).drop off).take 16 = Val.encodeLE .w128 (.v128 v) := by
  unfold lookupWlog16 at hLk
  rw [lookupWlog16Go_eq] at hLk
  cases hL : MlKemV5SymEngine.lookupWlog off .w128 wlog with
  | none => rw [hL] at hLk; cases hLk
  | some ev =>
    rw [hL] at hLk; cases ev with
    | val vl =>
      cases vl with
      | v128 vv =>
        simp only [Option.some.injEq] at hLk; subst hLk
        obtain ⟨hFit, _, hDec⟩ := lookupWlog_decode bases bs hVal hL
        simp only [MemW.bytes, ExtVal.eval] at hFit hDec
        have hLen := MlKemV5SymEngine.applyWritesRev_length bases bs wlog hVal
        have hSlLen : (((MlKemV5SymEngine.applyWritesRev bases bs wlog).drop off).take 16).length = 16 := by simp [hLen]; omega
        exact ⟨hFit, (Val.encodeLE_decodeLE .w128 hSlLen).symm.trans (congrArg (Val.encodeLE .w128) hDec)⟩
      | _ => cases hLk
    | _ => cases hLk

private theorem wlog_get8 {bases : Nat → BitVec 64} {bs : List (BitVec 8)} :
    ∀ {wlog : List MlKemV5SymEngine.WriteEntry},
      MlKemV5SymEngine.wlogValid bs.length wlog = true →
      ∀ {off : Nat} {sv : ExtVal}, lookupWlog8 wlog off = some sv →
      True ∧ off + 8 ≤ bs.length ∧ ∃ w : BitVec 64, sv.eval bases = .int .w64 w ∧
        ((MlKemV5SymEngine.applyWritesRev bases bs wlog).drop off).take 8 = Val.encodeLE .w64 (.int .w64 w)
  | [], _, _, _, h => by cases h
  | e :: rest, hVal, off, sv, hLk => by
    simp only [MlKemV5SymEngine.wlogValid, List.all_cons, Bool.and_eq_true, Nat.ble_eq] at hVal
    have hRestLen := MlKemV5SymEngine.applyWritesRev_length bases bs rest hVal.2
    have hStepDisj : ∀ (hD : MlKemV5BufSim.disjointRange off 8 e.off e.w.bytes = true),
        lookupWlog8 rest off = some sv →
        True ∧ off + 8 ≤ bs.length ∧ ∃ w : BitVec 64, sv.eval bases = .int .w64 w ∧
          ((MlKemV5SymEngine.applyWritesRev bases bs (e :: rest)).drop off).take 8 = Val.encodeLE .w64 (.int .w64 w) := by
      intro hD hRec
      obtain ⟨_, hFit, wv, hEv, hSl⟩ := wlog_get8 hVal.2 hRec
      have hDj := (disjointRange_iff off 8 e.off e.w.bytes).mp hD
      refine ⟨trivial, hFit, wv, hEv, ?_⟩
      simp only [MlKemV5SymEngine.applyWritesRev]
      rw [← hSl]
      exact slice_eq_of_getElem?_eq' fun k hk =>
        updateBytes_getElem?_outside _ _ e.off (off + k)
          (by rw [Val.encodeLE_length, hRestLen]; exact hVal.1.1) (by rw [Val.encodeLE_length]; omega)
    unfold lookupWlog8 lookupWlog8Go at hLk
    cases hW : e.w with
    | w64 =>
      rw [hW] at hLk hVal; dsimp only at hLk; simp only [MemW.bytes] at hVal
      split at hLk
      · rename_i hEq; have hOff : e.off = off := Nat.eq_of_beq_eq_true hEq; subst hOff
        split at hLk
        · rename_i hMW; simp only [Option.some.injEq] at hLk; subst hLk
          have hPLen : (Val.encodeLE .w64 (e.sval.eval bases)).length = 8 := Val.encodeLE_length .w64 _
          have hWr : ((MlKemV5SymEngine.applyWritesRev bases bs (e :: rest)).drop e.off).take 8 = Val.encodeLE .w64 (e.sval.eval bases) := by
            simpa [MlKemV5SymEngine.applyWritesRev, hW, hPLen] using
              updateBytes_slice_eq (MlKemV5SymEngine.applyWritesRev bases bs rest)
                (Val.encodeLE .w64 (e.sval.eval bases)) e.off (by rw [hPLen, hRestLen]; exact hVal.1.1)
          cases hSv : e.sval with
          | val vl =>
            cases vl with
            | int iw wv => cases iw <;> simp [hSv, extValMatchesWidth] at hMW; exact ⟨trivial, hVal.1.1, wv, rfl, by simpa [hSv, ExtVal.eval] using hWr⟩
            | _ => simp [hSv, extValMatchesWidth] at hMW
          | ptr i o => exact ⟨trivial, hVal.1.1, bases i + BitVec.ofNat 64 o, ExtVal.eval_ptr bases i o, by rw [hWr, hSv, ExtVal.eval_ptr]⟩
          | ptrPage i o => exact ⟨trivial, hVal.1.1, (bases i + BitVec.ofNat 64 o) &&& 0xfffffffffffff000#64, rfl, by simpa [hSv, ExtVal.eval] using hWr⟩
          | ptrPageOff i o => exact ⟨trivial, hVal.1.1, (bases i + BitVec.ofNat 64 o) &&& 0x0000000000000fff#64, rfl, by simpa [hSv, ExtVal.eval] using hWr⟩
          | any => simp [hSv, extValMatchesWidth] at hMW
        · cases hLk
      · split at hLk
        · rename_i _ hD; exact hStepDisj (by rw [hW]; exact hD) hLk
        · cases hLk
    | w128 =>
      rw [hW] at hLk hVal; dsimp only at hLk; simp only [MemW.bytes] at hVal
      split at hLk
      · rename_i hEq; have hOff : e.off = off := Nat.eq_of_beq_eq_true hEq; subst hOff
        cases hSv : e.sval with
        | val vl =>
          cases vl with
          | v128 v =>
            simp only [hSv, Option.some.injEq] at hLk; subst hLk
            refine ⟨trivial, by omega, lane64 v 0, rfl, ?_⟩
            have hPLen : (Val.encodeLE .w128 (.v128 v)).length = 16 := Val.encodeLE_length .w128 _
            have hWr : ((MlKemV5SymEngine.applyWritesRev bases bs (e :: rest)).drop e.off).take 16 = Val.encodeLE .w128 (.v128 v) := by
              simp only [MlKemV5SymEngine.applyWritesRev, hW, hSv, ExtVal.eval]
              rw [← hPLen]; exact updateBytes_slice_eq _ _ e.off (by rw [hPLen, hRestLen]; exact hVal.1.1)
            have hTake := congrArg (List.take 8) hWr
            have hL8 : (Val.encodeLE .w64 (.int .w64 (lane64 v 0))).length = 8 := val_encodeLE_w64_length _
            rw [List.take_take, Nat.min_eq_left (by omega)] at hTake
            rw [hTake, val_encodeLE_w128_eq_split64, List.take_append_of_le_length (by omega),
                List.take_of_length_le (by omega)]
          | _ => simp [hSv] at hLk
        | _ => simp [hSv] at hLk
      · split at hLk
        · rename_i _ hEq; have hOff : e.off + 8 = off := Nat.eq_of_beq_eq_true hEq; subst hOff
          cases hSv : e.sval with
          | val vl =>
            cases vl with
            | v128 v =>
              simp only [hSv, Option.some.injEq] at hLk; subst hLk
              refine ⟨trivial, by omega, lane64 v 1, rfl, ?_⟩
              have hPLen : (Val.encodeLE .w128 (.v128 v)).length = 16 := Val.encodeLE_length .w128 _
              have hWr : ((MlKemV5SymEngine.applyWritesRev bases bs (e :: rest)).drop e.off).take 16 = Val.encodeLE .w128 (.v128 v) := by
                simp only [MlKemV5SymEngine.applyWritesRev, hW, hSv, ExtVal.eval]
                rw [← hPLen]; exact updateBytes_slice_eq _ _ e.off (by rw [hPLen, hRestLen]; exact hVal.1.1)
              have hDrop := congrArg (List.drop 8) hWr
              have hL8 : (Val.encodeLE .w64 (.int .w64 (lane64 v 0))).length = 8 := val_encodeLE_w64_length _
              have hR : (Val.encodeLE .w64 (.int .w64 (lane64 v 0)) ++ Val.encodeLE .w64 (.int .w64 (lane64 v 1))).drop 8 =
                  Val.encodeLE .w64 (.int .w64 (lane64 v 1)) := by
                rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hL8, Nat.sub_self, List.drop_zero]
              rw [List.drop_take, List.drop_drop, show 16 - 8 = 8 by omega, val_encodeLE_w128_eq_split64, hR] at hDrop
              exact hDrop
            | _ => simp [hSv] at hLk
          | _ => simp [hSv] at hLk
        · split at hLk
          · rename_i _ _ hD; exact hStepDisj (by rw [hW]; exact hD) hLk
          · cases hLk
    | w8 | w16 | w32 =>
      rw [hW] at hLk; dsimp only at hLk; split at hLk
      · rename_i hD; exact hStepDisj (by rw [hW]; exact hD) hLk
      · cases hLk

private def getSVal : List ExtVal → Nat → ExtVal
  | [], _ => .val (.int .w64 0#64)
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getSVal xs n

private theorem getSVal_eq : ∀ (xs : List ExtVal) (n : Nat), getSVal xs n = extEnvGet xs n
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => getSVal_eq xs n

private def memWEq : MemW → MemW → Bool
  | .w8, .w8 | .w16, .w16 | .w32, .w32 | .w64, .w64 | .w128, .w128 => true
  | _, _ => false

private theorem memWEq_eq (a b : MemW) : memWEq a b = (a == b) := by
  cases a <;> cases b <;> rfl

private def loadWlogFast (off wb : Nat) (w : MemW) (rd0 : MemW → Nat → Option ExtVal) :
    List MlKemV5SymEngine.WriteEntry → Option ExtVal
  | [] =>
    match rd0 w off with
    | none => none
    | some ev => if MlKemV5SymEngine.extValIsExact ev then some ev else none
  | e :: rest =>
    if Nat.beq e.off off && memWEq e.w w && extValMatchesWidth w e.sval then some e.sval
    else if Nat.ble (off + wb) e.off || Nat.ble (e.off + e.w.bytes) off then loadWlogFast off wb w rd0 rest
    else none

private theorem loadWlogFast_eq (off : Nat) (w : MemW) (rd0 : MemW → Nat → Option ExtVal) :
    ∀ wlog : List MlKemV5SymEngine.WriteEntry,
      loadWlogFast off w.bytes w rd0 wlog =
        match MlKemV5SymEngine.lookupWlog off w wlog with
        | some ev => some ev
        | none =>
          if MlKemV5SymEngine.wlogDisjoint off w.bytes wlog then
            (rd0 w off).bind fun ev => if MlKemV5SymEngine.extValIsExact ev then some ev else none
          else none
  | [] => by cases h : rd0 w off <;> simp [loadWlogFast, MlKemV5SymEngine.lookupWlog, MlKemV5SymEngine.wlogDisjoint, h]
  | e :: rest => by
    simp only [loadWlogFast, MlKemV5SymEngine.lookupWlog, MlKemV5SymEngine.wlogDisjoint,
      MlKemV5BufSim.disjointRange, List.all_cons, memWEq_eq]
    split
    · rfl
    · split
      · rename_i _ hD; simp only [hD, Bool.true_and]; exact loadWlogFast_eq off w rd0 rest
      · rename_i _ hD; simp [hD]

private def stepLogOpFast (symMap : SymId → Option ExtVal) (allocaMap : AllocaId → Option ExtVal)
    (rd : Nat → MemW → Nat → Option ExtVal) (op : Op) (senv : List ExtVal) (wlog : List MlKemV5SymEngine.WriteEntry) :
    Option (List ExtVal × List MlKemV5SymEngine.WriteEntry) :=
  match op with
  | .pure p argVars =>
    match p, argVars with
    | .const iw v, [] => some (.val (.int iw v) :: senv, wlog)
    | .allocaAddr slot (.ofNat n), [] =>
      match allocaMap slot with
      | some (.ptr i o) => some (.ptr i (o + n) :: senv, wlog)
      | _ => MlKemV5SymEngine.stepLogOp extCfgAlignAny 34800 (symMapOfBase symMap) (allocaMapOfBase allocaMap) rd op senv wlog
    | .bin .add .w64, [a, b] =>
      match getSVal senv a, getSVal senv b with
      | .ptr i off, .val (.int .w64 k) | .val (.int .w64 k), .ptr i off =>
        let r := MlKemV5SymEngine.addExtPtrU64 i off k
        if MlKemV5SymEngine.extValIsExact r then some (r :: senv, wlog) else none
      | _, _ => MlKemV5SymEngine.stepLogOp extCfgAlignAny 34800 (symMapOfBase symMap) (allocaMapOfBase allocaMap) rd op senv wlog
    | .bin .sub .w64, [a, b] =>
      match getSVal senv a, getSVal senv b with
      | .ptr i off, .val (.int .w64 k) =>
        if Nat.ble k.toNat off then some (.ptr i (off - k.toNat) :: senv, wlog)
        else MlKemV5SymEngine.stepLogOp extCfgAlignAny 34800 (symMapOfBase symMap) (allocaMapOfBase allocaMap) rd op senv wlog
      | _, _ => MlKemV5SymEngine.stepLogOp extCfgAlignAny 34800 (symMapOfBase symMap) (allocaMapOfBase allocaMap) rd op senv wlog
    | _, _ => MlKemV5SymEngine.stepLogOp extCfgAlignAny 34800 (symMapOfBase symMap) (allocaMapOfBase allocaMap) rd op senv wlog
  | .load w addrVar =>
    match getSVal senv addrVar with
    | .ptr 0 off =>
      match loadWlogFast off w.bytes w (rd 0) wlog with
      | some ev => some (ev :: senv, wlog)
      | none => none
    | .ptr bi off =>
      match rd bi w off with
      | some ev => if MlKemV5SymEngine.extValIsExact ev then some (ev :: senv, wlog) else none
      | none => none
    | _ => none
  | .store w addrVar valVar =>
    match getSVal senv addrVar with
    | .ptr 0 off =>
      let sv := getSVal senv valVar
      if Nat.ble (off + w.bytes) 34800 && MlKemV5SymEngine.extValIsExact sv then
        some (senv, { off := off, w := w, sval := sv } :: wlog)
      else none
    | _ => none
  | .isaRaw id argVars =>
    if Nat.beq id 0x0343 then
      match argVars with
      | [a, b] =>
        if Nat.beq a b then
          match getSVal senv a with
          | .val (.v128 vn) => some (.val (.v128 vn) :: senv, wlog)
          | _ => MlKemV5SymEngine.stepLogOp extCfgAlignAny 34800 (symMapOfBase symMap) (allocaMapOfBase allocaMap) rd op senv wlog
        else
          match getSVal senv a, getSVal senv b with
          | .val (.v128 vn), .val (.v128 vm) => some (.val (.v128 (vn ||| vm)) :: senv, wlog)
          | _, _ => MlKemV5SymEngine.stepLogOp extCfgAlignAny 34800 (symMapOfBase symMap) (allocaMapOfBase allocaMap) rd op senv wlog
      | _ => MlKemV5SymEngine.stepLogOp extCfgAlignAny 34800 (symMapOfBase symMap) (allocaMapOfBase allocaMap) rd op senv wlog
    else
      let valsOpt : Option (List Val) :=
        match argVars with
        | [a] => match getSVal senv a with | .val v => some [v] | _ => none
        | [a, b] => match getSVal senv a, getSVal senv b with | .val va, .val vb => some [va, vb] | _, _ => none
        | [a, b, c] => match getSVal senv a, getSVal senv b, getSVal senv c with | .val va, .val vb, .val vc => some [va, vb, vc] | _, _, _ => none
        | _ => MlKemV5SymEngine.extractExtVals (argVars.map (extEnvGet senv))
      match valsOpt with
      | some vals =>
        match evalGlueRaw id vals with
        | some [out] => some (.val out :: senv, wlog)
        | some outs => some (outs.reverse.map .val ++ senv, wlog)
        | none => MlKemV5SymEngine.stepLogOp extCfgAlignAny 34800 (symMapOfBase symMap) (allocaMapOfBase allocaMap) rd op senv wlog
      | none => MlKemV5SymEngine.stepLogOp extCfgAlignAny 34800 (symMapOfBase symMap) (allocaMapOfBase allocaMap) rd op senv wlog
  | _ => MlKemV5SymEngine.stepLogOp extCfgAlignAny 34800 (symMapOfBase symMap) (allocaMapOfBase allocaMap) rd op senv wlog

private theorem stepLogOpFast_eq (symMap : SymId → Option ExtVal) (allocaMap : AllocaId → Option ExtVal)
    (rd : Nat → MemW → Nat → Option ExtVal) (op : Op) (senv : List ExtVal) (wlog : List MlKemV5SymEngine.WriteEntry) :
    stepLogOpFast symMap allocaMap rd op senv wlog =
      MlKemV5SymEngine.stepLogOp extCfgAlignAny 34800 (symMapOfBase symMap) (allocaMapOfBase allocaMap) rd op senv wlog := by
  cases op with
  | pure p argVars =>
    cases p with
    | const iw v =>
      cases argVars with
      | nil => rfl
      | cons _ _ => rfl
    | allocaAddr slot off =>
      cases off with
      | negSucc _ => rfl
      | ofNat n =>
        cases argVars with
        | nil =>
          dsimp only [stepLogOpFast]
          cases hA : allocaMap slot with
          | none => rfl
          | some ev =>
            cases ev with
            | ptr i o =>
              simp only [MlKemV5SymEngine.stepLogOp, MlKemV5SymEngine.stepExtPure,
                allocaMapOfBase, hA, MlKemV5SymEngine.addExtPtrInt, Option.bind_some,
                MlKemV5SymEngine.extValIsExact, ↓reduceIte]
            | _ => rfl
        | cons _ _ => rfl
    | bin bop iw =>
      cases iw with
      | w64 =>
        cases bop with
        | add =>
          match argVars with
          | [a, b] =>
            dsimp only [stepLogOpFast]
            rw [getSVal_eq, getSVal_eq]
            cases hGa : extEnvGet senv a with
            | val vl =>
              cases vl with
              | int w k =>
                cases w with
                | w64 =>
                  cases hGb : extEnvGet senv b with
                  | ptr i off => simp only [MlKemV5SymEngine.stepLogOp, MlKemV5SymEngine.stepExtPure, List.map_cons, List.map_nil, hGa, hGb]
                  | _ => rfl
                | _ => rfl
              | _ => rfl
            | ptr i off =>
              cases hGb : extEnvGet senv b with
              | val vl =>
                cases vl with
                | int w k =>
                  cases w with
                  | w64 => simp only [MlKemV5SymEngine.stepLogOp, MlKemV5SymEngine.stepExtPure, List.map_cons, List.map_nil, hGa, hGb]
                  | _ => rfl
                | _ => rfl
              | _ => rfl
            | _ => rfl
          | [] | [_] | _ :: _ :: _ :: _ => rfl
        | sub =>
          match argVars with
          | [a, b] =>
            dsimp only [stepLogOpFast]
            rw [getSVal_eq, getSVal_eq]
            cases hGa : extEnvGet senv a with
            | ptr i off =>
              cases hGb : extEnvGet senv b with
              | val vl =>
                cases vl with
                | int w k =>
                  cases w with
                  | w64 =>
                    by_cases hLe : Nat.ble k.toNat off = true
                    · simp only [hLe, ↓reduceIte, MlKemV5SymEngine.stepLogOp, MlKemV5SymEngine.stepExtPure,
                        List.map_cons, List.map_nil, hGa, hGb, MlKemV5SymEngine.extValIsExact]
                    · simp only [hLe, Bool.false_eq_true, ↓reduceIte]
                  | _ => rfl
                | _ => rfl
              | _ => rfl
            | _ => rfl
          | [] | [_] | _ :: _ :: _ :: _ => rfl
        | _ => rfl
      | _ => cases bop <;> rfl
    | _ => rfl
  | load w addrVar =>
    simp only [stepLogOpFast, MlKemV5SymEngine.stepLogOp, getSVal_eq]
    cases hG : extEnvGet senv addrVar with
    | ptr bi off =>
      cases bi with
      | zero =>
        simp only [loadWlogFast_eq]
        cases MlKemV5SymEngine.lookupWlog off w wlog with
        | some ev => rfl
        | none =>
          cases MlKemV5SymEngine.wlogDisjoint off w.bytes wlog with
          | false => rfl
          | true =>
            cases rd 0 w off with
            | none => rfl
            | some ev => simp only [Option.bind_some]; cases MlKemV5SymEngine.extValIsExact ev <;> rfl
      | succ n => cases hR : rd (n + 1) w off <;> simp [hR]
    | _ => rfl
  | store w addrVar valVar =>
    simp only [stepLogOpFast, MlKemV5SymEngine.stepLogOp, getSVal_eq]
    cases extEnvGet senv addrVar <;> rfl
  | isaRaw id argVars =>
    unfold stepLogOpFast
    by_cases hId : Nat.beq id 0x0343 = true
    · have hIdEq : id = 0x0343 := Nat.eq_of_beq_eq_true hId; subst hIdEq
      simp only [hId, ↓reduceIte]
      match argVars with
      | [a, b] =>
        by_cases hAB : Nat.beq a b = true
        · have hABEq : a = b := Nat.eq_of_beq_eq_true hAB; subst hABEq
          simp only [hAB, ↓reduceIte, getSVal_eq]
          cases hG : extEnvGet senv a with
          | val w =>
            cases w with
            | v128 vn =>
              simp only [MlKemV5SymEngine.stepLogOp, List.map_cons, List.map_nil, hG]
              change some (.val (.v128 vn) :: senv, wlog) = some ([.v128 (vn ||| vn)].reverse.map .val ++ senv, wlog)
              simp [BitVec.or_self]
            | _ => rfl
          | _ => rfl
        · simp only [hAB, Bool.false_eq_true, ↓reduceIte, getSVal_eq]
          cases hGa : extEnvGet senv a with
          | val wa =>
            cases wa with
            | v128 vn =>
              cases hGb : extEnvGet senv b with
              | val wb =>
                cases wb with
                | v128 vm => simp only [MlKemV5SymEngine.stepLogOp, List.map_cons, List.map_nil, hGa, hGb]; rfl
                | _ => rfl
              | _ => rfl
            | _ => rfl
          | _ => rfl
      | [] | [_] | _ :: _ :: _ :: _ => rfl
    · simp only [hId, Bool.false_eq_true, ↓reduceIte]
      have hValsEq :
          (match argVars with
           | [a] => match getSVal senv a with | .val v => some [v] | _ => none
           | [a, b] => match getSVal senv a, getSVal senv b with | .val va, .val vb => some [va, vb] | _, _ => none
           | [a, b, c] => match getSVal senv a, getSVal senv b, getSVal senv c with | .val va, .val vb, .val vc => some [va, vb, vc] | _, _, _ => none
           | _ => MlKemV5SymEngine.extractExtVals (argVars.map (extEnvGet senv))) =
          MlKemV5SymEngine.extractExtVals (argVars.map (extEnvGet senv)) := by
        match argVars with
        | [a] => simp only [getSVal_eq, List.map_cons, List.map_nil]; cases extEnvGet senv a <;> rfl
        | [a, b] =>
          simp only [getSVal_eq, List.map_cons, List.map_nil]
          cases extEnvGet senv a <;> cases extEnvGet senv b <;> rfl
        | [a, b, c] =>
          simp only [getSVal_eq, List.map_cons, List.map_nil]
          cases extEnvGet senv a <;> cases extEnvGet senv b <;> cases extEnvGet senv c <;> rfl
        | [] | _ :: _ :: _ :: _ :: _ => rfl
      rw [hValsEq]
      cases hEx : MlKemV5SymEngine.extractExtVals (argVars.map (extEnvGet senv)) with
      | none => simp only [MlKemV5SymEngine.stepLogOp, hEx, Option.bind_none]
      | some vals =>
        cases hG : evalGlueRaw id vals with
        | none => simp only [hG]
        | some outs =>
          have hM := evalGlueRaw_eq_evalMlKemRaw id vals outs hG
          cases outs with
          | nil => simp only [MlKemV5SymEngine.stepLogOp, hEx, Option.bind_some, hM, Option.map_some, hG]
          | cons o os =>
            cases os with
            | nil => simp only [MlKemV5SymEngine.stepLogOp, hEx, Option.bind_some, hM, Option.map_some, hG, List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil, List.cons_append]
            | cons _ _ => simp only [MlKemV5SymEngine.stepLogOp, hEx, Option.bind_some, hM, Option.map_some, hG]
  | _ => rfl

private def stepLogOpsLoc (symMap : SymId → Option ExtVal) (allocaMap : AllocaId → Option ExtVal)
    (rd : Nat → MemW → Nat → Option ExtVal) :
    List Op → List ExtVal → List MlKemV5SymEngine.WriteEntry →
    Option (List ExtVal × List MlKemV5SymEngine.WriteEntry)
  | [], senv, wlog => some (senv, wlog)
  | op :: rest, senv, wlog =>
    match stepLogOpFast symMap allocaMap rd op senv wlog with
    | none => none
    | some (senv', wlog') =>
      match op with
      | .store _ _ _ => stepLogOpsLoc symMap allocaMap rd rest senv' wlog'
      | _ =>
        MlKemV5SymEngine.strictExtHead senv' fun senv'' =>
          stepLogOpsLoc symMap allocaMap rd rest senv'' wlog'

private theorem stepLogOpsLoc_eq (symMap : SymId → Option ExtVal) (allocaMap : AllocaId → Option ExtVal)
    (rd : Nat → MemW → Nat → Option ExtVal) :
    ∀ (ops : List Op) (senv : List ExtVal) (wlog : List MlKemV5SymEngine.WriteEntry),
      stepLogOpsLoc symMap allocaMap rd ops senv wlog =
        MlKemV5SymEngine.stepLogOpsFast extCfgAlignAny 34800 (symMapOfBase symMap) (allocaMapOfBase allocaMap) rd ops senv wlog
  | [], _, _ => rfl
  | op :: rest, senv, wlog => by
    simp only [stepLogOpsLoc, MlKemV5SymEngine.stepLogOpsFast, stepLogOpFast_eq]
    cases MlKemV5SymEngine.stepLogOp extCfgAlignAny 34800 (symMapOfBase symMap) (allocaMapOfBase allocaMap) rd op senv wlog with
    | none => rfl
    | some res =>
      rcases res with ⟨senv', wlog'⟩
      cases op <;> simp only [MlKemV5SymEngine.strictExtHead_eq, MlKemV5SymEngine.strictWlog_eq, stepLogOpsLoc_eq]

private def runLogBrChain (fn : V4Fn) (symMap : SymId → Option ExtVal) (allocaMap : AllocaId → Option ExtVal)
    (rd : Nat → MemW → Nat → Option ExtVal) :
    Nat → BlockId → List ExtVal → List MlKemV5SymEngine.WriteEntry →
    Option (BlockId × List ExtVal × List MlKemV5SymEngine.WriteEntry)
  | 0, b, sargs, wlog => some (b, sargs, wlog)
  | n + 1, b, sargs, wlog =>
    match fn.blocks[b]? with
    | none => none
    | some blk =>
      match stepLogOpsLoc symMap allocaMap rd blk.ops sargs.reverse wlog with
      | none => none
      | some (senv', wlog') =>
        match blk.term with
        | .br nb nargs =>
          let nSArgs := nargs.map (getSVal senv')
          if MlKemV5SymEngine.extEnvAllExact nSArgs then
            MlKemV5SymEngine.strictExtValList nSArgs fun nSArgs' =>
              runLogBrChain fn symMap allocaMap rd n nb nSArgs' wlog'
          else none
        | _ => none

private theorem extEnvMatches_map_eval_any (bases : Nat → BitVec 64) :
    ∀ ts : List ExtVal, ExtEnvMatches bases ts (ts.map (ExtVal.eval bases))
  | [] => .nil
  | t :: ts => .cons (by cases t with | any => trivial | _ => exact ExtVal.matches_of_exact rfl) (extEnvMatches_map_eval_any bases ts)

private theorem envGetList_map_eval_of_exact (bases : Nat → BitVec 64) (senv : List ExtVal) :
    ∀ (vs : List VarId), MlKemV5SymEngine.extEnvAllExact (vs.map (extEnvGet senv)) = true →
      envGetList (senv.map (ExtVal.eval bases)) vs = (vs.map (extEnvGet senv)).map (ExtVal.eval bases)
  | [], _ => rfl
  | v :: vs, hEx => by
    simp only [List.map_cons, MlKemV5SymEngine.extEnvAllExact, Bool.and_eq_true] at hEx
    have hHead : envGet (senv.map (ExtVal.eval bases)) v = (extEnvGet senv v).eval bases := by
      have hM := extEnvGet_matches (bases := bases) (extEnvMatches_map_eval_any bases senv) v
      exact ExtVal.eq_eval_of_matches hEx.1 hM
    simp only [envGetList, List.map_cons, hHead]
    congr 1; exact envGetList_map_eval_of_exact bases senv vs hEx.2

private theorem symMapOfBase_eval_sound {bases : Nat → BitVec 64} {symAddr : SymId → BitVec 64}
    {symMap : SymId → Option ExtVal}
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s)) :
    ∀ s addend ev, symMapOfBase symMap s addend = some ev →
      ev.Matches bases (.int .w64 (symAddr s + BitVec.ofInt 64 addend)) :=
  symMapOfBase_sound fun s sv h => by
    have hE := hSym s sv h
    cases sv with
    | val vl => simp only [ExtVal.eval] at hE; simp only [ExtVal.Matches, hE]
    | ptr i o => simp only [ExtVal.eval_ptr] at hE; simp only [ExtVal.Matches, hE]
    | ptrPage i o => simp only [ExtVal.eval] at hE; simp only [ExtVal.Matches, hE]
    | ptrPageOff i o => simp only [ExtVal.eval] at hE; simp only [ExtVal.Matches, hE]
    | any => trivial

private theorem allocaMapOfBase_eval_sound {bases : Nat → BitVec 64} {ab : AllocaId → BitVec 64}
    {allocaMap : AllocaId → Option ExtVal}
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot)) :
    ∀ slot off ev, allocaMapOfBase allocaMap slot off = some ev →
      ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)) :=
  allocaMapOfBase_sound fun slot sv h => by
    have hE := hAlloca slot sv h
    cases sv with
    | val vl => simp only [ExtVal.eval] at hE; simp only [ExtVal.Matches, hE]
    | ptr i o => simp only [ExtVal.eval_ptr] at hE; simp only [ExtVal.Matches, hE]
    | ptrPage i o => simp only [ExtVal.eval] at hE; simp only [ExtVal.Matches, hE]
    | ptrPageOff i o => simp only [ExtVal.eval] at hE; simp only [ExtVal.Matches, hE]
    | any => trivial

private theorem bufReaches_runLogBrChain
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {bases : Nat → BitVec 64}
    {symMap : SymId → Option ExtVal} {allocaMap : AllocaId → Option ExtVal}
    {rd : Nat → MemW → Nat → Option ExtVal} {stack0 : List (BitVec 8)} {mTail : BufMem} {rs : RegEnv}
    (hAlign0 : (bases 0).toNat % 16 = 0)
    (hLen0 : stack0.length = 34800)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hRd0 : ∀ w off ev, rd 0 w off = some ev → off + w.bytes ≤ 34800 ∧ Val.decodeLE w ((stack0.drop off).take w.bytes) = ev.eval bases)
    (hRdTail : ∀ bi w off ev, rd (bi + 1) w off = some ev → ∃ c, mTail[bi]? = some c ∧ c.read (bases (bi + 1) + BitVec.ofNat 64 off) w = some (ev.eval bases)) :
    ∀ (n : Nat) {b bEnd : BlockId} {sargs sargsEnd : List ExtVal} {wlog wlogEnd : List MlKemV5SymEngine.WriteEntry},
      MlKemV5SymEngine.extEnvAllExact sargs = true →
      MlKemV5SymEngine.wlogValid 34800 wlog = true →
      runLogBrChain fn symMap allocaMap rd n b sargs wlog = some (bEnd, sargsEnd, wlogEnd) →
      (MlKemV5SymEngine.wlogValid 34800 wlogEnd = true →
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop
          bEnd (sargsEnd.map (ExtVal.eval bases)) rs
          (.init (bases 0) .full (MlKemV5SymEngine.applyWritesRev bases stack0 wlogEnd) :: mTail) arm64BufRawSem) →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop
        b (sargs.map (ExtVal.eval bases)) rs
        (.init (bases 0) .full (MlKemV5SymEngine.applyWritesRev bases stack0 wlog) :: mTail) arm64BufRawSem
  | 0, _, _, _, _, _, _, _, hVal, hRun, hCont => by
    simp only [runLogBrChain, Option.some.injEq, Prod.mk.injEq] at hRun
    rcases hRun with ⟨rfl, rfl, rfl⟩; exact hCont hVal
  | n + 1, b, bEnd, sargs, sargsEnd, wlog, wlogEnd, hEx, hVal, hRun, hCont => by
    unfold runLogBrChain at hRun
    cases hBlk : fn.blocks[b]? with
    | none => rw [hBlk] at hRun; cases hRun
    | some blk =>
      rw [hBlk] at hRun; dsimp only at hRun
      cases hStep : stepLogOpsLoc symMap allocaMap rd blk.ops sargs.reverse wlog with
      | none => rw [hStep] at hRun; cases hRun
      | some res =>
        rcases res with ⟨senv', wlog'⟩
        rw [hStep] at hRun; dsimp only at hRun
        cases hT : blk.term with
        | br nb nargs =>
          rw [hT] at hRun; dsimp only at hRun
          split at hRun
          · rename_i hExN
            rw [strictExtValList_eq] at hRun
            rw [stepLogOpsLoc_eq] at hStep
            refine BufReaches.step_blk_eq hBlk (promoteBlock_ops_empty Mem2RegPlan.empty b blk rfl rfl) ?_
            rw [hT, ← List.map_reverse, show blk.ops.map PromotedOp.orig = blk.ops.map PromotedOp.orig ++ [] by simp]
            have hExAll : ∀ xs : List ExtVal, MlKemV5SymEngine.extEnvAllExact xs = xs.all MlKemV5SymEngine.extValIsExact := by
              intro xs; induction xs with | nil => rfl | cons x rest ih => simp [MlKemV5SymEngine.extEnvAllExact, ih]
            have hExRev : MlKemV5SymEngine.extEnvAllExact sargs.reverse = true := by
              rw [hExAll, List.all_reverse, ← hExAll]; exact hEx
            have hSymS : ∀ s addend ev, symMapOfBase symMap s addend = some ev →
                ev.Matches bases (.int .w64 (symAddr s + BitVec.ofInt 64 addend)) :=
              symMapOfBase_sound fun s sv h => by
                have hE := hSym s sv h
                cases sv with
                | any => trivial
                | ptr _ _ => simp only [ExtVal.eval_ptr] at hE; simp only [ExtVal.Matches, hE]
                | _ => simp only [ExtVal.eval] at hE; simp only [ExtVal.Matches, hE]
            have hAllS : ∀ slot off ev, allocaMapOfBase allocaMap slot off = some ev →
                ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)) :=
              allocaMapOfBase_sound fun slot sv h => by
                have hE := hAlloca slot sv h
                cases sv with
                | any => trivial
                | ptr _ _ => simp only [ExtVal.eval_ptr] at hE; simp only [ExtVal.Matches, hE]
                | _ => simp only [ExtVal.eval] at hE; simp only [ExtVal.Matches, hE]
            refine MlKemV5SymEngine.bufFuncMReaches_of_stepLogOpsFast (bases := bases) (mTail := mTail)
              (fun _ => hAlign0) hLen0 (by omega)
              hSymS hAllS hRd0 hRdTail hExRev hVal hStep ?_
            intro hVal'
            simp only [evalPromotedOps, evalPromotedTerm]
            refine BufFuncMReaches.ret ?_
            have hGetMap : nargs.map (getSVal senv') = nargs.map (extEnvGet senv') :=
              List.map_congr_left fun v _ => getSVal_eq senv' v
            rw [hGetMap] at hExN hRun
            rw [envGetList_map_eval_of_exact bases senv' nargs hExN]
            exact bufReaches_runLogBrChain hAlign0 hLen0 hSym hAlloca hRd0 hRdTail n hExN hVal' hRun hCont
          · cases hRun
        | _ => rw [hT] at hRun; cases hRun

private structure LogChainSummary where
  bEnd : BlockId
  outArgs : List ExtVal
  chk16 : List (Option (BitVec 128))
  chk8 : List (Option ExtVal)
  wrOk : Bool

private def kyberDecBlkTree : ProofLib.Arm64.V4.IdxTree V4Block :=
  MlKemV5SymEngine.idxTreeOfList mlkemV5KyberDec_l1.blocks

private theorem kyberDecBlkTree_get? (b : Nat) :
    kyberDecBlkTree.get? b = mlkemV5KyberDec_l1.blocks[b]? :=
  MlKemV5SymEngine.get?_idxTreeOfList mlkemV5KyberDec_l1.blocks b

private structure KDChunk8 (α : Type) where
  a0 : α
  a1 : α
  a2 : α
  a3 : α
  a4 : α
  a5 : α
  a6 : α
  a7 : α

private def KDChunk8.get {α : Type} (c : KDChunk8 α) (k : Nat) : α :=
  match k with
  | 0 => c.a0 | 1 => c.a1 | 2 => c.a2 | 3 => c.a3
  | 4 => c.a4 | 5 => c.a5 | 6 => c.a6 | _ => c.a7

private def kdChunksToList {α : Type} : List (KDChunk8 α) → List α
  | [] => []
  | c :: rest => c.a0 :: c.a1 :: c.a2 :: c.a3 :: c.a4 :: c.a5 :: c.a6 :: c.a7 :: kdChunksToList rest

private def kdChunksGetD {α : Type} (dflt : α) : List (KDChunk8 α) → Nat → Nat → α
  | [], _, _ => dflt
  | c :: _, 0, m => c.get m
  | _ :: rest, q + 1, m => kdChunksGetD dflt rest q m

private theorem kdChunksGetD_eq {α : Type} (dflt : α) :
    ∀ (cs : List (KDChunk8 α)) (j : Nat),
      kdChunksGetD dflt cs (Nat.div j 8) (Nat.mod j 8) = (kdChunksToList cs).getD j dflt
  | [], j => by simp [kdChunksGetD, kdChunksToList]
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
      rw [hDiv, hMod]; exact kdChunksGetD_eq dflt rest k

private inductive KDChunkEnv (α : Type) where
  | c0 (r : List (KDChunk8 α))
  | c1 (a0 : α) (r : List (KDChunk8 α))
  | c2 (a0 a1 : α) (r : List (KDChunk8 α))
  | c3 (a0 a1 a2 : α) (r : List (KDChunk8 α))
  | c4 (a0 a1 a2 a3 : α) (r : List (KDChunk8 α))
  | c5 (a0 a1 a2 a3 a4 : α) (r : List (KDChunk8 α))
  | c6 (a0 a1 a2 a3 a4 a5 : α) (r : List (KDChunk8 α))
  | c7 (a0 a1 a2 a3 a4 a5 a6 : α) (r : List (KDChunk8 α))

private def KDChunkEnv.push {α : Type} (e : KDChunkEnv α) (v : α) : KDChunkEnv α :=
  match e with
  | .c0 r => .c1 v r
  | .c1 a0 r => .c2 v a0 r
  | .c2 a0 a1 r => .c3 v a0 a1 r
  | .c3 a0 a1 a2 r => .c4 v a0 a1 a2 r
  | .c4 a0 a1 a2 a3 r => .c5 v a0 a1 a2 a3 r
  | .c5 a0 a1 a2 a3 a4 r => .c6 v a0 a1 a2 a3 a4 r
  | .c6 a0 a1 a2 a3 a4 a5 r => .c7 v a0 a1 a2 a3 a4 a5 r
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => .c0 (⟨v, a0, a1, a2, a3, a4, a5, a6⟩ :: r)

private def KDChunkEnv.pushList {α : Type} (e : KDChunkEnv α) : List α → KDChunkEnv α
  | [] => e
  | v :: vs => pushList (e.push v) vs

private def KDChunkEnv.ofArgs {α : Type} (args : List α) : KDChunkEnv α :=
  (KDChunkEnv.c0 []).pushList args

private def KDChunkEnv.getD {α : Type} (e : KDChunkEnv α) (i : Nat) (dflt : α) : α :=
  match e with
  | .c0 r => kdChunksGetD dflt r (Nat.div i 8) (Nat.mod i 8)
  | .c1 a0 r => match i with | 0 => a0 | j + 1 => kdChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c2 a0 a1 r => match i with | 0 => a0 | 1 => a1 | j + 2 => kdChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c3 a0 a1 a2 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | j + 3 => kdChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c4 a0 a1 a2 a3 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | j + 4 => kdChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c5 a0 a1 a2 a3 a4 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | j + 5 => kdChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c6 a0 a1 a2 a3 a4 a5 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | j + 6 => kdChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | j + 7 => kdChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)

private def KDChunkEnv.toList {α : Type} : KDChunkEnv α → List α
  | .c0 r => kdChunksToList r
  | .c1 a0 r => a0 :: kdChunksToList r
  | .c2 a0 a1 r => a0 :: a1 :: kdChunksToList r
  | .c3 a0 a1 a2 r => a0 :: a1 :: a2 :: kdChunksToList r
  | .c4 a0 a1 a2 a3 r => a0 :: a1 :: a2 :: a3 :: kdChunksToList r
  | .c5 a0 a1 a2 a3 a4 r => a0 :: a1 :: a2 :: a3 :: a4 :: kdChunksToList r
  | .c6 a0 a1 a2 a3 a4 a5 r => a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: kdChunksToList r
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: kdChunksToList r

private theorem KDChunkEnv.toList_push {α : Type} (e : KDChunkEnv α) (v : α) :
    (e.push v).toList = v :: e.toList := by cases e <;> rfl

private theorem KDChunkEnv.toList_pushList {α : Type} :
    ∀ (e : KDChunkEnv α) (vs : List α), (e.pushList vs).toList = vs.reverse ++ e.toList
  | _, [] => rfl
  | e, v :: vs => by simp [KDChunkEnv.pushList, toList_pushList, toList_push]

private theorem KDChunkEnv.toList_ofArgs {α : Type} (args : List α) :
    (KDChunkEnv.ofArgs args).toList = args.reverse := by
  simpa [KDChunkEnv.ofArgs, KDChunkEnv.toList, kdChunksToList] using
    KDChunkEnv.toList_pushList (KDChunkEnv.c0 []) args

private theorem KDChunkEnv.getD_eq {α : Type} (e : KDChunkEnv α) (i : Nat) (dflt : α) :
    e.getD i dflt = e.toList.getD i dflt := by
  cases e <;> dsimp only [KDChunkEnv.getD, KDChunkEnv.toList]
  · exact kdChunksGetD_eq dflt _ i
  · rcases i with _ | j <;> first | rfl | exact kdChunksGetD_eq dflt _ j
  · rcases i with _ | _ | j <;> first | rfl | exact kdChunksGetD_eq dflt _ j
  · rcases i with _ | _ | _ | j <;> first | rfl | exact kdChunksGetD_eq dflt _ j
  · rcases i with _ | _ | _ | _ | j <;> first | rfl | exact kdChunksGetD_eq dflt _ j
  · rcases i with _ | _ | _ | _ | _ | j <;> first | rfl | exact kdChunksGetD_eq dflt _ j
  · rcases i with _ | _ | _ | _ | _ | _ | j <;> first | rfl | exact kdChunksGetD_eq dflt _ j
  · rcases i with _ | _ | _ | _ | _ | _ | _ | j <;> first | rfl | exact kdChunksGetD_eq dflt _ j

private def getSValFE (fe : KDChunkEnv ExtVal) (v : VarId) : ExtVal :=
  fe.getD v (.val (.int .w64 0#64))

private theorem getSValFE_eq {fe : KDChunkEnv ExtVal} {senv : List ExtVal}
    (hE : fe.toList = senv) (v : VarId) : getSValFE fe v = extEnvGet senv v := by
  rw [← hE]; exact fe.getD_eq v (.val (.int .w64 0#64))

private def strictKDFE {β : Type} (fe : KDChunkEnv ExtVal) (k : KDChunkEnv ExtVal → β) : β :=
  match fe with
  | .c0 r => k (.c0 r) | .c1 a0 r => k (.c1 a0 r)
  | .c2 a0 a1 r => k (.c2 a0 a1 r) | .c3 a0 a1 a2 r => k (.c3 a0 a1 a2 r)
  | .c4 a0 a1 a2 a3 r => k (.c4 a0 a1 a2 a3 r) | .c5 a0 a1 a2 a3 a4 r => k (.c5 a0 a1 a2 a3 a4 r)
  | .c6 a0 a1 a2 a3 a4 a5 r => k (.c6 a0 a1 a2 a3 a4 a5 r)
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => k (.c7 a0 a1 a2 a3 a4 a5 a6 r)

private theorem strictKDFE_eq {β : Type} (fe : KDChunkEnv ExtVal) (k : KDChunkEnv ExtVal → β) :
    strictKDFE fe k = k fe := by cases fe <;> rfl

private theorem kd_land7_eq_mod8 (n : Nat) : Nat.land n 7 = n % 8 :=
  Nat.and_two_pow_sub_one_eq_mod n 3

private theorem kd_shr3_eq_div8 (n : Nat) : Nat.shiftRight n 3 = n / 8 :=
  Nat.shiftRight_eq_div_pow n 3

private def wlogAllAligned8 : List MlKemV5SymEngine.WriteEntry → Bool
  | [] => true
  | e :: rest => Nat.beq (Nat.land e.off 7) 0 && (memWEq e.w .w64 || memWEq e.w .w128) && wlogAllAligned8 rest

private def wlogTrieInsert (e : MlKemV5SymEngine.WriteEntry)
    (t : MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry) :
    MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry :=
  match e.w with
  | .w128 => (t.set (Nat.shiftRight e.off 3) (some e)).set (Nat.shiftRight (e.off + 8) 3) (some e)
  | _ => t.set (Nat.shiftRight e.off 3) (some e)

private def wlogToTrie : List MlKemV5SymEngine.WriteEntry → MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry
  | [] => .empty
  | e :: rest => wlogTrieInsert e (wlogToTrie rest)

private def lookupWlog8Trie (t : MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry) (off : Nat) : Option ExtVal :=
  match t.get? (Nat.shiftRight off 3) with
  | none => none
  | some e =>
    match e.w with
    | .w64 => if Nat.beq e.off off && extValMatchesWidth .w64 e.sval then some e.sval else none
    | .w128 =>
      if Nat.beq e.off off then match e.sval with | .val (.v128 v) => some (.val (.int .w64 (lane64 v 0))) | _ => none
      else if Nat.beq (e.off + 8) off then match e.sval with | .val (.v128 v) => some (.val (.int .w64 (lane64 v 1))) | _ => none
      else none
    | _ => none

private def lookupWlog16Trie (t : MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry) (off : Nat) : Option (BitVec 128) :=
  match t.get? (Nat.shiftRight off 3), t.get? (Nat.shiftRight (off + 8) 3) with
  | some e1, some e2 =>
    if Nat.beq e1.off off && memWEq e1.w .w128 && Nat.beq e2.off off && memWEq e2.w .w128 then
      match e1.sval with | .val (.v128 v) => some v | _ => none
    else none
  | _, _ => none

private def loadWlogTrie (off : Nat) (w : MemW) (rd0 : MemW → Nat → Option ExtVal)
    (t : MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry) : Option ExtVal :=
  match w with
  | .w64 =>
    match t.get? (Nat.shiftRight off 3) with
    | none =>
      match rd0 .w64 off with
      | none => none
      | some ev => if MlKemV5SymEngine.extValIsExact ev then some ev else none
    | some e =>
      if Nat.beq e.off off && memWEq e.w .w64 && extValMatchesWidth .w64 e.sval then some e.sval else none
  | .w128 =>
    match t.get? (Nat.shiftRight off 3), t.get? (Nat.shiftRight (off + 8) 3) with
    | none, none =>
      match rd0 .w128 off with
      | none => none
      | some ev => if MlKemV5SymEngine.extValIsExact ev then some ev else none
    | some e1, some e2 =>
      if Nat.beq e1.off off && memWEq e1.w .w128 && Nat.beq e2.off off && memWEq e2.w .w128 &&
         extValMatchesWidth .w128 e1.sval then some e1.sval else none
    | _, _ => none
  | _ => none

private theorem lookupWlog8Trie_eq (off : Nat) (hOff : off % 8 = 0) :
    ∀ (wlog : List MlKemV5SymEngine.WriteEntry), wlogAllAligned8 wlog = true →
      lookupWlog8Trie (wlogToTrie wlog) off = lookupWlog8 wlog off
  | [], _ => by simp [lookupWlog8Trie, wlogToTrie, MlKemV5SymEngine.NatTrie.get?, lookupWlog8, lookupWlog8Go]
  | e :: rest, hAl => by
    simp only [wlogAllAligned8, Bool.and_eq_true, Nat.beq_eq, kd_land7_eq_mod8, Bool.or_eq_true] at hAl
    rcases hAl with ⟨⟨hEOff, hEW⟩, hRest⟩
    have ih := lookupWlog8Trie_eq off hOff rest hRest
    unfold lookupWlog8Trie lookupWlog8 lookupWlog8Go wlogToTrie wlogTrieInsert
    cases hW : e.w with
    | w64 =>
      simp only [MlKemV5SymEngine.NatTrie.get?_set, kd_shr3_eq_div8]
      by_cases hEq : e.off = off
      · have hDiv : off / 8 = e.off / 8 := by omega
        simp [hDiv, hEq, hW]
      · have hNeDiv : off / 8 ≠ e.off / 8 := by omega
        have hDisj : (Nat.ble (off + 8) e.off || Nat.ble (e.off + 8) off) = true := by
          simp only [Bool.or_eq_true, Nat.ble_eq]; omega
        simp only [hNeDiv, ↓reduceIte, Nat.beq_eq, hEq, hDisj]
        simpa only [lookupWlog8Trie, lookupWlog8, kd_shr3_eq_div8, Nat.beq_eq] using ih
    | w128 =>
      simp only [MlKemV5SymEngine.NatTrie.get?_set, kd_shr3_eq_div8]
      by_cases hEq2 : e.off + 8 = off
      · have hDiv2 : off / 8 = (e.off + 8) / 8 := by omega
        have hNe1 : e.off ≠ off := by omega
        simp [hDiv2, hEq2, hNe1, hW, Nat.beq_eq]
      · have hNeDiv2 : off / 8 ≠ (e.off + 8) / 8 := by omega
        simp only [hNeDiv2, ↓reduceIte]
        by_cases hEq1 : e.off = off
        · have hDiv1 : off / 8 = e.off / 8 := by omega
          simp [hDiv1, hEq1, hW]
        · have hNeDiv1 : off / 8 ≠ e.off / 8 := by omega
          have hDisj : (Nat.ble (off + 8) e.off || Nat.ble (e.off + 16) off) = true := by
            simp only [Bool.or_eq_true, Nat.ble_eq]; omega
          simp only [hNeDiv1, ↓reduceIte, Nat.beq_eq, hEq1, hEq2, hDisj]
          simpa only [lookupWlog8Trie, lookupWlog8, kd_shr3_eq_div8, Nat.beq_eq] using ih
    | w8 | w16 | w32 => simp [hW, memWEq] at hEW

private theorem kd_or_ble_false {a b c d : Nat} (h1 : b < a) (h2 : d < c) :
    (Nat.ble a b || Nat.ble c d) = false := by
  cases ha : Nat.ble a b <;> cases hc : Nat.ble c d <;> simp_all [Nat.ble_eq] <;> omega

private theorem lookupWlog16Trie_eq (off : Nat) (hOff : off % 8 = 0) :
    ∀ (wlog : List MlKemV5SymEngine.WriteEntry), wlogAllAligned8 wlog = true →
      lookupWlog16Trie (wlogToTrie wlog) off = lookupWlog16 wlog off
  | [], _ => by simp [lookupWlog16Trie, wlogToTrie, MlKemV5SymEngine.NatTrie.get?, lookupWlog16, lookupWlog16Go]
  | e :: rest, hAl => by
    simp only [wlogAllAligned8, Bool.and_eq_true, Nat.beq_eq, kd_land7_eq_mod8, Bool.or_eq_true] at hAl
    rcases hAl with ⟨⟨hEOff, hEW⟩, hRest⟩
    have ih := lookupWlog16Trie_eq off hOff rest hRest
    unfold lookupWlog16Trie lookupWlog16 lookupWlog16Go wlogToTrie wlogTrieInsert
    cases hW : e.w with
    | w64 =>
      simp only [MlKemV5SymEngine.NatTrie.get?_set, kd_shr3_eq_div8, MemW.bytes]
      by_cases h1 : e.off = off
      · have hDiv : off / 8 = e.off / 8 := by omega
        have hNoD : (Nat.ble (off + 16) e.off || Nat.ble (e.off + 8) off) = false :=
          kd_or_ble_false (by omega) (by omega)
        simp only [hDiv, ↓reduceIte, hNoD]
        cases (if (off + 8) / 8 = e.off / 8 then some e else (wlogToTrie rest).get? ((off + 8) / 8)) <;> simp [hW, memWEq]
      · by_cases h2 : e.off = off + 8
        · have hDiv2 : (off + 8) / 8 = e.off / 8 := by omega
          have hNeDiv1 : off / 8 ≠ e.off / 8 := by omega
          have hNoD : (Nat.ble (off + 16) e.off || Nat.ble (e.off + 8) off) = false :=
            kd_or_ble_false (by omega) (by omega)
          simp only [hNeDiv1, hDiv2, ↓reduceIte, hNoD]
          cases (wlogToTrie rest).get? (off / 8) <;> simp [hW, memWEq]
        · have hNeD1 : off / 8 ≠ e.off / 8 := by omega
          have hNeD2 : (off + 8) / 8 ≠ e.off / 8 := by omega
          have hDisj : (Nat.ble (off + 16) e.off || Nat.ble (e.off + 8) off) = true := by
            simp only [Bool.or_eq_true, Nat.ble_eq]; omega
          simp only [hNeD1, hNeD2, ↓reduceIte, hDisj]
          simpa only [lookupWlog16Trie, lookupWlog16, kd_shr3_eq_div8] using ih
    | w128 =>
      simp only [MlKemV5SymEngine.NatTrie.get?_set, kd_shr3_eq_div8]
      by_cases h1 : e.off = off
      · have hNe1 : off / 8 ≠ (e.off + 8) / 8 := by omega
        have hDiv1 : off / 8 = e.off / 8 := by omega
        have hDiv2 : (off + 8) / 8 = (e.off + 8) / 8 := by omega
        simp [hDiv1, hDiv2, h1, hW, memWEq]
      · by_cases h2 : e.off + 8 = off
        · have hDiv : off / 8 = (e.off + 8) / 8 := by omega
          have hNoD : (Nat.ble (off + 16) e.off || Nat.ble (e.off + 16) off) = false :=
            kd_or_ble_false (by omega) (by omega)
          simp only [hDiv, ↓reduceIte, hNoD, Nat.beq_eq, h1]
          cases (if (off + 8) / 8 = (e.off + 8) / 8 then some e
                 else if (off + 8) / 8 = e.off / 8 then some e else (wlogToTrie rest).get? ((off + 8) / 8)) <;>
            simp [Nat.beq_eq, h1]
        · by_cases h3 : e.off = off + 8
          · have hNoD : (Nat.ble (off + 16) e.off || Nat.ble (e.off + 16) off) = false :=
              kd_or_ble_false (by omega) (by omega)
            have hNe1 : off / 8 ≠ (e.off + 8) / 8 := by omega
            have hNe2 : off / 8 ≠ e.off / 8 := by omega
            have hNe3 : (off + 8) / 8 ≠ (e.off + 8) / 8 := by omega
            have hDiv4 : (off + 8) / 8 = e.off / 8 := by omega
            simp only [hNe1, hNe2, hDiv4, ↓reduceIte, hNoD]
            cases (wlogToTrie rest).get? (off / 8) <;> simp [Nat.beq_eq, h1]
          · have hNeA : off / 8 ≠ (e.off + 8) / 8 := by omega
            have hNeB : off / 8 ≠ e.off / 8 := by omega
            have hNeC : (off + 8) / 8 ≠ (e.off + 8) / 8 := by omega
            have hNeD : (off + 8) / 8 ≠ e.off / 8 := by omega
            have hDisj : (Nat.ble (off + 16) e.off || Nat.ble (e.off + 16) off) = true := by
              simp only [Bool.or_eq_true, Nat.ble_eq]; omega
            simp only [hNeA, hNeB, hNeC, hNeD, ↓reduceIte, hDisj, Nat.beq_eq, h1]
            simpa only [lookupWlog16Trie, lookupWlog16, kd_shr3_eq_div8, Nat.beq_eq] using ih
    | w8 | w16 | w32 => simp [hW, memWEq] at hEW

private theorem loadWlogTrie_eq (off : Nat) (hOff : off % 8 = 0) (w : MemW)
    (hW0 : w = .w64 ∨ w = .w128) (rd0 : MemW → Nat → Option ExtVal) :
    ∀ (wlog : List MlKemV5SymEngine.WriteEntry), wlogAllAligned8 wlog = true →
      loadWlogTrie off w rd0 (wlogToTrie wlog) = loadWlogFast off w.bytes w rd0 wlog
  | [], _ => by
    rcases hW0 with rfl | rfl <;>
      simp [loadWlogTrie, wlogToTrie, MlKemV5SymEngine.NatTrie.get?, loadWlogFast]
  | e :: rest, hAl => by
    simp only [wlogAllAligned8, Bool.and_eq_true, Nat.beq_eq, kd_land7_eq_mod8, Bool.or_eq_true] at hAl
    rcases hAl with ⟨⟨hEOff, hEW⟩, hRest⟩
    have ih := loadWlogTrie_eq off hOff w hW0 rd0 rest hRest
    rcases hW0 with rfl | rfl
    · unfold loadWlogTrie loadWlogFast wlogToTrie wlogTrieInsert
      cases hW : e.w with
      | w64 =>
        simp only [MlKemV5SymEngine.NatTrie.get?_set, kd_shr3_eq_div8, MemW.bytes, memWEq]
        by_cases hEq : e.off = off
        · have hDiv : off / 8 = e.off / 8 := by omega
          have hNoD : (Nat.ble (off + 8) e.off || Nat.ble (e.off + 8) off) = false :=
            kd_or_ble_false (by omega) (by omega)
          simp [hDiv, hEq, hW]
        · have hNeDiv : off / 8 ≠ e.off / 8 := by omega
          have hDisj : (Nat.ble (off + 8) e.off || Nat.ble (e.off + 8) off) = true := by
            simp only [Bool.or_eq_true, Nat.ble_eq]; omega
          have hBeqF : Nat.beq e.off off = false := by
            cases hB : Nat.beq e.off off with
            | false => rfl
            | true => exact absurd (Nat.eq_of_beq_eq_true hB) hEq
          simp only [hNeDiv, ↓reduceIte, hBeqF, Bool.false_and, Bool.false_eq_true, hDisj]
          simpa only [loadWlogTrie, kd_shr3_eq_div8, MemW.bytes, memWEq] using ih
      | w128 =>
        simp only [MlKemV5SymEngine.NatTrie.get?_set, kd_shr3_eq_div8, MemW.bytes]
        by_cases h1 : e.off = off
        · have hNe : off / 8 ≠ (e.off + 8) / 8 := by omega
          have hDiv : off / 8 = e.off / 8 := by omega
          have hNoD : (Nat.ble (off + 8) e.off || Nat.ble (e.off + 16) off) = false :=
            kd_or_ble_false (by omega) (by omega)
          simp [hDiv, h1, hW, memWEq]
        · by_cases h2 : e.off + 8 = off
          · have hDiv : off / 8 = (e.off + 8) / 8 := by omega
            have hNoD : (Nat.ble (off + 8) e.off || Nat.ble (e.off + 16) off) = false :=
              kd_or_ble_false (by omega) (by omega)
            simp [hDiv, hW, memWEq, hNoD]
          · have hNeA : off / 8 ≠ (e.off + 8) / 8 := by omega
            have hNeB : off / 8 ≠ e.off / 8 := by omega
            have hDisj : (Nat.ble (off + 8) e.off || Nat.ble (e.off + 16) off) = true := by
              simp only [Bool.or_eq_true, Nat.ble_eq]; omega
            have hBeqF : Nat.beq e.off off = false := by
              cases hB : Nat.beq e.off off with
              | false => rfl
              | true => exact absurd (Nat.eq_of_beq_eq_true hB) h1
            simp only [hNeA, hNeB, ↓reduceIte, hBeqF, memWEq, Bool.and_false, Bool.false_and, Bool.false_eq_true, hDisj]
            simpa only [loadWlogTrie, kd_shr3_eq_div8, MemW.bytes, memWEq] using ih
      | w8 | w16 | w32 => simp [hW, memWEq] at hEW
    · unfold loadWlogTrie loadWlogFast wlogToTrie wlogTrieInsert
      cases hW : e.w with
      | w64 =>
        simp only [MlKemV5SymEngine.NatTrie.get?_set, kd_shr3_eq_div8, MemW.bytes]
        by_cases h1 : e.off = off
        · have hDiv : off / 8 = e.off / 8 := by omega
          have hNe : (off + 8) / 8 ≠ e.off / 8 := by omega
          have hNoD : (Nat.ble (off + 16) e.off || Nat.ble (e.off + 8) off) = false :=
            kd_or_ble_false (by omega) (by omega)
          simp only [hDiv, hNe, ↓reduceIte, memWEq, Bool.and_false, Bool.false_and, hNoD]
          cases (wlogToTrie rest).get? ((off + 8) / 8) <;> simp [hW]
        · by_cases h2 : e.off = off + 8
          · have hDiv : (off + 8) / 8 = e.off / 8 := by omega
            have hNe : off / 8 ≠ e.off / 8 := by omega
            have hNoD : (Nat.ble (off + 16) e.off || Nat.ble (e.off + 8) off) = false :=
              kd_or_ble_false (by omega) (by omega)
            simp only [hNe, hDiv, ↓reduceIte, memWEq, Bool.and_false, Bool.false_and, hNoD]
            cases (wlogToTrie rest).get? (off / 8) <;> simp [hW]
          · have hNeA : off / 8 ≠ e.off / 8 := by omega
            have hNeB : (off + 8) / 8 ≠ e.off / 8 := by omega
            have hDisj : (Nat.ble (off + 16) e.off || Nat.ble (e.off + 8) off) = true := by
              simp only [Bool.or_eq_true, Nat.ble_eq]; omega
            have hBeqF : Nat.beq e.off off = false := by
              cases hB : Nat.beq e.off off with
              | false => rfl
              | true => exact absurd (Nat.eq_of_beq_eq_true hB) h1
            simp only [hNeA, hNeB, ↓reduceIte, hBeqF, memWEq, Bool.and_false, Bool.false_and, Bool.false_eq_true, hDisj]
            simpa only [loadWlogTrie, kd_shr3_eq_div8, MemW.bytes, memWEq] using ih
      | w128 =>
        simp only [MlKemV5SymEngine.NatTrie.get?_set, kd_shr3_eq_div8, MemW.bytes]
        by_cases h1 : e.off = off
        · have hNe : off / 8 ≠ (e.off + 8) / 8 := by omega
          have hDiv1 : off / 8 = e.off / 8 := by omega
          have hDiv2 : (off + 8) / 8 = (e.off + 8) / 8 := by omega
          have hNoD : (Nat.ble (off + 16) e.off || Nat.ble (e.off + 16) off) = false :=
            kd_or_ble_false (by omega) (by omega)
          simp [hDiv1, hDiv2, h1, hW, memWEq]
        · by_cases h2 : e.off + 8 = off
          · have hDiv : off / 8 = (e.off + 8) / 8 := by omega
            have hNoD : (Nat.ble (off + 16) e.off || Nat.ble (e.off + 16) off) = false :=
              kd_or_ble_false (by omega) (by omega)
            simp only [hDiv, ↓reduceIte, hNoD]
            cases (if (off + 8) / 8 = (e.off + 8) / 8 then some e
                   else if (off + 8) / 8 = e.off / 8 then some e else (wlogToTrie rest).get? ((off + 8) / 8)) <;>
              simp [Nat.beq_eq, h1]
          · by_cases h3 : e.off = off + 8
            · have hNoD : (Nat.ble (off + 16) e.off || Nat.ble (e.off + 16) off) = false :=
                kd_or_ble_false (by omega) (by omega)
              have hNe1 : off / 8 ≠ (e.off + 8) / 8 := by omega
              have hNe2 : off / 8 ≠ e.off / 8 := by omega
              have hNe3 : (off + 8) / 8 ≠ (e.off + 8) / 8 := by omega
              have hDiv4 : (off + 8) / 8 = e.off / 8 := by omega
              simp only [hNe1, hNe2, hDiv4, ↓reduceIte, hNoD]
              cases (wlogToTrie rest).get? (off / 8) <;> simp [Nat.beq_eq, h1]
            · have hNeA : off / 8 ≠ (e.off + 8) / 8 := by omega
              have hNeB : off / 8 ≠ e.off / 8 := by omega
              have hNeC : (off + 8) / 8 ≠ (e.off + 8) / 8 := by omega
              have hNeD : (off + 8) / 8 ≠ e.off / 8 := by omega
              have hDisj : (Nat.ble (off + 16) e.off || Nat.ble (e.off + 16) off) = true := by
                simp only [Bool.or_eq_true, Nat.ble_eq]; omega
              have hBeqF : Nat.beq e.off off = false := by
                cases hB : Nat.beq e.off off with
                | false => rfl
                | true => exact absurd (Nat.eq_of_beq_eq_true hB) h1
              simp only [hNeA, hNeB, hNeC, hNeD, ↓reduceIte, hBeqF, Bool.false_and, Bool.false_eq_true, hDisj]
              simpa only [loadWlogTrie, kd_shr3_eq_div8, MemW.bytes, memWEq] using ih
      | w8 | w16 | w32 => simp [hW, memWEq] at hEW

private def stepLogOpFE (symMap : SymId → Option ExtVal) (allocaMap : AllocaId → Option ExtVal)
    (rd : Nat → MemW → Nat → Option ExtVal) (op : Op) (fe : KDChunkEnv ExtVal)
    (wlog : List MlKemV5SymEngine.WriteEntry)
    (wt : MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry) (aligned : Bool) :
    Option (KDChunkEnv ExtVal × List MlKemV5SymEngine.WriteEntry × MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry × Bool) :=
  match op with
  | .pure p argVars =>
    match p, argVars with
    | .const iw v, [] => some (fe.push (.val (.int iw v)), wlog, wt, aligned)
    | .allocaAddr slot (.ofNat n), [] =>
      match allocaMap slot with
      | some (.ptr i o) => some (fe.push (.ptr i (o + n)), wlog, wt, aligned)
      | _ =>
        match MlKemV5SymEngine.stepExtPure { extCfgAlignAny with allowAny := false }
            (symMapOfBase symMap) (allocaMapOfBase allocaMap) p [] with
        | some ev => if MlKemV5SymEngine.extValIsExact ev then some (fe.push ev, wlog, wt, aligned) else none
        | none => none
    | .bin .add .w64, [a, b] =>
      match getSValFE fe a, getSValFE fe b with
      | .ptr i off, .val (.int .w64 k) | .val (.int .w64 k), .ptr i off =>
        let r := MlKemV5SymEngine.addExtPtrU64 i off k
        if MlKemV5SymEngine.extValIsExact r then some (fe.push r, wlog, wt, aligned) else none
      | _, _ =>
        match MlKemV5SymEngine.stepExtPure { extCfgAlignAny with allowAny := false }
            (symMapOfBase symMap) (allocaMapOfBase allocaMap) p [getSValFE fe a, getSValFE fe b] with
        | some ev => if MlKemV5SymEngine.extValIsExact ev then some (fe.push ev, wlog, wt, aligned) else none
        | none => none
    | .bin .sub .w64, [a, b] =>
      match getSValFE fe a, getSValFE fe b with
      | .ptr i off, .val (.int .w64 k) =>
        if Nat.ble k.toNat off then some (fe.push (.ptr i (off - k.toNat)), wlog, wt, aligned)
        else
          match MlKemV5SymEngine.stepExtPure { extCfgAlignAny with allowAny := false }
              (symMapOfBase symMap) (allocaMapOfBase allocaMap) p [getSValFE fe a, getSValFE fe b] with
          | some ev => if MlKemV5SymEngine.extValIsExact ev then some (fe.push ev, wlog, wt, aligned) else none
          | none => none
      | _, _ =>
        match MlKemV5SymEngine.stepExtPure { extCfgAlignAny with allowAny := false }
            (symMapOfBase symMap) (allocaMapOfBase allocaMap) p [getSValFE fe a, getSValFE fe b] with
        | some ev => if MlKemV5SymEngine.extValIsExact ev then some (fe.push ev, wlog, wt, aligned) else none
        | none => none
    | _, _ =>
      match MlKemV5SymEngine.stepExtPure { extCfgAlignAny with allowAny := false }
          (symMapOfBase symMap) (allocaMapOfBase allocaMap) p (argVars.map (getSValFE fe)) with
      | some ev => if MlKemV5SymEngine.extValIsExact ev then some (fe.push ev, wlog, wt, aligned) else none
      | none => none
  | .load w addrVar =>
    match getSValFE fe addrVar with
    | .ptr 0 off =>
      let res :=
        if aligned && Nat.beq (Nat.land off 7) 0 && (memWEq w .w64 || memWEq w .w128) then
          loadWlogTrie off w (rd 0) wt
        else
          loadWlogFast off w.bytes w (rd 0) wlog
      match res with
      | some ev => some (fe.push ev, wlog, wt, aligned)
      | none => none
    | .ptr bi off =>
      match rd bi w off with
      | some ev => if MlKemV5SymEngine.extValIsExact ev then some (fe.push ev, wlog, wt, aligned) else none
      | none => none
    | _ => none
  | .store w addrVar valVar =>
    match getSValFE fe addrVar with
    | .ptr 0 off =>
      let sv := getSValFE fe valVar
      if Nat.ble (off + w.bytes) 34800 && MlKemV5SymEngine.extValIsExact sv then
        let entry : MlKemV5SymEngine.WriteEntry := { off := off, w := w, sval := sv }
        let al' := aligned && Nat.beq (Nat.land off 7) 0 && (memWEq w .w64 || memWEq w .w128)
        let wt' := if al' then wlogTrieInsert entry wt else .empty
        some (fe, entry :: wlog, wt', al')
      else none
    | _ => none
  | .isaRaw id argVars =>
    if Nat.beq id 0x0343 then
      match argVars with
      | [a, b] =>
        if Nat.beq a b then
          match getSValFE fe a with
          | .val (.v128 vn) => some (fe.push (.val (.v128 vn)), wlog, wt, aligned)
          | _ =>
            (MlKemV5SymEngine.extractExtVals (argVars.map (getSValFE fe))).bind fun vals =>
              (MlKemV5BufSim.evalMlKemRaw id vals).map fun outs => (fe.pushList (outs.map .val), wlog, wt, aligned)
        else
          match getSValFE fe a, getSValFE fe b with
          | .val (.v128 vn), .val (.v128 vm) => some (fe.push (.val (.v128 (vn ||| vm))), wlog, wt, aligned)
          | _, _ =>
            (MlKemV5SymEngine.extractExtVals (argVars.map (getSValFE fe))).bind fun vals =>
              (MlKemV5BufSim.evalMlKemRaw id vals).map fun outs => (fe.pushList (outs.map .val), wlog, wt, aligned)
      | _ =>
        (MlKemV5SymEngine.extractExtVals (argVars.map (getSValFE fe))).bind fun vals =>
          (MlKemV5BufSim.evalMlKemRaw id vals).map fun outs => (fe.pushList (outs.map .val), wlog, wt, aligned)
    else
      let valsOpt : Option (List Val) :=
        match argVars with
        | [a] => match getSValFE fe a with | .val v => some [v] | _ => none
        | [a, b] => match getSValFE fe a, getSValFE fe b with | .val va, .val vb => some [va, vb] | _, _ => none
        | [a, b, c] => match getSValFE fe a, getSValFE fe b, getSValFE fe c with | .val va, .val vb, .val vc => some [va, vb, vc] | _, _, _ => none
        | _ => MlKemV5SymEngine.extractExtVals (argVars.map (getSValFE fe))
      match valsOpt with
      | some vals =>
        match evalGlueRaw id vals with
        | some [out] => some (fe.push (.val out), wlog, wt, aligned)
        | some outs => some (fe.pushList (outs.map .val), wlog, wt, aligned)
        | none =>
          (MlKemV5SymEngine.extractExtVals (argVars.map (getSValFE fe))).bind fun vals' =>
            (MlKemV5BufSim.evalMlKemRaw id vals').map fun outs => (fe.pushList (outs.map .val), wlog, wt, aligned)
      | none => none
  | _ => none

private theorem stepLogOpFE_eq {symMap : SymId → Option ExtVal} {allocaMap : AllocaId → Option ExtVal}
    {rd : Nat → MemW → Nat → Option ExtVal} {op : Op} {fe : KDChunkEnv ExtVal}
    {senv : List ExtVal} {wlog : List MlKemV5SymEngine.WriteEntry}
    {wt : MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry} {aligned : Bool}
    (hE : fe.toList = senv)
    (hAl : aligned = wlogAllAligned8 wlog)
    (hWt : aligned = true → wt = wlogToTrie wlog) :
    match stepLogOpFE symMap allocaMap rd op fe wlog wt aligned,
          MlKemV5SymEngine.stepLogOp extCfgAlignAny 34800 (symMapOfBase symMap) (allocaMapOfBase allocaMap) rd op senv wlog with
    | none, none => True
    | some (fe', wl1, wt1, al1), some (senv', wl2) =>
      fe'.toList = senv' ∧ wl1 = wl2 ∧ al1 = wlogAllAligned8 wl1 ∧ (al1 = true → wt1 = wlogToTrie wl1)
    | _, _ => False := by
  subst hAl
  have hMap : ∀ vs : List VarId, vs.map (getSValFE fe) = vs.map (extEnvGet senv) := fun vs =>
    List.map_congr_left fun v _ => getSValFE_eq hE v
  have hPureFb : ∀ p (argVars : List VarId),
      match (match MlKemV5SymEngine.stepExtPure { extCfgAlignAny with allowAny := false }
              (symMapOfBase symMap) (allocaMapOfBase allocaMap) p (argVars.map (getSValFE fe)) with
            | some ev => if MlKemV5SymEngine.extValIsExact ev then some (fe.push ev, wlog, wt, wlogAllAligned8 wlog) else none
            | none => none),
            MlKemV5SymEngine.stepLogOp extCfgAlignAny 34800 (symMapOfBase symMap) (allocaMapOfBase allocaMap) rd (.pure p argVars) senv wlog with
      | none, none => True
      | some (fe', wl1, wt1, al1), some (senv', wl2) =>
        fe'.toList = senv' ∧ wl1 = wl2 ∧ al1 = wlogAllAligned8 wl1 ∧ (al1 = true → wt1 = wlogToTrie wl1)
      | _, _ => False := by
    intro p argVars
    simp only [MlKemV5SymEngine.stepLogOp, hMap]
    cases MlKemV5SymEngine.stepExtPure { extCfgAlignAny with allowAny := false }
        (symMapOfBase symMap) (allocaMapOfBase allocaMap) p (argVars.map (extEnvGet senv)) with
    | none => trivial
    | some ev => cases hEx : MlKemV5SymEngine.extValIsExact ev with
      | false => simp [hEx]
      | true => simp [hEx, KDChunkEnv.toList_push, hE]; exact hWt
  have hRawFb : ∀ id (argVars : List VarId),
      match ((MlKemV5SymEngine.extractExtVals (argVars.map (getSValFE fe))).bind fun vals =>
              (MlKemV5BufSim.evalMlKemRaw id vals).map fun outs => (fe.pushList (outs.map .val), wlog, wt, wlogAllAligned8 wlog)),
            MlKemV5SymEngine.stepLogOp extCfgAlignAny 34800 (symMapOfBase symMap) (allocaMapOfBase allocaMap) rd (.isaRaw id argVars) senv wlog with
      | none, none => True
      | some (fe', wl1, wt1, al1), some (senv', wl2) =>
        fe'.toList = senv' ∧ wl1 = wl2 ∧ al1 = wlogAllAligned8 wl1 ∧ (al1 = true → wt1 = wlogToTrie wl1)
      | _, _ => False := by
    intro id argVars
    simp only [MlKemV5SymEngine.stepLogOp, hMap]
    cases MlKemV5SymEngine.extractExtVals (argVars.map (extEnvGet senv)) with
    | none => trivial
    | some vals =>
      simp only [Option.bind_some]
      cases hR : MlKemV5BufSim.evalMlKemRaw id vals with
      | none => simp
      | some outs => simp [KDChunkEnv.toList_pushList, hE, List.map_reverse]; exact hWt
  cases op with
  | pure p argVars =>
    cases p with
    | const iw v =>
      cases argVars with
      | nil => simp [stepLogOpFE, MlKemV5SymEngine.stepLogOp, MlKemV5SymEngine.stepExtPure, MlKemV5SymEngine.stepExtPureFallback, MlKemV5SymEngine.extractExtVals, evalCorePureOp, MlKemV5SymEngine.extValIsExact, KDChunkEnv.toList_push, hE]; exact hWt
      | cons _ _ => exact hPureFb (.const iw v) _
    | allocaAddr slot off =>
      cases off with
      | negSucc _ => exact hPureFb _ argVars
      | ofNat n =>
        cases argVars with
        | nil =>
          dsimp only [stepLogOpFE]
          cases hA : allocaMap slot with
          | none => exact hPureFb (.allocaAddr slot (.ofNat n)) []
          | some ev =>
            cases ev with
            | ptr i o =>
              simp [MlKemV5SymEngine.stepLogOp, MlKemV5SymEngine.stepExtPure, allocaMapOfBase, hA,
                MlKemV5SymEngine.addExtPtrInt, MlKemV5SymEngine.extValIsExact, KDChunkEnv.toList_push, hE]; exact hWt
            | _ => exact hPureFb (.allocaAddr slot (.ofNat n)) []
        | cons _ _ => exact hPureFb _ _
    | bin bop iw =>
      cases iw with
      | w64 =>
        cases bop with
        | add =>
          match argVars with
          | [a, b] =>
            dsimp only [stepLogOpFE]
            have hGa := getSValFE_eq hE a; have hGb := getSValFE_eq hE b
            rw [hGa, hGb]
            cases h1 : extEnvGet senv a with
            | val vl =>
              cases vl with
              | int w k =>
                cases w with
                | w64 =>
                  cases h2 : extEnvGet senv b with
                  | ptr i off =>
                    simp only [MlKemV5SymEngine.stepLogOp, MlKemV5SymEngine.stepExtPure, List.map_cons, List.map_nil, h1, h2]
                    cases hEx : MlKemV5SymEngine.extValIsExact (MlKemV5SymEngine.addExtPtrU64 i off k) with
                    | false => simp
                    | true => simp [KDChunkEnv.toList_push, hE]; exact hWt
                  | _ => simpa [List.map_cons, List.map_nil, hGa, hGb, h1, h2] using hPureFb (.bin .add .w64) [a, b]
                | _ => simpa [List.map_cons, List.map_nil, hGa, hGb, h1] using hPureFb (.bin .add .w64) [a, b]
              | _ => simpa [List.map_cons, List.map_nil, hGa, hGb, h1] using hPureFb (.bin .add .w64) [a, b]
            | ptr i off =>
              cases h2 : extEnvGet senv b with
              | val vl =>
                cases vl with
                | int w k =>
                  cases w with
                  | w64 =>
                    simp only [MlKemV5SymEngine.stepLogOp, MlKemV5SymEngine.stepExtPure, List.map_cons, List.map_nil, h1, h2]
                    cases hEx : MlKemV5SymEngine.extValIsExact (MlKemV5SymEngine.addExtPtrU64 i off k) with
                    | false => simp
                    | true => simp [KDChunkEnv.toList_push, hE]; exact hWt
                  | _ => simpa [List.map_cons, List.map_nil, hGa, hGb, h1, h2] using hPureFb (.bin .add .w64) [a, b]
                | _ => simpa [List.map_cons, List.map_nil, hGa, hGb, h1, h2] using hPureFb (.bin .add .w64) [a, b]
              | _ => simpa [List.map_cons, List.map_nil, hGa, hGb, h1, h2] using hPureFb (.bin .add .w64) [a, b]
            | _ => simpa [List.map_cons, List.map_nil, hGa, hGb, h1] using hPureFb (.bin .add .w64) [a, b]
          | [] | [_] | _ :: _ :: _ :: _ => simpa only [stepLogOpFE] using hPureFb (.bin .add .w64) _
        | sub =>
          match argVars with
          | [a, b] =>
            dsimp only [stepLogOpFE]
            have hGa := getSValFE_eq hE a; have hGb := getSValFE_eq hE b
            rw [hGa, hGb]
            cases h1 : extEnvGet senv a with
            | ptr i off =>
              cases h2 : extEnvGet senv b with
              | val vl =>
                cases vl with
                | int w k =>
                  cases w with
                  | w64 =>
                    cases hLe : Nat.ble k.toNat off with
                    | true =>
                      simp only [hLe, ↓reduceIte, MlKemV5SymEngine.stepLogOp, MlKemV5SymEngine.stepExtPure,
                        List.map_cons, List.map_nil, h1, h2]
                      have hK : k.toNat ≤ off := Nat.ble_eq.mp hLe
                      simp [MlKemV5SymEngine.extValIsExact, KDChunkEnv.toList_push, hE]; exact hWt
                    | false =>
                      simpa [hLe, List.map_cons, List.map_nil, hGa, hGb, h1, h2] using hPureFb (.bin .sub .w64) [a, b]
                  | _ => simpa [List.map_cons, List.map_nil, hGa, hGb, h1, h2] using hPureFb (.bin .sub .w64) [a, b]
                | _ => simpa [List.map_cons, List.map_nil, hGa, hGb, h1, h2] using hPureFb (.bin .sub .w64) [a, b]
              | _ => simpa [List.map_cons, List.map_nil, hGa, hGb, h1, h2] using hPureFb (.bin .sub .w64) [a, b]
            | _ => simpa [List.map_cons, List.map_nil, hGa, hGb, h1] using hPureFb (.bin .sub .w64) [a, b]
          | [] | [_] | _ :: _ :: _ :: _ => simpa only [stepLogOpFE] using hPureFb (.bin .sub .w64) _
        | _ => simpa only [stepLogOpFE] using hPureFb _ _
      | _ => simpa only [stepLogOpFE] using hPureFb _ _
    | _ => simpa only [stepLogOpFE] using hPureFb _ _
  | load w addrVar =>
    simp only [stepLogOpFE, MlKemV5SymEngine.stepLogOp, getSValFE_eq hE]
    cases extEnvGet senv addrVar with
    | ptr bi off =>
      cases bi with
      | zero =>
        have hLoadEq :
            (if wlogAllAligned8 wlog && Nat.beq (Nat.land off 7) 0 && (memWEq w .w64 || memWEq w .w128) then
              loadWlogTrie off w (rd 0) wt
            else loadWlogFast off w.bytes w (rd 0) wlog) =
            (match MlKemV5SymEngine.lookupWlog off w wlog with
             | some ev => some ev
             | none =>
               if MlKemV5SymEngine.wlogDisjoint off w.bytes wlog then
                 (rd 0 w off).bind fun ev => if MlKemV5SymEngine.extValIsExact ev then some ev else none
               else none) := by
          rw [← loadWlogFast_eq]
          split
          · rename_i hC
            simp only [Bool.and_eq_true, Nat.beq_eq, kd_land7_eq_mod8, Bool.or_eq_true] at hC
            rcases hC with ⟨⟨hAlT, hOff0⟩, hW0⟩
            have hWOr : w = .w64 ∨ w = .w128 := by cases w <;> simp [memWEq] at hW0 ⊢
            rw [hWt hAlT]
            exact loadWlogTrie_eq off hOff0 w hWOr (rd 0) wlog hAlT
          · rfl
        simp only [hLoadEq]
        cases MlKemV5SymEngine.lookupWlog off w wlog with
        | some ev => simp [KDChunkEnv.toList_push, hE]; exact hWt
        | none =>
          cases hD : MlKemV5SymEngine.wlogDisjoint off w.bytes wlog with
          | false => simp
          | true =>
            simp only [↓reduceIte]
            cases hRd : rd 0 w off with
            | none => simp
            | some ev => cases hEx : MlKemV5SymEngine.extValIsExact ev with
              | false => simp [hEx]
              | true => simp [hEx, KDChunkEnv.toList_push, hE]; exact hWt
      | succ bi' =>
        cases hRd : rd (bi' + 1) w off with
        | none => simp [hRd]
        | some ev => cases hEx : MlKemV5SymEngine.extValIsExact ev with
          | false => simp [hRd, hEx]
          | true => simp [hRd, hEx, KDChunkEnv.toList_push, hE]; exact hWt
    | _ => trivial
  | store w addrVar valVar =>
    simp only [stepLogOpFE, MlKemV5SymEngine.stepLogOp, getSValFE_eq hE]
    cases extEnvGet senv addrVar with
    | ptr bi off =>
      cases bi with
      | zero =>
        cases hOk : (Nat.ble (off + w.bytes) 34800 && MlKemV5SymEngine.extValIsExact (extEnvGet senv valVar)) with
        | false => simp [hOk]
        | true =>
          simp only [hOk, ↓reduceIte]
          exact ⟨hE, trivial, by simp [wlogAllAligned8, Bool.and_comm, Bool.and_left_comm, Bool.and_assoc],
            fun hAl' => by simp only [hAl', ↓reduceIte]; simp only [Bool.and_eq_true] at hAl'; rw [hWt hAl'.1.1]; rfl⟩
      | succ _ => trivial
    | _ => trivial
  | isaRaw id argVars =>
    dsimp only [stepLogOpFE]
    by_cases hId : Nat.beq id 0x0343 = true
    · simp only [hId, ↓reduceIte]
      have hIdEq : id = 0x0343 := Nat.eq_of_beq_eq_true hId
      subst hIdEq
      match argVars with
      | [a, b] =>
        by_cases hAb : Nat.beq a b = true
        · simp only [hAb, ↓reduceIte]
          have hAbEq : a = b := Nat.eq_of_beq_eq_true hAb
          subst hAbEq
          have hGa := getSValFE_eq hE a
          rw [hGa]
          cases ha : extEnvGet senv a with
          | val va =>
            cases va with
            | v128 vn =>
              simp only [MlKemV5SymEngine.stepLogOp, List.map_cons, List.map_nil, ha,
                MlKemV5SymEngine.extractExtVals, Option.map_some, Option.bind_some]
              rw [show MlKemV5BufSim.evalMlKemRaw 0x0343 [.v128 vn, .v128 vn] = some [.v128 (vn ||| vn)] from rfl, BitVec.or_self]
              simp [KDChunkEnv.toList_push, hE]; exact hWt
            | _ => simpa [List.map_cons, List.map_nil, hGa, ha] using hRawFb 0x0343 [a, a]
          | _ => simpa [List.map_cons, List.map_nil, hGa, ha] using hRawFb 0x0343 [a, a]
        · simp only [hAb]
          have hGa := getSValFE_eq hE a; have hGb := getSValFE_eq hE b
          rw [hGa, hGb]
          cases ha : extEnvGet senv a with
          | val va =>
            cases va with
            | v128 vn =>
              cases hb : extEnvGet senv b with
              | val vb =>
                cases vb with
                | v128 vm =>
                  simp only [MlKemV5SymEngine.stepLogOp, List.map_cons, List.map_nil, ha, hb,
                    MlKemV5SymEngine.extractExtVals, Option.map_some, Option.bind_some, Bool.false_eq_true, ↓reduceIte]
                  rw [show MlKemV5BufSim.evalMlKemRaw 0x0343 [.v128 vn, .v128 vm] = some [.v128 (vn ||| vm)] from rfl]
                  simp [KDChunkEnv.toList_push, hE]; exact hWt
                | _ => simpa [List.map_cons, List.map_nil, hGa, hGb, ha, hb] using hRawFb 0x0343 [a, b]
              | _ => simpa [List.map_cons, List.map_nil, hGa, hGb, ha, hb] using hRawFb 0x0343 [a, b]
            | _ => simpa [List.map_cons, List.map_nil, hGa, hGb, ha] using hRawFb 0x0343 [a, b]
          | _ => simpa [List.map_cons, List.map_nil, hGa, hGb, ha] using hRawFb 0x0343 [a, b]
      | [] | [_] | _ :: _ :: _ :: _ => simpa only [] using hRawFb 0x0343 _
    · simp only [hId]
      have hValsEq :
          (match argVars with
           | [a] => match getSValFE fe a with | .val v => some [v] | _ => none
           | [a, b] => match getSValFE fe a, getSValFE fe b with | .val va, .val vb => some [va, vb] | _, _ => none
           | [a, b, c] => match getSValFE fe a, getSValFE fe b, getSValFE fe c with | .val va, .val vb, .val vc => some [va, vb, vc] | _, _, _ => none
           | _ => MlKemV5SymEngine.extractExtVals (argVars.map (getSValFE fe))) =
          MlKemV5SymEngine.extractExtVals (argVars.map (extEnvGet senv)) := by
        rw [← hMap]
        match argVars with
        | [] => rfl
        | [a] => simp only [List.map_cons, List.map_nil]; cases getSValFE fe a <;> simp [MlKemV5SymEngine.extractExtVals]
        | [a, b] => simp only [List.map_cons, List.map_nil]; cases getSValFE fe a <;> cases getSValFE fe b <;> simp [MlKemV5SymEngine.extractExtVals]
        | [a, b, c] => simp only [List.map_cons, List.map_nil]; cases getSValFE fe a <;> cases getSValFE fe b <;> cases getSValFE fe c <;> simp [MlKemV5SymEngine.extractExtVals]
        | _ :: _ :: _ :: _ :: _ => rfl
      rw [hValsEq]
      cases hEx : MlKemV5SymEngine.extractExtVals (argVars.map (extEnvGet senv)) with
      | none => simp [MlKemV5SymEngine.stepLogOp, hEx]
      | some vals =>
        cases hG : evalGlueRaw id vals with
        | none => simp only [hG]; exact hRawFb id argVars
        | some outs =>
          have hM := evalGlueRaw_eq_evalMlKemRaw id vals outs hG
          cases outs with
          | nil => simp [hG, MlKemV5SymEngine.stepLogOp, hEx, hM, KDChunkEnv.toList_pushList, hE]; exact hWt
          | cons o os =>
            cases os with
            | nil => simp [hG, MlKemV5SymEngine.stepLogOp, hEx, hM, KDChunkEnv.toList_push, hE]; exact hWt
            | cons _ _ => simp [hG, MlKemV5SymEngine.stepLogOp, hEx, hM, KDChunkEnv.toList_pushList, hE, List.map_reverse]; exact hWt
  | _ => trivial

private def stepLogOpsFE (symMap : SymId → Option ExtVal) (allocaMap : AllocaId → Option ExtVal)
    (rd : Nat → MemW → Nat → Option ExtVal) :
    List Op → KDChunkEnv ExtVal → List MlKemV5SymEngine.WriteEntry →
    MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry → Bool →
    Option (KDChunkEnv ExtVal × List MlKemV5SymEngine.WriteEntry × MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry × Bool)
  | [], fe, wlog, wt, al => some (fe, wlog, wt, al)
  | op :: rest, fe, wlog, wt, al =>
    match stepLogOpFE symMap allocaMap rd op fe wlog wt al with
    | none => none
    | some (fe', wlog', wt', al') =>
      match op with
      | .store _ _ _ =>
        MlKemV5RejKeccak.forceTrie wt' fun wt'' =>
          stepLogOpsFE symMap allocaMap rd rest fe' wlog' wt'' al'
      | _ =>
        strictKDFE fe' fun fe'' =>
          stepLogOpsFE symMap allocaMap rd rest fe'' wlog' wt' al'

private theorem stepLogOpsFE_eq {symMap : SymId → Option ExtVal} {allocaMap : AllocaId → Option ExtVal}
    {rd : Nat → MemW → Nat → Option ExtVal} :
    ∀ (ops : List Op) {fe : KDChunkEnv ExtVal} {senv : List ExtVal}
      {wlog : List MlKemV5SymEngine.WriteEntry} {wt : MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry} {al : Bool},
      fe.toList = senv → al = wlogAllAligned8 wlog → (al = true → wt = wlogToTrie wlog) →
      match stepLogOpsFE symMap allocaMap rd ops fe wlog wt al,
            MlKemV5SymEngine.stepLogOps extCfgAlignAny 34800 (symMapOfBase symMap) (allocaMapOfBase allocaMap) rd ops senv wlog with
      | none, none => True
      | some (fe', wl1, wt1, al1), some (senv', wl2) =>
        fe'.toList = senv' ∧ wl1 = wl2 ∧ al1 = wlogAllAligned8 wl1 ∧ (al1 = true → wt1 = wlogToTrie wl1)
      | _, _ => False
  | [], _, _, _, _, _, hE, hAl, hWt => ⟨hE, rfl, hAl, hWt⟩
  | op :: rest, fe, senv, wlog, wt, al, hE, hAl, hWt => by
    simp only [stepLogOpsFE, MlKemV5SymEngine.stepLogOps]
    have h1 := stepLogOpFE_eq (symMap := symMap) (allocaMap := allocaMap) (rd := rd) (op := op) hE hAl hWt
    cases hA : stepLogOpFE symMap allocaMap rd op fe wlog wt al <;>
      cases hB : MlKemV5SymEngine.stepLogOp extCfgAlignAny 34800 (symMapOfBase symMap) (allocaMapOfBase allocaMap) rd op senv wlog <;>
      simp only [hA, hB] at h1
    · trivial
    · rename_i p1 p2; rcases p1 with ⟨fe1, wl1, wt1, al1⟩; rcases p2 with ⟨senv1, wl2⟩
      rcases h1 with ⟨hE1, rfl, hAl1, hWt1⟩
      simp only [Option.bind_some]
      cases op <;> simp only [strictKDFE_eq, kdForceTrie_eq] <;>
        exact stepLogOpsFE_eq rest hE1 hAl1 hWt1

private def runLogBrChainTree (fn : V4Fn)
    (symMap : SymId → Option ExtVal) (allocaMap : AllocaId → Option ExtVal)
    (rd : Nat → MemW → Nat → Option ExtVal) :
    Nat → BlockId → List ExtVal → List MlKemV5SymEngine.WriteEntry →
    MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry → Bool →
    Option (BlockId × List ExtVal × List MlKemV5SymEngine.WriteEntry × MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry × Bool)
  | 0, b, sargs, wlog, wt, al => some (b, sargs, wlog, wt, al)
  | n + 1, b, sargs, wlog, wt, al =>
    match fn.blocks[b]? with
    | none => none
    | some blk =>
      match stepLogOpsFE symMap allocaMap rd blk.ops (KDChunkEnv.ofArgs sargs) wlog wt al with
      | none => none
      | some (fe', wlog', wt', al') =>
        match blk.term with
        | .br nb nargs =>
          let nSArgs := nargs.map (getSValFE fe')
          if MlKemV5SymEngine.extEnvAllExact nSArgs then
            MlKemV5SymEngine.strictExtValList nSArgs fun nSArgs' =>
              runLogBrChainTree fn symMap allocaMap rd n nb nSArgs' wlog' wt' al'
          else none
        | _ => none

private theorem runLogBrChainTree_eq {fn : V4Fn} {symMap : SymId → Option ExtVal}
    {allocaMap : AllocaId → Option ExtVal} {rd : Nat → MemW → Nat → Option ExtVal} :
    ∀ (n : Nat) (b : BlockId) (sargs : List ExtVal) (wlog : List MlKemV5SymEngine.WriteEntry)
      (wt : MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry) (al : Bool),
      al = wlogAllAligned8 wlog → (al = true → wt = wlogToTrie wlog) →
      match runLogBrChainTree fn symMap allocaMap rd n b sargs wlog wt al,
            runLogBrChain fn symMap allocaMap rd n b sargs wlog with
      | none, none => True
      | some (b1, s1, wl1, wt1, al1), some (b2, s2, wl2) =>
        b1 = b2 ∧ s1 = s2 ∧ wl1 = wl2 ∧ al1 = wlogAllAligned8 wl1 ∧ (al1 = true → wt1 = wlogToTrie wl1)
      | _, _ => False
  | 0, _, _, _, _, _, hAl, hWt => ⟨rfl, rfl, rfl, hAl, hWt⟩
  | n + 1, b, sargs, wlog, wt, al, hAl, hWt => by
    simp only [runLogBrChainTree, runLogBrChain]
    cases fn.blocks[b]? with
    | none => trivial
    | some blk =>
      have hOps := stepLogOpsFE_eq (symMap := symMap) (allocaMap := allocaMap) (rd := rd) blk.ops
        (KDChunkEnv.toList_ofArgs sargs) hAl hWt
      dsimp only
      rw [stepLogOpsLoc_eq, MlKemV5SymEngine.stepLogOpsFast_eq]
      cases hA : stepLogOpsFE symMap allocaMap rd blk.ops (KDChunkEnv.ofArgs sargs) wlog wt al <;>
        cases hB : MlKemV5SymEngine.stepLogOps extCfgAlignAny 34800 (symMapOfBase symMap) (allocaMapOfBase allocaMap) rd blk.ops sargs.reverse wlog <;>
        simp only [hA, hB] at hOps
      · trivial
      · rename_i p1 p2; rcases p1 with ⟨fe', wl1, wt1, al1⟩; rcases p2 with ⟨senv', wl2⟩
        rcases hOps with ⟨hE', rfl, hAl1, hWt1⟩
        cases blk.term with
        | br nb nargs =>
          have hMap : nargs.map (getSValFE fe') = nargs.map (getSVal senv') :=
            List.map_congr_left fun v _ => (getSValFE_eq hE' v).trans (getSVal_eq senv' v).symm
          dsimp only; rw [hMap]
          cases hEx : MlKemV5SymEngine.extEnvAllExact (nargs.map (getSVal senv')) with
          | false => simp
          | true =>
            simp only [↓reduceIte, strictExtValList_eq]
            exact runLogBrChainTree_eq n nb _ wl1 wt1 al1 hAl1 hWt1
        | _ => trivial

private def evalLogChainSummary (fn : V4Fn) (symMap : SymId → Option ExtVal) (allocaMap : AllocaId → Option ExtVal)
    (n : Nat) (b : BlockId) (sargs0 : List ExtVal) (rd : Nat → MemW → Nat → Option ExtVal)
    (offs16 offs8 : List Nat) (wrPred : List Nat → Bool) : Option LogChainSummary :=
  if MlKemV5SymEngine.extEnvAllExact sargs0 then
    match runLogBrChainTree fn symMap allocaMap rd n b sargs0 [] .empty true with
    | none => none
    | some (bEnd, sargsEnd, wlogEnd, wtEnd, alEnd) =>
      let chk16 :=
        if alEnd && offs16.all (fun o => Nat.beq (Nat.land o 7) 0) then offs16.map (lookupWlog16Trie wtEnd)
        else offs16.map (lookupWlog16 wlogEnd)
      let chk8 :=
        if alEnd && offs8.all (fun o => Nat.beq (Nat.land o 7) 0) then offs8.map (lookupWlog8Trie wtEnd)
        else offs8.map (lookupWlog8 wlogEnd)
      some {
        bEnd := bEnd, outArgs := sargsEnd,
        chk16 := chk16, chk8 := chk8,
        wrOk := wrPred (wlogWritten8 wlogEnd)
      }
  else none

private theorem runLogBrChain_of_evalLogChainSummary
    {fn : V4Fn} {symMap : SymId → Option ExtVal} {allocaMap : AllocaId → Option ExtVal}
    {n : Nat} {b bEnd : BlockId} {sargs0 outArgs : List ExtVal} {rd : Nat → MemW → Nat → Option ExtVal}
    {offs16 offs8 : List Nat} {wrPred : List Nat → Bool}
    {chk16 : List (Option (BitVec 128))} {chk8 : List (Option ExtVal)}
    (h : evalLogChainSummary fn symMap allocaMap n b sargs0 rd offs16 offs8 wrPred =
      some ⟨bEnd, outArgs, chk16, chk8, true⟩) :
    ∃ wlogEnd, MlKemV5SymEngine.extEnvAllExact sargs0 = true ∧
      runLogBrChain fn symMap allocaMap rd n b sargs0 [] = some (bEnd, outArgs, wlogEnd) ∧
      offs16.map (lookupWlog16 wlogEnd) = chk16 ∧
      offs8.map (lookupWlog8 wlogEnd) = chk8 ∧
      wrPred (wlogWritten8 wlogEnd) = true := by
  unfold evalLogChainSummary at h
  split at h
  · rename_i hEx
    have hEq := runLogBrChainTree_eq (fn := fn) (symMap := symMap) (allocaMap := allocaMap) (rd := rd)
      n b sargs0 [] .empty true rfl (fun _ => rfl)
    cases hRT : runLogBrChainTree fn symMap allocaMap rd n b sargs0 [] .empty true with
    | none => rw [hRT] at h; cases h
    | some res =>
      rcases res with ⟨be, oe, wlog, wt, al⟩
      rw [hRT] at h hEq
      cases hR : runLogBrChain fn symMap allocaMap rd n b sargs0 [] with
      | none => rw [hR] at hEq; exact False.elim hEq
      | some res2 =>
        rcases res2 with ⟨be2, oe2, wlog2⟩
        rw [hR] at hEq
        rcases hEq with ⟨rfl, rfl, rfl, hAl, hWt⟩
        simp only [Option.some.injEq, LogChainSummary.mk.injEq] at h
        rcases h with ⟨rfl, rfl, h16, h8, hWr⟩
        have h16' : offs16.map (lookupWlog16 wlog) = chk16 := by
          rw [← h16]; split
          · rename_i hC; simp only [Bool.and_eq_true, List.all_eq_true, Nat.beq_eq, kd_land7_eq_mod8] at hC
            exact (List.map_congr_left fun o ho => by rw [hWt hC.1]; exact lookupWlog16Trie_eq o (hC.2 o ho) wlog (hAl ▸ hC.1)).symm
          · rfl
        have h8' : offs8.map (lookupWlog8 wlog) = chk8 := by
          rw [← h8]; split
          · rename_i hC; simp only [Bool.and_eq_true, List.all_eq_true, Nat.beq_eq, kd_land7_eq_mod8] at hC
            exact (List.map_congr_left fun o ho => by rw [hWt hC.1]; exact lookupWlog8Trie_eq o (hC.2 o ho) wlog (hAl ▸ hC.1)).symm
          · rfl
        exact ⟨wlog, hEx, rfl, h16', h8', hWr⟩
  · cases h

private theorem bufReaches_logChain_of_summary
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {bases : Nat → BitVec 64}
    {symMap : SymId → Option ExtVal} {allocaMap : AllocaId → Option ExtVal}
    {n : Nat} {b bEnd : BlockId} {sargs0 outArgs : List ExtVal}
    {rd : Nat → MemW → Nat → Option ExtVal} {offs16 offs8 : List Nat} {wrPred : List Nat → Bool}
    {chk16 : List (Option (BitVec 128))} {chk8 : List (Option ExtVal)}
    {stack0 : List (BitVec 8)} {mTail : BufMem} {rs : RegEnv}
    (hAlign0 : (bases 0).toNat % 16 = 0) (hLen0 : stack0.length = 34800)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hRd0 : ∀ w off ev, rd 0 w off = some ev → off + w.bytes ≤ 34800 ∧ Val.decodeLE w ((stack0.drop off).take w.bytes) = ev.eval bases)
    (hRdTail : ∀ bi w off ev, rd (bi + 1) w off = some ev → False)
    (hSum : evalLogChainSummary mlkemV5KyberDec_l1 symMap allocaMap n b sargs0 rd offs16 offs8 wrPred =
      some ⟨bEnd, outArgs, chk16, chk8, true⟩)
    (hCont : ∀ (wl : List MlKemV5SymEngine.WriteEntry) (stack' : List (BitVec 8)),
      stack' = MlKemV5SymEngine.applyWritesRev bases stack0 wl →
      stack'.length = 34800 →
      MlKemV5SymEngine.wlogValid 34800 wl = true →
      offs16.map (lookupWlog16 wl) = chk16 →
      offs8.map (lookupWlog8 wl) = chk8 →
      wrPred (wlogWritten8 wl) = true →
      (∀ idx < 34800, (∀ o ∈ wlogWritten8 wl, idx < o ∨ o + 8 ≤ idx) → stack'[idx]? = stack0[idx]?) →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        bEnd (outArgs.map (ExtVal.eval bases)) rs (.init (bases 0) .full stack' :: mTail) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      b (sargs0.map (ExtVal.eval bases)) rs (.init (bases 0) .full stack0 :: mTail) arm64BufRawSem := by
  obtain ⟨wl, hEx, hRun, h16, h8, hWr⟩ := runLogBrChain_of_evalLogChainSummary hSum
  refine bufReaches_runLogBrChain (bases := bases) (stack0 := stack0) (mTail := mTail)
    hAlign0 hLen0 hSym hAlloca hRd0 (fun bi w off ev h => False.elim (hRdTail bi w off ev h))
    n hEx rfl hRun fun hVal => ?_
  have hLen' : (MlKemV5SymEngine.applyWritesRev bases stack0 wl).length = 34800 :=
    (MlKemV5SymEngine.applyWritesRev_length bases stack0 wl (by rw [hLen0]; exact hVal)).trans hLen0
  exact hCont wl _ rfl hLen' hVal h16 h8 hWr fun idx _ hOut =>
    MlKemV5SymEngine.applyWritesRev_getElem?_outside bases stack0 wl (by rw [hLen0]; exact hVal)
      (wlogDisjoint_of_written8 wl hOut)

private def evalLogCondBr (symMap : SymId → Option ExtVal) (allocaMap : AllocaId → Option ExtVal)
    (bid : BlockId) (sargs0 : List ExtVal) (rd : Nat → MemW → Nat → Option ExtVal)
    (offs16 offs8 : List Nat) (wrPred : List Nat → Bool) :
    Option (ExtVal × BlockId × List ExtVal × BlockId × List ExtVal ×
            List (Option (BitVec 128)) × List (Option ExtVal) × Bool) :=
  if MlKemV5SymEngine.extEnvAllExact sargs0 then
    match mlkemV5KyberDec_l1.blocks[bid]? with
    | some blk =>
      match stepLogOpsFE symMap allocaMap rd blk.ops (KDChunkEnv.ofArgs sargs0) [] .empty true with
      | some (fe', wl, wt, al) =>
        match blk.term with
        | .condBr cVar tBlk tVars eBlk eVars =>
          let tArgs := tVars.map (getSValFE fe')
          let eArgs := eVars.map (getSValFE fe')
          let cVal := getSValFE fe' cVar
          if MlKemV5SymEngine.extValIsExact cVal &&
             MlKemV5SymEngine.extEnvAllExact tArgs &&
             MlKemV5SymEngine.extEnvAllExact eArgs then
            let chk16 :=
              if al && offs16.all (fun o => Nat.beq (Nat.land o 7) 0) then offs16.map (lookupWlog16Trie wt)
              else offs16.map (lookupWlog16 wl)
            let chk8 :=
              if al && offs8.all (fun o => Nat.beq (Nat.land o 7) 0) then offs8.map (lookupWlog8Trie wt)
              else offs8.map (lookupWlog8 wl)
            some (cVal, tBlk, tArgs, eBlk, eArgs, chk16, chk8, wrPred (wlogWritten8 wl))
          else none
        | _ => none
      | none => none
    | none => none
  else none

private theorem bufReaches_logCondBr
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {bases : Nat → BitVec 64}
    {symMap : SymId → Option ExtVal} {allocaMap : AllocaId → Option ExtVal}
    {bid tBlk eBlk : BlockId} {sargs0 tArgs eArgs : List ExtVal} {cVal : ExtVal}
    {rd : Nat → MemW → Nat → Option ExtVal} {offs16 offs8 : List Nat} {wrPred : List Nat → Bool}
    {chk16 : List (Option (BitVec 128))} {chk8 : List (Option ExtVal)}
    {stack0 : List (BitVec 8)} {mTail : BufMem} {rs : RegEnv} {cond : Bool}
    (hAlign0 : (bases 0).toNat % 16 = 0) (hLen0 : stack0.length = 34800)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hRd0 : ∀ w off ev, rd 0 w off = some ev → off + w.bytes ≤ 34800 ∧ Val.decodeLE w ((stack0.drop off).take w.bytes) = ev.eval bases)
    (hRdTail : ∀ bi w off ev, rd (bi + 1) w off = some ev → False)
    (hEval : evalLogCondBr symMap allocaMap bid sargs0 rd offs16 offs8 wrPred =
      some (cVal, tBlk, tArgs, eBlk, eArgs, chk16, chk8, true))
    (hCond : cVal.eval bases = .bool cond)
    (hCont : ∀ (wl : List MlKemV5SymEngine.WriteEntry) (stack' : List (BitVec 8)),
      stack' = MlKemV5SymEngine.applyWritesRev bases stack0 wl →
      stack'.length = 34800 →
      MlKemV5SymEngine.wlogValid 34800 wl = true →
      offs16.map (lookupWlog16 wl) = chk16 →
      offs8.map (lookupWlog8 wl) = chk8 →
      wrPred (wlogWritten8 wl) = true →
      (∀ idx < 34800, (∀ o ∈ wlogWritten8 wl, idx < o ∨ o + 8 ≤ idx) → stack'[idx]? = stack0[idx]?) →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        (if cond then tBlk else eBlk) ((if cond then tArgs else eArgs).map (ExtVal.eval bases)) rs
        (.init (bases 0) .full stack' :: mTail) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      bid (sargs0.map (ExtVal.eval bases)) rs (.init (bases 0) .full stack0 :: mTail) arm64BufRawSem := by
  unfold evalLogCondBr at hEval
  split at hEval; swap; · cases hEval
  rename_i hEx0
  split at hEval; swap; · cases hEval
  rename_i blk hBlk
  split at hEval; swap; · cases hEval
  rename_i fe' wl wt al hStepFE
  have hEqOps := stepLogOpsFE_eq (symMap := symMap) (allocaMap := allocaMap) (rd := rd) blk.ops
    (wlog := []) (wt := .empty) (al := true) (KDChunkEnv.toList_ofArgs sargs0) rfl (fun _ => rfl)
  rw [hStepFE] at hEqOps
  cases hStepOrig : MlKemV5SymEngine.stepLogOps extCfgAlignAny 34800 (symMapOfBase symMap) (allocaMapOfBase allocaMap) rd blk.ops sargs0.reverse [] with
  | none => rw [hStepOrig] at hEqOps; exact False.elim hEqOps
  | some pOrig =>
  rcases pOrig with ⟨senv', wl2⟩
  rw [hStepOrig] at hEqOps
  rcases hEqOps with ⟨hE', rfl, hAl, hWt⟩
  have hStep : MlKemV5SymEngine.stepLogOpsFast extCfgAlignAny 34800 (symMapOfBase symMap) (allocaMapOfBase allocaMap) rd blk.ops sargs0.reverse [] = some (senv', wl) := by
    rw [MlKemV5SymEngine.stepLogOpsFast_eq]; exact hStepOrig
  split at hEval; swap; · cases hEval
  rename_i cVar tB tVars eB eVars hTerm
  dsimp only at hEval
  have hGetEq : ∀ v, getSValFE fe' v = getSVal senv' v := fun v =>
    (getSValFE_eq hE' v).trans (getSVal_eq senv' v).symm
  have hMapTFE : tVars.map (getSValFE fe') = tVars.map (getSVal senv') := List.map_congr_left fun v _ => hGetEq v
  have hMapEFE : eVars.map (getSValFE fe') = eVars.map (getSVal senv') := List.map_congr_left fun v _ => hGetEq v
  rw [hMapTFE, hMapEFE, hGetEq] at hEval
  split at hEval; swap; · cases hEval
  rename_i hExAll
  simp only [Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true] at hEval hExAll
  rcases hEval with ⟨rfl, rfl, rfl, rfl, rfl, h16Raw, h8Raw, hWr⟩
  have h16 : offs16.map (lookupWlog16 wl) = chk16 := by
    rw [← h16Raw]; split
    · rename_i hC; simp only [List.all_eq_true, Nat.beq_eq, kd_land7_eq_mod8] at hC
      exact (List.map_congr_left fun o ho => by rw [hWt hC.1]; exact lookupWlog16Trie_eq o (hC.2 o ho) wl (hAl ▸ hC.1)).symm
    · rfl
  have h8 : offs8.map (lookupWlog8 wl) = chk8 := by
    rw [← h8Raw]; split
    · rename_i hC; simp only [List.all_eq_true, Nat.beq_eq, kd_land7_eq_mod8] at hC
      exact (List.map_congr_left fun o ho => by rw [hWt hC.1]; exact lookupWlog8Trie_eq o (hC.2 o ho) wl (hAl ▸ hC.1)).symm
    · rfl
  rcases hExAll with ⟨⟨hExC, hExT⟩, hExE⟩
  refine BufReaches.step_blk_eq hBlk (promoteBlock_ops_empty Mem2RegPlan.empty bid blk rfl rfl) ?_
  rw [hTerm, ← List.map_reverse, show blk.ops.map PromotedOp.orig = blk.ops.map PromotedOp.orig ++ [] by simp]
  have hExRev : MlKemV5SymEngine.extEnvAllExact sargs0.reverse = true := by
    have hA : ∀ xs : List ExtVal, MlKemV5SymEngine.extEnvAllExact xs = xs.all MlKemV5SymEngine.extValIsExact := by
      intro xs; induction xs with | nil => rfl | cons x r ih => simp [MlKemV5SymEngine.extEnvAllExact, ih]
    rw [hA, List.all_reverse, ← hA]; exact hEx0
  refine MlKemV5SymEngine.bufFuncMReaches_of_stepLogOpsFast (bases := bases) (stack0 := stack0) (mTail := mTail)
    (fun _ => hAlign0) hLen0 (by omega)
    (symMapOfBase_eval_sound hSym) (allocaMapOfBase_eval_sound hAlloca)
    hRd0 (fun bi w off ev h => False.elim (hRdTail bi w off ev h)) hExRev rfl hStep ?_
  intro hVal
  simp only [evalPromotedOps, evalPromotedTerm]
  have hC : envGet (senv'.map (ExtVal.eval bases)) cVar = .bool cond := by
    rw [← hCond]
    have hM := extEnvGet_matches (bases := bases) (extEnvMatches_map_eval_any bases senv') cVar
    rw [getSVal_eq] at hExC ⊢
    exact ExtVal.eq_eval_of_matches hExC hM
  rw [hC]
  have hMapT : tVars.map (getSVal senv') = tVars.map (extEnvGet senv') := List.map_congr_left fun v _ => getSVal_eq senv' v
  have hMapE : eVars.map (getSVal senv') = eVars.map (extEnvGet senv') := List.map_congr_left fun v _ => getSVal_eq senv' v
  have hLen' : (MlKemV5SymEngine.applyWritesRev bases stack0 wl).length = 34800 :=
    (MlKemV5SymEngine.applyWritesRev_length bases stack0 wl (by rw [hLen0]; exact hVal)).trans hLen0
  have hPres : ∀ idx < 34800, (∀ o ∈ wlogWritten8 wl, idx < o ∨ o + 8 ≤ idx) →
      (MlKemV5SymEngine.applyWritesRev bases stack0 wl)[idx]? = stack0[idx]? := fun idx _ hOut =>
    MlKemV5SymEngine.applyWritesRev_getElem?_outside bases stack0 wl (by rw [hLen0]; exact hVal)
      (wlogDisjoint_of_written8 wl hOut)
  cases cond <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · refine BufFuncMReaches.ret ?_
    rw [hMapE] at hExE
    rw [envGetList_map_eval_of_exact bases senv' eVars hExE, ← hMapE]
    exact hCont wl _ rfl hLen' hVal h16 h8 hWr hPres
  · refine BufFuncMReaches.ret ?_
    rw [hMapT] at hExT
    rw [envGetList_map_eval_of_exact bases senv' tVars hExT, ← hMapT]
    exact hCont wl _ rfl hLen' hVal h16 h8 hWr hPres

private theorem wlogToTrie_append (a b : List MlKemV5SymEngine.WriteEntry) :
    wlogToTrie (a ++ b) = a.foldr wlogTrieInsert (wlogToTrie b) := by
  induction a with | nil => rfl | cons e r ih => simp [wlogToTrie, ih]

private theorem wlogAllAligned8_append (a b : List MlKemV5SymEngine.WriteEntry) :
    wlogAllAligned8 (a ++ b) = (wlogAllAligned8 a && wlogAllAligned8 b) := by
  induction a with | nil => simp [wlogAllAligned8] | cons e r ih => simp [wlogAllAligned8, ih, Bool.and_assoc]

private def evalLogTwoDisjoint (symMap : SymId → Option ExtVal) (allocaMap : AllocaId → Option ExtVal)
    (b1 b2 : BlockId) (sargs0 : List ExtVal) (rd1 rd2 : Nat → MemW → Nat → Option ExtVal)
    (offs16 offs8 : List Nat) (wrP1 wrP2 : List Nat → Bool) :
    Option (BlockId × List ExtVal × List (Option (BitVec 128)) × List (Option ExtVal) × Bool) :=
  if MlKemV5SymEngine.extEnvAllExact sargs0 then
    match runLogBrChainTree mlkemV5KyberDec_l1 symMap allocaMap rd1 1 b1 sargs0 [] .empty true with
    | some (bm, a2, wl1, wt1, al1) =>
      if bm == b2 then
        match runLogBrChainTree mlkemV5KyberDec_l1 symMap allocaMap rd2 1 b2 a2 [] .empty true with
        | some (bEnd, aEnd, wl2, _, al2) =>
          let wlAll := wl2 ++ wl1
          let alAll := al2 && al1
          let wtAll := if alAll then wl2.foldr wlogTrieInsert wt1 else .empty
          let chk16 :=
            if alAll && offs16.all (fun o => Nat.beq (Nat.land o 7) 0) then offs16.map (lookupWlog16Trie wtAll)
            else offs16.map (lookupWlog16 wlAll)
          let chk8 :=
            if alAll && offs8.all (fun o => Nat.beq (Nat.land o 7) 0) then offs8.map (lookupWlog8Trie wtAll)
            else offs8.map (lookupWlog8 wlAll)
          some (bEnd, aEnd, chk16, chk8, wrP1 (wlogWritten8 wl1) && wrP2 (wlogWritten8 wl2))
        | none => none
      else none
    | none => none
  else none

private theorem bufReaches_logTwoDisjoint
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {bases : Nat → BitVec 64}
    {symMap : SymId → Option ExtVal} {allocaMap : AllocaId → Option ExtVal}
    {b1 b2 bEnd : BlockId} {sargs0 outArgs : List ExtVal}
    {rd1 rd2 : Nat → MemW → Nat → Option ExtVal} {offs16 offs8 : List Nat}
    {wrP1 wrP2 : List Nat → Bool}
    {chk16 : List (Option (BitVec 128))} {chk8 : List (Option ExtVal)}
    {stack0 : List (BitVec 8)} {mTail : BufMem} {rs : RegEnv}
    (hAlign0 : (bases 0).toNat % 16 = 0) (hLen0 : stack0.length = 34800)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hRd1 : ∀ w off ev, rd1 0 w off = some ev → off + w.bytes ≤ 34800 ∧ Val.decodeLE w ((stack0.drop off).take w.bytes) = ev.eval bases)
    (hRd1T : ∀ bi w off ev, rd1 (bi + 1) w off = some ev → False)
    (hRd2 : ∀ w off ev, rd2 0 w off = some ev → off + w.bytes ≤ 34800 ∧ Val.decodeLE w ((stack0.drop off).take w.bytes) = ev.eval bases)
    (hRd2T : ∀ bi w off ev, rd2 (bi + 1) w off = some ev → False)
    (hRd2Disj : ∀ wl1, wrP1 (wlogWritten8 wl1) = true →
      ∀ w off ev, rd2 0 w off = some ev → ∀ o ∈ wlogWritten8 wl1, ∀ k < w.bytes, off + k < o ∨ o + 8 ≤ off + k)
    (hEval : evalLogTwoDisjoint symMap allocaMap b1 b2 sargs0 rd1 rd2 offs16 offs8 wrP1 wrP2 =
      some (bEnd, outArgs, chk16, chk8, true))
    (hCont : ∀ wl1 wl2,
      MlKemV5SymEngine.wlogValid 34800 (wl2 ++ wl1) = true →
      offs16.map (lookupWlog16 (wl2 ++ wl1)) = chk16 →
      offs8.map (lookupWlog8 (wl2 ++ wl1)) = chk8 →
      wrP1 (wlogWritten8 wl1) = true → wrP2 (wlogWritten8 wl2) = true →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        bEnd (outArgs.map (ExtVal.eval bases)) rs
        (.init (bases 0) .full (MlKemV5SymEngine.applyWritesRev bases stack0 (wl2 ++ wl1)) :: mTail) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      b1 (sargs0.map (ExtVal.eval bases)) rs (.init (bases 0) .full stack0 :: mTail) arm64BufRawSem := by
  unfold evalLogTwoDisjoint at hEval
  split at hEval; swap; · cases hEval
  rename_i hEx0
  split at hEval; swap; · cases hEval
  rename_i bm a2 wl1 wt1 al1 hR1T
  have hEq1 := runLogBrChainTree_eq (fn := mlkemV5KyberDec_l1) (symMap := symMap) (allocaMap := allocaMap) (rd := rd1)
    1 b1 sargs0 [] .empty true rfl (fun _ => rfl)
  rw [hR1T] at hEq1
  cases hR1 : runLogBrChain mlkemV5KyberDec_l1 symMap allocaMap rd1 1 b1 sargs0 [] with
  | none => rw [hR1] at hEq1; exact False.elim hEq1
  | some p1 =>
  rcases p1 with ⟨bm', a2', wl1'⟩
  rw [hR1] at hEq1
  rcases hEq1 with ⟨rfl, rfl, rfl, hAl1, hWt1⟩
  split at hEval; swap; · cases hEval
  rename_i hBm
  have hBmEq : bm = b2 := beq_iff_eq.mp hBm
  subst hBmEq
  split at hEval; swap; · cases hEval
  rename_i bE aE wl2 wt2 al2 hR2T
  have hEq2 := runLogBrChainTree_eq (fn := mlkemV5KyberDec_l1) (symMap := symMap) (allocaMap := allocaMap) (rd := rd2)
    1 bm a2 [] .empty true rfl (fun _ => rfl)
  rw [hR2T] at hEq2
  cases hR2 : runLogBrChain mlkemV5KyberDec_l1 symMap allocaMap rd2 1 bm a2 [] with
  | none => rw [hR2] at hEq2; exact False.elim hEq2
  | some p2 =>
  rcases p2 with ⟨bE', aE', wl2'⟩
  rw [hR2] at hEq2
  rcases hEq2 with ⟨rfl, rfl, rfl, hAl2, _⟩
  simp only [Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true] at hEval
  rcases hEval with ⟨rfl, rfl, h16Raw, h8Raw, hWr1, hWr2⟩
  have h16 : offs16.map (lookupWlog16 (wl2 ++ wl1)) = chk16 := by
    rw [← h16Raw]; split
    · rename_i hC; simp only [List.all_eq_true, Nat.beq_eq, kd_land7_eq_mod8] at hC
      rcases hC with ⟨⟨hAl2T, hAl1T⟩, hOffs⟩
      have hAlAllT : wlogAllAligned8 (wl2 ++ wl1) = true := by rw [wlogAllAligned8_append, ← hAl2, ← hAl1, hAl2T, hAl1T]; rfl
      simp only [hAl2T, hAl1T, and_self, ↓reduceIte, hWt1 hAl1T, ← wlogToTrie_append]
      exact (List.map_congr_left fun o ho => lookupWlog16Trie_eq o (hOffs o ho) (wl2 ++ wl1) hAlAllT).symm
    · rfl
  have h8 : offs8.map (lookupWlog8 (wl2 ++ wl1)) = chk8 := by
    rw [← h8Raw]; split
    · rename_i hC; simp only [List.all_eq_true, Nat.beq_eq, kd_land7_eq_mod8] at hC
      rcases hC with ⟨⟨hAl2T, hAl1T⟩, hOffs⟩
      have hAlAllT : wlogAllAligned8 (wl2 ++ wl1) = true := by rw [wlogAllAligned8_append, ← hAl2, ← hAl1, hAl2T, hAl1T]; rfl
      simp only [hAl2T, hAl1T, and_self, ↓reduceIte, hWt1 hAl1T, ← wlogToTrie_append]
      exact (List.map_congr_left fun o ho => lookupWlog8Trie_eq o (hOffs o ho) (wl2 ++ wl1) hAlAllT).symm
    · rfl
  have hEx2 : MlKemV5SymEngine.extEnvAllExact a2 = true := by
    unfold runLogBrChain at hR1
    split at hR1; · cases hR1
    split at hR1; · cases hR1
    split at hR1
    · dsimp only at hR1
      split at hR1
      · rw [strictExtValList_eq] at hR1; simp only [runLogBrChain, Option.some.injEq, Prod.mk.injEq] at hR1
        rcases hR1 with ⟨_, rfl, _⟩; assumption
      · cases hR1
    · cases hR1
  refine bufReaches_runLogBrChain (bases := bases) (stack0 := stack0) (mTail := mTail)
    hAlign0 hLen0 hSym hAlloca hRd1 (fun bi w off ev h => False.elim (hRd1T bi w off ev h)) 1 hEx0 rfl hR1 ?_
  intro hVal1
  let st1 := MlKemV5SymEngine.applyWritesRev bases stack0 wl1
  have hLen1 : st1.length = 34800 :=
    (MlKemV5SymEngine.applyWritesRev_length bases stack0 wl1 (by rw [hLen0]; exact hVal1)).trans hLen0
  have hRd2' : ∀ w off ev, rd2 0 w off = some ev →
      off + w.bytes ≤ 34800 ∧ Val.decodeLE w ((st1.drop off).take w.bytes) = ev.eval bases := by
    intro w off ev h
    obtain ⟨hFit, hDec⟩ := hRd2 w off ev h
    refine ⟨hFit, ?_⟩
    have hSl : (st1.drop off).take w.bytes = (stack0.drop off).take w.bytes :=
      slice_eq_of_getElem?_eq' fun k hk =>
        MlKemV5SymEngine.applyWritesRev_getElem?_outside bases stack0 wl1 (by rw [hLen0]; exact hVal1)
          (wlogDisjoint_of_written8 wl1 fun o ho => hRd2Disj wl1 hWr1 w off ev h o ho k hk)
    rw [hSl]; exact hDec
  refine bufReaches_runLogBrChain (bases := bases) (stack0 := st1) (mTail := mTail)
    hAlign0 hLen1 hSym hAlloca hRd2' (fun bi w off ev h => False.elim (hRd2T bi w off ev h)) 1 hEx2 rfl hR2 ?_
  intro hVal2
  rw [show MlKemV5SymEngine.applyWritesRev bases st1 wl2 =
        MlKemV5SymEngine.applyWritesRev bases stack0 (wl2 ++ wl1) by simp only [st1, applyWritesRev_append]]
  exact hCont wl1 wl2 (by simp [wlogValid_append, hVal2, hVal1]) h16 h8 hWr1 hWr2

private theorem extEnvAllExact_reverse {xs : List ExtVal}
    (h : MlKemV5SymEngine.extEnvAllExact xs = true) :
    MlKemV5SymEngine.extEnvAllExact xs.reverse = true := by
  have hAll : ∀ ys : List ExtVal, MlKemV5SymEngine.extEnvAllExact ys = ys.all MlKemV5SymEngine.extValIsExact := by
    intro ys; induction ys with | nil => rfl | cons y rest ih => simp [MlKemV5SymEngine.extEnvAllExact, ih]
  rw [hAll, List.all_reverse, ← hAll]; exact h

private theorem envGetList_getSVal_eq (bases : Nat → BitVec 64) (senv : List ExtVal) (vs : List VarId)
    (hEx : MlKemV5SymEngine.extEnvAllExact (vs.map (getSVal senv)) = true) :
    envGetList (senv.map (ExtVal.eval bases)) vs = (vs.map (getSVal senv)).map (ExtVal.eval bases) := by
  have hEq : vs.map (getSVal senv) = vs.map (extEnvGet senv) := List.map_congr_left fun v _ => getSVal_eq senv v
  rw [hEq] at hEx ⊢; exact envGetList_map_eval_of_exact bases senv vs hEx

private theorem arm64WpFuncM_of_stepLogOpsLoc
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp} {F : SepProp}
    {bases : Nat → BitVec 64} {symMap : SymId → Option ExtVal} {allocaMap : AllocaId → Option ExtVal}
    {rd : Nat → MemW → Nat → Option ExtVal} {stack0 : List (BitVec 8)} {mTail : BufMem}
    {ops : List Op} {rest : List PromotedOp} {senv senv' : List ExtVal}
    {wl : List MlKemV5SymEngine.WriteEntry} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    (hAlign0 : (bases 0).toNat % 16 = 0) (hLen0 : stack0.length = 34800)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hRd0 : ∀ w off ev, rd 0 w off = some ev → off + w.bytes ≤ 34800 ∧ Val.decodeLE w ((stack0.drop off).take w.bytes) = ev.eval bases)
    (hRdTail : ∀ bi w off ev, rd (bi + 1) w off = some ev → ∃ c, mTail[bi]? = some c ∧ c.read (bases (bi + 1) + BitVec.ofNat 64 off) w = some (ev.eval bases))
    (hEx : MlKemV5SymEngine.extEnvAllExact senv = true)
    (hStep : stepLogOpsLoc symMap allocaMap rd ops senv [] = some (senv', wl))
    (hCont : ∀ stack' : List (BitVec 8),
      stack' = MlKemV5SymEngine.applyWritesRev bases stack0 wl →
      stack'.length = 34800 →
      MlKemV5SymEngine.wlogValid 34800 wl = true →
      (∀ idx < 34800, (∀ o ∈ wlogWritten8 wl, idx < o ∨ o + 8 ≤ idx) → stack'[idx]? = stack0[idx]?) →
      (ptsTo (bases 0) .full stack' ∗ interpBufMem arm64V4Arch.logic mTail ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (senv'.map (ExtVal.eval bases)) regs k)) :
    (ptsTo (bases 0) .full stack0 ∗ interpBufMem arm64V4Arch.logic mTail ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest) (senv.map (ExtVal.eval bases)) regs k) := by
  rw [stepLogOpsLoc_eq] at hStep
  refine MlKemV5SymEngine.arm64WpFuncM_of_stepLogOpsFast (bases := bases) (stack0 := stack0) (mTail := mTail)
    (fun _ => hAlign0) hLen0 (by omega)
    (symMapOfBase_eval_sound hSym) (allocaMapOfBase_eval_sound hAlloca)
    hRd0 hRdTail hEx hStep fun hVal =>
    hCont _ rfl ((MlKemV5SymEngine.applyWritesRev_length bases stack0 wl (by rw [hLen0]; exact hVal)).trans hLen0) hVal
      fun idx _ hOut => MlKemV5SymEngine.applyWritesRev_getElem?_outside bases stack0 wl (by rw [hLen0]; exact hVal)
        (wlogDisjoint_of_written8 wl hOut)

private theorem arm64WpFuncM_of_stepLogOpsLoc_nil
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp} {F : SepProp}
    {bases : Nat → BitVec 64} {symMap : SymId → Option ExtVal} {allocaMap : AllocaId → Option ExtVal}
    {rd : Nat → MemW → Nat → Option ExtVal} {stack0 : List (BitVec 8)}
    {ops : List Op} {rest : List PromotedOp} {senv senv' : List ExtVal}
    {wl : List MlKemV5SymEngine.WriteEntry} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    (hAlign0 : (bases 0).toNat % 16 = 0) (hLen0 : stack0.length = 34800)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hRd0 : ∀ w off ev, rd 0 w off = some ev → off + w.bytes ≤ 34800 ∧ Val.decodeLE w ((stack0.drop off).take w.bytes) = ev.eval bases)
    (hRdTail : ∀ bi w off ev, rd (bi + 1) w off = some ev → False)
    (hEx : MlKemV5SymEngine.extEnvAllExact senv = true)
    (hStep : stepLogOpsLoc symMap allocaMap rd ops senv [] = some (senv', wl))
    (hCont : ∀ stack' : List (BitVec 8),
      stack' = MlKemV5SymEngine.applyWritesRev bases stack0 wl →
      stack'.length = 34800 →
      MlKemV5SymEngine.wlogValid 34800 wl = true →
      (∀ idx < 34800, (∀ o ∈ wlogWritten8 wl, idx < o ∨ o + 8 ≤ idx) → stack'[idx]? = stack0[idx]?) →
      (ptsTo (bases 0) .full stack' ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (senv'.map (ExtVal.eval bases)) regs k)) :
    (ptsTo (bases 0) .full stack0 ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest) (senv.map (ExtVal.eval bases)) regs k) := by
  have hEmp : ∀ st : List (BitVec 8), (ptsTo (bases 0) .full st ∗ F) =
      (ptsTo (bases 0) .full st ∗ interpBufMem arm64V4Arch.logic [] ∗ F) := fun st => by
    simp only [interpBufMem_arm64_nil]; sep_perm
  rw [hEmp stack0]
  refine arm64WpFuncM_of_stepLogOpsLoc (mTail := []) hAlign0 hLen0 hSym hAlloca hRd0
    (fun bi w off ev h => False.elim (hRdTail bi w off ev h)) hEx hStep fun st' hEq hLen' hVal hPres => ?_
  rw [← hEmp st']; exact hCont st' hEq hLen' hVal hPres

private def evalLogSplitCall (symMap : SymId → Option ExtVal) (allocaMap : AllocaId → Option ExtVal)
    (preOps postOps : List Op) (sargs0 : List ExtVal)
    (rdPre rdPost : Nat → MemW → Nat → Option ExtVal)
    (callVars : List VarId) (callRet : ExtVal) (outVars : List VarId)
    (preOffs16 preOffs8 postOffs16 postOffs8 : List Nat)
    (preWrPred postWrPred : List Nat → Bool) :
    Option (List ExtVal × List (Option (BitVec 128)) × List (Option ExtVal) × Bool ×
            List ExtVal × List (Option (BitVec 128)) × List (Option ExtVal) × Bool) :=
  if MlKemV5SymEngine.extEnvAllExact sargs0 && MlKemV5SymEngine.extValIsExact callRet then
    match stepLogOpsLoc symMap allocaMap rdPre preOps sargs0.reverse [] with
    | some (senv1, wl1) =>
      let cArgs := callVars.map (getSVal senv1)
      if MlKemV5SymEngine.extEnvAllExact senv1 && MlKemV5SymEngine.extEnvAllExact cArgs then
        match stepLogOpsLoc symMap allocaMap rdPost postOps (callRet :: senv1) [] with
        | some (senv2, wl2) =>
          let oArgs := outVars.map (getSVal senv2)
          if MlKemV5SymEngine.extEnvAllExact oArgs then
            some (cArgs, preOffs16.map (lookupWlog16 wl1), preOffs8.map (lookupWlog8 wl1), preWrPred (wlogWritten8 wl1),
                  oArgs, postOffs16.map (lookupWlog16 wl2), postOffs8.map (lookupWlog8 wl2), postWrPred (wlogWritten8 wl2))
          else none
        | none => none
      else none
    | none => none
  else none

private theorem evalLogSplitCall_elim
    {symMap : SymId → Option ExtVal} {allocaMap : AllocaId → Option ExtVal}
    {preOps postOps : List Op} {sargs0 : List ExtVal}
    {rdPre rdPost : Nat → MemW → Nat → Option ExtVal}
    {callVars : List VarId} {callRet : ExtVal} {outVars : List VarId}
    {preOffs16 preOffs8 postOffs16 postOffs8 : List Nat}
    {preWrPred postWrPred : List Nat → Bool}
    {cArgs oArgs : List ExtVal} {preChk16 postChk16 : List (Option (BitVec 128))}
    {preChk8 postChk8 : List (Option ExtVal)} {preWrOk postWrOk : Bool}
    (h : evalLogSplitCall symMap allocaMap preOps postOps sargs0 rdPre rdPost callVars callRet outVars
           preOffs16 preOffs8 postOffs16 postOffs8 preWrPred postWrPred =
         some (cArgs, preChk16, preChk8, preWrOk, oArgs, postChk16, postChk8, postWrOk)) :
    ∃ senv1 wl1 senv2 wl2,
      MlKemV5SymEngine.extEnvAllExact sargs0 = true ∧
      MlKemV5SymEngine.extValIsExact callRet = true ∧
      stepLogOpsLoc symMap allocaMap rdPre preOps sargs0.reverse [] = some (senv1, wl1) ∧
      MlKemV5SymEngine.extEnvAllExact senv1 = true ∧
      callVars.map (getSVal senv1) = cArgs ∧
      MlKemV5SymEngine.extEnvAllExact cArgs = true ∧
      preOffs16.map (lookupWlog16 wl1) = preChk16 ∧
      preOffs8.map (lookupWlog8 wl1) = preChk8 ∧
      preWrPred (wlogWritten8 wl1) = preWrOk ∧
      stepLogOpsLoc symMap allocaMap rdPost postOps (callRet :: senv1) [] = some (senv2, wl2) ∧
      outVars.map (getSVal senv2) = oArgs ∧
      MlKemV5SymEngine.extEnvAllExact oArgs = true ∧
      postOffs16.map (lookupWlog16 wl2) = postChk16 ∧
      postOffs8.map (lookupWlog8 wl2) = postChk8 ∧
      postWrPred (wlogWritten8 wl2) = postWrOk := by
  unfold evalLogSplitCall at h
  split at h; swap; cases h
  rename_i hEx0R; simp only [Bool.and_eq_true] at hEx0R
  cases hS1 : stepLogOpsLoc symMap allocaMap rdPre preOps sargs0.reverse [] with
  | none => rw [hS1] at h; cases h
  | some r1 =>
    rcases r1 with ⟨senv1, wl1⟩; rw [hS1] at h; dsimp only at h
    split at h; swap; cases h
    rename_i hEx1; simp only [Bool.and_eq_true] at hEx1
    cases hS2 : stepLogOpsLoc symMap allocaMap rdPost postOps (callRet :: senv1) [] with
    | none => rw [hS2] at h; cases h
    | some r2 =>
      rcases r2 with ⟨senv2, wl2⟩; rw [hS2] at h; dsimp only at h
      split at h; swap; cases h
      rename_i hEx2
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨hC, hP16, hP8, hPW, hO, hQ16, hQ8, hQW⟩
      exact ⟨senv1, wl1, senv2, wl2, hEx0R.1, hEx0R.2, rfl, hEx1.1, hC, hC ▸ hEx1.2, hP16, hP8, hPW,
        hS2, hO, hO ▸ hEx2, hQ16, hQ8, hQW⟩

private def opNoStore : Op → Bool
  | .store _ _ _ => false
  | _ => true

private theorem stepExtOp_no_store_bufs {ecfg : ExtCfg} {symMap : SymId → Int → Option ExtVal}
    {allocaMap : AllocaId → Int → Option ExtVal} {op : Op} {senv senv' : List ExtVal} {ebs ebs' : List ExtBuf}
    (hNo : opNoStore op = true)
    (h1 : stepExtOp ecfg symMap allocaMap op senv ebs = some (senv', ebs')) : ebs' = ebs := by
  cases op with
  | store _ _ _ => simp [opNoStore] at hNo
  | pure p args =>
    simp only [stepExtOp, Option.map_eq_some_iff, Prod.mk.injEq] at h1
    rcases h1 with ⟨_, _, _, hEq⟩; exact hEq.symm
  | assert c =>
    simp only [stepExtOp] at h1; split at h1 <;> cases h1; rfl
  | isaRaw id args =>
    simp only [stepExtOp] at h1
    split at h1
    · split at h1
      · cases h1; rfl
      · split at h1 <;> try cases h1
        split at h1 <;> cases h1; rfl
    · split at h1 <;> try cases h1
      split at h1 <;> cases h1; rfl
  | load w a =>
    simp only [stepExtOp] at h1
    split at h1 <;> try cases h1
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h1
    rcases h1 with ⟨_, _, _, _, _, hEq⟩; exact hEq.symm
  | _ => simp only [stepExtOp] at h1; cases h1

private theorem stepExtOpsFast_no_stores {ecfg : ExtCfg}
    {symMap : SymId → Int → Option ExtVal} {allocaMap : AllocaId → Int → Option ExtVal} :
    ∀ {ops : List Op} {senv senv' : List ExtVal} {ebs ebs' : List ExtBuf},
      ops.all opNoStore = true →
      stepExtOpsFast ecfg symMap allocaMap ops senv ebs = some (senv', ebs') →
      ebs' = ebs
  | [], _, _, _, _, _, h => by simp only [stepExtOpsFast, Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
  | op :: rest, senv, senv', ebs, ebs', hAll, hStep => by
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    simp only [stepExtOpsFast] at hStep
    cases h1 : stepExtOp ecfg symMap allocaMap op senv ebs with
    | none => rw [h1] at hStep; cases hStep
    | some res =>
      rcases res with ⟨s1, b1⟩
      rw [h1] at hStep
      have hEq1 := stepExtOp_no_store_bufs hAll.1 h1
      subst hEq1
      cases op <;> simp only [MlKemV5SymEngine.strictExtHead_eq, MlKemV5SymEngine.strictExtBufs_eq] at hStep
      all_goals exact stepExtOpsFast_no_stores hAll.2 hStep

private def kyberDecSampleWrittenBool (idx : Nat) : Bool :=
  (176 ≤ idx && idx < 264) ||
  (272 ≤ idx && idx < 384) ||
  (416 ≤ idx && idx < 2560) ||
  (4288 ≤ idx && idx < 6464) ||
  (14560 ≤ idx && idx < 22752) ||
  (24288 ≤ idx && idx < 24800) ||
  (26448 ≤ idx && idx < 26480) ||
  (28496 ≤ idx && idx < 32592)

private theorem kyberDecSampleWritten_of_bool {idx : Nat}
    (h : kyberDecSampleWrittenBool idx = true) : kyberDecSampleWritten idx := by
  unfold kyberDecSampleWrittenBool at h; unfold kyberDecSampleWritten
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; omega

private def written8AllIn (w : List Nat) (p : Nat → Bool) : Bool :=
  w.all fun off => (List.range 8).all fun k => p (off + k)

private theorem written8AllIn_sound {w : List Nat} {p : Nat → Bool}
    (h : written8AllIn w p = true) {idx : Nat} (hOut : p idx = false) :
    ∀ off ∈ w, idx < off ∨ off + 8 ≤ idx := by
  unfold written8AllIn at h; rw [List.all_eq_true] at h
  intro off hMem; have hR := List.all_eq_true.mp (h off hMem)
  by_contra hIn; have hP := hR (idx - off) (List.mem_range.mpr (by omega))
  rw [show off + (idx - off) = idx by omega, hOut] at hP; cases hP

private theorem arm64WpFuncM_call_memset_stack {α : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {stack : List (BitVec 8)} {off n : Nat} {argVars : List VarId}
    {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α} {F : SepProp}
    (hMemset : ∀ dstBs : List (BitVec 8), envCtx.calls 0 1 (kyberDecSampleMemsetFullV4Spec 1 dstBs))
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hLen : stack.length = 34800)
    (hFit : off + n ≤ 34800)
    (hArgs : envGetList env argVars =
      [.int .w64 (ab 0 + BitVec.ofNat 64 off), .int .w64 0#64, .int .w64 (BitVec.ofNat 64 n)])
    (hCont : (ptsTo (ab 0) .full (updateBytes stack off (List.replicate n 0#8)) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest
          (.int .w64 (ab 0 + BitVec.ofNat 64 off) :: env) regs k)) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (.orig (.call 0 1 argVars) :: rest) env regs k) := by
  simp only [evalPromotedOps, hArgs]
  refine MlKemV5SymEngine.arm64WpFuncM_call_memset_stack (hMemset _) (by omega) (by omega) (by omega) ?_
  simpa [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] using hCont

private theorem arm64WpFuncM_call_memcpy_stack {α : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {stack : List (BitVec 8)} {dstOff srcOff n : Nat} {argVars : List VarId}
    {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α} {F : SepProp}
    (hMemcpy : ∀ dstBs srcBs : List (BitVec 8), envCtx.calls 2 1 (memcpyFullV4Spec 1 .full dstBs srcBs))
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hLen : stack.length = 34800)
    (hDstFit : dstOff + n ≤ 34800)
    (hSrcFit : srcOff + n ≤ 34800)
    (hDisj : dstOff + n ≤ srcOff ∨ srcOff + n ≤ dstOff)
    (hArgs : envGetList env argVars =
      [.int .w64 (ab 0 + BitVec.ofNat 64 dstOff),
       .int .w64 (ab 0 + BitVec.ofNat 64 srcOff),
       .int .w64 (BitVec.ofNat 64 n)])
    (hCont : (ptsTo (ab 0) .full (updateBytes stack dstOff ((stack.drop srcOff).take n)) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest
          (.int .w64 (ab 0 + BitVec.ofNat 64 dstOff) :: env) regs k)) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (.orig (.call 2 1 argVars) :: rest) env regs k) := by
  let dstBs := (stack.drop dstOff).take n
  let srcBs := (stack.drop srcOff).take n
  have hDstLen : dstBs.length = n := by simp [dstBs, hLen]; omega
  have hSrcLen : srcBs.length = n := by simp [srcBs, hLen]; omega
  have hN64 : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hDst64 : (ab 0 + BitVec.ofNat 64 dstOff).toNat + n ≤ 2 ^ 64 := bv64_add_toNat_le hAb hDstFit
  have hSrc64 : (ab 0 + BitVec.ofNat 64 srcOff).toNat + n ≤ 2 ^ 64 := bv64_add_toNat_le hAb hSrcFit
  obtain ⟨restP, hSplit, hMerge⟩ := ptsTo_split_two_disjoint (base := ab 0) (dq := .full) (bs := stack)
    (o1 := dstOff) (l1 := n) (o2 := srcOff) (l2 := n) (by omega) (by omega) hDisj (by omega)
  simp only [evalPromotedOps, hArgs]
  refine arm64WpFuncM_call (memcpyFullV4Spec 1 .full dstBs srcBs) (hMemcpy dstBs srcBs) (F := restP ∗ F) ?_ ?_
  · simp only [memcpyFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.as64, hN64]
    have hPure : dstBs.length = n ∧ srcBs.length = n ∧ (ab 0 + BitVec.ofNat 64 dstOff).toNat + n ≤ 2 ^ 64 ∧ (ab 0 + BitVec.ofNat 64 srcOff).toNat + n ≤ 2 ^ 64 := ⟨hDstLen, hSrcLen, hDst64, hSrc64⟩
    rw [hSplit, propext (iff_true_intro hPure), AtomSep.pure_true]
    rw [show (ptsTo (ab 0 + BitVec.ofNat 64 dstOff) .full dstBs ∗ ptsTo (ab 0 + BitVec.ofNat 64 srcOff) .full srcBs ∗ restP) ∗ F =
        (emp ∗ ptsTo (ab 0 + BitVec.ofNat 64 dstOff) .full dstBs ∗ ptsTo (ab 0 + BitVec.ofNat 64 srcOff) .full srcBs) ∗ (restP ∗ F) by sep_perm]
    exact AtomSep.Entails.refl _
  · intro rets
    simp only [memcpyFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
    rw [show (restP ∗ F) ∗ (ptsTo (ab 0 + BitVec.ofNat 64 dstOff) .full srcBs ∗ ptsTo (ab 0 + BitVec.ofNat 64 srcOff) .full srcBs ∗
          ⌜rets = [.int .w64 (ab 0 + BitVec.ofNat 64 dstOff)]⌝) =
        ⌜rets = [.int .w64 (ab 0 + BitVec.ofNat 64 dstOff)]⌝ ∗
        ((ptsTo (ab 0 + BitVec.ofNat 64 dstOff) .full srcBs ∗ ptsTo (ab 0 + BitVec.ofNat 64 srcOff) .full srcBs ∗ restP) ∗ F) by sep_perm]
    refine AtomSep.pure_sepConj_elim_left fun hRets => ?_
    subst hRets
    rw [hMerge srcBs hSrcLen]
    simpa [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] using hCont

/-! ### Section 4b: Unified `R1` (`b128..b127 → b166`) & `R2` (`b187..b186 → b225`) Loop Wrappers -/

private theorem bv64_uge_256_iff (s : Nat) (hs : s ≤ 271) :
    evalCmpPred .uge .w64 (BitVec.ofNat 64 s) 256#64 = decide (256 ≤ s) := by
  simp only [evalCmpPred, BitVec.ule, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : s < 2 ^ 64)]; rfl

private theorem bv64_sub1_eq0_iff (rem : Nat) (h1 : 1 ≤ rem) (h2 : rem ≤ 21) :
    evalCmpPred .eq .w64 (BitVec.ofNat 64 rem - 1#64) 0#64 = decide (rem = 1) := by
  have hSub : BitVec.ofNat 64 rem - 1#64 = BitVec.ofNat 64 (rem - 1) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [hSub]; simp only [evalCmpPred]
  by_cases hEq : rem = 1
  · subst hEq; decide
  · simp only [hEq, decide_false, beq_eq_false_iff_ne]
    intro h0; have := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat] at this; omega

private theorem packHalfwordsLE_length_272 {hws : List (BitVec 16)} (h : hws.length = 272) :
    (packHalfwordsLE hws).length = 544 := by
  rw [packHalfwordsLE_length, h]

private theorem extBuf_matches_unchanged {bases : Nat → BitVec 64} {eb : ExtBuf}
    {bs0 : List (BitVec 8)} {c : BufCell}
    (hM : eb.Matches bases c) (hCb : eb.constBytes = some bs0) (hLen0 : bs0.length = eb.len)
    (hClob : eb.clobbered = []) : c = .init eb.base eb.dq bs0 := by
  rcases hM with ⟨bs, rfl, hLen, _, hConst, _, _⟩
  congr 1
  have hSl := hConst bs0 0 eb.len hCb (by simp [hClob, allDisjoint])
  rw [List.drop_zero, List.drop_zero, ← hLen, List.take_length, hLen, ← hLen0, List.take_length] at hSl
  exact hSl

private theorem extBuf_get_untouched_byte {bases : Nat → BitVec 64} {eb : ExtBuf}
    {base : BitVec 64} {dq : Dfrac} {bs cb : List (BitVec 8)} {idx : Nat}
    (hM : eb.Matches bases (.init base dq bs)) (hCb : eb.constBytes = some cb)
    (hDisj : allDisjoint eb.clobbered idx 1 = true) :
    bs[idx]? = cb[idx]? := by
  have hSl := hM.get_untouched hCb hDisj
  have h0 := congrArg (fun l => l[0]?) hSl
  simpa [List.getElem?_take_of_lt, List.getElem?_drop] using h0

private theorem list_getD_set_eq {α : Type} (xs : List α) (d : α) (i k : Nat) (v : α)
    (hi : i < xs.length) :
    (xs.set i v).getD k d = if k = i then v else xs.getD k d := by
  simp only [List.getD]
  by_cases h : k = i
  · subst h; simp [List.getElem?_set_self hi]
  · simp [h, List.getElem?_set_ne (Ne.symm h)]

private theorem forall₂_append' {α β : Type} {R : α → β → Prop} {l1 l2 : List α} {r1 r2 : List β}
    (h1 : List.Forall₂ R l1 r1) (h2 : List.Forall₂ R l2 r2) : List.Forall₂ R (l1 ++ l2) (r1 ++ r2) := by
  induction h1 with | nil => exact h2 | cons ha _ ih => exact .cons ha ih

private theorem extEnvMatches_range_getD (bases : Nat → BitVec 64) (q : List Val) (n : Nat)
    (hLen : q.length = n) (f : Nat → ExtVal)
    (hf : ∀ i < n, (f i).Matches bases (q.getD i (.int .w64 0#64))) :
    ExtEnvMatches bases ((List.range n).map f) q := by
  have hGo : ∀ k ≤ n, ExtEnvMatches bases ((List.range k).map f) (q.take k) := by
    intro k hk
    induction k with
    | zero => exact .nil
    | succ k' ih =>
      rw [List.range_succ, List.map_append, List.map_singleton,
          List.take_succ_eq_append_getElem (by omega)]
      refine forall₂_append' (ih (by omega)) (.cons ?_ .nil)
      have hG := hf k' (by omega)
      simp only [List.getD, List.getElem?_eq_getElem (by omega : k' < q.length), Option.getD_some] at hG
      exact hG
  have hN := hGo n (Nat.le_refl n)
  rw [show q.take n = q by rw [← hLen, List.take_length]] at hN
  exact hN

private theorem extEnvMatches_eq_map_val {bases : Nat → BitVec 64} {vs out : List Val}
    (hM : ExtEnvMatches bases (vs.map ExtVal.val) out) : out = vs := by
  induction vs generalizing out with
  | nil => cases hM; rfl
  | cons v vs ih => cases hM with | cons h1 h2 => simp only [ExtVal.Matches] at h1; rw [h1, ih h2]

private theorem extEnvMatches_eq_map_eval_exact {bases : Nat → BitVec 64} {senv : List ExtVal} {out : List Val}
    (hEx : ∀ e ∈ senv, e ≠ .any) (hM : ExtEnvMatches bases senv out) :
    out = senv.map (ExtVal.eval bases) := by
  induction hM with
  | nil => rfl
  | cons h1 h2 ih =>
    rename_i e v es vs
    have he : e ≠ .any := hEx e (List.mem_cons_self ..)
    have hEq : v = e.eval bases := by
      cases e with
      | any => exact absurd rfl he
      | val _ => exact h1
      | ptr i off => cases off <;> simpa [ExtVal.eval, ExtVal.Matches] using h1
      | ptrPage _ _ => exact h1
      | ptrPageOff _ _ => exact h1
    rw [List.map_cons, hEq, ih (fun x hx => hEx x (List.mem_cons_of_mem _ hx))]

private structure RejChunkSpec where
  bHdr : BlockId
  bLadEntry : BlockId
  bLadExit : BlockId
  bDec : BlockId
  bLaneEnd : BlockId
  ninv : Nat
  sampIdx : Nat
  hwsIdx : Nat
  curIdx : Nat
  remIdx : Nat
  exitSel : List Nat

private def rejHdrSArgs (spec : RejChunkSpec) (pv : Nat → Val) (sv : BitVec 64) : List ExtVal :=
  (List.range spec.ninv).map fun i =>
    if i == spec.sampIdx then .val (.int .w64 sv) else .val (pv i)

private def rejDecSArgs (spec : RejChunkSpec) (pv : Nat → Val) (curOff : Nat) (rv : BitVec 64) : List ExtVal :=
  (List.range spec.ninv).map fun i =>
    if i == spec.curIdx then .ptr 0 curOff
    else if i == spec.remIdx then .val (.int .w64 rv)
    else .val (pv i)

private def rejExitSArgs (spec : RejChunkSpec) (pv : Nat → Val) : List ExtVal :=
  spec.exitSel.map fun i => .val (pv i)

private theorem rejHdrSArgs_eval (bases : Nat → BitVec 64) (spec : RejChunkSpec)
    (q : List Val) (hqLen : q.length = spec.ninv) (sv : BitVec 64) :
    (rejHdrSArgs spec (fun i => q.getD i (.int .w64 0#64)) sv).map (ExtVal.eval bases) =
      q.set spec.sampIdx (.int .w64 sv) := by
  apply List.ext_getElem?; intro i
  simp only [rejHdrSArgs, List.map_map, List.getElem?_map]
  by_cases hi : i < spec.ninv
  · have hiQ : i < q.length := by omega
    rw [List.getElem?_range hi]; simp only [Option.map_some, Function.comp_def]
    by_cases hS : i = spec.sampIdx
    · subst hS; simp [List.getElem?_set_self hiQ, ExtVal.eval]
    · simp only [beq_eq_false_iff_ne.mpr hS, Bool.false_eq_true, ↓reduceIte, ExtVal.eval,
        List.getElem?_set_ne (Ne.symm hS), List.getD, List.getElem?_eq_getElem hiQ,
        Option.getD_some]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp [hqLen]; omega)]; rfl

private theorem rejDecSArgs_eval (bases : Nat → BitVec 64) (spec : RejChunkSpec)
    (q : List Val) (hqLen : q.length = spec.ninv) (hNeCR : spec.curIdx ≠ spec.remIdx)
    (curOff : Nat) (rv : BitVec 64) :
    (rejDecSArgs spec (fun i => q.getD i (.int .w64 0#64)) curOff rv).map (ExtVal.eval bases) =
      (q.set spec.curIdx (.int .w64 (bases 0 + BitVec.ofNat 64 curOff))).set spec.remIdx (.int .w64 rv) := by
  apply List.ext_getElem?; intro i
  simp only [rejDecSArgs, List.map_map, List.getElem?_map]
  by_cases hi : i < spec.ninv
  · have hiQ : i < q.length := by omega
    rw [List.getElem?_range hi]; simp only [Option.map_some, Function.comp_def]
    by_cases hC : i = spec.curIdx
    · subst hC
      simp only [beq_self_eq_true, ↓reduceIte, ExtVal.eval_ptr,
        List.getElem?_set_ne hNeCR.symm, List.getElem?_set_self hiQ]
    · simp only [beq_eq_false_iff_ne.mpr hC, Bool.false_eq_true, ↓reduceIte]
      by_cases hR : i = spec.remIdx
      · subst hR
        rw [List.getElem?_set_self (by simp [hqLen]; omega)]; simp [ExtVal.eval]
      · simp only [beq_eq_false_iff_ne.mpr hR, Bool.false_eq_true, ↓reduceIte, ExtVal.eval,
          List.getElem?_set_ne (Ne.symm hR), List.getElem?_set_ne (Ne.symm hC),
          List.getD, List.getElem?_eq_getElem hiQ, Option.getD_some]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp [hqLen]; omega)]; rfl

private theorem step_rej_chunks (spec : RejChunkSpec)
    (hLad : checkRejCfg mlkemV5KyberDec_l1 spec.bLadExit spec.ninv spec.curIdx spec.hwsIdx spec.sampIdx spec.bLadEntry = true)
    {blkHdr blkAdd blkDec : V4Block}
    (hBlkHdr : mlkemV5KyberDec_l1.blocks[spec.bHdr]? = some blkHdr)
    (hBlkAdd : mlkemV5KyberDec_l1.blocks[spec.bLadExit]? = some blkAdd)
    (hBlkDec : mlkemV5KyberDec_l1.blocks[spec.bDec]? = some blkDec)
    (hNeCR : spec.curIdx ≠ spec.remIdx)
    (hStepHdr : ∀ (pv : Nat → Val) (sv : BitVec 64) (ab0 rcPtr : BitVec 64) (st : List (BitVec 8)),
      let ebufs : List ExtBuf :=
        [{ base := ab0, len := 34800, constBytes := some st, readConst := false },
         { base := rcPtr, len := 192, dq := .discarded, constBytes := some keccakRcAtom.bytes, readConst := false }]
      stepExtCondBr extCfgAny emptySymMap emptyAllocaMap blkHdr (rejHdrSArgs spec pv sv) ebufs =
        some (.val (.bool (evalCmpPred .uge .w64 sv 256#64)), spec.bDec, rejHdrSArgs spec pv sv,
              spec.bLadEntry, rejHdrSArgs spec pv sv, ebufs))
    (hStepAdd : ∀ (pv : Nat → Val) (sv cnt : BitVec 64) (ab0 rcPtr : BitVec 64) (st : List (BitVec 8)),
      let ebufs : List ExtBuf :=
        [{ base := ab0, len := 34800, constBytes := some st, readConst := false },
         { base := rcPtr, len := 192, dq := .discarded, constBytes := some keccakRcAtom.bytes, readConst := false }]
      stepExtBr extCfgAny emptySymMap emptyAllocaMap blkAdd
        (rejHdrSArgs spec pv sv ++ [.val (.int .w64 cnt)]) ebufs =
        some (spec.bDec, rejHdrSArgs spec pv (cnt + sv), ebufs))
    (hStepDec : ∀ (pv : Nat → Val) (curOff : Nat) (rv : BitVec 64) (ab0 rcPtr : BitVec 64) (st : List (BitVec 8)),
      let ebufs : List ExtBuf :=
        [{ base := ab0, len := 34800, constBytes := some st, readConst := false },
         { base := rcPtr, len := 192, dq := .discarded, constBytes := some keccakRcAtom.bytes, readConst := false }]
      stepExtCondBr extCfgAny emptySymMap emptyAllocaMap blkDec (rejDecSArgs spec pv curOff rv) ebufs =
        some (.val (.bool (evalCmpPred .eq .w64 (rv - 1#64) 0#64)),
              spec.bLaneEnd, rejExitSArgs spec pv,
              spec.bHdr, rejDecSArgs spec pv (curOff + 24) (rv - 1#64), ebufs))
    (hSampLtN : spec.sampIdx < spec.ninv) (hCurLtN : spec.curIdx < spec.ninv)
    (hRemLtN : spec.remIdx < spec.ninv)
    (hSampNeCur : spec.sampIdx ≠ spec.curIdx) (hSampNeRem : spec.sampIdx ≠ spec.remIdx)
    (hHwsNeCur : spec.hwsIdx ≠ spec.curIdx) (hHwsNeRem : spec.hwsIdx ≠ spec.remIdx)
    (hHwsNeSamp : spec.hwsIdx ≠ spec.sampIdx)
    (hExitNoCur : spec.curIdx ∉ spec.exitSel) (hExitNoRem : spec.remIdx ∉ spec.exitSel)
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {rcPtr : BitVec 64}
    {hwsOff : Nat} (hHwsFit : hwsOff + 544 ≤ 34800) :
    ∀ (rem : Nat), 1 ≤ rem → rem ≤ 21 →
      ∀ {q : List Val} {chunkOff sampled : Nat}
      {buf : List (BitVec 8)} {hws : List (BitVec 16)} {stack : List (BitVec 8)},
      q.length = spec.ninv →
      stack.length = 34800 →
      chunkOff + 24 * rem ≤ 34800 →
      (chunkOff + 24 * rem ≤ hwsOff ∨ hwsOff + 544 ≤ chunkOff) →
      (stack.drop chunkOff).take (24 * rem) = buf →
      hws.length = 272 →
      sampled ≤ 271 →
      (stack.drop hwsOff).take 544 = packHalfwordsLE hws →
      q.getD spec.sampIdx (.int .w64 0#64) = .int .w64 (BitVec.ofNat 64 sampled) →
      q.getD spec.hwsIdx (.int .w64 0#64) = .int .w64 (ab 0 + BitVec.ofNat 64 hwsOff) →
      q.getD spec.curIdx (.int .w64 0#64) = .int .w64 (ab 0 + BitVec.ofNat 64 (chunkOff + 11)) →
      q.getD spec.remIdx (.int .w64 0#64) = .int .w64 (BitVec.ofNat 64 rem) →
      (let res := rejChunksFoldPure buf rem sampled hws
       let stack' := updateBytes stack hwsOff (packHalfwordsLE res.2)
       let qExit := spec.exitSel.map fun i => (q.set spec.sampIdx (.int .w64 (BitVec.ofNat 64 res.1))).getD i (.int .w64 0#64)
       BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
         spec.bLaneEnd qExit rs [.init (ab 0) .full stack', .init rcPtr .discarded keccakRcAtom.bytes] arm64BufRawSem) →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        spec.bHdr q rs [.init (ab 0) .full stack, .init rcPtr .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  intro rem
  induction rem with
  | zero => intro h; omega
  | succ k ih =>
    intro hRem1 hRem21 q chunkOff sampled buf hws stack
      hqLen hLen hChunkFit hDisj hBufSl hHwsLen hSampLe hHwsSl hQSamp hQHws hQCur hQRem hExit
    let bases : Nat → BitVec 64 := fun | 0 => ab 0 | 1 => rcPtr | _ => 0#64
    let ebRc : ExtBuf := { base := rcPtr, len := 192, dq := .discarded, constBytes := some keccakRcAtom.bytes, readConst := false }
    let mkEbs := fun (st : List (BitVec 8)) =>
      [{ base := ab 0, len := 34800, constBytes := some st, readConst := false }, ebRc]
    have hBases2 : ∀ st i eb, (mkEbs st)[i]? = some eb → eb.base = bases i := by
      intro st i eb h; match i with | 0 => cases h; rfl | 1 => cases h; rfl | _ + 2 => cases h
    have hBufsM : ∀ st : List (BitVec 8), st.length = 34800 →
        ExtBufsMatch bases (mkEbs st) [.init (ab 0) .full st, .init rcPtr .discarded keccakRcAtom.bytes] := fun st hL =>
      extBufsMatch_cons
        (by simpa [hL] using ExtBuf.Matches.init_slots (bases := bases) (base := ab 0) (dq := .full) (bs := st) (slots := []) (by omega) (fun _ _ _ h => by cases h))
        (extBufsMatch_cons
          (by simpa [keccakRcAtom_bytes_len] using ExtBuf.Matches.init_slots (bases := bases) (base := rcPtr) (dq := .discarded) (bs := keccakRcAtom.bytes) (slots := []) (by rw [keccakRcAtom_bytes_len]; decide) (fun _ _ _ h => by cases h))
          (extBufsMatch_nil bases))
    have hPureMem : ∀ st m', st.length = 34800 → ExtBufsMatch bases (mkEbs st) m' →
        m' = [.init (ab 0) .full st, .init rcPtr .discarded keccakRcAtom.bytes] := by
      intro st m' hL hMM
      obtain ⟨c0, m1, rfl, hC0, hT1⟩ := extBufsMatch_cons_elim hMM
      obtain ⟨c1, m2, rfl, hC1, hT2⟩ := extBufsMatch_cons_elim hT1
      rw [extBufsMatch_nil_elim hT2,
          extBuf_matches_unchanged hC0 rfl hL rfl,
          extBuf_matches_unchanged hC1 rfl keccakRcAtom_bytes_len rfl]
    have hHdrNotAny : ∀ pv sv e, e ∈ rejHdrSArgs spec pv sv → e ≠ .any := by
      intro pv sv e he; simp only [rejHdrSArgs, List.mem_map] at he
      rcases he with ⟨i, _, rfl⟩; split <;> simp
    have hDecNotAny : ∀ pv off rv e, e ∈ rejDecSArgs spec pv off rv → e ≠ .any := by
      intro pv off rv e he; simp only [rejDecSArgs, List.mem_map] at he
      rcases he with ⟨i, _, rfl⟩; split <;> [simp; (split <;> simp)]
    -- Step from bDec with updated (sampled1, hws1)
    have hFromDec : ∀ (sampled1 : Nat) (hws1 : List (BitVec 16)),
        let res1 := rejChunkStepPure sampled hws (buf.take 24)
        sampled1 = res1.1 → hws1 = res1.2 →
        let stack1 := updateBytes stack hwsOff (packHalfwordsLE hws1)
        let q1 := q.set spec.sampIdx (.int .w64 (BitVec.ofNat 64 sampled1))
        BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
          spec.bDec q1 rs [.init (ab 0) .full stack1, .init rcPtr .discarded keccakRcAtom.bytes] arm64BufRawSem := by
      intro sampled1 hws1 res1 hS1Eq hH1Eq stack1 q1
      have hQ1Len : q1.length = spec.ninv := by simp [q1, hqLen]
      have hH1Len : hws1.length = 272 := by rw [hH1Eq]; exact (rejChunkStepPure_hws_length sampled hws _).trans hHwsLen
      have hS1Le : sampled1 ≤ 271 := by rw [hS1Eq]; exact rejChunkStepPure_sampled_le sampled hws _ hSampLe
      have hSt1Len : stack1.length = 34800 :=
        (updateBytes_length' stack _ hwsOff (by rw [packHalfwordsLE_length_272 hH1Len, hLen]; omega)).trans hLen
      let pv1 : Nat → Val := fun i => q1.getD i (.int .w64 0#64)
      have hDecArgs : ExtEnvMatches bases (rejDecSArgs spec pv1 (chunkOff + 11) (BitVec.ofNat 64 (k + 1))) q1 := by
        refine extEnvMatches_range_getD bases q1 spec.ninv hQ1Len _ fun i hi => ?_
        by_cases h1 : i = spec.curIdx
        · subst h1; simp only [beq_self_eq_true, ↓reduceIte, ExtVal.Matches, bases]
          rw [list_getD_set_eq q _ _ _ _ (by omega)]; simp only [hSampNeCur.symm, ↓reduceIte, hQCur]
        · simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : i = spec.remIdx
          · subst h2; simp only [beq_self_eq_true, ↓reduceIte, ExtVal.Matches]
            rw [list_getD_set_eq q _ _ _ _ (by omega)]; simp only [hSampNeRem.symm, ↓reduceIte, hQRem]
          · simp only [beq_eq_false_iff_ne.mpr h2, Bool.false_eq_true, ↓reduceIte, ExtVal.Matches, pv1]
      refine bufReaches_condBr_of_stepExtOpsFast_rel hBlkDec (by intro h; cases h) (hBases2 stack1)
        (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
        (hStepDec pv1 (chunkOff + 11) (BitVec.ofNat 64 (k + 1)) (ab 0) rcPtr stack1)
        (cond := decide (k + 1 = 1))
        (fun v hv => by rw [hv, bv64_sub1_eq0_iff (k + 1) (by omega) hRem21])
        hDecArgs (hBufsM stack1 hSt1Len) fun tArgs eArgs m' hTM hEM hMM => ?_
      rw [hPureMem stack1 m' hSt1Len hMM]
      cases k with
      | zero =>
        simp only [Nat.zero_add, decide_true, ↓reduceIte]
        have hTEq : tArgs = spec.exitSel.map pv1 := by
          have := extEnvMatches_eq_map_val (bases := bases) (vs := spec.exitSel.map pv1) (by simpa [rejExitSArgs, List.map_map] using hTM)
          exact this
        rw [hTEq]
        dsimp only at hExit
        rw [rejChunksFoldPure_succ, rejChunksFoldPure_zero] at hExit
        dsimp only at hExit
        rw [← hS1Eq, ← hH1Eq] at hExit
        exact hExit
      | succ k' =>
        simp only [show ¬(k' + 1 + 1 = 1) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hSub1 : BitVec.ofNat 64 (k' + 1 + 1) - 1#64 = BitVec.ofNat 64 (k' + 1) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
        have hEEq : eArgs = (q1.set spec.curIdx (.int .w64 (ab 0 + BitVec.ofNat 64 (chunkOff + 24 + 11)))).set spec.remIdx (.int .w64 (BitVec.ofNat 64 (k' + 1))) := by
          have h1 := extEnvMatches_eq_map_eval_exact (hDecNotAny pv1 _ _) hEM
          rw [h1, rejDecSArgs_eval bases spec q1 hQ1Len hNeCR, hSub1,
              show chunkOff + 11 + 24 = chunkOff + 24 + 11 by omega]; rfl
        rw [hEEq]
        let qNext := (q1.set spec.curIdx (.int .w64 (ab 0 + BitVec.ofNat 64 (chunkOff + 24 + 11)))).set spec.remIdx (.int .w64 (BitVec.ofNat 64 (k' + 1)))
        have hBufNext : (stack1.drop (chunkOff + 24)).take (24 * (k' + 1)) = buf.drop 24 := by
          have hUnchg : (stack1.drop (chunkOff + 24)).take (24 * (k' + 1)) =
              (stack.drop (chunkOff + 24)).take (24 * (k' + 1)) :=
            slice_eq_of_getElem?_eq' fun idx hi =>
              updateBytes_getElem?_outside stack _ hwsOff (chunkOff + 24 + idx)
                (by rw [packHalfwordsLE_length_272 hH1Len, hLen]; omega)
                (by rw [packHalfwordsLE_length_272 hH1Len]; omega)
          rw [hUnchg, ← hBufSl, List.drop_take, List.drop_drop,
              show 24 * (k' + 1 + 1) - 24 = 24 * (k' + 1) by omega]
        have hHwsSl1 : (stack1.drop hwsOff).take 544 = packHalfwordsLE hws1 := by
          have hS := updateBytes_slice_eq stack (packHalfwordsLE hws1) hwsOff
            (by rw [packHalfwordsLE_length_272 hH1Len, hLen]; omega)
          rw [packHalfwordsLE_length_272 hH1Len] at hS; exact hS
        refine ih (by omega) (by omega)
          (q := qNext) (chunkOff := chunkOff + 24) (sampled := sampled1)
          (buf := buf.drop 24) (hws := hws1) (stack := stack1)
          (by simp [qNext, hQ1Len]) hSt1Len (by omega) (by omega) hBufNext hH1Len hS1Le hHwsSl1
          (by dsimp only [qNext, q1]; rw [list_getD_set_eq _ _ _ _ _ (by simp [hqLen]; omega), list_getD_set_eq _ _ _ _ _ (by simp [hqLen]; omega), list_getD_set_eq _ _ _ _ _ (by omega)]; simp only [hSampNeRem, hSampNeCur, ↓reduceIte])
          (by dsimp only [qNext, q1]; rw [list_getD_set_eq _ _ _ _ _ (by simp [hqLen]; omega), list_getD_set_eq _ _ _ _ _ (by simp [hqLen]; omega), list_getD_set_eq _ _ _ _ _ (by omega)]; simp only [hHwsNeRem, hHwsNeCur, hHwsNeSamp, ↓reduceIte, hQHws])
          (by dsimp only [qNext]; rw [list_getD_set_eq _ _ _ _ _ (by simp [hQ1Len]; omega), list_getD_set_eq _ _ _ _ _ (by omega)]; simp only [hNeCR, ↓reduceIte])
          (by dsimp only [qNext]; rw [list_getD_set_eq _ _ _ _ _ (by simp [hQ1Len]; omega)]; simp only [↓reduceIte]) ?_
        dsimp only at hExit ⊢
        rw [rejChunksFoldPure_succ] at hExit; dsimp only at hExit
        rw [← hS1Eq, ← hH1Eq] at hExit
        have hUpdIdem : updateBytes stack1 hwsOff (packHalfwordsLE (rejChunksFoldPure (buf.drop 24) (k' + 1) sampled1 hws1).2) =
            updateBytes stack hwsOff (packHalfwordsLE (rejChunksFoldPure (buf.drop 24) (k' + 1) sampled1 hws1).2) := by
          have hL2 : (packHalfwordsLE (rejChunksFoldPure (buf.drop 24) (k' + 1) sampled1 hws1).2).length = 544 :=
            packHalfwordsLE_length_272 ((rejChunksFoldPure_hws_length _ _ _ _).trans hH1Len)
          apply List.ext_getElem?; intro idx
          by_cases hIn : hwsOff ≤ idx ∧ idx < hwsOff + 544
          · have h1 := updateBytes_slice_eq stack1 (packHalfwordsLE (rejChunksFoldPure (buf.drop 24) (k' + 1) sampled1 hws1).2) hwsOff (by rw [hL2, hSt1Len]; omega)
            have h2 := updateBytes_slice_eq stack (packHalfwordsLE (rejChunksFoldPure (buf.drop 24) (k' + 1) sampled1 hws1).2) hwsOff (by rw [hL2, hLen]; omega)
            rw [hL2] at h1 h2
            have hE := congrArg (fun l => l[idx - hwsOff]?) (h1.trans h2.symm)
            simp only [List.getElem?_take_of_lt (by omega : idx - hwsOff < 544), List.getElem?_drop] at hE
            rw [show hwsOff + (idx - hwsOff) = idx by omega] at hE; exact hE
          · rw [updateBytes_getElem?_outside stack1 _ hwsOff idx (by rw [hL2, hSt1Len]; omega) (by rw [hL2]; omega),
                updateBytes_getElem?_outside stack _ hwsOff idx (by rw [packHalfwordsLE_length_272 hH1Len, hLen]; omega) (by rw [packHalfwordsLE_length_272 hH1Len]; omega),
                updateBytes_getElem?_outside stack _ hwsOff idx (by rw [hL2, hLen]; omega) (by rw [hL2]; omega)]
        have hExitEq : spec.exitSel.map (fun i => (qNext.set spec.sampIdx (.int .w64 (BitVec.ofNat 64 (rejChunksFoldPure (buf.drop 24) (k' + 1) sampled1 hws1).1))).getD i (.int .w64 0#64)) =
            spec.exitSel.map (fun i => (q.set spec.sampIdx (.int .w64 (BitVec.ofNat 64 (rejChunksFoldPure (buf.drop 24) (k' + 1) sampled1 hws1).1))).getD i (.int .w64 0#64)) := by
          refine List.map_congr_left fun i hi => ?_
          have hiC : i ≠ spec.curIdx := fun h => hExitNoCur (h ▸ hi)
          have hiR : i ≠ spec.remIdx := fun h => hExitNoRem (h ▸ hi)
          dsimp only [qNext, q1]
          by_cases hS : i = spec.sampIdx
          · subst hS
            rw [list_getD_set_eq qNext _ spec.sampIdx spec.sampIdx _ (by simp [qNext, q1, hqLen]; exact hSampLtN),
                list_getD_set_eq q _ spec.sampIdx spec.sampIdx _ (by rw [hqLen]; exact hSampLtN)]; simp
          · rw [list_getD_set_eq qNext _ spec.sampIdx i _ (by simp [qNext, q1, hqLen]; exact hSampLtN),
                list_getD_set_eq (q1.set spec.curIdx _) _ spec.remIdx i _ (by simp [q1, hqLen]; exact hRemLtN),
                list_getD_set_eq q1 _ spec.curIdx i _ (by simp [q1, hqLen]; exact hCurLtN),
                list_getD_set_eq q _ spec.sampIdx i _ (by rw [hqLen]; exact hSampLtN)]
            simp only [hS, hiR, hiC, ↓reduceIte]
            rw [list_getD_set_eq q _ spec.sampIdx i _ (by rw [hqLen]; exact hSampLtN)]
            simp only [hS, ↓reduceIte]
        rw [hUpdIdem, hExitEq]; exact hExit
    -- Step bHdr
    let pv0 : Nat → Val := fun i => q.getD i (.int .w64 0#64)
    have hHdrArgs : ExtEnvMatches bases (rejHdrSArgs spec pv0 (BitVec.ofNat 64 sampled)) q := by
      refine extEnvMatches_range_getD bases q spec.ninv hqLen _ fun i hi => ?_
      by_cases hS : i = spec.sampIdx
      · subst hS; simp only [beq_self_eq_true, ↓reduceIte, ExtVal.Matches, hQSamp]
      · simp only [beq_eq_false_iff_ne.mpr hS, Bool.false_eq_true, ↓reduceIte, ExtVal.Matches, pv0]
    have hQSetSelf : q.set spec.sampIdx (.int .w64 (BitVec.ofNat 64 sampled)) = q := by
      apply List.ext_getElem?; intro i
      by_cases hS : i = spec.sampIdx
      · subst hS; rw [List.getElem?_set_self (by omega)]
        simp only [List.getD, List.getElem?_eq_getElem (by omega : spec.sampIdx < q.length), Option.getD_some] at hQSamp
        rw [List.getElem?_eq_getElem (by omega : spec.sampIdx < q.length), hQSamp]
      · exact List.getElem?_set_ne (Ne.symm hS)
    refine bufReaches_condBr_of_stepExtOpsFast_rel hBlkHdr (by intro h; cases h) (hBases2 stack)
      (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      (hStepHdr pv0 (BitVec.ofNat 64 sampled) (ab 0) rcPtr stack)
      (cond := decide (256 ≤ sampled))
      (fun v hv => by rw [hv, bv64_uge_256_iff sampled hSampLe])
      hHdrArgs (hBufsM stack hLen) fun tArgs eArgs m' hTM hEM hMM => ?_
    rw [hPureMem stack m' hLen hMM]
    by_cases hGe : 256 ≤ sampled
    · simp only [hGe, decide_true, ↓reduceIte]
      have hTEq : tArgs = q := by
        rw [extEnvMatches_eq_map_eval_exact (hHdrNotAny pv0 _) hTM, rejHdrSArgs_eval bases spec q hqLen, hQSetSelf]
      rw [hTEq]
      have hStepEq : rejChunkStepPure sampled hws (buf.take 24) = (sampled, hws) := by
        unfold rejChunkStepPure; simp [Nat.not_lt.mpr hGe]
      have hStId : updateBytes stack hwsOff (packHalfwordsLE hws) = stack :=
        MlKemV5SymEngine.updateBytes_noop_of_eq stack (packHalfwordsLE hws) hwsOff
          (by rw [packHalfwordsLE_length_272 hHwsLen]; exact hHwsSl)
      have hD := hFromDec sampled hws (by rw [hStepEq]) (by rw [hStepEq])
      rw [hQSetSelf, hStId] at hD; exact hD
    · have hLt256 : sampled < 256 := by omega
      simp only [hGe, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hEEq : eArgs = q := by
        rw [extEnvMatches_eq_map_eval_exact (hHdrNotAny pv0 _) hEM, rejHdrSArgs_eval bases spec q hqLen, hQSetSelf]
      rw [hEEq]
      have hChunk24 : (stack.drop chunkOff).take 24 = buf.take 24 := by
        rw [← hBufSl, List.take_take, Nat.min_eq_left (by omega)]
      have hStepEq : rejChunkStepPure sampled hws (buf.take 24) =
          (sampled + (parseRej12Chunk24 (buf.take 24)).length,
           rejWriteCandidates hws sampled (parseRej12Chunk24 (buf.take 24))) := by
        unfold rejChunkStepPure; simp [hLt256]
      refine step_rejChunk_of_check hLad
        (invVals := q) (chunkOff := chunkOff) (hwsOff := hwsOff) (sampled := sampled)
        (chunk := buf.take 24) (hws := hws) (stack := stack)
        hqLen hLen (by omega) hHwsFit (by omega) hChunk24 hHwsLen hHwsSl hQCur hQHws hQSamp hLt256 ?_
      intro stackOut hOutLen hOutSl hOutPres
      have hStOutEq : stackOut = updateBytes stack hwsOff
          (packHalfwordsLE (rejWriteCandidates hws sampled (parseRej12Chunk24 (buf.take 24)))) := by
        have hNewLen : (packHalfwordsLE (rejWriteCandidates hws sampled (parseRej12Chunk24 (buf.take 24)))).length = 544 :=
          packHalfwordsLE_length_272 (by simp [hHwsLen])
        apply List.ext_getElem?; intro idx
        by_cases hIn : hwsOff ≤ idx ∧ idx < hwsOff + 544
        · have h1 := updateBytes_slice_eq stack
            (packHalfwordsLE (rejWriteCandidates hws sampled (parseRej12Chunk24 (buf.take 24))))
            hwsOff (by rw [hNewLen, hLen]; omega)
          rw [hNewLen] at h1
          have hE := congrArg (fun l => l[idx - hwsOff]?) (hOutSl.trans h1.symm)
          simp only [List.getElem?_take_of_lt (by omega : idx - hwsOff < 544), List.getElem?_drop] at hE
          rw [show hwsOff + (idx - hwsOff) = idx by omega] at hE; exact hE
        · by_cases hLt : idx < 34800
          · rw [hOutPres idx hLt (by omega),
                updateBytes_getElem?_outside stack _ hwsOff idx (by rw [hNewLen, hLen]; omega) (by rw [hNewLen]; omega)]
          · rw [List.getElem?_eq_none (by omega),
                List.getElem?_eq_none (by rw [updateBytes_length' stack _ hwsOff (by rw [hNewLen, hLen]; omega)]; omega)]
      rw [hStOutEq]
      have hAddArgs : ExtEnvMatches bases
          (rejHdrSArgs spec pv0 (BitVec.ofNat 64 sampled) ++ [.val (.int .w64 (BitVec.ofNat 64 (parseRej12Chunk24 (buf.take 24)).length))])
          (q ++ [.int .w64 (BitVec.ofNat 64 (parseRej12Chunk24 (buf.take 24)).length)]) :=
        forall₂_append' hHdrArgs (.cons rfl .nil)
      have hOutLen' : (updateBytes stack hwsOff (packHalfwordsLE (rejWriteCandidates hws sampled (parseRej12Chunk24 (buf.take 24))))).length = 34800 := by
        rw [← hStOutEq]; exact hOutLen
      refine bufReaches_br_of_stepExtOpsFast_rel hBlkAdd (by intro h; cases h) (hBases2 _)
        (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
        (hStepAdd pv0 (BitVec.ofNat 64 sampled) (BitVec.ofNat 64 (parseRej12Chunk24 (buf.take 24)).length) (ab 0) rcPtr _)
        hAddArgs (hBufsM _ hOutLen') fun nextArgs m2 hNM hM2 => ?_
      rw [hPureMem _ m2 hOutLen' hM2]
      have hAddComm : BitVec.ofNat 64 (parseRej12Chunk24 (buf.take 24)).length + BitVec.ofNat 64 sampled =
          BitVec.ofNat 64 (sampled + (parseRej12Chunk24 (buf.take 24)).length) := by
        rw [BitVec.add_comm, ← BitVec.ofNat_add]
      have hNEq : nextArgs = q.set spec.sampIdx (.int .w64 (BitVec.ofNat 64 (sampled + (parseRej12Chunk24 (buf.take 24)).length))) := by
        rw [extEnvMatches_eq_map_eval_exact (hHdrNotAny pv0 _) hNM, rejHdrSArgs_eval bases spec q hqLen, hAddComm]
      rw [hNEq]
      exact hFromDec (sampled + (parseRej12Chunk24 (buf.take 24)).length)
        (rejWriteCandidates hws sampled (parseRej12Chunk24 (buf.take 24)))
        (by rw [hStepEq]) (by rw [hStepEq])

private def r1ChunkSpec : RejChunkSpec where
  bHdr := 131; bLadEntry := 132; bLadExit := 129; bDec := 130; bLaneEnd := 127
  ninv := 32; sampIdx := 17; hwsIdx := 28; curIdx := 29; remIdx := 30
  exitSel := List.range 28 ++ [31]

private def r2ChunkSpec : RejChunkSpec where
  bHdr := 190; bLadEntry := 191; bLadExit := 188; bDec := 189; bLaneEnd := 186
  ninv := 33; sampIdx := 15; hwsIdx := 30; curIdx := 31; remIdx := 32
  exitSel := List.range 30

private def r1LaneInSArgs (j : Nat) (p0 : Val) (pt : Nat → Val) : List ExtVal :=
  [.val p0, .val (.int .w64 (BitVec.ofNat 64 j)), .ptr 0 (30576 + 504 * j + 11)] ++
    (List.range 24).map fun k =>
      if k == 2 then .ptr 0 4288
      else if k == 9 then .ptr 0 26448
      else if k == 11 then .val (.int .w64 544#64)
      else .val (pt k)

private def r1LaneQInitSArgs (j : Nat) (p0 : Val) (pt : Nat → Val) (sv : BitVec 64) : List ExtVal :=
  [.val p0, .val (.int .w64 (BitVec.ofNat 64 (j + 1))), .ptr 0 (30576 + 504 * j + 11),
   .val (.int .w64 (BitVec.ofNat 64 j))] ++
    (List.range 13).map (fun k =>
      if k == 2 then .ptr 0 4288
      else if k == 9 then .ptr 0 26448
      else if k == 11 then .val (.int .w64 544#64)
      else .val (pt k)) ++
    [.val (.int .w64 sv)] ++
    (List.range 10).map (fun k => .val (pt (13 + k))) ++
    [.ptr 0 (4288 + 544 * j), .ptr 0 (30576 + 504 * j + 11), .val (.int .w64 21#64), .val (pt 23)]

private def r1LaneDoneSArgs (p0 : Val) (pt : Nat → Val) : List ExtVal :=
  .val p0 :: (List.range 24).map fun k =>
    if k == 2 then .ptr 0 4288
    else if k == 9 then .ptr 0 26448
    else if k == 11 then .val (.int .w64 544#64)
    else .val (pt k)

private def r2LaneInSArgs (j : Nat) (p0 : Val) (pt : Nat → Val) : List ExtVal :=
  [.val p0, .ptr 0 (28496 + 168 * j + 11), .val (.int .w64 (BitVec.ofNat 64 j))] ++
    (List.range 25).map fun k =>
      if k == 2 then .ptr 0 4288
      else if k == 8 then .ptr 0 26448
      else if k == 10 then .val (.int .w64 544#64)
      else .val (pt k)

private def r2LaneQInitSArgs (j : Nat) (p0 : Val) (pt : Nat → Val) (sv : BitVec 64) : List ExtVal :=
  [.val p0, .ptr 0 (28496 + 168 * j + 11), .val (.int .w64 (BitVec.ofNat 64 j)),
   .val (.int .w64 (BitVec.ofNat 64 (j + 1)))] ++
    (List.range 11).map (fun k =>
      if k == 2 then .ptr 0 4288
      else if k == 8 then .ptr 0 26448
      else if k == 10 then .val (.int .w64 544#64)
      else .val (pt k)) ++
    [.val (.int .w64 sv)] ++
    (List.range 14).map (fun k => .val (pt (11 + k))) ++
    [.ptr 0 (4288 + 544 * j), .ptr 0 (28496 + 168 * j + 11), .val (.int .w64 7#64)]

private def r2LaneDoneSArgs (p0 : Val) (pt : Nat → Val) : List ExtVal :=
  .val p0 :: (List.range 25).map fun k =>
    if k == 2 then .ptr 0 4288
    else if k == 8 then .ptr 0 26448
    else if k == 10 then .val (.int .w64 544#64)
    else .val (pt k)

private theorem step_rej_lanes_core
    (spec : RejChunkSpec) (bLaneHdr bDone : BlockId) (nChunks bufBase bufStride tailLen _hwsSlot _sampSlot _strideSlot : Nat)
    (_hLad : checkRejCfg mlkemV5KyberDec_l1 spec.bLadExit spec.ninv spec.curIdx spec.hwsIdx spec.sampIdx spec.bLadEntry = true)
    (hStepChunks : ∀ {symAddr ab tls Stop rs rcPtr hwsOff}, hwsOff + 544 ≤ 34800 →
      ∀ (rem : Nat), 1 ≤ rem → rem ≤ 21 →
      ∀ {q chunkOff sampled buf hws stack},
      q.length = spec.ninv → stack.length = 34800 → chunkOff + 24 * rem ≤ 34800 →
      (chunkOff + 24 * rem ≤ hwsOff ∨ hwsOff + 544 ≤ chunkOff) →
      (stack.drop chunkOff).take (24 * rem) = buf → hws.length = 272 → sampled ≤ 271 →
      (stack.drop hwsOff).take 544 = packHalfwordsLE hws →
      q.getD spec.sampIdx (.int .w64 0#64) = .int .w64 (BitVec.ofNat 64 sampled) →
      q.getD spec.hwsIdx (.int .w64 0#64) = .int .w64 (ab 0 + BitVec.ofNat 64 hwsOff) →
      q.getD spec.curIdx (.int .w64 0#64) = .int .w64 (ab 0 + BitVec.ofNat 64 (chunkOff + 11)) →
      q.getD spec.remIdx (.int .w64 0#64) = .int .w64 (BitVec.ofNat 64 rem) →
      (let res := rejChunksFoldPure buf rem sampled hws
       let stack' := updateBytes stack hwsOff (packHalfwordsLE res.2)
       let qExit := spec.exitSel.map fun i => (q.set spec.sampIdx (.int .w64 (BitVec.ofNat 64 res.1))).getD i (.int .w64 0#64)
       BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
         spec.bLaneEnd qExit rs [.init (ab 0) .full stack', .init rcPtr .discarded keccakRcAtom.bytes] arm64BufRawSem) →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        spec.bHdr q rs [.init (ab 0) .full stack, .init rcPtr .discarded keccakRcAtom.bytes] arm64BufRawSem)
    (inSArgs : Nat → Val → (Nat → Val) → List ExtVal)
    (qInitSArgs : Nat → Val → (Nat → Val) → BitVec 64 → List ExtVal)
    (doneSArgs : Val → (Nat → Val) → List ExtVal)
    {blkLaneHdr blkLaneEnd : V4Block}
    (hBlkLH : mlkemV5KyberDec_l1.blocks[bLaneHdr]? = some blkLaneHdr)
    (hBlkLE : mlkemV5KyberDec_l1.blocks[spec.bLaneEnd]? = some blkLaneEnd)
    (hChunks1 : 1 ≤ nChunks) (hChunks21 : nChunks ≤ 21) (hStrideEq : bufStride = 24 * nChunks)
    (hBufDisj : 6464 ≤ bufBase ∧ bufBase + 4 * bufStride ≤ 34800 ∧ (bufBase + 4 * bufStride ≤ 26448 ∨ 26480 ≤ bufBase))
    (hStepLH : ∀ (j : Fin 4) (p0 : Val) (pt : Nat → Val) (sv : BitVec 64) (ab0 rcPtr : BitVec 64) (st : List (BitVec 8)),
      let ebs : List ExtBuf :=
        [{ base := ab0, len := 34800, constBytes := some st, readConst := false,
           slots := [(26448 + 8 * j.1, .w64, .val (.int .w64 sv))] },
         { base := rcPtr, len := 192, dq := .discarded, constBytes := some keccakRcAtom.bytes, readConst := false }]
      stepExtBr extCfgAny emptySymMap emptyAllocaMap blkLaneHdr (inSArgs j.1 p0 pt) ebs =
        some (spec.bHdr, qInitSArgs j.1 p0 pt sv, ebs))
    (hStepLE : ∀ (j : Fin 4) (p0 : Val) (pt : Nat → Val) (sv : BitVec 64) (ab0 rcPtr : BitVec 64) (st : List (BitVec 8)),
      let ebs0 : List ExtBuf :=
        [{ base := ab0, len := 34800, constBytes := some st, readConst := false },
         { base := rcPtr, len := 192, dq := .discarded, constBytes := some keccakRcAtom.bytes, readConst := false }]
      let ebs1 : List ExtBuf :=
        [{ base := ab0, len := 34800, constBytes := some st, readConst := false,
           slots := [(26448 + 8 * j.1, .w64, .val (.int .w64 sv))], clobbered := [(26448 + 8 * j.1, 8)] },
         { base := rcPtr, len := 192, dq := .discarded, constBytes := some keccakRcAtom.bytes, readConst := false }]
      stepExtCondBr extCfgAny emptySymMap emptyAllocaMap blkLaneEnd
          (spec.exitSel.map fun i => (qInitSArgs j.1 p0 pt sv).getD i .any) ebs0 =
        some (.val (.bool (decide (j.1 = 3))), bDone, doneSArgs p0 pt, bLaneHdr, inSArgs (j.1 + 1) p0 pt, ebs1))
    (hQInitMeta : ∀ (j : Fin 4) (p0 : Val) (pt : Nat → Val) (sv : BitVec 64),
      let qs := qInitSArgs j.1 p0 pt sv
      qs.length = spec.ninv ∧
      (∀ e ∈ qs, e ≠ .any) ∧
      spec.sampIdx < spec.ninv ∧ spec.hwsIdx < spec.ninv ∧ spec.curIdx < spec.ninv ∧ spec.remIdx < spec.ninv ∧
      qs.getD spec.sampIdx .any = .val (.int .w64 sv) ∧
      qs.getD spec.hwsIdx .any = .ptr 0 (4288 + 544 * j.1) ∧
      qs.getD spec.curIdx .any = .ptr 0 (bufBase + bufStride * j.1 + 11) ∧
      qs.getD spec.remIdx .any = .val (.int .w64 (BitVec.ofNat 64 nChunks)) ∧
      (∀ i ∈ spec.exitSel, i < spec.ninv ∧
        ((qInitSArgs j.1 p0 pt sv).set spec.sampIdx (.val (.int .w64 sv))).getD i .any =
          (qInitSArgs j.1 p0 pt sv).getD i .any))
    (hQSetSwap : ∀ (j : Fin 4) (p0 : Val) (pt : Nat → Val) (sv0 sv1 : BitVec 64) (i : Nat),
      i ∈ spec.exitSel →
      ((qInitSArgs j.1 p0 pt sv0).set spec.sampIdx (.val (.int .w64 sv1))).getD i .any =
        (qInitSArgs j.1 p0 pt sv1).getD i .any)
    (hDoneNotAny : ∀ p0 pt e, e ∈ doneSArgs p0 pt → e ≠ .any)
    (hInNotAny : ∀ j p0 pt e, e ∈ inSArgs j p0 pt → e ≠ .any)
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {rcPtr : BitVec 64}
    {p0 : Val} {pTail : List Val}
    (_hTailLen : pTail.length = tailLen)
    (hDoneEval : (doneSArgs p0 (fun k => pTail.getD k (.int .w64 0#64))).map
      (ExtVal.eval (fun | 0 => ab 0 | 1 => rcPtr | _ => 0#64)) = p0 :: pTail) :
    ∀ (remLanes : Nat), 1 ≤ remLanes → remLanes ≤ 4 →
      ∀ {lanes : Fin 4 → List (BitVec 8)} {samp : Fin 4 → Nat}
      {hws : Fin 4 → List (BitVec 16)} {stack : List (BitVec 8)},
      let j0 := 4 - remLanes
      stack.length = 34800 →
      (∀ l : Fin 4, (stack.drop (bufBase + bufStride * l.1)).take bufStride = lanes l) →
      (∀ l : Fin 4, samp l ≤ 271) →
      (∀ l : Fin 4, (hws l).length = 272) →
      (∀ l : Fin 4, (stack.drop (4288 + 544 * l.1)).take 544 = packHalfwordsLE (hws l)) →
      (∀ l : Fin 4, (stack.drop (26448 + 8 * l.1)).take 8 = leBytes64 (BitVec.ofNat 64 (samp l))) →
      (∀ stackOut : List (BitVec 8),
        stackOut.length = 34800 →
        (∀ l : Fin 4, j0 ≤ l.1 →
          (stackOut.drop (4288 + 544 * l.1)).take 544 =
            packHalfwordsLE (rejChunksFoldPure (lanes l) nChunks (samp l) (hws l)).2 ∧
          (stackOut.drop (26448 + 8 * l.1)).take 8 =
            leBytes64 (BitVec.ofNat 64 (rejChunksFoldPure (lanes l) nChunks (samp l) (hws l)).1)) →
        (∀ l : Fin 4, l.1 < j0 →
          (stackOut.drop (4288 + 544 * l.1)).take 544 = packHalfwordsLE (hws l) ∧
          (stackOut.drop (26448 + 8 * l.1)).take 8 = leBytes64 (BitVec.ofNat 64 (samp l))) →
        (∀ idx < 34800, (idx < 4288 ∨ 6464 ≤ idx) → (idx < 26448 ∨ 26480 ≤ idx) →
          stackOut[idx]? = stack[idx]?) →
        BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
          bDone (p0 :: pTail) rs [.init (ab 0) .full stackOut, .init rcPtr .discarded keccakRcAtom.bytes] arm64BufRawSem) →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        bLaneHdr ((inSArgs j0 p0 (fun k => pTail.getD k (.int .w64 0#64))).map
          (ExtVal.eval (fun | 0 => ab 0 | 1 => rcPtr | _ => 0#64)))
        rs [.init (ab 0) .full stack, .init rcPtr .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  intro remLanes
  induction remLanes with
  | zero => intro h; omega
  | succ r ih =>
    intro hRem1 hRem4 lanes samp hws stack j0 hLen hLanes hSampLe hHwsLen hHwsSl hSampSl hCont
    let bases : Nat → BitVec 64 := fun | 0 => ab 0 | 1 => rcPtr | _ => 0#64
    let pt : Nat → Val := fun k => pTail.getD k (.int .w64 0#64)
    have hj0Lt : j0 < 4 := by omega
    let jf : Fin 4 := ⟨j0, hj0Lt⟩
    let ebRc : ExtBuf := { base := rcPtr, len := 192, dq := .discarded, constBytes := some keccakRcAtom.bytes, readConst := false }
    have hRcM : ebRc.Matches bases (.init rcPtr .discarded keccakRcAtom.bytes) := by
      simpa [keccakRcAtom_bytes_len] using ExtBuf.Matches.init_slots (bases := bases) (base := rcPtr) (dq := .discarded)
        (bs := keccakRcAtom.bytes) (slots := []) (by rw [keccakRcAtom_bytes_len]; decide) (fun _ _ _ h => by cases h)
    -- Step bLaneHdr
    let eb0 : ExtBuf :=
      { base := ab 0, len := 34800, constBytes := some stack, readConst := false,
        slots := [(26448 + 8 * j0, .w64, .val (.int .w64 (BitVec.ofNat 64 (samp jf))))] }
    have hEb0M : eb0.Matches bases (.init (ab 0) .full stack) := by
      have hSl : (stack.drop (26448 + 8 * j0)).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (samp jf))) := hSampSl jf
      simpa [hLen] using ExtBuf.Matches.init_slots (bases := bases) (base := ab 0) (dq := .full) (bs := stack)
        (slots := [(26448 + 8 * j0, .w64, .val (.int .w64 (BitVec.ofNat 64 (samp jf))))]) (by omega)
        (fun o w ev hm => by
          simp only [List.mem_singleton, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl, rfl⟩
          exact ⟨by change 26448 + 8 * j0 + 8 ≤ stack.length; omega, by simp [ExtVal.Matches, hSl, val_decodeLE_encodeLE_w64]⟩)
    have hInM : ExtEnvMatches bases (inSArgs j0 p0 pt) ((inSArgs j0 p0 pt).map (ExtVal.eval bases)) := by
      have hGo : ∀ ss : List ExtVal, (∀ e ∈ ss, e ≠ .any) → ExtEnvMatches bases ss (ss.map (ExtVal.eval bases)) := by
        intro ss
        induction ss with
        | nil => intro _; exact .nil
        | cons e es ihS =>
          intro h
          have he := h e (List.mem_cons_self ..)
          refine .cons ?_ (ihS fun x hx => h x (List.mem_cons_of_mem _ hx))
          cases e with
          | any => exact absurd rfl he
          | val _ => rfl
          | ptr i o => cases o <;> simp [ExtVal.eval, ExtVal.Matches]
          | ptrPage _ _ => rfl
          | ptrPageOff _ _ => rfl
      exact hGo _ (hInNotAny j0 p0 pt)
    have hBasesLH : ∀ i eb, ([eb0, ebRc] : List ExtBuf)[i]? = some eb → eb.base = bases i := by
      intro i eb h; match i with | 0 => cases h; rfl | 1 => cases h; rfl | _ + 2 => cases h
    refine bufReaches_br_of_stepExtOpsFast_rel hBlkLH (by intro h; cases h) hBasesLH
      (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      (hStepLH jf p0 pt (BitVec.ofNat 64 (samp jf)) (ab 0) rcPtr stack)
      hInM (extBufsMatch_cons hEb0M (extBufsMatch_cons hRcM (extBufsMatch_nil bases)))
      fun qVals m1 hQM hM1 => ?_
    obtain ⟨c0, m1', rfl, hC0, hT1⟩ := extBufsMatch_cons_elim hM1
    obtain ⟨c1, m1'', rfl, hC1, hT2⟩ := extBufsMatch_cons_elim hT1
    rw [extBufsMatch_nil_elim hT2,
        extBuf_matches_unchanged hC0 rfl hLen rfl,
        extBuf_matches_unchanged hC1 rfl keccakRcAtom_bytes_len rfl]
    obtain ⟨hQSLen, hQSNoAny, hSampLt, hHwsLt, hCurLt, hRemLt, hQSSamp, hQSHws, hQSCur, hQSRem, hExitMeta⟩ :=
      hQInitMeta jf p0 pt (BitVec.ofNat 64 (samp jf))
    have hQEq : qVals = (qInitSArgs j0 p0 pt (BitVec.ofNat 64 (samp jf))).map (ExtVal.eval bases) :=
      extEnvMatches_eq_map_eval_exact hQSNoAny hQM
    rw [hQEq]
    have hGetEval : ∀ (ss : List ExtVal) (i : Nat), i < ss.length →
        (ss.map (ExtVal.eval bases)).getD i (.int .w64 0#64) = (ss.getD i .any).eval bases := by
      intro ss i hi
      simp only [List.getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
    have hGetQS : ∀ i < spec.ninv,
        ((qInitSArgs j0 p0 pt (BitVec.ofNat 64 (samp jf))).map (ExtVal.eval bases)).getD i (.int .w64 0#64) =
          ((qInitSArgs j0 p0 pt (BitVec.ofNat 64 (samp jf))).getD i .any).eval bases :=
      fun i hi => hGetEval _ i (by rw [hQSLen]; exact hi)
    rcases hBufDisj with ⟨hBufLo, hBufHi, hBufSampDisj⟩
    have hjf : jf.1 = j0 := rfl
    have hBufLaneFit : ∀ l : Fin 4, bufBase + bufStride * l.1 + bufStride ≤ bufBase + 4 * bufStride := by
      intro l
      have h1 : bufStride * l.1 + bufStride = bufStride * (l.1 + 1) := by rw [Nat.mul_succ]
      have h2 : bufStride * (l.1 + 1) ≤ bufStride * 4 := Nat.mul_le_mul_left bufStride l.isLt
      omega
    have hBufLaneEnd : ∀ l : Fin 4, bufBase + bufStride * l.1 + 24 * nChunks ≤ 34800 := by
      intro l; have := hBufLaneFit l; omega
    have hBufLaneSampDisj : ∀ (l : Fin 4) (k : Nat), k < bufStride →
        bufBase + bufStride * l.1 + k < 26448 + 8 * j0 ∨ 26448 + 8 * j0 + 8 ≤ bufBase + bufStride * l.1 + k := by
      intro l k hk; have := hBufLaneFit l; omega
    refine hStepChunks (hwsOff := 4288 + 544 * j0) (by omega) nChunks hChunks1 hChunks21
      (q := (qInitSArgs j0 p0 pt (BitVec.ofNat 64 (samp jf))).map (ExtVal.eval bases))
      (chunkOff := bufBase + bufStride * j0) (sampled := samp jf) (buf := lanes jf) (hws := hws jf) (stack := stack)
      (by rw [List.length_map, hQSLen]) hLen (hBufLaneEnd jf) (by omega) (by rw [← hStrideEq]; exact hLanes jf)
      (hHwsLen jf) (hSampLe jf) (hHwsSl jf)
      (by rw [hGetQS _ hSampLt, hQSSamp]; rfl)
      (by rw [hGetQS _ hHwsLt, hQSHws]; exact ExtVal.eval_ptr bases 0 _)
      (by rw [hGetQS _ hCurLt, hQSCur]; exact ExtVal.eval_ptr bases 0 _)
      (by rw [hGetQS _ hRemLt, hQSRem]; rfl) ?_
    dsimp only
    let res := rejChunksFoldPure (lanes jf) nChunks (samp jf) (hws jf)
    let stack1 := updateBytes stack (4288 + 544 * j0) (packHalfwordsLE res.2)
    have hResHwsLen : res.2.length = 272 := (rejChunksFoldPure_hws_length _ _ _ _).trans (hHwsLen jf)
    have hResSampLe : res.1 ≤ 271 := rejChunksFoldPure_sampled_le _ _ _ _ (hSampLe jf)
    have hSt1Len : stack1.length = 34800 :=
      (updateBytes_length' stack _ (4288 + 544 * j0) (by rw [packHalfwordsLE_length_272 hResHwsLen, hLen]; omega)).trans hLen
    -- Step bLaneEnd
    let qExitS := spec.exitSel.map fun i => (qInitSArgs j0 p0 pt (BitVec.ofNat 64 res.1)).getD i .any
    have hExitArgsM : ExtEnvMatches bases qExitS
        (spec.exitSel.map fun i => (((qInitSArgs j0 p0 pt (BitVec.ofNat 64 (samp jf))).map (ExtVal.eval bases)).set spec.sampIdx (.int .w64 (BitVec.ofNat 64 res.1))).getD i (.int .w64 0#64)) := by
      have hGo : ∀ (sel : List Nat), (∀ i ∈ sel, i ∈ spec.exitSel) →
          ExtEnvMatches bases (sel.map fun i => (qInitSArgs j0 p0 pt (BitVec.ofNat 64 res.1)).getD i .any)
            (sel.map fun i => (((qInitSArgs j0 p0 pt (BitVec.ofNat 64 (samp jf))).map (ExtVal.eval bases)).set spec.sampIdx (.int .w64 (BitVec.ofNat 64 res.1))).getD i (.int .w64 0#64)) := by
        intro sel hSub
        induction sel with
        | nil => exact .nil
        | cons i rest ihS =>
          refine .cons ?_ (ihS fun x hx => hSub x (List.mem_cons_of_mem _ hx))
          have hi : i ∈ spec.exitSel := hSub i (List.mem_cons_self ..)
          have hSwap := hQSetSwap jf p0 pt (BitVec.ofNat 64 (samp jf)) (BitVec.ofNat 64 res.1) i hi
          obtain ⟨hQSLen1, hQSNoAny1, _, _, _, _, _, _, _, _, _⟩ := hQInitMeta jf p0 pt (BitVec.ofNat 64 res.1)
          have hiLt : i < spec.ninv := (hExitMeta i hi).1
          have hSetEq :
              ((qInitSArgs j0 p0 pt (BitVec.ofNat 64 (samp jf))).map (ExtVal.eval bases)).set spec.sampIdx
                (.int .w64 (BitVec.ofNat 64 res.1)) =
              ((qInitSArgs j0 p0 pt (BitVec.ofNat 64 (samp jf))).set spec.sampIdx
                (.val (.int .w64 (BitVec.ofNat 64 res.1)))).map (ExtVal.eval bases) := by
            simp [ExtVal.eval]
          rw [hSetEq]
          have hG := hGetEval ((qInitSArgs j0 p0 pt (BitVec.ofNat 64 (samp jf))).set spec.sampIdx (.val (.int .w64 (BitVec.ofNat 64 res.1)))) i
            (by rw [List.length_set, hQSLen]; exact hiLt)
          dsimp only
          rw [hG, hSwap]
          have hNotAny : (qInitSArgs j0 p0 pt (BitVec.ofNat 64 res.1)).getD i .any ≠ .any := by
            have hiQ1 : i < (qInitSArgs j0 p0 pt (BitVec.ofNat 64 res.1)).length := by rw [hQSLen1]; exact hiLt
            have hMem : (qInitSArgs j0 p0 pt (BitVec.ofNat 64 res.1)).getD i .any ∈ qInitSArgs j0 p0 pt (BitVec.ofNat 64 res.1) := by
              simp only [List.getD, List.getElem?_eq_getElem hiQ1]
              exact List.getElem_mem hiQ1
            exact hQSNoAny1 _ hMem
          cases hE : (qInitSArgs j0 p0 pt (BitVec.ofNat 64 res.1)).getD i .any with
          | any => exact absurd hE hNotAny
          | val _ => rfl
          | ptr idx off => cases off <;> simp [ExtVal.eval, ExtVal.Matches]
          | ptrPage _ _ => rfl
          | ptrPageOff _ _ => rfl
      exact hGo spec.exitSel fun _ h => h
    let eb1_0 : ExtBuf := { base := ab 0, len := 34800, constBytes := some stack1, readConst := false }
    have hEb1M : eb1_0.Matches bases (.init (ab 0) .full stack1) := by
      simpa [hSt1Len] using ExtBuf.Matches.init_slots (bases := bases) (base := ab 0) (dq := .full) (bs := stack1) (slots := []) (by omega) (fun _ _ _ h => by cases h)
    have hBasesLE : ∀ i eb, ([eb1_0, ebRc] : List ExtBuf)[i]? = some eb → eb.base = bases i := by
      intro i eb h; match i with | 0 => cases h; rfl | 1 => cases h; rfl | _ + 2 => cases h
    refine bufReaches_condBr_of_stepExtOpsFast_rel hBlkLE (by intro h; cases h) hBasesLE
      (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      (hStepLE jf p0 pt (BitVec.ofNat 64 res.1) (ab 0) rcPtr stack1)
      (cond := decide (j0 = 3)) (fun v hv => hv)
      hExitArgsM (extBufsMatch_cons hEb1M (extBufsMatch_cons hRcM (extBufsMatch_nil bases)))
      fun tArgs eArgs m2 hTM hEM hM2 => ?_
    obtain ⟨c0, m2', rfl, hC0, hT1⟩ := extBufsMatch_cons_elim hM2
    obtain ⟨c1, m2'', rfl, hC1, hT2⟩ := extBufsMatch_cons_elim hT1
    rw [extBufsMatch_nil_elim hT2, extBuf_matches_unchanged hC1 rfl keccakRcAtom_bytes_len rfl]
    rcases hC0 with ⟨stack2, rfl, hSt2Len, hSt2Bnd, hSt2Const, hSt2Ch, hSt2Sl⟩
    have hC0' :
        ({ base := ab 0, len := 34800, constBytes := some stack1, readConst := false,
           slots := [(26448 + 8 * j0, .w64, .val (.int .w64 (BitVec.ofNat 64 res.1)))],
           clobbered := [(26448 + 8 * j0, 8)] } : ExtBuf).Matches bases (.init (ab 0) .full stack2) :=
      ⟨stack2, rfl, hSt2Len, hSt2Bnd, hSt2Const, hSt2Ch, hSt2Sl⟩
    have hSt2Samp : (stack2.drop (26448 + 8 * j0)).take 8 = leBytes64 (BitVec.ofNat 64 res.1) :=
      (hC0'.get_slot64 (off := 26448 + 8 * j0) (v := BitVec.ofNat 64 res.1) (by simp [lookupSlot])).2
    have hSt2Pres : ∀ idx, (idx < 26448 + 8 * j0 ∨ 26448 + 8 * j0 + 8 ≤ idx) → stack2[idx]? = stack1[idx]? :=
      fun idx hOut => extBuf_get_untouched_byte hC0' rfl (by simp [allDisjoint, disjointRange_iff]; omega)
    have hSt2HwsSelf : (stack2.drop (4288 + 544 * j0)).take 544 = packHalfwordsLE res.2 := by
      have h1 : (stack2.drop (4288 + 544 * j0)).take 544 = (stack1.drop (4288 + 544 * j0)).take 544 :=
        slice_eq_of_getElem?_eq' fun idx hi => hSt2Pres _ (by omega)
      rw [h1]
      have hS := updateBytes_slice_eq stack (packHalfwordsLE res.2) (4288 + 544 * j0)
        (by rw [packHalfwordsLE_length_272 hResHwsLen, hLen]; omega)
      rw [packHalfwordsLE_length_272 hResHwsLen] at hS; exact hS
    cases r with
    | zero =>
      have hj3 : j0 = 3 := by omega
      simp only [hj3, decide_true, ↓reduceIte]
      rw [extEnvMatches_eq_map_eval_exact (hDoneNotAny p0 pt) hTM, hDoneEval]
      refine hCont stack2 hSt2Len ?_ ?_ ?_
      · intro l hl
        have hEq : l = jf := Fin.ext (by have := l.isLt; omega)
        subst hEq; exact ⟨hSt2HwsSelf, hSt2Samp⟩
      · intro l hl
        refine ⟨?_, ?_⟩
        · rw [← hHwsSl l]; refine slice_eq_of_getElem?_eq' fun idx hi => ?_
          rw [hSt2Pres _ (by omega), updateBytes_getElem?_outside stack _ (4288 + 544 * j0) _
            (by rw [packHalfwordsLE_length_272 hResHwsLen, hLen]; omega)
            (by rw [packHalfwordsLE_length_272 hResHwsLen]; omega)]
        · rw [← hSampSl l]; refine slice_eq_of_getElem?_eq' fun idx hi => ?_
          rw [hSt2Pres _ (by omega), updateBytes_getElem?_outside stack _ (4288 + 544 * j0) _
            (by rw [packHalfwordsLE_length_272 hResHwsLen, hLen]; omega)
            (by rw [packHalfwordsLE_length_272 hResHwsLen]; omega)]
      · intro idx hIdx hOut1 hOut2
        rw [hSt2Pres idx (by omega), updateBytes_getElem?_outside stack _ (4288 + 544 * j0) idx
          (by rw [packHalfwordsLE_length_272 hResHwsLen, hLen]; omega)
          (by rw [packHalfwordsLE_length_272 hResHwsLen]; omega)]
    | succ r' =>
      have hjNe3 : ¬(j0 = 3) := by omega
      simp only [hjNe3, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [extEnvMatches_eq_map_eval_exact (hInNotAny (j0 + 1) p0 pt) hEM,
          show j0 + 1 = 4 - (r' + 1) by omega]
      let samp' : Fin 4 → Nat := fun l => if l = jf then res.1 else samp l
      let hws' : Fin 4 → List (BitVec 16) := fun l => if l = jf then res.2 else hws l
      refine ih (by omega) (by omega) (lanes := lanes) (samp := samp') (hws := hws') (stack := stack2)
        hSt2Len
        (fun l => by
          rw [← hLanes l]; refine slice_eq_of_getElem?_eq' fun idx hi => ?_
          rw [hSt2Pres _ (hBufLaneSampDisj l idx hi), updateBytes_getElem?_outside stack _ (4288 + 544 * j0) _
            (by rw [packHalfwordsLE_length_272 hResHwsLen, hLen]; omega)
            (by rw [packHalfwordsLE_length_272 hResHwsLen]; omega)])
        (fun l => by dsimp only [samp']; split <;> [exact hResSampLe; exact hSampLe l])
        (fun l => by dsimp only [hws']; split <;> [exact hResHwsLen; exact hHwsLen l])
        (fun l => by
          dsimp only [hws']; split
          · rename_i hEq; subst hEq; exact hSt2HwsSelf
          · rename_i hNe; have hNe1 : l.1 ≠ j0 := fun h => hNe (Fin.ext h)
            rw [← hHwsSl l]; refine slice_eq_of_getElem?_eq' fun idx hi => ?_
            rw [hSt2Pres _ (by omega), updateBytes_getElem?_outside stack _ (4288 + 544 * j0) _
              (by rw [packHalfwordsLE_length_272 hResHwsLen, hLen]; omega)
              (by rw [packHalfwordsLE_length_272 hResHwsLen]; omega)])
        (fun l => by
          dsimp only [samp']; split
          · rename_i hEq; subst hEq; exact hSt2Samp
          · rename_i hNe; have hNe1 : l.1 ≠ j0 := fun h => hNe (Fin.ext h)
            rw [← hSampSl l]; refine slice_eq_of_getElem?_eq' fun idx hi => ?_
            rw [hSt2Pres _ (by omega), updateBytes_getElem?_outside stack _ (4288 + 544 * j0) _
              (by rw [packHalfwordsLE_length_272 hResHwsLen, hLen]; omega)
              (by rw [packHalfwordsLE_length_272 hResHwsLen]; omega)]) ?_
      intro stackOut hOutLen hGeOut hLtOut hPresOut
      refine hCont stackOut hOutLen ?_ ?_ ?_
      · intro l hl
        by_cases hEq : l = jf
        · subst hEq; have hL := hLtOut jf (by dsimp only [jf]; omega); simpa [samp', hws'] using hL
        · have hNe1 : l.1 ≠ j0 := fun h => hEq (Fin.ext h)
          have hG := hGeOut l (by dsimp only [j0] at *; omega); simpa [samp', hws', hEq] using hG
      · intro l hl
        have hNe : l ≠ jf := fun h => by subst h; dsimp only [jf] at hl; omega
        have hL := hLtOut l (by dsimp only [j0] at *; omega); simpa [samp', hws', hNe] using hL
      · intro idx hIdx hOut1 hOut2
        rw [hPresOut idx hIdx hOut1 hOut2, hSt2Pres idx (by omega),
            updateBytes_getElem?_outside stack _ (4288 + 544 * j0) idx
              (by rw [packHalfwordsLE_length_272 hResHwsLen, hLen]; omega)
              (by rw [packHalfwordsLE_length_272 hResHwsLen]; omega)]

private theorem ite3_ne_any (a b c : Nat) (va vb vc : ExtVal) (ha : va ≠ .any) (hb : vb ≠ .any) (hc : vc ≠ .any)
    (f : Nat → Val) (k : Nat) :
    (if k == a then va else if k == b then vb else if k == c then vc else .val (f k)) ≠ .any := by
  split; · exact ha
  · split; · exact hb
    · split; · exact hc
      · simp

private theorem step_r1_lanes_from
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {rcPtr : BitVec 64}
    {p0 : Val} {pTail : List Val}
    (hTailLen : pTail.length = 24)
    (hHwsBase : pTail.getD 2 (.int .w64 0#64) = .int .w64 (ab 0 + 4288#64))
    (hSampBase : pTail.getD 9 (.int .w64 0#64) = .int .w64 (ab 0 + 26448#64))
    (hStride : pTail.getD 11 (.int .w64 0#64) = .int .w64 544#64) :
    ∀ (remLanes : Nat) (_hRem1 : 1 ≤ remLanes) (_hRem4 : remLanes ≤ 4)
      {squeezes : Fin 4 → List (BitVec 8)} {samp : Fin 4 → Nat}
      {hws : Fin 4 → List (BitVec 16)} {stack : List (BitVec 8)},
      let j0 := 4 - remLanes
      stack.length = 34800 →
      (∀ l : Fin 4, (stack.drop (30576 + 504 * l.1)).take 504 = squeezes l) →
      (∀ l : Fin 4, samp l ≤ 271) →
      (∀ l : Fin 4, (hws l).length = 272) →
      (∀ l : Fin 4, (stack.drop (4288 + 544 * l.1)).take 544 = packHalfwordsLE (hws l)) →
      (∀ l : Fin 4, (stack.drop (26448 + 8 * l.1)).take 8 = leBytes64 (BitVec.ofNat 64 (samp l))) →
      (∀ stackOut : List (BitVec 8),
        stackOut.length = 34800 →
        (∀ l : Fin 4, j0 ≤ l.1 →
          (stackOut.drop (4288 + 544 * l.1)).take 544 =
            packHalfwordsLE (rejChunksFoldPure (squeezes l) 21 (samp l) (hws l)).2 ∧
          (stackOut.drop (26448 + 8 * l.1)).take 8 =
            leBytes64 (BitVec.ofNat 64 (rejChunksFoldPure (squeezes l) 21 (samp l) (hws l)).1)) →
        (∀ l : Fin 4, l.1 < j0 →
          (stackOut.drop (4288 + 544 * l.1)).take 544 = packHalfwordsLE (hws l) ∧
          (stackOut.drop (26448 + 8 * l.1)).take 8 = leBytes64 (BitVec.ofNat 64 (samp l))) →
        (∀ idx < 34800, (idx < 4288 ∨ 6464 ≤ idx) → (idx < 26448 ∨ 26480 ≤ idx) →
          stackOut[idx]? = stack[idx]?) →
        BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
          166 (p0 :: pTail) rs [.init (ab 0) .full stackOut, .init rcPtr .discarded keccakRcAtom.bytes] arm64BufRawSem) →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        128 (p0 :: .int .w64 (BitVec.ofNat 64 j0) ::
              .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 504 * j0 + 11)) :: pTail)
        rs [.init (ab 0) .full stack, .init rcPtr .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  intro remLanes hR1 hR4 squeezes samp hws stack j0
  let bases : Nat → BitVec 64 := fun | 0 => ab 0 | 1 => rcPtr | _ => 0#64
  have hTailEval : ((List.range 24).map fun k =>
      (if k == 2 then ExtVal.ptr 0 4288 else if k == 9 then .ptr 0 26448
       else if k == 11 then .val (.int .w64 544#64) else .val (pTail.getD k (.int .w64 0#64))).eval bases) = pTail := by
    apply List.ext_getElem?; intro i
    simp only [List.getElem?_map]
    by_cases hi : i < 24
    · rw [List.getElem?_range hi, List.getElem?_eq_getElem (by omega : i < pTail.length)]
      simp only [Option.map_some, Option.some.injEq]
      have hG : pTail.getD i (.int .w64 0#64) = pTail[i] := by simp [List.getD, List.getElem?_eq_getElem (by omega : i < pTail.length)]
      by_cases h2 : i = 2
      · subst h2; rw [← hG]; simpa [ExtVal.eval, bases] using hHwsBase.symm
      · by_cases h9 : i = 9
        · subst h9; rw [← hG]; simpa [ExtVal.eval, bases] using hSampBase.symm
        · by_cases h11 : i = 11
          · subst h11; rw [← hG]; simpa [ExtVal.eval] using hStride.symm
          · simp only [beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h9, beq_eq_false_iff_ne.mpr h11,
              Bool.false_eq_true, ↓reduceIte, ExtVal.eval]; exact hG
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]; rfl
  have hInEq : (r1LaneInSArgs j0 p0 (fun k => pTail.getD k (.int .w64 0#64))).map (ExtVal.eval bases) =
      p0 :: .int .w64 (BitVec.ofNat 64 j0) :: .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 504 * j0 + 11)) :: pTail := by
    simp only [r1LaneInSArgs, List.map_cons, List.map_map, Function.comp_def,
      ExtVal.eval_ptr, List.cons_append, List.nil_append]
    simpa [ExtVal.eval, bases] using hTailEval
  have hDoneEq : (r1LaneDoneSArgs p0 (fun k => pTail.getD k (.int .w64 0#64))).map (ExtVal.eval bases) = p0 :: pTail := by
    simp only [r1LaneDoneSArgs, List.map_cons, List.map_map, Function.comp_def]
    simpa [ExtVal.eval] using hTailEval
  rw [← hInEq]
  refine step_rej_lanes_core r1ChunkSpec 128 166 21 30576 504 24 2 9 11 r1_ladder_check
    (fun hHwsFit => step_rej_chunks r1ChunkSpec r1_ladder_check rfl rfl rfl (by decide)
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hHwsFit)
    r1LaneInSArgs r1LaneQInitSArgs r1LaneDoneSArgs rfl rfl
    (by decide) (by decide) rfl (by decide)
    (fun j _ _ _ _ _ _ => by fin_cases j <;> rfl)
    (fun j _ _ _ _ _ _ => by fin_cases j <;> rfl)
    (fun j _ _ _ => by
      fin_cases j <;> exact ⟨rfl,
        by intro e he; simp only [r1LaneQInitSArgs, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at he
           rcases he with (((((rfl | rfl | rfl | rfl) | ⟨k, _, rfl⟩) | rfl) | ⟨_, _, rfl⟩) | rfl | rfl | rfl | rfl) <;>
             first | (simp; done) | exact ite3_ne_any 2 9 11 _ _ _ (by simp) (by simp) (by simp) _ k,
        by decide, by decide, by decide, by decide, rfl, rfl, rfl, rfl,
        by intro i hi; simp only [r1ChunkSpec, List.mem_append, List.mem_range, List.mem_singleton] at hi
           rcases hi with hi | rfl
           · exact ⟨by simp [r1ChunkSpec]; omega, by interval_cases i <;> rfl⟩
           · exact ⟨by decide, rfl⟩⟩)
    (fun j _ _ _ _ i hi => by
      fin_cases j <;> simp only [r1ChunkSpec, List.mem_append, List.mem_range, List.mem_singleton] at hi <;>
        rcases hi with hi | rfl <;> first | (interval_cases i <;> rfl) | rfl)
    (fun _ _ e he => by
      simp only [r1LaneDoneSArgs, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨k, _, rfl⟩
      · simp
      · exact ite3_ne_any 2 9 11 _ _ _ (by simp) (by simp) (by simp) _ k)
    (fun _ _ _ e he => by
      simp only [r1LaneInSArgs, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at he
      rcases he with (rfl | rfl | rfl) | ⟨k, _, rfl⟩ <;>
        first | (simp; done) | exact ite3_ne_any 2 9 11 _ _ _ (by simp) (by simp) (by simp) _ k)
    hTailLen hDoneEq remLanes hR1 hR4

private theorem step_r2_lanes_from
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {rcPtr : BitVec 64}
    {p0 : Val} {pTail : List Val}
    (hTailLen : pTail.length = 25)
    (hHwsBase : pTail.getD 2 (.int .w64 0#64) = .int .w64 (ab 0 + 4288#64))
    (hSampBase : pTail.getD 8 (.int .w64 0#64) = .int .w64 (ab 0 + 26448#64))
    (hStride : pTail.getD 10 (.int .w64 0#64) = .int .w64 544#64) :
    ∀ (remLanes : Nat) (_hRem1 : 1 ≤ remLanes) (_hRem4 : remLanes ≤ 4)
      {refills : Fin 4 → List (BitVec 8)} {samp : Fin 4 → Nat}
      {hws : Fin 4 → List (BitVec 16)} {stack : List (BitVec 8)},
      let j0 := 4 - remLanes
      stack.length = 34800 →
      (∀ l : Fin 4, (stack.drop (28496 + 168 * l.1)).take 168 = refills l) →
      (∀ l : Fin 4, samp l ≤ 271) →
      (∀ l : Fin 4, (hws l).length = 272) →
      (∀ l : Fin 4, (stack.drop (4288 + 544 * l.1)).take 544 = packHalfwordsLE (hws l)) →
      (∀ l : Fin 4, (stack.drop (26448 + 8 * l.1)).take 8 = leBytes64 (BitVec.ofNat 64 (samp l))) →
      (∀ stackOut : List (BitVec 8),
        stackOut.length = 34800 →
        (∀ l : Fin 4, j0 ≤ l.1 →
          (stackOut.drop (4288 + 544 * l.1)).take 544 =
            packHalfwordsLE (rejChunksFoldPure (refills l) 7 (samp l) (hws l)).2 ∧
          (stackOut.drop (26448 + 8 * l.1)).take 8 =
            leBytes64 (BitVec.ofNat 64 (rejChunksFoldPure (refills l) 7 (samp l) (hws l)).1)) →
        (∀ l : Fin 4, l.1 < j0 →
          (stackOut.drop (4288 + 544 * l.1)).take 544 = packHalfwordsLE (hws l) ∧
          (stackOut.drop (26448 + 8 * l.1)).take 8 = leBytes64 (BitVec.ofNat 64 (samp l))) →
        (∀ idx < 34800, (idx < 4288 ∨ 6464 ≤ idx) → (idx < 26448 ∨ 26480 ≤ idx) →
          stackOut[idx]? = stack[idx]?) →
        BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
          225 (p0 :: pTail) rs [.init (ab 0) .full stackOut, .init rcPtr .discarded keccakRcAtom.bytes] arm64BufRawSem) →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        187 (p0 :: .int .w64 (ab 0 + BitVec.ofNat 64 (28496 + 168 * j0 + 11)) ::
              .int .w64 (BitVec.ofNat 64 j0) :: pTail)
        rs [.init (ab 0) .full stack, .init rcPtr .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  intro remLanes hR1 hR4 refills samp hws stack j0
  let bases : Nat → BitVec 64 := fun | 0 => ab 0 | 1 => rcPtr | _ => 0#64
  have hTailEval : ((List.range 25).map fun k =>
      (if k == 2 then ExtVal.ptr 0 4288 else if k == 8 then .ptr 0 26448
       else if k == 10 then .val (.int .w64 544#64) else .val (pTail.getD k (.int .w64 0#64))).eval bases) = pTail := by
    apply List.ext_getElem?; intro i
    simp only [List.getElem?_map]
    by_cases hi : i < 25
    · rw [List.getElem?_range hi, List.getElem?_eq_getElem (by omega : i < pTail.length)]
      simp only [Option.map_some, Option.some.injEq]
      have hG : pTail.getD i (.int .w64 0#64) = pTail[i] := by simp [List.getD, List.getElem?_eq_getElem (by omega : i < pTail.length)]
      by_cases h2 : i = 2
      · subst h2; rw [← hG]; simpa [ExtVal.eval, bases] using hHwsBase.symm
      · by_cases h8 : i = 8
        · subst h8; rw [← hG]; simpa [ExtVal.eval, bases] using hSampBase.symm
        · by_cases h10 : i = 10
          · subst h10; rw [← hG]; simpa [ExtVal.eval] using hStride.symm
          · simp only [beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h8, beq_eq_false_iff_ne.mpr h10,
              Bool.false_eq_true, ↓reduceIte, ExtVal.eval]; exact hG
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]; rfl
  have hInEq : (r2LaneInSArgs j0 p0 (fun k => pTail.getD k (.int .w64 0#64))).map (ExtVal.eval bases) =
      p0 :: .int .w64 (ab 0 + BitVec.ofNat 64 (28496 + 168 * j0 + 11)) :: .int .w64 (BitVec.ofNat 64 j0) :: pTail := by
    simp only [r2LaneInSArgs, List.map_cons, List.map_map, Function.comp_def,
      ExtVal.eval_ptr, List.cons_append, List.nil_append]
    simpa [ExtVal.eval, bases] using hTailEval
  have hDoneEq : (r2LaneDoneSArgs p0 (fun k => pTail.getD k (.int .w64 0#64))).map (ExtVal.eval bases) = p0 :: pTail := by
    simp only [r2LaneDoneSArgs, List.map_cons, List.map_map, Function.comp_def]
    simpa [ExtVal.eval] using hTailEval
  rw [← hInEq]
  refine step_rej_lanes_core r2ChunkSpec 187 225 7 28496 168 25 2 8 10 r2_ladder_check
    (fun hHwsFit => step_rej_chunks r2ChunkSpec r2_ladder_check rfl rfl rfl (by decide)
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hHwsFit)
    r2LaneInSArgs r2LaneQInitSArgs r2LaneDoneSArgs rfl rfl
    (by decide) (by decide) rfl (by decide)
    (fun j _ _ _ _ _ _ => by fin_cases j <;> rfl)
    (fun j _ _ _ _ _ _ => by fin_cases j <;> rfl)
    (fun j _ _ _ => by
      fin_cases j <;> exact ⟨rfl,
        by intro e he; simp only [r2LaneQInitSArgs, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at he
           rcases he with (((((rfl | rfl | rfl | rfl) | ⟨k, _, rfl⟩) | rfl) | ⟨_, _, rfl⟩) | rfl | rfl | rfl) <;>
             first | (simp; done) | exact ite3_ne_any 2 8 10 _ _ _ (by simp) (by simp) (by simp) _ k,
        by decide, by decide, by decide, by decide, rfl, rfl, rfl, rfl,
        by intro i hi; simp only [r2ChunkSpec, List.mem_range] at hi
           exact ⟨by simp [r2ChunkSpec]; omega, by interval_cases i <;> rfl⟩⟩)
    (fun j _ _ _ _ i hi => by
      fin_cases j <;> (simp only [r2ChunkSpec, List.mem_range] at hi; interval_cases i <;> rfl))
    (fun _ _ e he => by
      simp only [r2LaneDoneSArgs, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨k, _, rfl⟩
      · simp
      · exact ite3_ne_any 2 8 10 _ _ _ (by simp) (by simp) (by simp) _ k)
    (fun _ _ _ e he => by
      simp only [r2LaneInSArgs, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at he
      rcases he with (rfl | rfl | rfl) | ⟨k, _, rfl⟩ <;>
        first | (simp; done) | exact ite3_ne_any 2 8 10 _ _ _ (by simp) (by simp) (by simp) _ k)
    hTailLen hDoneEq remLanes hR1 hR4

/-! ### Section 4c: Shared Block-Step Helpers, `KyberDecSetupCache`, & Entry Block `b88` -/

private def blkOpsAt (bid : Nat) : List Op :=
  match mlkemV5KyberDec_l1.blocks[bid]? with
  | some blk => blk.ops
  | none => []

private def checkBlkSplitCall (fn : V4Fn) (bid callIdx : Nat) (callOp : Op) (term : Term) : Bool :=
  match fn.blocks[bid]? with
  | some blk => (blk.ops[callIdx]? == some callOp) && (blk.term == term)
  | none => false

private theorem blk_splitCall_of_check {fn : V4Fn} {bid callIdx : Nat} {callOp : Op} {term : Term}
    (h : checkBlkSplitCall fn bid callIdx callOp term = true) :
    ∃ blk, fn.blocks[bid]? = some blk ∧
      blk.ops = blk.ops.take callIdx ++ [callOp] ++ blk.ops.drop (callIdx + 1) ∧
      blk.term = term := by
  unfold checkBlkSplitCall at h
  cases hB : fn.blocks[bid]? with
  | none => simp [hB] at h
  | some blk =>
    simp only [hB, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨hOp, hTerm⟩
    refine ⟨blk, rfl, ?_, hTerm⟩
    have hLt : callIdx < blk.ops.length := by
      by_contra hGe
      rw [List.getElem?_eq_none (Nat.not_lt.mp hGe)] at hOp; cases hOp
    have hEq := List.take_append_drop callIdx blk.ops
    have hDr : blk.ops.drop callIdx = callOp :: blk.ops.drop (callIdx + 1) := by
      rw [List.drop_eq_getElem_cons hLt]
      have hG : blk.ops[callIdx]? = some blk.ops[callIdx] := List.getElem?_eq_getElem hLt
      rw [hG, Option.some.injEq] at hOp; rw [hOp]
    rw [hDr] at hEq
    simpa [List.append_assoc] using hEq.symm

private theorem lookupFn_of_map_pairs {α : Type} (lk : Nat → Option α) :
    ∀ (xs : List (Nat × α)),
      (xs.map Prod.fst).map lk = xs.map (fun p => some p.2) →
      ∀ p ∈ xs, lk p.1 = some p.2
  | [], _, _, h => by cases h
  | x :: xs, hMap, p, hp => by
    simp only [List.map_cons, List.cons.injEq] at hMap
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hMap.1
    · exact lookupFn_of_map_pairs lk xs hMap.2 p hp'

private theorem val_encodeLE_w128_word128OfBytesLE (bs : List (BitVec 8)) (off : Nat)
    (hFit : off + 16 ≤ bs.length) :
    (bs.drop off).take 16 = Val.encodeLE .w128 (.v128 (word128OfBytesLE bs off)) := by
  have hGet : ∀ j < 16, bs[off + j]? = some (bs.getD (off + j) 0#8) := fun j hj => by
    have hLt : off + j < bs.length := by omega
    simp [List.getD, List.getElem?_eq_getElem hLt]
  have h16 : (bs.drop off).take 16 =
      [bs.getD (off + 0) 0#8, bs.getD (off + 1) 0#8, bs.getD (off + 2) 0#8, bs.getD (off + 3) 0#8,
       bs.getD (off + 4) 0#8, bs.getD (off + 5) 0#8, bs.getD (off + 6) 0#8, bs.getD (off + 7) 0#8,
       bs.getD (off + 8) 0#8, bs.getD (off + 9) 0#8, bs.getD (off + 10) 0#8, bs.getD (off + 11) 0#8,
       bs.getD (off + 12) 0#8, bs.getD (off + 13) 0#8, bs.getD (off + 14) 0#8, bs.getD (off + 15) 0#8] := by
    apply List.ext_getElem?; intro k
    by_cases hk : k < 16
    · rw [List.getElem?_take_of_lt hk, List.getElem?_drop, hGet k hk]
      interval_cases k <;> rfl
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  rw [h16]
  unfold Val.encodeLE Val.as128 leBytes128 leBytes64 word128OfBytesLE word64OfBytesLE word32OfBytesLE
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_solve

private theorem word128OfBytesLE_take_drop (bs : List (BitVec 8)) (d n off : Nat)
    (hFit : off + 16 ≤ n) :
    word128OfBytesLE ((bs.drop d).take n) off = word128OfBytesLE bs (d + off) := by
  have hB : ∀ j < 16, ((bs.drop d).take n).getD (off + j) 0#8 = bs.getD (d + off + j) 0#8 := by
    intro j hj
    simp only [List.getD, List.getElem?_take_of_lt (by omega : off + j < n), List.getElem?_drop,
      show d + (off + j) = d + off + j by omega]
  have hB0 : ((bs.drop d).take n).getD off 0#8 = bs.getD (d + off) 0#8 := by
    simpa using hB 0 (by omega)
  unfold word128OfBytesLE word64OfBytesLE word32OfBytesLE
  simp only [Nat.add_assoc, show (4 : Nat) + 3 = 7 from rfl, show (4 : Nat) + 2 = 6 from rfl,
    show (4 : Nat) + 1 = 5 from rfl, show (8 : Nat) + 7 = 15 from rfl, show (8 : Nat) + 6 = 14 from rfl,
    show (8 : Nat) + 5 = 13 from rfl, show (8 : Nat) + 4 = 12 from rfl, show (8 : Nat) + 3 = 11 from rfl,
    show (8 : Nat) + 2 = 10 from rfl, show (8 : Nat) + 1 = 9 from rfl]
  simp only [← Nat.add_assoc]
  rw [hB 15 (by omega), hB 14 (by omega), hB 13 (by omega), hB 12 (by omega),
      hB 11 (by omega), hB 10 (by omega), hB 9 (by omega), hB 8 (by omega),
      hB 7 (by omega), hB 6 (by omega), hB 5 (by omega), hB 4 (by omega),
      hB 3 (by omega), hB 2 (by omega), hB 1 (by omega), hB0]

private theorem arm64WpPromotedBlock_step_blk
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {P : SepProp} {bid : BlockId} {blk : V4Block} {args : List Val} {regs : RegEnv}
    (hBlk : mlkemV5KyberDec_l1.blocks[bid]? = some blk)
    (hBody : P ⊢ arm64WpFuncM envCtx cfg onExit
      (fun out => match out with
        | .jump nb nvs nrs =>
            arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
              post tailPost nb nvs nrs
        | .ret vals _ =>
            |==> (planKeptRes arm64V4Arch.logic mlkemV5KyberDec_l1.allocas (keptAllocaPlan 34800) ab ∗ post vals))
      (fun vals =>
        |==> (planKeptRes arm64V4Arch.logic mlkemV5KyberDec_l1.allocas (keptAllocaPlan 34800) ab ∗ tailPost vals))
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (blk.ops.map .orig) args.reverse regs
        (fun env' rs' => evalPromotedTerm blk.term env' rs'))) :
    P ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
      post tailPost bid args regs :=
  arm64WpPromotedBlock_kept_enter kyberDecV5_sample_keptPlan_valid hBlk hBody

private structure KyberDecSetupCache (ab0 : BitVec 64) (rho : List (BitVec 8)) (stack : List (BitVec 8)) : Prop where
  len : stack.length = 34800
  slot176 : (stack.drop 176).take 16 = Val.encodeLE .w128 (.v128 0x00000000000000040000000000000000#128)
  slot192 : (stack.drop 192).take 16 = Val.encodeLE .w128 (.v128 0x000000000000000000000000001f0300#128)
  slot208 : (stack.drop 208).take 16 = Val.encodeLE .w128 (.v128 0x000000000000000000000000001f0200#128)
  slot224 : (stack.drop 224).take 16 = Val.encodeLE .w128 (.v128 0x000000000000000000000000001f0100#128)
  slot248 : (stack.drop 248).take 8  = leBytes64 (ab0 + 28507#64)
  slot256 : (stack.drop 256).take 8  = leBytes64 (ab0 + 30587#64)
  slot264 : (stack.drop 264).take 8  = leBytes64 (ab0 + 30840#64)
  slot304 : (stack.drop 304).take 16 = Val.encodeLE .w128 (.v128 0xffffffffffffffffffffffffff0000ff#128)
  slot320 : (stack.drop 320).take 16 = Val.encodeLE .w128 (.v128 (dup2x64 (lane64 (word128OfBytesLE rho 16) ⟨1, by decide⟩)))
  slot336 : (stack.drop 336).take 16 = Val.encodeLE .w128 (.v128 (dup2x64 (lane64 (word128OfBytesLE rho 16) ⟨0, by decide⟩)))
  slot352 : (stack.drop 352).take 16 = Val.encodeLE .w128 (.v128 (dup2x64 (lane64 (word128OfBytesLE rho 0) ⟨1, by decide⟩)))
  slot368 : (stack.drop 368).take 16 = Val.encodeLE .w128 (.v128 (dup2x64 (lane64 (word128OfBytesLE rho 0) ⟨0, by decide⟩)))

private def kyberDecB90Args (rcPtr ab0 : BitVec 64) (i : Nat) : List Val :=
  [ .int .w64 (BitVec.ofNat 64 i),
    .int .w64 rcPtr,
    .int .w64 (ab0 + 28760#64),
    .int .w64 (ab0 + 4288#64),
    .int .w64 (ab0 + 28507#64),
    .int .w64 (ab0 + 28496#64),
    .int .w64 (ab0 + 34864#64),
    .int .w64 (ab0 + 26448#64),
    .int .w64 256#64,
    .int .w64 544#64 ]

private def b88SymMap : SymId → Option TVal
  | 17 => some (.ptr 2 0)
  | 18 => some (.ptr 3 0)
  | 19 => some (.ptr 7 0)
  | 20 => some (.ptr 4 0)
  | 21 => some (.ptr 5 0)
  | 22 => some (.ptr 6 0)
  | _ => none

private def b88AllocaMap : AllocaId → Option TVal
  | 0 => some (.ptr 0 0)
  | _ => none

private theorem b88AllocaMap_sound (bases : Nat → BitVec 64) (ab : AllocaId → BitVec 64)
    (h0 : bases 0 = ab 0) :
    ∀ slot sv, b88AllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
  intro slot sv h
  cases slot with
  | zero => simp [b88AllocaMap] at h; subst h; simp [ExtVal.eval, h0]
  | succ _ => simp [b88AllocaMap] at h

private theorem bufCell_read_init_w128 (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (off : Nat) (w : BitVec 128) (hBound : bs.length ≤ 2 ^ 64) (hRange : off + 16 ≤ bs.length)
    (hW : word128OfBytesLE bs off = w) :
    (BufCell.init base dq bs).read (base + BitVec.ofNat 64 off) .w128 = some (.v128 w) := by
  rw [BufCell.read_init_at base dq bs off .w128 hBound hRange, ← hW,
      val_encodeLE_w128_word128OfBytesLE bs off hRange, val_decodeLE_encodeLE_w128]

private def b88PreTArgs : List TVal :=
  [.ptr 0 28760, .ptr 0 28496, .ptr 0 34864]

private def b88PostRd (w0 w1 : BitVec 128) : Nat → MemW → Nat → Option ExtVal
  | 0, .w64, 2192 => some (.ptr 1 0)
  | 1, .w128, 3072 => some (.val (.v128 w0))
  | 1, .w128, 3088 => some (.val (.v128 w1))
  | 2, .w128, 0 => some (.val (.v128 0xffffffffffffffffffffffffff0000ff#128))
  | 3, .w128, 0 => some (.val (.v128 0x000000000000000000000000001f0100#128))
  | 4, .w128, 0 => some (.val (.v128 0x000000000000000000000000001f0200#128))
  | 5, .w128, 0 => some (.val (.v128 0x00000000000000040000000000000000#128))
  | 6, .w128, 0 => some (.val (.v128 0x000000000000000000000000001f0300#128))
  | _, _, _ => none

section
set_option maxRecDepth 16384
private theorem b88_check (w0 w1 : BitVec 128) :
    evalLogSplitCall b88SymMap b88AllocaMap ((blkOpsAt 88).take 14) ((blkOpsAt 88).drop 15)
      b88PreTArgs (mkLogRd []) (b88PostRd w0 w1)
      [3, 6, 4] (.ptr 0 24288) [54, 53, 104, 88, 68, 103, 102, 51, 42, 49]
      [] [] [176, 192, 208, 224, 304, 320, 336, 352, 368] [248, 256]
      List.isEmpty
      (fun w => written8AllIn w kyberDecSampleWrittenBool &&
        w.all (fun off => Nat.ble (off + 8) 24288 || Nat.ble 24800 off) &&
        w.all (fun off => Nat.ble (off + 8) 264 || Nat.ble 272 off)) =
    some ([.ptr 0 24288, .ptr 0 4288, .val (.int .w64 512#64)], [], [], true,
          [ .val (.int .w64 0#64), .ptr 7 0, .ptr 0 28760, .ptr 0 4288, .ptr 0 28507,
            .ptr 0 28496, .ptr 0 34864, .ptr 0 26448, .val (.int .w64 256#64), .val (.int .w64 544#64) ],
          [ some 0x00000000000000040000000000000000#128,
            some 0x000000000000000000000000001f0300#128,
            some 0x000000000000000000000000001f0200#128,
            some 0x000000000000000000000000001f0100#128,
            some 0xffffffffffffffffffffffffff0000ff#128,
            some (dup2x64 (lane64 w1 ⟨1, by decide⟩)),
            some (dup2x64 (lane64 w1 ⟨0, by decide⟩)),
            some (dup2x64 (lane64 w0 ⟨1, by decide⟩)),
            some (dup2x64 (lane64 w0 ⟨0, by decide⟩)) ],
          [some (.ptr 0 28507), some (.ptr 0 30587)], true) := by rfl_kernel
end

/-- Step entry block `b88` (`memcpy t_hat[3]` + load `rho` from `skPtr + 3072` + store setup
    constants & duplicated `rho` lanes into `stack[176..384)` → `b90` at row `0`). -/
private theorem step_b88
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {skPtr : BitVec 64} {dqSk : Dfrac} {skBs t3Bytes stackIn : List (BitVec 8)}
    {regs : RegEnv} {F : SepProp}
    (hCalls : KyberDecSampleCallsOk envCtx)
    (hAlign : (ab 0).toNat % 16 = 0)
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hLen : stackIn.length = 34800)
    (hSkLen : skBs.length = 3168)
    (hSkPtr : (stackIn.drop 2192).take 8 = leBytes64 skPtr)
    (hPtr264 : (stackIn.drop 264).take 8 = leBytes64 (ab 0 + 30840#64))
    (hT3 : (stackIn.drop 4288).take 512 = t3Bytes)
    (hCont : ∀ stack1 : List (BitVec 8),
      KyberDecSetupCache (ab 0) ((skBs.drop 3072).take 32) stack1 →
      (stack1.drop 24288).take 512 = t3Bytes →
      (∀ idx < 34800, ¬ kyberDecSampleWritten idx → stack1[idx]? = stackIn[idx]?) →
      (ptsTo (ab 0) .full stack1 ∗ ptsTo skPtr dqSk skBs ∗ kyberDecSampleRoSep envCtx ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
          post tailPost 90 (kyberDecB90Args (envCtx.symAddr 19) (ab 0) 0) regs) :
    (ptsTo (ab 0) .full stackIn ∗ ptsTo skPtr dqSk skBs ∗ kyberDecSampleRoSep envCtx ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
        post tailPost 88 (kyberDecB88Args (ab 0)) regs := by
  let rho := (skBs.drop 3072).take 32
  have hRho01 : word128OfBytesLE rho 0 = word128OfBytesLE skBs 3072 := by
    simpa [rho] using word128OfBytesLE_take_drop skBs 3072 32 0 (by omega)
  have hRho23 : word128OfBytesLE rho 16 = word128OfBytesLE skBs 3088 := by
    simpa [rho] using word128OfBytesLE_take_drop skBs 3072 32 16 (by omega)
  obtain ⟨blk88, hBlk88, hB88Split, hB88Term⟩ := blk_splitCall_of_check
    (fn := mlkemV5KyberDec_l1) (bid := 88) (callIdx := 14) (callOp := .call 2 1 [3, 6, 4])
    (term := .br 90 [54, 53, 104, 88, 68, 103, 102, 51, 42, 49]) (by decide)
  have hOpsEq : blk88.ops = blkOpsAt 88 := by simp [blkOpsAt, hBlk88]
  refine arm64WpPromotedBlock_step_blk hBlk88 ?_
  rw [hB88Split, hB88Term, hOpsEq, List.map_append, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append]
  let bases : Nat → BitVec 64 := fun
    | 0 => ab 0 | 1 => skPtr | 2 => envCtx.symAddr 17 | 3 => envCtx.symAddr 18
    | 4 => envCtx.symAddr 20 | 5 => envCtx.symAddr 21 | 6 => envCtx.symAddr 22
    | 7 => envCtx.symAddr 19 | _ => 0#64
  have hSym : ∀ s sv, b88SymMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s) := fun s sv h => by
    match s with
    | 17 | 18 | 19 | 20 | 21 | 22 => simp [b88SymMap] at h; subst h; rfl
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | _ + 23 => simp [b88SymMap] at h
  have hAlloca := b88AllocaMap_sound bases ab rfl
  obtain ⟨senv1, wl1, senv2, wl2, hEx0, hExRet, hPreStep, hExS1, hPreCall, hExCall, _, _, hPreWrEmpty,
      hPostStep, hB90TArgs, hExOut, hPost16, hPost8, hPostWrAll⟩ :=
    evalLogSplitCall_elim (b88_check (word128OfBytesLE skBs 3072) (word128OfBytesLE skBs 3088))
  simp only [List.isEmpty_iff] at hPreWrEmpty
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Nat.ble_eq] at hPostWrAll
  rcases hPostWrAll with ⟨⟨hWrIn, hNotT3⟩, hNot264⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hPost16 hPost8
  rcases hPost16 with ⟨h176, h192, h208, h224, h304, h320, h336, h352, h368⟩
  rcases hPost8 with ⟨h248, h256⟩
  have hPreEnv : (kyberDecB88Args (ab 0)).reverse = b88PreTArgs.reverse.map (ExtVal.eval bases) := by
    simp [kyberDecB88Args, b88PreTArgs, ExtVal.eval, bases]
  rw [hPreEnv]
  refine arm64WpFuncM_of_stepLogOpsLoc_nil (bases := bases) (stack0 := stackIn) hAlign hLen hSym hAlloca
    (mkLogRd_sound (fun _ h => by cases h) (fun _ h => by cases h)) (fun _ _ _ _ h => by cases h)
    (extEnvAllExact_reverse hEx0) hPreStep fun st1 _ hLen1 _ hPres1 => ?_
  have hSt1Eq : st1 = stackIn := List.ext_getElem? fun idx => by
    by_cases hLt : idx < 34800
    · exact hPres1 idx hLt fun o ho => by rw [hPreWrEmpty] at ho; cases ho
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  rw [hSt1Eq]
  have hCallArgs : envGetList (senv1.map (ExtVal.eval bases)) [3, 6, 4] =
      [.int .w64 (ab 0 + BitVec.ofNat 64 24288), .int .w64 (ab 0 + BitVec.ofNat 64 4288),
       .int .w64 (BitVec.ofNat 64 512)] := by
    rw [envGetList_getSVal_eq bases senv1 [3, 6, 4] (by rw [hPreCall]; exact hExCall), hPreCall]; rfl
  refine arm64WpFuncM_call_memcpy_stack (dstOff := 24288) (srcOff := 4288) (n := 512)
    hCalls.memcpy_full_ok hAb hLen (by omega) (by omega) (by omega) hCallArgs ?_
  let stackMid := updateBytes stackIn 24288 ((stackIn.drop 4288).take 512)
  have hMidLen : stackMid.length = 34800 := (updateBytes_length' stackIn _ 24288 (by simp [hLen])).trans hLen
  have hMidT3 : (stackMid.drop 24288).take 512 = t3Bytes := by
    have hS := updateBytes_slice_eq stackIn ((stackIn.drop 4288).take 512) 24288 (by simp [hLen])
    simpa [stackMid, hLen] using hS.trans hT3
  have hMidSkPtr : (stackMid.drop 2192).take 8 = Val.encodeLE .w64 (.int .w64 skPtr) := by
    rw [slice_eq_of_getElem?_eq' (fun k hk => updateBytes_getElem?_outside stackIn _ 24288 (2192 + k)
      (by simp [hLen]) (by simp [hLen]; omega)), hSkPtr, val_encodeLE_w64_eq_leBytes64]
  have hMidPtr264 : (stackMid.drop 264).take 8 = leBytes64 (ab 0 + 30840#64) := by
    rw [slice_eq_of_getElem?_eq' (fun k hk => updateBytes_getElem?_outside stackIn _ 24288 (264 + k)
      (by simp [hLen]) (by simp [hLen]; omega)), hPtr264]
  let postTail : BufMem :=
    [ .init skPtr dqSk skBs,
      .init (envCtx.symAddr 17) .discarded cst16_off2180Atom.bytes,
      .init (envCtx.symAddr 18) .discarded cst16_off2190Atom.bytes,
      .init (envCtx.symAddr 20) .discarded cst16_off21a0Atom.bytes,
      .init (envCtx.symAddr 21) .discarded cst16_off21c0Atom.bytes,
      .init (envCtx.symAddr 22) .discarded cst16_off21b0Atom.bytes ]
  have hSep : ∀ st : List (BitVec 8),
      (ptsTo (ab 0) .full st ∗ ptsTo skPtr dqSk skBs ∗ kyberDecSampleRoSep envCtx ∗ F) =
      (ptsTo (ab 0) .full st ∗ interpBufMem arm64V4Arch.logic postTail ∗
        (ptsTo (envCtx.symAddr 19) .discarded keccakRcAtom.bytes ∗ F)) := fun st => by
    simp only [postTail, interpBufMem_arm64_init, interpBufMem_arm64_nil, kyberDecSampleRoSep]; sep_perm
  have hRd0 : ∀ w off ev, b88PostRd (word128OfBytesLE skBs 3072) (word128OfBytesLE skBs 3088) 0 w off = some ev →
      off + w.bytes ≤ 34800 ∧ Val.decodeLE w ((stackMid.drop off).take w.bytes) = ev.eval bases := by
    intro w off ev h
    cases w with
    | w64 =>
      by_cases hOff : off = 2192
      · subst hOff; simp only [b88PostRd, Option.some.injEq] at h; subst h
        exact ⟨by decide, by rw [hMidSkPtr, val_decodeLE_encodeLE_w64]; rfl⟩
      · simp [b88PostRd, hOff] at h
    | _ => simp [b88PostRd] at h
  have hRdTail : ∀ bi w off ev, b88PostRd (word128OfBytesLE skBs 3072) (word128OfBytesLE skBs 3088) (bi + 1) w off = some ev →
      ∃ c, postTail[bi]? = some c ∧ c.read (bases (bi + 1) + BitVec.ofNat 64 off) w = some (ev.eval bases) := by
    intro bi w off ev h
    cases w with
    | w128 =>
      match bi with
      | 0 =>
        by_cases h1 : off = 3072
        · subst h1; simp only [b88PostRd, Option.some.injEq] at h; subst h
          exact ⟨_, rfl, bufCell_read_init_w128 _ _ _ _ _ (by omega) (by omega) rfl⟩
        · by_cases h2 : off = 3088
          · subst h2; simp only [b88PostRd, Option.some.injEq] at h; subst h
            exact ⟨_, rfl, bufCell_read_init_w128 _ _ _ _ _ (by omega) (by omega) rfl⟩
          · simp [b88PostRd, h1, h2] at h
      | 1 =>
        by_cases h0 : off = 0
        · subst h0; simp only [b88PostRd, Option.some.injEq] at h; subst h
          exact ⟨_, rfl, bufCell_read_init_w128 _ _ _ _ _ (by decide) (by decide) cst16_off2180_word128⟩
        · simp [b88PostRd, h0] at h
      | 2 =>
        by_cases h0 : off = 0
        · subst h0; simp only [b88PostRd, Option.some.injEq] at h; subst h
          exact ⟨_, rfl, bufCell_read_init_w128 _ _ _ _ _ (by decide) (by decide) cst16_off2190_word128⟩
        · simp [b88PostRd, h0] at h
      | 3 =>
        by_cases h0 : off = 0
        · subst h0; simp only [b88PostRd, Option.some.injEq] at h; subst h
          exact ⟨_, rfl, bufCell_read_init_w128 _ _ _ _ _ (by decide) (by decide) cst16_off21a0_word128⟩
        · simp [b88PostRd, h0] at h
      | 4 =>
        by_cases h0 : off = 0
        · subst h0; simp only [b88PostRd, Option.some.injEq] at h; subst h
          exact ⟨_, rfl, bufCell_read_init_w128 _ _ _ _ _ (by decide) (by decide) cst16_off21c0_word128⟩
        · simp [b88PostRd, h0] at h
      | 5 =>
        by_cases h0 : off = 0
        · subst h0; simp only [b88PostRd, Option.some.injEq] at h; subst h
          exact ⟨_, rfl, bufCell_read_init_w128 _ _ _ _ _ (by decide) (by decide) cst16_off21b0_word128⟩
        · simp [b88PostRd, h0] at h
      | _ + 6 => simp [b88PostRd] at h
    | _ => simp [b88PostRd] at h
  rw [hSep stackMid, show ((blkOpsAt 88).drop 15).map PromotedOp.orig = ((blkOpsAt 88).drop 15).map PromotedOp.orig ++ [] by simp]
  change (ptsTo (bases 0) .full stackMid ∗ interpBufMem arm64V4Arch.logic postTail ∗ _) ⊢
    arm64WpFuncM _ _ _ _ _ (evalPromotedOps _ _ _ _ ((ExtVal.ptr 0 24288 :: senv1).map (ExtVal.eval bases)) _ _)
  refine arm64WpFuncM_of_stepLogOpsLoc (bases := bases) (stack0 := stackMid) (mTail := postTail)
    hAlign hMidLen hSym hAlloca hRd0 hRdTail (by simp [MlKemV5SymEngine.extEnvAllExact, hExRet, hExS1]) hPostStep
    fun stack1 hSt1Eq hSt1Len hVal2 hPres2 => ?_
  simp only [evalPromotedOps, evalPromotedTerm, arm64WpFuncM_ret]
  rw [envGetList_getSVal_eq bases senv2 _ (by rw [hB90TArgs]; exact hExOut), hB90TArgs]
  have hB90Eq : ([ .val (.int .w64 0#64), .ptr 7 0, .ptr 0 28760, .ptr 0 4288, .ptr 0 28507,
      .ptr 0 28496, .ptr 0 34864, .ptr 0 26448, .val (.int .w64 256#64), .val (.int .w64 544#64) ] : List ExtVal).map
      (ExtVal.eval bases) = kyberDecB90Args (envCtx.symAddr 19) (ab 0) 0 := by
    simp [ExtVal.eval, bases, kyberDecB90Args]
  rw [hB90Eq]
  rw [show (ptsTo (bases 0) .full stack1 ∗ interpBufMem arm64V4Arch.logic postTail ∗
        (ptsTo (envCtx.symAddr 19) .discarded keccakRcAtom.bytes ∗ F)) =
      (ptsTo (ab 0) .full stack1 ∗ ptsTo skPtr dqSk skBs ∗ kyberDecSampleRoSep envCtx ∗ F) by
    simp only [bases, postTail, interpBufMem_arm64_init, interpBufMem_arm64_nil, kyberDecSampleRoSep]; sep_perm]
  have hVal2' : MlKemV5SymEngine.wlogValid stackMid.length wl2 = true := by rw [hMidLen]; exact hVal2
  refine hCont stack1 ?_ ?_ ?_
  · refine ⟨hSt1Len,
      by rw [hSt1Eq]; exact (wlog_get16 (bases := bases) hVal2' h176).2,
      by rw [hSt1Eq]; exact (wlog_get16 (bases := bases) hVal2' h192).2,
      by rw [hSt1Eq]; exact (wlog_get16 (bases := bases) hVal2' h208).2,
      by rw [hSt1Eq]; exact (wlog_get16 (bases := bases) hVal2' h224).2, ?_, ?_, ?_,
      by rw [hSt1Eq]; exact (wlog_get16 (bases := bases) hVal2' h304).2,
      by rw [hRho23, hSt1Eq]; exact (wlog_get16 (bases := bases) hVal2' h320).2,
      by rw [hRho23, hSt1Eq]; exact (wlog_get16 (bases := bases) hVal2' h336).2,
      by rw [hRho01, hSt1Eq]; exact (wlog_get16 (bases := bases) hVal2' h352).2,
      by rw [hRho01, hSt1Eq]; exact (wlog_get16 (bases := bases) hVal2' h368).2⟩
    · obtain ⟨_, _, w, hW, hSl⟩ := wlog_get8 (bases := bases) hVal2' h248
      simp only [ExtVal.eval, bases, Val.int.injEq, heq_eq_eq, true_and] at hW
      subst hW; rw [hSt1Eq, hSl, val_encodeLE_w64_eq_leBytes64]
    · obtain ⟨_, _, w, hW, hSl⟩ := wlog_get8 (bases := bases) hVal2' h256
      simp only [ExtVal.eval, bases, Val.int.injEq, heq_eq_eq, true_and] at hW
      subst hW; rw [hSt1Eq, hSl, val_encodeLE_w64_eq_leBytes64]
    · rw [← hMidPtr264]
      exact slice_eq_of_getElem?_eq' fun k hk => hPres2 (264 + k) (by omega) fun off ho => by
        have := hNot264 off ho; omega
  · rw [← hMidT3]
    exact slice_eq_of_getElem?_eq' fun k hk => hPres2 (24288 + k) (by omega) fun off ho => by
      have := hNotT3 off ho; omega
  · intro idx hIdx hNotW
    have hNotIn : ∀ off ∈ wlogWritten8 wl2, idx < off ∨ off + 8 ≤ idx :=
      written8AllIn_sound hWrIn (by
        cases hB : kyberDecSampleWrittenBool idx with
        | false => rfl
        | true => exact absurd (kyberDecSampleWritten_of_bool hB) hNotW)
    rw [hPres2 idx hIdx hNotIn,
        updateBytes_getElem?_outside stackIn _ 24288 idx (by simp [hLen])
          (by simp only [List.length_take, List.length_drop, hLen]; unfold kyberDecSampleWritten at hNotW; omega)]

/-! ### Section 4d: Initial 3-Block SHAKE128 Squeeze (`b90 → K1 → b95 → K2 → b99 → K3..K6 → b119..b126 → b128`) -/

private def rowSymMap : SymId → Option TVal
  | 19 => some (.ptr 1 0)
  | _ => none

private theorem rowSymMap_sound (ab0 : BitVec 64) (symAddr : SymId → BitVec 64) :
    ∀ s sv, rowSymMap s = some sv →
      sv.eval (fun | 0 => ab0 | 1 => symAddr 19 | _ => 0#64) = .int .w64 (symAddr s) := by
  intro s sv h
  match s with
  | 19 => simp [rowSymMap] at h; subst h; rfl
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | _ + 20 =>
    simp [rowSymMap] at h

private def kParamToTVal (scT : Nat → TVal) (s0 s1 : KeccakState) : KParamSpec → TVal
  | .cnt => .val (.int .w64 0#64)
  | .rcPtr => .ptr 1 0
  | .sc j => scT j
  | .lane l => .val (.v128 (dualLane s0 s1 l))

private def kParamNotCnt : KParamSpec → Bool
  | .cnt => false
  | _ => true

private theorem dualLane_truncate64 (s0 s1 : KeccakState) (k : Nat) :
    (dualLane s0 s1 k).truncate 64 = s0.getD k 0#64 := by
  have h0 : lane64 (dualLane s0 s1 k) ⟨0, by decide⟩ = s0.getD k 0#64 := by simp
  rw [← h0]; unfold lane64; generalize dualLane s0 s1 k = x; bv_solve

private def b90RawLane4 (i : Nat) : BitVec 128 :=
  bvInsertBits 64 64
    (((simdIns8 0#128 0 ((BitVec.ofNat 64 i).truncate 8) ^^^
        160963658725094870944756432904323103#128) &&& 0xffffffffffffffffffffffffff0000ff#128) ^^^
        160963658725094870944756432904323103#128)
    (((simdIns8 0#128 0 ((BitVec.ofNat 64 i).truncate 8) ^^^
        0x000000000000000000000000001f0100#128) &&& 0xffffffffffffffffffffffffff0000ff#128) ^^^
        0x000000000000000000000000001f0100#128)

private theorem b90_lane4_eq (rho : List (BitVec 8)) {i : Nat} (hi : i < 4) :
    b90RawLane4 i =
    dualLane (KyberSampleKeccak.shake128InitState rho i 0) (KyberSampleKeccak.shake128InitState rho i 1) 4 := by
  rw [← hw_lane4_pair01 rho hi]
  unfold b90RawLane4
  interval_cases i <;> decide

private def b95RawLane4 (i : Nat) : BitVec 128 :=
  bvInsertBits 64 64
    (0x000000000000000000000000001f0200#128 ^^^
      ((0x000000000000000000000000001f0200#128 ^^^
        simdIns8 0#128 0 ((BitVec.ofNat 64 i).truncate 8)) &&&
        0xffffffffffffffffffffffffff0000ff#128))
    (((simdIns8 0#128 0 ((BitVec.ofNat 64 i).truncate 8) ^^^
        0x000000000000000000000000001f0300#128) &&& 0xffffffffffffffffffffffffff0000ff#128) ^^^
        0x000000000000000000000000001f0300#128)

private theorem b95_lane4_eq (rho : List (BitVec 8)) {i : Nat} (hi : i < 4) :
    b95RawLane4 i =
    dualLane (KyberSampleKeccak.shake128InitState rho i 2) (KyberSampleKeccak.shake128InitState rho i 3) 4 := by
  rw [← hw_lane4_pair23 rho hi]
  unfold b95RawLane4
  interval_cases i <;> decide

private def b95RawLane5 (i : Nat) : BitVec 128 :=
  simdZip2_2d
    (0x000000000000000000000000001f0200#128 ^^^
      ((0x000000000000000000000000001f0200#128 ^^^
        simdIns8 0#128 0 ((BitVec.ofNat 64 i).truncate 8)) &&&
        0xffffffffffffffffffffffffff0000ff#128))
    (((simdIns8 0#128 0 ((BitVec.ofNat 64 i).truncate 8) ^^^
        0x000000000000000000000000001f0300#128) &&& 0xffffffffffffffffffffffffff0000ff#128) ^^^
        0x000000000000000000000000001f0300#128)

private theorem b95_lane5_eq (rho : List (BitVec 8)) {i : Nat} (hi : i < 4) :
    b95RawLane5 i =
    dualLane (KyberSampleKeccak.shake128InitState rho i 2) (KyberSampleKeccak.shake128InitState rho i 3) 5 := by
  rw [← hw_lane_zero rho i 2 3 5 (by omega) (by omega) (by omega)]
  unfold b95RawLane5
  interval_cases i <;> decide

private def kParamToTValWith (scT : Nat → TVal) (laneFn : Nat → BitVec 128) : KParamSpec → TVal
  | .cnt => .val (.int .w64 0#64)
  | .rcPtr => .ptr 1 0
  | .sc j => scT j
  | .lane l => .val (.v128 (laneFn l))

private def initRawLane (rho : List (BitVec 8)) (lane4 lane5 : BitVec 128) : Nat → BitVec 128
  | 0 => dup2x64 (lane64 (word128OfBytesLE rho 0) ⟨0, by decide⟩)
  | 1 => dup2x64 (lane64 (word128OfBytesLE rho 0) ⟨1, by decide⟩)
  | 2 => dup2x64 (lane64 (word128OfBytesLE rho 16) ⟨0, by decide⟩)
  | 3 => dup2x64 (lane64 (word128OfBytesLE rho 16) ⟨1, by decide⟩)
  | 4 => lane4
  | 5 => lane5
  | 20 => simdFneg2d 0#128
  | _ => 0#128

private theorem kParamToTValWith_eq_init (scT : Nat → TVal) (rho : List (BitVec 8))
    (i c0 c1 : Nat) (lane4 lane5 : BitVec 128)
    (hL4 : lane4 = dualLane (KyberSampleKeccak.shake128InitState rho i c0) (KyberSampleKeccak.shake128InitState rho i c1) 4)
    (hL5 : lane5 = dualLane (KyberSampleKeccak.shake128InitState rho i c0) (KyberSampleKeccak.shake128InitState rho i c1) 5)
    (ps : List KParamSpec) (hValid : ps.all (fun | .lane l => decide (l < 25) | _ => true) = true) :
    ps.map (kParamToTValWith scT (initRawLane rho lane4 lane5)) =
      ps.map (kParamToTVal scT (KyberSampleKeccak.shake128InitState rho i c0) (KyberSampleKeccak.shake128InitState rho i c1)) := by
  simp only [List.all_eq_true] at hValid
  refine List.map_congr_left fun p hp => ?_
  have hPv := hValid p hp
  cases p with
  | cnt | rcPtr | sc _ => rfl
  | lane l =>
    simp only [decide_eq_true_eq] at hPv
    simp only [kParamToTValWith, kParamToTVal]
    congr 2
    match l with
    | 0 => exact hw_rho_lane0 rho i c0 c1
    | 1 => exact hw_rho_lane1 rho i c0 c1
    | 2 => exact hw_rho_lane2 rho i c0 c1
    | 3 => exact hw_rho_lane3 rho i c0 c1
    | 4 => exact hL4
    | 5 => exact hL5
    | 20 => exact hw_lane20_fneg rho i c0 c1
    | 6|7|8|9|10|11|12|13|14|15|16|17|18|19|21|22|23|24 =>
      exact hw_lane_zero rho i c0 c1 _ (by omega) (by omega) (by omega)
    | _ + 25 => omega

private theorem slice168_of_lanes21 {stack : List (BitVec 8)} {off : Nat} {s : KeccakState}
    (hLen : stack.length = 34800) (hFit : off + 168 ≤ 34800)
    (hLanes : ∀ k < 21, (stack.drop (off + 8 * k)).take 8 = leBytes64 (s.getD k 0#64)) :
    (stack.drop off).take 168 = keccakExtractRate 21 s := by
  rw [← extractRate21_eq_lanes]
  have hChunk : ∀ (m : Nat), m ≤ 21 →
      (stack.drop off).take (8 * m) =
        ((List.range m).map fun k => leBytes64 (s.getD k 0#64)).flatten := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m' ih =>
      intro hm
      rw [show 8 * (m' + 1) = 8 * m' + 8 by omega, List.range_succ, List.map_append,
          List.map_singleton, List.flatten_append, List.flatten_singleton, ← ih (by omega)]
      have hSl : (stack.drop off).take (8 * m' + 8) =
          (stack.drop off).take (8 * m') ++ (stack.drop (off + 8 * m')).take 8 := by
        apply List.ext_getElem?; intro idx
        by_cases h1 : idx < 8 * m'
        · rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
              List.getElem?_append_left (by simp [hLen]; omega),
              List.getElem?_take_of_lt h1, List.getElem?_drop]
        · by_cases h2 : idx < 8 * m' + 8
          · rw [List.getElem?_take_of_lt h2, List.getElem?_drop,
                List.getElem?_append_right (by simp [hLen]; omega),
                show ((stack.drop off).take (8 * m')).length = 8 * m' by simp [hLen]; omega,
                List.getElem?_take_of_lt (by omega), List.getElem?_drop]
            congr 1; omega
          · rw [List.getElem?_eq_none (by simp [hLen]; omega),
                List.getElem?_eq_none (by simp [hLen]; omega)]
      rw [hSl, hLanes m' (by omega)]
  have h21 := hChunk 21 (by omega)
  simpa [List.range_succ, List.append_assoc] using h21

private theorem slice504_of_three_blocks {stack : List (BitVec 8)} {off : Nat}
    {s0 s1 s2 : KeccakState}
    (hLen : stack.length = 34800) (hFit : off + 504 ≤ 34800)
    (h0 : (stack.drop off).take 168 = keccakExtractRate 21 s0)
    (h1 : (stack.drop (off + 168)).take 168 = keccakExtractRate 21 s1)
    (h2 : (stack.drop (off + 336)).take 168 = keccakExtractRate 21 s2) :
    (stack.drop off).take 504 =
      keccakExtractRate 21 s0 ++ keccakExtractRate 21 s1 ++ keccakExtractRate 21 s2 := by
  have hSplit : (stack.drop off).take 504 =
      (stack.drop off).take 168 ++ (stack.drop (off + 168)).take 168 ++ (stack.drop (off + 336)).take 168 := by
    apply List.ext_getElem?; intro idx
    by_cases ha : idx < 168
    · rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
          List.getElem?_append_left (by simp [hLen]; omega),
          List.getElem?_append_left (by simp [hLen]; omega),
          List.getElem?_take_of_lt ha, List.getElem?_drop]
    · by_cases hb : idx < 336
      · rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
            List.getElem?_append_left (by simp [hLen]; omega),
            List.getElem?_append_right (by simp [hLen]; omega),
            show ((stack.drop off).take 168).length = 168 by simp [hLen]; omega,
            List.getElem?_take_of_lt (by omega), List.getElem?_drop,
            show off + 168 + (idx - 168) = off + idx by omega]
      · by_cases hc : idx < 504
        · rw [List.getElem?_take_of_lt hc, List.getElem?_drop,
              List.getElem?_append_right (by simp [hLen]; omega),
              show ((stack.drop off).take 168 ++ (stack.drop (off + 168)).take 168).length = 336 by simp [hLen]; omega,
              List.getElem?_take_of_lt (by omega), List.getElem?_drop,
              show off + 336 + (idx - 336) = off + idx by omega]
        · rw [List.getElem?_eq_none (by simp [hLen]; omega),
              List.getElem?_eq_none (by simp [hLen]; omega)]
  rw [hSplit, h0, h1, h2]

private def k1ScT (i : Nat) : Nat → TVal
  | 2 => .ptr 0 28760
  | 3 => .ptr 0 4288
  | 4 => .ptr 0 28507
  | 5 => .ptr 0 28496
  | 6 => .ptr 0 34864
  | 8 => .val (.int .w64 (BitVec.ofNat 64 i))
  | 9 => .ptr 0 26448
  | 10 => .val (.int .w64 256#64)
  | 11 => .val (.int .w64 544#64)
  | _ => .val (.int .w64 0#64)

private def k2ScT (i : Nat) : Nat → TVal
  | 2 => .ptr 0 28760
  | 3 => .ptr 0 4288
  | 4 => .ptr 0 28507
  | 5 => .ptr 0 28496
  | 6 => .ptr 0 34864
  | 7 => .val (.int .w64 (BitVec.ofNat 64 i))
  | 8 => .ptr 0 26448
  | 9 => .val (.int .w64 256#64)
  | 10 => .val (.int .w64 544#64)
  | _ => .val (.int .w64 0#64)

private def k6ScT (i : Nat) : Nat → TVal
  | 2 => .ptr 0 28760
  | 3 => .ptr 0 4288
  | 4 => .ptr 0 28507
  | 5 => .ptr 0 28496
  | 6 => .ptr 0 34864
  | 9 => .val (.int .w64 (BitVec.ofNat 64 i))
  | 10 => .ptr 0 26448
  | 11 => .val (.int .w64 256#64)
  | 12 => .val (.int .w64 544#64)
  | _ => .val (.int .w64 0#64)

private def a01Spills : List (Nat × Nat) :=
  [(864, 0), (880, 18), (896, 20), (1040, 15), (1056, 10), (1072, 16), (1088, 5), (1104, 17),
   (1120, 11), (1136, 6), (1152, 12), (1168, 14), (1328, 21), (1616, 1), (1632, 2), (1648, 8),
   (1664, 9), (1744, 7), (1760, 13), (1776, 19), (1792, 4), (2160, 23), (2176, 3), (2320, 22),
   (2480, 24)]

private def a01RateSpills : List (Nat × Nat) :=
  a01Spills.filter fun p => p.2 < 21

private def a23Spills : List (Nat × Nat) :=
  [(768, 0), (784, 20), (800, 5), (816, 2), (832, 6), (848, 3), (912, 15), (928, 10),
   (944, 16), (960, 17), (976, 11), (992, 12), (1008, 18), (1024, 13), (1312, 21), (1552, 1),
   (1568, 7), (1584, 8), (1600, 9), (1712, 19), (1728, 14), (1808, 22), (1984, 4), (2128, 23),
   (2448, 24)]

private def a23RateSpills : List (Nat × Nat) :=
  a23Spills.filter fun p => p.2 < 21

private def b01Spills : List (Nat × Nat) :=
  [(288, 20), (576, 0), (592, 10), (608, 5), (624, 15), (640, 16), (656, 6), (672, 11),
   (688, 12), (704, 7), (720, 18), (736, 13), (752, 14), (1360, 1), (1376, 2), (1392, 3),
   (1408, 8), (1424, 9), (1520, 17), (1536, 19), (1696, 4)]

private def c01Spills : List (Nat × Nat) :=
  [(1200, 20), (1216, 0), (1232, 16), (1264, 10), (1280, 11), (1296, 8), (1328, 21), (1824, 5),
   (1888, 17), (1904, 6), (1920, 12), (1936, 18), (1952, 14), (2160, 23), (2208, 15), (2224, 1),
   (2272, 19), (2288, 7), (2304, 13), (2320, 22), (2432, 9), (2464, 3), (2480, 24), (2528, 2),
   (2544, 4)]

private def b23Spills : List (Nat × Nat) :=
  [(272, 20), (416, 0), (432, 10), (448, 5), (464, 15), (480, 16), (496, 6), (512, 11),
   (528, 2), (544, 7), (560, 13), (1344, 1), (1440, 17), (1456, 12), (1472, 18), (1488, 19),
   (1504, 14), (1680, 3), (1968, 8), (2064, 9), (2096, 4)]

/-- Minimal 23-slot stack spill invariant for the refill loop (`b173`). -/
private def refillC01Spills : List (Nat × Nat) :=
  [(1824, 5), (1904, 6), (1952, 14), (2208, 15), (2272, 19), (2464, 3)]

private def refillC23Spills : List (Nat × Nat) :=
  [(1248, 0), (1840, 17), (1872, 18), (2000, 15), (2016, 16), (2032, 7), (2048, 8), (2096, 11),
   (2128, 23), (2192, 2), (2240, 10), (2256, 1), (2336, 3), (2352, 5), (2448, 24), (2496, 9),
   (2512, 4)]

private def SpillsHold (s0 s1 : KeccakState) (sp : List (Nat × Nat)) (stack : List (BitVec 8)) : Prop :=
  ∀ p ∈ sp, (stack.drop p.1).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0 s1 p.2))

private theorem spillsHold_preserved {s0 s1 : KeccakState} {sp : List (Nat × Nat)}
    {stack1 stack2 : List (BitVec 8)}
    (hSp : SpillsHold s0 s1 sp stack1)
    (hPres : ∀ p ∈ sp, ∀ k < 16, stack2[p.1 + k]? = stack1[p.1 + k]?) :
    SpillsHold s0 s1 sp stack2 := by
  intro p hp
  rw [← hSp p hp]
  exact slice_eq_of_getElem?_eq' (hPres p hp)

private theorem setupCache_preserved {ab0 : BitVec 64} {rho stack1 stack2 : List (BitVec 8)}
    (hCache : KyberDecSetupCache ab0 rho stack1) (hLen2 : stack2.length = 34800)
    (hPres : ∀ idx < 384, (176 ≤ idx ∧ idx < 272 ∨ 304 ≤ idx ∧ idx < 384) → stack2[idx]? = stack1[idx]?) :
    KyberDecSetupCache ab0 rho stack2 := by
  refine ⟨hLen2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hCache.slot176]; exact slice_eq_of_getElem?_eq' fun k hk => hPres (176 + k) (by omega) (by omega)
  · rw [← hCache.slot192]; exact slice_eq_of_getElem?_eq' fun k hk => hPres (192 + k) (by omega) (by omega)
  · rw [← hCache.slot208]; exact slice_eq_of_getElem?_eq' fun k hk => hPres (208 + k) (by omega) (by omega)
  · rw [← hCache.slot224]; exact slice_eq_of_getElem?_eq' fun k hk => hPres (224 + k) (by omega) (by omega)
  · rw [← hCache.slot248]; exact slice_eq_of_getElem?_eq' fun k hk => hPres (248 + k) (by omega) (by omega)
  · rw [← hCache.slot256]; exact slice_eq_of_getElem?_eq' fun k hk => hPres (256 + k) (by omega) (by omega)
  · rw [← hCache.slot264]; exact slice_eq_of_getElem?_eq' fun k hk => hPres (264 + k) (by omega) (by omega)
  · rw [← hCache.slot304]; exact slice_eq_of_getElem?_eq' fun k hk => hPres (304 + k) (by omega) (by omega)
  · rw [← hCache.slot320]; exact slice_eq_of_getElem?_eq' fun k hk => hPres (320 + k) (by omega) (by omega)
  · rw [← hCache.slot336]; exact slice_eq_of_getElem?_eq' fun k hk => hPres (336 + k) (by omega) (by omega)
  · rw [← hCache.slot352]; exact slice_eq_of_getElem?_eq' fun k hk => hPres (352 + k) (by omega) (by omega)
  · rw [← hCache.slot368]; exact slice_eq_of_getElem?_eq' fun k hk => hPres (368 + k) (by omega) (by omega)

private def initRawLaneW (vr0 vr1 vr2 vr3 lane4 lane5 : BitVec 128) : Nat → BitVec 128
  | 0 => vr3
  | 1 => vr2
  | 2 => vr1
  | 3 => vr0
  | 4 => lane4
  | 5 => lane5
  | 20 => simdFneg2d 0#128
  | _ => 0#128

private def b90RawLane4W (vi : BitVec 64) : BitVec 128 :=
  bvInsertBits 64 64
    (((simdIns8 0#128 0 (vi.truncate 8) ^^^
        160963658725094870944756432904323103#128) &&& 0xffffffffffffffffffffffffff0000ff#128) ^^^
        160963658725094870944756432904323103#128)
    (((simdIns8 0#128 0 (vi.truncate 8) ^^^
        0x000000000000000000000000001f0100#128) &&& 0xffffffffffffffffffffffffff0000ff#128) ^^^
        0x000000000000000000000000001f0100#128)

private def b90PreTArgsW (vi : BitVec 64) : List TVal :=
  [ .val (.int .w64 vi), .ptr 1 0, .ptr 0 28760, .ptr 0 4288,
    .ptr 0 28507, .ptr 0 28496, .ptr 0 34864, .ptr 0 26448,
    .val (.int .w64 256#64), .val (.int .w64 544#64) ]

private def k1ScTW (vi : BitVec 64) : Nat → TVal
  | 2 => .ptr 0 28760
  | 3 => .ptr 0 4288
  | 4 => .ptr 0 28507
  | 5 => .ptr 0 28496
  | 6 => .ptr 0 34864
  | 8 => .val (.int .w64 vi)
  | 9 => .ptr 0 26448
  | 10 => .val (.int .w64 256#64)
  | 11 => .val (.int .w64 544#64)
  | _ => .val (.int .w64 0#64)

private def k2ScTV (vi : BitVec 64) : Nat → TVal
  | 2 => .ptr 0 28760
  | 3 => .ptr 0 4288
  | 4 => .ptr 0 28507
  | 5 => .ptr 0 28496
  | 6 => .ptr 0 34864
  | 7 => .val (.int .w64 vi)
  | 8 => .ptr 0 26448
  | 9 => .val (.int .w64 256#64)
  | 10 => .val (.int .w64 544#64)
  | _ => .val (.int .w64 0#64)

private def k6ScTV (vi : BitVec 64) : Nat → TVal
  | 2 => .ptr 0 28760
  | 3 => .ptr 0 4288
  | 4 => .ptr 0 28507
  | 5 => .ptr 0 28496
  | 6 => .ptr 0 34864
  | 9 => .val (.int .w64 vi)
  | 10 => .ptr 0 26448
  | 11 => .val (.int .w64 256#64)
  | 12 => .val (.int .w64 544#64)
  | _ => .val (.int .w64 0#64)

private theorem kParam_map_eval_in (bases : Nat → BitVec 64) {rcPtr : BitVec 64} (hRc : bases 1 = rcPtr)
    (scT : Nat → TVal) (s0 s1 : KeccakState) (ps : List KParamSpec) :
    (ps.map (kParamToTValWith scT (dualLane s0 s1))).map (ExtVal.eval bases) =
      ps.map (KParamSpec.eval (fun j => (scT j).eval bases) rcPtr 0#64 s0 s1) := by
  rw [List.map_map]; refine List.map_congr_left fun p _ => ?_
  cases p <;> simp [kParamToTValWith, KParamSpec.eval, ExtVal.eval, hRc]

private theorem kParam_map_eval_exit (bases : Nat → BitVec 64) {rcPtr : BitVec 64} (hRc : bases 1 = rcPtr)
    (scT : Nat → TVal) (s0 s1 : KeccakState) (ps : List KParamSpec) (hNoCnt : ps.all kParamNotCnt = true) :
    (ps.map (kParamToTValWith scT (dualLane s0 s1))).map (ExtVal.eval bases) =
      ps.map (KParamSpec.eval (fun j => (scT j).eval bases) rcPtr 192#64 s0 s1) := by
  rw [List.map_map]; simp only [List.all_eq_true] at hNoCnt
  refine List.map_congr_left fun p hp => ?_
  cases p with
  | cnt => exact absurd (hNoCnt .cnt hp) (by decide)
  | rcPtr => simp [kParamToTValWith, KParamSpec.eval, ExtVal.eval, hRc]
  | sc j => rfl
  | lane l => rfl

private def b90OutVars : List VarId :=
  [37, 69, 68, 67, 66, 65, 64, 1, 57, 63, 62, 61, 9, 31, 14, 34, 35, 8, 23, 40,
   4, 26, 16, 28, 7, 33, 21, 41, 22, 13, 17, 18, 19, 0, 20]

section
set_option maxRecDepth 16384
private theorem b90_check (vi : BitVec 64) (vr0 vr1 vr2 vr3 : BitVec 128) :
    evalLogSplitCall rowSymMap b88AllocaMap ((blkOpsAt 90).take 16) ((blkOpsAt 90).drop 17)
      (b90PreTArgsW vi) (mkLogRd [])
      (mkLogRd [(224, 0x000000000000000000000000001f0100#128),
                (304, 0xffffffffffffffffffffffffff0000ff#128),
                (320, vr0), (336, vr1), (352, vr2), (368, vr3)])
      [8, 4, 2] (.ptr 0 4288) b90OutVars
      [] [26448, 26456, 26464, 26472] [1744, 2528] []
      (fun w => w.all (fun o => o == 26448 || o == 26456 || o == 26464 || o == 26472))
      (fun w => w.all (fun o => o == 1744 || o == 1752 || o == 2528 || o == 2536)) =
    some ([.ptr 0 4288, .val (.int .w64 0#64), .val (.int .w64 2176#64)],
          [], [some (.val (.int .w64 0#64)), some (.val (.int .w64 0#64)),
               some (.val (.int .w64 0#64)), some (.val (.int .w64 0#64))], true,
          k1Cfg.inParams.map (kParamToTValWith (k1ScTW vi) (initRawLaneW vr0 vr1 vr2 vr3 (b90RawLane4W vi) 0#128)),
          [some 0#128, some (simdIns8 0#128 0 (vi.truncate 8))], [], true) := by rfl_kernel
end

/-- Step `b90` (start of outer row `i < 4`: zero `sampled[0..3]` at `stack[26448..26480)`,
    `memset(stack + 4288, 0, 2176)` to zero `poly[0..3]`, build `shake128InitState rho i {0,1}`,
    store `lane 7` at `stack[1744]` and row-index vector at `stack[2528]` → `b91`). -/
private theorem step_b90
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {rho stack0 : List (BitVec 8)} {i : Nat} {regs : RegEnv} {F : SepProp}
    (hCalls : KyberDecSampleCallsOk envCtx)
    (hAlign : (ab 0).toNat % 16 = 0)
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hi : i < 4)
    (hCache : KyberDecSetupCache (ab 0) rho stack0)
    (hCont : ∀ stack1 : List (BitVec 8),
      KyberDecSetupCache (ab 0) rho stack1 →
      (∀ l : Fin 4,
        (stack1.drop (4288 + 544 * l.1)).take 544 = packHalfwordsLE (List.replicate 272 0#16) ∧
        (stack1.drop (26448 + 8 * l.1)).take 8 = leBytes64 0#64) →
      SpillsHold (KyberSampleKeccak.shake128InitState rho i 0) (KyberSampleKeccak.shake128InitState rho i 1)
        k1Cfg.inSpills stack1 →
      (stack1.drop 2528).take 16 = Val.encodeLE .w128 (.v128 (simdIns8 0#128 0 ((BitVec.ofNat 64 i).truncate 8))) →
      (∀ idx < 34800, ¬ kyberDecSampleWritten idx → stack1[idx]? = stack0[idx]?) →
      (∀ idx < 34800, 14560 ≤ idx → idx < 24800 → stack1[idx]? = stack0[idx]?) →
      (ptsTo (ab 0) .full stack1 ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
          post tailPost 91
          (k1Cfg.inParams.map (KParamSpec.eval (fun j => (k1ScT i j).eval (fun | 0 => ab 0 | 1 => envCtx.symAddr 19 | _ => 0#64))
            (envCtx.symAddr 19) 0#64 (KyberSampleKeccak.shake128InitState rho i 0) (KyberSampleKeccak.shake128InitState rho i 1))) regs) :
    (ptsTo (ab 0) .full stack0 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
        post tailPost 90 (kyberDecB90Args (envCtx.symAddr 19) (ab 0) i) regs := by
  have hLen0 := hCache.len
  obtain ⟨blk90, hBlk90, hB90Split, hB90Term⟩ := blk_splitCall_of_check
    (fn := mlkemV5KyberDec_l1) (bid := 90) (callIdx := 16) (callOp := .call 0 1 [8, 4, 2])
    (term := .br 91 b90OutVars) (by decide)
  have hOps90 : blk90.ops = blkOpsAt 90 := by simp [blkOpsAt, hBlk90]
  refine arm64WpPromotedBlock_step_blk hBlk90 ?_
  rw [hB90Split, hB90Term, hOps90, List.map_append, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append]
  let bases : Nat → BitVec 64 := fun | 0 => ab 0 | 1 => envCtx.symAddr 19 | _ => 0#64
  have hSym := rowSymMap_sound (ab 0) envCtx.symAddr
  have hAlloca := b88AllocaMap_sound bases ab rfl
  let vr0 := dup2x64 (lane64 (word128OfBytesLE rho 16) ⟨1, by decide⟩)
  let vr1 := dup2x64 (lane64 (word128OfBytesLE rho 16) ⟨0, by decide⟩)
  let vr2 := dup2x64 (lane64 (word128OfBytesLE rho 0) ⟨1, by decide⟩)
  let vr3 := dup2x64 (lane64 (word128OfBytesLE rho 0) ⟨0, by decide⟩)
  obtain ⟨senv1, wl1, senv2, wl2, hEx0, hExRet, hPreStep, hExS1, hPreCall, hExCall, _, hPre8, hPreWrB,
      hPostStep, hB91Raw, hExOut, hPost16, _, hPostWrB⟩ :=
    evalLogSplitCall_elim (b90_check (BitVec.ofNat 64 i) vr0 vr1 vr2 vr3)
  simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hPreWrB hPostWrB
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hPre8 hPost16
  rcases hPre8 with ⟨hS0, hS1, hS2, hS3⟩
  rcases hPost16 with ⟨h1744, h2528⟩
  have hPreEnv : (kyberDecB90Args (envCtx.symAddr 19) (ab 0) i).reverse =
      (b90PreTArgsW (BitVec.ofNat 64 i)).reverse.map (ExtVal.eval bases) := by
    simp [kyberDecB90Args, b90PreTArgsW, ExtVal.eval, bases]
  rw [hPreEnv]
  refine arm64WpFuncM_of_stepLogOpsLoc_nil (bases := bases) (stack0 := stack0) hAlign hLen0 hSym hAlloca
    (mkLogRd_sound (fun _ h => by cases h) (fun _ h => by cases h)) (fun _ _ _ _ h => by cases h)
    (extEnvAllExact_reverse hEx0) hPreStep fun stPre hStPreEq hStPreLen hVal1 hStPrePres => ?_
  have hCallArgs : envGetList (senv1.map (ExtVal.eval bases)) [8, 4, 2] =
      [.int .w64 (ab 0 + BitVec.ofNat 64 4288), .int .w64 0#64, .int .w64 (BitVec.ofNat 64 2176)] := by
    rw [envGetList_getSVal_eq bases senv1 [8, 4, 2] (by rw [hPreCall]; exact hExCall), hPreCall]; rfl
  refine arm64WpFuncM_call_memset_stack (off := 4288) (n := 2176)
    hCalls.memset_ok hAb hStPreLen (by omega) hCallArgs ?_
  let stMid := updateBytes stPre 4288 (List.replicate 2176 0#8)
  have hStMidLen : stMid.length = 34800 :=
    (updateBytes_length' stPre _ 4288 (by simp only [List.length_replicate, hStPreLen]; omega)).trans hStPreLen
  have hCacheMid : KyberDecSetupCache (ab 0) rho stMid := by
    refine setupCache_preserved hCache hStMidLen fun idx hLt hIn => ?_
    rw [updateBytes_getElem?_outside stPre _ 4288 idx (by simp only [List.length_replicate, hStPreLen]; omega)
          (by simp only [List.length_replicate]; omega)]
    exact hStPrePres idx (by omega) fun o ho => by rcases hPreWrB o ho with ((rfl | rfl) | rfl) | rfl <;> omega
  have hRdMid := mkLogRd_sound (bases := bases) (stack := stMid) (c8 := [])
    (c16 := [(224, 0x000000000000000000000000001f0100#128), (304, 0xffffffffffffffffffffffffff0000ff#128),
             (320, vr0), (336, vr1), (352, vr2), (368, vr3)])
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by omega, hCacheMid.slot224⟩
      · exact ⟨by omega, hCacheMid.slot304⟩
      · exact ⟨by omega, hCacheMid.slot320⟩
      · exact ⟨by omega, hCacheMid.slot336⟩
      · exact ⟨by omega, hCacheMid.slot352⟩
      · exact ⟨by omega, hCacheMid.slot368⟩)
    (fun _ h => by cases h)
  rw [show ((blkOpsAt 90).drop 17).map PromotedOp.orig = ((blkOpsAt 90).drop 17).map PromotedOp.orig ++ [] by simp]
  change (ptsTo (bases 0) .full stMid ∗ F) ⊢
    arm64WpFuncM _ _ _ _ _ (evalPromotedOps _ _ _ _ ((ExtVal.ptr 0 4288 :: senv1).map (ExtVal.eval bases)) _ _)
  refine arm64WpFuncM_of_stepLogOpsLoc_nil (bases := bases) (stack0 := stMid) hAlign hStMidLen hSym hAlloca
    hRdMid (fun _ _ _ _ h => by cases h) (by simp [MlKemV5SymEngine.extEnvAllExact, hExRet, hExS1]) hPostStep
    fun stack1 hSt1Eq hSt1Len hVal2 hSt1Pres => ?_
  simp only [evalPromotedOps, evalPromotedTerm, arm64WpFuncM_ret]
  rw [envGetList_getSVal_eq bases senv2 b90OutVars (by rw [hB91Raw]; exact hExOut), hB91Raw]
  have hB91ArgsT : k1Cfg.inParams.map (kParamToTValWith (k1ScTW (BitVec.ofNat 64 i))
        (initRawLaneW vr0 vr1 vr2 vr3 (b90RawLane4W (BitVec.ofNat 64 i)) 0#128)) =
      k1Cfg.inParams.map (kParamToTValWith (k1ScT i)
        (dualLane (KyberSampleKeccak.shake128InitState rho i 0) (KyberSampleKeccak.shake128InitState rho i 1))) := by
    have hEqW : k1Cfg.inParams.map (kParamToTValWith (k1ScTW (BitVec.ofNat 64 i))
          (initRawLaneW vr0 vr1 vr2 vr3 (b90RawLane4W (BitVec.ofNat 64 i)) 0#128)) =
        k1Cfg.inParams.map (kParamToTValWith (k1ScT i) (initRawLane rho (b90RawLane4 i) 0#128)) :=
      List.map_congr_left fun p _ => by
        cases p with
        | cnt | rcPtr => rfl
        | sc j => match j with | 2|3|4|5|6|8|9|10|11 => rfl | 0|1|7|_ + 12 => rfl
        | lane l => match l with | 0|1|2|3|4|5|20 => rfl | 6|7|8|9|10|11|12|13|14|15|16|17|18|19|21|22|23|24|_ + 25 => rfl
    rw [hEqW]
    exact (kParamToTValWith_eq_init (k1ScT i) rho i 0 1 (b90RawLane4 i) 0#128
      (b90_lane4_eq rho hi) (hw_lane_zero rho i 0 1 5 (by omega) (by omega) (by omega)) k1Cfg.inParams (by decide)).trans
      (List.map_congr_left fun p _ => by cases p <;> rfl)
  rw [hB91ArgsT, kParam_map_eval_in bases rfl]
  have hVal1' : MlKemV5SymEngine.wlogValid stack0.length wl1 = true := by rw [hLen0]; exact hVal1
  have hVal2' : MlKemV5SymEngine.wlogValid stMid.length wl2 = true := by rw [hStMidLen]; exact hVal2
  refine hCont stack1 ?_ ?_ ?_ ?_ ?_ ?_
  · exact setupCache_preserved hCacheMid hSt1Len fun idx hLt _ =>
      hSt1Pres idx (by omega) fun o ho => by rcases hPostWrB o ho with ((rfl | rfl) | rfl) | rfl <;> omega
  · intro l; constructor
    · rw [slice_eq_of_getElem?_eq' fun k hk => hSt1Pres (4288 + 544 * l.1 + k) (by omega)
            (fun o ho => by rcases hPostWrB o ho with ((rfl | rfl) | rfl) | rfl <;> omega),
          packHalfwordsLE_replicate_zero 272]
      have hZ := updateBytes_slice_eq stPre (List.replicate 2176 0#8) 4288
        (by simp only [List.length_replicate, hStPreLen]; omega)
      simp only [List.length_replicate] at hZ
      apply List.ext_getElem?; intro k
      by_cases hk : k < 544
      · have hE := congrArg (fun xs => xs[544 * l.1 + k]?) hZ
        simp only [List.getElem?_take_of_lt (by omega : 544 * l.1 + k < 2176),
          List.getElem?_drop, List.getElem?_replicate, show 544 * l.1 + k < 2176 by omega, ↓reduceIte] at hE
        rw [List.getElem?_take_of_lt hk, List.getElem?_drop, List.getElem?_replicate,
            show (if k < 544 then some 0#8 else none) = some 0#8 by simp [hk],
            show 4288 + 544 * l.1 + k = 4288 + (544 * l.1 + k) by omega, hE]
      · rw [List.getElem?_eq_none (by simp only [List.length_take, List.length_drop, hStMidLen]; omega),
            List.getElem?_eq_none (by simp only [List.length_replicate]; omega)]
    · have hEq : (stack1.drop (26448 + 8 * l.1)).take 8 = (stPre.drop (26448 + 8 * l.1)).take 8 :=
        slice_eq_of_getElem?_eq' fun k hk => by
          rw [hSt1Pres (26448 + 8 * l.1 + k) (by omega) (fun o ho => by rcases hPostWrB o ho with ((rfl | rfl) | rfl) | rfl <;> omega),
              updateBytes_getElem?_outside stPre _ 4288 (26448 + 8 * l.1 + k)
                (by simp only [List.length_replicate, hStPreLen]; omega)
                (by simp only [List.length_replicate]; omega)]
      rw [hEq]
      fin_cases l
      · dsimp only; obtain ⟨_, _, w, hW, hSl⟩ := wlog_get8 (bases := bases) hVal1' hS0; simp [ExtVal.eval] at hW; subst hW; rw [hStPreEq, hSl, val_encodeLE_w64_eq_leBytes64]
      · dsimp only; obtain ⟨_, _, w, hW, hSl⟩ := wlog_get8 (bases := bases) hVal1' hS1; simp [ExtVal.eval] at hW; subst hW; rw [hStPreEq, hSl, val_encodeLE_w64_eq_leBytes64]
      · dsimp only; obtain ⟨_, _, w, hW, hSl⟩ := wlog_get8 (bases := bases) hVal1' hS2; simp [ExtVal.eval] at hW; subst hW; rw [hStPreEq, hSl, val_encodeLE_w64_eq_leBytes64]
      · dsimp only; obtain ⟨_, _, w, hW, hSl⟩ := wlog_get8 (bases := bases) hVal1' hS3; simp [ExtVal.eval] at hW; subst hW; rw [hStPreEq, hSl, val_encodeLE_w64_eq_leBytes64]
  · intro p hp; simp only [k1Cfg, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
    rw [hSt1Eq, (wlog_get16 (bases := bases) hVal2' h1744).2, ← hw_lane_zero rho i 0 1 7 (by omega) (by omega) (by omega)]
  · rw [hSt1Eq]; exact (wlog_get16 (bases := bases) hVal2' h2528).2
  · intro idx hIdx hNotW
    rw [hSt1Pres idx hIdx (fun o ho => by rcases hPostWrB o ho with ((rfl | rfl) | rfl) | rfl <;> unfold kyberDecSampleWritten at hNotW <;> omega),
        updateBytes_getElem?_outside stPre _ 4288 idx
          (by simp only [List.length_replicate, hStPreLen]; omega)
          (by simp only [List.length_replicate]; unfold kyberDecSampleWritten at hNotW; omega),
        hStPrePres idx hIdx (fun o ho => by rcases hPreWrB o ho with ((rfl | rfl) | rfl) | rfl <;> unfold kyberDecSampleWritten at hNotW <;> omega)]
  · intro idx hIdx hGe hLt
    rw [hSt1Pres idx hIdx (fun o ho => by rcases hPostWrB o ho with ((rfl | rfl) | rfl) | rfl <;> omega),
        updateBytes_getElem?_outside stPre _ 4288 idx
          (by simp only [List.length_replicate, hStPreLen]; omega)
          (by simp only [List.length_replicate]; omega),
        hStPrePres idx hIdx (fun o ho => by rcases hPreWrB o ho with ((rfl | rfl) | rfl) | rfl <;> omega)]

private def offsDisjointFrom16 (offs : List Nat) (lo hi : Nat) : Bool :=
  offs.all fun o => o + 16 ≤ lo || hi ≤ o

private theorem offsDisjointFrom16_sound {offs : List Nat} {lo hi : Nat}
    (h : offsDisjointFrom16 offs lo hi = true) {idx : Nat} (hLo : lo ≤ idx) (hHi : idx < hi) :
    ∀ o ∈ offs, idx < o ∨ o + 16 ≤ idx := by
  unfold offsDisjointFrom16 at h
  simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  intro o ho; have := h o ho; omega

private def offsAllInSample16 (offs : List Nat) : Bool :=
  offs.all fun o => kyberDecSampleWrittenBool o && kyberDecSampleWrittenBool (o + 15) &&
    (416 ≤ o && o + 16 ≤ 2560)

private theorem offsAllInSample16_preserves {offs : List Nat} (h : offsAllInSample16 offs = true)
    {stack1 stack2 : List (BitVec 8)}
    (hPres : ∀ idx < 34800, (∀ o ∈ offs, idx < o ∨ o + 16 ≤ idx) → stack2[idx]? = stack1[idx]?) :
    (∀ idx < 34800, ¬ kyberDecSampleWritten idx → stack2[idx]? = stack1[idx]?) ∧
    (∀ idx < 34800, idx < 416 ∨ 2560 ≤ idx → stack2[idx]? = stack1[idx]?) := by
  unfold offsAllInSample16 at h
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  constructor
  · intro idx hIdx hNotW
    refine hPres idx hIdx fun o ho => ?_
    have hO := (h o ho).2
    unfold kyberDecSampleWritten at hNotW; omega
  · intro idx hIdx hOut
    refine hPres idx hIdx fun o ho => ?_
    have hO := (h o ho).2; omega

private def spillsDisjointFrom16 (sp : List (Nat × Nat)) (offs : List Nat) : Bool :=
  sp.all fun p => offsDisjointFrom16 offs p.1 (p.1 + 16)

private theorem spillsHold_of_disjoint16 {s0 s1 : KeccakState} {sp : List (Nat × Nat)}
    {offs : List Nat} {stack1 stack2 : List (BitVec 8)}
    (hSp : SpillsHold s0 s1 sp stack1)
    (hDisj : spillsDisjointFrom16 sp offs = true)
    (hFit : sp.all (fun p => p.1 + 16 ≤ 34800) = true)
    (hPres : ∀ idx < 34800, (∀ o ∈ offs, idx < o ∨ o + 16 ≤ idx) → stack2[idx]? = stack1[idx]?) :
    SpillsHold s0 s1 sp stack2 := by
  unfold spillsDisjointFrom16 at hDisj
  simp only [List.all_eq_true, decide_eq_true_eq] at hDisj hFit
  refine spillsHold_preserved hSp fun p hp k hk => ?_
  exact hPres (p.1 + k) (by have := hFit p hp; omega)
    (offsDisjointFrom16_sound (hDisj p hp) (by omega) (by omega))

private def spillsDisjointFrom8 (sp : List (Nat × Nat)) (offs : List Nat) : Bool :=
  offs.all fun o => sp.all fun p => Nat.ble (o + 8) p.1 || Nat.ble (p.1 + 16) o

private theorem spillsDisjointFrom8_append (sp : List (Nat × Nat)) (w1 w2 : List Nat) :
    spillsDisjointFrom8 sp (w1 ++ w2) = (spillsDisjointFrom8 sp w1 && spillsDisjointFrom8 sp w2) := by
  simp [spillsDisjointFrom8, List.all_append]

private theorem spillsHold_of_disjoint8 {s0 s1 : KeccakState} {sp : List (Nat × Nat)}
    {offs : List Nat} {stack1 stack2 : List (BitVec 8)}
    (hSp : SpillsHold s0 s1 sp stack1)
    (hDisj : spillsDisjointFrom8 sp offs = true)
    (hFit : sp.all (fun p => p.1 + 16 ≤ 34800) = true)
    (hPres : ∀ idx < 34800, (∀ o ∈ offs, idx < o ∨ o + 8 ≤ idx) → stack2[idx]? = stack1[idx]?) :
    SpillsHold s0 s1 sp stack2 := by
  unfold spillsDisjointFrom8 at hDisj
  simp only [List.all_eq_true, Bool.or_eq_true, Nat.ble_eq, decide_eq_true_eq] at hDisj hFit
  refine spillsHold_preserved hSp fun p hp k hk => ?_
  exact hPres (p.1 + k) (by have := hFit p hp; omega) fun o ho => by
    have := hDisj o ho p hp; omega

private theorem spillsHold_of_wlog16 {bases : Nat → BitVec 64} {stack : List (BitVec 8)}
    {wl : List MlKemV5SymEngine.WriteEntry} {s0 s1 : KeccakState} {sp : List (Nat × Nat)}
    (hLen : stack.length = 34800) (hVal : MlKemV5SymEngine.wlogValid 34800 wl = true)
    (h16 : (sp.map Prod.fst).map (lookupWlog16 wl) = sp.map (fun p => some (dualLane s0 s1 p.2))) :
    SpillsHold s0 s1 sp (MlKemV5SymEngine.applyWritesRev bases stack wl) := by
  let pairs := sp.map fun p => (p.1, dualLane s0 s1 p.2)
  have hMapP : (pairs.map Prod.fst).map (lookupWlog16 wl) = pairs.map (fun p => some p.2) := by
    simpa [pairs, List.map_map] using h16
  have hLk := lookupFn_of_map_pairs (lookupWlog16 wl) pairs hMapP
  intro p hp
  exact (wlog_get16 (by rw [hLen]; exact hVal) (hLk (p.1, dualLane s0 s1 p.2) (List.mem_map_of_mem hp))).2

private theorem spillsHold_merge_wlog16 {bases : Nat → BitVec 64} {stack : List (BitVec 8)}
    {wl : List MlKemV5SymEngine.WriteEntry} {s0 s1 : KeccakState} {spOld spNew spAll : List (Nat × Nat)}
    (hLen : stack.length = 34800) (hVal : MlKemV5SymEngine.wlogValid 34800 wl = true)
    (hOld : SpillsHold s0 s1 spOld stack)
    (hDisj : spillsDisjointFrom8 spOld (wlogWritten8 wl) = true)
    (hFit : spOld.all (fun p => p.1 + 16 ≤ 34800) = true)
    (h16 : (spNew.map Prod.fst).map (lookupWlog16 wl) = spNew.map (fun p => some (dualLane s0 s1 p.2)))
    (hCov : spAll.all (fun p => spOld.any (· == p) || spNew.any (· == p)) = true) :
    SpillsHold s0 s1 spAll (MlKemV5SymEngine.applyWritesRev bases stack wl) := by
  have hPres : SpillsHold s0 s1 spOld (MlKemV5SymEngine.applyWritesRev bases stack wl) :=
    spillsHold_of_disjoint8 hOld hDisj hFit fun idx _ hOut =>
      MlKemV5SymEngine.applyWritesRev_getElem?_outside bases stack wl (by rw [hLen]; exact hVal)
        (wlogDisjoint_of_written8 wl hOut)
  have hNew := spillsHold_of_wlog16 (bases := bases) hLen hVal h16
  intro p hp
  have hC := List.all_eq_true.mp hCov p hp
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hC
  rcases hC with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · exact hPres q hq
  · exact hNew q hq



private def b95A01Spills : List (Nat × Nat) :=
  a01Spills.filter fun p => !(k1Cfg.exitSpills.any fun q => q.1 == p.1)

section
set_option maxRecDepth 16384

private theorem b95_check (vi : BitVec 64) (vr0 vr1 vr2 vr3 vinsI : BitVec 128) (fA : Nat → BitVec 128) :
    let lane4 := bvInsertBits 64 64
      (0x000000000000000000000000001f0200#128 ^^^
        ((0x000000000000000000000000001f0200#128 ^^^ vinsI) &&& 0xffffffffffffffffffffffffff0000ff#128))
      (((vinsI ^^^ 0x000000000000000000000000001f0300#128) &&& 0xffffffffffffffffffffffffff0000ff#128) ^^^
        0x000000000000000000000000001f0300#128)
    let lane5 := simdZip2_2d
      (0x000000000000000000000000001f0200#128 ^^^
        ((0x000000000000000000000000001f0200#128 ^^^ vinsI) &&& 0xffffffffffffffffffffffffff0000ff#128))
      (((vinsI ^^^ 0x000000000000000000000000001f0300#128) &&& 0xffffffffffffffffffffffffff0000ff#128) ^^^
        0x000000000000000000000000001f0300#128)
    let laneFn : Nat → BitVec 128 := initRawLaneW vr3 vr2 vr1 vr0 lane4 lane5
    let c16g : List (Nat × BitVec 128) :=
      [ (192, 0x000000000000000000000000001f0300#128), (208, 0x000000000000000000000000001f0200#128),
        (304, 0xffffffffffffffffffffffffff0000ff#128), (320, vr3), (336, vr2), (352, vr1), (368, vr0), (2528, vinsI) ]
    evalLogChainSummary mlkemV5KyberDec_l1 rowSymMap b88AllocaMap 1 95
      (k1Cfg.exitParams.map (kParamToTValWith (k1ScTW vi) fA)) (mkLogRd c16g)
      (1568 :: 1600 :: 1984 :: b95A01Spills.map Prod.fst) []
      (fun w => w.all (fun o => 416 ≤ o && o + 8 ≤ 2560) && spillsDisjointFrom8 k1Cfg.exitSpills w) =
    some ⟨96, k2Cfg.inParams.map (kParamToTValWith (k2ScTV vi) laneFn),
          some 0#128 :: some 0#128 :: some lane4 :: b95A01Spills.map (fun p => some (fA p.2)), [], true⟩ := by
  rfl_kernel

end

/-- Step `b95` (93 ops → `b96`): spills `A0/A1` into `a01Spills`, initializes pair `(2, 3)`
    for `K2`. Abstract over `A0, A1` so `whnf` never unfolds `keccakF1600`. -/
private theorem step_b95_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rho stackK1 : List (BitVec 8)}
    {A0 A1 : KeccakState} {i : Nat} {rs : RegEnv}
    (hAlign : (ab 0).toNat % 16 = 0)
    (hi : i < 4)
    (hCacheK1 : KyberDecSetupCache (ab 0) rho stackK1)
    (hExSpK1 : SpillsHold A0 A1 k1Cfg.exitSpills stackK1)
    (hSlot2528K1 : (stackK1.drop 2528).take 16 = Val.encodeLE .w128 (.v128 (simdIns8 0#128 0 ((BitVec.ofNat 64 i).truncate 8))))
    (hCont : ∀ stack96 : List (BitVec 8),
      stack96.length = 34800 →
      SpillsHold (KyberSampleKeccak.shake128InitState rho i 2) (KyberSampleKeccak.shake128InitState rho i 3) k2Cfg.inSpills stack96 →
      SpillsHold A0 A1 a01Spills stack96 →
      (∀ idx < 34800, idx < 416 ∨ 2560 ≤ idx → stack96[idx]? = stackK1[idx]?) →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop 96
        (k2Cfg.inParams.map (KParamSpec.eval (fun j => (k2ScT i j).eval (fun | 0 => ab 0 | 1 => symAddr 19 | _ => 0#64))
          (symAddr 19) 0#64 (KyberSampleKeccak.shake128InitState rho i 2) (KyberSampleKeccak.shake128InitState rho i 3)))
        rs [.init (ab 0) .full stack96, .init (symAddr 19) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop 95
      (k1Cfg.exitParams.map (KParamSpec.eval (fun j => (k1ScT i j).eval (fun | 0 => ab 0 | 1 => symAddr 19 | _ => 0#64))
        (symAddr 19) 192#64 A0 A1))
      rs [.init (ab 0) .full stackK1, .init (symAddr 19) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun | 0 => ab 0 | 1 => symAddr 19 | _ => 0#64
  let r0 := dup2x64 (lane64 (word128OfBytesLE rho 0) ⟨0, by decide⟩)
  let r1 := dup2x64 (lane64 (word128OfBytesLE rho 0) ⟨1, by decide⟩)
  let r2 := dup2x64 (lane64 (word128OfBytesLE rho 16) ⟨0, by decide⟩)
  let r3 := dup2x64 (lane64 (word128OfBytesLE rho 16) ⟨1, by decide⟩)
  let insI := simdIns8 0#128 0 ((BitVec.ofNat 64 i).truncate 8)
  let c16_95 : List (Nat × BitVec 128) :=
    [ (192, 0x000000000000000000000000001f0300#128), (208, 0x000000000000000000000000001f0200#128),
      (304, 0xffffffffffffffffffffffffff0000ff#128), (320, r3), (336, r2), (352, r1), (368, r0), (2528, insI) ]
  have hRd : ∀ w off ev, mkLogRd c16_95 [] 0 w off = some ev →
      off + w.bytes ≤ 34800 ∧ Val.decodeLE w ((stackK1.drop off).take w.bytes) = ev.eval bases := by
    refine mkLogRd_sound ?_ (fun _ h => by cases h)
    intro p hp; simp only [c16_95, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by omega, hCacheK1.slot192⟩
    · exact ⟨by omega, hCacheK1.slot208⟩
    · exact ⟨by omega, hCacheK1.slot304⟩
    · exact ⟨by omega, hCacheK1.slot320⟩
    · exact ⟨by omega, hCacheK1.slot336⟩
    · exact ⟨by omega, hCacheK1.slot352⟩
    · exact ⟨by omega, hCacheK1.slot368⟩
    · exact ⟨by omega, hSlot2528K1⟩
  have hSc1 : k1ScTW (BitVec.ofNat 64 i) = k1ScT i := by funext j; match j with | 2 | 3 | 4 | 5 | 6 | 8 | 9 | 10 | 11 => rfl | 0 | 1 | 7 | _ + 12 => rfl
  have hSc2 : k2ScTV (BitVec.ofNat 64 i) = k2ScT i := by funext j; match j with | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl | 0 | 1 | _ + 11 => rfl
  rw [← kParam_map_eval_exit bases (rcPtr := symAddr 19) rfl (k1ScT i) A0 A1 k1Cfg.exitParams (by decide), ← hSc1]
  refine bufReaches_logChain_of_summary (bases := bases) (stack0 := stackK1)
    (mTail := [.init (symAddr 19) .discarded keccakRcAtom.bytes])
    hAlign hCacheK1.len (rowSymMap_sound (ab 0) symAddr) (b88AllocaMap_sound bases ab rfl)
    hRd (fun _ _ _ _ h => by cases h) (b95_check (BitVec.ofNat 64 i) r0 r1 r2 r3 insI (dualLane A0 A1)) ?_
  intro wl stack96 hStEq hLen96 hVal h16 _ hWr hPres
  have hInitEq : initRawLaneW r3 r2 r1 r0 (b95RawLane4 i) (b95RawLane5 i) = initRawLane rho (b95RawLane4 i) (b95RawLane5 i) := rfl
  rw [hSc2, show k2Cfg.inParams.map (kParamToTValWith (k2ScT i) _) =
        k2Cfg.inParams.map (kParamToTVal (k2ScT i) (KyberSampleKeccak.shake128InitState rho i 2)
          (KyberSampleKeccak.shake128InitState rho i 3)) from
      hInitEq ▸ kParamToTValWith_eq_init (k2ScT i) rho i 2 3 (b95RawLane4 i) (b95RawLane5 i)
        (b95_lane4_eq rho hi) (b95_lane5_eq rho hi) k2Cfg.inParams (by decide)]
  have hK2Eq : (k2Cfg.inParams.map (kParamToTVal (k2ScT i) (KyberSampleKeccak.shake128InitState rho i 2)
        (KyberSampleKeccak.shake128InitState rho i 3))) =
      k2Cfg.inParams.map (kParamToTValWith (k2ScT i) (dualLane (KyberSampleKeccak.shake128InitState rho i 2)
        (KyberSampleKeccak.shake128InitState rho i 3))) :=
    List.map_congr_left fun p _ => by cases p <;> rfl
  rw [hK2Eq, kParam_map_eval_in bases (rcPtr := symAddr 19) rfl (k2ScT i)]
  simp only [List.map_cons, List.cons.injEq, Bool.and_eq_true] at h16 hWr
  rcases h16 with ⟨hLk1568, hLk1600, hLk1984, hB95Map⟩
  have hSpK2 : SpillsHold (KyberSampleKeccak.shake128InitState rho i 2) (KyberSampleKeccak.shake128InitState rho i 3) k2Cfg.inSpills stack96 := by
    subst hStEq; intro p hp
    simp only [k2Cfg, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rw [(wlog_get16 (by rw [hCacheK1.len]; exact hVal) hLk1568).2, ← hw_lane_zero rho i 2 3 7 (by omega) (by omega) (by omega)]
    · rw [(wlog_get16 (by rw [hCacheK1.len]; exact hVal) hLk1600).2, ← hw_lane_zero rho i 2 3 9 (by omega) (by omega) (by omega)]
    · rw [(wlog_get16 (by rw [hCacheK1.len]; exact hVal) hLk1984).2]
      change Val.encodeLE .w128 (.v128 (b95RawLane4 i)) = _; rw [b95_lane4_eq rho hi]
  have hA01Sp96 : SpillsHold A0 A1 a01Spills stack96 := by
    subst hStEq
    exact spillsHold_merge_wlog16 hCacheK1.len hVal hExSpK1 hWr.2 (by decide) hB95Map (by decide)
  refine hCont stack96 hLen96 hSpK2 hA01Sp96 fun idx hIdx hOut => hPres idx hIdx fun o ho => ?_
  have := List.all_eq_true.mp hWr.1 o ho
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this; omega

/-- Call-free Tier-1 `BufReaches` island `b91 → K1 → b95 → K2 → b99` for row `i < 4`:
    computes `A0/A1 = keccakF1600 (initState rho i 0/1)`, spills `a01Spills`, initializes pair `(2, 3)`,
    computes `A2/A3 = keccakF1600 (initState rho i 2/3)`, and enters `b99`. -/
private theorem step_b91_b99_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rho stack1 : List (BitVec 8)}
    {i : Nat} {rs : RegEnv}
    (hAlign : (ab 0).toNat % 16 = 0)
    (hi : i < 4)
    (hCache : KyberDecSetupCache (ab 0) rho stack1)
    (hSpK1 : SpillsHold (KyberSampleKeccak.shake128InitState rho i 0) (KyberSampleKeccak.shake128InitState rho i 1) k1Cfg.inSpills stack1)
    (hSlot2528 : (stack1.drop 2528).take 16 = Val.encodeLE .w128 (.v128 (simdIns8 0#128 0 ((BitVec.ofNat 64 i).truncate 8))))
    (hCont : ∀ stack2 : List (BitVec 8),
      KyberDecSetupCache (ab 0) rho stack2 →
      SpillsHold (keccakF1600 (KyberSampleKeccak.shake128InitState rho i 0))
                 (keccakF1600 (KyberSampleKeccak.shake128InitState rho i 1)) a01Spills stack2 →
      SpillsHold (keccakF1600 (KyberSampleKeccak.shake128InitState rho i 2))
                 (keccakF1600 (KyberSampleKeccak.shake128InitState rho i 3)) k2Cfg.exitSpills stack2 →
      (∀ idx < 34800, idx < 416 ∨ 2560 ≤ idx → stack2[idx]? = stack1[idx]?) →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop 99
        (k2Cfg.exitParams.map (KParamSpec.eval (fun j => (k2ScT i j).eval (fun | 0 => ab 0 | 1 => symAddr 19 | _ => 0#64))
          (symAddr 19) 192#64
          (keccakF1600 (KyberSampleKeccak.shake128InitState rho i 2))
          (keccakF1600 (KyberSampleKeccak.shake128InitState rho i 3))))
        rs [.init (ab 0) .full stack2, .init (symAddr 19) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop 91
      (k1Cfg.inParams.map (KParamSpec.eval (fun j => (k1ScT i j).eval (fun | 0 => ab 0 | 1 => symAddr 19 | _ => 0#64))
        (symAddr 19) 0#64 (KyberSampleKeccak.shake128InitState rho i 0) (KyberSampleKeccak.shake128InitState rho i 1)))
      rs [.init (ab 0) .full stack1, .init (symAddr 19) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  refine step_keccak24_of_check k1_check hCache.len hSpK1 ?_
  intro stackK1 hLenK1 hPresK1 hExSpK1
  have hK1PresOut := (offsAllInSample16_preserves (by decide : offsAllInSample16 k1Cfg.writtenOffs = true) hPresK1).2
  have hCacheK1 : KyberDecSetupCache (ab 0) rho stackK1 :=
    setupCache_preserved hCache hLenK1 fun idx hLt _ => hK1PresOut idx (by omega) (by omega)
  have hSlot2528K1 : (stackK1.drop 2528).take 16 =
      Val.encodeLE .w128 (.v128 (simdIns8 0#128 0 ((BitVec.ofNat 64 i).truncate 8))) := by
    rw [← hSlot2528]
    exact slice_eq_of_getElem?_eq' fun k hk => hPresK1 (2528 + k) (by omega)
      (offsDisjointFrom16_sound (by decide : offsDisjointFrom16 k1Cfg.writtenOffs 2528 2544 = true) (by omega) (by omega))
  refine step_b95_buf hAlign hi hCacheK1 hExSpK1 hSlot2528K1 ?_
  intro stack96 hLen96 hSpK2 hA01Sp96 hPres96Out
  refine step_keccak24_of_check k2_check hLen96 hSpK2 ?_
  intro stack2 hLen2 hPresK2 hExSpK2
  have hK2PresOut := (offsAllInSample16_preserves (by decide : offsAllInSample16 k2Cfg.writtenOffs = true) hPresK2).2
  refine hCont stack2 ?_ ?_ hExSpK2 ?_
  · exact setupCache_preserved hCacheK1 hLen2 fun idx hLt _ => by
      rw [hK2PresOut idx (by omega) (by omega), hPres96Out idx (by omega) (by omega)]
  · exact spillsHold_of_disjoint16 hA01Sp96 (by decide : spillsDisjointFrom16 a01Spills k2Cfg.writtenOffs = true)
      (by decide) hPresK2
  · intro idx hIdx hOut
    rw [hK2PresOut idx hIdx hOut, hPres96Out idx hIdx hOut, hK1PresOut idx hIdx hOut]

private def b99A23 : List (Nat × Nat) :=
  a23Spills.filter fun p => !(k2Cfg.exitSpills.any fun q => q.1 == p.1)

private def b99OutVars : List VarId :=
  [47, 131, 130, 129, 128, 127, 126, 125, 124, 123, 122, 25, 11, 45, 13, 53,
   39, 37, 7, 5, 19, 21, 50, 41, 31, 23, 29, 27, 3, 1, 33, 15, 43, 9, 35]

private def evalB99Split (a : BitVec 64) (st : List (BitVec 8)) (vi : BitVec 64) (fA01 fA23 : Nat → BitVec 128) :
    Option (List ExtVal × List (Option (BitVec 128)) × Bool ×
            List ExtVal × Option ExtVal × BitVec 64 × Nat × Dfrac × Option (List (BitVec 8)) × Bool) :=
  let sargs0 := k2Cfg.exitParams.map (kParamToTValWith (k2ScTV vi) fA23)
  if MlKemV5SymEngine.extEnvAllExact sargs0 then
    match stepLogOpsLoc rowSymMap b88AllocaMap (mkLogRd []) ((blkOpsAt 99).take 60) sargs0.reverse [] with
    | some (senv1, wl1) =>
      let cArgs := [25, 34, 32].map (getSVal senv1)
      if MlKemV5SymEngine.extEnvAllExact cArgs then
        let ebMid : ExtBuf :=
          { base := a, len := 34800, dq := .full, constBytes := some st, readConst := false,
            slots := mkC16 (a01Spills.map (fun p => (p.1, fA01 p.2))), clobbered := [] }
        match stepExtOpsFast extCfgAlignAny (symMapOfBase rowSymMap) (allocaMapOfBase b88AllocaMap)
            ((blkOpsAt 99).drop 61) (.ptr 0 31880 :: senv1) [ebMid] with
        | some (senv2, [ebPost]) =>
          let oArgs := b99OutVars.map (extEnvGet senv2)
          let w1 := wlogWritten8 wl1
          let w2 := clobTo8 ebPost.clobbered
          if MlKemV5SymEngine.extEnvAllExact oArgs then
            some (cArgs, b99A23.map (fun p => lookupWlog16 wl1 p.1),
                  w1.all (fun o => Nat.ble 416 o && Nat.ble (o + 8) 2560) &&
                    spillsDisjointFrom8 a01Spills w1 && spillsDisjointFrom8 k2Cfg.exitSpills w1,
                  oArgs, lookupSlot 1696 .w128 ebPost.slots,
                  ebPost.base, ebPost.len, ebPost.dq, ebPost.constBytes,
                  w2.all (fun o => o == 1696 || o == 1704) &&
                    spillsDisjointFrom8 a01RateSpills w2 && spillsDisjointFrom8 a23Spills w2)
          else none
        | _ => none
      else none
    | none => none
  else none

section
set_option maxRecDepth 16384
private theorem b99_check (a : BitVec 64) (st : List (BitVec 8)) (vi : BitVec 64) (fA01 fA23 : Nat → BitVec 128) :
    evalB99Split a st vi fA01 fA23 =
    some ([.ptr 0 31880, .val (.int .w64 0#64), .val (.int .w64 712#64)],
          b99A23.map (fun p => some (fA23 p.2)), true,
          k3Cfg.inParams.map (kParamToTValWith (k2ScTV vi) fA01),
          some (.val (.v128 (fA01 4))), a, 34800, .full, some st, true) := by rfl
end

/-- Step `b99` (`memset(31880, 0, 712)` + spill `A2/A3` into `a23Spills` + reload `A0/A1` → `b100` `K3`).
    Abstract over `A0..A3` so `whnf` never unfolds `keccakF1600`. -/
private theorem step_b99
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {rho stack2 : List (BitVec 8)} {A0 A1 A2 A3 : KeccakState} {i : Nat} {regs : RegEnv} {F : SepProp}
    (hCalls : KyberDecSampleCallsOk envCtx)
    (hAlign : (ab 0).toNat % 16 = 0)
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hCache : KyberDecSetupCache (ab 0) rho stack2)
    (hA01 : SpillsHold A0 A1 a01Spills stack2)
    (hExK2 : SpillsHold A2 A3 k2Cfg.exitSpills stack2)
    (hCont : ∀ stack3 : List (BitVec 8),
      KyberDecSetupCache (ab 0) rho stack3 →
      SpillsHold A0 A1 a01RateSpills stack3 →
      SpillsHold A2 A3 a23Spills stack3 →
      SpillsHold A0 A1 k3Cfg.inSpills stack3 →
      (∀ idx < 34800, (idx < 416 ∨ 2560 ≤ idx) → (idx < 31880 ∨ 32592 ≤ idx) → stack3[idx]? = stack2[idx]?) →
      (ptsTo (ab 0) .full stack3 ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
          post tailPost 100
          (k3Cfg.inParams.map (KParamSpec.eval (fun j => (k2ScT i j).eval (fun | 0 => ab 0 | 1 => envCtx.symAddr 19 | _ => 0#64))
            (envCtx.symAddr 19) 0#64 A0 A1)) regs) :
    (ptsTo (ab 0) .full stack2 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
        post tailPost 99
        (k2Cfg.exitParams.map (KParamSpec.eval (fun j => (k2ScT i j).eval (fun | 0 => ab 0 | 1 => envCtx.symAddr 19 | _ => 0#64))
          (envCtx.symAddr 19) 192#64 A2 A3)) regs := by
  let bases : Nat → BitVec 64 := fun | 0 => ab 0 | 1 => envCtx.symAddr 19 | _ => 0#64
  obtain ⟨blk99, hBlk99, hB99Split, hB99Term⟩ := blk_splitCall_of_check
    (fn := mlkemV5KyberDec_l1) (bid := 99) (callIdx := 60) (callOp := .call 0 1 [25, 34, 32])
    (term := .br 100 b99OutVars) (by decide)
  have hOps99 : blk99.ops = blkOpsAt 99 := by simp [blkOpsAt, hBlk99]
  refine arm64WpPromotedBlock_step_blk hBlk99 ?_
  rw [hB99Split, hB99Term, hOps99, List.map_append, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append]
  have hSym := rowSymMap_sound (ab 0) envCtx.symAddr
  have hAlloca := b88AllocaMap_sound bases ab rfl
  have hScEq : k2ScTV (BitVec.ofNat 64 i) = k2ScT i := funext fun j => by
    match j with | 2|3|4|5|6|7|8|9|10 => rfl | 0|1|_ + 11 => rfl
  have hIn99 := kParam_map_eval_exit bases (rcPtr := envCtx.symAddr 19) rfl (k2ScTV (BitVec.ofNat 64 i)) A2 A3 k2Cfg.exitParams (by decide)
  dsimp only [bases] at hIn99
  rw [← hScEq, ← hIn99, ← List.map_reverse]
  have hEval := b99_check (ab 0) [] (BitVec.ofNat 64 i) (dualLane A0 A1) (dualLane A2 A3)
  -- Unpack pre-call (stepLog) first, then instantiate post-call on stMid!
  unfold evalB99Split at hEval; dsimp only at hEval
  split at hEval; swap; cases hEval
  rename_i hEx0
  cases hS1 : stepLogOpsLoc rowSymMap b88AllocaMap (mkLogRd []) ((blkOpsAt 99).take 60)
      (k2Cfg.exitParams.map (kParamToTValWith (k2ScTV (BitVec.ofNat 64 i)) (dualLane A2 A3))).reverse [] with
  | none => rw [hS1] at hEval; cases hEval
  | some r1 =>
    rcases r1 with ⟨senv1, wl1⟩; rw [hS1] at hEval; dsimp only at hEval
    split at hEval; swap; cases hEval
    rename_i hExCall
    have hPrePack : [25, 34, 32].map (getSVal senv1) = [.ptr 0 31880, .val (.int .w64 0#64), .val (.int .w64 712#64)] ∧
        b99A23.map (fun p => lookupWlog16 wl1 p.1) = b99A23.map (fun p => some (dualLane A2 A3 p.2)) ∧
        ((wlogWritten8 wl1).all (fun o => Nat.ble 416 o && Nat.ble (o + 8) 2560) &&
          spillsDisjointFrom8 a01Spills (wlogWritten8 wl1) && spillsDisjointFrom8 k2Cfg.exitSpills (wlogWritten8 wl1)) = true := by
      cases hP : stepExtOpsFast extCfgAlignAny (symMapOfBase rowSymMap) (allocaMapOfBase b88AllocaMap)
          ((blkOpsAt 99).drop 61) (.ptr 0 31880 :: senv1) _ with
      | none => rw [hP] at hEval; cases hEval
      | some r2 =>
        rcases r2 with ⟨s2, bs2⟩; rw [hP] at hEval
        cases bs2 with | nil => cases hEval | cons eb2 t2 => cases t2 with | cons _ _ => cases hEval | nil =>
          dsimp only at hEval; split at hEval; swap; cases hEval
          simp only [Option.some.injEq, Prod.mk.injEq] at hEval
          exact ⟨hEval.1, hEval.2.1, hEval.2.2.1⟩
    rcases hPrePack with ⟨hPreCall, hPreMap, hPreWrAll⟩
    simp only [Bool.and_eq_true] at hPreWrAll
    rcases hPreWrAll with ⟨⟨hPreWrBounds, hA01DisjPre⟩, hK2DisjPre⟩
    simp only [List.all_eq_true, Bool.and_eq_true, Nat.ble_eq] at hPreWrBounds
    change (ptsTo (bases 0) .full stack2 ∗ F) ⊢ _
    refine arm64WpFuncM_of_stepLogOpsLoc_nil (bases := bases) (stack0 := stack2) hAlign hCache.len hSym hAlloca
      (mkLogRd_sound (fun _ h => by cases h) (fun _ h => by cases h)) (fun _ _ _ _ h => by cases h)
      (extEnvAllExact_reverse hEx0) hS1 fun stPre hStPreEq hStPreLen hVal1 hStPrePres => ?_
    have hCallArgs : envGetList (senv1.map (ExtVal.eval bases)) [25, 34, 32] =
        [.int .w64 (ab 0 + BitVec.ofNat 64 31880), .int .w64 0#64, .int .w64 (BitVec.ofNat 64 712)] := by
      rw [envGetList_getSVal_eq bases senv1 [25, 34, 32] hExCall, hPreCall]; rfl
    refine arm64WpFuncM_call_memset_stack (off := 31880) (n := 712)
      hCalls.memset_ok hAb hStPreLen (by omega) hCallArgs ?_
    let stMid := updateBytes stPre 31880 (List.replicate 712 0#8)
    have hStMidLen : stMid.length = 34800 :=
      (updateBytes_length' stPre _ 31880 (by simp only [List.length_replicate, hStPreLen]; omega)).trans hStPreLen
    have hA01Pre : SpillsHold A0 A1 a01Spills stPre := spillsHold_of_disjoint8 hA01 hA01DisjPre (by decide) hStPrePres
    have hA01Mid : SpillsHold A0 A1 a01Spills stMid := by
      have hFit : a01Spills.all (fun p => p.1 + 16 ≤ 31880) = true := by decide
      simp only [List.all_eq_true, decide_eq_true_eq] at hFit
      exact spillsHold_preserved hA01Pre fun p hp k hk =>
        updateBytes_getElem?_outside stPre _ 31880 (p.1 + k)
          (by simp only [List.length_replicate, hStPreLen]; omega)
          (by simp only [List.length_replicate]; have := hFit p hp; omega)
    have hA23Pre : SpillsHold A2 A3 a23Spills stPre := by
      rw [hStPreEq]
      exact spillsHold_merge_wlog16 (bases := bases) (spOld := k2Cfg.exitSpills) (spNew := b99A23) (spAll := a23Spills)
        hCache.len hVal1 hExK2 hK2DisjPre (by decide)
        (by simpa [List.map_map] using hPreMap) (by decide)
    -- Post-call (62 ops, via MlKemV5SymEngine.arm64WpFuncM_of_stepExtOpsFast_rel)
    have hPostEval := b99_check (ab 0) stMid (BitVec.ofNat 64 i) (dualLane A0 A1) (dualLane A2 A3)
    unfold evalB99Split at hPostEval; dsimp only at hPostEval
    simp only [hEx0, ↓reduceIte, hS1] at hPostEval
    simp only [hExCall, ↓reduceIte] at hPostEval
    let ebMid : ExtBuf :=
      { base := ab 0, len := 34800, dq := .full, constBytes := some stMid, readConst := false,
        slots := mkC16 (a01Spills.map (fun p => (p.1, dualLane A0 A1 p.2))), clobbered := [] }
    cases hS2 : stepExtOpsFast extCfgAlignAny (symMapOfBase rowSymMap) (allocaMapOfBase b88AllocaMap)
        ((blkOpsAt 99).drop 61) (.ptr 0 31880 :: senv1) [ebMid] with
    | none => rw [hS2] at hPostEval; cases hPostEval
    | some r2 =>
      rcases r2 with ⟨senv2, ebs2⟩; rw [hS2] at hPostEval
      cases ebs2 with
      | nil => cases hPostEval
      | cons ebPost t2 =>
        cases t2 with
        | cons _ _ => cases hPostEval
        | nil =>
          dsimp only at hPostEval
          split at hPostEval; swap; cases hPostEval
          rename_i hExOut
          simp only [Option.some.injEq, Prod.mk.injEq] at hPostEval
          rcases hPostEval with ⟨_, _, _, hB100ArgsT, hPost16, hPostBase, hPostLen, hPostDq, hPostCb, hPostWrAll⟩
          simp only [Bool.and_eq_true] at hPostWrAll
          rcases hPostWrAll with ⟨⟨hPostWrBounds, hA01RateDisjPost⟩, hA23DisjPost⟩
          simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hPostWrBounds
          have hMatchMid : ExtBufsMatch bases [ebMid] [.init (ab 0) .full stMid] := by
            have hFit : a01Spills.all (fun p => p.1 + 16 ≤ 34800) = true := by decide
            simp only [List.all_eq_true, decide_eq_true_eq] at hFit
            refine extBufsMatch_cons ?_ (extBufsMatch_nil bases)
            have hM := ExtBuf.Matches.init_slots (bases := bases) (base := ab 0) (dq := .full) (bs := stMid)
              (slots := mkC16 (a01Spills.map fun p => (p.1, dualLane A0 A1 p.2))) (by omega)
              (fun off w ev hMem => by
                simp only [mkC16, List.mem_map] at hMem
                rcases hMem with ⟨⟨q1, q2⟩, ⟨⟨po, pl⟩, hp, hEq⟩, hEq2⟩
                cases hEq; cases hEq2
                exact ⟨by change po + 16 ≤ stMid.length; have := hFit (po, pl) hp; omega,
                       by rw [hA01Mid (po, pl) hp, Val.decodeLE_encodeLE (w := .w128) (v := .v128 (dualLane A0 A1 pl)) rfl]; rfl⟩)
              (keepOrig := true)
            simp only [hStMidLen, ↓reduceIte] at hM; exact hM
          rw [show (ptsTo (ab 0) .full stMid ∗ F) = interpBufMem arm64V4Arch.logic [.init (ab 0) .full stMid] ∗ F by
            simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm]
          rw [show ((blkOpsAt 99).drop 61).map PromotedOp.orig = ((blkOpsAt 99).drop 61).map PromotedOp.orig ++ [] by simp]
          refine MlKemV5SymEngine.arm64WpFuncM_of_stepExtOpsFast_rel (bases := bases) (m := [.init (ab 0) .full stMid])
            (fun _ => hAlign) (fun j eb h => by cases j with | zero => simp [ebMid] at h; subst h; rfl | succ _ => simp at h)
            (symMapOfBase_eval_sound hSym) (allocaMapOfBase_eval_sound hAlloca) hS2
            (.cons rfl (extEnvMatches_map_eval_any bases senv1)) hMatchMid fun env2 m2 hEnv2 hMatch2 => ?_
          simp only [evalPromotedOps, evalPromotedTerm, arm64WpFuncM_ret]
          obtain ⟨c2, r2, rfl, hM2, hNil2⟩ := extBufsMatch_cons_elim hMatch2
          rw [extBufsMatch_nil_elim hNil2]
          rcases hM2 with ⟨stack3, hCellEq, hSt3Len, hBnd3, hPres3Raw, hCh3, hSl3⟩
          rw [hPostBase, hPostDq] at hCellEq; rw [hPostLen] at hSt3Len
          subst hCellEq
          rw [show interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack3] = ptsTo (ab 0) .full stack3 by
            simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm]
          have hSt3Pres : ∀ idx < 34800, (∀ o ∈ clobTo8 ebPost.clobbered, idx < o ∨ o + 8 ≤ idx) → stack3[idx]? = stMid[idx]? := by
            intro idx hIdx hOut
            have h1 := hPres3Raw stMid idx 1 hPostCb (clobTo8_disjoint ebPost.clobbered hOut)
            have hAt := congrArg (fun xs => xs[0]?) h1
            simpa [List.getElem?_take_of_lt (show 0 < 1 by omega), List.getElem?_drop] using hAt
          have hB100Env : ExtEnvMatches bases (b99OutVars.map (extEnvGet senv2)) (envGetList env2 b99OutVars) := by
            have hMk : ∀ vs : List VarId, ExtEnvMatches bases (vs.map (extEnvGet senv2)) (envGetList env2 vs) := fun vs => by
              induction vs with | nil => exact .nil | cons v rest ih => exact .cons (extEnvGet_matches hEnv2 v) ih
            exact hMk b99OutVars
          have hOutEq := extEnvMatches_eq_map_eval hExOut hB100Env
          rw [hB100ArgsT] at hOutEq
          rw [hOutEq, kParam_map_eval_in bases (rcPtr := envCtx.symAddr 19) rfl, hScEq]
          refine hCont stack3 ?_ ?_ ?_ ?_ ?_
          · refine setupCache_preserved hCache hSt3Len fun idx hLt _ => ?_
            rw [hSt3Pres idx (by omega) (fun o ho => by rcases hPostWrBounds o ho with rfl | rfl <;> omega),
                updateBytes_getElem?_outside stPre _ 31880 idx
                  (by simp only [List.length_replicate, hStPreLen]; omega)
                  (by simp only [List.length_replicate]; omega),
                hStPrePres idx (by omega) (fun o ho => by have := hPreWrBounds o ho; omega)]
          · exact spillsHold_of_disjoint8 (fun p hp => hA01Mid p (List.mem_of_mem_filter hp)) hA01RateDisjPost (by decide) hSt3Pres
          · have hA23Mid : SpillsHold A2 A3 a23Spills stMid := by
              have hFit : a23Spills.all (fun p => p.1 + 16 ≤ 31880) = true := by decide
              simp only [List.all_eq_true, decide_eq_true_eq] at hFit
              exact spillsHold_preserved hA23Pre fun p hp k hk =>
                updateBytes_getElem?_outside stPre _ 31880 (p.1 + k)
                  (by simp only [List.length_replicate, hStPreLen]; omega)
                  (by simp only [List.length_replicate]; have := hFit p hp; omega)
            exact spillsHold_of_disjoint8 hA23Mid hA23DisjPost (by decide) hSt3Pres
          · intro p hp; simp only [k3Cfg, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
            exact (ExtBuf.Matches.get_slot128 (bases := bases) (eb := ebPost) (base := ab 0) (dq := .full) (bs := stack3)
              ⟨stack3, by rw [hPostBase, hPostDq], by rw [hPostLen]; exact hSt3Len, hBnd3, hPres3Raw, hCh3, hSl3⟩ hPost16).2
          · intro idx hIdx hOut1 hOut2
            rw [hSt3Pres idx hIdx (fun o ho => by rcases hPostWrBounds o ho with rfl | rfl <;> omega),
                updateBytes_getElem?_outside stPre _ 31880 idx
                  (by simp only [List.length_replicate, hStPreLen]; omega)
                  (by simp only [List.length_replicate]; omega),
                hStPrePres idx hIdx (fun o ho => by have := hPreWrBounds o ho; omega)]


private def c23Spills : List (Nat × Nat) :=
  [(1184, 20), (1248, 0), (1312, 21), (1808, 22), (1840, 17), (1856, 12), (1872, 18), (2000, 15),
   (2016, 16), (2032, 7), (2048, 8), (2096, 11), (2128, 23), (2192, 2), (2240, 10), (2256, 1),
   (2336, 3), (2352, 5), (2368, 13), (2384, 19), (2400, 6), (2416, 14), (2448, 24), (2496, 9),
   (2512, 4)]

private def lane21Expected8 (f : Nat → BitVec 128) (isHi : Bool) : List (Option TVal) :=
  (List.range 10).flatMap (fun k =>
    let z := if isHi then simdZip2_2d (f (2 * k)) (f (2 * k + 1)) else simdZip1_2d (f (2 * k)) (f (2 * k + 1))
    [some (.val (.int .w64 (lane64 z 0))), some (.val (.int .w64 (lane64 z 1)))]) ++
  [some (.val (.int .w64 (if isHi then ((lane64 (f 20) 1).zeroExtend 128).truncate 64 else (f 20).truncate 64)))]

private def lane21Offs (base : Nat) : List Nat :=
  (List.range 21).map (fun k => base + 8 * k)

private theorem flatMap_pair_length {α : Type} (g : Nat → α × α) :
    ∀ n : Nat, ((List.range n).flatMap fun j => [(g j).1, (g j).2]).length = 2 * n
  | 0 => rfl
  | n + 1 => by simp [List.range_succ, flatMap_pair_length g n]; omega

private theorem flatMap_pair_getElem? {α : Type} (g : Nat → α × α) :
    ∀ (n k : Nat), k < 2 * n →
      ((List.range n).flatMap fun j => [(g j).1, (g j).2])[k]? =
        some (if k % 2 = 0 then (g (k / 2)).1 else (g (k / 2)).2)
  | 0, _, hk => by omega
  | n + 1, k, hk => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hLt : k < 2 * n
    · rw [List.getElem?_append_left (by rw [flatMap_pair_length]; exact hLt)]
      exact flatMap_pair_getElem? g n k hLt
    · rw [List.getElem?_append_right (by rw [flatMap_pair_length]; omega), flatMap_pair_length]
      have hSub : k - 2 * n = 0 ∨ k - 2 * n = 1 := by omega
      rcases hSub with h0 | h1
      · have hE : k = 2 * n := by omega
        subst hE; simp [show 2 * n / 2 = n by omega]
      · have hO : k = 2 * n + 1 := by omega
        subst hO; simp [show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega]

private theorem lane20Expected8_getElem?_join (s0 s1 : KeccakState) (isHi : Bool) {k : Nat} (hk : k < 20) :
    (((List.range 10).flatMap fun j =>
        let z := if isHi then simdZip2_2d (dualLane s0 s1 (2 * j)) (dualLane s0 s1 (2 * j + 1))
                 else simdZip1_2d (dualLane s0 s1 (2 * j)) (dualLane s0 s1 (2 * j + 1))
        [some (ExtVal.val (.int .w64 (lane64 z 0))), some (ExtVal.val (.int .w64 (lane64 z 1)))])[k]?).join =
      some (.val (.int .w64 ((if isHi then s1 else s0).getD k 0#64))) := by
  let g : Nat → Option TVal × Option TVal := fun j =>
    let z := if isHi then simdZip2_2d (dualLane s0 s1 (2 * j)) (dualLane s0 s1 (2 * j + 1))
             else simdZip1_2d (dualLane s0 s1 (2 * j)) (dualLane s0 s1 (2 * j + 1))
    (some (.val (.int .w64 (lane64 z 0))), some (.val (.int .w64 (lane64 z 1))))
  have hAt := flatMap_pair_getElem? g 10 k (by omega)
  change (((List.range 10).flatMap fun j => [(g j).1, (g j).2])[k]?).join = _
  rw [hAt]
  by_cases hEven : k % 2 = 0
  · simp only [hEven, ↓reduceIte, Option.join, g]
    have h2 : 2 * (k / 2) = k := by omega
    cases isHi <;> simp [h2]
  · simp only [hEven, ↓reduceIte, Option.join, g]
    have h2 : 2 * (k / 2) + 1 = k := by omega
    cases isHi <;> simp [h2]

private theorem slice168_of_lane21Expected8
    {bases : Nat → BitVec 64} {stack : List (BitVec 8)} {lk : Nat → Option ExtVal}
    {base : Nat} {s0 s1 : KeccakState} {isHi : Bool}
    (hLen : stack.length = 34800) (hFit : base + 168 ≤ 34800)
    (hC8 : ∀ off sv, lk off = some sv →
      True ∧ off + 8 ≤ 34800 ∧
      ∃ w : BitVec 64, sv.eval bases = .int .w64 w ∧
        (stack.drop off).take 8 = Val.encodeLE .w64 (.int .w64 w))
    (hMap : (lane21Offs base).map lk = lane21Expected8 (dualLane s0 s1) isHi) :
    (stack.drop base).take 168 = keccakExtractRate 21 (if isHi then s1 else s0) := by
  have hGet : ∀ k < 21,
      lk (base + 8 * k) = (lane21Expected8 (dualLane s0 s1) isHi)[k]?.join := by
    intro k hk
    have hAt := congrArg (fun l => l[k]?) hMap
    rw [List.getElem?_map, show (lane21Offs base)[k]? = some (base + 8 * k) by
      simp [lane21Offs, hk]] at hAt
    simpa using congrArg Option.join hAt
  refine slice168_of_lanes21 hLen hFit fun k hk => ?_
  have hLk := hGet k hk
  have hItem : ∀ k < 21,
      (lane21Expected8 (dualLane s0 s1) isHi)[k]?.join =
        some (.val (.int .w64 ((if isHi then s1 else s0).getD k 0#64))) := by
    intro k hk
    unfold lane21Expected8
    have hL20 : ((List.range 10).flatMap fun j =>
        let z := if isHi then simdZip2_2d (dualLane s0 s1 (2 * j)) (dualLane s0 s1 (2 * j + 1))
                 else simdZip1_2d (dualLane s0 s1 (2 * j)) (dualLane s0 s1 (2 * j + 1))
        [some (ExtVal.val (.int .w64 (lane64 z 0))), some (ExtVal.val (.int .w64 (lane64 z 1)))]).length = 20 := by
      let g : Nat → Option TVal × Option TVal := fun j =>
        let z := if isHi then simdZip2_2d (dualLane s0 s1 (2 * j)) (dualLane s0 s1 (2 * j + 1))
                 else simdZip1_2d (dualLane s0 s1 (2 * j)) (dualLane s0 s1 (2 * j + 1))
        (some (.val (.int .w64 (lane64 z 0))), some (.val (.int .w64 (lane64 z 1))))
      exact flatMap_pair_length g 10
    by_cases hk20 : k < 20
    · rw [List.getElem?_append_left (by omega)]
      exact lane20Expected8_getElem?_join s0 s1 isHi hk20
    · have hkEq : k = 20 := by omega
      subst hkEq
      rw [List.getElem?_append_right (by omega), hL20, Nat.sub_self]
      cases isHi
      · simp [dualLane_truncate64]
      · have hZE : ∀ x : BitVec 64, (x.zeroExtend 128).truncate 64 = x := fun x => by
          apply BitVec.eq_of_toNat_eq; simp
        simp [hZE]
  rw [hItem k hk] at hLk
  obtain ⟨_, _, w, hEv, hSl⟩ := hC8 _ _ hLk
  simp only [ExtVal.eval, Val.int.injEq, heq_eq_eq, true_and] at hEv
  rw [hSl, ← hEv, val_encodeLE_w64_eq_leBytes64]

private def b104NewSpills : List (Nat × Nat) :=
  b01Spills.filter fun p => !(k3Cfg.exitSpills.any fun q => q.1 == p.1)

private def b109NewSpills : List (Nat × Nat) :=
  c01Spills.filter fun p => !(k4Cfg.exitSpills.any fun q => q.1 == p.1)

private def b114NewSpills : List (Nat × Nat) :=
  b23Spills.filter fun p => !(k5Cfg.exitSpills.any fun q => q.1 == p.1)

section
set_option maxRecDepth 16384

private theorem b104_check (vi : BitVec 64) (fB : Nat → BitVec 128) :
    evalLogChainSummary mlkemV5KyberDec_l1 rowSymMap b88AllocaMap 1 104
      (k3Cfg.exitParams.map (kParamToTValWith (k2ScTV vi) fB))
      (mkLogRd (k3Cfg.exitSpills.map fun p => (p.1, fB p.2)))
      (b104NewSpills.map Prod.fst) []
      (fun w => w.all (fun o => (288 ≤ o && o + 8 ≤ 304) || (416 ≤ o && o + 8 ≤ 2560)) &&
        spillsDisjointFrom8 k3Cfg.exitSpills w && spillsDisjointFrom8 a01RateSpills w && spillsDisjointFrom8 a23Spills w) =
    some ⟨105, k4Cfg.inParams.map (kParamToTValWith (k2ScTV vi) fB),
          b104NewSpills.map (fun p => some (fB p.2)), [], true⟩ := by rfl_kernel

private theorem b109_check (vi : BitVec 64) (fC fA : Nat → BitVec 128) :
    evalLogChainSummary mlkemV5KyberDec_l1 rowSymMap b88AllocaMap 1 109
      (k4Cfg.exitParams.map (kParamToTValWith (k2ScTV vi) fC))
      (mkLogRd ((k4Cfg.exitSpills.map fun p => (p.1, fC p.2)) ++ (a23Spills.map fun p => (p.1, fA p.2))))
      ((b109NewSpills.map Prod.fst) ++ (k5Cfg.inSpills.map Prod.fst)) []
      (fun w => w.all (fun o => 416 ≤ o && o + 8 ≤ 2560) &&
        spillsDisjointFrom8 k4Cfg.exitSpills w && spillsDisjointFrom8 a01RateSpills w &&
        spillsDisjointFrom8 a23RateSpills w && spillsDisjointFrom8 b01Spills w) =
    some ⟨110, k5Cfg.inParams.map (kParamToTValWith (k2ScTV vi) fA),
          (b109NewSpills.map fun p => some (fC p.2)) ++ (k5Cfg.inSpills.map fun p => some (fA p.2)), [], true⟩ := by rfl_kernel

private theorem b114_check (vi : BitVec 64) (fB : Nat → BitVec 128) :
    evalLogChainSummary mlkemV5KyberDec_l1 rowSymMap b88AllocaMap 1 114
      (k5Cfg.exitParams.map (kParamToTValWith (k2ScTV vi) fB))
      (mkLogRd (k5Cfg.exitSpills.map fun p => (p.1, fB p.2)))
      ((b114NewSpills.map Prod.fst) ++ (k6Cfg.inSpills.map Prod.fst)) []
      (fun w => w.all (fun o => (272 ≤ o && o + 8 ≤ 288) || (416 ≤ o && o + 8 ≤ 2560)) &&
        spillsDisjointFrom8 k5Cfg.exitSpills w && spillsDisjointFrom8 a01RateSpills w &&
        spillsDisjointFrom8 a23RateSpills w && spillsDisjointFrom8 b01Spills w && spillsDisjointFrom8 c01Spills w) =
    some ⟨115, k6Cfg.inParams.map (kParamToTValWith (k6ScTV vi) fB),
          (b114NewSpills.map fun p => some (fB p.2)) ++ (k6Cfg.inSpills.map fun p => some (fB p.2)), [], true⟩ := by rfl_kernel

end

/-- Step `b104` (57 ops → `b105`): spills `B0/B1` into `b01Spills`, enters `K4` (`b105`). -/
private theorem step_b104_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {stack : List (BitVec 8)}
    {B0 B1 : KeccakState} {i : Nat} {rs : RegEnv}
    (hAlign : (ab 0).toNat % 16 = 0)
    (hLen : stack.length = 34800)
    (hExK3 : SpillsHold B0 B1 k3Cfg.exitSpills stack)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 34800 →
      SpillsHold B0 B1 b01Spills stack' →
      (∀ idx < 34800, (idx < 288 ∨ 304 ≤ idx) → (idx < 416 ∨ 2560 ≤ idx) → stack'[idx]? = stack[idx]?) →
      (∀ idx < 34800, (∀ p ∈ a01RateSpills, idx < p.1 ∨ p.1 + 16 ≤ idx) → True) →
      (∀ s0 s1, SpillsHold s0 s1 a01RateSpills stack → SpillsHold s0 s1 a01RateSpills stack') →
      (∀ s0 s1, SpillsHold s0 s1 a23Spills stack → SpillsHold s0 s1 a23Spills stack') →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop 105
        (k4Cfg.inParams.map (KParamSpec.eval (fun j => (k2ScT i j).eval (fun | 0 => ab 0 | 1 => symAddr 19 | _ => 0#64))
          (symAddr 19) 0#64 B0 B1))
        rs [.init (ab 0) .full stack', .init (symAddr 19) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop 104
      (k3Cfg.exitParams.map (KParamSpec.eval (fun j => (k2ScT i j).eval (fun | 0 => ab 0 | 1 => symAddr 19 | _ => 0#64))
        (symAddr 19) 192#64 B0 B1))
      rs [.init (ab 0) .full stack, .init (symAddr 19) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun | 0 => ab 0 | 1 => symAddr 19 | _ => 0#64
  have hScEq : k2ScTV (BitVec.ofNat 64 i) = k2ScT i := by funext j; match j with | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl | 0 | 1 | _ + 11 => rfl
  have hRd : ∀ w off ev, mkLogRd (k3Cfg.exitSpills.map fun p => (p.1, dualLane B0 B1 p.2)) [] 0 w off = some ev →
      off + w.bytes ≤ 34800 ∧ Val.decodeLE w ((stack.drop off).take w.bytes) = ev.eval bases := by
    have hF : k3Cfg.exitSpills.all (fun p => p.1 + 16 ≤ 34800) = true := by decide
    simp only [List.all_eq_true, decide_eq_true_eq] at hF
    refine mkLogRd_sound (fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact ⟨hF q hq, hExK3 q hq⟩) (fun _ h => by cases h)
  rw [← kParam_map_eval_exit bases (rcPtr := symAddr 19) rfl (k2ScT i) B0 B1 k3Cfg.exitParams (by decide), ← hScEq]
  refine bufReaches_logChain_of_summary (bases := bases) (stack0 := stack)
    (mTail := [.init (symAddr 19) .discarded keccakRcAtom.bytes])
    hAlign hLen (rowSymMap_sound (ab 0) symAddr) (b88AllocaMap_sound bases ab rfl)
    hRd (fun _ _ _ _ h => by cases h) (b104_check (BitVec.ofNat 64 i) (dualLane B0 B1)) ?_
  intro wl stack' hStEq hLen' hVal h16 _ hWr hPres
  rw [hScEq, kParam_map_eval_in bases (rcPtr := symAddr 19) rfl (k2ScT i) B0 B1 k4Cfg.inParams]
  simp only [Bool.and_eq_true] at hWr
  rcases hWr with ⟨⟨⟨hWrB, hDisjK3⟩, hDisjA01⟩, hDisjA23⟩
  have hB01 : SpillsHold B0 B1 b01Spills stack' := by
    subst hStEq; exact spillsHold_merge_wlog16 hLen hVal hExK3 hDisjK3 (by decide) h16 (by decide)
  refine hCont stack' hLen' hB01 (fun idx hIdx h1 h2 => hPres idx hIdx fun o ho => by
      have := List.all_eq_true.mp hWrB o ho; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
      rcases this with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
    (fun _ _ _ => trivial)
    (fun s0 s1 h => spillsHold_of_disjoint8 h hDisjA01 (by decide) hPres)
    (fun s0 s1 h => spillsHold_of_disjoint8 h hDisjA23 (by decide) hPres)

/-- Step `b109` (107 ops → `b110`): spills `C0/C1` into `c01Spills`, loads `A2/A3` into `K5` (`b110`). -/
private theorem step_b109_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {stack : List (BitVec 8)}
    {C0 C1 A2 A3 : KeccakState} {i : Nat} {rs : RegEnv}
    (hAlign : (ab 0).toNat % 16 = 0)
    (hLen : stack.length = 34800)
    (hExK4 : SpillsHold C0 C1 k4Cfg.exitSpills stack)
    (hA23 : SpillsHold A2 A3 a23Spills stack)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 34800 →
      SpillsHold C0 C1 c01Spills stack' →
      SpillsHold A2 A3 k5Cfg.inSpills stack' →
      (∀ idx < 34800, (idx < 416 ∨ 2560 ≤ idx) → stack'[idx]? = stack[idx]?) →
      (∀ s0 s1, SpillsHold s0 s1 a01RateSpills stack → SpillsHold s0 s1 a01RateSpills stack') →
      (∀ s0 s1, SpillsHold s0 s1 a23RateSpills stack → SpillsHold s0 s1 a23RateSpills stack') →
      (∀ s0 s1, SpillsHold s0 s1 b01Spills stack → SpillsHold s0 s1 b01Spills stack') →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop 110
        (k5Cfg.inParams.map (KParamSpec.eval (fun j => (k2ScT i j).eval (fun | 0 => ab 0 | 1 => symAddr 19 | _ => 0#64))
          (symAddr 19) 0#64 A2 A3))
        rs [.init (ab 0) .full stack', .init (symAddr 19) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop 109
      (k4Cfg.exitParams.map (KParamSpec.eval (fun j => (k2ScT i j).eval (fun | 0 => ab 0 | 1 => symAddr 19 | _ => 0#64))
        (symAddr 19) 192#64 C0 C1))
      rs [.init (ab 0) .full stack, .init (symAddr 19) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun | 0 => ab 0 | 1 => symAddr 19 | _ => 0#64
  have hScEq : k2ScTV (BitVec.ofNat 64 i) = k2ScT i := by funext j; match j with | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl | 0 | 1 | _ + 11 => rfl
  have hRd : ∀ w off ev, mkLogRd ((k4Cfg.exitSpills.map fun p => (p.1, dualLane C0 C1 p.2)) ++
        (a23Spills.map fun p => (p.1, dualLane A2 A3 p.2))) [] 0 w off = some ev →
      off + w.bytes ≤ 34800 ∧ Val.decodeLE w ((stack.drop off).take w.bytes) = ev.eval bases := by
    have hF1 : k4Cfg.exitSpills.all (fun p => p.1 + 16 ≤ 34800) = true := by decide
    have hF2 : a23Spills.all (fun p => p.1 + 16 ≤ 34800) = true := by decide
    simp only [List.all_eq_true, decide_eq_true_eq] at hF1 hF2
    refine mkLogRd_sound (fun p hp => by
      rcases List.mem_append.mp hp with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨q, hq, rfl⟩; exact ⟨hF1 q hq, hExK4 q hq⟩
      · rcases List.mem_map.mp h2 with ⟨q, hq, rfl⟩; exact ⟨hF2 q hq, hA23 q hq⟩) (fun _ h => by cases h)
  rw [← kParam_map_eval_exit bases (rcPtr := symAddr 19) rfl (k2ScT i) C0 C1 k4Cfg.exitParams (by decide), ← hScEq]
  refine bufReaches_logChain_of_summary (bases := bases) (stack0 := stack)
    (mTail := [.init (symAddr 19) .discarded keccakRcAtom.bytes])
    hAlign hLen (rowSymMap_sound (ab 0) symAddr) (b88AllocaMap_sound bases ab rfl)
    hRd (fun _ _ _ _ h => by cases h) (b109_check (BitVec.ofNat 64 i) (dualLane C0 C1) (dualLane A2 A3)) ?_
  intro wl stack' hStEq hLen' hVal h16 _ hWr hPres
  rw [hScEq, kParam_map_eval_in bases (rcPtr := symAddr 19) rfl (k2ScT i) A2 A3 k5Cfg.inParams]
  simp only [Bool.and_eq_true, List.map_append] at hWr h16
  rcases hWr with ⟨⟨⟨⟨hWrB, hDisjK4⟩, hDisjA01⟩, hDisjA23R⟩, hDisjB01⟩
  have h16S := List.append_inj h16 (by simp)
  have hC01 : SpillsHold C0 C1 c01Spills stack' := by
    subst hStEq; exact spillsHold_merge_wlog16 hLen hVal hExK4 hDisjK4 (by decide) h16S.1 (by decide)
  have hK5In : SpillsHold A2 A3 k5Cfg.inSpills stack' := by
    subst hStEq; exact spillsHold_of_wlog16 hLen hVal h16S.2
  refine hCont stack' hLen' hC01 hK5In (fun idx hIdx hOut => hPres idx hIdx fun o ho => by
      have := List.all_eq_true.mp hWrB o ho; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; omega)
    (fun s0 s1 h => spillsHold_of_disjoint8 h hDisjA01 (by decide) hPres)
    (fun s0 s1 h => spillsHold_of_disjoint8 h hDisjA23R (by decide) hPres)
    (fun s0 s1 h => spillsHold_of_disjoint8 h hDisjB01 (by decide) hPres)

/-- Step `b114` (76 ops → `b115`): spills `B2/B3` into `b23Spills`, enters `K6` (`b115`). -/
private theorem step_b114_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {stack : List (BitVec 8)}
    {B2 B3 : KeccakState} {i : Nat} {rs : RegEnv}
    (hAlign : (ab 0).toNat % 16 = 0)
    (hLen : stack.length = 34800)
    (hExK5 : SpillsHold B2 B3 k5Cfg.exitSpills stack)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 34800 →
      SpillsHold B2 B3 b23Spills stack' →
      SpillsHold B2 B3 k6Cfg.inSpills stack' →
      (∀ idx < 34800, (idx < 272 ∨ 288 ≤ idx) → (idx < 416 ∨ 2560 ≤ idx) → stack'[idx]? = stack[idx]?) →
      (∀ s0 s1, SpillsHold s0 s1 a01RateSpills stack → SpillsHold s0 s1 a01RateSpills stack') →
      (∀ s0 s1, SpillsHold s0 s1 a23RateSpills stack → SpillsHold s0 s1 a23RateSpills stack') →
      (∀ s0 s1, SpillsHold s0 s1 b01Spills stack → SpillsHold s0 s1 b01Spills stack') →
      (∀ s0 s1, SpillsHold s0 s1 c01Spills stack → SpillsHold s0 s1 c01Spills stack') →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop 115
        (k6Cfg.inParams.map (KParamSpec.eval (fun j => (k6ScT i j).eval (fun | 0 => ab 0 | 1 => symAddr 19 | _ => 0#64))
          (symAddr 19) 0#64 B2 B3))
        rs [.init (ab 0) .full stack', .init (symAddr 19) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop 114
      (k5Cfg.exitParams.map (KParamSpec.eval (fun j => (k2ScT i j).eval (fun | 0 => ab 0 | 1 => symAddr 19 | _ => 0#64))
        (symAddr 19) 192#64 B2 B3))
      rs [.init (ab 0) .full stack, .init (symAddr 19) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun | 0 => ab 0 | 1 => symAddr 19 | _ => 0#64
  have hSc2 : k2ScTV (BitVec.ofNat 64 i) = k2ScT i := by funext j; match j with | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl | 0 | 1 | _ + 11 => rfl
  have hSc6 : k6ScTV (BitVec.ofNat 64 i) = k6ScT i := by funext j; match j with | 2 | 3 | 4 | 5 | 6 | 9 | 10 | 11 | 12 => rfl | 0 | 1 | 7 | 8 | _ + 13 => rfl
  have hRd : ∀ w off ev, mkLogRd (k5Cfg.exitSpills.map fun p => (p.1, dualLane B2 B3 p.2)) [] 0 w off = some ev →
      off + w.bytes ≤ 34800 ∧ Val.decodeLE w ((stack.drop off).take w.bytes) = ev.eval bases := by
    have hF : k5Cfg.exitSpills.all (fun p => p.1 + 16 ≤ 34800) = true := by decide
    simp only [List.all_eq_true, decide_eq_true_eq] at hF
    refine mkLogRd_sound (fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact ⟨hF q hq, hExK5 q hq⟩) (fun _ h => by cases h)
  rw [← kParam_map_eval_exit bases (rcPtr := symAddr 19) rfl (k2ScT i) B2 B3 k5Cfg.exitParams (by decide), ← hSc2]
  refine bufReaches_logChain_of_summary (bases := bases) (stack0 := stack)
    (mTail := [.init (symAddr 19) .discarded keccakRcAtom.bytes])
    hAlign hLen (rowSymMap_sound (ab 0) symAddr) (b88AllocaMap_sound bases ab rfl)
    hRd (fun _ _ _ _ h => by cases h) (b114_check (BitVec.ofNat 64 i) (dualLane B2 B3)) ?_
  intro wl stack' hStEq hLen' hVal h16 _ hWr hPres
  rw [hSc6, kParam_map_eval_in bases (rcPtr := symAddr 19) rfl (k6ScT i) B2 B3 k6Cfg.inParams]
  simp only [Bool.and_eq_true, List.map_append] at hWr h16
  rcases hWr with ⟨⟨⟨⟨⟨hWrB, hDisjK5⟩, hDisjA01⟩, hDisjA23R⟩, hDisjB01⟩, hDisjC01⟩
  have h16S := List.append_inj h16 (by simp)
  have hB23 : SpillsHold B2 B3 b23Spills stack' := by
    subst hStEq; exact spillsHold_merge_wlog16 hLen hVal hExK5 hDisjK5 (by decide) h16S.1 (by decide)
  have hK6In : SpillsHold B2 B3 k6Cfg.inSpills stack' := by
    subst hStEq; exact spillsHold_of_wlog16 hLen hVal h16S.2
  refine hCont stack' hLen' hB23 hK6In (fun idx hIdx h1 h2 => hPres idx hIdx fun o ho => by
      have := List.all_eq_true.mp hWrB o ho; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
      rcases this with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
    (fun s0 s1 h => spillsHold_of_disjoint8 h hDisjA01 (by decide) hPres)
    (fun s0 s1 h => spillsHold_of_disjoint8 h hDisjA23R (by decide) hPres)
    (fun s0 s1 h => spillsHold_of_disjoint8 h hDisjB01 (by decide) hPres)
    (fun s0 s1 h => spillsHold_of_disjoint8 h hDisjC01 (by decide) hPres)

private def b128PTailT (vi : BitVec 64) (fC01 fC23 : Nat → BitVec 128) : List TVal :=
  [ .ptr 1 0, .ptr 0 28760, .ptr 0 4288, .ptr 0 28507, .ptr 0 28496, .ptr 0 34864,
    .val (.v128 (fC01 22)), .val (.v128 (fC01 0)), .val (.int .w64 vi),
    .ptr 0 26448, .val (.int .w64 256#64), .val (.int .w64 544#64),
    .val (.v128 (fC01 1)), .val (.v128 (fC23 12)), .val (.v128 (fC01 20)), .val (.v128 (fC01 17)),
    .val (.v128 (fC01 16)), .val (.v128 (fC23 20)), .val (.v128 (fC01 12)), .val (.v128 (fC23 13)),
    .val (.v128 (fC23 19)), .val (.v128 (fC01 18)), .val (.v128 (fC23 6)), .val (.v128 (fC01 2)) ]

private def b128PTail (ab0 rcPtr : BitVec 64) (i : Nat) (C0 C1 C2 C3 : KeccakState) : List Val :=
  (b128PTailT (BitVec.ofNat 64 i) (dualLane C0 C1) (dualLane C2 C3)).map
    (ExtVal.eval (fun | 0 => ab0 | 1 => rcPtr | _ => 0#64))

private def b123ArgsT (vi : BitVec 64) (fC01 fA23 fB23 fC23 : Nat → BitVec 128) : List TVal :=
  [ .val (.int .w64 (vi + 1#64)), .val (.int .w64 0#64), .ptr 0 30840, .ptr 1 0,
    .ptr 0 28760, .ptr 0 4288, .ptr 0 28507, .ptr 0 28496, .ptr 0 34864,
    .val (.v128 (fA23 11)), .val (.v128 (fC01 0)), .val (.v128 (fA23 2)),
    .val (.int .w64 vi), .ptr 0 26448, .val (.int .w64 256#64), .val (.int .w64 544#64),
    .val (.v128 (fC01 1)), .val (.v128 (fA23 9)), .val (.v128 (fA23 10)), .val (.v128 (fC01 20)),
    .val (.v128 (fA23 6)), .val (.v128 (fA23 3)), .val (.v128 (fC23 18)), .val (.v128 (fC23 2)),
    .val (.v128 (fC23 11)), .val (.v128 (fC01 17)), .val (.v128 (fC01 16)),
    .val (.v128 (simdZip1_2d (fA23 4) (fA23 5))), .val (.v128 (fB23 8)), .val (.v128 (fA23 8)),
    .val (.v128 (fC23 14)), .val (.v128 (fC23 19)), .val (.v128 (fC01 12)),
    .val (.v128 (simdZip1_2d (fA23 6) (fA23 7))), .val (.v128 (simdZip2_2d (fA23 0) (fA23 1))),
    .val (.v128 (fC23 3)), .val (.v128 (simdZip1_2d (fA23 8) (fA23 9))),
    .val (.v128 (fA23 5)), .val (.v128 (fC01 18)), .val (.v128 (fA23 4)),
    .val (.v128 (fC23 17)), .val (.v128 (fA23 7)), .val (.v128 (fC23 11)), .val (.v128 (fC01 2)) ]

private def lane20Expected8 (f : Nat → BitVec 128) (isHi : Bool) : List (Option TVal) :=
  (List.range 10).flatMap (fun k =>
    let z := if isHi then simdZip2_2d (f (2 * k)) (f (2 * k + 1)) else simdZip1_2d (f (2 * k)) (f (2 * k + 1))
    [some (.val (.int .w64 (lane64 z 0))), some (.val (.int .w64 (lane64 z 1)))])

private def lane20Offs (base : Nat) : List Nat :=
  (List.range 20).map (fun k => base + 8 * k)

private theorem slice168_of_20_and_last
    {stack : List (BitVec 8)}
    {base : Nat} {s0 s1 : KeccakState} {isHi : Bool}
    (hLen : stack.length = 34800) (hFit : base + 168 ≤ 34800)
    (h20 : ∀ k < 20, (stack.drop (base + 8 * k)).take 8 = leBytes64 ((if isHi then s1 else s0).getD k 0#64))
    (hLast : (stack.drop (base + 160)).take 8 = leBytes64 ((if isHi then s1 else s0).getD 20 0#64)) :
    (stack.drop base).take 168 = keccakExtractRate 21 (if isHi then s1 else s0) := by
  refine slice168_of_lanes21 hLen hFit fun k hk => ?_
  by_cases h20k : k < 20
  · exact h20 k h20k
  · have hk20 : k = 20 := by omega
    subst hk20; exact hLast

private theorem lanes20_of_expected
    {bases : Nat → BitVec 64} {stack : List (BitVec 8)} {lk : Nat → Option ExtVal}
    {base : Nat} {s0 s1 : KeccakState} {isHi : Bool}
    (hC8 : ∀ off sv, lk off = some sv →
      True ∧ off + 8 ≤ 34800 ∧
      ∃ w : BitVec 64, sv.eval bases = .int .w64 w ∧
        (stack.drop off).take 8 = Val.encodeLE .w64 (.int .w64 w))
    (hMap : (lane20Offs base).map lk = lane20Expected8 (dualLane s0 s1) isHi) :
    ∀ k < 20, (stack.drop (base + 8 * k)).take 8 = leBytes64 ((if isHi then s1 else s0).getD k 0#64) := by
  intro k hk
  have hAt := congrArg (fun l => l[k]?) hMap
  rw [List.getElem?_map, show (lane20Offs base)[k]? = some (base + 8 * k) by simp [lane20Offs, hk]] at hAt
  have hItem : (lane20Expected8 (dualLane s0 s1) isHi)[k]?.join =
      some (.val (.int .w64 ((if isHi then s1 else s0).getD k 0#64))) :=
    lane20Expected8_getElem?_join s0 s1 isHi hk
  have hLk : lk (base + 8 * k) = some (.val (.int .w64 ((if isHi then s1 else s0).getD k 0#64))) := by
    have h1 : (some (lk (base + 8 * k))).join = (lane20Expected8 (dualLane s0 s1) isHi)[k]?.join :=
      congrArg Option.join hAt
    simpa [hItem] using h1
  obtain ⟨_, _, w, hEv, hSl⟩ := hC8 _ _ hLk
  simp only [ExtVal.eval, Val.int.injEq, heq_eq_eq, true_and] at hEv
  rw [hSl, ← hEv, val_encodeLE_w64_eq_leBytes64]

private def b121ArgsT (vi : BitVec 64) (fA01 fB01 fC01 fC23 : Nat → BitVec 128) : List TVal :=
  [ .val (.int .w64 (vi + 1#64)), .val (.int .w64 0#64), .ptr 0 30840, .ptr 1 0,
    .ptr 0 28760, .ptr 0 4288, .ptr 0 28507, .ptr 0 28496, .ptr 0 34864,
    .val (.v128 (simdZip1_2d (fC01 8) (fC01 9))), .val (.v128 (fC01 0)), .val (.v128 (fC01 9)),
    .val (.int .w64 vi), .ptr 0 26448, .val (.int .w64 256#64), .val (.int .w64 544#64),
    .val (.v128 (fA01 2)), .val (.v128 (fB01 8)), .val (.v128 (fC01 15)), .val (.v128 (fC01 10)),
    .val (.v128 (fC01 8)), .val (.v128 (fC01 16)), .val (.v128 (fB01 9)), .val (.v128 (fC23 2)),
    .val (.v128 (fC01 3)), .val (.v128 (fC01 17)), .val (.v128 (fA01 18)),
    .val (.v128 (simdZip1_2d (fC01 10) (fC01 11))), .val (.v128 (fC01 13)), .val (.v128 (fC01 4)),
    .val (.v128 (fC01 11)), .val (.v128 (fC01 5)), .val (.v128 (fC01 12)), .val (.v128 (fC01 14)),
    .val (.v128 (simdZip1_2d (fC01 6) (fC01 7))), .val (.v128 (simdZip2_2d (fA01 0) (fA01 1))),
    .val (.v128 (fC01 1)), .val (.v128 (simdZip1_2d (fC01 4) (fC01 5))),
    .val (.v128 (fC01 7)), .val (.v128 (fC01 18)), .val (.v128 (fA01 8)),
    .val (.v128 (fC01 19)), .val (.v128 (fA01 9)), .val (.v128 (fC23 11)), .val (.v128 (fC01 2)) ]

private def b119NewA : List (Nat × Nat) :=
  c23Spills.filter fun p => p.1 != 2096 && p.1 != 2192 && !(k6Cfg.exitSpills.any fun q => q.1 == p.1)

private def sqOffs1a : List Nat :=
  lane20Offs 30576 ++ lane20Offs 30744 ++ [30912, 30920, 30928, 30936]

private def c0TailOffs : List Nat := (List.range 17).map (fun k => 30944 + 8 * k)

private def c0TailExp (f : Nat → BitVec 128) : List (Option TVal) :=
  ((List.range 8).flatMap (fun k =>
    let z := simdZip1_2d (f (2 * (k + 2))) (f (2 * (k + 2) + 1))
    [some (.val (.int .w64 (lane64 z 0))), some (.val (.int .w64 (lane64 z 1)))])) ++
  [some (.val (.int .w64 ((f 20).truncate 64)))]

private def sqOffs1b : List Nat :=
  [30904] ++ c0TailOffs ++ lane20Offs 31080 ++ lane21Offs 31248 ++ lane21Offs 31416 ++ [31584, 31592, 31600, 31608]

private def a2TailOffs : List Nat := (List.range 17).map (fun k => 31616 + 8 * k)

private def a2TailExp (f : Nat → BitVec 128) : List (Option TVal) :=
  ((List.range 8).flatMap (fun k =>
    let z := simdZip1_2d (f (2 * (k + 2))) (f (2 * (k + 2) + 1))
    [some (.val (.int .w64 (lane64 z 0))), some (.val (.int .w64 (lane64 z 1)))])) ++
  [some (.val (.int .w64 ((f 20).truncate 64)))]

private def sqOffs2 : List Nat :=
  [30736, 31240] ++ a2TailOffs ++ lane21Offs 31752 ++ lane21Offs 31920 ++
  lane21Offs 32088 ++ lane21Offs 32256 ++ lane21Offs 32424

section
set_option maxRecDepth 32768
set_option maxHeartbeats 400000

private theorem b119_b121_check (vi : BitVec 64) (fA01 fB01 fC01 fC23 : Nat → BitVec 128) :
    let targs : List TVal := k6Cfg.exitParams.map (kParamToTValWith (k6ScTV vi) fC23)
    let c16 : List (Nat × BitVec 128) :=
      (a01RateSpills.map fun p => (p.1, fA01 p.2)) ++
      (b01Spills.map fun p => (p.1, fB01 p.2)) ++
      (c01Spills.map fun p => (p.1, fC01 p.2)) ++
      (k6Cfg.exitSpills.map fun p => (p.1, fC23 p.2))
    let c8 : List (Nat × TVal) := [(264, .ptr 0 30840)]
    evalLogChainSummary mlkemV5KyberDec_l1 rowSymMap b88AllocaMap 2 119 targs (mkLogRd c16 c8)
      (b119NewA.map Prod.fst) sqOffs1a
      (fun w => w.all (fun o => (416 ≤ o && o + 8 ≤ 2560) || (30576 ≤ o && o + 8 ≤ 30944)) &&
        spillsDisjointFrom8 a01RateSpills w &&
        spillsDisjointFrom8 b01Spills w &&
        spillsDisjointFrom8 c01Spills w &&
        spillsDisjointFrom8 a23RateSpills w &&
        spillsDisjointFrom8 b23Spills w &&
        spillsDisjointFrom8 k6Cfg.exitSpills w) =
    some ⟨121,
          b121ArgsT vi fA01 fB01 fC01 fC23,
          b119NewA.map (fun p => some (fC23 p.2)),
          lane20Expected8 fA01 false ++ lane20Expected8 fB01 false ++
          [ some (.val (.int .w64 (lane64 (simdZip1_2d (fC01 0) (fC01 1)) 0))),
            some (.val (.int .w64 (lane64 (simdZip1_2d (fC01 0) (fC01 1)) 1))),
            some (.val (.int .w64 (lane64 (simdZip1_2d (fC01 2) (fC01 3)) 0))),
            some (.val (.int .w64 (lane64 (simdZip1_2d (fC01 2) (fC01 3)) 1))) ], true⟩ := by
  rfl_kernel

private def b121A01Spills : List (Nat × Nat) :=
  [(1040, 15), (1056, 10), (1072, 16), (1088, 5), (1104, 17), (1120, 11), (1136, 6),
   (1152, 12), (1168, 14), (1744, 7), (1760, 13), (1776, 19), (1792, 4), (2176, 3)]

private def b121B01Spills : List (Nat × Nat) :=
  [(288, 20), (576, 0), (592, 10), (608, 5), (624, 15), (640, 16), (656, 6), (672, 11),
   (688, 12), (704, 7), (720, 18), (736, 13), (752, 14), (1360, 1), (1376, 2), (1392, 3),
   (1520, 17), (1536, 19), (1696, 4)]

private def b121C01Spills : List (Nat × Nat) := [(1200, 20), (1904, 6)]

private def b121A23Spills : List (Nat × Nat) :=
  [(768, 0), (800, 5), (816, 2), (832, 6), (848, 3), (928, 10), (976, 11), (1552, 1),
   (1568, 7), (1584, 8), (1600, 9), (1984, 4)]

private def b121B23Spills : List (Nat × Nat) := [(1968, 8)]

private def b121K6Spills : List (Nat × Nat) := [(2336, 3)]

private def b121NewASpills : List (Nat × Nat) := [(1872, 18), (2416, 14), (2384, 19), (1840, 17)]

private theorem b121_b123_check (vi : BitVec 64) (fA01 fB01 fC01 fA23 fB23 fC23 : Nat → BitVec 128) :
    let c16 : List (Nat × BitVec 128) :=
      (b121A01Spills.map fun p => (p.1, fA01 p.2)) ++
      (b121B01Spills.map fun p => (p.1, fB01 p.2)) ++
      (b121C01Spills.map fun p => (p.1, fC01 p.2)) ++
      (b121A23Spills.map fun p => (p.1, fA23 p.2)) ++
      (b121B23Spills.map fun p => (p.1, fB23 p.2)) ++
      (b121K6Spills.map fun p => (p.1, fC23 p.2)) ++
      (b121NewASpills.map fun p => (p.1, fC23 p.2))
    evalLogChainSummary mlkemV5KyberDec_l1 rowSymMap b88AllocaMap 2 121 (b121ArgsT vi fA01 fB01 fC01 fC23) (mkLogRd c16)
      [2192] sqOffs1b
      (fun w => w.all (fun o => o == 2192 || o == 2200 || o == 30904 || (30944 ≤ o && o + 8 ≤ 31616)) &&
        spillsDisjointFrom8 c01Spills w &&
        spillsDisjointFrom8 a23RateSpills w &&
        spillsDisjointFrom8 b23Spills w &&
        spillsDisjointFrom8 k6Cfg.exitSpills w &&
        spillsDisjointFrom8 b119NewA w &&
        spillsDisjointFrom8 [(896, 20)] w) =
    some ⟨123,
          b123ArgsT vi fC01 fA23 fB23 fC23,
          [some (fC23 2)],
          [some (.val (.int .w64 ((fB01 20).truncate 64)))] ++ c0TailExp fC01 ++
          lane20Expected8 fA01 true ++ lane21Expected8 fB01 true ++ lane21Expected8 fC01 true ++
          [ some (.val (.int .w64 (lane64 (simdZip1_2d (fA23 0) (fA23 1)) 0))),
            some (.val (.int .w64 (lane64 (simdZip1_2d (fA23 0) (fA23 1)) 1))),
            some (.val (.int .w64 (lane64 (simdZip1_2d (fA23 2) (fA23 3)) 0))),
            some (.val (.int .w64 (lane64 (simdZip1_2d (fA23 2) (fA23 3)) 1))) ], true⟩ := by
  rfl_kernel

private theorem b123_b128_check (vi : BitVec 64) (fA01 fC01 fA23 fB23 fC23 : Nat → BitVec 128) :
    let c16 : List (Nat × BitVec 128) :=
      [(896, fA01 20)] ++
      (c01Spills.map fun p => (p.1, fC01 p.2)) ++
      (a23RateSpills.map fun p => (p.1, fA23 p.2)) ++
      (b23Spills.map fun p => (p.1, fB23 p.2)) ++
      ((c23Spills.filter fun p => p.1 != 2096).map fun p => (p.1, fC23 p.2))
    let c8 : List (Nat × TVal) := [(256, .ptr 0 30587), (264, .ptr 0 30840)]
    evalLogChainSummary mlkemV5KyberDec_l1 rowSymMap b88AllocaMap 4 123 (b123ArgsT vi fC01 fA23 fB23 fC23) (mkLogRd c16 c8)
      [2096] sqOffs2
      (fun w => w.all (fun o => o == 2096 || o == 2104 || o == 30736 || o == 31240 || (31616 ≤ o && o + 8 ≤ 32592)) &&
        spillsDisjointFrom8 c01Spills w &&
        spillsDisjointFrom8 (c23Spills.filter fun p => p.1 != 2096) w) =
    some ⟨128,
          .val (.int .w64 (vi + 1#64)) :: .val (.int .w64 0#64) :: .ptr 0 30587 :: b128PTailT vi fC01 fC23,
          [some (fC23 11)],
          [ some (.val (.int .w64 ((fA01 20).truncate 64))),
            some (.val (.int .w64 (((lane64 (fA01 20) 1).zeroExtend 128).truncate 64))) ] ++
          a2TailExp fA23 ++ lane21Expected8 fB23 false ++ lane21Expected8 fC23 false ++
          lane21Expected8 fA23 true ++ lane21Expected8 fB23 true ++ lane21Expected8 fC23 true, true⟩ := by
  rfl_kernel

end

/-- Step straight-line 8-block squeeze chain `b119..b126 → b128` (split 2 + 2 + 4 at `b121`, `b123`):
    extracts all `4 × 504`-byte 3-block SHAKE128 squeezes into `stack[30576 + 504*l .. +504)`,
    preserves `c01Spills`, establishes `c23Spills`, and enters `R1` (`b128`) at `j0 = 0`. -/
private theorem step_b119_b128_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rho stack : List (BitVec 8)}
    {A0 A1 B0 B1 C0 C1 A2 A3 B2 B3 C2 C3 : KeccakState} {i : Nat} {rs : RegEnv}
    (hAlign : (ab 0).toNat % 16 = 0)
    (hCache : KyberDecSetupCache (ab 0) rho stack)
    (hA01 : SpillsHold A0 A1 a01RateSpills stack)
    (hB01 : SpillsHold B0 B1 b01Spills stack)
    (hC01 : SpillsHold C0 C1 c01Spills stack)
    (hA23 : SpillsHold A2 A3 a23RateSpills stack)
    (hB23 : SpillsHold B2 B3 b23Spills stack)
    (hExK6 : SpillsHold C2 C3 k6Cfg.exitSpills stack)
    (hCont : ∀ stack' : List (BitVec 8),
      KyberDecSetupCache (ab 0) rho stack' →
      SpillsHold C0 C1 c01Spills stack' →
      SpillsHold C2 C3 c23Spills stack' →
      (stack'.drop 30576).take 504 =
        keccakExtractRate 21 A0 ++ keccakExtractRate 21 B0 ++ keccakExtractRate 21 C0 →
      (stack'.drop 31080).take 504 =
        keccakExtractRate 21 A1 ++ keccakExtractRate 21 B1 ++ keccakExtractRate 21 C1 →
      (stack'.drop 31584).take 504 =
        keccakExtractRate 21 A2 ++ keccakExtractRate 21 B2 ++ keccakExtractRate 21 C2 →
      (stack'.drop 32088).take 504 =
        keccakExtractRate 21 A3 ++ keccakExtractRate 21 B3 ++ keccakExtractRate 21 C3 →
      (∀ idx < 34800, (idx < 416 ∨ 2560 ≤ idx) → (idx < 30576 ∨ 32592 ≤ idx) → stack'[idx]? = stack[idx]?) →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop 128
        (.int .w64 (BitVec.ofNat 64 i + 1#64) :: .int .w64 0#64 :: .int .w64 (ab 0 + 30587#64) ::
          b128PTail (ab 0) (symAddr 19) i C0 C1 C2 C3)
        rs [.init (ab 0) .full stack', .init (symAddr 19) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop 119
      (k6Cfg.exitParams.map (KParamSpec.eval (fun j => (k6ScT i j).eval (fun | 0 => ab 0 | 1 => symAddr 19 | _ => 0#64))
        (symAddr 19) 192#64 C2 C3))
      rs [.init (ab 0) .full stack, .init (symAddr 19) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun | 0 => ab 0 | 1 => symAddr 19 | _ => 0#64
  have hSym : ∀ s sv, rowSymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := by
    intro s sv h; match s with | 19 => simp [rowSymMap] at h; subst h; rfl | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | _ + 20 => simp [rowSymMap] at h
  have hAlloca : ∀ slot sv, b88AllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h; cases slot with | zero => simp [b88AllocaMap] at h; subst h; rfl | succ _ => simp [b88AllocaMap] at h
  obtain ⟨wl1a, hEx1a, hChain1a, h16_1a, h8_1a, hWr1a⟩ :=
    runLogBrChain_of_evalLogChainSummary
      (b119_b121_check (BitVec.ofNat 64 i)
        (dualLane A0 A1) (dualLane B0 B1) (dualLane C0 C1) (dualLane C2 C3))
  simp only [Bool.and_eq_true] at hWr1a
  rcases hWr1a with ⟨⟨⟨⟨⟨⟨hWr1aB, hDisj1aA01⟩, hDisj1aB01⟩, hDisj1aC01⟩, hDisj1aA23⟩, hDisj1aB23⟩, hDisj1aK6⟩
  have hSc6 : k6ScTV (BitVec.ofNat 64 i) = k6ScT i := by funext j; match j with | 2 | 3 | 4 | 5 | 6 | 9 | 10 | 11 | 12 => rfl | 0 | 1 | 7 | 8 | _ + 13 => rfl
  have hK6Eq : k6Cfg.exitParams.map (kParamToTValWith (k6ScTV (BitVec.ofNat 64 i)) (dualLane C2 C3)) =
      k6Cfg.exitParams.map (kParamToTVal (k6ScT i) C2 C3) :=
    List.map_congr_left fun p _ => by rw [hSc6]; cases p <;> rfl
  let c16_1a :=
    (a01RateSpills.map fun p => (p.1, dualLane A0 A1 p.2)) ++
    (b01Spills.map fun p => (p.1, dualLane B0 B1 p.2)) ++
    (c01Spills.map fun p => (p.1, dualLane C0 C1 p.2)) ++
    (k6Cfg.exitSpills.map fun p => (p.1, dualLane C2 C3 p.2))
  have hRd1a : ∀ w off ev, mkLogRd c16_1a [(264, .ptr 0 30840)] 0 w off = some ev →
      off + w.bytes ≤ 34800 ∧ Val.decodeLE w ((stack.drop off).take w.bytes) = ev.eval bases := by
    have hF1 : a01RateSpills.all (fun p => p.1 + 16 ≤ 34800) = true := by decide
    have hF2 : b01Spills.all (fun p => p.1 + 16 ≤ 34800) = true := by decide
    have hF3 : c01Spills.all (fun p => p.1 + 16 ≤ 34800) = true := by decide
    have hF6 : k6Cfg.exitSpills.all (fun p => p.1 + 16 ≤ 34800) = true := by decide
    simp only [List.all_eq_true, decide_eq_true_eq] at hF1 hF2 hF3 hF6
    refine mkLogRd_sound ?_ ?_
    · intro p hp
      simp only [c16_1a, List.mem_append, List.mem_map] at hp
      rcases hp with (((⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩)
      · exact ⟨hF1 q hq, hA01 q hq⟩
      · exact ⟨hF2 q hq, hB01 q hq⟩
      · exact ⟨hF3 q hq, hC01 q hq⟩
      · exact ⟨hF6 q hq, hExK6 q hq⟩
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
      exact ⟨by omega, ab 0 + 30840#64, rfl, hCache.slot264⟩
  have hIn119 := kParam_map_eval_exit bases (rcPtr := symAddr 19) rfl (k6ScTV (BitVec.ofNat 64 i)) C2 C3 k6Cfg.exitParams (by decide)
  dsimp only [bases] at hIn119
  rw [← hSc6, ← hIn119]
  refine bufReaches_runLogBrChain (bases := bases) (symMap := rowSymMap) (allocaMap := b88AllocaMap)
    (rd := mkLogRd c16_1a [(264, .ptr 0 30840)]) (stack0 := stack)
    (mTail := [.init (symAddr 19) .discarded keccakRcAtom.bytes])
    hAlign hCache.len hSym hAlloca hRd1a (fun _ _ _ _ h => by cases h) 2 hEx1a rfl hChain1a ?_
  intro hVal1a
  let st121 := MlKemV5SymEngine.applyWritesRev bases stack wl1a
  have hLen121 : st121.length = 34800 :=
    (MlKemV5SymEngine.applyWritesRev_length bases stack wl1a (by rw [hCache.len]; exact hVal1a)).trans hCache.len
  have hPres121 : ∀ idx < 34800, (∀ o ∈ wlogWritten8 wl1a, idx < o ∨ o + 8 ≤ idx) → st121[idx]? = stack[idx]? :=
    fun idx _ hOut => MlKemV5SymEngine.applyWritesRev_getElem?_outside bases stack wl1a (by rw [hCache.len]; exact hVal1a) (wlogDisjoint_of_written8 wl1a hOut)
  have hWr1aSimple : ∀ o ∈ wlogWritten8 wl1a, (416 ≤ o ∧ o + 8 ≤ 2560) ∨ (30576 ≤ o ∧ o + 8 ≤ 30944) := by
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hWr1aB; exact hWr1aB
  have hPres1aOut : ∀ idx < 34800, (idx < 416 ∨ 2560 ≤ idx) → (idx < 30576 ∨ 30944 ≤ idx) → st121[idx]? = stack[idx]? := by
    intro idx hIdx h1 h2
    refine hPres121 idx hIdx fun o ho => ?_
    rcases hWr1aSimple o ho with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hA01_121 := spillsHold_of_disjoint8 hA01 hDisj1aA01 (by decide) hPres121
  have hB01_121 := spillsHold_of_disjoint8 hB01 hDisj1aB01 (by decide) hPres121
  have hC01_121 := spillsHold_of_disjoint8 hC01 hDisj1aC01 (by decide) hPres121
  have hA23_121 := spillsHold_of_disjoint8 hA23 hDisj1aA23 (by decide) hPres121
  have hB23_121 := spillsHold_of_disjoint8 hB23 hDisj1aB23 (by decide) hPres121
  have hK6_121 := spillsHold_of_disjoint8 hExK6 hDisj1aK6 (by decide) hPres121
  have hNewA_121 : SpillsHold C2 C3 b119NewA st121 := by
    let pairs : List (Nat × BitVec 128) := b119NewA.map fun p => (p.1, dualLane C2 C3 p.2)
    have hMapP : (pairs.map Prod.fst).map (lookupWlog16 wl1a) = pairs.map (fun p => some p.2) := by
      simpa [pairs, List.map_map] using h16_1a
    have hLk := lookupFn_of_map_pairs (lookupWlog16 wl1a) pairs hMapP
    intro p hp; exact (wlog_get16 (by rw [hCache.len]; exact hVal1a) (hLk _ (List.mem_map_of_mem hp))).2
  have hC8_1a : ∀ off sv, lookupWlog8 wl1a off = some sv →
      True ∧ off + 8 ≤ 34800 ∧ ∃ w : BitVec 64, sv.eval bases = .int .w64 w ∧
        (st121.drop off).take 8 = Val.encodeLE .w64 (.int .w64 w) :=
    fun off sv hLk => by
      have hG := wlog_get8 (bases := bases) (by rw [hCache.len]; exact hVal1a) hLk
      rw [hCache.len] at hG; exact hG
  have hLen20 : ∀ f b, (lane20Expected8 f b).length = 20 := fun _ _ => by simp [lane20Expected8]
  have hLen21 : ∀ f b, (lane21Expected8 f b).length = 21 := fun _ _ => by simp [lane21Expected8]
  have hLenO20 : ∀ b, (lane20Offs b).length = 20 := fun _ => by simp [lane20Offs]
  have hLenO21 : ∀ b, (lane21Offs b).length = 21 := fun _ => by simp [lane21Offs]
  simp only [sqOffs1a, List.map_append] at h8_1a
  have hS1a_1 := List.append_inj h8_1a (by simp [hLenO20, hLen20])
  have hS1a_2 := List.append_inj hS1a_1.1 (by simp [hLenO20, hLen20])
  have hA0_20_121 := lanes20_of_expected hC8_1a hS1a_2.1
  have hB0_20_121 := lanes20_of_expected hC8_1a hS1a_2.2
  have hC0_03_121 : ∀ k < 4, (st121.drop (30912 + 8 * k)).take 8 = leBytes64 (C0.getD k 0#64) := by
    have h4 := hS1a_1.2; simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h4
    intro k hk; interval_cases k
    · obtain ⟨_, _, w, hEv, hSl⟩ := hC8_1a _ _ h4.1; simp only [ExtVal.eval, Val.int.injEq, heq_eq_eq, true_and] at hEv; change (st121.drop 30912).take 8 = _; rw [hSl, ← hEv]; simp [val_encodeLE_w64_eq_leBytes64]
    · obtain ⟨_, _, w, hEv, hSl⟩ := hC8_1a _ _ h4.2.1; simp only [ExtVal.eval, Val.int.injEq, heq_eq_eq, true_and] at hEv; change (st121.drop 30920).take 8 = _; rw [hSl, ← hEv]; simp [val_encodeLE_w64_eq_leBytes64]
    · obtain ⟨_, _, w, hEv, hSl⟩ := hC8_1a _ _ h4.2.2.1; simp only [ExtVal.eval, Val.int.injEq, heq_eq_eq, true_and] at hEv; change (st121.drop 30928).take 8 = _; rw [hSl, ← hEv]; simp [val_encodeLE_w64_eq_leBytes64]
    · obtain ⟨_, _, w, hEv, hSl⟩ := hC8_1a _ _ h4.2.2.2; simp only [ExtVal.eval, Val.int.injEq, heq_eq_eq, true_and] at hEv; change (st121.drop 30936).take 8 = _; rw [hSl, ← hEv]; simp [val_encodeLE_w64_eq_leBytes64]
  -- Part A2: b121..b122 → b123
  obtain ⟨wl1b, hEx1b, hChain1b, h16_1b, h8_1b, hWr1b⟩ :=
    runLogBrChain_of_evalLogChainSummary
      (b121_b123_check (BitVec.ofNat 64 i)
        (dualLane A0 A1) (dualLane B0 B1) (dualLane C0 C1)
        (dualLane A2 A3) (dualLane B2 B3) (dualLane C2 C3))
  simp only [Bool.and_eq_true] at hWr1b
  rcases hWr1b with ⟨⟨⟨⟨⟨⟨hWr1bB, hDisj1C01⟩, hDisj1A23⟩, hDisj1B23⟩, hDisj1K6⟩, hDisj1NewA⟩, hDisj1_896⟩
  let c16_1b :=
    (b121A01Spills.map fun p => (p.1, dualLane A0 A1 p.2)) ++
    (b121B01Spills.map fun p => (p.1, dualLane B0 B1 p.2)) ++
    (b121C01Spills.map fun p => (p.1, dualLane C0 C1 p.2)) ++
    (b121A23Spills.map fun p => (p.1, dualLane A2 A3 p.2)) ++
    (b121B23Spills.map fun p => (p.1, dualLane B2 B3 p.2)) ++
    (b121K6Spills.map fun p => (p.1, dualLane C2 C3 p.2)) ++
    (b121NewASpills.map fun p => (p.1, dualLane C2 C3 p.2))
  have hRd1b : ∀ w off ev, mkLogRd c16_1b [] 0 w off = some ev →
      off + w.bytes ≤ 34800 ∧ Val.decodeLE w ((st121.drop off).take w.bytes) = ev.eval bases := by
    have hF1 : b121A01Spills.all (fun p => p.1 + 16 ≤ 34800 && decide (p ∈ a01RateSpills)) = true := by decide
    have hF2 : b121B01Spills.all (fun p => p.1 + 16 ≤ 34800 && decide (p ∈ b01Spills)) = true := by decide
    have hF3 : b121C01Spills.all (fun p => p.1 + 16 ≤ 34800 && decide (p ∈ c01Spills)) = true := by decide
    have hF4 : b121A23Spills.all (fun p => p.1 + 16 ≤ 34800 && decide (p ∈ a23RateSpills)) = true := by decide
    have hF5 : b121B23Spills.all (fun p => p.1 + 16 ≤ 34800 && decide (p ∈ b23Spills)) = true := by decide
    have hF6 : b121K6Spills.all (fun p => p.1 + 16 ≤ 34800 && decide (p ∈ k6Cfg.exitSpills)) = true := by decide
    have hF7 : b121NewASpills.all (fun p => p.1 + 16 ≤ 34800 && decide (p ∈ b119NewA)) = true := by decide
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hF1 hF2 hF3 hF4 hF5 hF6 hF7
    refine mkLogRd_sound ?_ (fun _ hp => by cases hp)
    intro p hp
    simp only [c16_1b, List.mem_append, List.mem_map] at hp
    rcases hp with ((((((⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩)
    · exact ⟨(hF1 q hq).1, hA01_121 q (hF1 q hq).2⟩
    · exact ⟨(hF2 q hq).1, hB01_121 q (hF2 q hq).2⟩
    · exact ⟨(hF3 q hq).1, hC01_121 q (hF3 q hq).2⟩
    · exact ⟨(hF4 q hq).1, hA23_121 q (hF4 q hq).2⟩
    · exact ⟨(hF5 q hq).1, hB23_121 q (hF5 q hq).2⟩
    · exact ⟨(hF6 q hq).1, hK6_121 q (hF6 q hq).2⟩
    · exact ⟨(hF7 q hq).1, hNewA_121 q (hF7 q hq).2⟩
  refine bufReaches_runLogBrChain (bases := bases) (symMap := rowSymMap) (allocaMap := b88AllocaMap)
    (rd := mkLogRd c16_1b) (stack0 := st121)
    (mTail := [.init (symAddr 19) .discarded keccakRcAtom.bytes])
    hAlign hLen121 hSym hAlloca hRd1b (fun _ _ _ _ h => by cases h) 2 hEx1b rfl hChain1b ?_
  intro hVal1b
  let st123 := MlKemV5SymEngine.applyWritesRev bases st121 wl1b
  have hLen123 : st123.length = 34800 :=
    (MlKemV5SymEngine.applyWritesRev_length bases st121 wl1b (by rw [hLen121]; exact hVal1b)).trans hLen121
  have hPres123 : ∀ idx < 34800, (∀ o ∈ wlogWritten8 wl1b, idx < o ∨ o + 8 ≤ idx) → st123[idx]? = st121[idx]? :=
    fun idx _ hOut => MlKemV5SymEngine.applyWritesRev_getElem?_outside bases st121 wl1b (by rw [hLen121]; exact hVal1b) (wlogDisjoint_of_written8 wl1b hOut)
  have hWr1bSimple : ∀ o ∈ wlogWritten8 wl1b, o = 2192 ∨ o = 2200 ∨ o = 30904 ∨ (30944 ≤ o ∧ o + 8 ≤ 31616) := by
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hWr1bB
    intro o ho; rcases hWr1bB o ho with ((h | h) | h) | h <;> simp [h]
  have hPres1bOut : ∀ idx < 34800, (idx < 2192 ∨ 2208 ≤ idx) → (idx < 30904 ∨ 30912 ≤ idx) → (idx < 30944 ∨ 31616 ≤ idx) → st123[idx]? = st121[idx]? := by
    intro idx hIdx h1 h2 h3
    refine hPres123 idx hIdx fun o ho => ?_
    rcases hWr1bSimple o ho with rfl | rfl | rfl | ⟨_, _⟩ <;> omega
  have hPres1Out : ∀ idx < 34800, (idx < 416 ∨ 2560 ≤ idx) → (idx < 30576 ∨ 31616 ≤ idx) → st123[idx]? = stack[idx]? := by
    intro idx hIdx h1 h2
    rw [hPres1bOut idx hIdx (by omega) (by omega) (by omega), hPres1aOut idx hIdx h1 (by omega)]
  have hCache123 : KyberDecSetupCache (ab 0) rho st123 :=
    setupCache_preserved hCache hLen123 fun idx hLt _ => hPres1Out idx (by omega) (by omega) (by omega)
  have hC01_123 := spillsHold_of_disjoint8 hC01_121 hDisj1C01 (by decide) hPres123
  have hA23_123 := spillsHold_of_disjoint8 hA23_121 hDisj1A23 (by decide) hPres123
  have hB23_123 := spillsHold_of_disjoint8 hB23_121 hDisj1B23 (by decide) hPres123
  have hC23No2096_123 : SpillsHold C2 C3 (c23Spills.filter fun p => p.1 != 2096) st123 := by
    have hK6Pres := spillsHold_of_disjoint8 hK6_121 hDisj1K6 (by decide) hPres123
    have hNewAPres := spillsHold_of_disjoint8 hNewA_121 hDisj1NewA (by decide) hPres123
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h16_1b
    have h2192 : (st123.drop 2192).take 16 = Val.encodeLE .w128 (.v128 (dualLane C2 C3 2)) :=
      (wlog_get16 (by rw [hLen121]; exact hVal1b) h16_1b).2
    intro p hp
    simp only [List.mem_filter, bne_iff_ne, ne_eq] at hp
    by_cases hIn : p ∈ k6Cfg.exitSpills
    · exact hK6Pres p hIn
    · by_cases hEq2192 : p.1 = 2192
      · have hP2 : p = (2192, 2) := by
          have hChk : ∀ a ∈ c23Spills, a.1 = 2192 → a = (2192, 2) := by decide
          exact hChk p hp.1 hEq2192
        subst hP2; exact h2192
      · have hNew : p ∈ b119NewA := by
          simp only [b119NewA, List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
          refine ⟨hp.1, ⟨hp.2, hEq2192⟩, fun q hq hEq => ?_⟩
          have hChk : ∀ a ∈ c23Spills, ∀ b ∈ k6Cfg.exitSpills, a.1 = b.1 → a = b := by decide
          exact hIn (hChk p hp.1 q hq hEq.symm ▸ hq)
        exact hNewAPres p hNew
  -- Extract Part A squeeze slices on st123!
  have hC8_1 : ∀ off sv, lookupWlog8 wl1b off = some sv →
      True ∧ off + 8 ≤ 34800 ∧ ∃ w : BitVec 64, sv.eval bases = .int .w64 w ∧
        (st123.drop off).take 8 = Val.encodeLE .w64 (.int .w64 w) :=
    fun off sv hLk => by
      have hG := wlog_get8 (bases := bases) (by rw [hLen121]; exact hVal1b) hLk
      rw [hLen121] at hG; exact hG
  simp only [sqOffs1b, List.map_append] at h8_1b
  have hS1 := List.append_inj h8_1b (by simp [c0TailOffs, c0TailExp, hLenO20, hLenO21, hLen20, hLen21])
  have hS2 := List.append_inj hS1.1 (by simp [c0TailOffs, c0TailExp, hLenO20, hLenO21, hLen20, hLen21])
  have hS3 := List.append_inj hS2.1 (by simp [c0TailOffs, c0TailExp, hLenO20, hLen20])
  have hS4 := List.append_inj hS3.1 (by simp [c0TailOffs, c0TailExp])
  have hS5 := List.append_inj hS4.1 (by simp)
  have hA0_20 : ∀ k < 20, (st123.drop (30576 + 8 * k)).take 8 = leBytes64 (A0.getD k 0#64) := fun k hk => by
    rw [← (by simpa using hA0_20_121 k hk : (st121.drop (30576 + 8 * k)).take 8 = leBytes64 (A0.getD k 0#64))]
    exact slice_eq_of_getElem?_eq' fun m hm => hPres1bOut _ (by omega) (by omega) (by omega) (by omega)
  have hB0_123 : (st123.drop 30744).take 168 = keccakExtractRate 21 B0 := by
    refine slice168_of_lanes21 hLen123 (by omega) fun k hk => ?_
    by_cases hk20 : k < 20
    · rw [← (by simpa using hB0_20_121 k hk20 : (st121.drop (30744 + 8 * k)).take 8 = leBytes64 (B0.getD k 0#64))]
      exact slice_eq_of_getElem?_eq' fun m hm => hPres1bOut _ (by omega) (by omega) (by omega) (by omega)
    · have hkEq : k = 20 := by omega
      subst hkEq
      have h30904 := hS5.1; simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h30904
      obtain ⟨_, _, w, hEv, hSl⟩ := hC8_1 _ _ h30904
      simp only [ExtVal.eval, Val.int.injEq, heq_eq_eq, true_and] at hEv
      change (st123.drop 30904).take 8 = _
      rw [hSl, ← hEv, dualLane_truncate64]; rfl
  have hC0_123 : (st123.drop 30912).take 168 = keccakExtractRate 21 C0 := by
    refine slice168_of_lanes21 hLen123 (by omega) fun k hk => ?_
    by_cases hk4 : k < 4
    · rw [← hC0_03_121 k hk4]
      exact slice_eq_of_getElem?_eq' fun m hm => hPres1bOut _ (by omega) (by omega) (by omega) (by omega)
    · have hAt := congrArg (fun l => l[k - 4]?) hS5.2
      rw [List.getElem?_map, show c0TailOffs[k - 4]? = some (30944 + 8 * (k - 4)) by simp [c0TailOffs, show k - 4 < 17 by omega]] at hAt
      have hItem : (c0TailExp (dualLane C0 C1))[k - 4]?.join = some (.val (.int .w64 (C0.getD k 0#64))) := by
        by_cases hk20 : k = 20
        · subst hk20; simp [c0TailExp, List.range_succ, dualLane_truncate64]
        · have hk' : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 := by omega
          rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [c0TailExp, List.range_succ]
      have hLk : lookupWlog8 wl1b (30944 + 8 * (k - 4)) = some (.val (.int .w64 (C0.getD k 0#64))) := by
        have h1 : (some (lookupWlog8 wl1b (30944 + 8 * (k - 4)))).join = (c0TailExp (dualLane C0 C1))[k - 4]?.join :=
          congrArg Option.join hAt
        simpa [hItem] using h1
      obtain ⟨_, _, w, hEv, hSl⟩ := hC8_1 _ _ hLk
      simp only [ExtVal.eval, Val.int.injEq, heq_eq_eq, true_and] at hEv
      rw [show 30912 + 8 * k = 30944 + 8 * (k - 4) by omega, hSl, ← hEv]; rfl
  have hA1_20 := lanes20_of_expected hC8_1 hS4.2
  have hB1_123 := slice168_of_lane21Expected8 hLen123 (by omega) hC8_1 hS3.2
  have hC1_123 := slice168_of_lane21Expected8 hLen123 (by omega) hC8_1 hS2.2
  have hA2_03 : ∀ k < 4, (st123.drop (31584 + 8 * k)).take 8 = leBytes64 (A2.getD k 0#64) := by
    have h4 := hS1.2
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h4
    intro k hk
    interval_cases k
    · obtain ⟨_, _, w, hEv, hSl⟩ := hC8_1 _ _ h4.1; simp only [ExtVal.eval, Val.int.injEq, heq_eq_eq, true_and] at hEv; change (st123.drop 31584).take 8 = _; rw [hSl, ← hEv]; simp [val_encodeLE_w64_eq_leBytes64]
    · obtain ⟨_, _, w, hEv, hSl⟩ := hC8_1 _ _ h4.2.1; simp only [ExtVal.eval, Val.int.injEq, heq_eq_eq, true_and] at hEv; change (st123.drop 31592).take 8 = _; rw [hSl, ← hEv]; simp [val_encodeLE_w64_eq_leBytes64]
    · obtain ⟨_, _, w, hEv, hSl⟩ := hC8_1 _ _ h4.2.2.1; simp only [ExtVal.eval, Val.int.injEq, heq_eq_eq, true_and] at hEv; change (st123.drop 31600).take 8 = _; rw [hSl, ← hEv]; simp [val_encodeLE_w64_eq_leBytes64]
    · obtain ⟨_, _, w, hEv, hSl⟩ := hC8_1 _ _ h4.2.2.2; simp only [ExtVal.eval, Val.int.injEq, heq_eq_eq, true_and] at hEv; change (st123.drop 31608).take 8 = _; rw [hSl, ← hEv]; simp [val_encodeLE_w64_eq_leBytes64]
  -- Part B: b123..b126 → b128
  obtain ⟨wl2, hEx2, hChain2, h16_2, h8_2, hWr2⟩ :=
    runLogBrChain_of_evalLogChainSummary
      (b123_b128_check (BitVec.ofNat 64 i)
        (dualLane A0 A1) (dualLane C0 C1)
        (dualLane A2 A3) (dualLane B2 B3) (dualLane C2 C3))
  simp only [Bool.and_eq_true] at hWr2
  rcases hWr2 with ⟨⟨hWr2B, hDisj2C01⟩, hDisj2C23⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h16_2
  have hA01_20_123 : (st123.drop 896).take 16 = Val.encodeLE .w128 (.v128 (dualLane A0 A1 20)) := by
    have h896 : (896, 20) ∈ a01RateSpills := by decide
    exact spillsHold_of_disjoint8 (fun p hp => by simp at hp; subst hp; exact hA01_121 _ h896) hDisj1_896 (by decide)
      hPres123 _ (List.mem_cons_self ..)
  let c16_2 :=
    [(896, dualLane A0 A1 20)] ++
    (c01Spills.map fun p => (p.1, dualLane C0 C1 p.2)) ++
    (a23RateSpills.map fun p => (p.1, dualLane A2 A3 p.2)) ++
    (b23Spills.map fun p => (p.1, dualLane B2 B3 p.2)) ++
    ((c23Spills.filter fun p => p.1 != 2096).map fun p => (p.1, dualLane C2 C3 p.2))
  have hRd2 : ∀ w off ev, mkLogRd c16_2 [(256, .ptr 0 30587), (264, .ptr 0 30840)] 0 w off = some ev →
      off + w.bytes ≤ 34800 ∧ Val.decodeLE w ((st123.drop off).take w.bytes) = ev.eval bases := by
    have hF3 : c01Spills.all (fun p => p.1 + 16 ≤ 34800) = true := by decide
    have hF4 : a23RateSpills.all (fun p => p.1 + 16 ≤ 34800) = true := by decide
    have hF5 : b23Spills.all (fun p => p.1 + 16 ≤ 34800) = true := by decide
    have hF6 : (c23Spills.filter fun p => p.1 != 2096).all (fun p => p.1 + 16 ≤ 34800) = true := by decide
    simp only [List.all_eq_true, decide_eq_true_eq] at hF3 hF4 hF5 hF6
    refine mkLogRd_sound ?_ ?_
    · intro p hp
      simp only [c16_2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hp
      rcases hp with ((((rfl | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩)
      · exact ⟨by omega, hA01_20_123⟩
      · exact ⟨hF3 q hq, hC01_123 q hq⟩
      · exact ⟨hF4 q hq, hA23_123 q hq⟩
      · exact ⟨hF5 q hq, hB23_123 q hq⟩
      · exact ⟨hF6 q hq, hC23No2096_123 q hq⟩
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨by omega, ab 0 + 30587#64, rfl, hCache123.slot256⟩
      · exact ⟨by omega, ab 0 + 30840#64, rfl, hCache123.slot264⟩
  refine bufReaches_runLogBrChain (bases := bases) (symMap := rowSymMap) (allocaMap := b88AllocaMap)
    (rd := mkLogRd c16_2 [(256, .ptr 0 30587), (264, .ptr 0 30840)]) (stack0 := st123)
    (mTail := [.init (symAddr 19) .discarded keccakRcAtom.bytes])
    hAlign hLen123 hSym hAlloca hRd2 (fun _ _ _ _ h => by cases h) 4 hEx2 rfl hChain2 ?_
  intro hVal2
  let stack' := MlKemV5SymEngine.applyWritesRev bases st123 wl2
  have hLen' : stack'.length = 34800 :=
    (MlKemV5SymEngine.applyWritesRev_length bases st123 wl2 (by rw [hLen123]; exact hVal2)).trans hLen123
  have hPres' : ∀ idx < 34800, (∀ o ∈ wlogWritten8 wl2, idx < o ∨ o + 8 ≤ idx) → stack'[idx]? = st123[idx]? :=
    fun idx _ hOut => MlKemV5SymEngine.applyWritesRev_getElem?_outside bases st123 wl2 (by rw [hLen123]; exact hVal2) (wlogDisjoint_of_written8 wl2 hOut)
  have hWr2Simple : ∀ o ∈ wlogWritten8 wl2, o = 2096 ∨ o = 2104 ∨ o = 30736 ∨ o = 31240 ∨ (31616 ≤ o ∧ o + 8 ≤ 32592) := by
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hWr2B
    intro o ho
    rcases hWr2B o ho with ((((h | h) | h) | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have hPres2 : ∀ idx < 34800,
      (idx < 2096 ∨ 2112 ≤ idx) → (idx < 30736 ∨ 30744 ≤ idx) → (idx < 31240 ∨ 31248 ≤ idx) →
      (idx < 31616 ∨ 32592 ≤ idx) → stack'[idx]? = st123[idx]? := by
    intro idx hIdx h1 h2 h3 h4
    refine hPres' idx hIdx fun o ho => ?_
    rcases hWr2Simple o ho with rfl | rfl | rfl | rfl | ⟨_, _⟩ <;> omega
  have hC8_2 : ∀ off sv, lookupWlog8 wl2 off = some sv →
      True ∧ off + 8 ≤ 34800 ∧ ∃ w : BitVec 64, sv.eval bases = .int .w64 w ∧
        (stack'.drop off).take 8 = Val.encodeLE .w64 (.int .w64 w) :=
    fun off sv hLk => by
      have hG := wlog_get8 (bases := bases) (by rw [hLen123]; exact hVal2) hLk
      rw [hLen123] at hG; exact hG
  simp only [sqOffs2, List.map_append] at h8_2
  have hT1 := List.append_inj h8_2 (by simp [a2TailOffs, a2TailExp, hLenO21, hLen21])
  have hT2 := List.append_inj hT1.1 (by simp [a2TailOffs, a2TailExp, hLenO21, hLen21])
  have hT3 := List.append_inj hT2.1 (by simp [a2TailOffs, a2TailExp, hLenO21, hLen21])
  have hT4 := List.append_inj hT3.1 (by simp [a2TailOffs, a2TailExp, hLenO21, hLen21])
  have hT5 := List.append_inj hT4.1 (by simp [a2TailOffs, a2TailExp])
  have hT6 := List.append_inj hT5.1 (by simp)
  have hW20s := hT6.1
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hW20s
  have hA0_last : (stack'.drop (30576 + 160)).take 8 = leBytes64 (A0.getD 20 0#64) := by
    obtain ⟨_, _, w, hEv, hSl⟩ := hC8_2 _ _ hW20s.1
    simp only [ExtVal.eval, Val.int.injEq, heq_eq_eq, true_and] at hEv
    rw [show 30576 + 160 = 30736 from rfl, hSl, ← hEv, dualLane_truncate64, val_encodeLE_w64_eq_leBytes64]
  have hA1_last : (stack'.drop (31080 + 160)).take 8 = leBytes64 (A1.getD 20 0#64) := by
    obtain ⟨_, _, w, hEv, hSl⟩ := hC8_2 _ _ hW20s.2
    simp only [ExtVal.eval, Val.int.injEq, heq_eq_eq, true_and] at hEv
    have hTruncZE : ∀ x : BitVec 64, (x.zeroExtend 128).truncate 64 = x := fun x => by
      apply BitVec.eq_of_toNat_eq; simp
    simp [show 31080 + 160 = 31240 from rfl, hSl, ← hEv, hTruncZE, val_encodeLE_w64_eq_leBytes64]
  have hA2_full : (stack'.drop 31584).take 168 = keccakExtractRate 21 A2 := by
    refine slice168_of_lanes21 hLen' (by omega) fun k hk => ?_
    by_cases hk4 : k < 4
    · rw [← hA2_03 k hk4]
      exact slice_eq_of_getElem?_eq' fun j hj => hPres2 (31584 + 8 * k + j) (by omega) (by omega) (by omega) (by omega) (by omega)
    · have hAt := congrArg (fun l => l[k - 4]?) hT6.2
      rw [List.getElem?_map, show a2TailOffs[k - 4]? = some (31616 + 8 * (k - 4)) by simp [a2TailOffs, show k - 4 < 17 by omega]] at hAt
      have hItem : (a2TailExp (dualLane A2 A3))[k - 4]?.join = some (.val (.int .w64 (A2.getD k 0#64))) := by
        by_cases hk20 : k = 20
        · subst hk20; simp [a2TailExp, List.range_succ, dualLane_truncate64]
        · have hk' : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 := by omega
          rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [a2TailExp, List.range_succ]
      have hLk : lookupWlog8 wl2 (31616 + 8 * (k - 4)) = some (.val (.int .w64 (A2.getD k 0#64))) := by
        have h1 : (some (lookupWlog8 wl2 (31616 + 8 * (k - 4)))).join = (a2TailExp (dualLane A2 A3))[k - 4]?.join :=
          congrArg Option.join hAt
        simpa [hItem] using h1
      obtain ⟨_, _, w, hEv, hSl⟩ := hC8_2 _ _ hLk
      simp only [ExtVal.eval, Val.int.injEq, heq_eq_eq, true_and] at hEv
      rw [show 31584 + 8 * k = 31616 + 8 * (k - 4) by omega, hSl, ← hEv, val_encodeLE_w64_eq_leBytes64]
  have hC23 : SpillsHold C2 C3 c23Spills stack' := by
    have hOld := spillsHold_of_disjoint8 hC23No2096_123 hDisj2C23 (by decide) hPres'
    intro p hp
    by_cases h2096 : p.1 = 2096
    · have hpEq : p = (2096, 11) := by
        have hChk : ∀ q ∈ c23Spills, q.1 = 2096 → q = (2096, 11) := by decide
        exact hChk p hp h2096
      subst hpEq; exact (wlog_get16 (by rw [hLen123]; exact hVal2) h16_2).2
    · exact hOld p (List.mem_filter.mpr ⟨hp, by simp [h2096]⟩)
  refine hCont stack'
    (setupCache_preserved hCache123 hLen' fun idx hLt _ => hPres2 idx (by omega) (by omega) (by omega) (by omega) (by omega))
    (spillsHold_of_disjoint8 hC01_123 hDisj2C01 (by decide) hPres')
    hC23
    (slice504_of_three_blocks hLen' (by omega)
      (slice168_of_20_and_last (s0 := A0) (s1 := A1) (isHi := false) hLen' (by omega)
        (fun k hk => by simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hA0_20 k hk]; exact slice_eq_of_getElem?_eq' fun j hj => hPres2 (30576 + 8 * k + j) (by omega) (by omega) (by omega) (by omega) (by omega))
        (by simpa using hA0_last))
      (by change (stack'.drop 30744).take 168 = _; rw [← hB0_123]; exact slice_eq_of_getElem?_eq' fun j hj => hPres2 (30744 + j) (by omega) (by omega) (by omega) (by omega) (by omega))
      (by change (stack'.drop 30912).take 168 = _; rw [← hC0_123]; exact slice_eq_of_getElem?_eq' fun j hj => hPres2 (30912 + j) (by omega) (by omega) (by omega) (by omega) (by omega)))
    (slice504_of_three_blocks hLen' (by omega)
      (slice168_of_20_and_last (s0 := A0) (s1 := A1) (isHi := true) hLen' (by omega)
        (fun k hk => by rw [← hA1_20 k hk]; exact slice_eq_of_getElem?_eq' fun j hj => hPres2 (31080 + 8 * k + j) (by omega) (by omega) (by omega) (by omega) (by omega))
        (by simpa using hA1_last))
      (by change (stack'.drop 31248).take 168 = _; rw [← (by simpa using hB1_123 : (st123.drop 31248).take 168 = keccakExtractRate 21 B1)]; exact slice_eq_of_getElem?_eq' fun j hj => hPres2 (31248 + j) (by omega) (by omega) (by omega) (by omega) (by omega))
      (by change (stack'.drop 31416).take 168 = _; rw [← (by simpa using hC1_123 : (st123.drop 31416).take 168 = keccakExtractRate 21 C1)]; exact slice_eq_of_getElem?_eq' fun j hj => hPres2 (31416 + j) (by omega) (by omega) (by omega) (by omega) (by omega)))
    (slice504_of_three_blocks hLen' (by omega)
      hA2_full
      (slice168_of_lane21Expected8 (isHi := false) hLen' (by omega) hC8_2 hT5.2)
      (slice168_of_lane21Expected8 (isHi := false) hLen' (by omega) hC8_2 hT4.2))
    (slice504_of_three_blocks hLen' (by omega)
      (slice168_of_lane21Expected8 (isHi := true) hLen' (by omega) hC8_2 hT3.2)
      (slice168_of_lane21Expected8 (isHi := true) hLen' (by omega) hC8_2 hT2.2)
      (slice168_of_lane21Expected8 (isHi := true) hLen' (by omega) hC8_2 hT1.2))
    (fun idx hIdx h1 h2 => by
      rw [hPres2 idx hIdx (by omega) (by omega) (by omega) (by omega),
          hPres1Out idx hIdx h1 (by omega)])

/-- Call-free Tier-1 `BufReaches` island `b100 → K3 → b104 → K4 → b109 → K5 → b114 → K6 → b119..b126 → b128`:
    computes `B0..B3 = keccakF1600 A0..A3` and `C0..C3 = keccakF1600 B0..B3`, extracts all 4 × 504-byte
    3-block SHAKE128 squeezes into `stack[30576 + 504*l .. +504)`, establishes `c01Spills` and `c23Spills`,
    and hands off to `R1` (`b128`). -/
private theorem step_b100_b128_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rho stack3 : List (BitVec 8)}
    {A0 A1 A2 A3 : KeccakState} {i : Nat} {rs : RegEnv}
    (hAlign : (ab 0).toNat % 16 = 0)
    (hCache : KyberDecSetupCache (ab 0) rho stack3)
    (hA01 : SpillsHold A0 A1 a01RateSpills stack3)
    (hA23 : SpillsHold A2 A3 a23Spills stack3)
    (hK3In : SpillsHold A0 A1 k3Cfg.inSpills stack3)
    (hCont : ∀ stack4 : List (BitVec 8),
      KyberDecSetupCache (ab 0) rho stack4 →
      SpillsHold (keccakF1600 (keccakF1600 A0)) (keccakF1600 (keccakF1600 A1)) c01Spills stack4 →
      SpillsHold (keccakF1600 (keccakF1600 A2)) (keccakF1600 (keccakF1600 A3)) c23Spills stack4 →
      (stack4.drop 30576).take 504 =
        keccakExtractRate 21 A0 ++ keccakExtractRate 21 (keccakF1600 A0) ++ keccakExtractRate 21 (keccakF1600 (keccakF1600 A0)) →
      (stack4.drop 31080).take 504 =
        keccakExtractRate 21 A1 ++ keccakExtractRate 21 (keccakF1600 A1) ++ keccakExtractRate 21 (keccakF1600 (keccakF1600 A1)) →
      (stack4.drop 31584).take 504 =
        keccakExtractRate 21 A2 ++ keccakExtractRate 21 (keccakF1600 A2) ++ keccakExtractRate 21 (keccakF1600 (keccakF1600 A2)) →
      (stack4.drop 32088).take 504 =
        keccakExtractRate 21 A3 ++ keccakExtractRate 21 (keccakF1600 A3) ++ keccakExtractRate 21 (keccakF1600 (keccakF1600 A3)) →
      (∀ idx < 34800, (idx < 272 ∨ 304 ≤ idx) → (idx < 416 ∨ 2560 ≤ idx) → (idx < 30576 ∨ 32592 ≤ idx) →
        stack4[idx]? = stack3[idx]?) →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop 128
        (.int .w64 (BitVec.ofNat 64 i + 1#64) :: .int .w64 0#64 :: .int .w64 (ab 0 + 30587#64) ::
          b128PTail (ab 0) (symAddr 19) i
            (keccakF1600 (keccakF1600 A0)) (keccakF1600 (keccakF1600 A1))
            (keccakF1600 (keccakF1600 A2)) (keccakF1600 (keccakF1600 A3)))
        rs [.init (ab 0) .full stack4, .init (symAddr 19) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop 100
      (k3Cfg.inParams.map (KParamSpec.eval (fun j => (k2ScT i j).eval (fun | 0 => ab 0 | 1 => symAddr 19 | _ => 0#64))
        (symAddr 19) 0#64 A0 A1))
      rs [.init (ab 0) .full stack3, .init (symAddr 19) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  let B0 := keccakF1600 A0; let B1 := keccakF1600 A1
  let C0 := keccakF1600 B0; let C1 := keccakF1600 B1
  let B2 := keccakF1600 A2; let B3 := keccakF1600 A3
  let C2 := keccakF1600 B2; let C3 := keccakF1600 B3
  refine step_keccak24_of_check k3_check hCache.len hK3In ?_
  intro stK3 hLenK3 hPresK3 hExK3
  have hK3Out := (offsAllInSample16_preserves (by decide : offsAllInSample16 k3Cfg.writtenOffs = true) hPresK3).2
  have hA01_K3 := spillsHold_of_disjoint16 hA01 (by decide : spillsDisjointFrom16 a01RateSpills k3Cfg.writtenOffs = true) (by decide) hPresK3
  have hA23_K3 := spillsHold_of_disjoint16 hA23 (by decide : spillsDisjointFrom16 a23Spills k3Cfg.writtenOffs = true) (by decide) hPresK3
  refine step_b104_buf hAlign hLenK3 hExK3 ?_
  intro st104 hLen104 hB01_104 hPres104 _ hPresA01_104 hPresA23_104
  have hA01_104 := hPresA01_104 A0 A1 hA01_K3
  have hA23_104 := hPresA23_104 A2 A3 hA23_K3
  refine step_keccak24_of_check k4_check hLen104 (fun p hp => by cases hp) ?_
  intro stK4 hLenK4 hPresK4 hExK4
  have hK4Out := (offsAllInSample16_preserves (by decide : offsAllInSample16 k4Cfg.writtenOffs = true) hPresK4).2
  have hA01_K4 := spillsHold_of_disjoint16 hA01_104 (by decide : spillsDisjointFrom16 a01RateSpills k4Cfg.writtenOffs = true) (by decide) hPresK4
  have hA23_K4 := spillsHold_of_disjoint16 hA23_104 (by decide : spillsDisjointFrom16 a23Spills k4Cfg.writtenOffs = true) (by decide) hPresK4
  have hB01_K4 := spillsHold_of_disjoint16 hB01_104 (by decide : spillsDisjointFrom16 b01Spills k4Cfg.writtenOffs = true) (by decide) hPresK4
  refine step_b109_buf hAlign hLenK4 hExK4 hA23_K4 ?_
  intro st109 hLen109 hC01_109 hK5In_109 hPres109 hPresA01_109 hPresA23R_109 hPresB01_109
  have hA01_109 := hPresA01_109 A0 A1 hA01_K4
  have hA23R_109 := hPresA23R_109 A2 A3 (fun p hp => hA23_K4 p (List.mem_of_mem_filter hp))
  have hB01_109 := hPresB01_109 B0 B1 hB01_K4
  refine step_keccak24_of_check k5_check hLen109 hK5In_109 ?_
  intro stK5 hLenK5 hPresK5 hExK5
  have hK5Out := (offsAllInSample16_preserves (by decide : offsAllInSample16 k5Cfg.writtenOffs = true) hPresK5).2
  have hA01_K5 := spillsHold_of_disjoint16 hA01_109 (by decide : spillsDisjointFrom16 a01RateSpills k5Cfg.writtenOffs = true) (by decide) hPresK5
  have hA23R_K5 := spillsHold_of_disjoint16 hA23R_109 (by decide : spillsDisjointFrom16 a23RateSpills k5Cfg.writtenOffs = true) (by decide) hPresK5
  have hB01_K5 := spillsHold_of_disjoint16 hB01_109 (by decide : spillsDisjointFrom16 b01Spills k5Cfg.writtenOffs = true) (by decide) hPresK5
  have hC01_K5 := spillsHold_of_disjoint16 hC01_109 (by decide : spillsDisjointFrom16 c01Spills k5Cfg.writtenOffs = true) (by decide) hPresK5
  refine step_b114_buf hAlign hLenK5 hExK5 ?_
  intro st114 hLen114 hB23_114 hK6In_114 hPres114 hPresA01_114 hPresA23R_114 hPresB01_114 hPresC01_114
  have hA01_114 := hPresA01_114 A0 A1 hA01_K5
  have hA23R_114 := hPresA23R_114 A2 A3 hA23R_K5
  have hB01_114 := hPresB01_114 B0 B1 hB01_K5
  have hC01_114 := hPresC01_114 C0 C1 hC01_K5
  refine step_keccak24_of_check k6_check hLen114 hK6In_114 ?_
  intro stK6 hLenK6 hPresK6 hExK6
  have hK6Out := (offsAllInSample16_preserves (by decide : offsAllInSample16 k6Cfg.writtenOffs = true) hPresK6).2
  have hA01_K6 := spillsHold_of_disjoint16 hA01_114 (by decide : spillsDisjointFrom16 a01RateSpills k6Cfg.writtenOffs = true) (by decide) hPresK6
  have hA23R_K6 := spillsHold_of_disjoint16 hA23R_114 (by decide : spillsDisjointFrom16 a23RateSpills k6Cfg.writtenOffs = true) (by decide) hPresK6
  have hB01_K6 := spillsHold_of_disjoint16 hB01_114 (by decide : spillsDisjointFrom16 b01Spills k6Cfg.writtenOffs = true) (by decide) hPresK6
  have hC01_K6 := spillsHold_of_disjoint16 hC01_114 (by decide : spillsDisjointFrom16 c01Spills k6Cfg.writtenOffs = true) (by decide) hPresK6
  have hB23_K6 := spillsHold_of_disjoint16 hB23_114 (by decide : spillsDisjointFrom16 b23Spills k6Cfg.writtenOffs = true) (by decide) hPresK6
  have hCacheK6 : KyberDecSetupCache (ab 0) rho stK6 :=
    setupCache_preserved hCache hLenK6 fun idx hLt hIn => by
      rw [hK6Out idx (by omega) (by omega), hPres114 idx (by omega) (by omega) (by omega),
          hK5Out idx (by omega) (by omega), hPres109 idx (by omega) (by omega),
          hK4Out idx (by omega) (by omega), hPres104 idx (by omega) (by omega) (by omega),
          hK3Out idx (by omega) (by omega)]
  refine step_b119_b128_buf hAlign hCacheK6 hA01_K6 hB01_K6 hC01_K6 hA23R_K6 hB23_K6 hExK6 ?_
  intro st128 hCache128 hC01_128 hC23_128 hSq0 hSq1 hSq2 hSq3 hPres128
  refine hCont st128 hCache128 hC01_128 hC23_128 hSq0 hSq1 hSq2 hSq3 ?_
  intro idx hIdx hO1 hO2 hO3
  rw [hPres128 idx hIdx hO2 hO3, hK6Out idx hIdx hO2, hPres114 idx hIdx (by omega) hO2,
      hK5Out idx hIdx hO2, hPres109 idx hIdx hO2, hK4Out idx hIdx hO2,
      hPres104 idx hIdx (by omega) hO2, hK3Out idx hIdx hO2]


/-! ### Section 4e: Post-`R1` & Post-`R2` Clamp & Branch (`b166..b172`, `b225..b228`, via `MlKemV5SymEngine`) -/

private def clampGt255 (s : BitVec 64) : Bool :=
  evalCmpPred .uge .w64 s 255#64 && !evalCmpPred .eq .w64 (s - 255#64) 0#64

private def clampVal256 (s : BitVec 64) : BitVec 64 :=
  if clampGt255 s then 256#64 else s

private theorem bv64_sub_255_eq_zero {n : Nat} (hn : n ≤ 271) :
    evalCmpPred .eq .w64 (BitVec.ofNat 64 n - 255#64) 0#64 = decide (n = 255) := by
  by_cases h : n = 255
  · subst h; decide
  · simp only [evalCmpPred, h, decide_false, beq_eq_false_iff_ne]
    intro h0
    have h1 := congrArg (· + 255#64) h0
    simp only [BitVec.sub_add_cancel, BitVec.zero_add] at h1
    have h2 := congrArg BitVec.toNat h1
    simp only [BitVec.toNat_ofNat] at h2; omega

private theorem clampGt255_ofNat {n : Nat} (hn : n ≤ 271) :
    clampGt255 (BitVec.ofNat 64 n) = decide (256 ≤ n) := by
  unfold clampGt255
  rw [bv64_sub_255_eq_zero hn]
  simp only [evalCmpPred, BitVec.ule, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    show (255#64 : BitVec 64).toNat = 255 from rfl]
  by_cases h1 : 256 ≤ n
  · simp [h1, show 255 ≤ n by omega, show n ≠ 255 by omega]
  · by_cases h2 : n = 255
    · subst h2; decide
    · simp [h1, show ¬(255 ≤ n) by omega]

private theorem clampVal256_ofNat {n : Nat} (hn : n ≤ 271) :
    clampVal256 (BitVec.ofNat 64 n) = BitVec.ofNat 64 (min n 256) := by
  unfold clampVal256; rw [clampGt255_ofNat hn]
  by_cases h : 256 ≤ n
  · simp [h]
  · simp [h, Nat.min_eq_left (by omega : n ≤ 256)]

private theorem not_uge256_ofNat {n : Nat} (hn : n ≤ 271) :
    (!evalCmpPred .uge .w64 (BitVec.ofNat 64 n) 256#64) = decide (min n 256 < 256) := by
  rw [bv64_uge_256_iff n hn]; by_cases h : 256 ≤ n
  · simp [h]
  · simp [h, Nat.lt_of_not_le h]

private theorem not_clampGt255_ofNat {n : Nat} (hn : n ≤ 271) :
    (!clampGt255 (BitVec.ofNat 64 n)) = decide (min n 256 < 256) := by
  rw [clampGt255_ofNat hn]; by_cases h : 256 ≤ n
  · simp [h]
  · simp [h, Nat.lt_of_not_le h]

private def b173ArgsT (vi : BitVec 64) (f01 f23 : Nat → BitVec 128) : List TVal :=
  [ .val (.int .w64 (vi + 1#64)), .ptr 1 0, .ptr 0 28760, .ptr 0 4288, .ptr 0 28507, .ptr 0 28496, .ptr 0 34864,
    .val (.v128 (f01 22)), .val (.v128 (f01 0)), .val (.v128 (f01 4)), .val (.int .w64 vi),
    .ptr 0 26448, .val (.int .w64 256#64), .val (.int .w64 544#64),
    .val (.v128 (f01 1)), .val (.v128 (f23 12)), .val (.v128 (f01 10)), .val (.v128 (f01 20)),
    .val (.v128 (f01 23)), .val (.v128 (f01 9)), .val (.v128 (f23 14)), .val (.v128 (f01 17)),
    .val (.v128 (f01 16)), .val (.v128 (f23 20)), .val (.v128 (f01 7)), .val (.v128 (f23 22)),
    .val (.v128 (f01 11)), .val (.v128 (f01 12)), .val (.v128 (f01 21)), .val (.v128 (f23 13)),
    .val (.v128 (f23 19)), .val (.v128 (f01 8)), .val (.v128 (f01 18)), .val (.v128 (f23 6)),
    .val (.v128 (f23 21)), .val (.v128 (f01 24)), .val (.v128 (f01 13)), .val (.v128 (f01 2)) ]

private def b173Args (ab0 rcPtr : BitVec 64) (i : Nat) (C0 C1 C2 C3 : KeccakState) : List Val :=
  (b173ArgsT (BitVec.ofNat 64 i) (dualLane C0 C1) (dualLane C2 C3)).map
    (ExtVal.eval (fun | 0 => ab0 | 1 => rcPtr | _ => 0#64))

private def b229ArgsT (vi : BitVec 64) : List TVal :=
  [ .val (.int .w64 (vi + 1#64)), .ptr 1 0, .ptr 0 28760, .ptr 0 4288,
    .ptr 0 34864, .val (.int .w64 vi), .ptr 0 26448, .val (.int .w64 544#64) ]

private def b229Args (ab0 rcPtr : BitVec 64) (i : Nat) : List Val :=
  [ .int .w64 (BitVec.ofNat 64 i + 1#64), .int .w64 rcPtr, .int .w64 (ab0 + 28760#64),
    .int .w64 (ab0 + 4288#64), .int .w64 (ab0 + 34864#64), .int .w64 (BitVec.ofNat 64 i),
    .int .w64 (ab0 + 26448#64), .int .w64 544#64 ]

private def stepExtOpSelect (ecfg : ExtCfg) (symMap : SymId → Int → Option ExtVal)
    (allocaMap : AllocaId → Int → Option ExtVal) (op : Op) (senv : List ExtVal) (ebs : List ExtBuf) :
    Option (List ExtVal × List ExtBuf) :=
  match op with
  | .pure (.select (.int .w64)) [c, x, y] =>
    match extEnvGet senv c, extEnvGet senv x, extEnvGet senv y with
    | .val (.bool b), .val (.int .w64 vx), .val (.int .w64 vy) =>
      some (.val (.int .w64 (if b then vx else vy)) :: senv, ebs)
    | _, _, _ => stepExtOp ecfg symMap allocaMap op senv ebs
  | .isaRaw id [a, b] =>
    if Nat.beq id 0x0343 && Nat.beq a b then
      match extEnvGet senv a with
      | .val (.v128 v) => some (.val (.v128 v) :: senv, ebs)
      | _ => stepExtOp ecfg symMap allocaMap op senv ebs
    else stepExtOp ecfg symMap allocaMap op senv ebs
  | _ => stepExtOp ecfg symMap allocaMap op senv ebs

private theorem stepExtOpSelect_eq (ecfg : ExtCfg) (symMap : SymId → Int → Option ExtVal)
    (allocaMap : AllocaId → Int → Option ExtVal) (op : Op) (senv : List ExtVal) (ebs : List ExtBuf) :
    stepExtOpSelect ecfg symMap allocaMap op senv ebs = stepExtOp ecfg symMap allocaMap op senv ebs := by
  cases op with
  | pure p args =>
    cases p with
    | select ty =>
      cases ty with
      | int w =>
        cases w with
        | w64 =>
          match args with
          | [c, x, y] =>
            dsimp only [stepExtOpSelect]
            cases hc : extEnvGet senv c with
            | val vc => cases vc with
              | bool b => cases hx : extEnvGet senv x with
                | val vx => cases vx with
                  | int wx vx' => cases wx with
                    | w64 => cases hy : extEnvGet senv y with
                      | val vy => cases vy with
                        | int wy vy' => cases wy with
                          | w64 => cases b <;> simp only [stepExtOp, List.map_cons, List.map_nil, hc, hx, hy] <;> rfl
                          | _ => rfl
                        | _ => rfl
                      | _ => rfl
                    | _ => rfl
                  | _ => rfl
                | _ => rfl
              | _ => rfl
            | _ => rfl
          | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | isaRaw id args =>
    match args with
    | [a, b] =>
      dsimp only [stepExtOpSelect]
      cases hId : Nat.beq id 0x0343 with
      | false => rfl
      | true =>
        have hEqId : id = 0x0343 := Nat.eq_of_beq_eq_true hId
        subst hEqId
        cases hAb : Nat.beq a b with
        | false => rfl
        | true =>
          have hEqAb : a = b := Nat.eq_of_beq_eq_true hAb
          subst hEqAb
          simp only [Bool.true_and, ↓reduceIte]
          cases ha : extEnvGet senv a with
          | val va => cases va with
            | v128 v =>
              have hEq : stepExtOp ecfg symMap allocaMap (.isaRaw 0x0343 [a, a]) senv ebs =
                  some (.val (.v128 (v ||| v)) :: senv, ebs) := by
                simp only [stepExtOp, List.map_cons, List.map_nil, ha]; rfl
              rw [hEq, BitVec.or_self]
            | _ => rfl
          | _ => rfl
    | [] | [_] | _ :: _ :: _ :: _ => rfl
  | _ => rfl

private def stepExtOpsSelect (ecfg : ExtCfg) (symMap : SymId → Int → Option ExtVal)
    (allocaMap : AllocaId → Int → Option ExtVal) :
    List Op → List ExtVal → List ExtBuf → Option (List ExtVal × List ExtBuf)
  | [], senv, ebs => some (senv, ebs)
  | op :: rest, senv, ebs =>
    match stepExtOpSelect ecfg symMap allocaMap op senv ebs with
    | none => none
    | some (senv', ebs') =>
      match op with
      | .store _ _ _ =>
        MlKemV5SymEngine.strictExtBufs ebs' fun ebs'' =>
          stepExtOpsSelect ecfg symMap allocaMap rest senv' ebs''
      | _ =>
        MlKemV5SymEngine.strictExtHead senv' fun senv'' =>
          stepExtOpsSelect ecfg symMap allocaMap rest senv'' ebs'

private theorem stepExtOpsSelect_eq (ecfg : ExtCfg) (symMap : SymId → Int → Option ExtVal)
    (allocaMap : AllocaId → Int → Option ExtVal) :
    ∀ (ops : List Op) (senv : List ExtVal) (ebs : List ExtBuf),
      stepExtOpsSelect ecfg symMap allocaMap ops senv ebs = stepExtOpsFast ecfg symMap allocaMap ops senv ebs
  | [], _, _ => rfl
  | op :: rest, senv, ebs => by
    simp only [stepExtOpsSelect, stepExtOpsFast, stepExtOpSelect_eq]
    cases stepExtOp ecfg symMap allocaMap op senv ebs with
    | none => rfl
    | some r => cases op <;> simp only [MlKemV5SymEngine.strictExtHead_eq, MlKemV5SymEngine.strictExtBufs_eq, stepExtOpsSelect_eq]

private def stepExtBrAt (bid : BlockId) (sargs : List ExtVal) (ebs : List ExtBuf) :
    Option (BlockId × List ExtVal × List ExtBuf) :=
  match mlkemV5KyberDec_l1.blocks[bid]? with
  | none => none
  | some blk =>
    match blk.term with
    | .br nb na =>
      match stepExtOpsSelect extCfgAlignAny (symMapOfBase (fun _ => none)) (allocaMapOfBase b88AllocaMap) blk.ops sargs.reverse ebs with
      | none => none
      | some (senv', ebs') => some (nb, na.map (extEnvGet senv'), ebs')
    | _ => none

private def stepExtCondBrAt (bid : BlockId) (sargs : List ExtVal) (ebs : List ExtBuf) :
    Option (ExtVal × BlockId × List ExtVal × BlockId × List ExtVal × List ExtBuf) :=
  match mlkemV5KyberDec_l1.blocks[bid]? with
  | none => none
  | some blk =>
    match blk.term with
    | .condBr c tb ta fb fa =>
      match stepExtOpsSelect extCfgAlignAny (symMapOfBase (fun _ => none)) (allocaMapOfBase b88AllocaMap) blk.ops sargs.reverse ebs with
      | none => none
      | some (senv', ebs') => some (extEnvGet senv' c, tb, ta.map (extEnvGet senv'), fb, fa.map (extEnvGet senv'), ebs')
    | _ => none

private theorem stepExtBrAt_no_stores {bid nb : BlockId} {sargs nSArgs : List ExtVal} {ebs ebs' : List ExtBuf}
    (hNo : (blkOpsAt bid).all opNoStore = true)
    (hStep : stepExtBrAt bid sargs ebs = some (nb, nSArgs, ebs')) : ebs' = ebs := by
  unfold stepExtBrAt at hStep; unfold blkOpsAt at hNo
  cases hBlk : mlkemV5KyberDec_l1.blocks[bid]? with
  | none => rw [hBlk] at hStep; cases hStep
  | some blk =>
    rw [hBlk] at hStep hNo; dsimp only at hStep hNo
    cases hT : blk.term with
    | br _ _ =>
      rw [hT, stepExtOpsSelect_eq] at hStep
      cases hS : stepExtOpsFast extCfgAlignAny (symMapOfBase (fun _ => none)) (allocaMapOfBase b88AllocaMap) blk.ops sargs.reverse ebs with
      | none => rw [hS] at hStep; cases hStep
      | some res => rw [hS] at hStep; cases hStep; exact stepExtOpsFast_no_stores hNo hS
    | _ => rw [hT] at hStep; cases hStep

private theorem stepExtCondBrAt_no_stores {bid tb fb : BlockId} {cv : ExtVal}
    {sargs tSArgs fSArgs : List ExtVal} {ebs ebs' : List ExtBuf}
    (hNo : (blkOpsAt bid).all opNoStore = true)
    (hStep : stepExtCondBrAt bid sargs ebs = some (cv, tb, tSArgs, fb, fSArgs, ebs')) : ebs' = ebs := by
  unfold stepExtCondBrAt at hStep; unfold blkOpsAt at hNo
  cases hBlk : mlkemV5KyberDec_l1.blocks[bid]? with
  | none => rw [hBlk] at hStep; cases hStep
  | some blk =>
    rw [hBlk] at hStep hNo; dsimp only at hStep hNo
    cases hT : blk.term with
    | condBr _ _ _ _ _ =>
      rw [hT, stepExtOpsSelect_eq] at hStep
      cases hS : stepExtOpsFast extCfgAlignAny (symMapOfBase (fun _ => none)) (allocaMapOfBase b88AllocaMap) blk.ops sargs.reverse ebs with
      | none => rw [hS] at hStep; cases hStep
      | some res => rw [hS] at hStep; cases hStep; exact stepExtOpsFast_no_stores hNo hS
    | _ => rw [hT] at hStep; cases hStep

private theorem bufReaches_stepExtBrAt {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {bases : Nat → BitVec 64}
    {bid nb : BlockId} {sargs nSArgs : List ExtVal} {args : List Val} {ebs ebs' : List ExtBuf} {m : BufMem}
    (hAlign : (ab 0).toNat % 16 = 0) (hBase0 : bases 0 = ab 0)
    (hBases : ∀ i eb, ebs[i]? = some eb → eb.base = bases i)
    (hStep : stepExtBrAt bid sargs ebs = some (nb, nSArgs, ebs'))
    (hArgs : ExtEnvMatches bases sargs args) (hM : ExtBufsMatch bases ebs m)
    (hCont : ∀ nArgs m', ExtEnvMatches bases nSArgs nArgs → ExtBufsMatch bases ebs' m' →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop nb nArgs rs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop bid args rs m arm64BufRawSem := by
  unfold stepExtBrAt at hStep
  cases hBlk : mlkemV5KyberDec_l1.blocks[bid]? with
  | none => rw [hBlk] at hStep; cases hStep
  | some blk =>
    rw [hBlk] at hStep; dsimp only at hStep
    have hBr : stepExtBr extCfgAlignAny (symMapOfBase (fun _ => none)) (allocaMapOfBase b88AllocaMap) blk sargs ebs =
        some (nb, nSArgs, ebs') := by
      unfold stepExtBr
      cases hT : blk.term with
      | br nb0 na0 =>
        rw [hT, stepExtOpsSelect_eq] at hStep
        cases hS : stepExtOpsFast extCfgAlignAny (symMapOfBase (fun _ => none)) (allocaMapOfBase b88AllocaMap) blk.ops sargs.reverse ebs with
        | none => rw [hS] at hStep; cases hStep
        | some res => rw [hS] at hStep; simp only [MlKemV5SymEngine.strictExtValList_eq, MlKemV5SymEngine.strictExtBufs_eq]; exact hStep
      | _ => rw [hT] at hStep; cases hStep
    exact bufReaches_br_of_stepExtOpsFast_rel hBlk (fun _ => by rw [hBase0]; exact hAlign) hBases
      (symMapOfBase_eval_sound fun _ _ h => by cases h) (allocaMapOfBase_eval_sound (b88AllocaMap_sound bases ab hBase0))
      hBr hArgs hM hCont

private theorem bufReaches_stepExtCondBrAt {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {bases : Nat → BitVec 64}
    {bid tb fb : BlockId} {cv : ExtVal} {cond : Bool} {sargs tSArgs fSArgs : List ExtVal}
    {args : List Val} {ebs ebs' : List ExtBuf} {m : BufMem}
    (hAlign : (ab 0).toNat % 16 = 0) (hBase0 : bases 0 = ab 0)
    (hBases : ∀ i eb, ebs[i]? = some eb → eb.base = bases i)
    (hStep : stepExtCondBrAt bid sargs ebs = some (cv, tb, tSArgs, fb, fSArgs, ebs'))
    (hCond : cv = .val (.bool cond))
    (hArgs : ExtEnvMatches bases sargs args) (hM : ExtBufsMatch bases ebs m)
    (hCont : ∀ tArgs fArgs m', ExtEnvMatches bases tSArgs tArgs → ExtEnvMatches bases fSArgs fArgs →
      ExtBufsMatch bases ebs' m' →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        (if cond then tb else fb) (if cond then tArgs else fArgs) rs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop bid args rs m arm64BufRawSem := by
  unfold stepExtCondBrAt at hStep
  cases hBlk : mlkemV5KyberDec_l1.blocks[bid]? with
  | none => rw [hBlk] at hStep; cases hStep
  | some blk =>
    rw [hBlk] at hStep; dsimp only at hStep
    have hCBr : stepExtCondBr extCfgAlignAny (symMapOfBase (fun _ => none)) (allocaMapOfBase b88AllocaMap) blk sargs ebs =
        some (cv, tb, tSArgs, fb, fSArgs, ebs') := by
      unfold stepExtCondBr
      cases hT : blk.term with
      | condBr c0 tb0 ta0 fb0 fa0 =>
        rw [hT, stepExtOpsSelect_eq] at hStep
        cases hS : stepExtOpsFast extCfgAlignAny (symMapOfBase (fun _ => none)) (allocaMapOfBase b88AllocaMap) blk.ops sargs.reverse ebs with
        | none => rw [hS] at hStep; cases hStep
        | some res => rw [hS] at hStep; simp only [MlKemV5SymEngine.strictExtVal_eq, MlKemV5SymEngine.strictExtValList_eq, MlKemV5SymEngine.strictExtBufs_eq]; exact hStep
      | _ => rw [hT] at hStep; cases hStep
    refine bufReaches_condBr_of_stepExtOpsFast_rel hBlk (fun _ => by rw [hBase0]; exact hAlign) hBases
      (symMapOfBase_eval_sound fun _ _ h => by cases h) (allocaMapOfBase_eval_sound (b88AllocaMap_sound bases ab hBase0))
      hCBr (cond := cond) (by rw [hCond]; exact fun _ h => h) hArgs hM fun tArgs fArgs m' hT hF hM' => by
        have hC := hCont tArgs fArgs m' hT hF hM'
        cases cond <;> simpa using hC

private def mkClampEbs (ab0 rcPtr : BitVec 64) (st : List (BitVec 8))
    (c16 : List (Nat × BitVec 128)) (s : Fin 4 → BitVec 64) : List ExtBuf :=
  [{ base := ab0, len := 34800, constBytes := some st, readConst := false,
     slots := mkC16 c16 ++
       [(26448, .w64, .val (.int .w64 (s 0))), (26456, .w64, .val (.int .w64 (s 1))),
        (26464, .w64, .val (.int .w64 (s 2))), (26472, .w64, .val (.int .w64 (s 3)))] },
   { base := rcPtr, len := 192, dq := .discarded, constBytes := some keccakRcAtom.bytes, readConst := false }]

private theorem mkClampEbs_matches {bases : Nat → BitVec 64} {ab0 rcPtr : BitVec 64}
    {st : List (BitVec 8)} {c16 : List (Nat × BitVec 128)} {samp : Fin 4 → Nat}
    (hLen : st.length = 34800)
    (h16 : ∀ p ∈ c16, p.1 + 16 ≤ 34800 ∧ (st.drop p.1).take 16 = Val.encodeLE .w128 (.v128 p.2))
    (hSamp : ∀ l : Fin 4, (st.drop (26448 + 8 * l.1)).take 8 = leBytes64 (BitVec.ofNat 64 (samp l))) :
    ExtBufsMatch bases (mkClampEbs ab0 rcPtr st c16 (fun l => BitVec.ofNat 64 (samp l)))
      [.init ab0 .full st, .init rcPtr .discarded keccakRcAtom.bytes] := by
  refine extBufsMatch_cons ?_ (extBufsMatch_cons ?_ (extBufsMatch_nil bases))
  · simpa [mkClampEbs, hLen] using ExtBuf.Matches.init_slots (bases := bases) (base := ab0) (dq := .full) (bs := st)
      (slots := mkC16 c16 ++
        [(26448, .w64, .val (.int .w64 (BitVec.ofNat 64 (samp 0)))),
         (26456, .w64, .val (.int .w64 (BitVec.ofNat 64 (samp 1)))),
         (26464, .w64, .val (.int .w64 (BitVec.ofNat 64 (samp 2)))),
         (26472, .w64, .val (.int .w64 (BitVec.ofNat 64 (samp 3))))])
      (by omega) fun off w ev hMem => by
        simp only [mkC16, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with ⟨p, hp, hEq⟩ | hEq | hEq | hEq | hEq
        · cases hEq; have ⟨hF, hS⟩ := h16 p hp
          exact ⟨by simp only [MemW.bytes]; omega, by rw [hS, Val.decodeLE_encodeLE (w := .w128) (v := .v128 p.2) rfl]; rfl⟩
        · cases hEq; exact ⟨by simp only [MemW.bytes]; omega, by simpa [ExtVal.Matches, ← val_encodeLE_w64_eq_leBytes64, val_decodeLE_encodeLE_w64] using congrArg (Val.decodeLE .w64) (hSamp 0)⟩
        · cases hEq; exact ⟨by simp only [MemW.bytes]; omega, by simpa [ExtVal.Matches, ← val_encodeLE_w64_eq_leBytes64, val_decodeLE_encodeLE_w64] using congrArg (Val.decodeLE .w64) (hSamp 1)⟩
        · cases hEq; exact ⟨by simp only [MemW.bytes]; omega, by simpa [ExtVal.Matches, ← val_encodeLE_w64_eq_leBytes64, val_decodeLE_encodeLE_w64] using congrArg (Val.decodeLE .w64) (hSamp 2)⟩
        · cases hEq; exact ⟨by simp only [MemW.bytes]; omega, by simpa [ExtVal.Matches, ← val_encodeLE_w64_eq_leBytes64, val_decodeLE_encodeLE_w64] using congrArg (Val.decodeLE .w64) (hSamp 3)⟩
  · simpa [mkClampEbs, keccakRcAtom_bytes_len] using ExtBuf.Matches.init_slots (bases := bases)
      (base := rcPtr) (dq := .discarded) (bs := keccakRcAtom.bytes) (slots := []) (by rw [keccakRcAtom_bytes_len]; omega) (fun _ _ _ h => by cases h)

private def b166TreeEval (inArgs : List ExtVal) (ebs0 : List ExtBuf) :=
  match stepExtCondBrAt 166 inArgs ebs0 with
  | some (c3, 171, a171, 167, a167, ebs1) =>
    match stepExtBrAt 171 a171 ebs1, stepExtCondBrAt 167 a167 ebs1 with
    | some (173, a173_3, ebs1a), some (c2, 172, a172_2, 168, a168, ebs1b) =>
      match stepExtBrAt 172 a172_2 ebs1b, stepExtCondBrAt 168 a168 ebs1b with
      | some (173, a173_2, ebs1c), some (c1, 172, a172_1, 169, a169, ebs1d) =>
        match stepExtBrAt 172 a172_1 ebs1d, stepExtCondBrAt 169 a169 ebs1d with
        | some (173, a173_1, ebs1e), some (c0, 229, a229, 170, a170, ebs1f) =>
          match stepExtBrAt 170 a170 ebs1f with
          | some (173, a173_0, ebs1g) =>
            some (c3, c2, c1, c0, a173_3, a173_2, a173_1, a173_0, a229, ebs1, ebs1a, ebs1b, ebs1c, ebs1d, ebs1e, ebs1f, ebs1g)
          | _ => none
        | _, _ => none
      | _, _ => none
    | _, _ => none
  | _ => none

private theorem b166TreeEval_elim {inArgs : List ExtVal} {ebs0 : List ExtBuf}
    {c3 c2 c1 c0 : ExtVal} {a173_3 a173_2 a173_1 a173_0 a229 : List ExtVal}
    {ebs1 ebs1a ebs1b ebs1c ebs1d ebs1e ebs1f ebs1g : List ExtBuf}
    (h : b166TreeEval inArgs ebs0 =
      some (c3, c2, c1, c0, a173_3, a173_2, a173_1, a173_0, a229, ebs1, ebs1a, ebs1b, ebs1c, ebs1d, ebs1e, ebs1f, ebs1g)) :
    ∃ a171 a167 a172_2 a168 a172_1 a169 a170,
      stepExtCondBrAt 166 inArgs ebs0 = some (c3, 171, a171, 167, a167, ebs1) ∧
      stepExtBrAt 171 a171 ebs1 = some (173, a173_3, ebs1a) ∧
      stepExtCondBrAt 167 a167 ebs1 = some (c2, 172, a172_2, 168, a168, ebs1b) ∧
      stepExtBrAt 172 a172_2 ebs1b = some (173, a173_2, ebs1c) ∧
      stepExtCondBrAt 168 a168 ebs1b = some (c1, 172, a172_1, 169, a169, ebs1d) ∧
      stepExtBrAt 172 a172_1 ebs1d = some (173, a173_1, ebs1e) ∧
      stepExtCondBrAt 169 a169 ebs1d = some (c0, 229, a229, 170, a170, ebs1f) ∧
      stepExtBrAt 170 a170 ebs1f = some (173, a173_0, ebs1g) := by
  unfold b166TreeEval at h
  split at h; swap; · cases h
  split at h; swap; · cases h
  split at h; swap; · cases h
  split at h; swap; · cases h
  split at h; swap; · cases h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨_, _, _, _, _, _, _, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩

set_option maxRecDepth 16384 in
/-- Step `b166..b172` (post-`R1` clamp & branch):
    clamps `sampled[0..3]` at `stack[26448..26480)` to `min (samp l) 256`, preserving all other bytes;
    if all 4 `min (samp l) 256 = 256` branches to `b229`, otherwise enters refill loop `b173`. -/
private theorem step_b166_b172_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {stack : List (BitVec 8)}
    {C0 C1 C2 C3 : KeccakState} {samp : Fin 4 → Nat} {i : Nat} {rs : RegEnv}
    (hAlign : (ab 0).toNat % 16 = 0)
    (hLen : stack.length = 34800)
    (hSampLe : ∀ l : Fin 4, samp l ≤ 271)
    (hSampSl : ∀ l : Fin 4, (stack.drop (26448 + 8 * l.1)).take 8 = leBytes64 (BitVec.ofNat 64 (samp l)))
    (hC01 : SpillsHold C0 C1 c01Spills stack)
    (hC23 : SpillsHold C2 C3 c23Spills stack)
    (hContDone : ∀ stack' : List (BitVec 8),
      stack'.length = 34800 →
      (∀ l : Fin 4, min (samp l) 256 = 256) →
      (∀ idx < 34800, (idx < 26448 ∨ 26480 ≤ idx) → stack'[idx]? = stack[idx]?) →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        229 (b229Args (ab 0) (symAddr 19) i) rs [.init (ab 0) .full stack', .init (symAddr 19) .discarded keccakRcAtom.bytes] arm64BufRawSem)
    (hContRefill : ∀ stack' : List (BitVec 8),
      stack'.length = 34800 →
      (∃ l : Fin 4, min (samp l) 256 < 256) →
      (∀ l : Fin 4, (stack'.drop (26448 + 8 * l.1)).take 8 = leBytes64 (BitVec.ofNat 64 (min (samp l) 256))) →
      SpillsHold C0 C1 refillC01Spills stack' →
      SpillsHold C2 C3 refillC23Spills stack' →
      (∀ idx < 34800, (idx < 26448 ∨ 26480 ≤ idx) → stack'[idx]? = stack[idx]?) →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        173 (b173Args (ab 0) (symAddr 19) i C0 C1 C2 C3) rs [.init (ab 0) .full stack', .init (symAddr 19) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      166 (.int .w64 (BitVec.ofNat 64 i + 1#64) :: b128PTail (ab 0) (symAddr 19) i C0 C1 C2 C3)
      rs [.init (ab 0) .full stack, .init (symAddr 19) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun | 0 => ab 0 | 1 => symAddr 19 | _ => 0#64
  let vi : BitVec 64 := BitVec.ofNat 64 i
  let f01 := dualLane C0 C1; let f23 := dualLane C2 C3
  let s : Fin 4 → BitVec 64 := fun l => BitVec.ofNat 64 (samp l)
  let c16 := (c01Spills.map fun p => (p.1, f01 p.2)) ++ (c23Spills.map fun p => (p.1, f23 p.2))
  let ebs0 := mkClampEbs (ab 0) (symAddr 19) stack c16 s
  let inArgs := .val (.int .w64 (vi + 1#64)) :: b128PTailT vi f01 f23
  -- Evaluate & check ALL 9 blocks of b166..b172 in ONE single rfl!
  let checkB166 := fun (a r v : BitVec 64) (st : List (BitVec 8)) (g01 g23 : Nat → BitVec 128) (sv : Fin 4 → BitVec 64) =>
    match b166TreeEval (.val (.int .w64 (v + 1#64)) :: b128PTailT v g01 g23)
            (mkClampEbs a r st ((c01Spills.map fun p => (p.1, g01 p.2)) ++ (c23Spills.map fun p => (p.1, g23 p.2))) sv) with
    | some (c3, c2, c1, c0, a173_3, a173_2, a173_1, a173_0, a229, [eb0, eb1], _, _, _, _, _, _, _) =>
      some (c3, c2, c1, c0, a173_3, a173_2, a173_1, a173_0, a229,
            eb0.base, eb0.len, eb0.dq, eb0.constBytes,
            eb0.clobbered.all (fun p => 26448 ≤ p.1 && p.1 + p.2 ≤ 26480),
            lookupSlot 26448 .w64 eb0.slots, lookupSlot 26456 .w64 eb0.slots,
            lookupSlot 26464 .w64 eb0.slots, lookupSlot 26472 .w64 eb0.slots, eb1)
    | _ => none
  have hOne : ∀ (a r v : BitVec 64) (st : List (BitVec 8)) (g01 g23 : Nat → BitVec 128) (sv : Fin 4 → BitVec 64),
      checkB166 a r v st g01 g23 sv =
      some (.val (.bool (!evalCmpPred .uge .w64 (sv 3) 256#64)), .val (.bool (!evalCmpPred .uge .w64 (sv 2) 256#64)),
            .val (.bool (!evalCmpPred .uge .w64 (sv 1) 256#64)), .val (.bool (clampGt255 (sv 0))),
            b173ArgsT v g01 g23, b173ArgsT v g01 g23, b173ArgsT v g01 g23, b173ArgsT v g01 g23,
            b229ArgsT v, a, 34800, .full, some st, true,
            some (.val (.int .w64 (clampVal256 (sv 0)))), some (.val (.int .w64 (clampVal256 (sv 1)))),
            some (.val (.int .w64 (clampVal256 (sv 2)))), some (.val (.int .w64 (clampVal256 (sv 3)))),
            { base := r, len := 192, dq := .discarded, constBytes := some keccakRcAtom.bytes, readConst := false }) := by
    intro _ _ _ _ _ _ _; rfl
  have hInst := hOne (ab 0) (symAddr 19) vi stack f01 f23 s
  dsimp only [checkB166] at hInst
  cases hTree : b166TreeEval inArgs ebs0 with
  | none => rw [hTree] at hInst; cases hInst
  | some tup =>
    rw [hTree] at hInst
    rcases tup with ⟨c3, c2, c1, c0, a173_3, a173_2, a173_1, a173_0, a229, ebs1, ebs1a, ebs1b, ebs1c, ebs1d, ebs1e, ebs1f, ebs1g⟩
    cases hEbs1 : ebs1 with
    | nil => rw [hEbs1] at hInst; cases hInst
    | cons eb0 ebs1t =>
      cases ebs1t with
      | nil => rw [hEbs1] at hInst; cases hInst
      | cons eb1 ebs1tt =>
        cases ebs1tt with
        | cons _ _ => rw [hEbs1] at hInst; cases hInst
        | nil =>
          rw [hEbs1] at hInst
          simp only [Option.some.injEq, Prod.mk.injEq] at hInst
          obtain ⟨hC3, hC2, hC1, hC0, hO3, hO2, hO1, hO0, hA229, hEb0B, hEb0L, hEb0D, hEb0C, hEb0Cl, hSl0, hSl1, hSl2, hSl3, hEb1Eq⟩ := hInst
          obtain ⟨a171, a167, a172_2, a168, a172_1, a169, a170, hS166, hS171, hS167, hS172a, hS168, hS172b, hS169, hS170⟩ := b166TreeEval_elim hTree
          have hE1a : ebs1a = ebs1 := stepExtBrAt_no_stores (by decide) hS171
          have hE1b : ebs1b = ebs1 := stepExtCondBrAt_no_stores (by decide) hS167
          have hE1c : ebs1c = ebs1 := (stepExtBrAt_no_stores (by decide) hS172a).trans hE1b
          have hE1d : ebs1d = ebs1 := (stepExtCondBrAt_no_stores (by decide) hS168).trans hE1b
          have hE1e : ebs1e = ebs1 := (stepExtBrAt_no_stores (by decide) hS172b).trans hE1d
          have hE1f : ebs1f = ebs1 := (stepExtCondBrAt_no_stores (by decide) hS169).trans hE1d
          have hE1g : ebs1g = ebs1 := (stepExtBrAt_no_stores (by decide) hS170).trans hE1f
          have hX3 : MlKemV5SymEngine.extEnvAllExact a173_3 = true := by rw [hO3]; rfl
          have hX2 : MlKemV5SymEngine.extEnvAllExact a173_2 = true := by rw [hO2]; rfl
          have hX1 : MlKemV5SymEngine.extEnvAllExact a173_1 = true := by rw [hO1]; rfl
          have hX0 : MlKemV5SymEngine.extEnvAllExact a173_0 = true := by rw [hO0]; rfl
          have hBases0 : ∀ j eb, ebs0[j]? = some eb → eb.base = bases j := by
            intro j eb h; match j with | 0 | 1 => cases h; rfl | _ + 2 => cases h
          have hBases1 : ∀ j eb, ebs1[j]? = some eb → eb.base = bases j := by
            rw [hEbs1]; intro j eb h; match j with | 0 => cases h; exact hEb0B | 1 => cases h; rw [hEb1Eq]; rfl | _ + 2 => cases h
          have hExtract1 : ∀ m1, ExtBufsMatch bases ebs1 m1 →
              ∃ st1 : List (BitVec 8),
                m1 = [.init (ab 0) .full st1, .init (symAddr 19) .discarded keccakRcAtom.bytes] ∧
                st1.length = 34800 ∧
                (∀ l : Fin 4, (st1.drop (26448 + 8 * l.1)).take 8 = leBytes64 (BitVec.ofNat 64 (min (samp l) 256))) ∧
                (∀ idx < 34800, (idx < 26448 ∨ 26480 ≤ idx) → st1[idx]? = stack[idx]?) := by
            intro m1 hM1
            rw [hEbs1] at hM1
            obtain ⟨c0_, r1, rfl, hM0, hT1⟩ := extBufsMatch_cons_elim hM1
            obtain ⟨c1_, r2, rfl, hM1_, hT2⟩ := extBufsMatch_cons_elim hT1
            rw [hEb1Eq] at hM1_
            rw [extBufsMatch_nil_elim hT2, extBuf_matches_unchanged hM1_ rfl keccakRcAtom_bytes_len rfl]
            have hM0' := hM0
            rcases hM0 with ⟨st1, rfl, hL1, _, _, _, _⟩
            rw [hEb0B, hEb0D] at hM0' ⊢; rw [hEb0L] at hL1
            refine ⟨st1, rfl, hL1, fun l => ?_, fun idx _ hOut => extBuf_get_untouched_byte hM0' hEb0C (by
              rw [allDisjoint, List.all_eq_true]; intro q hq
              have hQ := List.all_eq_true.mp hEb0Cl q hq
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hQ
              rw [disjointRange_iff]; omega)⟩
            fin_cases l
            · simpa [s, clampVal256_ofNat (hSampLe 0), val_encodeLE_w64_eq_leBytes64] using (hM0'.get_slot64 hSl0).2
            · simpa [s, clampVal256_ofNat (hSampLe 1), val_encodeLE_w64_eq_leBytes64] using (hM0'.get_slot64 hSl1).2
            · simpa [s, clampVal256_ofNat (hSampLe 2), val_encodeLE_w64_eq_leBytes64] using (hM0'.get_slot64 hSl2).2
            · simpa [s, clampVal256_ofNat (hSampLe 3), val_encodeLE_w64_eq_leBytes64] using (hM0'.get_slot64 hSl3).2
          have hFinishRefill : ∀ m1, ExtBufsMatch bases ebs1 m1 → (∃ l : Fin 4, min (samp l) 256 < 256) →
              BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
                173 (b173Args (ab 0) (symAddr 19) i C0 C1 C2 C3) rs m1 arm64BufRawSem := by
            intro m1 hM1 hEx
            obtain ⟨st1, rfl, hL1, hSamp1, hPres1⟩ := hExtract1 m1 hM1
            have hRef01 : SpillsHold C0 C1 refillC01Spills st1 := by
              have hSub : ∀ p ∈ refillC01Spills, p ∈ c01Spills ∧ p.1 + 16 ≤ 26448 := by decide
              intro p hp; rw [← hC01 p (hSub p hp).1]
              exact slice_eq_of_getElem?_eq' fun k hk => hPres1 (p.1 + k) (by have := (hSub p hp).2; omega) (by have := (hSub p hp).2; omega)
            have hRef23 : SpillsHold C2 C3 refillC23Spills st1 := by
              have hSub : ∀ p ∈ refillC23Spills, p ∈ c23Spills ∧ p.1 + 16 ≤ 26448 := by decide
              intro p hp; rw [← hC23 p (hSub p hp).1]
              exact slice_eq_of_getElem?_eq' fun k hk => hPres1 (p.1 + k) (by have := (hSub p hp).2; omega) (by have := (hSub p hp).2; omega)
            exact hContRefill st1 hL1 hEx hSamp1 hRef01 hRef23 hPres1
          have hM0 : ExtBufsMatch bases ebs0 [.init (ab 0) .full stack, .init (symAddr 19) .discarded keccakRcAtom.bytes] := by
            refine mkClampEbs_matches hLen ?_ hSampSl
            have hF1 : ∀ p ∈ c01Spills, p.1 + 16 ≤ 34800 := by decide
            have hF2 : ∀ p ∈ c23Spills, p.1 + 16 ≤ 34800 := by decide
            intro p hp; simp only [c16, List.mem_append, List.mem_map] at hp
            rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
            · exact ⟨hF1 q hq, hC01 q hq⟩
            · exact ⟨hF2 q hq, hC23 q hq⟩
          have hInM : ExtEnvMatches bases inArgs (.int .w64 (BitVec.ofNat 64 i + 1#64) :: b128PTail (ab 0) (symAddr 19) i C0 C1 C2 C3) := by
            have hExIn : MlKemV5SymEngine.extEnvAllExact inArgs = true := rfl
            simpa [inArgs, b128PTail, ExtVal.eval, bases, vi, f01, f23] using extEnvMatches_map_eval (bases := bases) hExIn
          refine bufReaches_stepExtCondBrAt (bases := bases) hAlign rfl hBases0 hS166 (cond := decide (min (samp 3) 256 < 256))
            (by rw [hC3]; exact congrArg (fun b => ExtVal.val (.bool b)) (not_uge256_ofNat (hSampLe 3))) hInM hM0 fun t3 f3 m1 hT3 hF3 hM1 => ?_
          by_cases h3 : min (samp 3) 256 < 256
          · simp only [h3, decide_true, ↓reduceIte]
            refine bufReaches_stepExtBrAt (bases := bases) hAlign rfl hBases1 hS171 hT3 hM1 fun a173 m2 hA hM2 => ?_
            rw [hE1a] at hM2; rw [extEnvMatches_eq_map_eval hX3 hA, hO3]
            exact hFinishRefill m2 hM2 ⟨3, h3⟩
          · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]
            refine bufReaches_stepExtCondBrAt (bases := bases) hAlign rfl hBases1 hS167 (cond := decide (min (samp 2) 256 < 256))
              (by rw [hC2]; exact congrArg (fun b => ExtVal.val (.bool b)) (not_uge256_ofNat (hSampLe 2))) hF3 hM1 fun t2 f2 m2 hT2 hF2 hM2 => ?_
            rw [hE1b] at hM2
            by_cases h2 : min (samp 2) 256 < 256
            · simp only [h2, decide_true, ↓reduceIte]
              refine bufReaches_stepExtBrAt (bases := bases) hAlign rfl hBases1 (by rw [← hE1b]; exact hS172a) hT2 hM2 fun a173 m3 hA hM3 => ?_
              rw [hE1c] at hM3; rw [extEnvMatches_eq_map_eval hX2 hA, hO2]
              exact hFinishRefill m3 hM3 ⟨2, h2⟩
            · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
              refine bufReaches_stepExtCondBrAt (bases := bases) hAlign rfl hBases1 (by rw [← hE1b]; exact hS168) (cond := decide (min (samp 1) 256 < 256))
                (by rw [hC1]; exact congrArg (fun b => ExtVal.val (.bool b)) (not_uge256_ofNat (hSampLe 1))) hF2 hM2 fun t1 f1 m3 hT1 hF1 hM3 => ?_
              rw [hE1d] at hM3
              by_cases h1 : min (samp 1) 256 < 256
              · simp only [h1, decide_true, ↓reduceIte]
                refine bufReaches_stepExtBrAt (bases := bases) hAlign rfl hBases1 (by rw [← hE1d]; exact hS172b) hT1 hM3 fun a173 m4 hA hM4 => ?_
                rw [hE1e] at hM4; rw [extEnvMatches_eq_map_eval hX1 hA, hO1]
                exact hFinishRefill m4 hM4 ⟨1, h1⟩
              · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
                refine bufReaches_stepExtCondBrAt (bases := bases) hAlign rfl hBases1 (by rw [← hE1d]; exact hS169) (cond := decide (256 ≤ samp 0))
                  (by rw [hC0]; exact congrArg (fun b => ExtVal.val (.bool b)) (clampGt255_ofNat (hSampLe 0))) hF1 hM3 fun t0 f0 m4 hT0 hF0 hM4 => ?_
                rw [hE1f] at hM4
                by_cases h0 : 256 ≤ samp 0
                · simp only [h0, decide_true, ↓reduceIte]
                  rw [hA229] at hT0
                  have hEq229 : t0 = b229Args (ab 0) (symAddr 19) i := by
                    rw [extEnvMatches_eq_map_eval (by rfl) hT0]; rfl
                  obtain ⟨st4, rfl, hL4, _, hPres4⟩ := hExtract1 m4 hM4
                  rw [hEq229]
                  refine hContDone st4 hL4 (fun l => by
                    fin_cases l
                    · change min (samp 0) 256 = 256; omega
                    · change min (samp 1) 256 = 256; omega
                    · change min (samp 2) 256 = 256; omega
                    · change min (samp 3) 256 = 256; omega) hPres4
                · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
                  refine bufReaches_stepExtBrAt (bases := bases) hAlign rfl hBases1 (by rw [← hE1f]; exact hS170) hF0 hM4 fun a173 m5 hA hM5 => ?_
                  rw [hE1g] at hM5; rw [extEnvMatches_eq_map_eval hX0 hA, hO0]
                  exact hFinishRefill m5 hM5 ⟨0, by omega⟩

private def k7ScTV (vi : BitVec 64) : Nat → TVal
  | 0 => .val (.int .w64 (vi + 1#64))
  | 3 => .ptr 0 28760
  | 4 => .ptr 0 4288
  | 5 => .ptr 0 28507
  | 6 => .ptr 0 28496
  | 7 => .ptr 0 34864
  | 10 => .val (.int .w64 vi)
  | 11 => .ptr 0 26448
  | 12 => .val (.int .w64 256#64)
  | 13 => .val (.int .w64 544#64)
  | _ => .val (.int .w64 0#64)

private def k7ScT (i : Nat) : Nat → TVal := k7ScTV (BitVec.ofNat 64 i)

private def b173New23 : List (Nat × Nat) :=
  [(1184, 20), (1312, 21), (1808, 22), (1856, 12), (2368, 13), (2384, 19), (2400, 6), (2416, 14)]

section
set_option maxRecDepth 16384

private theorem b173_check (vi : BitVec 64) (f01 f23 : Nat → BitVec 128) :
    evalLogChainSummary mlkemV5KyberDec_l1 rowSymMap b88AllocaMap 1 173 (b173ArgsT vi f01 f23)
      (mkLogRd (refillC01Spills.map fun p => (p.1, f01 p.2)))
      (b173New23.map Prod.fst) []
      (fun w => w.all (fun o => 416 ≤ o && o + 8 ≤ 2560) &&
        spillsDisjointFrom8 refillC23Spills w && spillsDisjointFrom8 k7Cfg.inSpills w) =
    some ⟨174, k7Cfg.inParams.map (kParamToTValWith (k7ScTV vi) f01),
          b173New23.map (fun p => some (f23 p.2)), [], true⟩ := by
  rfl_kernel

end

private theorem step_b173_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {stack : List (BitVec 8)}
    {C0 C1 C2 C3 : KeccakState} {i : Nat} {rs : RegEnv}
    (hAlign : (ab 0).toNat % 16 = 0)
    (hLen : stack.length = 34800)
    (hC01 : SpillsHold C0 C1 refillC01Spills stack)
    (hC23 : SpillsHold C2 C3 refillC23Spills stack)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 34800 →
      SpillsHold C0 C1 k7Cfg.inSpills stack' →
      SpillsHold C2 C3 c23Spills stack' →
      (∀ idx < 34800, (idx < 416 ∨ 2560 ≤ idx) → stack'[idx]? = stack[idx]?) →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop 174
        (k7Cfg.inParams.map (KParamSpec.eval (fun j => (k7ScT i j).eval (fun | 0 => ab 0 | 1 => symAddr 19 | _ => 0#64))
          (symAddr 19) 0#64 C0 C1))
        rs [.init (ab 0) .full stack', .init (symAddr 19) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop 173
      (b173Args (ab 0) (symAddr 19) i C0 C1 C2 C3)
      rs [.init (ab 0) .full stack, .init (symAddr 19) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun | 0 => ab 0 | 1 => symAddr 19 | _ => 0#64
  have hRd : ∀ w off ev, mkLogRd (refillC01Spills.map fun p => (p.1, dualLane C0 C1 p.2)) [] 0 w off = some ev →
      off + w.bytes ≤ 34800 ∧ Val.decodeLE w ((stack.drop off).take w.bytes) = ev.eval bases := by
    have hF : refillC01Spills.all (fun p => p.1 + 16 ≤ 34800) = true := by decide
    simp only [List.all_eq_true, decide_eq_true_eq] at hF
    refine mkLogRd_sound (fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact ⟨hF q hq, hC01 q hq⟩) (fun _ h => by cases h)
  refine bufReaches_logChain_of_summary (bases := bases) (stack0 := stack)
    (mTail := [.init (symAddr 19) .discarded keccakRcAtom.bytes])
    hAlign hLen (rowSymMap_sound (ab 0) symAddr) (b88AllocaMap_sound bases ab rfl)
    hRd (fun _ _ _ _ h => by cases h) (b173_check (BitVec.ofNat 64 i) (dualLane C0 C1) (dualLane C2 C3)) ?_
  intro wl stack' hStEq hLen' hVal h16 _ hWr hPres
  rw [show k7ScTV (BitVec.ofNat 64 i) = k7ScT i from rfl, kParam_map_eval_in bases (rcPtr := symAddr 19) rfl (k7ScT i) C0 C1 k7Cfg.inParams]
  simp only [Bool.and_eq_true] at hWr
  rcases hWr with ⟨⟨hWrB, hDisjRef23⟩, hDisjK7In⟩
  have hK7In' : SpillsHold C0 C1 k7Cfg.inSpills stack' :=
    spillsHold_of_disjoint8 (fun p hp => hC01 p ((by decide : ∀ p ∈ k7Cfg.inSpills, p ∈ refillC01Spills) p hp))
      hDisjK7In (by decide) hPres
  have hC23' : SpillsHold C2 C3 c23Spills stack' := by
    subst hStEq; exact spillsHold_merge_wlog16 hLen hVal hC23 hDisjRef23 (by decide) h16 (by decide)
  refine hCont stack' hLen' hK7In' hC23' fun idx hIdx hOut => hPres idx hIdx fun o ho => ?_
  have := List.all_eq_true.mp hWrB o ho; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; omega

private def k8ScTV (vi : BitVec 64) (f01 : Nat → BitVec 128) : Nat → TVal
  | 0 => .val (.int .w64 (vi + 1#64))
  | 1 => .val (.int .w64 (lane64 (f01 20) 1))
  | 2 => .val (.int .w64 ((f01 20).truncate 64))
  | 5 => .ptr 0 28760
  | 6 => .ptr 0 4288
  | 7 => .ptr 0 28507
  | 8 => .ptr 0 28496
  | 9 => .ptr 0 34864
  | 10 => .val (.int .w64 vi)
  | 11 => .ptr 0 26448
  | 12 => .val (.int .w64 256#64)
  | 13 => .val (.int .w64 544#64)
  | _ => .val (.int .w64 0#64)

private def k8ScT (i : Nat) (D0 D1 : KeccakState) : Nat → TVal :=
  k8ScTV (BitVec.ofNat 64 i) (dualLane D0 D1)

private def d01ZipSpills (f01 : Nat → BitVec 128) : List (Nat × BitVec 128) :=
  [ (1536, simdZip1_2d (f01 18) (f01 19)), (1552, simdZip1_2d (f01 16) (f01 17)),
    (1568, simdZip1_2d (f01 14) (f01 15)), (1584, simdZip1_2d (f01 12) (f01 13)),
    (1600, simdZip1_2d (f01 10) (f01 11)), (1616, simdZip1_2d (f01 8) (f01 9)),
    (1632, simdZip1_2d (f01 6) (f01 7)),   (1648, simdZip1_2d (f01 4) (f01 5)),
    (1664, simdZip1_2d (f01 2) (f01 3)),   (1680, simdZip1_2d (f01 0) (f01 1)),
    (1696, simdZip2_2d (f01 18) (f01 19)), (1712, simdZip2_2d (f01 16) (f01 17)),
    (1728, simdZip2_2d (f01 14) (f01 15)), (1744, simdZip2_2d (f01 12) (f01 13)),
    (1760, simdZip2_2d (f01 10) (f01 11)), (1776, simdZip2_2d (f01 8) (f01 9)),
    (1792, simdZip2_2d (f01 6) (f01 7)),   (1968, simdZip2_2d (f01 4) (f01 5)),
    (1984, simdZip2_2d (f01 2) (f01 3)),   (2064, simdZip2_2d (f01 0) (f01 1)) ]

private def d01ZipOffs : List Nat :=
  [1536, 1552, 1568, 1584, 1600, 1616, 1632, 1648, 1664, 1680,
   1696, 1712, 1728, 1744, 1760, 1776, 1792, 1968, 1984, 2064]

private def c01New178 : List (Nat × Nat) :=
  c01Spills.filter fun p => !(k7Cfg.exitSpills.any fun q => q.1 == p.1)

section
set_option maxRecDepth 16384

private theorem b178_b180_check (vi : BitVec 64) (f01 f23 : Nat → BitVec 128) :
    let rd := mkLogRd ((k7Cfg.exitSpills.map fun p => (p.1, f01 p.2)) ++ (c23Spills.map fun p => (p.1, f23 p.2)))
    let wrP := fun w => w.all (fun o => 416 ≤ o && o + 8 ≤ 2560) &&
      spillsDisjointFrom8 k7Cfg.exitSpills w && spillsDisjointFrom8 c23Spills w
    evalLogTwoDisjoint rowSymMap b88AllocaMap 178 179
      (k7Cfg.exitParams.map (kParamToTValWith (k7ScTV vi) f01)) rd rd
      (c01New178.map Prod.fst ++ d01ZipOffs) [] wrP wrP =
    some (180, k8Cfg.inParams.map (kParamToTValWith (k8ScTV vi f01) f23),
          (c01New178.map fun p => some (f01 p.2)) ++ ((d01ZipSpills f01).map fun p => some p.2), [], true) := by
  rfl_kernel

end

private theorem step_b178_b180_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {stack : List (BitVec 8)}
    {D0 D1 C2 C3 : KeccakState} {i : Nat} {rs : RegEnv}
    (hAlign : (ab 0).toNat % 16 = 0)
    (hLen : stack.length = 34800)
    (hExK7 : SpillsHold D0 D1 k7Cfg.exitSpills stack)
    (hC23 : SpillsHold C2 C3 c23Spills stack)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 34800 →
      SpillsHold D0 D1 c01Spills stack' →
      (∀ p ∈ d01ZipSpills (dualLane D0 D1), (stack'.drop p.1).take 16 = Val.encodeLE .w128 (.v128 p.2)) →
      SpillsHold C2 C3 k8Cfg.inSpills stack' →
      (∀ idx < 34800, (idx < 416 ∨ 2560 ≤ idx) → stack'[idx]? = stack[idx]?) →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop 180
        (k8Cfg.inParams.map (KParamSpec.eval (fun j => (k8ScT i D0 D1 j).eval (fun | 0 => ab 0 | 1 => symAddr 19 | _ => 0#64))
          (symAddr 19) 0#64 C2 C3))
        rs [.init (ab 0) .full stack', .init (symAddr 19) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop 178
      (k7Cfg.exitParams.map (KParamSpec.eval (fun j => (k7ScT i j).eval (fun | 0 => ab 0 | 1 => symAddr 19 | _ => 0#64))
        (symAddr 19) 192#64 D0 D1))
      rs [.init (ab 0) .full stack, .init (symAddr 19) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun | 0 => ab 0 | 1 => symAddr 19 | _ => 0#64
  let c16 := (k7Cfg.exitSpills.map fun p => (p.1, dualLane D0 D1 p.2)) ++ (c23Spills.map fun p => (p.1, dualLane C2 C3 p.2))
  have hRd : ∀ w off ev, mkLogRd c16 [] 0 w off = some ev →
      off + w.bytes ≤ 34800 ∧ Val.decodeLE w ((stack.drop off).take w.bytes) = ev.eval bases := by
    have hF1 : k7Cfg.exitSpills.all (fun p => p.1 + 16 ≤ 34800) = true := by decide
    have hF2 : c23Spills.all (fun p => p.1 + 16 ≤ 34800) = true := by decide
    simp only [List.all_eq_true, decide_eq_true_eq] at hF1 hF2
    refine mkLogRd_sound (fun p hp => by
      rcases List.mem_append.mp hp with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨q, hq, rfl⟩; exact ⟨hF1 q hq, hExK7 q hq⟩
      · rcases List.mem_map.mp h2 with ⟨q, hq, rfl⟩; exact ⟨hF2 q hq, hC23 q hq⟩) (fun _ h => by cases h)
  have hRdDisj : ∀ wl1,
      ((wlogWritten8 wl1).all (fun o => 416 ≤ o && o + 8 ≤ 2560) &&
       spillsDisjointFrom8 k7Cfg.exitSpills (wlogWritten8 wl1) &&
       spillsDisjointFrom8 c23Spills (wlogWritten8 wl1)) = true →
      ∀ w off ev, mkLogRd c16 [] 0 w off = some ev →
      ∀ o ∈ wlogWritten8 wl1, ∀ k < w.bytes, off + k < o ∨ o + 8 ≤ off + k := by
    intro wl1 hWr1 w off ev h o ho k hk
    simp only [Bool.and_eq_true] at hWr1
    obtain ⟨rfl, v, hp, rfl⟩ := mkLogRd_nil_mem h
    simp only [c16, List.mem_append, List.mem_map, MemW.bytes] at hp hk
    rcases hp with ⟨q, hq, hEq⟩ | ⟨q, hq, hEq⟩ <;> cases hEq
    · have hD := List.all_eq_true.mp (List.all_eq_true.mp hWr1.1.2 o ho) q hq
      simp only [Bool.or_eq_true, Nat.ble_eq] at hD; omega
    · have hD := List.all_eq_true.mp (List.all_eq_true.mp hWr1.2 o ho) q hq
      simp only [Bool.or_eq_true, Nat.ble_eq] at hD; omega
  rw [← kParam_map_eval_exit bases (rcPtr := symAddr 19) rfl (k7ScT i) D0 D1 k7Cfg.exitParams (by decide)]
  refine bufReaches_logTwoDisjoint (bases := bases) (rd1 := mkLogRd c16) (rd2 := mkLogRd c16) (stack0 := stack)
    (mTail := [.init (symAddr 19) .discarded keccakRcAtom.bytes])
    hAlign hLen (rowSymMap_sound (ab 0) symAddr) (b88AllocaMap_sound bases ab rfl)
    hRd (fun _ _ _ _ h => by cases h) hRd (fun _ _ _ _ h => by cases h) hRdDisj
    (b178_b180_check (BitVec.ofNat 64 i) (dualLane D0 D1) (dualLane C2 C3)) ?_
  intro wl1 wl2 hVal h16 _ hWr1 hWr2
  let wl := wl2 ++ wl1
  let stack' := MlKemV5SymEngine.applyWritesRev bases stack wl
  have hLen' : stack'.length = 34800 :=
    (MlKemV5SymEngine.applyWritesRev_length bases stack wl (by rw [hLen]; exact hVal)).trans hLen
  have hPres : ∀ idx < 34800, (∀ o ∈ wlogWritten8 wl, idx < o ∨ o + 8 ≤ idx) → stack'[idx]? = stack[idx]? :=
    fun idx _ hOut => MlKemV5SymEngine.applyWritesRev_getElem?_outside bases stack wl (by rw [hLen]; exact hVal)
      (wlogDisjoint_of_written8 wl hOut)
  have hWrEq : wlogWritten8 wl = wlogWritten8 wl2 ++ wlogWritten8 wl1 := by simp [wl, wlogWritten8, clobTo8_append]
  rw [show k8ScTV (BitVec.ofNat 64 i) (dualLane D0 D1) = k8ScT i D0 D1 from rfl,
      kParam_map_eval_in bases (rcPtr := symAddr 19) rfl (k8ScT i D0 D1) C2 C3 k8Cfg.inParams]
  simp only [Bool.and_eq_true, List.map_append] at hWr1 hWr2 h16
  have hWrB : (wlogWritten8 wl).all (fun o => 416 ≤ o && o + 8 ≤ 2560) = true := by
    rw [hWrEq, List.all_append, hWr2.1.1, hWr1.1.1]; rfl
  have hDisjK7Ex : spillsDisjointFrom8 k7Cfg.exitSpills (wlogWritten8 wl) = true := by
    rw [hWrEq, spillsDisjointFrom8_append, hWr2.1.2, hWr1.1.2]; rfl
  have hDisjC23 : spillsDisjointFrom8 c23Spills (wlogWritten8 wl) = true := by
    rw [hWrEq, spillsDisjointFrom8_append, hWr2.2, hWr1.2]; rfl
  have h16S := List.append_inj h16 (by simp)
  have hC01' : SpillsHold D0 D1 c01Spills stack' :=
    spillsHold_merge_wlog16 hLen hVal hExK7 hDisjK7Ex (by decide) h16S.1 (by decide)
  have hZips' : ∀ p ∈ d01ZipSpills (dualLane D0 D1), (stack'.drop p.1).take 16 = Val.encodeLE .w128 (.v128 p.2) := by
    have hOffs : (d01ZipSpills (dualLane D0 D1)).map Prod.fst = d01ZipOffs := rfl
    have hLk := lookupFn_of_map_pairs (lookupWlog16 wl) (d01ZipSpills (dualLane D0 D1)) (by simpa [hOffs] using h16S.2)
    exact fun p hp => (wlog_get16 (by rw [hLen]; exact hVal) (hLk p hp)).2
  have hK8In' : SpillsHold C2 C3 k8Cfg.inSpills stack' :=
    spillsHold_of_disjoint8 (fun p hp => hC23 p ((by decide : ∀ p ∈ k8Cfg.inSpills, p ∈ c23Spills) p hp))
      (by have hSub : ∀ p ∈ k8Cfg.inSpills, p ∈ c23Spills := by decide
          exact List.all_eq_true.mpr fun o ho => List.all_eq_true.mpr fun p hp =>
            List.all_eq_true.mp (List.all_eq_true.mp hDisjC23 o ho) p (hSub p hp))
      (by decide) hPres
  refine hCont stack' hLen' hC01' hZips' hK8In' fun idx hIdx hOut => hPres idx hIdx fun o ho => ?_
  have := List.all_eq_true.mp hWrB o ho; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; omega

private def b187PTailT (vi : BitVec 64) (f23 : Nat → BitVec 128) : List TVal :=
  [ .ptr 1 0, .ptr 0 28760, .ptr 0 4288, .ptr 0 28507, .ptr 0 28496, .ptr 0 34864,
    .val (.v128 (f23 15)), .val (.int .w64 vi), .ptr 0 26448, .val (.int .w64 256#64), .val (.int .w64 544#64),
    .val (.v128 (f23 12)), .val (.v128 (f23 8)),  .val (.v128 (f23 14)), .val (.v128 (f23 23)),
    .val (.v128 (f23 18)), .val (.v128 (f23 20)), .val (.v128 (f23 21)), .val (.v128 (f23 16)),
    .val (.v128 (f23 13)), .val (.v128 (f23 0)),  .val (.v128 (f23 19)), .val (.v128 (f23 11)),
    .val (.v128 (f23 6)),  .val (.v128 (f23 24)) ]

private def b187PTail (ab0 rcPtr : BitVec 64) (i : Nat) (D2 D3 : KeccakState) : List Val :=
  (b187PTailT (BitVec.ofNat 64 i) (dualLane D2 D3)).map
    (ExtVal.eval (fun | 0 => ab0 | 1 => rcPtr | _ => 0#64))

private def b184New23 : List (Nat × Nat) := [(1808, 22), (1840, 17), (2032, 7)]

private def lane21Refill01HiExp (f : Nat → BitVec 128) : List (Option TVal) :=
  lane20Expected8 f true ++ [some (.val (.int .w64 (lane64 (f 20) 1)))]

section
set_option maxRecDepth 32768
set_option maxHeartbeats 600000

private theorem b184_b187_check (vi : BitVec 64) (f01 f23 : Nat → BitVec 128) :
    let rd := mkLogRd ((k8Cfg.exitSpills.map fun p => (p.1, f23 p.2)) ++ d01ZipSpills f01)
    let sqOffs : List Nat := lane21Offs 28496 ++ lane21Offs 28664 ++ lane21Offs 28832 ++ lane21Offs 29000
    let wrP := fun w => w.all (fun o => (416 ≤ o && o + 8 ≤ 2560) || (28496 ≤ o && o + 8 ≤ 29168)) &&
      spillsDisjointFrom8 c01Spills w && spillsDisjointFrom8 k8Cfg.exitSpills w
    evalLogTwoDisjoint rowSymMap b88AllocaMap 184 185
      (k8Cfg.exitParams.map (kParamToTValWith (k8ScTV vi f01) f23)) rd rd
      (b184New23.map Prod.fst) sqOffs
      (fun w => wrP w && spillsDisjointFrom8 (d01ZipOffs.map (·, 0)) w) wrP =
    some (187, .val (.int .w64 (vi + 1#64)) :: .ptr 0 28507 :: .val (.int .w64 0#64) :: b187PTailT vi f23,
          b184New23.map (fun p => some (f23 p.2)),
          lane21Expected8 f01 false ++ lane21Refill01HiExp f01 ++
          lane21Expected8 f23 false ++ lane21Expected8 f23 true, true) := by
  rfl_kernel

end

private theorem step_b184_b187_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {stack : List (BitVec 8)}
    {D0 D1 D2 D3 : KeccakState} {i : Nat} {rs : RegEnv}
    (hAlign : (ab 0).toNat % 16 = 0)
    (hLen : stack.length = 34800)
    (hC01 : SpillsHold D0 D1 c01Spills stack)
    (hZips : ∀ p ∈ d01ZipSpills (dualLane D0 D1), (stack.drop p.1).take 16 = Val.encodeLE .w128 (.v128 p.2))
    (hExK8 : SpillsHold D2 D3 k8Cfg.exitSpills stack)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 34800 →
      SpillsHold D0 D1 c01Spills stack' →
      SpillsHold D2 D3 (k8Cfg.exitSpills ++ b184New23) stack' →
      (stack'.drop 28496).take 168 = keccakExtractRate 21 D0 →
      (stack'.drop 28664).take 168 = keccakExtractRate 21 D1 →
      (stack'.drop 28832).take 168 = keccakExtractRate 21 D2 →
      (stack'.drop 29000).take 168 = keccakExtractRate 21 D3 →
      (∀ idx < 34800, (idx < 416 ∨ 2560 ≤ idx) → (idx < 28496 ∨ 29168 ≤ idx) → stack'[idx]? = stack[idx]?) →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop 187
        (.int .w64 (BitVec.ofNat 64 i + 1#64) :: .int .w64 (ab 0 + 28507#64) :: .int .w64 0#64 ::
          b187PTail (ab 0) (symAddr 19) i D2 D3)
        rs [.init (ab 0) .full stack', .init (symAddr 19) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop 184
      (k8Cfg.exitParams.map (KParamSpec.eval (fun j => (k8ScT i D0 D1 j).eval (fun | 0 => ab 0 | 1 => symAddr 19 | _ => 0#64))
        (symAddr 19) 192#64 D2 D3))
      rs [.init (ab 0) .full stack, .init (symAddr 19) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun | 0 => ab 0 | 1 => symAddr 19 | _ => 0#64
  have hSym : ∀ s sv, rowSymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := by
    intro s sv h; match s with | 19 => simp [rowSymMap] at h; subst h; rfl | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | _ + 20 => simp [rowSymMap] at h
  have hAlloca : ∀ slot sv, b88AllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h; cases slot with | zero => simp [b88AllocaMap] at h; subst h; rfl | succ _ => simp [b88AllocaMap] at h
  let c16 := (k8Cfg.exitSpills.map fun p => (p.1, dualLane D2 D3 p.2)) ++ d01ZipSpills (dualLane D0 D1)
  have hRd : ∀ w off ev, mkLogRd c16 [] 0 w off = some ev →
      off + w.bytes ≤ 34800 ∧ Val.decodeLE w ((stack.drop off).take w.bytes) = ev.eval bases := by
    have hF1 : k8Cfg.exitSpills.all (fun p => p.1 + 16 ≤ 34800) = true := by decide
    have hF2 : d01ZipOffs.all (fun o => o + 16 ≤ 34800) = true := by decide
    simp only [List.all_eq_true, decide_eq_true_eq] at hF1 hF2
    refine mkLogRd_sound ?_ (fun _ hp => by cases hp)
    intro p hp; simp only [c16, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | hZ
    · exact ⟨hF1 q hq, hExK8 q hq⟩
    · have hOffMem : p.1 ∈ d01ZipOffs := by
        have hEq : (d01ZipSpills (dualLane D0 D1)).map Prod.fst = d01ZipOffs := rfl
        rw [← hEq]; exact List.mem_map_of_mem hZ
      exact ⟨hF2 p.1 hOffMem, hZips p hZ⟩
  have hRdDisj : ∀ wl1,
      (((wlogWritten8 wl1).all (fun o => (416 ≤ o && o + 8 ≤ 2560) || (28496 ≤ o && o + 8 ≤ 29168)) &&
        spillsDisjointFrom8 c01Spills (wlogWritten8 wl1) &&
        spillsDisjointFrom8 k8Cfg.exitSpills (wlogWritten8 wl1)) &&
        spillsDisjointFrom8 (d01ZipOffs.map (·, 0)) (wlogWritten8 wl1)) = true →
      ∀ w off ev, mkLogRd c16 [] 0 w off = some ev →
      ∀ o ∈ wlogWritten8 wl1, ∀ k < w.bytes, off + k < o ∨ o + 8 ≤ off + k := by
    intro wl1 hWr1 w off ev h o ho k hk
    simp only [Bool.and_eq_true] at hWr1
    obtain ⟨rfl, v, hp, rfl⟩ := mkLogRd_nil_mem h
    simp only [c16, List.mem_append, List.mem_map] at hp
    simp only [MemW.bytes] at hk
    rcases hp with ⟨q, hq, hEq⟩ | hZ
    · cases hEq
      have hD := List.all_eq_true.mp (List.all_eq_true.mp hWr1.1.2 o ho) q hq
      simp only [Bool.or_eq_true, Nat.ble_eq] at hD; omega
    · have hOffMem : (off, 0) ∈ d01ZipOffs.map (·, 0) := by
        have hEq : (d01ZipSpills (dualLane D0 D1)).map Prod.fst = d01ZipOffs := rfl
        exact List.mem_map_of_mem (hEq ▸ List.mem_map_of_mem (f := Prod.fst) hZ)
      have hD := List.all_eq_true.mp (List.all_eq_true.mp hWr1.2 o ho) _ hOffMem
      simp only [Bool.or_eq_true, Nat.ble_eq] at hD; omega
  rw [← kParam_map_eval_exit bases (rcPtr := symAddr 19) rfl (k8ScT i D0 D1) D2 D3 k8Cfg.exitParams (by decide)]
  refine bufReaches_logTwoDisjoint (bases := bases) (rd1 := mkLogRd c16) (rd2 := mkLogRd c16) (stack0 := stack)
    (mTail := [.init (symAddr 19) .discarded keccakRcAtom.bytes])
    hAlign hLen (rowSymMap_sound (ab 0) symAddr) (b88AllocaMap_sound bases ab rfl)
    hRd (fun _ _ _ _ h => by cases h) hRd (fun _ _ _ _ h => by cases h) hRdDisj
    (b184_b187_check (BitVec.ofNat 64 i) (dualLane D0 D1) (dualLane D2 D3)) ?_
  intro wl1 wl2 hVal h16 h8 hWr1 hWr2
  let wl := wl2 ++ wl1
  have hWrEq : wlogWritten8 wl = wlogWritten8 wl2 ++ wlogWritten8 wl1 := by
    simp [wl, wlogWritten8, clobTo8_append]
  simp only [Bool.and_eq_true] at hWr1 hWr2
  have hWrB : (wlogWritten8 wl).all (fun o => (416 ≤ o && o + 8 ≤ 2560) || (28496 ≤ o && o + 8 ≤ 29168)) = true := by
    rw [hWrEq, List.all_append, hWr2.1.1, hWr1.1.1.1]; rfl
  have hDisjC01 : spillsDisjointFrom8 c01Spills (wlogWritten8 wl) = true := by
    rw [hWrEq, spillsDisjointFrom8_append, hWr2.1.2, hWr1.1.1.2]; rfl
  have hDisjK8Ex : spillsDisjointFrom8 k8Cfg.exitSpills (wlogWritten8 wl) = true := by
    rw [hWrEq, spillsDisjointFrom8_append, hWr2.2, hWr1.1.2]; rfl
  let stack' := MlKemV5SymEngine.applyWritesRev bases stack wl
  have hLen' : stack'.length = 34800 :=
    (MlKemV5SymEngine.applyWritesRev_length bases stack wl (by rw [hLen]; exact hVal)).trans hLen
  have hPres' : ∀ idx < 34800, (∀ o ∈ wlogWritten8 wl, idx < o ∨ o + 8 ≤ idx) → stack'[idx]? = stack[idx]? :=
    fun idx _ hOut => MlKemV5SymEngine.applyWritesRev_getElem?_outside bases stack wl (by rw [hLen]; exact hVal) (wlogDisjoint_of_written8 wl hOut)
  have hC01' := spillsHold_of_disjoint8 hC01 hDisjC01 (by decide) hPres'
  have hK8Ex' := spillsHold_of_disjoint8 hExK8 hDisjK8Ex (by decide) hPres'
  have hD23' : SpillsHold D2 D3 (k8Cfg.exitSpills ++ b184New23) stack' := by
    let pairs : List (Nat × BitVec 128) := b184New23.map fun p => (p.1, dualLane D2 D3 p.2)
    have hMapP : (pairs.map Prod.fst).map (lookupWlog16 wl) = pairs.map (fun p => some p.2) := by
      simpa [pairs, List.map_map] using h16
    have hLk := lookupFn_of_map_pairs (lookupWlog16 wl) pairs hMapP
    intro p hp; simp only [List.mem_append] at hp
    rcases hp with hOld | hNew
    · exact hK8Ex' p hOld
    · exact (wlog_get16 (by rw [hLen]; exact hVal) (hLk _ (List.mem_map_of_mem hNew))).2
  have hC8 : ∀ off sv, lookupWlog8 wl off = some sv →
      True ∧ off + 8 ≤ 34800 ∧ ∃ w : BitVec 64, sv.eval bases = .int .w64 w ∧
        (stack'.drop off).take 8 = Val.encodeLE .w64 (.int .w64 w) :=
    fun off sv hLk => by
      have hG := wlog_get8 (bases := bases) (by rw [hLen]; exact hVal) hLk
      rw [hLen] at hG; exact hG
  have hLenO21 : ∀ b, (lane21Offs b).length = 21 := fun _ => by simp [lane21Offs]
  have hLen21 : ∀ f b, (lane21Expected8 f b).length = 21 := fun _ _ => by simp [lane21Expected8]
  have hLenHi : ∀ f, (lane21Refill01HiExp f).length = 21 := fun _ => by simp [lane21Refill01HiExp, lane20Expected8]
  simp only [List.map_append] at h8
  have hR1 := List.append_inj h8 (by simp [hLenO21, hLen21, hLenHi])
  have hR2 := List.append_inj hR1.1 (by simp [hLenO21, hLen21, hLenHi])
  have hR3 := List.append_inj hR2.1 (by simp [hLenO21, hLen21])
  have hD1Sl : (stack'.drop 28664).take 168 = keccakExtractRate 21 D1 := by
    have hM := hR3.2
    have hOffsEq : lane21Offs 28664 = lane20Offs 28664 ++ [28824] := by decide
    rw [hOffsEq, List.map_append] at hM
    have hSp := List.append_inj hM (by simp [lane20Offs, lane20Expected8])
    refine slice168_of_20_and_last (isHi := true) hLen' (by omega) (lanes20_of_expected hC8 hSp.1) ?_
    have hLast := hSp.2; simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hLast
    obtain ⟨_, _, w, hEv, hSl⟩ := hC8 _ _ hLast
    simp only [ExtVal.eval, Val.int.injEq, heq_eq_eq, true_and] at hEv
    simp [show 28664 + 160 = 28824 from rfl, hSl, ← hEv, val_encodeLE_w64_eq_leBytes64]
  have hWrS : ∀ o ∈ wlogWritten8 wl, (416 ≤ o ∧ o + 8 ≤ 2560) ∨ (28496 ≤ o ∧ o + 8 ≤ 29168) := by
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hWrB; exact hWrB
  refine hCont stack' hLen' hC01' hD23'
    (slice168_of_lane21Expected8 (isHi := false) hLen' (by omega) hC8 hR3.1)
    hD1Sl
    (slice168_of_lane21Expected8 (isHi := false) hLen' (by omega) hC8 hR2.2)
    (slice168_of_lane21Expected8 (isHi := true) hLen' (by omega) hC8 hR1.2)
    fun idx hIdx h1 h2 => hPres' idx hIdx fun o ho => by
      rcases hWrS o ho with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private def b225New23 : List (Nat × Nat) :=
  [(2448, 24), (1248, 0), (2000, 15), (2016, 16), (1872, 18), (2048, 8), (2128, 23), (2096, 11)]

private def b225TreeEval (inArgs : List ExtVal) (ebs0 : List ExtBuf) :=
  match stepExtCondBrAt 225 inArgs ebs0 with
  | some (c3, 173, a173_3, 226, a226, ebs1) =>
    match stepExtCondBrAt 226 a226 ebs1 with
    | some (c2, 173, a173_2, 227, a227, ebs1b) =>
      match stepExtCondBrAt 227 a227 ebs1b with
      | some (c1, 173, a173_1, 228, a228, ebs1c) =>
        match stepExtCondBrAt 228 a228 ebs1c with
        | some (c0, 173, a173_0, 229, a229, ebs1d) =>
          some (c3, c2, c1, c0, a173_3, a173_2, a173_1, a173_0, a229, ebs1, ebs1b, ebs1c, ebs1d)
        | _ => none
      | _ => none
    | _ => none
  | _ => none

section
set_option maxRecDepth 16384

private theorem b225TreeEval_elim {inArgs : List ExtVal} {ebs0 : List ExtBuf}
    {c3 c2 c1 c0 : ExtVal} {a173_3 a173_2 a173_1 a173_0 a229 : List ExtVal}
    {ebs1 ebs1b ebs1c ebs1d : List ExtBuf}
    (h : b225TreeEval inArgs ebs0 =
      some (c3, c2, c1, c0, a173_3, a173_2, a173_1, a173_0, a229, ebs1, ebs1b, ebs1c, ebs1d)) :
    ∃ a226 a227 a228,
      stepExtCondBrAt 225 inArgs ebs0 = some (c3, 173, a173_3, 226, a226, ebs1) ∧
      stepExtCondBrAt 226 a226 ebs1 = some (c2, 173, a173_2, 227, a227, ebs1b) ∧
      stepExtCondBrAt 227 a227 ebs1b = some (c1, 173, a173_1, 228, a228, ebs1c) ∧
      stepExtCondBrAt 228 a228 ebs1c = some (c0, 173, a173_0, 229, a229, ebs1d) := by
  unfold b225TreeEval at h
  split at h; swap; · cases h
  split at h; swap; · cases h
  split at h; swap; · cases h
  split at h; swap; · cases h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨_, _, _, ‹_›, ‹_›, ‹_›, ‹_›⟩

set_option maxRecDepth 16384 in
/-- Step `b225..b228` (post-`R2` clamp & branch):
    clamps `sampled[0..3]` at `stack[26448..26480)` to `min (samp l) 256` and refreshes
    `D2, D3` spills (`b225New23`), branching to `b173` if any lane `< 256` else `b229`. -/
private theorem step_b225_b228_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {stack : List (BitVec 8)}
    {D0 D1 D2 D3 : KeccakState} {samp : Fin 4 → Nat} {i : Nat} {rs : RegEnv}
    (hAlign : (ab 0).toNat % 16 = 0)
    (hLen : stack.length = 34800)
    (hSampLe : ∀ l : Fin 4, samp l ≤ 271)
    (hSampSl : ∀ l : Fin 4, (stack.drop (26448 + 8 * l.1)).take 8 = leBytes64 (BitVec.ofNat 64 (samp l)))
    (hD01 : SpillsHold D0 D1 c01Spills stack)
    (hD23 : SpillsHold D2 D3 (k8Cfg.exitSpills ++ b184New23) stack)
    (hContDone : ∀ stack' : List (BitVec 8),
      stack'.length = 34800 →
      (∀ l : Fin 4, min (samp l) 256 = 256) →
      (∀ idx < 34800, (idx < 416 ∨ 2560 ≤ idx) → (idx < 26448 ∨ 26480 ≤ idx) → stack'[idx]? = stack[idx]?) →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        229 (b229Args (ab 0) (symAddr 19) i) rs [.init (ab 0) .full stack', .init (symAddr 19) .discarded keccakRcAtom.bytes] arm64BufRawSem)
    (hContRefill : ∀ stack' : List (BitVec 8),
      stack'.length = 34800 →
      (∃ l : Fin 4, min (samp l) 256 < 256) →
      (∀ l : Fin 4, (stack'.drop (26448 + 8 * l.1)).take 8 = leBytes64 (BitVec.ofNat 64 (min (samp l) 256))) →
      SpillsHold D0 D1 refillC01Spills stack' →
      SpillsHold D2 D3 refillC23Spills stack' →
      (∀ idx < 34800, (idx < 416 ∨ 2560 ≤ idx) → (idx < 26448 ∨ 26480 ≤ idx) → stack'[idx]? = stack[idx]?) →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        173 (b173Args (ab 0) (symAddr 19) i D0 D1 D2 D3) rs [.init (ab 0) .full stack', .init (symAddr 19) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      225 (.int .w64 (BitVec.ofNat 64 i + 1#64) :: b187PTail (ab 0) (symAddr 19) i D2 D3)
      rs [.init (ab 0) .full stack, .init (symAddr 19) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun | 0 => ab 0 | 1 => symAddr 19 | _ => 0#64
  let vi : BitVec 64 := BitVec.ofNat 64 i
  let f01 := dualLane D0 D1; let f23 := dualLane D2 D3
  let s : Fin 4 → BitVec 64 := fun l => BitVec.ofNat 64 (samp l)
  let c16 := (c01Spills.map fun p => (p.1, f01 p.2)) ++ [(1808, f23 22)]
  let ebs0 := mkClampEbs (ab 0) (symAddr 19) stack c16 s
  let inArgs := .val (.int .w64 (vi + 1#64)) :: b187PTailT vi f23
  let checkB225 := fun (a r v : BitVec 64) (st : List (BitVec 8)) (g01 g23 : Nat → BitVec 128) (sv : Fin 4 → BitVec 64) =>
    match b225TreeEval (.val (.int .w64 (v + 1#64)) :: b187PTailT v g23)
            (mkClampEbs a r st ((c01Spills.map fun p => (p.1, g01 p.2)) ++ [(1808, g23 22)]) sv) with
    | some (c3, c2, c1, c0, a173_3, a173_2, a173_1, a173_0, a229, [eb0, eb1], _, _, _) =>
      some (c3, c2, c1, c0, a173_3, a173_2, a173_1, a173_0, a229,
            eb0.base, eb0.len, eb0.dq, eb0.constBytes,
            eb0.clobbered.all (fun p => (416 ≤ p.1 && p.1 + p.2 ≤ 2560) || (26448 ≤ p.1 && p.1 + p.2 ≤ 26480)),
            refillC01Spills.all (fun p => allDisjoint eb0.clobbered p.1 16),
            lookupSlot 26448 .w64 eb0.slots, lookupSlot 26456 .w64 eb0.slots,
            lookupSlot 26464 .w64 eb0.slots, lookupSlot 26472 .w64 eb0.slots,
            b225New23.map (fun (p : Nat × Nat) => lookup16 eb0.slots p.1),
            (refillC23Spills.filter fun p => !b225New23.contains p).all (fun p => allDisjoint eb0.clobbered p.1 16),
            eb1)
    | _ => none
  have hOne : ∀ (a r v : BitVec 64) (st : List (BitVec 8)) (g01 g23 : Nat → BitVec 128) (sv : Fin 4 → BitVec 64),
      checkB225 a r v st g01 g23 sv =
      some (.val (.bool (!evalCmpPred .uge .w64 (sv 3) 256#64)), .val (.bool (!evalCmpPred .uge .w64 (sv 2) 256#64)),
            .val (.bool (!evalCmpPred .uge .w64 (sv 1) 256#64)), .val (.bool (!clampGt255 (sv 0))),
            b173ArgsT v g01 g23, b173ArgsT v g01 g23, b173ArgsT v g01 g23, b173ArgsT v g01 g23,
            b229ArgsT v, a, 34800, .full, some st, true, true,
            some (.val (.int .w64 (clampVal256 (sv 0)))), some (.val (.int .w64 (clampVal256 (sv 1)))),
            some (.val (.int .w64 (clampVal256 (sv 2)))), some (.val (.int .w64 (clampVal256 (sv 3)))),
            b225New23.map (fun p => some (g23 p.2)), true,
            { base := r, len := 192, dq := .discarded, constBytes := some keccakRcAtom.bytes, readConst := false }) := by
    intro _ _ _ _ _ _ _; rfl
  have hInst := hOne (ab 0) (symAddr 19) vi stack f01 f23 s
  dsimp only [checkB225] at hInst
  cases hTree : b225TreeEval inArgs ebs0 with
  | none => rw [hTree] at hInst; cases hInst
  | some tup =>
    rw [hTree] at hInst
    rcases tup with ⟨c3, c2, c1, c0, a173_3, a173_2, a173_1, a173_0, a229, ebs1, ebs1b, ebs1c, ebs1d⟩
    cases hEbs1 : ebs1 with
    | nil => rw [hEbs1] at hInst; cases hInst
    | cons eb0 ebs1t =>
      cases ebs1t with
      | nil => rw [hEbs1] at hInst; cases hInst
      | cons eb1 ebs1tt =>
        cases ebs1tt with
        | cons _ _ => rw [hEbs1] at hInst; cases hInst
        | nil =>
          rw [hEbs1] at hInst
          simp only [Option.some.injEq, Prod.mk.injEq] at hInst
          obtain ⟨hC3, hC2, hC1, hC0, hO3, hO2, hO1, hO0, hA229, hEb0B, hEb0L, hEb0D, hEb0C, hClIn, hRef01Disj, hSl0, hSl1, hSl2, hSl3, hNew23Map, hRef23OldDisj, hEb1Eq⟩ := hInst
          obtain ⟨a226, a227, a228, hS225, hS226, hS227, hS228⟩ := b225TreeEval_elim hTree
          have hE1b : ebs1b = ebs1 := stepExtCondBrAt_no_stores (by decide) hS226
          have hE1c : ebs1c = ebs1 := (stepExtCondBrAt_no_stores (by decide) hS227).trans hE1b
          have hE1d : ebs1d = ebs1 := (stepExtCondBrAt_no_stores (by decide) hS228).trans hE1c
          have hX3 : MlKemV5SymEngine.extEnvAllExact a173_3 = true := by rw [hO3]; rfl
          have hX2 : MlKemV5SymEngine.extEnvAllExact a173_2 = true := by rw [hO2]; rfl
          have hX1 : MlKemV5SymEngine.extEnvAllExact a173_1 = true := by rw [hO1]; rfl
          have hX0 : MlKemV5SymEngine.extEnvAllExact a173_0 = true := by rw [hO0]; rfl
          have hBases0 : ∀ j eb, ebs0[j]? = some eb → eb.base = bases j := by
            intro j eb h; match j with | 0 | 1 => cases h; rfl | _ + 2 => cases h
          have hBases1 : ∀ j eb, ebs1[j]? = some eb → eb.base = bases j := by
            rw [hEbs1]; intro j eb h; match j with | 0 => cases h; exact hEb0B | 1 => cases h; rw [hEb1Eq]; rfl | _ + 2 => cases h
          have hExtract1 : ∀ m1, ExtBufsMatch bases ebs1 m1 →
              ∃ st1 : List (BitVec 8),
                m1 = [.init (ab 0) .full st1, .init (symAddr 19) .discarded keccakRcAtom.bytes] ∧
                st1.length = 34800 ∧
                (∀ l : Fin 4, (st1.drop (26448 + 8 * l.1)).take 8 = leBytes64 (BitVec.ofNat 64 (min (samp l) 256))) ∧
                SpillsHold D0 D1 refillC01Spills st1 ∧
                SpillsHold D2 D3 refillC23Spills st1 ∧
                (∀ idx < 34800, (idx < 416 ∨ 2560 ≤ idx) → (idx < 26448 ∨ 26480 ≤ idx) → st1[idx]? = stack[idx]?) := by
            intro m1 hM1
            rw [hEbs1] at hM1
            obtain ⟨c0_, r1, rfl, hM0, hT1⟩ := extBufsMatch_cons_elim hM1
            obtain ⟨c1_, r2, rfl, hM1_, hT2⟩ := extBufsMatch_cons_elim hT1
            rw [hEb1Eq] at hM1_
            rw [extBufsMatch_nil_elim hT2, extBuf_matches_unchanged hM1_ rfl keccakRcAtom_bytes_len rfl]
            have hM0' := hM0
            rcases hM0 with ⟨st1, rfl, hL1, _, _, _, _⟩
            rw [hEb0B, hEb0D] at hM0' ⊢; rw [hEb0L] at hL1
            refine ⟨st1, rfl, hL1, ?_, ?_, ?_, ?_⟩
            · intro l; fin_cases l
              · simpa [s, clampVal256_ofNat (hSampLe 0), val_encodeLE_w64_eq_leBytes64] using (hM0'.get_slot64 hSl0).2
              · simpa [s, clampVal256_ofNat (hSampLe 1), val_encodeLE_w64_eq_leBytes64] using (hM0'.get_slot64 hSl1).2
              · simpa [s, clampVal256_ofNat (hSampLe 2), val_encodeLE_w64_eq_leBytes64] using (hM0'.get_slot64 hSl2).2
              · simpa [s, clampVal256_ofNat (hSampLe 3), val_encodeLE_w64_eq_leBytes64] using (hM0'.get_slot64 hSl3).2
            · have hSub : ∀ p ∈ refillC01Spills, p ∈ c01Spills := by decide
              intro p hp
              rw [hM0'.get_untouched hEb0C (List.all_eq_true.mp hRef01Disj p hp)]
              exact hD01 p (hSub p hp)
            · have hLkAll : ∀ p ∈ b225New23, lookup16 eb0.slots p.1 = some (f23 p.2) := by
                have hGo : ∀ (xs : List (Nat × Nat)), xs.map (fun p => lookup16 eb0.slots p.1) = xs.map (fun p => some (f23 p.2)) →
                    ∀ p ∈ xs, lookup16 eb0.slots p.1 = some (f23 p.2) := by
                  intro xs; induction xs with
                  | nil => intro _ _ h; cases h
                  | cons hd tl ih =>
                    intro hM p hp; simp only [List.map_cons, List.cons.injEq] at hM
                    rcases List.mem_cons.mp hp with rfl | hT
                    · exact hM.1
                    · exact ih hM.2 p hT
                exact hGo b225New23 hNew23Map
              have hOldSub : ∀ p ∈ refillC23Spills, p ∈ b225New23 ∨ (p ∈ k8Cfg.exitSpills ++ b184New23 ∧ (!b225New23.contains p) = true) := by decide
              intro p hp
              rcases hOldSub p hp with hNew | ⟨hIn, hNotIn⟩
              · exact (extBuf_matches_lookup16 hM0' (hLkAll p hNew)).2.2
              · have hMemF : p ∈ refillC23Spills.filter (fun q => !b225New23.contains q) := List.mem_filter.mpr ⟨hp, hNotIn⟩
                rw [hM0'.get_untouched hEb0C (List.all_eq_true.mp hRef23OldDisj p hMemF)]
                exact hD23 p hIn
            · intro idx _ hOut1 hOut2
              refine extBuf_get_untouched_byte hM0' hEb0C ?_
              rw [allDisjoint, List.all_eq_true]; intro q hq
              have hQ := List.all_eq_true.mp hClIn q hq
              simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hQ
              rw [disjointRange_iff]; omega
          have hM0 : ExtBufsMatch bases ebs0 [.init (ab 0) .full stack, .init (symAddr 19) .discarded keccakRcAtom.bytes] := by
            refine mkClampEbs_matches hLen ?_ hSampSl
            have hF1 : ∀ p ∈ c01Spills, p.1 + 16 ≤ 34800 := by decide
            have h1808 : (1808, 22) ∈ k8Cfg.exitSpills ++ b184New23 := by decide
            intro p hp; simp only [c16, List.mem_append, List.mem_map, List.mem_singleton] at hp
            rcases hp with ⟨q, hq, rfl⟩ | rfl
            · exact ⟨hF1 q hq, hD01 q hq⟩
            · exact ⟨by dsimp; omega, hD23 _ h1808⟩
          have hInM : ExtEnvMatches bases inArgs (.int .w64 (BitVec.ofNat 64 i + 1#64) :: b187PTail (ab 0) (symAddr 19) i D2 D3) := by
            have hExIn : MlKemV5SymEngine.extEnvAllExact inArgs = true := rfl
            simpa [inArgs, b187PTail, ExtVal.eval, bases, vi, f23] using extEnvMatches_map_eval (bases := bases) hExIn
          refine bufReaches_stepExtCondBrAt (bases := bases) hAlign rfl hBases0 hS225 (cond := decide (min (samp 3) 256 < 256))
            (by rw [hC3]; exact congrArg (fun b => ExtVal.val (.bool b)) (not_uge256_ofNat (hSampLe 3))) hInM hM0 fun t3 f3 m1 hT3 hF3 hM1 => ?_
          by_cases h3 : min (samp 3) 256 < 256
          · simp only [h3, decide_true, ↓reduceIte]
            rw [extEnvMatches_eq_map_eval hX3 hT3, hO3]
            obtain ⟨st1, rfl, hL1, hS1, hR01, hR23, hP1⟩ := hExtract1 m1 hM1
            exact hContRefill st1 hL1 ⟨3, h3⟩ hS1 hR01 hR23 hP1
          · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]
            refine bufReaches_stepExtCondBrAt (bases := bases) hAlign rfl hBases1 hS226 (cond := decide (min (samp 2) 256 < 256))
              (by rw [hC2]; exact congrArg (fun b => ExtVal.val (.bool b)) (not_uge256_ofNat (hSampLe 2))) hF3 hM1 fun t2 f2 m2 hT2 hF2 hM2 => ?_
            rw [hE1b] at hM2
            by_cases h2 : min (samp 2) 256 < 256
            · simp only [h2, decide_true, ↓reduceIte]
              rw [extEnvMatches_eq_map_eval hX2 hT2, hO2]
              obtain ⟨st2, rfl, hL2, hS2, hR01, hR23, hP2⟩ := hExtract1 m2 hM2
              exact hContRefill st2 hL2 ⟨2, h2⟩ hS2 hR01 hR23 hP2
            · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
              refine bufReaches_stepExtCondBrAt (bases := bases) hAlign rfl hBases1 (by rw [← hE1b]; exact hS227) (cond := decide (min (samp 1) 256 < 256))
                (by rw [hC1]; exact congrArg (fun b => ExtVal.val (.bool b)) (not_uge256_ofNat (hSampLe 1))) hF2 hM2 fun t1 f1 m3 hT1 hF1 hM3 => ?_
              rw [hE1c] at hM3
              by_cases h1 : min (samp 1) 256 < 256
              · simp only [h1, decide_true, ↓reduceIte]
                rw [extEnvMatches_eq_map_eval hX1 hT1, hO1]
                obtain ⟨st3, rfl, hL3, hS3, hR01, hR23, hP3⟩ := hExtract1 m3 hM3
                exact hContRefill st3 hL3 ⟨1, h1⟩ hS3 hR01 hR23 hP3
              · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
                refine bufReaches_stepExtCondBrAt (bases := bases) hAlign rfl hBases1 (by rw [← hE1c]; exact hS228) (cond := decide (min (samp 0) 256 < 256))
                  (by rw [hC0]; exact congrArg (fun b => ExtVal.val (.bool b)) (not_clampGt255_ofNat (hSampLe 0))) hF1 hM3 fun t0 f0 m4 hT0 hF0 hM4 => ?_
                rw [hE1d] at hM4
                by_cases h0 : min (samp 0) 256 < 256
                · simp only [h0, decide_true, ↓reduceIte]
                  rw [extEnvMatches_eq_map_eval hX0 hT0, hO0]
                  obtain ⟨st4, rfl, hL4, hS4, hR01, hR23, hP4⟩ := hExtract1 m4 hM4
                  exact hContRefill st4 hL4 ⟨0, h0⟩ hS4 hR01 hR23 hP4
                · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
                  rw [hA229] at hF0
                  have hEq229 : f0 = b229Args (ab 0) (symAddr 19) i := by
                    rw [extEnvMatches_eq_map_eval (by rfl) hF0]; rfl
                  obtain ⟨st4, rfl, hL4, _, _, _, hP4⟩ := hExtract1 m4 hM4
                  rw [hEq229]
                  exact hContDone st4 hL4 (fun l => by
                    fin_cases l
                    · change min (samp 0) 256 = 256; omega
                    · change min (samp 1) 256 = 256; omega
                    · change min (samp 2) 256 = 256; omega
                    · change min (samp 3) 256 = 256; omega) hP4

private theorem rejSlotClamped_step_refill {rho : List (BitVec 8)} {i j extra d : Nat}
    {hws : List (BitVec 16)} {sqz : List (BitVec 8)}
    (hInv : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho i j) (extra + 3))) d hws)
    (hSqz : sqz = shake128BlockAt (shake128Seed rho i j) (extra + 3)) :
    let res := rejChunksFoldPure sqz 7 d hws
    RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho i j) ((extra + 1) + 3)))
      (min res.1 256) res.2 := by
  have hRaw : RejSlotRawInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho i j) (extra + 3))) d hws :=
    hInv.1
  have hSqzLen : sqz.length = 168 := by rw [hSqz]; exact shake128BlockAt_length _ _
  have hStep := hRaw.step_chunks sqz 7 (by omega)
  have hCl := hStep.clamp
  have hTake : sqz.take (24 * 7) = shake128BlockAt (shake128Seed rho i j) (extra + 3) := by
    rw [show 24 * 7 = 168 from rfl, ← hSqzLen, List.take_length, hSqz]
  have hCands : parseRej12Candidates (shake128FirstBlocks (shake128Seed rho i j) ((extra + 1) + 3)) =
      parseRej12Candidates (shake128FirstBlocks (shake128Seed rho i j) (extra + 3)) ++
      parseRej12Candidates (sqz.take (24 * 7)) := by
    rw [show (extra + 1) + 3 = (extra + 3) + 1 by omega, parseRej12Candidates_shake128FirstBlocks_succ, hTake]
  rw [hCands]
  have hMin : clampSampled (rejChunksFoldPure sqz 7 d hws).1 = min (rejChunksFoldPure sqz 7 d hws).1 256 := by
    simp only [clampSampled, Nat.min_def]; split <;> split <;> omega
  dsimp only
  rw [← hMin]; exact hCl

end

/-- Refill loop `b173..b228 → b229` by induction on remaining refill rounds `rem = maxExtra - extra`. -/
private theorem step_refill_loop_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rho : List (BitVec 8)} {i maxExtra : Nat} {rs : RegEnv}
    (hAlign : (ab 0).toNat % 16 = 0)
    (hMax : ∀ l : Fin 4, 256 ≤ (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho i l.1) (maxExtra + 3))).length) :
    ∀ (rem extra : Nat), extra + rem = maxExtra →
    ∀ {C : Fin 4 → KeccakState} {samp : Fin 4 → Nat} {hws : Fin 4 → List (BitVec 16)} {stack : List (BitVec 8)},
      stack.length = 34800 →
      (∀ l : Fin 4, C l = keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho i l.1))) →
      SpillsHold (C 0) (C 1) refillC01Spills stack →
      SpillsHold (C 2) (C 3) refillC23Spills stack →
      (∀ l : Fin 4, RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho i l.1) (extra + 3))) (samp l) (hws l)) →
      (∃ l : Fin 4, samp l < 256) →
      (∀ l : Fin 4, (stack.drop (4288 + 544 * l.1)).take 544 = packHalfwordsLE (hws l)) →
      (∀ l : Fin 4, (stack.drop (26448 + 8 * l.1)).take 8 = leBytes64 (BitVec.ofNat 64 (samp l))) →
      (∀ (extraEnd : Nat) (hwsEnd : Fin 4 → List (BitVec 16)) (stackOut : List (BitVec 8)),
        stackOut.length = 34800 →
        (∀ l : Fin 4, RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho i l.1) (extraEnd + 3))) 256 (hwsEnd l)) →
        (∀ l : Fin 4, (stackOut.drop (4288 + 544 * l.1)).take 544 = packHalfwordsLE (hwsEnd l)) →
        (∀ idx < 34800, (idx < 416 ∨ 2560 ≤ idx) → (idx < 4288 ∨ 6464 ≤ idx) →
          (idx < 26448 ∨ 26480 ≤ idx) → (idx < 28496 ∨ 29168 ≤ idx) → stackOut[idx]? = stack[idx]?) →
        BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
          229 (b229Args (ab 0) (symAddr 19) i) rs
          [.init (ab 0) .full stackOut, .init (symAddr 19) .discarded keccakRcAtom.bytes] arm64BufRawSem) →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        173 (b173Args (ab 0) (symAddr 19) i (C 0) (C 1) (C 2) (C 3)) rs
        [.init (ab 0) .full stack, .init (symAddr 19) .discarded keccakRcAtom.bytes] arm64BufRawSem
  | 0, extra, hSum, C, samp, hws, stack, _, _, _, _, hInv, hEx, _, _, _ => by
    exfalso
    rcases hEx with ⟨l, hl⟩
    have hEqM : extra = maxExtra := by omega
    subst hEqM
    have hEq256 : samp l = 256 := (hInv l).eq256_iff.mpr (hMax l)
    omega
  | rem + 1, extra, hSum, C, samp, hws, stack, hLen, hC, hC01, hC23, hInv, _, hHwsSl, hSampSl, hCont => by
    let D : Fin 4 → KeccakState := fun l => keccakF1600 (C l)
    have hDStep : ∀ l : Fin 4,
        D l = keccakPermuteN ((extra + 1) + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho i l.1)) ∧
        keccakExtractRate 21 (D l) = shake128BlockAt (shake128Seed rho i l.1) (extra + 3) := fun l => by
      have h := KyberSampleKeccak.shake128BlockAt_of_permute_succ (hC l)
      simpa [D, Nat.add_assoc] using h
    refine step_b173_buf hAlign hLen hC01 hC23 ?_
    intro st173 hLen173 hK7In hC23_173 hPres173
    refine step_keccak24_of_check k7_check hLen173 hK7In ?_
    intro stK7 hLenK7 hPresK7 hExK7
    have hK7Out := (offsAllInSample16_preserves (by decide : offsAllInSample16 k7Cfg.writtenOffs = true) hPresK7).2
    have hC23_K7 := spillsHold_of_disjoint16 hC23_173 (by decide : spillsDisjointFrom16 c23Spills k7Cfg.writtenOffs = true) (by decide) hPresK7
    refine step_b178_b180_buf hAlign hLenK7 hExK7 hC23_K7 ?_
    intro st180 hLen180 hD01_180 hZips180 hK8In hPres180
    refine step_keccak24_of_check k8_check hLen180 hK8In ?_
    intro stK8 hLenK8 hPresK8 hExK8
    have hK8Out := (offsAllInSample16_preserves (by decide : offsAllInSample16 k8Cfg.writtenOffs = true) hPresK8).2
    have hD01_K8 := spillsHold_of_disjoint16 hD01_180 (by decide : spillsDisjointFrom16 c01Spills k8Cfg.writtenOffs = true) (by decide) hPresK8
    have hZipsK8 : ∀ p ∈ d01ZipSpills (dualLane (D 0) (D 1)), (stK8.drop p.1).take 16 = Val.encodeLE .w128 (.v128 p.2) := by
      have hDisj : ∀ o ∈ d01ZipOffs, ∀ w ∈ k8Cfg.writtenOffs, o + 16 ≤ w ∨ w + 16 ≤ o := by decide
      have hFit : ∀ o ∈ d01ZipOffs, o + 16 ≤ 34800 := by decide
      intro p hp
      have hOff : p.1 ∈ d01ZipOffs := by
        have hEq : (d01ZipSpills (dualLane (D 0) (D 1))).map Prod.fst = d01ZipOffs := rfl
        rw [← hEq]; exact List.mem_map_of_mem hp
      rw [← hZips180 p hp]
      exact slice_eq_of_getElem?_eq' fun k hk =>
        hPresK8 (p.1 + k) (by have := hFit p.1 hOff; omega) fun w hw => by rcases hDisj p.1 hOff w hw with h | h <;> omega
    refine step_b184_b187_buf hAlign hLenK8 hD01_K8 hZipsK8 hExK8 ?_
    intro st187 hLen187 hD01_187 hD23_187 hRef0 hRef1 hRef2 hRef3 hPres187
    have hPresTo187 : ∀ idx < 34800, (idx < 416 ∨ 2560 ≤ idx) → (idx < 28496 ∨ 29168 ≤ idx) → st187[idx]? = stack[idx]? := by
      intro idx hIdx h1 h2
      rw [hPres187 idx hIdx h1 h2, hK8Out idx hIdx h1, hPres180 idx hIdx h1, hK7Out idx hIdx h1, hPres173 idx hIdx h1]
    have hRefAll : ∀ l : Fin 4, (st187.drop (28496 + 168 * l.1)).take 168 = keccakExtractRate 21 (D l) := fun l => by
      fin_cases l
      · exact hRef0
      · exact hRef1
      · exact hRef2
      · exact hRef3
    have hHws187 : ∀ l : Fin 4, (st187.drop (4288 + 544 * l.1)).take 544 = packHalfwordsLE (hws l) := fun l => by
      rw [← hHwsSl l]; exact slice_eq_of_getElem?_eq' fun k hk => hPresTo187 _ (by omega) (by omega) (by omega)
    have hSamp187 : ∀ l : Fin 4, (st187.drop (26448 + 8 * l.1)).take 8 = leBytes64 (BitVec.ofNat 64 (samp l)) := fun l => by
      rw [← hSampSl l]; exact slice_eq_of_getElem?_eq' fun k hk => hPresTo187 _ (by omega) (by omega) (by omega)
    have hPTailLen : (b187PTail (ab 0) (symAddr 19) i (D 2) (D 3)).length = 25 := by simp [b187PTail, b187PTailT]
    have hPTail2 : (b187PTail (ab 0) (symAddr 19) i (D 2) (D 3)).getD 2 (.int .w64 0#64) = .int .w64 (ab 0 + 4288#64) := rfl
    have hPTail8 : (b187PTail (ab 0) (symAddr 19) i (D 2) (D 3)).getD 8 (.int .w64 0#64) = .int .w64 (ab 0 + 26448#64) := rfl
    have hPTail10 : (b187PTail (ab 0) (symAddr 19) i (D 2) (D 3)).getD 10 (.int .w64 0#64) = .int .w64 544#64 := rfl
    refine step_r2_lanes_from hPTailLen hPTail2 hPTail8 hPTail10 4 (by omega) (by omega)
      (refills := fun l => keccakExtractRate 21 (D l)) (samp := samp) (hws := hws) (stack := st187)
      hLen187 hRefAll (fun l => by have := (hInv l).sampled_le_256; omega) (fun l => (hInv l).1.1) hHws187 hSamp187 ?_
    intro st225 hLen225 hGe225 _ hPres225
    let samp1 : Fin 4 → Nat := fun l => (rejChunksFoldPure (keccakExtractRate 21 (D l)) 7 (samp l) (hws l)).1
    let hws1 : Fin 4 → List (BitVec 16) := fun l => (rejChunksFoldPure (keccakExtractRate 21 (D l)) 7 (samp l) (hws l)).2
    have hD01_225 : SpillsHold (D 0) (D 1) c01Spills st225 := by
      have hFit : ∀ p ∈ c01Spills, p.1 + 16 ≤ 4288 := by decide
      intro p hp; rw [← hD01_187 p hp]
      exact slice_eq_of_getElem?_eq' fun k hk => hPres225 (p.1 + k) (by have := hFit p hp; omega) (by have := hFit p hp; omega) (by have := hFit p hp; omega)
    have hD23_225 : SpillsHold (D 2) (D 3) (k8Cfg.exitSpills ++ b184New23) st225 := by
      have hFit : ∀ p ∈ k8Cfg.exitSpills ++ b184New23, p.1 + 16 ≤ 4288 := by decide
      intro p hp; rw [← hD23_187 p hp]
      exact slice_eq_of_getElem?_eq' fun k hk => hPres225 (p.1 + k) (by have := hFit p hp; omega) (by have := hFit p hp; omega) (by have := hFit p hp; omega)
    have hSamp1Le : ∀ l : Fin 4, samp1 l ≤ 271 := fun l =>
      rejChunksFoldPure_sampled_le _ 7 (samp l) (hws l) (by have := (hInv l).sampled_le_256; omega)
    have hInv1 : ∀ l : Fin 4, RejSlotClampedInv
        (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho i l.1) ((extra + 1) + 3)))
        (min (samp1 l) 256) (hws1 l) := fun l =>
      rejSlotClamped_step_refill (hInv l) (hDStep l).2
    refine step_b225_b228_buf hAlign hLen225 hSamp1Le (fun l => (hGe225 l (by omega)).2) hD01_225 hD23_225 ?_ ?_
    · intro stDone hLenDone hAll256 hPresDone
      refine hCont (extra + 1) hws1 stDone hLenDone (fun l => by simpa [hAll256 l] using hInv1 l) (fun l => ?_) ?_
      · rw [← (hGe225 l (by omega)).1]
        exact slice_eq_of_getElem?_eq' fun k hk => hPresDone _ (by omega) (by omega) (by omega)
      · intro idx hIdx h1 h2 h3 h4
        rw [hPresDone idx hIdx h1 h3, hPres225 idx hIdx h2 h3, hPresTo187 idx hIdx h1 h4]
    · intro stNext hLenNext hExNext hSampNext hRef01Next hRef23Next hPresNext
      refine step_refill_loop_buf hAlign hMax rem (extra + 1) (by omega)
        (C := D) (samp := fun l => min (samp1 l) 256) (hws := hws1) (stack := stNext)
        hLenNext (fun l => (hDStep l).1) hRef01Next hRef23Next hInv1 hExNext (fun l => ?_) hSampNext ?_
      · rw [← (hGe225 l (by omega)).1]
        exact slice_eq_of_getElem?_eq' fun k hk => hPresNext _ (by omega) (by omega) (by omega)
      · intro extraEnd hwsEnd stEnd hLenEnd hInvEnd hHwsEnd hPresEnd
        refine hCont extraEnd hwsEnd stEnd hLenEnd hInvEnd hHwsEnd fun idx hIdx h1 h2 h3 h4 => ?_
        rw [hPresEnd idx hIdx h1 h2 h3 h4, hPresNext idx hIdx h1 h3, hPres225 idx hIdx h2 h3, hPresTo187 idx hIdx h1 h4]


/-! ### Section 4f: Row Compaction (`b229..b234`), Call-Free Island Lift (`b100..b234`), Copy-Out (`b234..b237`), & Loop Header (`b89`) -/

private theorem slice512_of_chunks16 {stack p : List (BitVec 8)} {base : Nat}
    (hLen : stack.length = 34800) (hPLen : p.length = 512) (_hFit : base + 512 ≤ 34800)
    (hCh : ∀ j < 32, (stack.drop (base + 16 * j)).take 16 = Val.encodeLE .w128 (.v128 (word128OfBytesLE p (16 * j)))) :
    (stack.drop base).take 512 = p := by
  apply List.ext_getElem?
  intro idx
  by_cases hIdx : idx < 512
  · have hJ : idx / 16 < 32 := by omega
    have hR : idx % 16 < 16 := by omega
    have hEq := congrArg (fun l => l[idx % 16]?) (hCh (idx / 16) hJ)
    rw [← val_encodeLE_w128_word128OfBytesLE p (16 * (idx / 16)) (by omega)] at hEq
    simp only [List.getElem?_take_of_lt hR, List.getElem?_drop] at hEq
    rw [List.getElem?_take_of_lt hIdx, List.getElem?_drop]
    have h1 : base + idx = base + 16 * (idx / 16) + idx % 16 := by omega
    have h2 : 16 * (idx / 16) + idx % 16 = idx := by omega
    rw [h1, hEq, h2]
  · rw [List.getElem?_eq_none (by simp [hLen]; omega), List.getElem?_eq_none (by rw [hPLen]; omega)]

private def hwsChunkSpills (fH : Nat → Nat → BitVec 128) (l : Nat) : List (Nat × BitVec 128) :=
  (List.range 32).map fun j => (4288 + 544 * l + 16 * j, fH l j)

private def b229OutPairs (fH : Nat → Nat → BitVec 128) : List (Nat × BitVec 128) :=
  ((List.range 31).map fun j => (4320 + 16 * j, fH 0 (j + 1))) ++
  ((List.range 29).map fun j => (4816 + 16 * j, fH 1 j)) ++
  [(5312, fH 1 31)]

private def b229OutOffs : List Nat :=
  ((List.range 31).map fun j => 4320 + 16 * j) ++
  ((List.range 29).map fun j => 4816 + 16 * j) ++ [5312]

private def b231ArgsT (vi : BitVec 64) (fH : Nat → Nat → BitVec 128) : List TVal :=
  [ .val (.int .w64 (vi + 1#64)), .ptr 1 0, .ptr 0 28760, .ptr 0 4288, .ptr 0 34864,
    .val (.v128 (fH 1 30)), .val (.v128 (fH 1 29)), .val (.int .w64 vi), .ptr 0 26448,
    .val (.int .w64 4#64), .val (.int .w64 544#64), .val (.v128 (fH 0 0)) ]

private def b231OutPairs (fH : Nat → Nat → BitVec 128) : List (Nat × BitVec 128) :=
  [(5296, fH 1 30)] ++
  ((List.range 32).map fun j => (5328 + 16 * j, fH 2 j)) ++
  ((List.range 30).map fun j => (5840 + 16 * j, fH 3 j))

private def b231OutOffs : List Nat :=
  [5296] ++ ((List.range 32).map fun j => 5328 + 16 * j) ++ ((List.range 30).map fun j => 5840 + 16 * j)

private def b233ArgsT (vi : BitVec 64) (fH : Nat → Nat → BitVec 128) : List TVal :=
  [ .val (.int .w64 (vi + 1#64)), .ptr 1 0, .ptr 0 28760, .ptr 0 4288, .val (.int .w64 0#64),
    .ptr 0 34864, .val (.v128 (fH 3 31)), .val (.v128 (fH 1 29)), .val (.int .w64 vi),
    .ptr 0 26448, .val (.int .w64 4#64), .val (.int .w64 544#64), .val (.v128 (fH 0 0)),
    .val (.bool false) ]

private def b234ArgsT (vi : BitVec 64) : List TVal :=
  [ .val (.int .w64 (vi + 1#64)), .ptr 1 0, .ptr 0 28760, .ptr 0 4288, .val (.int .w64 0#64),
    .ptr 0 34864, .val (.int .w64 vi), .ptr 0 26448, .val (.int .w64 4#64), .val (.int .w64 544#64) ]

private def b234Args (ab0 rcPtr : BitVec 64) (i : Nat) : List Val :=
  (b234ArgsT (BitVec.ofNat 64 i)).map (ExtVal.eval (fun | 0 => ab0 | 1 => rcPtr | _ => 0#64))

private def evalB229To231 (targs : List ExtVal)
    (rd229 rd230 : Nat → MemW → Nat → Option ExtVal) :
    Option (List ExtVal × List (Option (BitVec 128)) × Bool) :=
  if MlKemV5SymEngine.extEnvAllExact targs then
    match runLogBrChain mlkemV5KyberDec_l1 rowSymMap b88AllocaMap rd229 1 229 targs [] with
    | some (230, a230, wl229) =>
      match mlkemV5KyberDec_l1.blocks[230]? with
      | some blk230 =>
        match stepLogOpsLoc rowSymMap b88AllocaMap rd230 (blk230.ops.take 124) a230.reverse [] with
        | some (senv1, wl230a) =>
          if MlKemV5SymEngine.extEnvAllExact senv1 then
            match lookupWlog8 wl230a 4296 with
            | some (.val (.int .w64 4#64)) =>
              match stepLogOpsLoc rowSymMap b88AllocaMap (mkLogRd [] [(4296, .val (.int .w64 4#64))]) (blk230.ops.drop 124) senv1 [] with
              | some (senv2, wl230b) =>
                match blk230.term with
                | .br 231 nargs =>
                  let nSArgs := nargs.map (getSVal senv2)
                  if MlKemV5SymEngine.extEnvAllExact nSArgs then
                    let wlAll := wl230b ++ wl230a ++ wl229
                    let wrOk :=
                      (wlogWritten8 wl229).all (fun o => 4320 ≤ o && o + 8 ≤ 4800) &&
                      (wlogWritten8 wl230a).all (fun o => 4288 ≤ o && o + 8 ≤ 5328) &&
                      (wlogWritten8 wl230b).all (fun o => 4288 ≤ o && o + 8 ≤ 5328)
                    some (nSArgs, (4288 :: b229OutOffs).map (lookupWlog16 wlAll), wrOk)
                  else none
                | _ => none
              | none => none
            | _ => none
          else none
        | none => none
      | none => none
    | _ => none
  else none

private theorem bufReaches_b229_b231
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {bases : Nat → BitVec 64}
    {rd229 rd230 : Nat → MemW → Nat → Option ExtVal} {stack0 : List (BitVec 8)} {mTail : BufMem} {rs : RegEnv}
    {targs outArgs : List ExtVal} {chk16 : List (Option (BitVec 128))}
    (hAlign0 : (bases 0).toNat % 16 = 0)
    (hLen0 : stack0.length = 34800)
    (hSym : ∀ s sv, rowSymMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, b88AllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hRd229 : ∀ w off ev, rd229 0 w off = some ev → off + w.bytes ≤ 34800 ∧ Val.decodeLE w ((stack0.drop off).take w.bytes) = ev.eval bases)
    (hRd229T : ∀ bi w off ev, rd229 (bi + 1) w off = some ev → False)
    (hRd230 : ∀ w off ev, rd230 0 w off = some ev →
      off + w.bytes ≤ 34800 ∧ (off + w.bytes ≤ 4320 ∨ 4800 ≤ off) ∧
      Val.decodeLE w ((stack0.drop off).take w.bytes) = ev.eval bases)
    (hRd230T : ∀ bi w off ev, rd230 (bi + 1) w off = some ev → False)
    (hEval : evalB229To231 targs rd229 rd230 = some (outArgs, chk16, true))
    (hCont : ∀ wlAll,
      MlKemV5SymEngine.wlogValid 34800 wlAll = true →
      (4288 :: b229OutOffs).map (lookupWlog16 wlAll) = chk16 →
      (∀ o ∈ wlogWritten8 wlAll, 4288 ≤ o ∧ o + 8 ≤ 5328) →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        231 (outArgs.map (ExtVal.eval bases)) rs
        (.init (bases 0) .full (MlKemV5SymEngine.applyWritesRev bases stack0 wlAll) :: mTail) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      229 (targs.map (ExtVal.eval bases)) rs
      (.init (bases 0) .full stack0 :: mTail) arm64BufRawSem := by
  unfold evalB229To231 at hEval
  split at hEval; swap; · cases hEval
  rename_i hEx0
  split at hEval; swap; · cases hEval
  rename_i a230 wl229 hR229
  split at hEval; swap; · cases hEval
  rename_i blk230 hBlk230
  split at hEval; swap; · cases hEval
  rename_i senv1 wl230a hS1
  split at hEval; swap; · cases hEval
  rename_i hExSenv1
  split at hEval; swap; · cases hEval
  rename_i hLk4296
  split at hEval; swap; · cases hEval
  rename_i senv2 wl230b hS2
  split at hEval; swap; · cases hEval
  rename_i nargs hT230
  dsimp only at hEval
  split at hEval; swap; · cases hEval
  rename_i hExOut
  simp only [Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hEval
  rcases hEval with ⟨rfl, hChk16, ⟨⟨hWr229, hWr230a⟩, hWr230b⟩⟩
  have hEx230 : MlKemV5SymEngine.extEnvAllExact a230 = true := by
    unfold runLogBrChain at hR229
    split at hR229; · cases hR229
    split at hR229; · cases hR229
    split at hR229
    · dsimp only at hR229
      split at hR229
      · rw [strictExtValList_eq] at hR229; simp only [runLogBrChain, Option.some.injEq, Prod.mk.injEq] at hR229; rcases hR229 with ⟨_, rfl, _⟩; assumption
      · cases hR229
    · cases hR229
  refine bufReaches_runLogBrChain (bases := bases) (symMap := rowSymMap) (allocaMap := b88AllocaMap)
    (rd := rd229) (stack0 := stack0) (mTail := mTail)
    hAlign0 hLen0 hSym hAlloca hRd229 (fun bi w off ev h => False.elim (hRd229T bi w off ev h)) 1 hEx0 rfl hR229 ?_
  intro hVal229
  let st1 := MlKemV5SymEngine.applyWritesRev bases stack0 wl229
  have hLen1 : st1.length = 34800 :=
    (MlKemV5SymEngine.applyWritesRev_length bases stack0 wl229 (by rw [hLen0]; exact hVal229)).trans hLen0
  have hRd230' : ∀ w off ev, rd230 0 w off = some ev →
      off + w.bytes ≤ 34800 ∧ Val.decodeLE w ((st1.drop off).take w.bytes) = ev.eval bases := by
    intro w off ev h
    obtain ⟨hFit, hDisj, hDec⟩ := hRd230 w off ev h
    refine ⟨hFit, ?_⟩
    have hSl : (st1.drop off).take w.bytes = (stack0.drop off).take w.bytes :=
      slice_eq_of_getElem?_eq' fun k hk =>
        MlKemV5SymEngine.applyWritesRev_getElem?_outside bases stack0 wl229 (by rw [hLen0]; exact hVal229)
          (wlogDisjoint_of_written8 wl229 fun o ho => by have := hWr229 o ho; omega)
    rw [hSl]; exact hDec
  have hExAll : ∀ xs : List ExtVal, MlKemV5SymEngine.extEnvAllExact xs = xs.all MlKemV5SymEngine.extValIsExact := by
    intro xs; induction xs with | nil => rfl | cons x rest ih => simp [MlKemV5SymEngine.extEnvAllExact, ih]
  have hEx230Rev : MlKemV5SymEngine.extEnvAllExact a230.reverse = true := by
    rw [hExAll, List.all_reverse, ← hExAll]; exact hEx230
  have hS1' := hS1; rw [stepLogOpsLoc_eq] at hS1'
  have hS2' := hS2; rw [stepLogOpsLoc_eq] at hS2'
  refine BufReaches.step_blk_eq hBlk230 (promoteBlock_ops_empty Mem2RegPlan.empty 230 blk230 rfl rfl) ?_
  rw [hT230, ← List.map_reverse]
  have hOpsSplit : blk230.ops.map PromotedOp.orig =
      (blk230.ops.take 124).map PromotedOp.orig ++ ((blk230.ops.drop 124).map PromotedOp.orig ++ []) := by
    rw [List.append_nil, ← List.map_append, List.take_append_drop]
  rw [hOpsSplit]
  refine MlKemV5SymEngine.bufFuncMReaches_of_stepLogOpsFast (bases := bases) (stack0 := st1) (mTail := mTail)
    (fun _ => hAlign0) hLen1 (by omega)
    (symMapOfBase_eval_sound hSym) (allocaMapOfBase_eval_sound hAlloca)
    hRd230' (fun bi w off ev h => False.elim (hRd230T bi w off ev h)) hEx230Rev rfl hS1' ?_
  intro hVal230a
  let st2 := MlKemV5SymEngine.applyWritesRev bases st1 wl230a
  have hLen2 : st2.length = 34800 :=
    (MlKemV5SymEngine.applyWritesRev_length bases st1 wl230a (by rw [hLen1]; exact hVal230a)).trans hLen1
  have hRd4296 : ∀ w off ev, mkLogRd [] [(4296, .val (.int .w64 4#64))] 0 w off = some ev →
      off + w.bytes ≤ 34800 ∧ Val.decodeLE w ((st2.drop off).take w.bytes) = ev.eval bases := by
    refine mkLogRd_sound (fun _ h => by cases h) fun p hp => ?_
    simp only [List.mem_singleton] at hp; subst hp
    have ⟨_, hFit, wv, hEv, hSl⟩ := wlog_get8 (bases := bases) (bs := st1) (by rw [hLen1]; exact hVal230a) hLk4296
    rw [hLen1] at hFit; exact ⟨hFit, wv, hEv, hSl⟩
  refine MlKemV5SymEngine.bufFuncMReaches_of_stepLogOpsFast (bases := bases) (stack0 := st2) (mTail := mTail)
    (fun _ => hAlign0) hLen2 (by omega)
    (symMapOfBase_eval_sound hSym) (allocaMapOfBase_eval_sound hAlloca)
    hRd4296 (fun _ _ _ _ h => by cases h) hExSenv1 rfl hS2' ?_
  intro hVal230b
  simp only [evalPromotedOps, evalPromotedTerm]
  refine BufFuncMReaches.ret ?_
  have hGetMap : nargs.map (getSVal senv2) = nargs.map (extEnvGet senv2) :=
    List.map_congr_left fun v _ => getSVal_eq senv2 v
  rw [hGetMap] at hExOut
  rw [envGetList_map_eval_of_exact bases senv2 nargs hExOut, ← hGetMap]
  rw [show MlKemV5SymEngine.applyWritesRev bases st2 wl230b =
        MlKemV5SymEngine.applyWritesRev bases stack0 (wl230b ++ wl230a ++ wl229) by
      simp only [st2, st1, applyWritesRev_append, List.append_assoc]]
  have hValAll : MlKemV5SymEngine.wlogValid 34800 (wl230b ++ wl230a ++ wl229) = true := by
    simp [wlogValid_append, hVal230b, hVal230a, hVal229]
  have hWrAll : ∀ o ∈ wlogWritten8 (wl230b ++ wl230a ++ wl229), 4288 ≤ o ∧ o + 8 ≤ 5328 := by
    intro o ho
    simp only [wlogWritten8, List.map_append, clobTo8_append, List.mem_append] at ho
    rcases ho with (h | h) | h
    · exact hWr230b o h
    · exact hWr230a o h
    · have := hWr229 o h; omega
  exact hCont (wl230b ++ wl230a ++ wl229) hValAll hChk16 hWrAll

section
set_option maxRecDepth 32768

private theorem b229_b231_check (vi : BitVec 64) (fH : Nat → Nat → BitVec 128) :
    evalB229To231
      [ .val (.int .w64 (vi + 1#64)), .ptr 1 0, .ptr 0 28760, .ptr 0 4288,
        .ptr 0 34864, .val (.int .w64 vi), .ptr 0 26448, .val (.int .w64 544#64) ]
      (mkLogRd (hwsChunkSpills fH 0 ++ hwsChunkSpills fH 1))
      (mkLogRd ([(176, 0x00000000000000040000000000000000#128), (4288, fH 0 0), (4304, fH 0 1)] ++ hwsChunkSpills fH 1)) =
    some (b231ArgsT vi fH, some 0x00000000000000040000000000000000#128 :: (b229OutPairs fH).map (fun p => some p.2), true) := by
  rfl_kernel

private theorem b231_b233_check (vi : BitVec 64) (fH : Nat → Nat → BitVec 128) :
    evalLogTwoDisjoint rowSymMap b88AllocaMap 231 232 (b231ArgsT vi fH)
      (mkLogRd (hwsChunkSpills fH 2) [(4288, .val (.int .w64 0#64))])
      (mkLogRd ((hwsChunkSpills fH 2).drop 27 ++ hwsChunkSpills fH 3))
      b231OutOffs []
      (fun w => w.all (fun o => o == 5296 || o == 5304 || (5328 ≤ o && o + 8 ≤ 5808)))
      (fun w => w.all (fun o => 5808 ≤ o && o + 8 ≤ 6320)) =
    some (233, b233ArgsT vi fH, (b231OutPairs fH).map (fun p => some p.2), [], true) := by
  rfl_kernel

private theorem b233_check (vi : BitVec 64) (fH : Nat → Nat → BitVec 128) :
    evalLogCondBr rowSymMap b88AllocaMap 233 (b233ArgsT vi fH)
      (mkLogRd [(6400, fH 3 30)]) [4304, 5280, 6320, 6336] []
      (fun w => w.all (fun o => o == 4304 || o == 4312 || o == 5280 || o == 5288 || (6320 ≤ o && o + 8 ≤ 6360))) =
    some (.val (.bool false), 89, [ .val (.int .w64 (vi + 1#64)), .ptr 1 0, .ptr 0 28760, .ptr 0 4288, .ptr 0 34864, .ptr 0 26448, .val (.int .w64 544#64) ],
          234, b234ArgsT vi, [some (fH 0 0), some (fH 1 29), some (fH 3 30), some (fH 3 31)], [], true) := by
  rfl_kernel

end

/-- Step `b229..b233 → b234` (compacts `hws[0..3]` from stride 544 at `4288` into contiguous `4 × 512` B at `4304`). -/
private theorem step_b229_b234_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rho stack : List (BitVec 8)}
    {hws : Fin 4 → List (BitVec 16)} {i : Nat} {rs : RegEnv}
    (hAlign : (ab 0).toNat % 16 = 0)
    (hCache : KyberDecSetupCache (ab 0) rho stack)
    (hHwsLen : ∀ l : Fin 4, (hws l).length = 272)
    (hHwsSl : ∀ l : Fin 4, (stack.drop (4288 + 544 * l.1)).take 544 = packHalfwordsLE (hws l))
    (hCont : ∀ stack' : List (BitVec 8),
      KyberDecSetupCache (ab 0) rho stack' →
      (∀ c : Fin 4, (stack'.drop (4304 + 512 * c.1)).take 512 = (packHalfwordsLE (hws c)).take 512) →
      (∀ idx < 34800, (idx < 4288 ∨ 6360 ≤ idx) → stack'[idx]? = stack[idx]?) →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        234 (b234Args (ab 0) (symAddr 19) i) rs
        [.init (ab 0) .full stack', .init (symAddr 19) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      229 (b229Args (ab 0) (symAddr 19) i) rs
      [.init (ab 0) .full stack, .init (symAddr 19) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun | 0 => ab 0 | 1 => symAddr 19 | _ => 0#64
  have hSym : ∀ s sv, rowSymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := by
    intro s sv h; match s with | 19 => simp [rowSymMap] at h; subst h; rfl | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | _ + 20 => simp [rowSymMap] at h
  have hAlloca : ∀ slot sv, b88AllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h; cases slot with | zero => simp [b88AllocaMap] at h; subst h; rfl | succ _ => simp [b88AllocaMap] at h
  let pBs : Fin 4 → List (BitVec 8) := fun c => (packHalfwordsLE (hws c)).take 512
  have hPLen : ∀ c : Fin 4, (pBs c).length = 512 := fun c => by
    simp [pBs, packHalfwordsLE_length_272 (hHwsLen c)]
  let fH : Nat → Nat → BitVec 128 := fun l j =>
    if h : l < 4 then word128OfBytesLE (pBs ⟨l, h⟩) (16 * j) else 0#128
  have hChunkIn : ∀ (l : Nat) (hl : l < 4) (j : Nat) (hj : j < 32),
      (stack.drop (4288 + 544 * l + 16 * j)).take 16 = Val.encodeLE .w128 (.v128 (fH l j)) := by
    intro l hl j hj
    have hP : ((pBs ⟨l, hl⟩).drop (16 * j)).take 16 = Val.encodeLE .w128 (.v128 (fH l j)) := by
      simp only [fH, hl, ↓reduceDIte]
      exact val_encodeLE_w128_word128OfBytesLE (pBs ⟨l, hl⟩) (16 * j) (by rw [hPLen]; omega)
    rw [← hP]
    have hSl := hHwsSl ⟨l, hl⟩
    apply List.ext_getElem?; intro k
    by_cases hk : k < 16
    · have h1 := congrArg (fun xs => xs[16 * j + k]?) hSl
      simp only [List.getElem?_take_of_lt (show 16 * j + k < 544 by omega), List.getElem?_drop] at h1
      rw [List.getElem?_take_of_lt hk, List.getElem?_take_of_lt hk, List.getElem?_drop, List.getElem?_drop,
          show pBs ⟨l, hl⟩ = (packHalfwordsLE (hws ⟨l, hl⟩)).take 512 from rfl,
          List.getElem?_take_of_lt (show 16 * j + k < 512 by omega),
          show 4288 + 544 * l + 16 * j + k = 4288 + 544 * l + (16 * j + k) by omega, h1]
    · simp [hk]
  -- Part 1: b229..b230 → b231
  let c16_229 := hwsChunkSpills fH 0 ++ hwsChunkSpills fH 1
  let c16_230 := [(176, 0x00000000000000040000000000000000#128), (4288, fH 0 0), (4304, fH 0 1)] ++ hwsChunkSpills fH 1
  have hRd229 : ∀ w off ev, mkLogRd c16_229 [] 0 w off = some ev →
      off + w.bytes ≤ 34800 ∧ Val.decodeLE w ((stack.drop off).take w.bytes) = ev.eval bases := by
    refine mkLogRd_sound ?_ (fun _ h => by cases h)
    intro p hp; simp only [c16_229, hwsChunkSpills, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · exact ⟨by omega, hChunkIn 0 (by omega) j hj⟩
    · exact ⟨by omega, hChunkIn 1 (by omega) j hj⟩
  have hRd230 : ∀ w off ev, mkLogRd c16_230 [] 0 w off = some ev →
      off + w.bytes ≤ 34800 ∧ (off + w.bytes ≤ 4320 ∨ 4800 ≤ off) ∧
      Val.decodeLE w ((stack.drop off).take w.bytes) = ev.eval bases := by
    intro w off ev h
    obtain ⟨rfl, v, hp, rfl⟩ := mkLogRd_nil_mem h
    simp only [c16_230, hwsChunkSpills, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range, Prod.mk.injEq] at hp
    rcases hp with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨j, hj, rfl, rfl⟩
    · exact ⟨by simp only [MemW.bytes]; omega, by simp only [MemW.bytes]; omega, by rw [hCache.slot176]; exact Val.decodeLE_encodeLE (w := .w128) (v := .v128 _) rfl⟩
    · exact ⟨by simp only [MemW.bytes]; omega, by simp only [MemW.bytes]; omega, by rw [hChunkIn 0 (by omega) 0 (by omega)]; exact Val.decodeLE_encodeLE (w := .w128) (v := .v128 _) rfl⟩
    · exact ⟨by simp only [MemW.bytes]; omega, by simp only [MemW.bytes]; omega, by rw [hChunkIn 0 (by omega) 1 (by omega)]; exact Val.decodeLE_encodeLE (w := .w128) (v := .v128 _) rfl⟩
    · exact ⟨by simp only [MemW.bytes]; omega, by simp only [MemW.bytes]; omega, by rw [hChunkIn 1 (by omega) j hj]; exact Val.decodeLE_encodeLE (w := .w128) (v := .v128 _) rfl⟩
  have hB229Eq : b229Args (ab 0) (symAddr 19) i =
      ([ .val (.int .w64 (BitVec.ofNat 64 i + 1#64)), .ptr 1 0, .ptr 0 28760, .ptr 0 4288,
         .ptr 0 34864, .val (.int .w64 (BitVec.ofNat 64 i)), .ptr 0 26448, .val (.int .w64 544#64) ] : List TVal).map
        (ExtVal.eval bases) := by
    simp [b229Args, ExtVal.eval, bases]
  rw [hB229Eq]
  refine bufReaches_b229_b231 (bases := bases) (rd229 := mkLogRd c16_229) (rd230 := mkLogRd c16_230)
    (stack0 := stack) (mTail := [.init (symAddr 19) .discarded keccakRcAtom.bytes])
    hAlign hCache.len hSym hAlloca hRd229 (fun _ _ _ _ h => by cases h) hRd230 (fun _ _ _ _ h => by cases h)
    (b229_b231_check (BitVec.ofNat 64 i) fH) ?_
  intro wl1 hVal1 h16_1 hWr1S
  let st231 := MlKemV5SymEngine.applyWritesRev bases stack wl1
  have hLen231 : st231.length = 34800 :=
    (MlKemV5SymEngine.applyWritesRev_length bases stack wl1 (by rw [hCache.len]; exact hVal1)).trans hCache.len
  have hPres231 : ∀ idx < 34800, (∀ o ∈ wlogWritten8 wl1, idx < o ∨ o + 8 ≤ idx) → st231[idx]? = stack[idx]? :=
    fun idx _ hOut => MlKemV5SymEngine.applyWritesRev_getElem?_outside bases stack wl1 (by rw [hCache.len]; exact hVal1) (wlogDisjoint_of_written8 wl1 hOut)
  have hPres1 : ∀ idx < 34800, (idx < 4288 ∨ 5328 ≤ idx) → st231[idx]? = stack[idx]? :=
    fun idx hIdx hOut => hPres231 idx hIdx fun o ho => by have := hWr1S o ho; omega
  simp only [List.map_cons, List.cons.injEq] at h16_1
  have h4288_16 : (st231.drop 4288).take 16 = Val.encodeLE .w128 (.v128 0x00000000000000040000000000000000#128) :=
    (wlog_get16 (by rw [hCache.len]; exact hVal1) h16_1.1).2
  have h4288_8 : (st231.drop 4288).take 8 = Val.encodeLE .w64 (.int .w64 0#64) := by
    have h1 := congrArg (List.take 8) h4288_16
    simp only [List.take_take, Nat.min_eq_left (by omega : 8 ≤ 16)] at h1
    exact h1.trans (by decide)
  have hLk1 : ∀ p ∈ b229OutPairs fH, (st231.drop p.1).take 16 = Val.encodeLE .w128 (.v128 p.2) := by
    have hMapP : ((b229OutPairs fH).map Prod.fst).map (lookupWlog16 wl1) = (b229OutPairs fH).map (fun p => some p.2) := by
      have hOffs : (b229OutPairs fH).map Prod.fst = b229OutOffs := by
        simp [b229OutPairs, b229OutOffs, List.map_append, List.map_map, Function.comp_def]
      simpa [hOffs] using h16_1.2
    have hLk := lookupFn_of_map_pairs (lookupWlog16 wl1) (b229OutPairs fH) hMapP
    exact fun p hp => (wlog_get16 (by rw [hCache.len]; exact hVal1) (hLk p hp)).2
  -- Part 2: b231..b232 → b233
  have hRd231 : ∀ w off ev, mkLogRd (hwsChunkSpills fH 2) [(4288, .val (.int .w64 0#64))] 0 w off = some ev →
      off + w.bytes ≤ 34800 ∧ Val.decodeLE w ((st231.drop off).take w.bytes) = ev.eval bases := by
    refine mkLogRd_sound ?_ ?_
    · intro p hp; simp only [hwsChunkSpills, List.mem_map, List.mem_range] at hp; rcases hp with ⟨j, hj, rfl⟩
      exact ⟨by omega, by rw [← hChunkIn 2 (by omega) j hj]; exact slice_eq_of_getElem?_eq' fun k hk => hPres1 _ (by omega) (by omega)⟩
    · intro p hp; simp only [List.mem_singleton] at hp; subst hp
      exact ⟨by omega, 0#64, rfl, h4288_8⟩
  have hRd232 : ∀ w off ev, mkLogRd ((hwsChunkSpills fH 2).drop 27 ++ hwsChunkSpills fH 3) [] 0 w off = some ev →
      off + w.bytes ≤ 34800 ∧ 5808 ≤ off ∧ Val.decodeLE w ((st231.drop off).take w.bytes) = ev.eval bases := by
    intro w off ev h
    obtain ⟨rfl, v, hp, rfl⟩ := mkLogRd_nil_mem h
    simp only [List.mem_append] at hp
    rcases hp with h2 | h3
    · have h2' : (off, v) ∈ ((List.range 32).drop 27).map (fun j => (4288 + 544 * 2 + 16 * j, fH 2 j)) := by
        simpa [hwsChunkSpills, List.map_drop] using h2
      simp only [List.mem_map] at h2'
      rcases h2' with ⟨j, hj, hEq⟩; cases hEq
      have hjB : 27 ≤ j ∧ j < 32 := by
        have := List.mem_iff_getElem.mp hj; rcases this with ⟨k, hk, rfl⟩
        simp only [List.length_drop, List.length_range] at hk
        simp only [List.getElem_drop, List.getElem_range]; omega
      refine ⟨by simp only [MemW.bytes]; omega, by omega, ?_⟩
      rw [show (st231.drop (4288 + 544 * 2 + 16 * j)).take 16 = (stack.drop (4288 + 544 * 2 + 16 * j)).take 16 from
            slice_eq_of_getElem?_eq' fun k hk => hPres1 _ (by omega) (by omega),
          hChunkIn 2 (by omega) j hjB.2]
      exact Val.decodeLE_encodeLE (w := .w128) (v := .v128 _) rfl
    · simp only [hwsChunkSpills, List.mem_map, List.mem_range, Prod.mk.injEq] at h3
      rcases h3 with ⟨j, hj, rfl, rfl⟩
      refine ⟨by simp only [MemW.bytes]; omega, by omega, ?_⟩
      rw [show (st231.drop (4288 + 544 * 3 + 16 * j)).take 16 = (stack.drop (4288 + 544 * 3 + 16 * j)).take 16 from
            slice_eq_of_getElem?_eq' fun k hk => hPres1 _ (by omega) (by omega),
          hChunkIn 3 (by omega) j hj]
      exact Val.decodeLE_encodeLE (w := .w128) (v := .v128 _) rfl
  refine bufReaches_logTwoDisjoint (bases := bases)
    (rd1 := mkLogRd (hwsChunkSpills fH 2) [(4288, .val (.int .w64 0#64))])
    (rd2 := mkLogRd ((hwsChunkSpills fH 2).drop 27 ++ hwsChunkSpills fH 3))
    (stack0 := st231) (mTail := [.init (symAddr 19) .discarded keccakRcAtom.bytes])
    hAlign hLen231 (rowSymMap_sound (ab 0) symAddr) (b88AllocaMap_sound bases ab rfl)
    hRd231 (fun _ _ _ _ h => by cases h)
    (fun w off ev h => ⟨(hRd232 w off ev h).1, (hRd232 w off ev h).2.2⟩) (fun _ _ _ _ h => by cases h)
    (fun wl1 hWr1 w off ev h o ho k hk => by
      have hGe := (hRd232 w off ev h).2.1
      have hO := List.all_eq_true.mp hWr1 o ho
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hO
      rcases hO with (rfl | rfl) | ⟨_, _⟩ <;> omega)
    (b231_b233_check (BitVec.ofNat 64 i) fH) ?_
  intro wl2a wl2b hVal2 h16_2 _ hWr2a hWr2b
  let wl2 := wl2b ++ wl2a
  let st233 := MlKemV5SymEngine.applyWritesRev bases st231 wl2
  have hLen233 : st233.length = 34800 :=
    (MlKemV5SymEngine.applyWritesRev_length bases st231 wl2 (by rw [hLen231]; exact hVal2)).trans hLen231
  have hPres2 : ∀ idx < 34800, (idx < 5296 ∨ 5312 ≤ idx) → (idx < 5328 ∨ 6320 ≤ idx) → st233[idx]? = st231[idx]? := by
    intro idx _ h1 h2
    refine MlKemV5SymEngine.applyWritesRev_getElem?_outside bases st231 wl2 (by rw [hLen231]; exact hVal2)
      (wlogDisjoint_of_written8 wl2 fun o ho => ?_)
    simp only [wl2, wlogWritten8, List.map_append, clobTo8_append, List.mem_append] at ho
    rcases ho with hb | ha
    · have := List.all_eq_true.mp hWr2b o hb; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; omega
    · have := List.all_eq_true.mp hWr2a o ha; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      rcases this with (rfl | rfl) | ⟨_, _⟩ <;> omega
  have hLk2 : ∀ p ∈ b231OutPairs fH, (st233.drop p.1).take 16 = Val.encodeLE .w128 (.v128 p.2) := by
    have hMapP : ((b231OutPairs fH).map Prod.fst).map (lookupWlog16 wl2) = (b231OutPairs fH).map (fun p => some p.2) := by
      have hOffs : (b231OutPairs fH).map Prod.fst = b231OutOffs := by
        simp [b231OutPairs, b231OutOffs, List.map_append, List.map_map, Function.comp_def]
      simpa [hOffs] using h16_2
    have hLk := lookupFn_of_map_pairs (lookupWlog16 wl2) (b231OutPairs fH) hMapP
    exact fun p hp => (wlog_get16 (by rw [hLen231]; exact hVal2) (hLk p hp)).2
  -- Part 3: b233 → b234 (condBr false!)
  have hRd233 : ∀ w off ev, mkLogRd [(6400, fH 3 30)] [] 0 w off = some ev →
      off + w.bytes ≤ 34800 ∧ Val.decodeLE w ((st233.drop off).take w.bytes) = ev.eval bases := by
    refine mkLogRd_sound (fun p hp => ?_) (fun _ h => by cases h)
    simp only [List.mem_singleton] at hp; subst hp
    refine ⟨by omega, ?_⟩
    rw [← hChunkIn 3 (by omega) 30 (by omega)]
    exact slice_eq_of_getElem?_eq' fun k hk => by rw [hPres2 _ (by omega) (by omega) (by omega), hPres1 _ (by omega) (by omega)]
  refine bufReaches_logCondBr (bases := bases) (stack0 := st233)
    (mTail := [.init (symAddr 19) .discarded keccakRcAtom.bytes]) (cond := false)
    hAlign hLen233 (rowSymMap_sound (ab 0) symAddr) (b88AllocaMap_sound bases ab rfl)
    hRd233 (fun _ _ _ _ h => by cases h) (b233_check (BitVec.ofNat 64 i) fH) rfl ?_
  intro wl3 stack' hSt3Eq hLen' hVal3 h16_3 _ hWr3 hPres'
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [show (b234ArgsT (BitVec.ofNat 64 i)).map (ExtVal.eval bases) = b234Args (ab 0) (symAddr 19) i by
      simp [b234Args, b234ArgsT, ExtVal.eval, bases]]
  have hPres3 : ∀ idx < 34800, (idx < 4304 ∨ 4320 ≤ idx) → (idx < 5280 ∨ 5296 ≤ idx) → (idx < 6320 ∨ 6360 ≤ idx) →
      stack'[idx]? = st233[idx]? :=
    fun idx hIdx h1 h2 h3 => hPres' idx hIdx fun o ho => by
      have := List.all_eq_true.mp hWr3 o ho
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      rcases this with (((rfl | rfl) | rfl) | rfl) | ⟨_, _⟩ <;> omega
  have hPresAll : ∀ idx < 34800, (idx < 4288 ∨ 6360 ≤ idx) → stack'[idx]? = stack[idx]? := fun idx hIdx hOut => by
    rw [hPres3 idx hIdx (by omega) (by omega) (by omega), hPres2 idx hIdx (by omega) (by omega), hPres1 idx hIdx (by omega)]
  have h16' : ∀ off v, lookupWlog16 wl3 off = some v → (stack'.drop off).take 16 = Val.encodeLE .w128 (.v128 v) := by
    subst hSt3Eq; exact fun off v h => (wlog_get16 (by rw [hLen233]; exact hVal3) h).2
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h16_3
  refine hCont stack'
    (setupCache_preserved hCache hLen' fun idx hLt _ => hPresAll idx (by omega) (by omega))
    (fun c => slice512_of_chunks16 hLen' (hPLen c) (by omega) fun j hj => ?_) hPresAll
  have hGoalEq : Val.encodeLE .w128 (.v128 (word128OfBytesLE (pBs c) (16 * j))) = Val.encodeLE .w128 (.v128 (fH c.1 j)) := by
    simp [fH, c.2]
  rw [hGoalEq]
  rcases c with ⟨cv, hcv⟩
  interval_cases cv <;> dsimp only
  · by_cases hj0 : j = 0
    · subst hj0; exact h16' 4304 (fH 0 0) h16_3.1
    · have hMem : (4304 + 16 * j, fH 0 j) ∈ b229OutPairs fH := by
        simp only [b229OutPairs, List.mem_append, List.mem_map, List.mem_range]
        left; left; exact ⟨j - 1, by omega, Prod.ext (by omega) (congrArg (fH 0) (by omega))⟩
      have hOld := hLk1 _ hMem
      rw [show 4304 + 512 * 0 + 16 * j = 4304 + 16 * j by omega, ← hOld]
      exact slice_eq_of_getElem?_eq' fun k hk => by
        rw [hPres3 _ (by omega) (by omega) (by omega) (by omega), hPres2 _ (by omega) (by omega) (by omega)]
  · by_cases hj29 : j < 29
    · have hMem : (4816 + 16 * j, fH 1 j) ∈ b229OutPairs fH := by
        simp only [b229OutPairs, List.mem_append, List.mem_map, List.mem_range]
        left; right; exact ⟨j, hj29, rfl⟩
      have hOld := hLk1 _ hMem
      rw [show 4304 + 512 * 1 + 16 * j = 4816 + 16 * j by omega, ← hOld]
      exact slice_eq_of_getElem?_eq' fun k hk => by
        rw [hPres3 _ (by omega) (by omega) (by omega) (by omega), hPres2 _ (by omega) (by omega) (by omega)]
    · have hjCase : j = 29 ∨ j = 30 ∨ j = 31 := by omega
      rcases hjCase with rfl | rfl | rfl
      · exact h16' 5280 (fH 1 29) h16_3.2.1
      · have hMem : (5296, fH 1 30) ∈ b231OutPairs fH := by simp [b231OutPairs]
        rw [show 4304 + 512 * 1 + 16 * 30 = 5296 by omega, ← hLk2 _ hMem]
        exact slice_eq_of_getElem?_eq' fun k hk => hPres3 _ (by omega) (by omega) (by omega) (by omega)
      · have hMem : (5312, fH 1 31) ∈ b229OutPairs fH := by simp [b229OutPairs]
        rw [show 4304 + 512 * 1 + 16 * 31 = 5312 by omega, ← hLk1 _ hMem]
        exact slice_eq_of_getElem?_eq' fun k hk => by
          rw [hPres3 _ (by omega) (by omega) (by omega) (by omega), hPres2 _ (by omega) (by omega) (by omega)]
  · have hMem : (5328 + 16 * j, fH 2 j) ∈ b231OutPairs fH := by
      simp only [b231OutPairs, List.mem_append, List.mem_map, List.mem_range]
      left; right; exact ⟨j, hj, rfl⟩
    rw [show 4304 + 512 * 2 + 16 * j = 5328 + 16 * j by omega, ← hLk2 _ hMem]
    exact slice_eq_of_getElem?_eq' fun k hk => hPres3 _ (by omega) (by omega) (by omega) (by omega)
  · by_cases hj30 : j < 30
    · have hMem : (5840 + 16 * j, fH 3 j) ∈ b231OutPairs fH := by
        simp only [b231OutPairs, List.mem_append, List.mem_map, List.mem_range]
        right; exact ⟨j, hj30, rfl⟩
      rw [show 4304 + 512 * 3 + 16 * j = 5840 + 16 * j by omega, ← hLk2 _ hMem]
      exact slice_eq_of_getElem?_eq' fun k hk => hPres3 _ (by omega) (by omega) (by omega) (by omega)
    · have hjCase : j = 30 ∨ j = 31 := by omega
      rcases hjCase with rfl | rfl
      · exact h16' 6320 (fH 3 30) h16_3.2.2.1
      · exact h16' 6336 (fH 3 31) h16_3.2.2.2

private theorem arm64WpPromotedBlock_of_bufReaches_pair
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {b bEnd : BlockId} {vs vsEnd : List Val} {rs : RegEnv}
    {stack : List (BitVec 8)} {P : List (BitVec 8) → Prop} {F : SepProp}
    (hReach : BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty)
      envCtx.symAddr ab cfg.tlsBase
      (fun out m' => ∃ stack', out = .jump bEnd vsEnd rs ∧
        m' = [.init (ab 0) .full stack', .init (envCtx.symAddr 19) .discarded keccakRcAtom.bytes] ∧ P stack')
      b vs rs [.init (ab 0) .full stack, .init (envCtx.symAddr 19) .discarded keccakRcAtom.bytes] arm64BufRawSem)
    (hCont : ∀ stack', P stack' →
      (ptsTo (ab 0) .full stack' ∗ kyberDecSampleRoSep envCtx ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
          post tailPost bEnd vsEnd rs) :
    (ptsTo (ab 0) .full stack ∗ kyberDecSampleRoSep envCtx ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
        post tailPost b vs rs := by
  let Frest : SepProp :=
    ptsTo (envCtx.symAddr 17) .discarded cst16_off2180Atom.bytes ∗
    ptsTo (envCtx.symAddr 18) .discarded cst16_off2190Atom.bytes ∗
    ptsTo (envCtx.symAddr 20) .discarded cst16_off21a0Atom.bytes ∗
    ptsTo (envCtx.symAddr 21) .discarded cst16_off21c0Atom.bytes ∗
    ptsTo (envCtx.symAddr 22) .discarded cst16_off21b0Atom.bytes ∗ F
  have hSwap : ∀ st : List (BitVec 8),
      (ptsTo (ab 0) .full st ∗ kyberDecSampleRoSep envCtx ∗ F) =
      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full st, .init (envCtx.symAddr 19) .discarded keccakRcAtom.bytes] ∗ Frest) := by
    intro st; rw [MlKemV5SymEngine.interpBufMem_pair_init]; simp only [kyberDecSampleRoSep, Frest]; sep_perm
  rw [hSwap stack]
  refine arm64WpPromotedBlock_kept_of_bufReaches kyberDecV5_sample_keptPlan_valid hReach ?_ ?_
  · intro nb nvs nrs m' hStop; rcases hStop with ⟨stack', hEq, rfl, hP⟩; cases hEq
    rw [← hSwap stack']; exact hCont stack' hP
  · intro _ _ _ hStop; rcases hStop with ⟨_, hEq, _, _⟩; cases hEq

private theorem step_b100_b234
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {rho stack3 : List (BitVec 8)} {i : Nat} {regs : RegEnv} {F : SepProp}
    (hAlign : (ab 0).toNat % 16 = 0)
    (hRhoLen : rho.length = 32)
    (hi : i < 4)
    (hTerm : Shake128MatrixTerminates rho 4)
    (hCache : KyberDecSetupCache (ab 0) rho stack3)
    (hA01 : SpillsHold (keccakF1600 (KyberSampleKeccak.shake128InitState rho i 0))
                       (keccakF1600 (KyberSampleKeccak.shake128InitState rho i 1)) a01RateSpills stack3)
    (hA23 : SpillsHold (keccakF1600 (KyberSampleKeccak.shake128InitState rho i 2))
                       (keccakF1600 (KyberSampleKeccak.shake128InitState rho i 3)) a23Spills stack3)
    (hK3In : SpillsHold (keccakF1600 (KyberSampleKeccak.shake128InitState rho i 0))
                        (keccakF1600 (KyberSampleKeccak.shake128InitState rho i 1)) k3Cfg.inSpills stack3)
    (hHwsInit : ∀ l : Fin 4, (stack3.drop (4288 + 544 * l.1)).take 544 = packHalfwordsLE (List.replicate 272 0#16))
    (hSampInit : ∀ l : Fin 4, (stack3.drop (26448 + 8 * l.1)).take 8 = leBytes64 0#64)
    (hCont : ∀ (stack4 : List (BitVec 8)) (rowPolys : Fin 4 → Poly16),
      KyberDecSetupCache (ab 0) rho stack4 →
      (∀ c : Fin 4, (stack4.drop (4304 + 512 * c.1)).take 512 = poly16ToBytes (rowPolys c)) →
      (∀ c : Fin 4, PolyBounded16 3328 (rowPolys c) ∧
        PolyRepresents (rowPolys c) (((sampleMatrixWith sampleNtt 4 rho false).getD i #[]).getD c.1 zeroPoly)) →
      (∀ idx < 34800, (idx < 272 ∨ 304 ≤ idx) → (idx < 416 ∨ 2560 ≤ idx) →
        (idx < 4288 ∨ 6464 ≤ idx) → (idx < 26448 ∨ 26480 ≤ idx) → (idx < 28496 ∨ 32592 ≤ idx) →
        stack4[idx]? = stack3[idx]?) →
      (ptsTo (ab 0) .full stack4 ∗ kyberDecSampleRoSep envCtx ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
          post tailPost 234 (b234Args (ab 0) (envCtx.symAddr 19) i) regs) :
    (ptsTo (ab 0) .full stack3 ∗ kyberDecSampleRoSep envCtx ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
        post tailPost 100
        (k3Cfg.inParams.map (KParamSpec.eval
          (fun j => (k2ScT i j).eval (fun | 0 => ab 0 | 1 => envCtx.symAddr 19 | _ => 0#64))
          (envCtx.symAddr 19) 0#64
          (keccakF1600 (KyberSampleKeccak.shake128InitState rho i 0))
          (keccakF1600 (KyberSampleKeccak.shake128InitState rho i 1))))
        regs := by
  let A : Fin 4 → KeccakState := fun l => keccakF1600 (KyberSampleKeccak.shake128InitState rho i l.1)
  have hAAbs : ∀ l : Fin 4, A l = keccakAbsorb 21 0x1f#8 (shake128Seed rho i l.1) :=
    fun l => KyberSampleKeccak.keccakF1600_shake128InitState hRhoLen i l.1
  let C : Fin 4 → KeccakState := fun l => keccakF1600 (keccakF1600 (A l))
  have hCPerm : ∀ l : Fin 4, C l = keccakPermuteN 2 (keccakAbsorb 21 0x1f#8 (shake128Seed rho i l.1)) :=
    fun l => by simp only [C, hAAbs l, keccakPermuteN]
  have hTSeed : ∀ l : Fin 4, Shake128SeedTerminates (shake128Seed rho i l.1) := fun l =>
    Shake128MatrixTerminates_seed_len32 hTerm hRhoLen hi l.2
  let maxExtra : Nat :=
    max (max (Classical.choose (hTSeed ⟨0, by decide⟩)) (Classical.choose (hTSeed ⟨1, by decide⟩)))
        (max (Classical.choose (hTSeed ⟨2, by decide⟩)) (Classical.choose (hTSeed ⟨3, by decide⟩)))
  have hMax : ∀ l : Fin 4,
      256 ≤ (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho i l.1) (maxExtra + 3))).length := by
    intro l
    have hSpec := Classical.choose_spec (hTSeed l)
    have hLe : Classical.choose (hTSeed l) ≤ maxExtra := by
      fin_cases l <;> dsimp only [maxExtra] <;> omega
    exact Nat.le_trans hSpec (parseRej12Candidates_shake128_mono (by omega))
  let PostP : List (BitVec 8) → Prop := fun st4 =>
    KyberDecSetupCache (ab 0) rho st4 ∧
    (∃ rowPolys : Fin 4 → Poly16,
      (∀ c : Fin 4, (st4.drop (4304 + 512 * c.1)).take 512 = poly16ToBytes (rowPolys c)) ∧
      (∀ c : Fin 4, PolyBounded16 3328 (rowPolys c) ∧
        PolyRepresents (rowPolys c) (((sampleMatrixWith sampleNtt 4 rho false).getD i #[]).getD c.1 zeroPoly))) ∧
    (∀ idx < 34800, (idx < 272 ∨ 304 ≤ idx) → (idx < 416 ∨ 2560 ≤ idx) →
      (idx < 4288 ∨ 6464 ≤ idx) → (idx < 26448 ∨ 26480 ≤ idx) → (idx < 28496 ∨ 32592 ≤ idx) →
      st4[idx]? = stack3[idx]?)
  refine arm64WpPromotedBlock_of_bufReaches_pair (P := PostP) ?_ (fun st4 ⟨hCa4, ⟨rp, hRpSl, hRpSpec⟩, hPr4⟩ => hCont st4 rp hCa4 hRpSl hRpSpec hPr4)
  refine step_b100_b128_buf (A0 := A 0) (A1 := A 1) (A2 := A 2) (A3 := A 3) hAlign hCache hA01 hA23 hK3In ?_
  intro st128 hCache128 hC01_128 hC23_128 hSq0 hSq1 hSq2 hSq3 hPres128
  have hSqAll : ∀ l : Fin 4, (st128.drop (30576 + 504 * l.1)).take 504 = shake128FirstBlocks (shake128Seed rho i l.1) 3 := by
    intro l
    have hEq := KyberSampleKeccak.shake128FirstBlocks_three_of_absorb (hAAbs l)
    fin_cases l
    · exact hSq0.trans hEq
    · exact hSq1.trans hEq
    · exact hSq2.trans hEq
    · exact hSq3.trans hEq
  have hHws128 : ∀ l : Fin 4, (st128.drop (4288 + 544 * l.1)).take 544 = packHalfwordsLE (List.replicate 272 0#16) := fun l => by
    rw [← hHwsInit l]
    exact slice_eq_of_getElem?_eq' fun k hk => hPres128 _ (by omega) (by omega) (by omega) (by omega)
  have hSamp128 : ∀ l : Fin 4, (st128.drop (26448 + 8 * l.1)).take 8 = leBytes64 (BitVec.ofNat 64 0) := fun l => by
    rw [← hSampInit l]
    exact slice_eq_of_getElem?_eq' fun k hk => hPres128 _ (by omega) (by omega) (by omega) (by omega)
  have hTailLen : (b128PTail (ab 0) (envCtx.symAddr 19) i (C 0) (C 1) (C 2) (C 3)).length = 24 := by simp [b128PTail, b128PTailT]
  have hTail2 : (b128PTail (ab 0) (envCtx.symAddr 19) i (C 0) (C 1) (C 2) (C 3)).getD 2 (.int .w64 0#64) = .int .w64 (ab 0 + 4288#64) := rfl
  have hTail9 : (b128PTail (ab 0) (envCtx.symAddr 19) i (C 0) (C 1) (C 2) (C 3)).getD 9 (.int .w64 0#64) = .int .w64 (ab 0 + 26448#64) := rfl
  have hTail11 : (b128PTail (ab 0) (envCtx.symAddr 19) i (C 0) (C 1) (C 2) (C 3)).getD 11 (.int .w64 0#64) = .int .w64 544#64 := rfl
  refine step_r1_lanes_from hTailLen hTail2 hTail9 hTail11 4 (by omega) (by omega)
    (squeezes := fun l => shake128FirstBlocks (shake128Seed rho i l.1) 3)
    (samp := fun _ => 0) (hws := fun _ => List.replicate 272 0#16) (stack := st128)
    hCache128.len hSqAll (fun _ => by omega) (fun _ => List.length_replicate) hHws128 hSamp128 ?_
  intro st166 hLen166 hGe166 _ hPres166
  let samp0 : Fin 4 → Nat := fun l => (rejChunksFoldPure (shake128FirstBlocks (shake128Seed rho i l.1) 3) 21 0 (List.replicate 272 0#16)).1
  let hws0 : Fin 4 → List (BitVec 16) := fun l => (rejChunksFoldPure (shake128FirstBlocks (shake128Seed rho i l.1) 3) 21 0 (List.replicate 272 0#16)).2
  have hInv0 : ∀ l : Fin 4, RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho i l.1) (0 + 3)))
      (min (samp0 l) 256) (hws0 l) := by
    intro l
    have hRaw0 : RejSlotRawInv [] 0 (List.replicate 272 0#16) := rejSlotClampedInv_init.1
    have hLen504 : (shake128FirstBlocks (shake128Seed rho i l.1) 3).length = 504 :=
      shake128FirstBlocks_length _ 3
    have hSt := (hRaw0.step_chunks (shake128FirstBlocks (shake128Seed rho i l.1) 3) 21 (by omega)).clamp
    have hMin : clampSampled (samp0 l) = min (samp0 l) 256 := by simp only [clampSampled, Nat.min_def]; split <;> split <;> omega
    have hTk : (shake128FirstBlocks (shake128Seed rho i l.1) 3).take (24 * 21) = shake128FirstBlocks (shake128Seed rho i l.1) 3 := by
      rw [show 24 * 21 = 504 from rfl, ← hLen504, List.take_length]
    rw [List.nil_append, hTk] at hSt
    rw [← hMin]
    exact hSt
  have hSamp0Le : ∀ l : Fin 4, samp0 l ≤ 271 := fun l => rejChunksFoldPure_sampled_le _ 21 0 _ (by omega)
  have hC01_166 : SpillsHold (C 0) (C 1) c01Spills st166 := by
    have hFit : ∀ p ∈ c01Spills, p.1 + 16 ≤ 4288 := by decide
    intro p hp; rw [← hC01_128 p hp]
    exact slice_eq_of_getElem?_eq' fun k hk => hPres166 _ (by have := hFit p hp; omega) (by have := hFit p hp; omega) (by have := hFit p hp; omega)
  have hC23_166 : SpillsHold (C 2) (C 3) c23Spills st166 := by
    have hFit : ∀ p ∈ c23Spills, p.1 + 16 ≤ 4288 := by decide
    intro p hp; rw [← hC23_128 p hp]
    exact slice_eq_of_getElem?_eq' fun k hk => hPres166 _ (by have := hFit p hp; omega) (by have := hFit p hp; omega) (by have := hFit p hp; omega)
  have hFinish229 : ∀ (extraEnd : Nat) (hwsEnd : Fin 4 → List (BitVec 16)) (st229 : List (BitVec 8)),
      st229.length = 34800 →
      (∀ l : Fin 4, RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho i l.1) (extraEnd + 3))) 256 (hwsEnd l)) →
      (∀ l : Fin 4, (st229.drop (4288 + 544 * l.1)).take 544 = packHalfwordsLE (hwsEnd l)) →
      (∀ idx < 34800, (idx < 272 ∨ 304 ≤ idx) → (idx < 416 ∨ 2560 ≤ idx) →
        (idx < 4288 ∨ 6464 ≤ idx) → (idx < 26448 ∨ 26480 ≤ idx) → (idx < 28496 ∨ 32592 ≤ idx) →
        st229[idx]? = stack3[idx]?) →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
        (fun out m' => ∃ stack', out = .jump 234 (b234Args (ab 0) (envCtx.symAddr 19) i) regs ∧
          m' = [.init (ab 0) .full stack', .init (envCtx.symAddr 19) .discarded keccakRcAtom.bytes] ∧ PostP stack')
        229 (b229Args (ab 0) (envCtx.symAddr 19) i) regs
        [.init (ab 0) .full st229, .init (envCtx.symAddr 19) .discarded keccakRcAtom.bytes] arm64BufRawSem := by
    intro extraEnd hwsEnd st229 hLen229 hInvEnd hHwsEnd hPres229
    have hCache229 : KyberDecSetupCache (ab 0) rho st229 :=
      setupCache_preserved hCache hLen229 fun idx hLt hIn => by
        rcases hIn with ⟨_, _⟩ | ⟨_, _⟩ <;> exact hPres229 idx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    refine step_b229_b234_buf hAlign hCache229 (fun l => (hInvEnd l).1.1) hHwsEnd ?_
    intro st234 hCache234 hComp234 hPres234
    refine BufReaches.done _ _ _ _ ⟨st234, rfl, rfl, hCache234, ?_, fun idx hIdx h1 h2 h3 h4 h5 => ?_⟩
    · refine ⟨fun c => bytesToPoly16 ((packHalfwordsLE (hwsEnd c)).take 512), fun c => ?_, fun c => ?_⟩
      · have hPoly := KyberSampleKeccak.sampleMatrixPoly_of_clamped256 hRhoLen hi c.2 (hInvEnd c)
        rw [hComp234 c]
        exact (poly16ToBytes_bytesToPoly16 hPoly.1).symm
      · have hPoly := KyberSampleKeccak.sampleMatrixPoly_of_clamped256 hRhoLen hi c.2 (hInvEnd c)
        exact hPoly.2.2
    · rw [hPres234 idx hIdx (by omega), hPres229 idx hIdx h1 h2 h3 h4 h5]
  refine step_b166_b172_buf hAlign hLen166 hSamp0Le (fun l => (hGe166 l (by omega)).2) hC01_166 hC23_166 ?_ ?_
  · intro stDone hLenDone hAll256 hPresDone
    refine hFinish229 0 hws0 stDone hLenDone (fun l => by simpa [hAll256 l] using hInv0 l) (fun l => ?_) ?_
    · rw [← (hGe166 l (by omega)).1]
      exact slice_eq_of_getElem?_eq' fun k hk => hPresDone _ (by omega) (by omega)
    · intro idx hIdx h1 h2 h3 h4 h5
      rw [hPresDone idx hIdx h4, hPres166 idx hIdx h3 h4, hPres128 idx hIdx h1 h2 (by omega)]
  · intro stRef hLenRef hExRef hSampRef hRef01 hRef23 hPresRef
    refine step_refill_loop_buf hAlign hMax maxExtra 0 (by omega)
      (C := C) (samp := fun l => min (samp0 l) 256) (hws := hws0) (stack := stRef)
      hLenRef hCPerm hRef01 hRef23 hInv0 hExRef (fun l => ?_) hSampRef ?_
    · rw [← (hGe166 l (by omega)).1]
      exact slice_eq_of_getElem?_eq' fun k hk => hPresRef _ (by omega) (by omega)
    · intro extraEnd hwsEnd st229 hLen229 hInvEnd hHwsEnd hPres229
      refine hFinish229 extraEnd hwsEnd st229 hLen229 hInvEnd hHwsEnd fun idx hIdx h1 h2 h3 h4 h5 => ?_
      rw [hPres229 idx hIdx h2 h3 h4 (by omega), hPresRef idx hIdx h4, hPres166 idx hIdx h3 h4, hPres128 idx hIdx h1 h2 (by omega)]

/-- Generic reflective checker for a block with 3 stack-to-stack `memcpy` calls (`b234`..`b237`). -/
private def evalLogTripleCall (bid c1 c2 c3 : Nat) (targs : List ExtVal)
    (ret1 ret2 ret3 : ExtVal) (c1Vars c2Vars c3Vars outVars : List VarId)
    (wrPred : List Nat → Bool) :
    Option (List ExtVal × List ExtVal × List ExtVal × List ExtVal × Bool) :=
  let ops := blkOpsAt bid
  let rd := mkLogRd []
  if MlKemV5SymEngine.extEnvAllExact targs && MlKemV5SymEngine.extValIsExact ret1 &&
     MlKemV5SymEngine.extValIsExact ret2 && MlKemV5SymEngine.extValIsExact ret3 then
    match stepLogOpsLoc rowSymMap b88AllocaMap rd (ops.take c1) targs.reverse [] with
    | some (s1, w1) =>
      let a1 := c1Vars.map (getSVal s1)
      if MlKemV5SymEngine.extEnvAllExact s1 && MlKemV5SymEngine.extEnvAllExact a1 then
        match stepLogOpsLoc rowSymMap b88AllocaMap rd ((ops.drop (c1 + 1)).take (c2 - (c1 + 1))) (ret1 :: s1) [] with
        | some (s2, w2) =>
          let a2 := c2Vars.map (getSVal s2)
          if MlKemV5SymEngine.extEnvAllExact s2 && MlKemV5SymEngine.extEnvAllExact a2 then
            match stepLogOpsLoc rowSymMap b88AllocaMap rd ((ops.drop (c2 + 1)).take (c3 - (c2 + 1))) (ret2 :: s2) [] with
            | some (s3, w3) =>
              let a3 := c3Vars.map (getSVal s3)
              if MlKemV5SymEngine.extEnvAllExact s3 && MlKemV5SymEngine.extEnvAllExact a3 then
                match stepLogOpsLoc rowSymMap b88AllocaMap rd (ops.drop (c3 + 1)) (ret3 :: s3) [] with
                | some (s4, w4) =>
                  let oArgs := outVars.map (getSVal s4)
                  if MlKemV5SymEngine.extEnvAllExact oArgs then
                    some (a1, a2, a3, oArgs, wrPred (wlogWritten8 w1 ++ wlogWritten8 w2 ++ wlogWritten8 w3 ++ wlogWritten8 w4))
                  else none
                | none => none
              else none
            | none => none
          else none
        | none => none
      else none
    | none => none
  else none

private def checkBlkTripleCall (bid c1 c2 c3 : Nat) (call1 call2 call3 : Op) (term : Term) : Bool :=
  match mlkemV5KyberDec_l1.blocks[bid]? with
  | some blk =>
    c1 < c2 && c2 < c3 && c3 < blk.ops.length &&
    (blk.ops[c1]? == some call1) && (blk.ops[c2]? == some call2) && (blk.ops[c3]? == some call3) &&
    (blk.term == term)
  | none => false

private theorem blk_tripleCall_of_check {bid c1 c2 c3 : Nat} {call1 call2 call3 : Op} {term : Term}
    (h : checkBlkTripleCall bid c1 c2 c3 call1 call2 call3 term = true) :
    ∃ blk, mlkemV5KyberDec_l1.blocks[bid]? = some blk ∧
      blk.ops = blk.ops.take c1 ++ [call1] ++ (blk.ops.drop (c1 + 1)).take (c2 - (c1 + 1)) ++ [call2] ++
        (blk.ops.drop (c2 + 1)).take (c3 - (c2 + 1)) ++ [call3] ++ blk.ops.drop (c3 + 1) ∧
      blk.term = term := by
  unfold checkBlkTripleCall at h
  cases hB : mlkemV5KyberDec_l1.blocks[bid]? with
  | none => simp [hB] at h
  | some blk =>
    simp only [hB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨h12, h23⟩, h3L⟩, hC1⟩, hC2⟩, hC3⟩, hTerm⟩
    refine ⟨blk, rfl, ?_, hTerm⟩
    have hAt : ∀ k (hk : k < blk.ops.length) op, blk.ops[k]? = some op → blk.ops[k] = op := fun k hk op h => by
      rw [List.getElem?_eq_getElem hk, Option.some.injEq] at h; exact h
    have hE1 : blk.ops = blk.ops.take c1 ++ [call1] ++ blk.ops.drop (c1 + 1) := by
      have := List.take_append_drop c1 blk.ops
      rw [List.drop_eq_getElem_cons (by omega), hAt c1 (by omega) call1 hC1] at this
      simpa [List.append_assoc] using this.symm
    have hE2 : blk.ops.drop (c1 + 1) = (blk.ops.drop (c1 + 1)).take (c2 - (c1 + 1)) ++ [call2] ++ blk.ops.drop (c2 + 1) := by
      have hD2 : blk.ops.drop c2 = call2 :: blk.ops.drop (c2 + 1) := by
        rw [List.drop_eq_getElem_cons (by omega), hAt c2 (by omega) call2 hC2]
      have hT := List.take_append_drop (c2 - (c1 + 1)) (blk.ops.drop (c1 + 1))
      rw [List.drop_drop, show c1 + 1 + (c2 - (c1 + 1)) = c2 by omega, hD2] at hT
      simpa [List.append_assoc] using hT.symm
    have hE3 : blk.ops.drop (c2 + 1) = (blk.ops.drop (c2 + 1)).take (c3 - (c2 + 1)) ++ [call3] ++ blk.ops.drop (c3 + 1) := by
      have hD3 : blk.ops.drop c3 = call3 :: blk.ops.drop (c3 + 1) := by
        rw [List.drop_eq_getElem_cons (by omega), hAt c3 (by omega) call3 hC3]
      have hT := List.take_append_drop (c3 - (c2 + 1)) (blk.ops.drop (c2 + 1))
      rw [List.drop_drop, show c2 + 1 + (c3 - (c2 + 1)) = c3 by omega, hD3] at hT
      simpa [List.append_assoc] using hT.symm
    conv_lhs => rw [hE1, hE2, hE3]
    simp [List.append_assoc]

private theorem step_tripleMemcpy_ops
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {bid c1 c2 c3 src1 dst3 : Nat} {c1Vars c2Vars c3Vars outVars : List VarId}
    {targs outT : List ExtVal} {stack : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    {term : Term} {nextBlk : BlockId} {nextVars : List VarId}
    (hCalls : KyberDecSampleCallsOk envCtx)
    (hAlign : (ab 0).toNat % 16 = 0) (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hLen : stack.length = 34800)
    (hSrc1Fit : src1 + 512 ≤ 34800) (hSrc1Disj : src1 + 512 ≤ 6352)
    (hDst3Fit : dst3 + 512 ≤ 34800) (hDst3Range : 14560 ≤ dst3 ∧ dst3 + 512 ≤ 22752)
    (hBlkChk : checkBlkTripleCall bid c1 c2 c3 (.call 2 1 c1Vars) (.call 2 1 c2Vars) (.call 2 1 c3Vars) term = true)
    (hSum : evalLogTripleCall bid c1 c2 c3 targs (.ptr 0 30584) (.ptr 0 28496) (.ptr 0 dst3)
        c1Vars c2Vars c3Vars outVars (fun w => w.all (fun o => o == 6352)) =
      some ([.ptr 0 30584, .ptr 0 src1, .val (.int .w64 512#64)],
            [.ptr 0 28496, .ptr 0 30576, .val (.int .w64 520#64)],
            [.ptr 0 dst3, .ptr 0 28504, .val (.int .w64 512#64)],
            outT, true))
    (hTermCase : (∃ condV tb tArgs, term = .condBr condV tb tArgs nextBlk nextVars ∧ outVars = condV :: nextVars ∧
                    ∃ outRest, outT = .val (.bool false) :: outRest) ∨
                 (term = .br nextBlk nextVars ∧ outVars = nextVars))
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 34800 →
      (stack'.drop dst3).take 512 = (stack.drop src1).take 512 →
      (∀ idx < 34800, (idx < 6352 ∨ 6360 ≤ idx) → (idx < dst3 ∨ dst3 + 512 ≤ idx) →
        (idx < 28496 ∨ 29016 ≤ idx) → (idx < 30584 ∨ 31096 ≤ idx) → stack'[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
          post tailPost nextBlk
          ((match term with | .condBr _ _ _ _ _ => outT.tail | _ => outT).map
            (ExtVal.eval (fun | 0 => ab 0 | 1 => envCtx.symAddr 19 | _ => 0#64)))
          regs) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
        post tailPost bid
        (targs.map (ExtVal.eval (fun | 0 => ab 0 | 1 => envCtx.symAddr 19 | _ => 0#64)))
        regs := by
  let bases : Nat → BitVec 64 := fun | 0 => ab 0 | 1 => envCtx.symAddr 19 | _ => 0#64
  have hSym := rowSymMap_sound (ab 0) envCtx.symAddr
  have hAlloca := b88AllocaMap_sound bases ab rfl
  obtain ⟨blk, hBlk, hOpsSplit, hTerm⟩ := blk_tripleCall_of_check hBlkChk
  have hOpsEq : blk.ops = blkOpsAt bid := by simp [blkOpsAt, hBlk]
  unfold evalLogTripleCall at hSum; dsimp only at hSum; rw [← hOpsEq] at hSum
  split at hSum; swap; cases hSum
  rename_i hEx0R; simp only [Bool.and_eq_true] at hEx0R
  cases hS1 : stepLogOpsLoc rowSymMap b88AllocaMap (mkLogRd []) (blk.ops.take c1) targs.reverse [] with
  | none => rw [hS1] at hSum; cases hSum
  | some r1 =>
    rcases r1 with ⟨s1, w1⟩; rw [hS1] at hSum; dsimp only at hSum
    split at hSum; swap; cases hSum
    rename_i hEx1; simp only [Bool.and_eq_true] at hEx1
    cases hS2 : stepLogOpsLoc rowSymMap b88AllocaMap (mkLogRd []) ((blk.ops.drop (c1 + 1)).take (c2 - (c1 + 1))) (.ptr 0 30584 :: s1) [] with
    | none => rw [hS2] at hSum; cases hSum
    | some r2 =>
      rcases r2 with ⟨s2, w2⟩; rw [hS2] at hSum; dsimp only at hSum
      split at hSum; swap; cases hSum
      rename_i hEx2; simp only [Bool.and_eq_true] at hEx2
      cases hS3 : stepLogOpsLoc rowSymMap b88AllocaMap (mkLogRd []) ((blk.ops.drop (c2 + 1)).take (c3 - (c2 + 1))) (.ptr 0 28496 :: s2) [] with
      | none => rw [hS3] at hSum; cases hSum
      | some r3 =>
        rcases r3 with ⟨s3, w3⟩; rw [hS3] at hSum; dsimp only at hSum
        split at hSum; swap; cases hSum
        rename_i hEx3; simp only [Bool.and_eq_true] at hEx3
        cases hS4 : stepLogOpsLoc rowSymMap b88AllocaMap (mkLogRd []) (blk.ops.drop (c3 + 1)) (.ptr 0 dst3 :: s3) [] with
        | none => rw [hS4] at hSum; cases hSum
        | some r4 =>
          rcases r4 with ⟨s4, w4⟩; rw [hS4] at hSum; dsimp only at hSum
          split at hSum; swap; cases hSum
          rename_i hEx4
          simp only [Option.some.injEq, Prod.mk.injEq] at hSum
          rcases hSum with ⟨hA1, hA2, hA3, hOutV, hWrAll⟩
          simp only [List.all_eq_true, List.mem_append, beq_iff_eq] at hWrAll
          have hStepSlice : ∀ {α : Type} {Q : α → SepProp} {tailP : List Val → SepProp} {opsS : List Op} {rest : List PromotedOp}
              {sA sB : List ExtVal} {wB : List MlKemV5SymEngine.WriteEntry} {stA : List (BitVec 8)}
              {k : List Val → RegEnv → FuncM α},
              stA.length = 34800 → MlKemV5SymEngine.extEnvAllExact sA = true →
              stepLogOpsLoc rowSymMap b88AllocaMap (mkLogRd []) opsS sA [] = some (sB, wB) →
              (∀ o ∈ wlogWritten8 wB, o = 6352) →
              (∀ stB, stB.length = 34800 → (∀ idx < 34800, (idx < 6352 ∨ 6360 ≤ idx) → stB[idx]? = stA[idx]?) →
                (ptsTo (ab 0) .full stB ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit Q tailP
                  (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (sB.map (ExtVal.eval bases)) regs k)) →
              (ptsTo (ab 0) .full stA ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit Q tailP
                (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (opsS.map .orig ++ rest) (sA.map (ExtVal.eval bases)) regs k) := by
            intro α Q tailP opsS rest sA sB wB stA k hStLen hEA hSt hW hNext
            exact arm64WpFuncM_of_stepLogOpsLoc_nil (bases := bases) (stack0 := stA) hAlign hStLen hSym hAlloca
              (mkLogRd_sound (fun _ h => by cases h) (fun _ h => by cases h)) (fun _ _ _ _ h => by cases h)
              hEA hSt fun stB _ hBLen _ hBPres =>
                hNext stB hBLen fun idx hIdx hOut => hBPres idx hIdx fun o ho => by have := hW o ho; omega
          have hCallEq : ∀ {sX : List ExtVal} {vs : List VarId} {d s n : Nat},
              vs.map (getSVal sX) = [.ptr 0 d, .ptr 0 s, .val (.int .w64 (BitVec.ofNat 64 n))] →
              MlKemV5SymEngine.extEnvAllExact (vs.map (getSVal sX)) = true →
              envGetList (sX.map (ExtVal.eval bases)) vs =
                [.int .w64 (ab 0 + BitVec.ofNat 64 d), .int .w64 (ab 0 + BitVec.ofNat 64 s), .int .w64 (BitVec.ofNat 64 n)] := by
            intro sX vs d s n hM hX; rw [envGetList_getSVal_eq bases sX vs hX, hM]
            simp only [List.map_cons, List.map_nil, ExtVal.eval_ptr]; rfl
          refine arm64WpPromotedBlock_step_blk hBlk ?_
          rw [hOpsSplit, hTerm, ← List.map_reverse]
          simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append, List.nil_append]
          refine hStepSlice hLen (extEnvAllExact_reverse hEx0R.1.1.1) hS1
            (fun o ho => hWrAll o (Or.inl (Or.inl (Or.inl ho)))) fun st1 hLen1 hPres1 => ?_
          refine arm64WpFuncM_call_memcpy_stack (dstOff := 30584) (srcOff := src1) (n := 512)
            hCalls.memcpy_full_ok hAb hLen1 (by omega) hSrc1Fit (by omega) (hCallEq hA1 hEx1.2) ?_
          let st1' := updateBytes st1 30584 ((st1.drop src1).take 512)
          have hLen1' : st1'.length = 34800 := (updateBytes_length' st1 _ 30584 (by simp [hLen1]; omega)).trans hLen1
          change (ptsTo (ab 0) .full st1' ∗ F) ⊢ arm64WpFuncM _ _ _ _ _ (evalPromotedOps _ _ _ _ ((ExtVal.ptr 0 30584 :: s1).map (ExtVal.eval bases)) _ _)
          refine hStepSlice hLen1' (by simp [MlKemV5SymEngine.extEnvAllExact, hEx0R.1.1.2, hEx1.1]) hS2
            (fun o ho => hWrAll o (Or.inl (Or.inl (Or.inr ho)))) fun st2 hLen2 hPres2 => ?_
          refine arm64WpFuncM_call_memcpy_stack (dstOff := 28496) (srcOff := 30576) (n := 520)
            hCalls.memcpy_full_ok hAb hLen2 (by omega) (by omega) (by omega) (hCallEq hA2 hEx2.2) ?_
          let st2' := updateBytes st2 28496 ((st2.drop 30576).take 520)
          have hLen2' : st2'.length = 34800 := (updateBytes_length' st2 _ 28496 (by simp [hLen2])).trans hLen2
          change (ptsTo (ab 0) .full st2' ∗ F) ⊢ arm64WpFuncM _ _ _ _ _ (evalPromotedOps _ _ _ _ ((ExtVal.ptr 0 28496 :: s2).map (ExtVal.eval bases)) _ _)
          refine hStepSlice hLen2' (by simp [MlKemV5SymEngine.extEnvAllExact, hEx0R.1.2, hEx2.1]) hS3
            (fun o ho => hWrAll o (Or.inl (Or.inr ho))) fun st3 hLen3 hPres3 => ?_
          refine arm64WpFuncM_call_memcpy_stack (dstOff := dst3) (srcOff := 28504) (n := 512)
            hCalls.memcpy_full_ok hAb hLen3 hDst3Fit (by omega) (by omega) (hCallEq hA3 hEx3.2) ?_
          let st3' := updateBytes st3 dst3 ((st3.drop 28504).take 512)
          have hLen3' : st3'.length = 34800 := (updateBytes_length' st3 _ dst3 (by simp [hLen3]; omega)).trans hLen3
          rw [show (blk.ops.drop (c3 + 1)).map PromotedOp.orig = (blk.ops.drop (c3 + 1)).map PromotedOp.orig ++ [] by simp]
          have hP3 : Val.int .w64 (ab 0 + BitVec.ofNat 64 dst3) :: s3.map (ExtVal.eval bases) =
              (ExtVal.ptr 0 dst3 :: s3).map (ExtVal.eval bases) := by
            simp only [List.map_cons, ExtVal.eval_ptr]; rfl
          rw [hP3]
          refine hStepSlice hLen3' (by simp [MlKemV5SymEngine.extEnvAllExact, hEx0R.2, hEx3.1]) hS4
            (fun o ho => hWrAll o (Or.inr ho)) fun st4 hLen4 hPres4 => ?_
          have hBounce : (st4.drop dst3).take 512 = (stack.drop src1).take 512 := by
            have hEq43 : (st4.drop dst3).take 512 = (st3'.drop dst3).take 512 := slice_eq_of_getElem?_eq' fun k hk => hPres4 _ (by omega) (by omega)
            have hEq3' : (st3'.drop dst3).take 512 = (st3.drop 28504).take 512 := by
              have hL : ((st3.drop 28504).take 512).length = 512 := by simp [hLen3]
              simpa [st3', hL] using updateBytes_slice_eq st3 ((st3.drop 28504).take 512) dst3 (by rw [hL, hLen3]; omega)
            have hEq32 : (st3.drop 28504).take 512 = (st2'.drop 28504).take 512 := slice_eq_of_getElem?_eq' fun k hk => hPres3 _ (by omega) (by omega)
            have hEq2' : (st2'.drop 28504).take 512 = (st2.drop 30584).take 512 := by
              have hL : ((st2.drop 30576).take 520).length = 520 := by simp [hLen2]
              have hSl2 := updateBytes_slice_eq st2 ((st2.drop 30576).take 520) 28496 (by rw [hL, hLen2]; omega)
              rw [hL] at hSl2
              apply List.ext_getElem?; intro k; by_cases hk : k < 512
              · rw [List.getElem?_take_of_lt hk, List.getElem?_take_of_lt hk, List.getElem?_drop, List.getElem?_drop]
                have hAt := congrArg (fun xs => xs[8 + k]?) hSl2
                simp only [List.getElem?_take_of_lt (show 8 + k < 520 by omega), List.getElem?_drop] at hAt
                rw [show 28504 + k = 28496 + (8 + k) by omega, hAt, show 30576 + (8 + k) = 30584 + k by omega]
              · simp [hk]
            have hEq21 : (st2.drop 30584).take 512 = (st1'.drop 30584).take 512 := slice_eq_of_getElem?_eq' fun k hk => hPres2 _ (by omega) (by omega)
            have hEq1' : (st1'.drop 30584).take 512 = (st1.drop src1).take 512 := by
              have hL : ((st1.drop src1).take 512).length = 512 := by simp [hLen1]; omega
              simpa [st1', hL] using updateBytes_slice_eq st1 ((st1.drop src1).take 512) 30584 (by rw [hL, hLen1]; omega)
            have hEq10 : (st1.drop src1).take 512 = (stack.drop src1).take 512 := slice_eq_of_getElem?_eq' fun k hk => hPres1 _ (by omega) (by omega)
            rw [hEq43, hEq3', hEq32, hEq2', hEq21, hEq1', hEq10]
          have hPresAll : ∀ idx < 34800, (idx < 6352 ∨ 6360 ≤ idx) → (idx < dst3 ∨ dst3 + 512 ≤ idx) →
              (idx < 28496 ∨ 29016 ≤ idx) → (idx < 30584 ∨ 31096 ≤ idx) → st4[idx]? = stack[idx]? := by
            intro idx hIdx h63 hDst h28 h30
            rw [hPres4 idx hIdx h63,
                updateBytes_getElem?_outside st3 _ dst3 idx (by simp [hLen3]; omega) (by simp [hLen3]; omega),
                hPres3 idx hIdx h63,
                updateBytes_getElem?_outside st2 _ 28496 idx (by simp [hLen2]) (by simp [hLen2]; omega),
                hPres2 idx hIdx h63,
                updateBytes_getElem?_outside st1 _ 30584 idx (by simp [hLen1]; omega) (by simp [hLen1]; omega),
                hPres1 idx hIdx h63]
          have hOutEq := envGetList_getSVal_eq bases s4 outVars hEx4
          rw [hOutV] at hOutEq
          rcases hTermCase with ⟨condV, tb, tArgs, rfl, hOV, outRest, rfl⟩ | ⟨rfl, hOV⟩
          · rw [hOV] at hOutEq; simp only [envGetList, List.map_cons, List.cons.injEq] at hOutEq
            simp only [evalPromotedOps, evalPromotedTerm, hOutEq.1, ExtVal.eval, Val.asBool,
              Bool.false_eq_true, ↓reduceIte, arm64WpFuncM_ret]
            rw [show envGetList (s4.map (ExtVal.eval bases)) nextVars = outRest.map (ExtVal.eval bases) from hOutEq.2]
            exact hCont st4 hLen4 hBounce hPresAll
          · simp only [evalPromotedOps, evalPromotedTerm, arm64WpFuncM_ret]
            rw [hOV] at hOutEq; rw [hOutEq]
            exact hCont st4 hLen4 hBounce hPresAll

private def b235ArgsT (vi : BitVec 64) (rowOff : Nat) : List TVal :=
  [ .ptr 1 0, .ptr 0 28760, .ptr 0 4288, .val (.int .w64 1#64), .val (.int .w64 0#64),
    .ptr 0 34864, .ptr 0 rowOff, .ptr 0 26448, .val (.int .w64 4#64), .val (.int .w64 544#64),
    .val (.int .w64 (vi + 1#64)) ]

private def b236ArgsT (vi : BitVec 64) (rowOff : Nat) : List TVal :=
  [ .ptr 1 0, .ptr 0 28760, .ptr 0 4288, .val (.int .w64 2#64), .val (.int .w64 0#64),
    .ptr 0 34864, .ptr 0 rowOff, .ptr 0 26448, .val (.int .w64 4#64), .val (.int .w64 544#64),
    .val (.int .w64 (vi + 1#64)) ]

private def b237ArgsT (vi : BitVec 64) (rowOff : Nat) : List TVal :=
  [ .ptr 1 0, .ptr 0 28760, .ptr 0 4288, .ptr 0 34864, .ptr 0 rowOff, .ptr 0 26448,
    .val (.int .w64 544#64), .val (.int .w64 (vi + 1#64)) ]

private def b89ArgsT (viNext : BitVec 64) : List TVal :=
  [ .val (.int .w64 viNext), .ptr 1 0, .ptr 0 28760, .ptr 0 4288,
    .ptr 0 34864, .ptr 0 26448, .val (.int .w64 544#64) ]

private def b89Args (ab0 rcPtr : BitVec 64) (iNext : Nat) : List Val :=
  (b89ArgsT (BitVec.ofNat 64 iNext)).map (ExtVal.eval (fun | 0 => ab0 | 1 => rcPtr | _ => 0#64))

private theorem b234_check (i : Fin 4) :
    evalLogTripleCall 234 22 31 41 (b234ArgsT (BitVec.ofNat 64 i.1))
      (.ptr 0 30584) (.ptr 0 28496) (.ptr 0 (14560 + 2048 * i.1))
      [0, 5, 17] [2, 0, 4] [6, 0, 4] [2, 58, 57, 56, 41, 55, 54, 38, 52, 51, 50, 47]
      (fun w => w.all (fun o => o == 6352)) =
    some ([.ptr 0 30584, .ptr 0 4304, .val (.int .w64 512#64)],
          [.ptr 0 28496, .ptr 0 30576, .val (.int .w64 520#64)],
          [.ptr 0 (14560 + 2048 * i.1), .ptr 0 28504, .val (.int .w64 512#64)],
          .val (.bool false) :: b235ArgsT (BitVec.ofNat 64 i.1) (14560 + 2048 * i.1), true) := by
  fin_cases i <;> rfl

private theorem b235_check (i : Fin 4) :
    evalLogTripleCall 235 14 23 33 (b235ArgsT (BitVec.ofNat 64 i.1) (14560 + 2048 * i.1))
      (.ptr 0 30584) (.ptr 0 28496) (.ptr 0 (14560 + 2048 * i.1 + 512))
      [0, 7, 10] [2, 0, 4] [6, 0, 4] [2, 52, 51, 50, 32, 48, 47, 46, 45, 44, 43, 42]
      (fun w => w.all (fun o => o == 6352)) =
    some ([.ptr 0 30584, .ptr 0 4816, .val (.int .w64 512#64)],
          [.ptr 0 28496, .ptr 0 30576, .val (.int .w64 520#64)],
          [.ptr 0 (14560 + 2048 * i.1 + 512), .ptr 0 28504, .val (.int .w64 512#64)],
          .val (.bool false) :: b236ArgsT (BitVec.ofNat 64 i.1) (14560 + 2048 * i.1), true) := by
  fin_cases i <;> rfl

private theorem b236_check (i : Fin 4) :
    evalLogTripleCall 236 18 27 37 (b236ArgsT (BitVec.ofNat 64 i.1) (14560 + 2048 * i.1))
      (.ptr 0 30584) (.ptr 0 28496) (.ptr 0 (14560 + 2048 * i.1 + 1024))
      [0, 10, 13] [2, 0, 4] [6, 0, 4] [2, 55, 54, 53, 50, 49, 48, 46, 45]
      (fun w => w.all (fun o => o == 6352)) =
    some ([.ptr 0 30584, .ptr 0 5328, .val (.int .w64 512#64)],
          [.ptr 0 28496, .ptr 0 30576, .val (.int .w64 520#64)],
          [.ptr 0 (14560 + 2048 * i.1 + 1024), .ptr 0 28504, .val (.int .w64 512#64)],
          .val (.bool false) :: b237ArgsT (BitVec.ofNat 64 i.1) (14560 + 2048 * i.1), true) := by
  fin_cases i <;> rfl

private theorem b237_check (i : Fin 4) :
    evalLogTripleCall 237 9 18 28 (b237ArgsT (BitVec.ofNat 64 i.1) (14560 + 2048 * i.1))
      (.ptr 0 30584) (.ptr 0 28496) (.ptr 0 (14560 + 2048 * i.1 + 1536))
      [0, 6, 4] [2, 0, 4] [6, 0, 4] [0, 38, 37, 36, 35, 33, 32]
      (fun w => w.all (fun o => o == 6352)) =
    some ([.ptr 0 30584, .ptr 0 5840, .val (.int .w64 512#64)],
          [.ptr 0 28496, .ptr 0 30576, .val (.int .w64 520#64)],
          [.ptr 0 (14560 + 2048 * i.1 + 1536), .ptr 0 28504, .val (.int .w64 512#64)],
          b89ArgsT (BitVec.ofNat 64 i.1 + 1#64), true) := by
  fin_cases i <;> rfl

/-- Step `b234..b237 → b89`: copies all 4 polynomials of row `i` from `4304 + 512*c` into `14560 + 2048*i + 512*c`. -/
private theorem step_b234_b89
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {rho stack : List (BitVec 8)} {rowPolys : Fin 4 → Poly16} {i : Fin 4} {regs : RegEnv} {F : SepProp}
    (hCalls : KyberDecSampleCallsOk envCtx)
    (hAlign : (ab 0).toNat % 16 = 0)
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hCache : KyberDecSetupCache (ab 0) rho stack)
    (hRowSl : ∀ c : Fin 4, (stack.drop (4304 + 512 * c.1)).take 512 = poly16ToBytes (rowPolys c))
    (hCont : ∀ stack' : List (BitVec 8),
      KyberDecSetupCache (ab 0) rho stack' →
      (∀ c : Fin 4, (stack'.drop (14560 + 2048 * i.1 + 512 * c.1)).take 512 = poly16ToBytes (rowPolys c)) →
      (∀ idx < 34800, (idx < 6352 ∨ 6360 ≤ idx) →
        (idx < 14560 + 2048 * i.1 ∨ 14560 + 2048 * i.1 + 2048 ≤ idx) →
        (idx < 28496 ∨ 29016 ≤ idx) → (idx < 30584 ∨ 31096 ≤ idx) → stack'[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
          post tailPost 89 (b89Args (ab 0) (envCtx.symAddr 19) (i.1 + 1)) regs) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
        post tailPost 234 (b234Args (ab 0) (envCtx.symAddr 19) i.1) regs := by
  have hi4 := i.2
  refine step_tripleMemcpy_ops (nextBlk := 235) hCalls hAlign hAb hCache.len (by omega) (by omega) (by omega) (by omega)
    (by decide) (b234_check i) (Or.inl ⟨2, 89, [6, 58, 57, 56, 54, 52, 50], rfl, rfl, _, rfl⟩) ?_
  intro st1 hLen1 hC0 hPr1
  refine step_tripleMemcpy_ops (nextBlk := 236) hCalls hAlign hAb hLen1 (by omega) (by omega) (by omega) (by omega)
    (by decide) (b235_check i) (Or.inl ⟨2, 89, [6, 52, 51, 50, 47, 45, 43], rfl, rfl, _, rfl⟩) ?_
  intro st2 hLen2 hC1 hPr2
  refine step_tripleMemcpy_ops (nextBlk := 237) hCalls hAlign hAb hLen2 (by omega) (by omega) (by omega) (by omega)
    (by decide) (b236_check i) (Or.inl ⟨2, 89, [6, 55, 54, 53, 50, 48, 46], rfl, rfl, _, rfl⟩) ?_
  intro st3 hLen3 hC2 hPr3
  refine step_tripleMemcpy_ops (nextBlk := 89) hCalls hAlign hAb hLen3 (by omega) (by omega) (by omega) (by omega)
    (by decide) (b237_check i) (Or.inr ⟨rfl, rfl⟩) ?_
  intro st4 hLen4 hC3 hPr4
  have hArgs89 : (b89ArgsT (BitVec.ofNat 64 i.1 + 1#64)).map
      (ExtVal.eval (fun | 0 => ab 0 | 1 => envCtx.symAddr 19 | _ => 0#64)) =
      b89Args (ab 0) (envCtx.symAddr 19) (i.1 + 1) := by
    simp only [b89Args, BitVec.ofNat_add]
  rw [hArgs89]
  have hPresAll : ∀ idx < 34800, (idx < 6352 ∨ 6360 ≤ idx) →
      (idx < 14560 + 2048 * i.1 ∨ 14560 + 2048 * i.1 + 2048 ≤ idx) →
      (idx < 28496 ∨ 29016 ≤ idx) → (idx < 30584 ∨ 31096 ≤ idx) → st4[idx]? = stack[idx]? := by
    intro idx hIdx h63 hRow h28 h30
    rw [hPr4 idx hIdx h63 (by omega) h28 h30, hPr3 idx hIdx h63 (by omega) h28 h30,
        hPr2 idx hIdx h63 (by omega) h28 h30, hPr1 idx hIdx h63 (by omega) h28 h30]
  refine hCont st4
    (setupCache_preserved hCache hLen4 fun idx hLt _ => hPresAll idx (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun c => ?_) hPresAll
  fin_cases c
  · have hEq : (st4.drop (14560 + 2048 * i.1)).take 512 = (st1.drop (14560 + 2048 * i.1)).take 512 :=
      slice_eq_of_getElem?_eq' fun k hk => by
        rw [hPr4 _ (by omega) (by omega) (by omega) (by omega) (by omega),
            hPr3 _ (by omega) (by omega) (by omega) (by omega) (by omega),
            hPr2 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact (by simpa using hEq : (st4.drop (14560 + 2048 * i.1 + 512 * 0)).take 512 = _).trans
      (hC0.trans (by simpa using hRowSl ⟨0, by decide⟩))
  · have hEq : (st4.drop (14560 + 2048 * i.1 + 512)).take 512 = (st2.drop (14560 + 2048 * i.1 + 512)).take 512 :=
      slice_eq_of_getElem?_eq' fun k hk => by
        rw [hPr4 _ (by omega) (by omega) (by omega) (by omega) (by omega),
            hPr3 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
    have hSrc : (st1.drop 4816).take 512 = (stack.drop 4816).take 512 :=
      slice_eq_of_getElem?_eq' fun k hk => hPr1 _ (by omega) (by omega) (by omega) (by omega) (by omega)
    exact (by simpa using hEq : (st4.drop (14560 + 2048 * i.1 + 512 * 1)).take 512 = _).trans
      (hC1.trans (hSrc.trans (by simpa using hRowSl ⟨1, by decide⟩)))
  · have hEq : (st4.drop (14560 + 2048 * i.1 + 1024)).take 512 = (st3.drop (14560 + 2048 * i.1 + 1024)).take 512 :=
      slice_eq_of_getElem?_eq' fun k hk => hPr4 _ (by omega) (by omega) (by omega) (by omega) (by omega)
    have hSrc : (st2.drop 5328).take 512 = (stack.drop 5328).take 512 :=
      slice_eq_of_getElem?_eq' fun k hk => by
        rw [hPr2 _ (by omega) (by omega) (by omega) (by omega) (by omega),
            hPr1 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact (by simpa using hEq : (st4.drop (14560 + 2048 * i.1 + 512 * 2)).take 512 = _).trans
      (hC2.trans (hSrc.trans (by simpa using hRowSl ⟨2, by decide⟩)))
  · have hSrc : (st3.drop 5840).take 512 = (stack.drop 5840).take 512 :=
      slice_eq_of_getElem?_eq' fun k hk => by
        rw [hPr3 _ (by omega) (by omega) (by omega) (by omega) (by omega),
            hPr2 _ (by omega) (by omega) (by omega) (by omega) (by omega),
            hPr1 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact (by simpa using hC3 : (st4.drop (14560 + 2048 * i.1 + 512 * 3)).take 512 = _).trans
      (hSrc.trans (by simpa using hRowSl ⟨3, by decide⟩))

private theorem b89_check (i : Fin 4) :
    evalLogCondBr rowSymMap b88AllocaMap 89 (b89ArgsT (BitVec.ofNat 64 (i.1 + 1)))
      (mkLogRd [] [(248, .ptr 0 28507)]) [] [] (fun w => w.isEmpty) =
    some (.val (.bool (decide (i.1 + 1 = 4))),
          238, [.ptr 0 28496, .ptr 0 34864],
          90, [.val (.int .w64 (BitVec.ofNat 64 (i.1 + 1))), .ptr 1 0, .ptr 0 28760, .ptr 0 4288,
               .ptr 0 28507, .ptr 0 28496, .ptr 0 34864, .ptr 0 26448, .val (.int .w64 256#64), .val (.int .w64 544#64)],
          [], [], true) := by
  fin_cases i <;> rfl_kernel

/-- Step outer row-loop header `b89`: branches to `b238` when `i + 1 = 4`, else to `b90` with `i + 1`. -/
private theorem step_b89
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {rho stack : List (BitVec 8)} {i : Fin 4} {regs : RegEnv} {F : SepProp}
    (hAlign : (ab 0).toNat % 16 = 0)
    (hCache : KyberDecSetupCache (ab 0) rho stack)
    (hDone : i.1 + 1 = 4 →
      (ptsTo (ab 0) .full stack ∗ kyberDecSampleRoSep envCtx ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
          post tailPost 238 (kyberDecB238Args (ab 0)) regs)
    (hNext : i.1 + 1 < 4 →
      (ptsTo (ab 0) .full stack ∗ kyberDecSampleRoSep envCtx ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
          post tailPost 90 (kyberDecB90Args (envCtx.symAddr 19) (ab 0) (i.1 + 1)) regs) :
    (ptsTo (ab 0) .full stack ∗ kyberDecSampleRoSep envCtx ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
        post tailPost 89 (b89Args (ab 0) (envCtx.symAddr 19) (i.1 + 1)) regs := by
  let bases : Nat → BitVec 64 := fun | 0 => ab 0 | 1 => envCtx.symAddr 19 | _ => 0#64
  have hRd : ∀ w off ev, mkLogRd [] [(248, .ptr 0 28507)] 0 w off = some ev →
      off + w.bytes ≤ 34800 ∧ Val.decodeLE w ((stack.drop off).take w.bytes) = ev.eval bases := by
    refine mkLogRd_sound (fun _ h => by cases h) fun p hp => ?_
    simp only [List.mem_singleton] at hp; subst hp
    exact ⟨by omega, ab 0 + 28507#64, rfl, hCache.slot248⟩
  by_cases hEq4 : i.1 + 1 = 4
  · refine arm64WpPromotedBlock_of_bufReaches_pair (bEnd := 238) (vsEnd := kyberDecB238Args (ab 0))
      (P := fun st => st = stack) ?_ (fun st hEq => by subst hEq; exact hDone hEq4)
    refine bufReaches_logCondBr (bases := bases) (stack0 := stack)
      (mTail := [.init (envCtx.symAddr 19) .discarded keccakRcAtom.bytes]) (cond := true)
      hAlign hCache.len (rowSymMap_sound (ab 0) envCtx.symAddr) (b88AllocaMap_sound bases ab rfl)
      hRd (fun _ _ _ _ h => by cases h) (b89_check i) (by simp [ExtVal.eval, hEq4]) ?_
    intro wl st' _ hLen' _ _ _ hWr hPres
    have hStEq : st' = stack := List.ext_getElem? fun idx => by
      by_cases hLt : idx < 34800
      · exact hPres idx hLt fun o ho => by simp only [List.isEmpty_iff] at hWr; rw [hWr] at ho; cases ho
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [hCache.len]; omega)]
    exact BufReaches.done _ _ _ _ ⟨st', rfl, rfl, hStEq⟩
  · have hLt4 : i.1 + 1 < 4 := by have := i.2; omega
    refine arm64WpPromotedBlock_of_bufReaches_pair (bEnd := 90)
      (vsEnd := kyberDecB90Args (envCtx.symAddr 19) (ab 0) (i.1 + 1))
      (P := fun st => st = stack) ?_ (fun st hEq => by subst hEq; exact hNext hLt4)
    refine bufReaches_logCondBr (bases := bases) (stack0 := stack)
      (mTail := [.init (envCtx.symAddr 19) .discarded keccakRcAtom.bytes]) (cond := false)
      hAlign hCache.len (rowSymMap_sound (ab 0) envCtx.symAddr) (b88AllocaMap_sound bases ab rfl)
      hRd (fun _ _ _ _ h => by cases h) (b89_check i) (by simp [ExtVal.eval, hEq4]) ?_
    intro wl st' _ hLen' _ _ _ hWr hPres
    have hStEq : st' = stack := List.ext_getElem? fun idx => by
      by_cases hLt : idx < 34800
      · exact hPres idx hLt fun o ho => by simp only [List.isEmpty_iff] at hWr; rw [hWr] at ho; cases ho
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [hCache.len]; omega)]
    exact BufReaches.done _ _ _ _ ⟨st', by simp [kyberDecB90Args, ExtVal.eval, bases], rfl, hStEq⟩


/-! ## Section 5: Outer 4-Row Loop (`b90 → b238`) & Public Theorem `kyberDecV5_sample_ok` -/

/-- One complete row iteration `b90 → b89` for row `i : Fin 4`:
    `step_b90` → `step_b91_b99_buf` → `step_b99` → `step_b100_b234` → `step_b234_b89`. -/
private theorem step_row
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {rho stack0 : List (BitVec 8)} {i : Fin 4} {regs : RegEnv} {F : SepProp}
    (hCalls : KyberDecSampleCallsOk envCtx)
    (hAlign : (ab 0).toNat % 16 = 0)
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hRhoLen : rho.length = 32)
    (hTerm : Shake128MatrixTerminates rho 4)
    (hCache : KyberDecSetupCache (ab 0) rho stack0)
    (hCont : ∀ (stackOut : List (BitVec 8)) (rowPolys : Fin 4 → Poly16),
      KyberDecSetupCache (ab 0) rho stackOut →
      (∀ c : Fin 4, (stackOut.drop (14560 + 2048 * i.1 + 512 * c.1)).take 512 = poly16ToBytes (rowPolys c)) →
      (∀ c : Fin 4, PolyBounded16 3328 (rowPolys c) ∧
        PolyRepresents (rowPolys c) (((sampleMatrixWith sampleNtt 4 rho false).getD i.1 #[]).getD c.1 zeroPoly)) →
      (∀ idx < 34800, ¬ kyberDecSampleWritten idx → stackOut[idx]? = stack0[idx]?) →
      (∀ idx < 34800, 14560 ≤ idx → idx < 24800 →
        (idx < 14560 + 2048 * i.1 ∨ 14560 + 2048 * i.1 + 2048 ≤ idx) → stackOut[idx]? = stack0[idx]?) →
      (ptsTo (ab 0) .full stackOut ∗ kyberDecSampleRoSep envCtx ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
          post tailPost 89 (b89Args (ab 0) (envCtx.symAddr 19) (i.1 + 1)) regs) :
    (ptsTo (ab 0) .full stack0 ∗ kyberDecSampleRoSep envCtx ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
        post tailPost 90 (kyberDecB90Args (envCtx.symAddr 19) (ab 0) i.1) regs := by
  refine step_b90 hCalls hAlign hAb i.2 hCache ?_
  intro stack1 hCache1 hHws1 hSpK1 hSl2528 hPres1 hPres1Mat
  refine arm64WpPromotedBlock_of_bufReaches_pair
    (bEnd := 99)
    (vsEnd := k2Cfg.exitParams.map (KParamSpec.eval
      (fun j => (k2ScT i.1 j).eval (fun | 0 => ab 0 | 1 => envCtx.symAddr 19 | _ => 0#64))
      (envCtx.symAddr 19) 192#64
      (keccakF1600 (KyberSampleKeccak.shake128InitState rho i.1 2))
      (keccakF1600 (KyberSampleKeccak.shake128InitState rho i.1 3))))
    (P := fun stack2 =>
      KyberDecSetupCache (ab 0) rho stack2 ∧
      SpillsHold (keccakF1600 (KyberSampleKeccak.shake128InitState rho i.1 0))
                 (keccakF1600 (KyberSampleKeccak.shake128InitState rho i.1 1)) a01Spills stack2 ∧
      SpillsHold (keccakF1600 (KyberSampleKeccak.shake128InitState rho i.1 2))
                 (keccakF1600 (KyberSampleKeccak.shake128InitState rho i.1 3)) k2Cfg.exitSpills stack2 ∧
      (∀ idx < 34800, (idx < 416 ∨ 2560 ≤ idx) → stack2[idx]? = stack1[idx]?))
    (step_b91_b99_buf hAlign i.2 hCache1 hSpK1 hSl2528 fun st2 hCa2 hA01 hExK2 hPr2 =>
      BufReaches.done _ _ _ _ ⟨st2, rfl, rfl, hCa2, hA01, hExK2, hPr2⟩) ?_
  intro stack2 ⟨hCache2, hA01_2, hExK2_2, hPres2⟩
  refine step_b99 hCalls hAlign hAb hCache2 hA01_2 hExK2_2 ?_
  intro stack3 hCache3 hA01_3 hA23_3 hK3In_3 hPres3
  have hHws3 : ∀ l : Fin 4, (stack3.drop (4288 + 544 * l.1)).take 544 = packHalfwordsLE (List.replicate 272 0#16) := fun l => by
    rw [← (hHws1 l).1]
    exact slice_eq_of_getElem?_eq' fun k hk => by rw [hPres3 _ (by omega) (by omega) (by omega), hPres2 _ (by omega) (by omega)]
  have hSamp3 : ∀ l : Fin 4, (stack3.drop (26448 + 8 * l.1)).take 8 = leBytes64 0#64 := fun l => by
    rw [← (hHws1 l).2]
    exact slice_eq_of_getElem?_eq' fun k hk => by rw [hPres3 _ (by omega) (by omega) (by omega), hPres2 _ (by omega) (by omega)]
  refine step_b100_b234 hAlign hRhoLen i.2 hTerm hCache3 hA01_3 hA23_3 hK3In_3 hHws3 hSamp3 ?_
  intro stack4 rowPolys hCache4 hRowSl4 hRowSpec4 hPres4
  refine step_b234_b89 hCalls hAlign hAb hCache4 hRowSl4 ?_
  intro stackOut hCacheOut hMatRow hPresOut
  refine hCont stackOut rowPolys hCacheOut hMatRow hRowSpec4 ?_ ?_
  · intro idx hIdx hNotWr
    have hNW := hNotWr
    simp only [kyberDecSampleWritten, not_or, not_and, not_lt] at hNW
    rcases hNW with ⟨_, _, _, _, _, _, _, _⟩
    rw [hPresOut idx hIdx (by omega) (by omega) (by omega) (by omega),
        hPres4 idx hIdx (by omega) (by omega) (by omega) (by omega) (by omega),
        hPres3 idx hIdx (by omega) (by omega),
        hPres2 idx hIdx (by omega),
        hPres1 idx hIdx hNotWr]
  · intro idx hIdx hGe hLt hRow
    rw [hPresOut idx hIdx (by omega) hRow (by omega) (by omega),
        hPres4 idx hIdx (by omega) (by omega) (by omega) (by omega) (by omega),
        hPres3 idx hIdx (by omega) (by omega),
        hPres2 idx hIdx (by omega),
        hPres1Mat idx hIdx hGe hLt]

/-- Outer 4-row loop induction `b90 → b238` starting at row `r0 = 4 - rem`. -/
private theorem step_rows_from
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {rho : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hCalls : KyberDecSampleCallsOk envCtx)
    (hAlign : (ab 0).toNat % 16 = 0)
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hRhoLen : rho.length = 32)
    (hTerm : Shake128MatrixTerminates rho 4) :
    ∀ (rem : Nat), 1 ≤ rem → rem ≤ 4 →
    ∀ {stack : List (BitVec 8)} {aPrev : Fin 4 → Fin 4 → Poly16},
      KyberDecSetupCache (ab 0) rho stack →
      (∀ r : Fin 4, r.1 < 4 - rem → ∀ c : Fin 4,
        (stack.drop (14560 + 2048 * r.1 + 512 * c.1)).take 512 = poly16ToBytes (aPrev r c) ∧
        PolyBounded16 3328 (aPrev r c) ∧
        PolyRepresents (aPrev r c) (((sampleMatrixWith sampleNtt 4 rho false).getD r.1 #[]).getD c.1 zeroPoly)) →
      (∀ (stackOut : List (BitVec 8)) (aMat16 : Fin 4 → Fin 4 → Poly16),
        stackOut.length = 34800 →
        (∀ r c : Fin 4, (stackOut.drop (14560 + 2048 * r.1 + 512 * c.1)).take 512 = poly16ToBytes (aMat16 r c)) →
        Mat4Represents aMat16 (sampleMatrixWith sampleNtt 4 rho false) →
        (∀ idx < 34800, ¬ kyberDecSampleWritten idx → stackOut[idx]? = stack[idx]?) →
        (∀ idx < 34800, 22752 ≤ idx → idx < 24800 → stackOut[idx]? = stack[idx]?) →
        (ptsTo (ab 0) .full stackOut ∗ kyberDecSampleRoSep envCtx ∗ F) ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
            post tailPost 238 (kyberDecB238Args (ab 0)) regs) →
      (ptsTo (ab 0) .full stack ∗ kyberDecSampleRoSep envCtx ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
          post tailPost 90 (kyberDecB90Args (envCtx.symAddr 19) (ab 0) (4 - rem)) regs
  | 0, h1, _, _, _, _, _, _ => absurd h1 (by omega)
  | rem' + 1, _, hLe, stack, aPrev, hCache, hPrev, hCont => by
    let rf : Fin 4 := ⟨4 - (rem' + 1), by omega⟩
    refine step_row (i := rf) hCalls hAlign hAb hRhoLen hTerm hCache ?_
    intro stack1 rowPolys hCache1 hRowSl hRowSpec hPres1 hPres1Mat
    let aNext : Fin 4 → Fin 4 → Poly16 := fun r c => if r = rf then rowPolys c else aPrev r c
    have hPrevNext : ∀ r : Fin 4, r.1 < rf.1 + 1 → ∀ c : Fin 4,
        (stack1.drop (14560 + 2048 * r.1 + 512 * c.1)).take 512 = poly16ToBytes (aNext r c) ∧
        PolyBounded16 3328 (aNext r c) ∧
        PolyRepresents (aNext r c) (((sampleMatrixWith sampleNtt 4 rho false).getD r.1 #[]).getD c.1 zeroPoly) := by
      intro r hr c
      by_cases hEq : r = rf
      · subst hEq; simp only [aNext, ↓reduceIte]; exact ⟨hRowSl c, (hRowSpec c).1, (hRowSpec c).2⟩
      · simp only [aNext, hEq, ↓reduceIte]
        have hLt : r.1 < 4 - (rem' + 1) := by have : r.1 ≠ rf.1 := fun h => hEq (Fin.ext h); dsimp only [rf] at this hr; omega
        obtain ⟨hSl, hBnd, hRep⟩ := hPrev r hLt c
        refine ⟨?_, hBnd, hRep⟩
        rw [← hSl]
        exact slice_eq_of_getElem?_eq' fun k hk => hPres1Mat _ (by omega) (by omega) (by omega) (by dsimp only [rf]; omega)
    refine step_b89 (i := rf) hAlign hCache1 ?_ ?_
    · intro hEq4
      have hAll4 : ∀ r : Fin 4, r.1 < rf.1 + 1 := fun r => by omega
      have hMatRep : Mat4Represents aNext (sampleMatrixWith sampleNtt 4 rho false) :=
        fun r c => (hPrevNext r (hAll4 r) c).2
      exact hCont stack1 aNext hCache1.len (fun r c => (hPrevNext r (hAll4 r) c).1) hMatRep
        hPres1 (fun idx hIdx hGe hLt => hPres1Mat idx hIdx (by omega) hLt (by dsimp only [rf]; omega))
    · intro hLt4
      have hRemGe : 1 ≤ rem' := by dsimp only [rf] at hLt4; omega
      have hNextIdx : rf.1 + 1 = 4 - rem' := by dsimp only [rf] at hLt4 ⊢; omega
      rw [hNextIdx]
      refine step_rows_from hCalls hAlign hAb hRhoLen hTerm rem' hRemGe (by omega)
        (stack := stack1) (aPrev := aNext) hCache1
        (fun r hr => hPrevNext r (by omega)) ?_
      intro stackOut aMat16 hLenOut hMatOut hRepOut hPresOut hPresOutMat
      exact hCont stackOut aMat16 hLenOut hMatOut hRepOut
        (fun idx hIdx hNotWr => by rw [hPresOut idx hIdx hNotWr, hPres1 idx hIdx hNotWr])
        (fun idx hIdx hGe hLt => by rw [hPresOutMat idx hIdx hGe hLt, hPres1Mat idx hIdx (by omega) hLt (by dsimp only [rf]; omega)])

/-- Top-level V5 theorem for `kyber_decapsulate` Phase 5 (`b88..b237 → b238`):
    copies `t_hat[3]` to `stack[24288..24800)`, runs the 4-row `SampleNTT` matrix sampler
    into `stack[14560..22752)` producing `aMat16` representing `A^T = sampleMatrixWith sampleNtt 4 rho false`,
    and preserves every byte outside `kyberDecSampleWritten`. -/
public theorem kyberDecV5_sample_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {skPtr : BitVec 64} {dqSk : Dfrac} {skBs t3Bytes stackIn : List (BitVec 8)}
    {regs : RegEnv} {F : SepProp}
    (hCalls : KyberDecSampleCallsOk envCtx)
    (hAlign : (ab 0).toNat % 16 = 0)
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hLen : stackIn.length = 34800)
    (hSkLen : skBs.length = 3168)
    (hTerm : Shake128MatrixTerminates ((skBs.drop 3072).take 32) 4)
    (hSkPtr : (stackIn.drop 2192).take 8 = leBytes64 skPtr)
    (hPtr264 : (stackIn.drop 264).take 8 = leBytes64 (ab 0 + 30840#64))
    (hT3 : (stackIn.drop 4288).take 512 = t3Bytes)
    (hCont : ∀ (stackOut : List (BitVec 8)) (aMat16 : Fin 4 → Fin 4 → Poly16),
      KyberDecSampleStack ((skBs.drop 3072).take 32) t3Bytes stackIn stackOut aMat16 →
      (ptsTo (ab 0) .full stackOut ∗ ptsTo skPtr dqSk skBs ∗ kyberDecSampleRoSep envCtx ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
          post tailPost 238 (kyberDecB238Args (ab 0)) regs) :
    (ptsTo (ab 0) .full stackIn ∗ ptsTo skPtr dqSk skBs ∗ kyberDecSampleRoSep envCtx ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
        post tailPost 88 (kyberDecB88Args (ab 0)) regs := by
  let rho := (skBs.drop 3072).take 32
  have hRhoLen : rho.length = 32 := by simp [rho, hSkLen]
  refine step_b88 hCalls hAlign hAb hLen hSkLen hSkPtr hPtr264 hT3 ?_
  intro stack0 hCache0 hT3_0 hPres0
  have hSwap : ∀ st : List (BitVec 8),
      (ptsTo (ab 0) .full st ∗ ptsTo skPtr dqSk skBs ∗ kyberDecSampleRoSep envCtx ∗ F) =
      (ptsTo (ab 0) .full st ∗ kyberDecSampleRoSep envCtx ∗ (ptsTo skPtr dqSk skBs ∗ F)) := fun st => by
    sep_perm
  rw [hSwap stack0]
  refine step_rows_from (F := ptsTo skPtr dqSk skBs ∗ F) hCalls hAlign hAb hRhoLen hTerm 4 (by omega) (by omega)
    (stack := stack0) (aPrev := fun _ _ => #[]) hCache0 (fun r hr => by omega) ?_
  intro stackOut aMat16 hLenOut hMatOut hRepOut hPresOut hPresOutMat
  rw [← hSwap stackOut]
  refine hCont stackOut aMat16 ⟨hLenOut, hMatOut, hRepOut, ?_, ?_⟩
  · rw [← hT3_0]
    exact slice_eq_of_getElem?_eq' fun k hk => hPresOutMat _ (by omega) (by omega) (by omega)
  · intro idx hIdx hNotWr
    rw [hPresOut idx hIdx hNotWr, hPres0 idx hIdx hNotWr]

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecV5Sample
