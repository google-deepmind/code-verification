/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import GeneratedLean.VDec.MlKemV5GenKpDecompShards.Meta -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTrackSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5RejKeccak
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttBase
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Core.V4.Tactics.Call
import ProofLib.Arm64.V4.Arm64WpSteps
import LibsignalBinary.Proofs.Common.FastSep
meta import Lean

/-!
# ProofLib V5 Phase 1 (`b0..b145` + latch `b3` → `b146`) for `generate_keypair_compressed`

Verifies:
- **Phase 1A (`b0..b2 → b4`)**: Stack probing and uninit-alloca materialization under
  `keptAllocaPlan 29968`, `G(seed[0..32) ‖ 3) = rho ‖ sigma` via `keccak2<72, 0x06>`,
  and setup of `rho` lane duplications and `.rodata` shuffle masks.
- **Phase 1B (`b4..b145` + latch `b3` → `b146`)**: Outer 3-column SampleNTT loop computing
  all 9 polynomials of `A = sampleMatrixWith sampleNtt 3 rho true` into `stack[0x0ed0..0x20d0)`,
  with all call-free Keccak-f1600 permutations (`b5..b33`, `b85..b94`) and rejection-sampling
  ladders (`b40..b78`, `b97..b135`) verified in pure Tier-1 `BufReaches` and lifted via
  `arm64WpPromotedBlock_of_bufReaches`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Crypto.MlKem.GenKpV5Sample

open scoped LibsignalBinary.Proofs.Common.FastSep

public section

open Arm64 (leBytes16 leBytes32 leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp Entails emp ptsTo ptsToUninit)
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open CryptoGames.MLKEM (
  Poly Poly16 sampleMatrixWith sampleNtt zeroPoly mlkemQ Mlkem768FromSeedTerminates
  parseRej12Candidates shake128FirstBlocks
)
open CryptoGames.SHA3 (
  sha3_512List KeccakState keccakF1600 keccakF1600Round keccakRoundConstants
  keccakExtractRate keccakAbsorb keccakPermuteN shake128BlockAt unpackLane64
)
open LibsignalBinary.Generated.Crypto (
  cst16_offbe0Atom cst16_offbf0Atom cst16_offc00Atom cst16_offc10Atom
)
open GeneratedLean.VDec.MlKemV5GenKpDecomp (mlkemV5GenKp_l1)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (
  evalMlKemRaw evalMlKemRaw_sound SymVal SymBuf SymBufsMatch
  symBufsMatch_nil symBufsMatch_cons symBufsMatch_nil_elim symBufsMatch_cons_elim
  symBases symBases_agree
  symEnvGet extractVals addPtrInt addPtrU64 symBufLoad symBufStore stepMlKemPure
  stepMlKemOp stepMlKemOps stepMlKemOpsFast stepBlockBrFast runBrChain keptAllocaPlan
  lookupNat
  bufReaches_br_of_stepMlKemOpsFast bufReaches_condBr_of_stepMlKemOpsFast
  bufReaches_runBrChain bufFuncMReaches_of_stepMlKemOpsFast
  bufReaches_keptAllocaPlan evalPromotedOps_append_bind arm64WpFuncM_of_stepMlKemOpsFast
  wpOps_cons_pure_arm64 wpOps_cons_pure_val_arm64
  wpOps_cons_load_materialize_arm64 wpOps_cons_store_uninit_arm64
)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4 (
  rotl64_2d lane64_rotl64_2d
  simdUsra2d_simdShl2d_eq_rotl64_2d simdUsra2d_simdAdd2d_self_eq_rotl64_2d_1
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  poly16VecBytes poly16VecBytes_length poly16VecBytes_bytesToPoly16
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTrackSpecs (MatRepresents)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttBase (
  cstBe0Val cstBf0Val cstC00Val cstC10Val
  cstBe0_bytes_eq cstBf0_bytes_eq cstC00_bytes_eq cstC10_bytes_eq
  rhoDupVec shake128Seed3 sampleMatrixPoly3_of_clamped256 packHalfwordsLE_zero_272
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (keccakSlicePairBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs (
  keccakRoundFrom keccakRoundFrom_24 keccakRoundFrom_step
  keccakRcAtom_slice_eq_leBytes64 shake128InitState keccakAbsorb_shake128_seed34
  keccakExtractRate_21_eq shake128BlockAt_eq_extract writeSlice_packHalfwordsLE
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (dup2x64)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane64)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  Mlkem768FromSeedTerminates_matrix
  Shake128MatrixTerminates_seed
  rej12D1 rej12D2 rej12D1W32 rej12D2W32
  rej12D1W32_truncate16 rej12D2W32_truncate16
  rej12D1W32_ult_3329 rej12D2W32_ult_3329
  rej12D1W32_ule_3328 rej12D2W32_ule_3328
  parseRej12Triple parseRej12Chunk24 rejWriteCandidates
  packHalfwordsLE rejChunkStepPure rejChunksFoldPure clampSampled
  RejSlotRawInv RejSlotClampedInv rejSlotClampedInv_init
  parseRej12Candidates_shake128FirstBlocks_succ parseRej12Candidates_shake128_mono
  shake128BlockAt_length
)

/-! ## 1. External Callee V4 Contracts, Exit Invariant, and Headline Theorem -/

/-- V5 `V4CallSpec` for `memset(dst, c, n)` writing into `ptsToUninit dst n`. -/
@[expose] def memsetUninitV4Spec (ccId : ProofLib.V4.CallConvId) :
    V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    let dst := (args.getD 0 (.int .w64 0#64)).as64
    let n := (args.getD 2 (.int .w64 0#64)).as64
    ⌜dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst n.toNat
  post := fun args rets =>
    let dst := (args.getD 0 (.int .w64 0#64)).as64
    let ch := (args.getD 1 (.int .w64 0#64)).as64
    let n := (args.getD 2 (.int .w64 0#64)).as64
    ptsTo dst .full (List.replicate n.toNat (ch.truncate 8)) ∗ ⌜rets = [.int .w64 dst]⌝

/-- V5 `V4CallSpec` for `memcpy(dst, src, n)` writing into `ptsToUninit dst n`. -/
@[expose] def memcpyUninitV4Spec (ccId : ProofLib.V4.CallConvId) (dq : Dfrac)
    (srcBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    let dst := (args.getD 0 (.int .w64 0#64)).as64
    let src := (args.getD 1 (.int .w64 0#64)).as64
    let n := (args.getD 2 (.int .w64 0#64)).as64
    ⌜srcBs.length = n.toNat ∧
      dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit dst n.toNat ∗ ptsTo src dq srcBs
  post := fun args rets =>
    let dst := (args.getD 0 (.int .w64 0#64)).as64
    let src := (args.getD 1 (.int .w64 0#64)).as64
    ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜rets = [.int .w64 dst]⌝

/-- V5 `V4CallSpec` for single-buffer `keccak2<72, 0x06>` (`SHA3-512`) overwriting
    two initialized 64-byte output buffers. -/
@[expose] def keccak2_72_06FullV4Spec (ccId : ProofLib.V4.CallConvId)
    (dqDesc dq : Dfrac) (p : BitVec 64) (msg old0 old1 : List (BitVec 8)) :
    V4CallSpec SepProp where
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

/-- External-callee contract bundle required by Phase 1 (`b0..b145`). -/
structure GenKpSampleCallsOk (envCtx : Arm64EnvCtx) : Prop where
  memset_ok :
    envCtx.calls 0 1
      { memsetUninitV4Spec 1 with pre := fun args => |==> (memsetUninitV4Spec 1).pre args }
  memcpy_ok : ∀ (srcBs : List (BitVec 8)),
    envCtx.calls 1 1
      { memcpyUninitV4Spec 1 .full srcBs with
        pre := fun args => |==> (memcpyUninitV4Spec 1 .full srcBs).pre args }
  keccak72_06_ok : ∀ (p : BitVec 64) (msg old0 old1 : List (BitVec 8)),
    envCtx.calls 2 1 (keccak2_72_06FullV4Spec 1 .full .full p msg old0 old1)

/-- Exact 2 entry arguments `[x29, x26]` passed from latch `b3` into `b146`. -/
@[expose] def b146Args (ab0 : BitVec 64) : List Val :=
  [.int .w64 (ab0 + 30032#64), .int .w64 (ab0 + 8464#64)]

/-- Stack-frame invariant on `alloca 0` (`29968` B at `ab 0`) upon entering `b146`. -/
structure GenKpSampleExitStack
    (ab0 seedPtr outPtr : BitVec 64)
    (seed : List.Vector (BitVec 8) 64)
    (aMat : Fin 3 → Fin 3 → Poly16)
    (stack : List (BitVec 8)) : Prop where
  len : stack.length = 29968
  rho_eq :
    (stack.drop 0).take 32 = (sha3_512List (seed.toList.take 32 ++ [3#8])).take 32
  seedPtr_eq : (stack.drop 40).take 8 = leBytes64 seedPtr
  outPtr_eq : (stack.drop 48).take 8 = leBytes64 outPtr
  aPtr_eq : (stack.drop 56).take 8 = leBytes64 (ab0 + 0x0ed0#64)
  sHatPtr_eq : (stack.drop 168).take 8 = leBytes64 (ab0 + 0x2110#64)
  aMat_eq : ∀ r c : Fin 3,
    (stack.drop (0x0ed0 + 1536 * r.1 + 512 * c.1)).take 512 = poly16VecBytes (aMat r c)
  aMat_spec :
    MatRepresents aMat
      (sampleMatrixWith sampleNtt 3
        ((sha3_512List (seed.toList.take 32 ++ [3#8])).take 32) true)
  sigma_eq :
    (stack.drop 0x7310).take 32 =
      ((sha3_512List (seed.toList.take 32 ++ [3#8])).drop 32).take 32

/-- O(1) `checkMem2Reg` certificate for `keptAllocaPlan 29968` on `mlkemV5GenKp_l1`. -/
theorem checkMem2Reg_genKp_sample :
    checkMem2Reg mlkemV5GenKp_l1 (keptAllocaPlan 29968) = true := by
  have hAllocas : mlkemV5GenKp_l1.allocas = [{ size := 29968, align := 16 }] := rfl
  simp only [checkMem2Reg, checkPlanValid, checkPlanLayout, checkEntryAbs, keptAllocaPlan,
    hAllocas, List.isEmpty_nil, ↓reduceIte, Bool.and_true, List.all_nil, List.zipIdx_nil]
  decide

/-! ## 2. Private Infrastructure: `MlKemV5SymEngine` Bridges & Extended `SymBuf` Stepper -/

open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine (
  StackSeg interpStackSegs interpStackSegs_append interpStackSegs_to_uninit
  segsContig stackMatchesSegs materializeStackSegs
  splitSegAt splitSegAt_wf spanSegs partitionSegs partitionSegs_interp
  ExtVal ExtCfg extEnvGet extEnvAllExact extValIsExact
  stepUninitOp stepUninitOps stepUninitOpsFast stepUninitOpsFast_eq stepSegStore stepSegLoad stepExtPure stepExtPureFallback
  wpOps_of_stepUninitOps wpOps_of_stepUninitOpsFast allocaMapOfBase allocaMapOfBase_sound
  bv64_add_ofNat_add bv64_align16_or
  arm64WpPromotedBlock_kept_intro arm64WpPromotedBlock_kept_elim
  wpOps_of_bufFuncMReaches ptsTo_split_slice ptsTo_merge_slice
  updateBytes_length updateBytes_slice_eq updateBytes_slice_disjoint
  ExtBuf ExtBufsMatch extBufsMatch_nil extBufsMatch_cons extBufsMatch_nil_elim extBufsMatch_cons_elim
  lookupSlot allDisjoint disjointRange_iff symMapOfBase symMapOfBase_sound
  stepExtOpsFast stepExtBr stepExtCondBr runExtBrChain stepExtOpsFast_preserves_bases
  bufFuncMReaches_of_stepExtOpsFast_rel bufReaches_br_of_stepExtOpsFast_rel
  bufReaches_condBr_of_stepExtOpsFast_rel bufReaches_runExtBrChain_rel
  bufFuncMReaches_of_stepExtOpsFast bufReaches_br_of_stepExtOpsFast
  bufReaches_condBr_of_stepExtOpsFast
  wpOps_of_stepExtOpsFast arm64WpFuncM_of_stepExtOpsFast arm64WpFuncM_of_stepExtOpsFast_rel wpOps_of_stepExtOpsFast
  WriteEntry applyWritesRev applyWritesRev_length applyWritesRev_disjoint
  wlogValid wlogDisjoint stepLogOpsFast bufFuncMReaches_of_stepLogOpsFast
  ptsTo_split_two_disjoint interpBufMem_pair_init bv64_add_toNat_le
)

private abbrev bv64_add_ofNat_assoc := @bv64_add_ofNat_add
private theorem val_encodeLE_w64_eq (v : BitVec 64) :
    Val.encodeLE .w64 (.int .w64 v) = leBytes64 v := rfl
private theorem val_encodeLE_w128_eq (v : BitVec 128) :
    Val.encodeLE .w128 (.v128 v) = leBytes128 v := rfl

private theorem extEnvGet_eval (bases : Nat → BitVec 64) (senv : List ExtVal) (v : VarId) :
    envGet (senv.map (ExtVal.eval bases)) v = (extEnvGet senv v).eval bases := by
  induction senv generalizing v with
  | nil => rfl
  | cons _ _ ih => cases v with | zero => rfl | succ n => exact ih n

private theorem arm64WpPromotedBlock_kept29968_intro {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {blkId : BlockId} {args : List Val} {P : SepProp}
    (h : P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg mlkemV5GenKp_l1 ab
        (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5GenKp_l1.allocas ab ∗ post rets))
        (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5GenKp_l1.allocas ab ∗ tailPost rets))
        (fun o _ => onExit o) blkId args) :
    P ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968)
      post tailPost blkId args [] :=
  arm64WpPromotedBlock_kept_intro rfl (by decide) h

private theorem arm64WpPromotedBlock_kept29968_elim {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {blkId : BlockId} {args : List Val} {P : SepProp}
    (hBase : (ab 0).toNat + 29968 ≤ 2 ^ 64) (h : P ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968)
      post tailPost blkId args []) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg mlkemV5GenKp_l1 ab
      (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5GenKp_l1.allocas ab ∗ post rets))
      (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5GenKp_l1.allocas ab ∗ tailPost rets))
      (fun o _ => onExit o) blkId args :=
  arm64WpPromotedBlock_kept_elim rfl (by decide) hBase h

private theorem spanSegs_append_local (hi : Nat) :
    ∀ l : List StackSeg, (spanSegs hi l).1 ++ (spanSegs hi l).2 = l
  | [] => rfl
  | s :: rest => by
      simp only [spanSegs]; split
      · have ih := spanSegs_append_local hi rest
        cases hSp : spanSegs hi rest with | mk ys zs => rw [hSp] at ih; exact congrArg (s :: ·) ih
      · rfl

private theorem partitionSegs_eq (lo hi : Nat) (segs : List StackSeg) :
    let p := partitionSegs lo hi segs
    p.1 ++ p.2.1 ++ p.2.2 = splitSegAt hi (splitSegAt lo segs) := by
  dsimp only [partitionSegs]
  have h1 := spanSegs_append_local lo (splitSegAt hi (splitSegAt lo segs))
  cases hSp1 : spanSegs lo (splitSegAt hi (splitSegAt lo segs)) with
  | mk pre rest =>
      rw [hSp1] at h1
      have h2 := spanSegs_append_local hi rest
      cases hSp2 : spanSegs hi rest with
      | mk mid post => rw [hSp2] at h2; dsimp only; rw [List.append_assoc, h2, h1]
private def allInitZero (lo : Nat) : List StackSeg → Nat → Prop
  | [], hi => lo = hi
  | .uninit _ _ :: _, _ => False
  | .zero sOff sLen :: rest, hi =>
      sOff = lo ∧ sLen ≤ 2 ^ 64 ∧ allInitZero (lo + sLen) rest hi
  | .init sOff sLen bs :: rest, hi =>
      sOff = lo ∧ bs = List.replicate sLen 0#8 ∧ sLen ≤ 2 ^ 64 ∧ allInitZero (lo + sLen) rest hi

private theorem allInitZero_end_le {lo hi : Nat} : ∀ {segs : List StackSeg}, allInitZero lo segs hi → lo ≤ hi
  | [], h => Nat.le_of_eq h
  | .uninit _ _ :: _, h => False.elim h
  | .zero _ _ :: _, ⟨rfl, _, hR⟩ => Nat.le_trans (Nat.le_add_right _ _) (allInitZero_end_le hR)
  | .init _ _ _ :: _, ⟨rfl, _, _, hR⟩ => Nat.le_trans (Nat.le_add_right _ _) (allInitZero_end_le hR)

private theorem interpStackSegs_allInitZero (base : BitVec 64) :
    ∀ {lo hi : Nat} {segs : List StackSeg},
      allInitZero lo segs hi → hi - lo ≤ 2 ^ 64 →
      interpStackSegs base segs = ptsTo (base + BitVec.ofNat 64 lo) .full (List.replicate (hi - lo) 0#8)
  | _, hi, [], hZ, _ => by subst hZ; simp [interpStackSegs, AtomSep.ptsTo_nil]
  | _, _, .uninit _ _ :: _, hZ, _ => False.elim hZ
  | _, hi, .zero sOff sLen :: rest, ⟨rfl, _, hR⟩, hBnd => by
      have hLe := allInitZero_end_le hR
      have hRest := interpStackSegs_allInitZero base hR (by omega)
      simp only [interpStackSegs, StackSeg.interp, hRest]
      have hAdd : sLen + (hi - (sOff + sLen)) = hi - sOff := by omega
      rw [← hAdd, List.replicate_add, AtomSep.ptsTo_append (by simp; omega),
        List.length_replicate, bv64_add_ofNat_add]
  | _, hi, .init sOff sLen _ :: rest, ⟨rfl, rfl, _, hR⟩, hBnd => by
      have hLe := allInitZero_end_le hR
      have hRest := interpStackSegs_allInitZero base hR (by omega)
      simp only [interpStackSegs, StackSeg.interp, hRest]
      have hAdd : sLen + (hi - (sOff + sLen)) = hi - sOff := by omega
      rw [← hAdd, List.replicate_add, AtomSep.ptsTo_append (by simp; omega),
        List.length_replicate, bv64_add_ofNat_add]

private theorem stepSegStore_wf_local {bases : Nat → BitVec 64} {off : Nat} {w : MemW} {ev : ExtVal} :
    ∀ {segs segs' : List StackSeg}, (∀ s ∈ segs, s.wf) →
      stepSegStore bases segs off w ev = some segs' → ∀ s ∈ segs', s.wf
  | [], _, _, h => by cases h
  | .uninit sOff sLen :: tl, _, hWf, h => by
      simp only [stepSegStore] at h; split at h
      · rename_i hc; simp only [Bool.and_eq_true, Nat.ble_eq] at hc; cases h
        have hL : sLen ≤ 2 ^ 64 := hWf _ (List.mem_cons_self ..)
        intro s hs; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with ((h1 | rfl) | h2) | h3
        · split at h1 <;> simp at h1; subst h1; show off - sOff ≤ 2 ^ 64; omega
        · exact ⟨Val.encodeLE_length w _, by cases w <;> decide⟩
        · split at h2 <;> simp at h2; subst h2; show sOff + sLen - (off + w.bytes) ≤ 2 ^ 64; omega
        · exact hWf s (List.mem_cons_of_mem _ h3)
      · rcases Option.map_eq_some_iff.mp h with ⟨tl', hTl, rfl⟩
        intro s hs; rcases List.mem_cons.mp hs with rfl | hR
        · exact hWf _ (List.mem_cons_self ..)
        · exact stepSegStore_wf_local (fun x hx => hWf x (List.mem_cons_of_mem _ hx)) hTl s hR
  | .zero sOff sLen :: tl, _, hWf, h => by
      simp only [stepSegStore] at h; split at h
      · rename_i hc; simp only [Bool.and_eq_true, Nat.ble_eq] at hc; cases h
        have hL : sLen ≤ 2 ^ 64 := hWf _ (List.mem_cons_self ..)
        intro s hs; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with ((h1 | rfl) | h2) | h3
        · split at h1 <;> simp at h1; subst h1; show off - sOff ≤ 2 ^ 64; omega
        · exact ⟨Val.encodeLE_length w _, by cases w <;> decide⟩
        · split at h2 <;> simp at h2; subst h2; show sOff + sLen - (off + w.bytes) ≤ 2 ^ 64; omega
        · exact hWf s (List.mem_cons_of_mem _ h3)
      · rcases Option.map_eq_some_iff.mp h with ⟨tl', hTl, rfl⟩
        intro s hs; rcases List.mem_cons.mp hs with rfl | hR
        · exact hWf _ (List.mem_cons_self ..)
        · exact stepSegStore_wf_local (fun x hx => hWf x (List.mem_cons_of_mem _ hx)) hTl s hR
  | .init sOff sLen bs :: tl, _, hWf, h => by
      simp only [stepSegStore] at h; split at h
      · rename_i hc; simp only [Bool.and_eq_true, Nat.ble_eq] at hc; cases h
        have ⟨hBsL, hL⟩ : bs.length = sLen ∧ sLen ≤ 2 ^ 64 := hWf _ (List.mem_cons_self ..)
        intro s hs; rcases List.mem_cons.mp hs with rfl | hR
        · exact ⟨(updateBytes_length (bs := bs) (off := off - sOff) (patch := Val.encodeLE w (ExtVal.eval bases ev)) (by rw [Val.encodeLE_length, hBsL]; omega)).trans hBsL, hL⟩
        · exact hWf s (List.mem_cons_of_mem _ hR)
      · rcases Option.map_eq_some_iff.mp h with ⟨tl', hTl, rfl⟩
        intro s hs; rcases List.mem_cons.mp hs with rfl | hR
        · exact hWf _ (List.mem_cons_self ..)
        · exact stepSegStore_wf_local (fun x hx => hWf x (List.mem_cons_of_mem _ hx)) hTl s hR

private theorem stepUninitOps_wf_exact {ecfg : ExtCfg} {bases : Nat → BitVec 64}
    {symMap : SymId → Int → Option ExtVal} {allocaMap : AllocaId → Int → Option ExtVal} :
    ∀ {ops : List Op} {senv senv' : List ExtVal} {segs segs' : List StackSeg},
      extEnvAllExact senv = true → (∀ s ∈ segs, s.wf) →
      stepUninitOps ecfg bases symMap allocaMap ops senv segs = some (senv', segs') →
      extEnvAllExact senv' = true ∧ (∀ s ∈ segs', s.wf)
  | [], _, _, _, _, hEx, hWf, h => by cases h; exact ⟨hEx, hWf⟩
  | op :: rest, senv, senv', segs, segs', hEx, hWf, h => by
      simp only [stepUninitOps, Option.bind_eq_some_iff] at h
      rcases h with ⟨⟨e1, s1⟩, hOp, hRest⟩
      have h1 : extEnvAllExact e1 = true ∧ (∀ s ∈ s1, s.wf) := by
        cases op with
        | pure p argVars =>
            dsimp only [stepUninitOp] at hOp
            cases hP : stepExtPure { ecfg with allowAny := false } symMap allocaMap p (argVars.map (extEnvGet senv)) with
            | none => rw [hP] at hOp; cases hOp
            | some ev =>
                rw [hP] at hOp; dsimp only at hOp; split at hOp
                · rename_i hEvEx; cases hOp; exact ⟨by simp [extEnvAllExact, hEvEx, hEx], hWf⟩
                · cases hOp
        | store w addrVar valVar =>
            dsimp only [stepUninitOp] at hOp
            cases hA : extEnvGet senv addrVar with
            | ptr i off =>
                cases i with
                | zero =>
                    rw [hA] at hOp; simp only at hOp; split at hOp
                    · rcases Option.map_eq_some_iff.mp hOp with ⟨s1', hSt, hEq⟩; cases hEq
                      exact ⟨hEx, stepSegStore_wf_local hWf hSt⟩
                    · cases hOp
                | succ _ => rw [hA] at hOp; cases hOp
            | _ => rw [hA] at hOp; cases hOp
        | load w addrVar =>
            dsimp only [stepUninitOp] at hOp
            cases hA : extEnvGet senv addrVar with
            | ptr i off =>
                cases i with
                | zero =>
                    rw [hA] at hOp; rcases Option.map_eq_some_iff.mp hOp with ⟨ev, hLd, hEq⟩; cases hEq
                    have hEvEx : extValIsExact ev = true := by
                      clear hRest hWf hEx hA hOp
                      induction segs generalizing ev with
                      | nil => cases hLd
                      | cons hd tl ih =>
                          cases hd with
                          | uninit _ _ => simp only [stepSegLoad] at hLd; exact ih ev hLd
                          | zero _ _ | init _ _ _ =>
                              simp only [stepSegLoad] at hLd; split at hLd
                              · cases hLd; rfl
                              · exact ih ev hLd
                    exact ⟨by simp [extEnvAllExact, hEvEx, hEx], hWf⟩
                | succ _ => rw [hA] at hOp; cases hOp
            | _ => rw [hA] at hOp; cases hOp
        | isaRaw id argVars =>
            dsimp only [stepUninitOp] at hOp
            rcases Option.bind_eq_some_iff.mp hOp with ⟨vals, _, hM⟩
            rcases Option.map_eq_some_iff.mp hM with ⟨outs, _, hEq⟩; cases hEq
            have hMapEx : ∀ xs : List Val, extEnvAllExact (xs.map ExtVal.val ++ senv) = true := by
              intro xs; induction xs with
              | nil => exact hEx
              | cons _ _ ih => simp [extEnvAllExact, extValIsExact, ih]
            exact ⟨hMapEx outs.reverse, hWf⟩
        | _ => dsimp only [stepUninitOp] at hOp; cases hOp
      exact stepUninitOps_wf_exact h1.1 h1.2 hRest

private theorem stepUninitOpsFast_wf_exact {ecfg : ExtCfg} {bases : Nat → BitVec 64}
    {symMap : SymId → Int → Option ExtVal} {allocaMap : AllocaId → Int → Option ExtVal}
    {ops : List Op} {senv senv' : List ExtVal} {segs segs' : List StackSeg} (hEx : extEnvAllExact senv = true) (hWf : ∀ s ∈ segs, s.wf)
    (h : stepUninitOpsFast ecfg bases symMap allocaMap ops senv segs = some (senv', segs')) :
    extEnvAllExact senv' = true ∧ (∀ s ∈ segs', s.wf) := by
  rw [stepUninitOpsFast_eq] at h
  exact stepUninitOps_wf_exact hEx hWf h

private def allocaMapGenKpExt : AllocaId → Int → Option ExtVal := allocaMapOfBase fun | 0 => some (.ptr 0 0) | _ => none

private theorem allocaMapGenKpExt_sound {bases : Nat → BitVec 64} {ab : AllocaId → BitVec 64}
    (h0 : bases 0 = ab 0) :
    ∀ slot off ev, allocaMapGenKpExt slot off = some ev →
      ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)) :=
  allocaMapOfBase_sound fun slot ev h => by
    cases slot with
    | zero => simp at h; subst h; simp [ExtVal.Matches, h0]
    | succ _ => simp at h

/-! ### 2a-ext. Unified `MlKemV5SymEngine` (`ExtBuf` / `WriteEntry`) Bridge & Spine Reducer -/

private def genKpBlk (k : Nat) : V4Block := mlkemV5GenKp_l1.blocks.getD k ⟨[], [], .unreachable⟩

private abbrev GenKpReach (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (Stop : StepOutcome → BufMem → Prop) (rs : RegEnv)
    (blk : BlockId) (args : List Val) (st : List (BitVec 8)) : Prop :=
  BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop blk args rs
    [.init (ab 0) .full st, .init (symAddr 3) .discarded keccakRcAtom.bytes] arm64BufRawSem
private abbrev GenKpWpBlk (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → Prop) (post tailPost : List Val → SepProp)
    (blk : BlockId) (args : List Val) : SepProp :=
  arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost blk args []
private def ecfgGenKp : ExtCfg := { align0 := true, allowAny := false }
private def symMapKeccakExt : SymId → Int → Option ExtVal := symMapOfBase fun | 3 => some (.ptr 1 0) | _ => none
private theorem symMapKeccakExt_sound {bases : Nat → BitVec 64} {symAddr : SymId → BitVec 64}
    (h1 : bases 1 = symAddr 3) :
    ∀ s addend ev, symMapKeccakExt s addend = some ev → ev.Matches bases (.int .w64 (symAddr s + BitVec.ofInt 64 addend)) :=
  symMapOfBase_sound fun s ev h => by
    cases s with
    | zero => cases h
    | succ s => cases s with
      | zero => cases h
      | succ s => cases s with
        | zero => cases h
        | succ s => cases s with
          | zero => simp at h; subst h; simp [ExtVal.Matches, h1]
          | succ _ => cases h
private def rcExtBuf (rcAddr : BitVec 64) : ExtBuf :=
  { base := rcAddr, len := keccakRcAtom.bytes.length, dq := .discarded, constBytes := some keccakRcAtom.bytes }
private theorem rcExtBuf_matches (bases : Nat → BitVec 64) (rcAddr : BitVec 64) :
    (rcExtBuf rcAddr).Matches bases (.init rcAddr .discarded keccakRcAtom.bytes) := by
  have hRcLen : keccakRcAtom.bytes.length = 192 := rfl
  exact ExtBuf.Matches.init_constBytes (by rw [hRcLen]; decide)
private def stackExtBuf (ab0 : BitVec 64) (stack : List (BitVec 8))
    (slots : List (Nat × MemW × ExtVal) := []) (ch16 : Option (Nat → BitVec 128) := none) : ExtBuf :=
  { base := ab0, len := 29968, dq := .full, constBytes := some stack, readConst := false, chunk16 := ch16, slots := slots }
private theorem stackExtBuf_matches {bases : Nat → BitVec 64} {ab0 : BitVec 64}
    {stack : List (BitVec 8)} {slots : List (Nat × MemW × ExtVal)} {ch16 : Option (Nat → BitVec 128)}
    (hLen : stack.length = 29968) (hSlots : ∀ off w ev, (off, w, ev) ∈ slots →
      off + w.bytes ≤ 29968 ∧ ev.Matches bases (Val.decodeLE w ((stack.drop off).take w.bytes)))
    (hCh : ∀ f k, ch16 = some f → 16 * k + 16 ≤ 29968 → (stack.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (f k))) :
    (stackExtBuf ab0 stack slots ch16).Matches bases (.init ab0 .full stack) :=
  ⟨stack, rfl, hLen, show 29968 ≤ 2 ^ 64 by decide, fun _ _ _ h _ => by cases h; rfl, fun f k hf hLt _ => hCh f k hf hLt, hSlots⟩
private theorem extBuf_slot128_of_slice {bases : Nat → BitVec 64} {stack : List (BitVec 8)}
    {off : Nat} {v : BitVec 128} (hBnd : off + 16 ≤ 29968) (h : (stack.drop off).take 16 = Val.encodeLE .w128 (.v128 v)) :
    off + MemW.w128.bytes ≤ 29968 ∧ (ExtVal.val (.v128 v)).Matches bases (Val.decodeLE .w128 ((stack.drop off).take MemW.w128.bytes)) := by
  refine ⟨hBnd, ?_⟩
  change Val.decodeLE .w128 ((stack.drop off).take 16) = .v128 v
  rw [h]; exact Val.decodeLE_encodeLE .w128 rfl
private theorem extBuf_slot64_of_slice {bases : Nat → BitVec 64} {stack : List (BitVec 8)}
    {off : Nat} {v : BitVec 64} (hBnd : off + 8 ≤ 29968) (h : (stack.drop off).take 8 = Val.encodeLE .w64 (.int .w64 v)) :
    off + MemW.w64.bytes ≤ 29968 ∧ (ExtVal.val (.int .w64 v)).Matches bases (Val.decodeLE .w64 ((stack.drop off).take MemW.w64.bytes)) := by
  refine ⟨hBnd, ?_⟩
  change Val.decodeLE .w64 ((stack.drop off).take 8) = .int .w64 v
  rw [h]; exact Val.decodeLE_encodeLE .w64 rfl
private theorem extBuf_slotPtr_of_slice {bases : Nat → BitVec 64} {stack : List (BitVec 8)}
    {off idx tgt : Nat} (hBnd : off + 8 ≤ 29968) (h : (stack.drop off).take 8 = leBytes64 (bases idx + BitVec.ofNat 64 tgt)) :
    off + MemW.w64.bytes ≤ 29968 ∧ (ExtVal.ptr idx tgt).Matches bases (Val.decodeLE .w64 ((stack.drop off).take MemW.w64.bytes)) := by
  refine ⟨hBnd, ?_⟩
  change Val.decodeLE .w64 ((stack.drop off).take 8) = .int .w64 (bases idx + BitVec.ofNat 64 tgt)
  rw [h, ← val_encodeLE_w64_eq]; exact Val.decodeLE_encodeLE .w64 rfl
private theorem extBuf_add_slot64 {bases : Nat → BitVec 64} {eb : ExtBuf} {cell : BufCell}
    {off : Nat} {v : BitVec 64} (hM : eb.Matches bases cell) (hBnd : off + 8 ≤ eb.len)
    (hEq : ∀ bs, cell = .init eb.base eb.dq bs → (bs.drop off).take 8 = Val.encodeLE .w64 (.int .w64 v)) :
    ({ eb with slots := (off, .w64, .val (.int .w64 v)) :: eb.slots }).Matches bases cell := by
  rcases hM with ⟨bs, rfl, hLen, hB, hCb, hCh, hSl⟩
  refine ⟨bs, rfl, hLen, hB, hCb, hCh, fun o w ev hm => ?_⟩
  rcases List.mem_cons.mp hm with hHead | hTail
  · cases hHead; refine ⟨hBnd, ?_⟩
    change Val.decodeLE .w64 ((bs.drop off).take 8) = .int .w64 v
    rw [hEq bs rfl]; exact Val.decodeLE_encodeLE .w64 rfl
  · exact hSl o w ev hTail
private theorem extBufsMatch_two_extract {bases : Nat → BitVec 64} {eb0 : ExtBuf} {rcAddr : BitVec 64}
    {m' : BufMem} (hBase0 : eb0.base = bases 0) (hDq0 : eb0.dq = .full) (hLen0 : eb0.len = 29968)
    (hM : ExtBufsMatch bases [eb0, rcExtBuf rcAddr] m') :
    ∃ st', m' = [.init (bases 0) .full st', .init rcAddr .discarded keccakRcAtom.bytes] ∧
      st'.length = 29968 ∧ eb0.Matches bases (.init (bases 0) .full st') := by
  rcases extBufsMatch_cons_elim hM with ⟨c0, r0, rfl, h0, hRest⟩; rcases extBufsMatch_cons_elim hRest with ⟨c1, r1, rfl, h1, hNil⟩
  have := extBufsMatch_nil_elim hNil; subst this; rcases h0 with ⟨st', rfl, hl', hB', hCb', hCh', hSl'⟩; rcases h1 with ⟨rc', rfl, hL1, _, hRcCb, _⟩
  have hRcLen : rc' = keccakRcAtom.bytes := by
    have hEq := hRcCb keccakRcAtom.bytes 0 rc'.length rfl (by simp [rcExtBuf, allDisjoint])
    have hL1' : rc'.length = keccakRcAtom.bytes.length := hL1; rw [List.drop_zero, List.take_length, hL1', List.drop_zero, List.take_length] at hEq
    exact hEq
  subst hRcLen; rw [hLen0] at hl'
  exact ⟨st', by rw [hBase0, hDq0]; rfl, hl', ⟨st', by rw [hBase0, hDq0], by rw [hLen0]; exact hl', hB', hCb', hCh', hSl'⟩⟩
private theorem extEnvAllExact_append (xs ys : List ExtVal) :
    extEnvAllExact (xs ++ ys) = (extEnvAllExact xs && extEnvAllExact ys) := by
  induction xs with
  | nil => simp [extEnvAllExact]
  | cons x xs ih => simp [extEnvAllExact, ih, Bool.and_assoc]
private theorem extBuf_untouched_all {bases : Nat → BitVec 64} {eb : ExtBuf} {base : BitVec 64}
    {dq : Dfrac} {st0 st1 : List (BitVec 8)} (hM : eb.Matches bases (.init base dq st1)) (hCb : eb.constBytes = some st0)
    (hCl : eb.clobbered = []) (hL0 : st0.length = 29968) (hL1 : st1.length = 29968) :
    st1 = st0 := by
  have h := hM.get_untouched (qOff := 0) (qLen := 29968) hCb (by simp [hCl, allDisjoint])
  have h1 : st1.take 29968 = st1 := by rw [← hL1, List.take_length]
  have h0 : st0.take 29968 = st0 := by rw [← hL0, List.take_length]
  simp only [List.drop_zero] at h; rw [h1, h0] at h
  exact h
private theorem extVal_eval_ptr (bases : Nat → BitVec 64) (i off : Nat) :
    (ExtVal.ptr i off).eval bases = .int .w64 (bases i + BitVec.ofNat 64 off) := by
  simp only [ExtVal.eval]; split <;> simp_all
private theorem extBuf_untouched_of_all {bases : Nat → BitVec 64} {eb : ExtBuf} {base : BitVec 64}
    {dq : Dfrac} {st0 st1 : List (BitVec 8)} {keep : Nat → Nat → Bool} (hM : eb.Matches bases (.init base dq st1)) (hCb : eb.constBytes = some st0)
    (hSafe : ∀ p ∈ eb.clobbered, ∀ qOff qLen, keep qOff qLen = true → qOff + qLen ≤ p.1 ∨ p.1 + p.2 ≤ qOff) :
    ∀ qOff qLen, keep qOff qLen = true → (st1.drop qOff).take qLen = (st0.drop qOff).take qLen := by
  intro qOff qLen hK
  refine hM.get_untouched hCb ?_
  simp only [allDisjoint, List.all_eq_true, disjointRange_iff]; intro p hp; exact hSafe p hp qOff qLen hK
private theorem extBuf_untouched_range {bases : Nat → BitVec 64} {eb : ExtBuf} {base : BitVec 64}
    {dq : Dfrac} {st0 st1 : List (BitVec 8)} {lo hi : Nat} (hM : eb.Matches bases (.init base dq st1)) (hCb : eb.constBytes = some st0)
    (hIn : eb.clobbered.all (fun p => Nat.ble lo p.1 && Nat.ble (p.1 + p.2) hi) = true) :
    ∀ qOff qLen, (Nat.ble (qOff + qLen) lo || Nat.ble hi qOff) = true → (st1.drop qOff).take qLen = (st0.drop qOff).take qLen := by
  refine extBuf_untouched_of_all hM hCb fun p hp qOff qLen hK => ?_
  have hP := List.all_eq_true.mp hIn p hp; simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hP hK; omega
private meta partial def reduceExtSpine (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let ty ← Lean.Meta.whnf (← Lean.Meta.inferType e)
  let fnName := ty.getAppFn.constName?
  let isSpine :=
    fnName == some ``Option || fnName == some ``Prod || fnName == some ``List ||
    fnName == some ``ExtVal || fnName == some ``Val || fnName == some ``ExtBuf ||
    fnName == some ``WriteEntry || fnName == some ``MemW || fnName == some ``Nat ||
    fnName == some ``Bool
  if !isSpine then return e
  if fnName == some ``List then
    let mut cur := e
    let mut elems : Array (Lean.Expr × Lean.Expr × Lean.Expr) := #[]
    while true do
      let cur' ← Lean.Meta.whnf cur
      let fn := cur'.getAppFn
      let args := cur'.getAppArgs
      if fn.constName? == some ``List.cons && args.size == 3 then
        elems := elems.push (fn, args[0]!, ← reduceExtSpine args[1]!)
        cur := args[2]!
      else
        cur := cur'; break
    let mut acc := cur
    for (fn, tyArg, hd) in elems.reverse do
      acc := Lean.mkAppN fn #[tyArg, hd, acc]
    return acc
  let e' ← Lean.Meta.whnf e
  if fnName == some ``Nat || fnName == some ``MemW || fnName == some ``Bool then return e'
  let fn := e'.getAppFn
  let args := e'.getAppArgs
  match fn.constName? with
  | some ``Option.some =>
      if args.size == 2 then return Lean.mkAppN fn #[args[0]!, ← reduceExtSpine args[1]!]
      else return e'
  | some ``Prod.mk =>
      if args.size == 4 then
        return Lean.mkAppN fn #[args[0]!, args[1]!, ← reduceExtSpine args[2]!, ← reduceExtSpine args[3]!]
      else return e'
  | some ``ExtVal.val =>
      if args.size == 1 then return Lean.mkApp fn (← reduceExtSpine args[0]!) else return e'
  | some ``ExtVal.ptr =>
      if args.size == 2 then return Lean.mkAppN fn #[← reduceExtSpine args[0]!, ← reduceExtSpine args[1]!]
      else return e'
  | some ``ExtBuf.mk =>
      if args.size == 8 then
        return Lean.mkAppN fn #[← Lean.Meta.whnf args[0]!, ← reduceExtSpine args[1]!,
          ← Lean.Meta.whnf args[2]!, ← Lean.Meta.whnf args[3]!, ← reduceExtSpine args[4]!,
          ← Lean.Meta.whnf args[5]!, ← reduceExtSpine args[6]!, ← reduceExtSpine args[7]!]
      else return e'
  | some ``WriteEntry.mk =>
      if args.size == 3 then
        return Lean.mkAppN fn #[← reduceExtSpine args[0]!, ← reduceExtSpine args[1]!, ← reduceExtSpine args[2]!]
      else return e'
  | _ => return e'

local elab "reduce_ext_rhs" hId:ident : tactic => do
  Lean.Elab.Tactic.withMainContext do
    let lctx ← Lean.getLCtx
    let some decl := lctx.findFromUserName? hId.getId
      | Lean.throwError "reduce_ext_rhs: unknown hypothesis {hId}"
    let ty ← Lean.instantiateMVars decl.type
    let some (_, lhs, rhs) := ty.eq?
      | Lean.throwError "reduce_ext_rhs: hypothesis {hId} is not an equality"
    let rhs' ← withTheReader Lean.Core.Context (fun c => { c with maxRecDepth := 8192 })
      (reduceExtSpine rhs)
    let newTy ← Lean.Meta.mkEq lhs rhs'
    let goal ← Lean.Elab.Tactic.getMainGoal
    let (_, goal') ← goal.assertHypotheses #[{
      userName := hId.getId
      type := newTy
      value := Lean.mkFVar decl.fvarId
    }]
    let goal'' ← goal'.clear decl.fvarId
    Lean.Elab.Tactic.replaceMainGoal [goal'']

local elab "reduce_ext_rhs_let" hId:ident ebName:ident : tactic => do
  Lean.Elab.Tactic.withMainContext do
    let lctx ← Lean.getLCtx
    let some decl := lctx.findFromUserName? hId.getId
      | Lean.throwError "reduce_ext_rhs_let: unknown hypothesis {hId}"
    let ty ← Lean.instantiateMVars decl.type
    let some (_, lhs, rhs) := ty.eq?
      | Lean.throwError "reduce_ext_rhs_let: hypothesis {hId} is not an equality"
    let rhs' ← withTheReader Lean.Core.Context (fun c => { c with maxRecDepth := 8192 })
      (reduceExtSpine rhs)
    let goal ← Lean.Elab.Tactic.getMainGoal
    let (rhsFinal, goal1) ← do
      if rhs'.isAppOfArity ``Option.some 2 then
        let inner := rhs'.getArg! 1
        if inner.isAppOfArity ``Prod.mk 4 then
          let p2 := inner.getArg! 3
          if p2.isAppOfArity ``Prod.mk 4 then
            let bufs := p2.getArg! 3
            if bufs.isAppOfArity ``List.cons 3 then
              let eb0 := bufs.getArg! 1
              let (ebFv, g1) ← goal.let ebName.getId eb0 (some (Lean.mkConst ``ExtBuf))
              let bufs' := Lean.mkApp3 (bufs.getAppFn) (bufs.getArg! 0) (Lean.mkFVar ebFv) (bufs.getArg! 2)
              let p2' := Lean.mkApp4 (p2.getAppFn) (p2.getArg! 0) (p2.getArg! 1) (p2.getArg! 2) bufs'
              let inner' := Lean.mkApp4 (inner.getAppFn) (inner.getArg! 0) (inner.getArg! 1) (inner.getArg! 2) p2'
              let r' := Lean.mkApp2 (rhs'.getAppFn) (rhs'.getArg! 0) inner'
              pure (r', g1)
            else pure (rhs', goal)
          else pure (rhs', goal)
        else pure (rhs', goal)
      else pure (rhs', goal)
    let newTy ← goal1.withContext <| Lean.Meta.mkEq lhs rhsFinal
    let (_, goal') ← goal1.assertHypotheses #[{
      userName := hId.getId
      type := newTy
      value := Lean.mkFVar decl.fvarId
    }]
    let goal'' ← goal'.clear decl.fvarId
    Lean.Elab.Tactic.replaceMainGoal [goal'']

local elab "solve_eq_or_self" : tactic => do
  Lean.Elab.Tactic.withMainContext do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let ty ← Lean.instantiateMVars (← goal.getType)
    let some (_, lhs, rhs) := ty.eq?
      | Lean.throwError "solve_eq_or_self: goal is not an equality"
    let lhs' ← withTheReader Lean.Core.Context (fun c => { c with maxRecDepth := 8192 })
      (reduceExtSpine lhs)
    let rhs' ← withTheReader Lean.Core.Context (fun c => { c with maxRecDepth := 8192 })
      (reduceExtSpine rhs)
    let goal' ← goal.change (← Lean.Meta.mkEq lhs' rhs')
    Lean.Elab.Tactic.replaceMainGoal [goal']
    let isOr := fun e : Lean.Expr => e.isConstOf ``HOr.hOr || e.isConstOf ``BitVec.or
    if (lhs'.find? isOr).isSome || (rhs'.find? isOr).isSome then
      Lean.Elab.Tactic.evalTactic (← `(tactic| simp only [BitVec.or_self] <;> rfl))
    else
      Lean.Elab.Tactic.evalTactic (← `(tactic| rfl))

private meta partial def collectListSpine (e : Lean.Expr) : Lean.MetaM (Array Lean.Expr) := do
  let mut cur := e
  let mut out : Array Lean.Expr := #[]
  while true do
    let cur' ← Lean.Meta.whnf cur
    let fn := cur'.getAppFn
    let args := cur'.getAppArgs
    if fn.constName? == some ``List.cons && args.size == 3 then
      out := out.push args[1]!
      cur := args[2]!
    else
      break
  return out

private meta def mkNatListExpr (ns : Array Nat) : Lean.Expr :=
  ns.foldr (fun n tl => Lean.mkApp3 (Lean.mkConst ``List.cons [Lean.Level.zero]) (Lean.mkConst ``Nat) (Lean.mkNatLit n) tl)
    (Lean.mkApp (Lean.mkConst ``List.nil [Lean.Level.zero]) (Lean.mkConst ``Nat))
local elab "solve_ext_step" : tactic => do
  Lean.Elab.Tactic.withMainContext do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let ty ← Lean.instantiateMVars (← goal.getType)
    let some (_, lhs, rhs) := ty.eq?
      | Lean.throwError "solve_ext_step: goal is not an equality"
    let lhs' ← withTheReader Lean.Core.Context (fun c => { c with maxRecDepth := 8192 })
      (reduceExtSpine lhs)
    if !(← Lean.Meta.isDefEq lhs' rhs) then
      Lean.throwError "solve_ext_step: reduced LHS does not unify with RHS"
    goal.assign (← Lean.Meta.mkEqRefl lhs')
private theorem bases_pair {bases : Nat → BitVec 64} {eb0 eb1 : ExtBuf}
    (h0 : eb0.base = bases 0) (h1 : eb1.base = bases 1) :
    ∀ i eb, ([eb0, eb1] : List ExtBuf)[i]? = some eb → eb.base = bases i := by
  intro i eb hi; rcases i with _ | _ | _
  · cases hi; exact h0
  · cases hi; exact h1
  · cases hi
private theorem wpOps_ext_two {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {ops rest : List Op} {k : List Val → SepProp}
    {bases : Nat → BitVec 64} {stack : List (BitVec 8)} {R : SepProp} {senv senv' : List ExtVal} {eb0 eb0' : ExtBuf}
    (hB0 : bases 0 = ab 0) (hB1 : bases 1 = envCtx.symAddr 3) (hAlign : (ab 0).toNat % 16 = 0)
    (hEb0Base : eb0.base = ab 0) (_hEb0Dq : eb0.dq = .full) (_hEb0Len : eb0.len = 29968)
    (hEb0Match : eb0.Matches bases (.init (ab 0) .full stack)) (hEx0 : extEnvAllExact senv = true)
    (hStep : stepExtOpsFast ecfgGenKp (fun _ _ => none) allocaMapGenKpExt ops senv [eb0, rcExtBuf (envCtx.symAddr 3)] =
      some (senv', [eb0', rcExtBuf (envCtx.symAddr 3)]))
    (hEx1 : extEnvAllExact senv' = true) (hEb0'Base : eb0'.base = ab 0) (hEb0'Dq : eb0'.dq = .full) (hEb0'Len : eb0'.len = 29968)
    (hCont : ∀ st', st'.length = 29968 → eb0'.Matches bases (.init (ab 0) .full st') →
      (ptsTo (ab 0) .full st' ∗ ptsTo (envCtx.symAddr 3) .discarded keccakRcAtom.bytes ∗ R) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) rest (senv'.map (ExtVal.eval bases)) k) :
    (ptsTo (ab 0) .full stack ∗ ptsTo (envCtx.symAddr 3) .discarded keccakRcAtom.bytes ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) (ops ++ rest) (senv.map (ExtVal.eval bases)) k := by
  have hPair : ∀ st, (ptsTo (ab 0) .full st ∗ ptsTo (envCtx.symAddr 3) .discarded keccakRcAtom.bytes ∗ R) =
      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full st, .init (envCtx.symAddr 3) .discarded keccakRcAtom.bytes] ∗ R) := by
    intro st; rw [interpBufMem_pair_init]; sep_perm
  rw [hPair stack]
  refine wpOps_of_stepExtOpsFast (ecfg := ecfgGenKp) (bases := bases) (fun _ => by rw [hB0]; exact hAlign)
    (bases_pair (hEb0Base.trans hB0.symm) hB1.symm)
    (fun _ _ _ h => by cases h) (allocaMapGenKpExt_sound hB0) hEx0 hEx1 hStep
    (extBufsMatch_cons hEb0Match (extBufsMatch_cons (rcExtBuf_matches bases (envCtx.symAddr 3)) (extBufsMatch_nil bases)))
    fun m' hM' => ?_
  rcases extBufsMatch_two_extract (hEb0'Base.trans hB0.symm) hEb0'Dq hEb0'Len hM' with ⟨st', rfl, hLen', hM0'⟩; rw [hB0] at hM0' ⊢; rw [← hPair st']
  exact hCont st' hLen' hM0'
private theorem bufReaches_br_ext_two {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {blk nextBlk : BlockId} {bases : Nat → BitVec 64}
    {sargs nextSArgs : List ExtVal} {eb0 eb0' : ExtBuf} {stack : List (BitVec 8)}
    (hB0 : bases 0 = ab 0) (hB1 : bases 1 = symAddr 3) (hBlk : mlkemV5GenKp_l1.blocks[blk]? = some (genKpBlk blk))
    (hAlign : (ab 0).toNat % 16 = 0) (hEb0Base : eb0.base = ab 0) (hEb0Match : eb0.Matches bases (.init (ab 0) .full stack))
    (hEx0 : extEnvAllExact sargs = true)
    (hStep : stepExtBr ecfgGenKp symMapKeccakExt allocaMapGenKpExt (genKpBlk blk) sargs [eb0, rcExtBuf (symAddr 3)] =
      some (nextBlk, nextSArgs, [eb0', rcExtBuf (symAddr 3)]))
    (hEx1 : extEnvAllExact nextSArgs = true) (hEb0'Base : eb0'.base = ab 0) (hEb0'Dq : eb0'.dq = .full) (hEb0'Len : eb0'.len = 29968)
    (hNext : ∀ st', st'.length = 29968 → eb0'.Matches bases (.init (ab 0) .full st') →
      GenKpReach symAddr ab tls Stop rs nextBlk (nextSArgs.map (ExtVal.eval bases)) st') :
    GenKpReach symAddr ab tls Stop rs blk (sargs.map (ExtVal.eval bases)) stack := by
  refine bufReaches_br_of_stepExtOpsFast (ecfg := ecfgGenKp) (bases := bases) hBlk (fun _ => by rw [hB0]; exact hAlign)
    (bases_pair (hEb0Base.trans hB0.symm) hB1.symm)
    (symMapKeccakExt_sound hB1) (allocaMapGenKpExt_sound hB0) hEx0 hEx1 hStep
    (extBufsMatch_cons hEb0Match (extBufsMatch_cons (rcExtBuf_matches bases (symAddr 3)) (extBufsMatch_nil bases)))
    fun m' hM' => ?_
  rcases extBufsMatch_two_extract (hEb0'Base.trans hB0.symm) hEb0'Dq hEb0'Len hM' with ⟨st', rfl, hLen', hM0'⟩; rw [hB0] at hM0' ⊢
  exact hNext st' hLen' hM0'
private theorem bufReaches_condBr_ext_two {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {blk tb eb : BlockId} {bases : Nat → BitVec 64} {cv : ExtVal} {cond : Bool}
    {sargs tSArgs eSArgs : List ExtVal} {eb0 eb0' : ExtBuf} {stack : List (BitVec 8)}
    (hB0 : bases 0 = ab 0) (hB1 : bases 1 = symAddr 3) (hBlk : mlkemV5GenKp_l1.blocks[blk]? = some (genKpBlk blk))
    (hAlign : (ab 0).toNat % 16 = 0) (hEb0Base : eb0.base = ab 0) (hEb0Match : eb0.Matches bases (.init (ab 0) .full stack))
    (hEx0 : extEnvAllExact sargs = true)
    (hStep : stepExtCondBr ecfgGenKp symMapKeccakExt allocaMapGenKpExt (genKpBlk blk) sargs [eb0, rcExtBuf (symAddr 3)] =
      some (cv, tb, tSArgs, eb, eSArgs, [eb0', rcExtBuf (symAddr 3)]))
    (hExT : extEnvAllExact tSArgs = true) (hExE : extEnvAllExact eSArgs = true)
    (hCondEx : extValIsExact cv = true) (hCond : cv.eval bases = .bool cond)
    (hEb0'Base : eb0'.base = ab 0) (hEb0'Dq : eb0'.dq = .full) (hEb0'Len : eb0'.len = 29968)
    (hNext : ∀ st', st'.length = 29968 → eb0'.Matches bases (.init (ab 0) .full st') → if cond then
        GenKpReach symAddr ab tls Stop rs tb (tSArgs.map (ExtVal.eval bases)) st'
      else GenKpReach symAddr ab tls Stop rs eb (eSArgs.map (ExtVal.eval bases)) st') :
    GenKpReach symAddr ab tls Stop rs blk (sargs.map (ExtVal.eval bases)) stack := by
  refine bufReaches_condBr_of_stepExtOpsFast (ecfg := ecfgGenKp) (bases := bases) hBlk (fun _ => by rw [hB0]; exact hAlign)
    (bases_pair (hEb0Base.trans hB0.symm) hB1.symm)
    (symMapKeccakExt_sound hB1) (allocaMapGenKpExt_sound hB0) hEx0 hExT hExE hStep hCondEx hCond
    (extBufsMatch_cons hEb0Match (extBufsMatch_cons (rcExtBuf_matches bases (symAddr 3)) (extBufsMatch_nil bases)))
    fun m' hM' => ?_
  rcases extBufsMatch_two_extract (hEb0'Base.trans hB0.symm) hEb0'Dq hEb0'Len hM' with ⟨st', rfl, hLen', hM0'⟩; rw [hB0] at hM0' ⊢
  exact hNext st' hLen' hM0'
private theorem bufReaches_chain_ext_two {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {n : Nat} {blk blk' : BlockId} {bases : Nat → BitVec 64}
    {sargs sargs' : List ExtVal} {eb0 eb0' : ExtBuf} {stack : List (BitVec 8)}
    (hB0 : bases 0 = ab 0) (hB1 : bases 1 = symAddr 3) (hAlign : (ab 0).toNat % 16 = 0)
    (hEb0Base : eb0.base = ab 0) (hEb0Match : eb0.Matches bases (.init (ab 0) .full stack)) (hEx0 : extEnvAllExact sargs = true)
    (hChain : runExtBrChain ecfgGenKp mlkemV5GenKp_l1 symMapKeccakExt allocaMapGenKpExt n blk sargs [eb0, rcExtBuf (symAddr 3)] =
      some (blk', sargs', [eb0', rcExtBuf (symAddr 3)]))
    (hEx1 : extEnvAllExact sargs' = true) (hEb0'Base : eb0'.base = ab 0) (hEb0'Dq : eb0'.dq = .full) (hEb0'Len : eb0'.len = 29968)
    (hNext : ∀ st', st'.length = 29968 → eb0'.Matches bases (.init (ab 0) .full st') →
      BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop blk' (sargs'.map (ExtVal.eval bases)) rs
        [.init (ab 0) .full st', .init (symAddr 3) .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    GenKpReach symAddr ab tls Stop rs blk (sargs.map (ExtVal.eval bases)) stack := by
  refine bufReaches_runExtBrChain_rel (ecfg := ecfgGenKp) (bases := bases)
    (fun _ => by rw [hB0]; exact hAlign) (symMapKeccakExt_sound hB1) (allocaMapGenKpExt_sound hB0) n
    (bases_pair (hEb0Base.trans hB0.symm) hB1.symm)
    hChain (MlKemV5SymEngine.extEnvMatches_map_eval hEx0)
    (extBufsMatch_cons hEb0Match (extBufsMatch_cons (rcExtBuf_matches bases (symAddr 3)) (extBufsMatch_nil bases)))
    fun args' m' hArgs' hM' => ?_
  rw [MlKemV5SymEngine.extEnvMatches_eq_map_eval hEx1 hArgs']
  rcases extBufsMatch_two_extract (hEb0'Base.trans hB0.symm) hEb0'Dq hEb0'Len hM' with ⟨st', rfl, hLen', hM0'⟩; rw [hB0] at hM0' ⊢
  exact hNext st' hLen' hM0'
private theorem bufReaches_condBr_log_two {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {blk tb eb : BlockId} {condVar : VarId} {tVars eVars : List VarId}
    {bases : Nat → BitVec 64} {cond : Bool} {rd : Nat → MemW → Nat → Option ExtVal}
    {sargs senv' : List ExtVal} {wlog' : List WriteEntry} {stack : List (BitVec 8)} (hB0 : bases 0 = ab 0)
    (hBlk : mlkemV5GenKp_l1.blocks[blk]? = some (genKpBlk blk)) (hTerm : (genKpBlk blk).term = .condBr condVar tb tVars eb eVars)
    (hAlign : (ab 0).toNat % 16 = 0) (hLen : stack.length = 29968) (hRd0 : ∀ w off ev, rd 0 w off = some ev → off + w.bytes ≤ 29968 ∧
      Val.decodeLE w ((stack.drop off).take w.bytes) = ev.eval bases)
    (hRdTail : ∀ bi w off ev, rd (bi + 1) w off = some ev → False) (hEx0 : extEnvAllExact sargs.reverse = true)
    (hStep : stepLogOpsFast ecfgGenKp 29968 (fun _ _ => none) allocaMapGenKpExt rd (genKpBlk blk).ops sargs.reverse [] = some (senv', wlog'))
    (hCond : (extEnvGet senv' condVar).eval bases = .bool cond)
    (hNext : wlogValid 29968 wlog' = true →
      let st' := applyWritesRev bases stack wlog'
      if cond then GenKpReach symAddr ab tls Stop rs tb ((tVars.map (extEnvGet senv')).map (ExtVal.eval bases)) st'
      else GenKpReach symAddr ab tls Stop rs eb ((eVars.map (extEnvGet senv')).map (ExtVal.eval bases)) st') :
    GenKpReach symAddr ab tls Stop rs blk (sargs.map (ExtVal.eval bases)) stack := by
  have hOpsEq : (promoteBlock Mem2RegPlan.empty blk (genKpBlk blk)).ops =
      (genKpBlk blk).ops.map .orig ++ [] := by simp [promoteBlock, promoteOps_empty]
  refine BufReaches.step_blk_eq hBlk hOpsEq ?_
  rw [← List.map_reverse]; have hB0Init : ([.init (ab 0) .full stack, .init (symAddr 3) .discarded keccakRcAtom.bytes] : BufMem) =
      .init (bases 0) .full (applyWritesRev bases stack []) :: [.init (symAddr 3) .discarded keccakRcAtom.bytes] := by
    rw [hB0]; rfl
  rw [hB0Init]
  refine bufFuncMReaches_of_stepLogOpsFast (ecfg := ecfgGenKp) (stackLen := 29968) (bases := bases)
    (fun _ => by rw [hB0]; exact hAlign) hLen (by decide)
    (fun _ _ _ h => by cases h) (allocaMapGenKpExt_sound hB0) hRd0
    (fun bi w off ev h => False.elim (hRdTail bi w off ev h)) hEx0 rfl hStep fun hVal' => ?_
  simp only [evalPromotedOps, evalPromotedTerm, hTerm]
  have hC : (envGet (senv'.map (ExtVal.eval bases)) condVar).asBool = cond := by rw [extEnvGet_eval, hCond]
  have hET : envGetList (senv'.map (ExtVal.eval bases)) tVars = (tVars.map (extEnvGet senv')).map (ExtVal.eval bases) := by
    simp only [envGetList, List.map_map]; exact List.map_congr_left fun v _ => extEnvGet_eval bases senv' v
  have hEE : envGetList (senv'.map (ExtVal.eval bases)) eVars = (eVars.map (extEnvGet senv')).map (ExtVal.eval bases) := by
    simp only [envGetList, List.map_map]; exact List.map_congr_left fun v _ => extEnvGet_eval bases senv' v
  rw [hC, hET, hEE, hB0]
  cases cond
  · exact BufFuncMReaches.ret (by simpa using hNext hVal')
  · exact BufFuncMReaches.ret (by simpa using hNext hVal')
private theorem wlog_extract_at {bases : Nat → BitVec 64} {stack : List (BitVec 8)} {off : Nat} {w : MemW} {ev : ExtVal} :
    ∀ {wlog : List WriteEntry}, stack.length = 29968 → wlogValid 29968 wlog = true →
      (wlog.find? (fun e => Nat.beq e.off off && (e.w == w)) = some { off := off, w := w, sval := ev }) →
      wlogDisjoint off w.bytes (wlog.takeWhile (fun e => !(Nat.beq e.off off && (e.w == w)))) = true →
      ((applyWritesRev bases stack wlog).drop off).take w.bytes = Val.encodeLE w (ev.eval bases) := by
  intro wlog hLen hVal hFind hDisj
  induction wlog with
  | nil => cases hFind
  | cons e rest ih =>
      simp only [wlogValid, List.all_cons, Bool.and_eq_true, Nat.ble_eq] at hVal; simp only [List.find?] at hFind
      cases hC : (Nat.beq e.off off && (e.w == w))
      · rw [hC] at hFind
        have hTW : ((e :: rest).takeWhile fun e => !(Nat.beq e.off off && (e.w == w))) =
            e :: rest.takeWhile (fun e => !(Nat.beq e.off off && (e.w == w))) := by
          simp [List.takeWhile, hC]
        rw [hTW, wlogDisjoint, List.all_cons, Bool.and_eq_true] at hDisj
        have hRL := applyWritesRev_length bases stack rest (by rw [hLen]; exact hVal.2)
        have hD := (disjointRange_iff off w.bytes e.off e.w.bytes).mp hDisj.1
        rw [applyWritesRev, updateBytes_slice_disjoint (by rw [Val.encodeLE_length, hRL, hLen]; exact hVal.1.1)
          (by rw [Val.encodeLE_length]; exact hD)]
        exact ih hVal.2 hFind hDisj.2
      · rw [hC] at hFind; cases hFind
        have hRL := applyWritesRev_length bases stack rest (by rw [hLen]; exact hVal.2)
        have hS := updateBytes_slice_eq (bs := applyWritesRev bases stack rest) (patch := Val.encodeLE w (ev.eval bases)) (off := off)
          (by rw [Val.encodeLE_length, hRL, hLen]; exact hVal.1.1)
        simpa only [applyWritesRev, Val.encodeLE_length] using hS
private theorem extBuf_get_slotPtr {bases : Nat → BitVec 64} {eb : ExtBuf}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off idx tgt : Nat} (hM : eb.Matches bases (.init base dq bs))
    (hLk : lookupSlot off .w64 eb.slots = some (.ptr idx tgt)) :
    (bs.drop off).take 8 = Val.encodeLE .w64 (.int .w64 (bases idx + BitVec.ofNat 64 tgt)) := by
  have hM' : ({ eb with slots := (off, .w64, .val (.int .w64 (bases idx + BitVec.ofNat 64 tgt))) :: eb.slots }).Matches
      bases (.init base dq bs) := by
    rcases hM with ⟨bs', hC, hLen, hB, hCb, hCh, hSl⟩
    cases hC
    refine ⟨bs, rfl, hLen, hB, hCb, hCh, fun o w ev hm => ?_⟩
    rcases List.mem_cons.mp hm with hHd | hTl
    · cases hHd
      rcases hSl off .w64 (.ptr idx tgt) (MlKemV5SymEngine.lookupSlot_mem hLk) with ⟨hRng, hEv⟩
      exact ⟨hRng, hEv⟩
    · exact hSl o w ev hTl
  exact (hM'.get_slot64 (off := off) (by simp only [lookupSlot, Nat.beq_eq.mpr rfl, beq_self_eq_true, Bool.and_self, ↓reduceIte])).2
private theorem extBuf_get_slot8 {bases : Nat → BitVec 64} {eb : ExtBuf}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {v : BitVec 8} (hM : eb.Matches bases (.init base dq bs))
    (hLk : lookupSlot off .w8 eb.slots = some (.val (.int .w8 v))) :
    (bs.drop off).take 1 = [v] := by
  rcases hM with ⟨bs', hC, hLen, _, _, _, hSl⟩
  cases hC
  rcases hSl off .w8 (.val (.int .w8 v)) (MlKemV5SymEngine.lookupSlot_mem hLk) with ⟨hRng, hDec⟩; have hRng1 : off + 1 ≤ eb.len := hRng
  have hL : ((bs.drop off).take 1).length = 1 := by simp [hLen]; omega
  cases hSl' : (bs.drop off).take 1 with
  | nil => simp [hSl'] at hL
  | cons b rest =>
    cases rest with
    | cons _ _ => simp [hSl'] at hL
    | nil =>
      rw [hSl'] at hDec; change Val.decodeLE .w8 [b] = .int .w8 v at hDec
      simp only [Val.decodeLE, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, Val.int.injEq, heq_eq_eq, true_and] at hDec
      subst hDec; rfl
private theorem envGetList_extVal_eval (bases : Nat → BitVec 64) (senv : List ExtVal) (vars : List VarId) :
    envGetList (senv.map (ExtVal.eval bases)) vars = (vars.map (extEnvGet senv)).map (ExtVal.eval bases) := by
  simp only [envGetList, List.map_map]
  exact List.map_congr_left fun v _ => extEnvGet_eval bases senv v

/-! ## 3. Phase 1A (`b0 → b1 → b2 → b4`): Uninit Prologue, Stack Init, and `G(seed[0..32) ‖ 3)` -/

private theorem entails_of_eq {P Q : SepProp} (h : P = Q) : P ⊢ Q :=
  h ▸ AtomSep.Entails.refl P
private theorem bupd_sep_r {P P' Q : SepProp} (h : P ⊢ |==> P') :
    (P ∗ Q) ⊢ |==> (P' ∗ Q) :=
  ProofLib.Arm64.V5.bupd_sep_pair h (arm64V4Arch.logic.bupd_intro Q)
private theorem wpOps_call_bupd_pre_arm64 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P F : SepProp} {spec : V4CallSpec SepProp} (hCall : envCtx.calls sym cc
      { spec with pre := fun args => |==> spec.pre args })
    (hPre : P ⊢ (|==> spec.pre (envGetList env argVars)) ∗ F)
    (hCont : ∀ rets : List Val, (F ∗ spec.post (envGetList env argVars) rets) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) rest (rets.reverse ++ env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k := by
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule (A := arm64V4Arch) envCtx cfg ab (fun o _ => onExit o)
    (spec := { spec with pre := fun args => |==> spec.pre args })
    hCall hPre fun rets => ?_
  have hSw : (spec.post (envGetList env argVars) rets ∗ F) = (F ∗ spec.post (envGetList env argVars) rets) := by sep_perm
  exact AtomSep.Entails.trans (entails_of_eq hSw) (hCont rets)
private theorem segs_wf_append {a b : List StackSeg}
    (ha : ∀ s ∈ a, s.wf) (hb : ∀ s ∈ b, s.wf) : ∀ s ∈ a ++ b, s.wf := by
  intro s hs; rcases List.mem_append.mp hs with h | h
  · exact ha s h
  · exact hb s h
private theorem partitionSegs_wf (lo hi : Nat) {segs : List StackSeg} (hWf : ∀ s ∈ segs, s.wf) :
    let p := partitionSegs lo hi segs
    (∀ s ∈ p.1, s.wf) ∧ (∀ s ∈ p.2.1, s.wf) ∧ (∀ s ∈ p.2.2, s.wf) := by
  dsimp only; have hAll : ∀ s ∈ (partitionSegs lo hi segs).1 ++ (partitionSegs lo hi segs).2.1 ++ (partitionSegs lo hi segs).2.2, s.wf := by
    rw [partitionSegs_eq]
    exact splitSegAt_wf hi (splitSegAt_wf lo hWf)
  refine ⟨fun s hs => hAll s (List.mem_append_left _ (List.mem_append_left _ hs)),
          fun s hs => hAll s (List.mem_append_left _ (List.mem_append_right _ hs)),
          fun s hs => hAll s (List.mem_append_right _ hs)⟩
private def replaceMemsetSegs (lo len : Nat) (segs : List StackSeg) : List StackSeg :=
  match partitionSegs lo (lo + len) segs with
  | (pre, _, post) => pre ++ [.zero lo len] ++ post
private def replaceMemcpyZeroSegs (dstLo srcLo len : Nat) (srcOnRight : Bool)
    (segs : List StackSeg) : List StackSeg :=
  match partitionSegs dstLo (dstLo + len) segs with
  | (preD, _, postD) =>
      let segD := StackSeg.zero dstLo len
      let segS := StackSeg.zero srcLo len
      if srcOnRight then
        match partitionSegs srcLo (srcLo + len) postD with
        | (preS, _, postS) => preD ++ [segD] ++ preS ++ [segS] ++ postS
      else
        match partitionSegs srcLo (srcLo + len) preD with
        | (preS, _, postS) => preS ++ [segS] ++ postS ++ [segD] ++ postD
private def lookupInitSeg (off len : Nat) : List StackSeg → Option (List (BitVec 8))
  | [] => none
  | .uninit _ _ :: rest => lookupInitSeg off len rest
  | .zero _ _ :: rest => lookupInitSeg off len rest
  | .init sOff sLen bs :: rest => if Nat.beq sOff off && Nat.beq sLen len then some bs else lookupInitSeg off len rest
private theorem stackMatchesSegs_of_lookup {stack : List (BitVec 8)} {off len : Nat} {bs : List (BitVec 8)} :
    ∀ (segs : List StackSeg), stackMatchesSegs 0 stack segs → lookupInitSeg off len segs = some bs → (stack.drop off).take len = bs
  | [], _, hLk => by cases hLk
  | .uninit _ _ :: rest, hM, hLk => stackMatchesSegs_of_lookup rest hM hLk
  | .zero _ _ :: rest, hM, hLk => stackMatchesSegs_of_lookup rest hM.2 hLk
  | .init sOff sLen sBs :: rest, hM, hLk => by
      simp only [lookupInitSeg] at hLk; split at hLk
      · rename_i hC
        simp only [Bool.and_eq_true, Nat.beq_eq] at hC; rcases hC with ⟨rfl, rfl⟩; injection hLk with hEq; subst hEq
        simpa only [Nat.sub_zero] using hM.1
      · exact stackMatchesSegs_of_lookup rest hM.2 hLk
private theorem stepUninitMemset {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {dstVar valVar lenVar : VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {segs : List StackSeg} {R : SepProp}
    (lo len : Nat) (hBase : (ab 0).toNat + 29968 ≤ 2 ^ 64) (hHi : lo + len ≤ 29968) (hCall : envCtx.calls 0 1
      { memsetUninitV4Spec 1 with pre := fun args => |==> (memsetUninitV4Spec 1).pre args })
    (hWf : ∀ s ∈ segs, s.wf)
    (hContig : segsContig lo (partitionSegs lo (lo + len) segs).2.1 (lo + len))
    (hDst : envGet env dstVar = .int .w64 (ab 0 + BitVec.ofNat 64 lo)) (hVal : envGet env valVar = .int .w64 0#64)
    (hLen : envGet env lenVar = .int .w64 (BitVec.ofNat 64 len))
    (hCont :
      let segs' := replaceMemsetSegs lo len segs
      (∀ s ∈ segs', s.wf) →
      (interpStackSegs (ab 0) segs' ∗ R) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) rest
          (.int .w64 (ab 0 + BitVec.ofNat 64 lo) :: env) k) :
    (interpStackSegs (ab 0) segs ∗ R) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o)
        (.call 0 1 [dstVar, valVar, lenVar] :: rest) env k := by
  dsimp only [replaceMemsetSegs] at hCont
  let p := partitionSegs lo (lo + len) segs
  have hPart := partitionSegs_interp (ab 0) lo (lo + len) hWf; have hWfP := partitionSegs_wf lo (lo + len) hWf
  have hArgs : envGetList env [dstVar, valVar, lenVar] =
      [.int .w64 (ab 0 + BitVec.ofNat 64 lo), .int .w64 0#64, .int .w64 (BitVec.ofNat 64 len)] := by
    simp only [envGetList, List.map_cons, List.map_nil, hDst, hVal, hLen]
  have hToNatLen : (BitVec.ofNat 64 len).toNat = len := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hToNatDst : (ab 0 + BitVec.ofNat 64 lo).toNat + len ≤ 2 ^ 64 := bv64_add_toNat_le hBase hHi
  have hMidU : interpStackSegs (ab 0) p.2.1 ⊢ |==> ptsToUninit (ab 0 + BitVec.ofNat 64 lo) len := by
    have h1 := interpStackSegs_to_uninit (ab 0) hContig (by omega); simpa only [Nat.add_sub_cancel_left] using h1
  refine wpOps_call_bupd_pre_arm64 (spec := memsetUninitV4Spec 1) (F := (interpStackSegs (ab 0) p.1 ∗ interpStackSegs (ab 0) p.2.2) ∗ R) hCall ?_ ?_
  · rw [hArgs]
    refine AtomSep.Entails.trans (entails_of_eq
      (Q := interpStackSegs (ab 0) p.2.1 ∗ ((interpStackSegs (ab 0) p.1 ∗ interpStackSegs (ab 0) p.2.2) ∗ R))
      (by rw [hPart]; sep_perm)) ?_
    refine arm64V4Arch.logic.sepConj_mono (AtomSep.Entails.trans hMidU (arm64V4Arch.logic.bupd_mono ?_)) (AtomSep.Entails.refl _)
    simp only [memsetUninitV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64, hToNatLen]
    exact arm64V4Arch.logic.pure_sepConj_intro_left hToNatDst (AtomSep.Entails.refl _)
  · intro retVals
    rw [hArgs]; simp only [memsetUninitV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64, hToNatLen]
    have hTr0 : (0#64 : BitVec 64).truncate 8 = 0#8 := rfl; rw [hTr0]
    have hPure : (((interpStackSegs (ab 0) p.1 ∗ interpStackSegs (ab 0) p.2.2) ∗ R) ∗
        (ptsTo (ab 0 + BitVec.ofNat 64 lo) .full (List.replicate len 0#8) ∗ ⌜retVals = [.int .w64 (ab 0 + BitVec.ofNat 64 lo)]⌝)) =
        (⌜retVals = [.int .w64 (ab 0 + BitVec.ofNat 64 lo)]⌝ ∗ (interpStackSegs (ab 0) (p.1 ++ [.zero lo len] ++ p.2.2) ∗ R)) := by
      simp only [interpStackSegs_append, interpStackSegs, StackSeg.interp, AtomSep.sepConj_emp]; sep_perm
    rw [hPure]
    refine arm64V4Arch.logic.pure_sepConj_elim_left fun hRet => ?_
    rw [hRet]; simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
    exact hCont (segs_wf_append (segs_wf_append hWfP.1 fun s hs => by
      simp only [List.mem_singleton] at hs; subst hs
      exact show len ≤ 2 ^ 64 by omega) hWfP.2.2)
private theorem stepUninitMemcpyZero {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {dstVar srcVar lenVar : VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {segs : List StackSeg} {R : SepProp} (dstLo srcLo len : Nat) (hBase : (ab 0).toNat + 29968 ≤ 2 ^ 64)
    (hDstHi : dstLo + len ≤ 29968) (hSrcHi : srcLo + len ≤ 29968) (hCall : envCtx.calls 1 1
      { memcpyUninitV4Spec 1 .full (List.replicate len 0#8) with
        pre := fun args => |==> (memcpyUninitV4Spec 1 .full (List.replicate len 0#8)).pre args })
    (hWf : ∀ s ∈ segs, s.wf) (srcOnRight : Bool)
    (hContigD : segsContig dstLo (partitionSegs dstLo (dstLo + len) segs).2.1 (dstLo + len)) (hZeroS :
      let pd := partitionSegs dstLo (dstLo + len) segs
      let ps := partitionSegs srcLo (srcLo + len) (if srcOnRight then pd.2.2 else pd.1)
      allInitZero srcLo ps.2.1 (srcLo + len))
    (hDst : envGet env dstVar = .int .w64 (ab 0 + BitVec.ofNat 64 dstLo)) (hSrc : envGet env srcVar = .int .w64 (ab 0 + BitVec.ofNat 64 srcLo))
    (hLen : envGet env lenVar = .int .w64 (BitVec.ofNat 64 len))
    (hCont :
      let segs' := replaceMemcpyZeroSegs dstLo srcLo len srcOnRight segs
      (∀ s ∈ segs', s.wf) →
      (interpStackSegs (ab 0) segs' ∗ R) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) rest
          (.int .w64 (ab 0 + BitVec.ofNat 64 dstLo) :: env) k) :
    (interpStackSegs (ab 0) segs ∗ R) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o)
        (.call 1 1 [dstVar, srcVar, lenVar] :: rest) env k := by
  dsimp only [replaceMemcpyZeroSegs] at hZeroS hCont
  let pd := partitionSegs dstLo (dstLo + len) segs
  let side := if srcOnRight then pd.2.2 else pd.1
  let other := if srcOnRight then pd.1 else pd.2.2
  let ps := partitionSegs srcLo (srcLo + len) side
  have hPartD := partitionSegs_interp (ab 0) dstLo (dstLo + len) hWf; have hWfD := partitionSegs_wf dstLo (dstLo + len) hWf
  have hWfSide : ∀ s ∈ side, s.wf := by
    cases srcOnRight <;> [exact hWfD.1; exact hWfD.2.2]
  have hWfOther : ∀ s ∈ other, s.wf := by
    cases srcOnRight <;> [exact hWfD.2.2; exact hWfD.1]
  have hPartS := partitionSegs_interp (ab 0) srcLo (srcLo + len) hWfSide; have hWfS := partitionSegs_wf srcLo (srcLo + len) hWfSide
  have hArgs : envGetList env [dstVar, srcVar, lenVar] = [.int .w64 (ab 0 + BitVec.ofNat 64 dstLo), .int .w64 (ab 0 + BitVec.ofNat 64 srcLo),
       .int .w64 (BitVec.ofNat 64 len)] := by
    simp only [envGetList, List.map_cons, List.map_nil, hDst, hSrc, hLen]
  have hToNatLen : (BitVec.ofNat 64 len).toNat = len := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hToNatDst : (ab 0 + BitVec.ofNat 64 dstLo).toNat + len ≤ 2 ^ 64 := bv64_add_toNat_le hBase hDstHi
  have hToNatSrc : (ab 0 + BitVec.ofNat 64 srcLo).toNat + len ≤ 2 ^ 64 := bv64_add_toNat_le hBase hSrcHi
  have hMidU : interpStackSegs (ab 0) pd.2.1 ⊢ |==> ptsToUninit (ab 0 + BitVec.ofNat 64 dstLo) len := by
    have h1 := interpStackSegs_to_uninit (ab 0) hContigD (by omega); simpa only [Nat.add_sub_cancel_left] using h1
  have hSrcZ : interpStackSegs (ab 0) ps.2.1 = ptsTo (ab 0 + BitVec.ofNat 64 srcLo) .full (List.replicate len 0#8) := by
    have h1 := interpStackSegs_allInitZero (ab 0) hZeroS (by omega); simpa only [Nat.add_sub_cancel_left] using h1
  have hSplitAll : (interpStackSegs (ab 0) segs ∗ R) = (interpStackSegs (ab 0) pd.2.1 ∗
        (ptsTo (ab 0 + BitVec.ofNat 64 srcLo) .full (List.replicate len 0#8) ∗
         ((interpStackSegs (ab 0) other ∗ interpStackSegs (ab 0) ps.1 ∗ interpStackSegs (ab 0) ps.2.2) ∗ R))) := by
    rw [hPartD]
    cases hSide : srcOnRight
    · have hEqSide : side = pd.1 := by simp [side, hSide]
      have hEqOther : other = pd.2.2 := by simp [other, hSide]
      rw [hEqOther, ← hEqSide, hPartS, hSrcZ]; sep_perm
    · have hEqSide : side = pd.2.2 := by simp [side, hSide]
      have hEqOther : other = pd.1 := by simp [other, hSide]
      rw [hEqOther, ← hEqSide, hPartS, hSrcZ]; sep_perm
  refine wpOps_call_bupd_pre_arm64 (spec := memcpyUninitV4Spec 1 .full (List.replicate len 0#8))
    (F := (interpStackSegs (ab 0) other ∗ interpStackSegs (ab 0) ps.1 ∗ interpStackSegs (ab 0) ps.2.2) ∗ R)
    hCall ?_ ?_
  · rw [hSplitAll, hArgs]
    have hSw : (interpStackSegs (ab 0) pd.2.1 ∗ (ptsTo (ab 0 + BitVec.ofNat 64 srcLo) .full (List.replicate len 0#8) ∗
         ((interpStackSegs (ab 0) other ∗ interpStackSegs (ab 0) ps.1 ∗ interpStackSegs (ab 0) ps.2.2) ∗ R))) =
        ((interpStackSegs (ab 0) pd.2.1 ∗ ptsTo (ab 0 + BitVec.ofNat 64 srcLo) .full (List.replicate len 0#8)) ∗
         ((interpStackSegs (ab 0) other ∗ interpStackSegs (ab 0) ps.1 ∗ interpStackSegs (ab 0) ps.2.2) ∗ R)) := by
      sep_perm
    rw [hSw]
    refine arm64V4Arch.logic.sepConj_mono ?_ (AtomSep.Entails.refl _)
    refine AtomSep.Entails.trans (bupd_sep_r hMidU) (arm64V4Arch.logic.bupd_mono ?_)
    simp only [memcpyUninitV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64, hToNatLen]
    exact arm64V4Arch.logic.pure_sepConj_intro_left ⟨List.length_replicate, hToNatDst, hToNatSrc⟩ (AtomSep.Entails.refl _)
  · intro retVals
    rw [hArgs]; simp only [memcpyUninitV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64]; have hWfSeg : ∀ o, o + len ≤ 29968 →
        (StackSeg.zero o len).wf := fun _ _ => by show len ≤ 2 ^ 64; omega
    have hSegD : ∀ s ∈ [StackSeg.zero dstLo len], s.wf := by intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact hWfSeg dstLo hDstHi
    have hSegS : ∀ s ∈ [StackSeg.zero srcLo len], s.wf := by intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact hWfSeg srcLo hSrcHi
    cases srcOnRight
    · dsimp only [side, other, Bool.false_eq_true, ↓reduceIte] at hWfOther hWfS hCont ⊢
      refine AtomSep.Entails.trans (entails_of_eq (Q := ⌜retVals = [.int .w64 (ab 0 + BitVec.ofNat 64 dstLo)]⌝ ∗ (interpStackSegs (ab 0) (ps.1 ++ [.zero srcLo len] ++ ps.2.2 ++ [.zero dstLo len] ++ pd.2.2) ∗ R))
        (by simp only [interpStackSegs_append, interpStackSegs, StackSeg.interp, AtomSep.sepConj_emp]; sep_perm))
        (arm64V4Arch.logic.pure_sepConj_elim_left fun hRet => ?_)
      subst hRet; simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
      exact hCont (segs_wf_append (segs_wf_append (segs_wf_append (segs_wf_append hWfS.1 hSegS) hWfS.2.2) hSegD) hWfOther)
    · dsimp only [side, other, ↓reduceIte] at hWfOther hWfS hCont ⊢
      refine AtomSep.Entails.trans (entails_of_eq (Q := ⌜retVals = [.int .w64 (ab 0 + BitVec.ofNat 64 dstLo)]⌝ ∗ (interpStackSegs (ab 0) (pd.1 ++ [.zero dstLo len] ++ ps.1 ++ [.zero srcLo len] ++ ps.2.2) ∗ R))
        (by simp only [interpStackSegs_append, interpStackSegs, StackSeg.interp, AtomSep.sepConj_emp]; sep_perm))
        (arm64V4Arch.logic.pure_sepConj_elim_left fun hRet => ?_)
      subst hRet; simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
      exact hCont (segs_wf_append (segs_wf_append (segs_wf_append (segs_wf_append hWfOther hSegD) hWfS.1) hSegS) hWfS.2.2)
private theorem sha3_512List_length (msg : List (BitVec 8)) : (sha3_512List msg).length = 64 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs.sha3_512List_length msg

/-- Stack-frame invariant upon entering `b4` at the end of Phase 1A (`b0 → b1 → b2 → b4`). -/
private structure Phase1AStack (ab0 seedPtr outPtr : BitVec 64)
    (seed : List.Vector (BitVec 8) 64) (stack : List (BitVec 8)) : Prop where
  len : stack.length = 29968
  rho : stack.take 32 = (sha3_512List (seed.toList.take 32 ++ [3#8])).take 32
  seedPtrSlot : (stack.drop 40).take 8 = leBytes64 seedPtr
  outPtrSlot : (stack.drop 48).take 8 = leBytes64 outPtr
  aMatPtrSlot : (stack.drop 56).take 8 = leBytes64 (ab0 + 3792#64)
  slot64 : (stack.drop 64).take 8 = leBytes64 (ab0 + 17440#64)
  slot72 : (stack.drop 72).take 8 = leBytes64 (ab0 + 28152#64)
  slot80 : (stack.drop 80).take 16 = leBytes128 cstC10Val
  slot96 : (stack.drop 96).take 16 = leBytes128 cstC00Val
  slot112 : (stack.drop 112).take 16 = leBytes128 cstBf0Val
  slot136 : (stack.drop 136).take 8 = leBytes64 (ab0 + 27899#64)
  slot144 : (stack.drop 144).take 8 = leBytes64 (ab0 + 10043#64)
  slot152 : (stack.drop 152).take 8 = leBytes64 (ab0 + 11336#64)
  slot160 : (stack.drop 160).take 8 = leBytes64 (ab0 + 10296#64)
  slot168 : (stack.drop 168).take 8 = leBytes64 (ab0 + 8464#64)
  slot384 : (stack.drop 384).take 16 = leBytes128 cstBe0Val
  rhoDup3 : (stack.drop 400).take 16 = leBytes128 (rhoDupVec ((sha3_512List (seed.toList.take 32 ++ [3#8])).take 32) 3)
  rhoDup2 : (stack.drop 416).take 16 = leBytes128 (rhoDupVec ((sha3_512List (seed.toList.take 32 ++ [3#8])).take 32) 2)
  rhoDup1 : (stack.drop 432).take 16 = leBytes128 (rhoDupVec ((sha3_512List (seed.toList.take 32 ++ [3#8])).take 32) 1)
  rhoDup0 : (stack.drop 448).take 16 = leBytes128 (rhoDupVec ((sha3_512List (seed.toList.take 32 ++ [3#8])).take 32) 0)
  sigma : (stack.drop 29456).take 32 = ((sha3_512List (seed.toList.take 32 ++ [3#8])).drop 32).take 32
private def b4Args (ab0 rcAddr : BitVec 64) (col : Nat) : List Val :=
  [.int .w64 (BitVec.ofNat 64 col), .int .w64 (ab0 + 27899#64), .int .w64 (ab0 + 28152#64), .int .w64 544#64, .int .w64 256#64,
   .int .w64 (ab0 + 27888#64), .int .w64 (ab0 + 30032#64), .int .w64 (ab0 + 29072#64), .int .w64 (ab0 + 17424#64),
   .int .w64 (ab0 + 8464#64), .int .w64 rcAddr]
private def checkSegsContig (lo : Nat) : List StackSeg → Nat → Bool
  | [], hi => Nat.beq lo hi
  | .uninit sOff sLen :: rest, hi => Nat.beq sOff lo && checkSegsContig (lo + sLen) rest hi
  | .zero sOff sLen :: rest, hi => Nat.beq sOff lo && checkSegsContig (lo + sLen) rest hi
  | .init sOff sLen _ :: rest, hi => Nat.beq sOff lo && checkSegsContig (lo + sLen) rest hi
private theorem segsContig_of_check :
    ∀ {lo hi : Nat} {segs : List StackSeg}, (∀ s ∈ segs, s.wf) → checkSegsContig lo segs hi = true → segsContig lo segs hi
  | lo, hi, [], _, hC => Nat.beq_eq.mp hC
  | lo, hi, .uninit sOff sLen :: rest, hWf, hC => by
      simp only [checkSegsContig, Bool.and_eq_true, Nat.beq_eq] at hC
      exact ⟨hC.1, hWf _ (List.mem_cons_self ..), segsContig_of_check (fun s hs => hWf s (List.mem_cons_of_mem _ hs)) hC.2⟩
  | lo, hi, .zero sOff sLen :: rest, hWf, hC => by
      simp only [checkSegsContig, Bool.and_eq_true, Nat.beq_eq] at hC
      exact ⟨hC.1, hWf _ (List.mem_cons_self ..), segsContig_of_check (fun s hs => hWf s (List.mem_cons_of_mem _ hs)) hC.2⟩
  | lo, hi, .init sOff sLen bs :: rest, hWf, hC => by
      simp only [checkSegsContig, Bool.and_eq_true, Nat.beq_eq] at hC; rcases hWf _ (List.mem_cons_self ..) with ⟨hLen, hBnd⟩
      exact ⟨hC.1, hLen, hBnd, segsContig_of_check (fun s hs => hWf s (List.mem_cons_of_mem _ hs)) hC.2⟩
private theorem val_encodeLE_w128_zero :
    Val.encodeLE .w128 (.v128 0#128) = List.replicate 16 0#8 := by decide
private theorem leBytes128_word128OfBytesLE_slice {bs : List (BitVec 8)} {off : Nat}
    (h : off + 16 ≤ bs.length) :
    Val.encodeLE .w128 (.v128 (word128OfBytesLE bs off)) = (bs.drop off).take 16 := by
  rw [val_encodeLE_w128_eq]
  exact AtomSep.Pure.leBytes128_word128OfBytesLE h
private theorem slice_eq_of_concat16 {bs : List (BitVec 8)} {off : Nat} {a b : List (BitVec 8)}
    (h1 : (bs.drop off).take 16 = a) (h2 : (bs.drop (off + 16)).take 16 = b) :
    (bs.drop off).take 32 = a ++ b := by
  have hSp : (bs.drop off).take 32 = (bs.drop off).take 16 ++ ((bs.drop off).drop 16).take 16 := by
    have h16 : (bs.drop off).take 32 = ((bs.drop off).take 32).take 16 ++ ((bs.drop off).take 32).drop 16 := (List.take_append_drop 16 _).symm
    rw [h16, List.take_take, List.drop_take]; simp
  rw [hSp, List.drop_drop, h1, h2]
private theorem lane64_eq_pure_lane64 (x : BitVec 128) (i : Fin 2) :
    lane64 x i = AtomSep.Pure.lane64 x i.val := by
  fin_cases i <;> simp only [lane64, AtomSep.Pure.lane64] <;> bv_solve
private theorem rhoDupVec_eq_dup2d0 {rho : List (BitVec 8)} {k : Nat} :
    dup2x64 (lane64 (word128OfBytesLE rho (16 * k)) 0) = rhoDupVec rho (2 * k) := by
  simp only [rhoDupVec]; rw [lane64_eq_pure_lane64]; simp only [Fin.val_zero]
  have hL : AtomSep.Pure.lane64 (word128OfBytesLE rho (16 * k)) 0 = word64OfBytesLE rho (16 * k) := by
    have h0 := AtomSep.Pure.lane64_word128OfBytesLE rho (16 * k) (i := 0) (by decide); simpa only [Nat.mul_zero, Nat.add_zero] using h0
  have h16 : 16 * k = 8 * (2 * k) := by omega
  rw [hL, h16]
private theorem rhoDupVec_eq_dup2d1 {rho : List (BitVec 8)} {k : Nat} :
    dup2x64 (lane64 (word128OfBytesLE rho (16 * k)) 1) = rhoDupVec rho (2 * k + 1) := by
  simp only [rhoDupVec]; rw [lane64_eq_pure_lane64]; simp only [Fin.val_one]
  have hL : AtomSep.Pure.lane64 (word128OfBytesLE rho (16 * k)) 1 = word64OfBytesLE rho (16 * k + 8) := by
    have h1 := AtomSep.Pure.lane64_word128OfBytesLE rho (16 * k) (i := 1) (by decide); simpa only [Nat.mul_one] using h1
  have h16 : 16 * k + 8 = 8 * (2 * k + 1) := by omega
  rw [hL, h16]
private def symMapGenKpExt : SymId → Int → Option ExtVal :=
  symMapOfBase fun
    | 4 => some (.ptr 2 0)
    | 5 => some (.ptr 3 0)
    | 6 => some (.ptr 4 0)
    | 7 => some (.ptr 5 0)
    | 3 => some (.ptr 6 0)
    | _ => none
private theorem symMapGenKpExt_sound {bases : Nat → BitVec 64} {symAddr : SymId → BitVec 64}
    (h2 : bases 2 = symAddr 4) (h3 : bases 3 = symAddr 5) (h4 : bases 4 = symAddr 6) (h5 : bases 5 = symAddr 7) (h6 : bases 6 = symAddr 3) :
    ∀ s addend ev, symMapGenKpExt s addend = some ev → ev.Matches bases (.int .w64 (symAddr s + BitVec.ofInt 64 addend)) :=
  symMapOfBase_sound fun s ev h => by
    match s with
    | 3 => simp at h; subst h; simp [ExtVal.Matches, h6]
    | 4 => simp at h; subst h; simp [ExtVal.Matches, h2]
    | 5 => simp at h; subst h; simp [ExtVal.Matches, h3]
    | 6 => simp at h; subst h; simp [ExtVal.Matches, h4]
    | 7 => simp at h; subst h; simp [ExtVal.Matches, h5]
    | 0 | 1 | 2 | _ + 8 => simp at h
private def rodata16ExtBuf (base : BitVec 64) (bs : List (BitVec 8)) (v : BitVec 128) : ExtBuf :=
  { base := base, len := 16, dq := .discarded, constBytes := some bs, readConst := false, slots := [(0, .w128, .val (.v128 v))] }
private theorem rodata16ExtBuf_matches {bases : Nat → BitVec 64} (base : BitVec 64)
    (bs : List (BitVec 8)) (v : BitVec 128) (hEq : bs = leBytes128 v) :
    (rodata16ExtBuf base bs v).Matches bases (.init base .discarded bs) := by
  have hLen : bs.length = 16 := by rw [hEq]; simp [leBytes128]
  refine ⟨bs, rfl, hLen, show 16 ≤ 2 ^ 64 by decide, fun _ _ _ h _ => (by cases h; rfl), fun _ _ h _ _ => (by cases h), ?_⟩
  intro off w ev hm; simp only [rodata16ExtBuf, List.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
  refine ⟨show 0 + 16 ≤ 16 by decide, ?_⟩
  change Val.decodeLE .w128 ((bs.drop 0).take 16) = .v128 v
  rw [List.drop_zero, show 16 = bs.length from hLen.symm, List.take_length, hEq, ← val_encodeLE_w128_eq]
  exact Val.decodeLE_encodeLE .w128 rfl
private def seedExtBuf (seedPtr : BitVec 64) (dqSeed : Dfrac) (seed : List.Vector (BitVec 8) 64) : ExtBuf :=
  { base := seedPtr, len := 64, dq := dqSeed, constBytes := some seed.toList, readConst := false,
    slots := [(0, .w128, .val (.v128 (word128OfBytesLE seed.toList 0))), (16, .w128, .val (.v128 (word128OfBytesLE seed.toList 16)))] }
private theorem seedExtBuf_matches {bases : Nat → BitVec 64} (seedPtr : BitVec 64)
    (dqSeed : Dfrac) (seed : List.Vector (BitVec 8) 64) :
    (seedExtBuf seedPtr dqSeed seed).Matches bases (.init seedPtr dqSeed seed.toList) := by
  refine ⟨seed.toList, rfl, seed.toList_length, show 64 ≤ 2 ^ 64 by decide, fun _ _ _ h _ => (by cases h; rfl), fun _ _ h _ _ => (by cases h), ?_⟩
  intro off w ev hm; simp only [seedExtBuf, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine ⟨show 0 + 16 ≤ 64 by decide, ?_⟩
    change Val.decodeLE .w128 ((seed.toList.drop 0).take 16) = .v128 (word128OfBytesLE seed.toList 0)
    rw [← leBytes128_word128OfBytesLE_slice (by rw [seed.toList_length]; decide)]
    exact Val.decodeLE_encodeLE .w128 rfl
  · refine ⟨show 16 + 16 ≤ 64 by decide, ?_⟩
    change Val.decodeLE .w128 ((seed.toList.drop 16).take 16) = .v128 (word128OfBytesLE seed.toList 16)
    rw [← leBytes128_word128OfBytesLE_slice (by rw [seed.toList_length]; decide)]
    exact Val.decodeLE_encodeLE .w128 rfl
private theorem ptsTo_keccak_split4 {base : BitVec 64} {stack : List (BitVec 8)}
    (hLen : stack.length = 29968) :
    ptsTo base .full stack = (ptsTo (base + 29072#64) .full ((stack.drop 29072).take 32) ∗
       ptsTo (base + 27888#64) .full ((stack.drop 27888).take 33) ∗
       ptsTo (base + 10032#64) .full ((stack.drop 10032).take 64) ∗
       ptsTo (base + 17424#64) .full ((stack.drop 17424).take 64) ∗
       (ptsTo base .full (stack.take 10032) ∗ ptsTo (base + 10096#64) .full ((stack.drop 10096).take (17424 - 10096)) ∗
        ptsTo (base + 17488#64) .full ((stack.drop 17488).take (27888 - 17488)) ∗
        ptsTo (base + 27921#64) .full ((stack.drop 27921).take (29072 - 27921)) ∗
        ptsTo (base + 29104#64) .full (stack.drop 29104))) := by
  have hB : stack.length ≤ 2 ^ 64 := by omega
  have sp := fun (n : Nat) (bs : List (BitVec 8)) (a : BitVec 64) (hn : n ≤ bs.length) (hb : bs.length ≤ 2 ^ 64) =>
    AtomSep.ptsTo_split_at (addr := a) (dq := .full) (bs := bs) (n := n) hn hb
  have h1 := sp 10032 stack base (by omega) hB; have h2 := sp 64 (stack.drop 10032) (base + 10032#64) (by simp; omega) (by simp; omega)
  have h3 := sp (17424 - 10096) (stack.drop 10096) (base + 10096#64) (by simp; omega) (by simp; omega)
  have h4 := sp 64 (stack.drop 17424) (base + 17424#64) (by simp; omega) (by simp; omega)
  have h5 := sp (27888 - 17488) (stack.drop 17488) (base + 17488#64) (by simp; omega) (by simp; omega)
  have h6 := sp 33 (stack.drop 27888) (base + 27888#64) (by simp; omega) (by simp; omega)
  have h7 := sp (29072 - 27921) (stack.drop 27921) (base + 27921#64) (by simp; omega) (by simp; omega)
  have h8 := sp 32 (stack.drop 29072) (base + 29072#64) (by simp; omega) (by simp; omega)
  simp only [List.drop_drop, bv64_add_ofNat_assoc] at h2 h3 h4 h5 h6 h7 h8; rw [h1, h2, h3, h4, h5, h6, h7, h8]; sep_perm
private theorem ptsTo_keccak_join4 {base : BitVec 64} {stack out0 out1 : List (BitVec 8)}
    (hLen : stack.length = 29968) (hO0 : out0.length = 64) (hO1 : out1.length = 64) :
    let stack' := stack.take 10032 ++ out0 ++ (stack.drop 10096).take (17424 - 10096) ++ out1 ++
      (stack.drop 17488).take (27888 - 17488) ++ (stack.drop 27888).take 33 ++
      (stack.drop 27921).take (29072 - 27921) ++ (stack.drop 29072).take 32 ++
      stack.drop 29104
    (ptsTo (base + 29072#64) .full ((stack.drop 29072).take 32) ∗ ptsTo (base + 27888#64) .full ((stack.drop 27888).take 33) ∗
     ptsTo (base + 10032#64) .full out0 ∗
     ptsTo (base + 17424#64) .full out1 ∗
     (ptsTo base .full (stack.take 10032) ∗ ptsTo (base + 10096#64) .full ((stack.drop 10096).take (17424 - 10096)) ∗
      ptsTo (base + 17488#64) .full ((stack.drop 17488).take (27888 - 17488)) ∗
      ptsTo (base + 27921#64) .full ((stack.drop 27921).take (29072 - 27921)) ∗
      ptsTo (base + 29104#64) .full (stack.drop 29104))) =
    ptsTo base .full stack' := by
  dsimp only; have hA : ∀ (a : BitVec 64) (b1 b2 : List (BitVec 8)), b1.length + b2.length ≤ 2 ^ 64 →
      ptsTo a .full (b1 ++ b2) = (ptsTo a .full b1 ∗ ptsTo (a + BitVec.ofNat 64 b1.length) .full b2) :=
    fun a b1 b2 h => AtomSep.ptsTo_append (addr := a) (dq := .full) h
  have l0 : (stack.take 10032).length = 10032 := by simp; omega
  have l1 : ((stack.drop 10096).take (17424 - 10096)).length = 7328 := by simp; omega
  have l2 : ((stack.drop 17488).take (27888 - 17488)).length = 10400 := by simp; omega
  have l3 : ((stack.drop 27888).take 33).length = 33 := by simp; omega
  have l4 : ((stack.drop 27921).take (29072 - 27921)).length = 1151 := by simp; omega
  have l5 : ((stack.drop 29072).take 32).length = 32 := by simp; omega
  have l6 : (stack.drop 29104).length = 864 := by simp; omega
  symm
  rw [hA base _ _ (by simp [l0, hO0, l1, hO1, l2, l3, l4, l5, l6]), hA base _ _ (by simp [l0, hO0, l1, hO1, l2, l3, l4, l5]),
      hA base _ _ (by simp [l0, hO0, l1, hO1, l2, l3, l4]),
      hA base _ _ (by simp [l0, hO0, l1, hO1, l2, l3]),
      hA base _ _ (by simp [l0, hO0, l1, hO1, l2]),
      hA base _ _ (by simp [l0, hO0, l1, hO1]),
      hA base _ _ (by simp [l0, hO0, l1]),
      hA base _ _ (by simp [l0, hO0])]
  simp only [List.length_append, l0, hO0, l1, hO1, l2, l3, l4, l5]; sep_perm

/-- Phase 1A (`b0 → b1 → b2 → b4`): runs stack probing, zero-initialization `memset`/`memcpy`
    calls, materializes `alloca 0`, hashes `G(seed[0..32) ‖ 3) = rho ‖ sigma`, and populates
    the duplicated `rho` vectors and `.rodata` masks before entering `b4`. -/
private def basesGenKp (ab0 seedPtr : BitVec 64) (envCtx : Arm64EnvCtx) : Nat → BitVec 64
  | 0 => ab0
  | 1 => seedPtr
  | 2 => envCtx.symAddr 4
  | 3 => envCtx.symAddr 5
  | 4 => envCtx.symAddr 6
  | 5 => envCtx.symAddr 7
  | 6 => envCtx.symAddr 3
  | _ => 0#64
private def senv67List : List ExtVal :=
  [.ptr 0 2256, .ptr 0 17424, .val (.int .w64 1040#64), .val (.int .w64 6208#64), .val (.int .w32 6208#32),
   .ptr 0 2256, .ptr 0 16384, .ptr 0 8464, .ptr 0 8464, .ptr 0 168, .ptr 0 10032, .val (.int .w64 1840#64),
   .ptr 0 8464, .ptr 0 8464, .val (.int .w64 1568#64), .val (.int .w32 1568#32), .ptr 0 8192,
   .val (.int .w64 6208#64), .val (.int .w32 6208#32), .ptr 0 17424, .ptr 0 17424, .val (.int .w64 1040#64),
   .ptr 0 16384, .ptr 0 17424, .val (.int .w64 1040#64), .val (.int .w64 6176#64), .val (.int .w32 6176#32),
   .ptr 0 2256, .ptr 0 16384, .ptr 0 2256, .ptr 0 8400, .ptr 0 8416, .ptr 0 11584, .ptr 0 11568,
   .ptr 0 2256, .val (.int .w64 6144#64), .val (.int .w32 6144#32), .val (.int .w64 0#64),
   .val (.int .w32 0#32), .val (.int .w32 0#32), .val (.int .w32 0#32), .ptr 0 2256, .val (.v128 0#128),
   .ptr 0 10032, .ptr 0 23600, .ptr 0 23616, .val (.int .w64 1536#64), .val (.int .w32 1536#32),
   .ptr 0 25200, .val (.int .w64 624#64), .ptr 0 10032, .val (.int .w64 1840#64), .ptr 0 24576,
   .ptr 0 8192, .val (.v128 0#128), .ptr 0 25200, .ptr 0 26720, .ptr 0 160, .val (.v128 0#128),
   .ptr 0 30032, .ptr 0 27888, .ptr 0 10032, .ptr 0 27888, .ptr 0 28152, .ptr 1 0, .ptr 0 10296,
   .val (.int .w64 1024#64), .val (.int .w64 0#64), .ptr 0 25200]
private def senv1InLit : List ExtVal :=
  [.val (.v128 0#128), .ptr 0 30032, .ptr 0 27888, .ptr 0 10032, .ptr 0 27888,
   .ptr 0 28152, .ptr 1 0, .ptr 0 10296, .val (.int .w64 1024#64), .val (.int .w64 0#64), .ptr 0 25200]
private def segs0Lit (outPtr : BitVec 64) : List StackSeg :=
  [.init 0 8 (Val.encodeLE .w64 (.int .w64 0#64)), .uninit 8 40, .init 48 8 (Val.encodeLE .w64 (.int .w64 outPtr)), .uninit 56 1240,
   .init 1296 8 (Val.encodeLE .w64 (.int .w64 0#64)), .uninit 1304 4088, .init 5392 8 (Val.encodeLE .w64 (.int .w64 0#64)),
   .uninit 5400 4088, .init 9488 8 (Val.encodeLE .w64 (.int .w64 0#64)), .uninit 9496 4088,
   .init 13584 8 (Val.encodeLE .w64 (.int .w64 0#64)), .uninit 13592 4088, .init 17680 8 (Val.encodeLE .w64 (.int .w64 0#64)),
   .uninit 17688 4088, .init 21776 8 (Val.encodeLE .w64 (.int .w64 0#64)), .uninit 21784 4088,
   .init 25872 8 (Val.encodeLE .w64 (.int .w64 0#64)), .uninit 25880 344] ++
   ((List.range 31).map fun i => .init (26224 + 16 * i) 16 (Val.encodeLE .w128 (.v128 0#128))) ++ [.uninit 26720 3248]

set_option maxRecDepth 4096 in
private theorem phase1A_b0_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {seedPtr outPtr : BitVec 64} {R : SepProp}
    (hCont : (∀ s ∈ segs0Lit outPtr, s.wf) → (interpStackSegs (ab 0) (segs0Lit outPtr) ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) (genKpBlk 1).ops
        (senv1InLit.map (ExtVal.eval (basesGenKp (ab 0) seedPtr envCtx)))
        (fun env => wpTerm arm64V4Arch .erased envCtx 1 (wpBlockTerm arm64V4Arch .erased envCtx cfg mlkemV5GenKp_l1 ab
            (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5GenKp_l1.allocas ab ∗ post rets))
            (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5GenKp_l1.allocas ab ∗ tailPost rets))
            (fun o _ => onExit o))
          (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5GenKp_l1.allocas ab ∗ post rets))
          (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5GenKp_l1.allocas ab ∗ tailPost rets))
          (genKpBlk 1).term env)) :
    (ptsToUninit (ab 0) 29968 ∗ R) ⊢
    GenKpWpBlk envCtx cfg ab onExit post tailPost 0 [.int .w64 seedPtr, .int .w64 outPtr] := by
  let bases := basesGenKp (ab 0) seedPtr envCtx
  have hAlloca := allocaMapGenKpExt_sound (bases := bases) (ab := ab) rfl
  have hSym0 : ∀ s a ev, (fun _ _ => (none : Option ExtVal)) s a = some ev →
      ev.Matches bases (.int .w64 (envCtx.symAddr s + BitVec.ofInt 64 a)) := fun _ _ _ h => nomatch h
  refine arm64WpPromotedBlock_kept29968_intro ?_
  have hB0 : mlkemV5GenKp_l1.blocks[0]? = some (genKpBlk 0) := rfl
  let blk0 := genKpBlk 0
  refine wpBlockTerm_step_erased hB0 ?_
  let senv0In : List ExtVal := [.val (.int .w64 outPtr), .ptr 1 0]
  let segsInit : List StackSeg := [.uninit 0 29968]
  have hWfInit : ∀ s ∈ segsInit, s.wf := by intro s hs; simp [segsInit] at hs; subst hs; exact show 29968 ≤ 2 ^ 64 by omega
  have hInitEq : (ptsToUninit (ab 0) 29968 ∗ R) = (interpStackSegs (bases 0) segsInit ∗ R) := by
    simp [segsInit, interpStackSegs, StackSeg.interp, bases, basesGenKp, AtomSep.sepConj_emp]
  refine AtomSep.Entails.trans (entails_of_eq hInitEq) ?_
  have hStep0 : (stepUninitOpsFast { align0 := false, allowAny := false } bases (fun _ _ => none) allocaMapGenKpExt blk0.ops senv0In segsInit).map
        (fun r => (([41, 37, 35, 43, 55, 29, 46, 53, 31, 73, 58].map (extEnvGet r.1)).reverse, r.2)) =
      some (senv1InLit, segs0Lit outPtr) := rfl
  rcases Option.map_eq_some_iff.mp hStep0 with ⟨⟨senv0, segs0⟩, hOps0, hPair⟩; injection hPair with hSenv1 hSegs0
  dsimp only at hSenv1 hSegs0; have ⟨_, hWf0⟩ := stepUninitOpsFast_wf_exact rfl hWfInit hOps0
  have hArg0 : ([Val.int .w64 seedPtr, Val.int .w64 outPtr]).reverse = senv0In.map (ExtVal.eval bases) := by
    simp [senv0In, ExtVal.eval, bases, basesGenKp]
  rw [hArg0]; have hNil0 : blk0.ops = blk0.ops ++ [] := (List.append_nil _).symm; rw [hNil0]
  refine wpOps_of_stepUninitOpsFast (rest := []) (fun h => Bool.noConfusion h) hSym0 hAlloca rfl hWfInit hOps0 ?_
  have hB0Term : (genKpBlk 0).term = .br 1 [41, 37, 35, 43, 55, 29, 46, 53, 31, 73, 58] := rfl; rw [hB0Term]; simp only [wpOps, wpTerm]
  have hB1 : mlkemV5GenKp_l1.blocks[1]? = some (genKpBlk 1) := rfl
  refine wpBlockTerm_step_erased hB1 ?_
  have hEL : envGetList (senv0.map (ExtVal.eval bases)) [41, 37, 35, 43, 55, 29, 46, 53, 31, 73, 58] =
      ([41, 37, 35, 43, 55, 29, 46, 53, 31, 73, 58].map (extEnvGet senv0)).map (ExtVal.eval bases) := by
    simp only [envGetList, List.map_map]
    exact List.map_congr_left fun v _ => extEnvGet_eval bases senv0 v
  rw [hEL, ← List.map_reverse]; rw [hSegs0] at hWf0; have hBase0 : bases 0 = ab 0 := rfl; rw [hSenv1, hSegs0, hBase0]
  exact hCont hWf0
private def segs3bLit (ab0 outPtr : BitVec 64) : List StackSeg :=
  [.init 0 8 (Val.encodeLE .w64 (.int .w64 0#64)), .uninit 8 40, .init 48 8 (Val.encodeLE .w64 (.int .w64 outPtr)), .uninit 56 104,
   .init 160 8 (Val.encodeLE .w64 (.int .w64 (ab0 + 10296#64))), .uninit 168 1128,
   .init 1296 8 (Val.encodeLE .w64 (.int .w64 0#64)), .uninit 1304 952, .zero 2256 6144,
   .init 8400 16 (Val.encodeLE .w128 (.v128 0#128)), .init 8416 16 (Val.encodeLE .w128 (.v128 0#128)), .uninit 8432 1056,
   .init 9488 8 (Val.encodeLE .w64 (.int .w64 0#64)), .uninit 9496 536, .zero 10032 1536,
   .init 11568 16 (Val.encodeLE .w128 (.v128 0#128)), .init 11584 16 (Val.encodeLE .w128 (.v128 0#128)), .uninit 11600 1984,
   .init 13584 8 (Val.encodeLE .w64 (.int .w64 0#64)), .uninit 13592 4088, .init 17680 8 (Val.encodeLE .w64 (.int .w64 0#64)),
   .uninit 17688 4088, .init 21776 8 (Val.encodeLE .w64 (.int .w64 0#64)), .uninit 21784 1816,
   .init 23600 16 (Val.encodeLE .w128 (.v128 0#128)), .init 23616 16 (Val.encodeLE .w128 (.v128 0#128)), .uninit 23632 1568,
   .zero 25200 1536, .uninit 26736 3232]
private def senv3bLit : List ExtVal :=
  [.ptr 0 2256, .ptr 0 8400, .ptr 0 8416, .ptr 0 11584, .ptr 0 11568, .ptr 0 2256,
   .val (.int .w64 6144#64), .val (.int .w32 6144#32), .val (.int .w64 0#64),
   .val (.int .w32 0#32), .val (.int .w32 0#32), .val (.int .w32 0#32), .ptr 0 2256,
   .val (.v128 0#128), .ptr 0 10032, .ptr 0 23600, .ptr 0 23616, .val (.int .w64 1536#64),
   .val (.int .w32 1536#32), .ptr 0 25200, .val (.int .w64 624#64), .ptr 0 10032,
   .val (.int .w64 1840#64), .ptr 0 24576, .ptr 0 8192, .val (.v128 0#128),
   .ptr 0 25200, .ptr 0 26720, .ptr 0 160, .val (.v128 0#128), .ptr 0 30032,
   .ptr 0 27888, .ptr 0 10032, .ptr 0 27888, .ptr 0 28152, .ptr 1 0, .ptr 0 10296, .val (.int .w64 1024#64), .val (.int .w64 0#64), .ptr 0 25200]

set_option maxRecDepth 2048 in
private theorem phase1A_b1_c123_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {k : List Val → SepProp} {seedPtr outPtr : BitVec 64} {R : SepProp}
    (hCalls : GenKpSampleCallsOk envCtx) (hBase : (ab 0).toNat + 29968 ≤ 2 ^ 64) (hWf0 : ∀ s ∈ segs0Lit outPtr, s.wf)
    (hCont : (∀ s ∈ segs3bLit (ab 0) outPtr, s.wf) → (interpStackSegs (ab 0) (segs3bLit (ab 0) outPtr) ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) ((genKpBlk 1).ops.drop 37)
        (senv3bLit.map (ExtVal.eval (basesGenKp (ab 0) seedPtr envCtx))) k) :
    (interpStackSegs (ab 0) (segs0Lit outPtr) ∗ R) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) (genKpBlk 1).ops
      (senv1InLit.map (ExtVal.eval (basesGenKp (ab 0) seedPtr envCtx))) k := by
  let bases := basesGenKp (ab 0) seedPtr envCtx
  have hAlloca := allocaMapGenKpExt_sound (bases := bases) (ab := ab) rfl
  have hSym0 : ∀ s a ev, (fun _ _ => (none : Option ExtVal)) s a = some ev →
      ev.Matches bases (.int .w64 (envCtx.symAddr s + BitVec.ofInt 64 a)) := fun _ _ _ h => nomatch h
  let blk1 := genKpBlk 1
  have hSplit : blk1.ops = blk1.ops.take 4 ++ (.call 0 1 [12, 11, 10] :: ((blk1.ops.drop 5).take 13 ++ (.call 1 1 [6, 4, 2] ::
         ((blk1.ops.drop 19).take 17 ++ (.call 0 1 [11, 7, 5] :: blk1.ops.drop 37))))) := rfl
  change _ ⊢ wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) blk1.ops _ _
  rw [hSplit]; have hC123 :
      (stepUninitOpsFast { align0 := false, allowAny := false } bases (fun _ _ => none) allocaMapGenKpExt (blk1.ops.take 4) senv1InLit (segs0Lit outPtr)).bind (fun (e1, s1) =>
        match partitionSegs 25200 (25200 + 1024) s1 with
        | (pre1, mid1, post1) =>
            let s1b := pre1 ++ [.zero 25200 1024] ++ post1
            (stepUninitOpsFast { align0 := false, allowAny := false } bases (fun _ _ => none) allocaMapGenKpExt ((blk1.ops.drop 5).take 13) (.ptr 0 25200 :: e1) s1b).bind (fun (e2, s2) =>
              match partitionSegs 10032 (10032 + 1536) s2 with
              | (pre2D, mid2D, post2D) =>
                  match partitionSegs 25200 (25200 + 1536) post2D with
                  | (pre2S, mid2S, post2S) =>
                      let s2b := pre2D ++ [.zero 10032 1536] ++ pre2S ++ [.zero 25200 1536] ++ post2S
                      (stepUninitOpsFast { align0 := false, allowAny := false } bases (fun _ _ => none) allocaMapGenKpExt ((blk1.ops.drop 19).take 17) (.ptr 0 10032 :: e2) s2b).map (fun (e3, s3) =>
                        match partitionSegs 2256 (2256 + 6144) s3 with
                        | (pre3, mid3, post3) =>
                            let s3b := pre3 ++ [.zero 2256 6144] ++ post3
                            (checkSegsContig 25200 mid1 (25200 + 1024), [extEnvGet e1 12, extEnvGet e1 11, extEnvGet e1 10],
                             checkSegsContig 10032 mid2D (10032 + 1536),
                             mid2S,
                             [extEnvGet e2 6, extEnvGet e2 4, extEnvGet e2 2],
                             checkSegsContig 2256 mid3 (2256 + 6144),
                             [extEnvGet e3 11, extEnvGet e3 7, extEnvGet e3 5],
                             .ptr 0 2256 :: e3, s3b)))) =
      some (true, [.ptr 0 25200, .val (.int .w64 0#64), .val (.int .w64 1024#64)], true, .zero 25200 1024 ::
              ((List.range 32).map fun i => .init (26224 + 16 * i) 16 (Val.encodeLE .w128 (.v128 0#128))),
            [.ptr 0 10032, .ptr 0 25200, .val (.int .w64 1536#64)],
            true, [.ptr 0 2256, .val (.int .w64 0#64), .val (.int .w64 6144#64)],
            senv3bLit, segs3bLit (ab 0) outPtr) := rfl
  rcases Option.bind_eq_some_iff.mp hC123 with ⟨⟨e1, s1⟩, hS1a, hR1⟩; dsimp only at hR1
  rcases Option.bind_eq_some_iff.mp hR1 with ⟨⟨e2, s2⟩, hS2a, hR2⟩; dsimp only at hR2
  rcases Option.map_eq_some_iff.mp hR2 with ⟨⟨e3, s3⟩, hS3a, hOut⟩; simp only [Prod.mk.injEq, List.cons.injEq, and_true] at hOut
  rcases hOut with ⟨hC1, ⟨hE1_12, hE1_11, hE1_10⟩, hC2, hMid2, ⟨hE2_6, hE2_4, hE2_2⟩, hC3, ⟨hE3_11, hE3_7, hE3_5⟩, hE3b, hS3b⟩
  have ⟨hEx1a, hWf1a⟩ := stepUninitOpsFast_wf_exact rfl hWf0 hS1a
  have hB0Eq : interpStackSegs (ab 0) (segs0Lit outPtr) = interpStackSegs (bases 0) (segs0Lit outPtr) := rfl; rw [hB0Eq]
  refine wpOps_of_stepUninitOpsFast (fun h => Bool.noConfusion h) hSym0 hAlloca rfl hWf0 hS1a ?_
  refine stepUninitMemset 25200 1024 hBase (by omega) hCalls.memset_ok hWf1a
    (segsContig_of_check (partitionSegs_wf 25200 (25200 + 1024) hWf1a).2.1 hC1)
    (by rw [extEnvGet_eval, hE1_12]; rfl) (by rw [extEnvGet_eval, hE1_11]; rfl)
    (by rw [extEnvGet_eval, hE1_10]; rfl) fun hWf1b => ?_
  change stepUninitOpsFast _ _ _ _ _ _ (replaceMemsetSegs 25200 1024 s1) = _ at hS2a; have ⟨hEx2a, hWf2a⟩ := stepUninitOpsFast_wf_exact (by simp [extEnvAllExact, extValIsExact, hEx1a]) hWf1b hS2a
  refine wpOps_of_stepUninitOpsFast (fun h => Bool.noConfusion h) hSym0 hAlloca (by simp [extEnvAllExact, extValIsExact, hEx1a]) hWf1b hS2a ?_
  refine stepUninitMemcpyZero 10032 25200 1536 hBase (by omega) (by omega) (hCalls.memcpy_ok _) hWf2a true
    (segsContig_of_check (partitionSegs_wf 10032 (10032 + 1536) hWf2a).2.1 hC2)
    (by
      simp only [↓reduceIte]; rw [hMid2]
      refine ⟨rfl, by omega, ?_⟩
      have hRange : ∀ (n k baseOff : Nat), baseOff = 26224 + 16 * k → allInitZero baseOff ((List.range n).map fun i =>
            StackSeg.init (26224 + 16 * (k + i)) 16 (Val.encodeLE .w128 (.v128 0#128))) (baseOff + 16 * n) := by
        intro n; induction n with
        | zero => intro k baseOff _; simp [allInitZero]
        | succ n ih =>
            intro k baseOff hB; rw [List.range_succ_eq_map, List.map_cons, List.map_map]
            refine ⟨by omega, val_encodeLE_w128_zero, by omega, ?_⟩
            have h1 := ih (k + 1) (baseOff + 16) (by omega)
            have hEq : (fun x => StackSeg.init (26224 + 16 * (k + (x + 1))) 16 (Val.encodeLE .w128 (.v128 0#128))) =
                (fun i => StackSeg.init (26224 + 16 * (k + 1 + i)) 16 (Val.encodeLE .w128 (.v128 0#128))) := by
              funext x; congr 2; omega
            have hAdd : baseOff + 16 + 16 * n = baseOff + 16 * (n + 1) := by omega
            simpa only [Function.comp_def, hEq, hAdd] using h1
      simpa using hRange 32 0 (25200 + 1024) (by omega))
    (by rw [extEnvGet_eval, hE2_6]; rfl) (by rw [extEnvGet_eval, hE2_4]; rfl)
    (by rw [extEnvGet_eval, hE2_2]; rfl) fun hWf2b => ?_
  change stepUninitOpsFast _ _ _ _ _ _ (replaceMemcpyZeroSegs 10032 25200 1536 true s2) = _ at hS3a; have ⟨hEx3a, hWf3a⟩ := stepUninitOpsFast_wf_exact (by simp [extEnvAllExact, extValIsExact, hEx2a]) hWf2b hS3a
  refine wpOps_of_stepUninitOpsFast (fun h => Bool.noConfusion h) hSym0 hAlloca (by simp [extEnvAllExact, extValIsExact, hEx2a]) hWf2b hS3a ?_
  refine stepUninitMemset 2256 6144 hBase (by omega) hCalls.memset_ok hWf3a
    (segsContig_of_check (partitionSegs_wf 2256 (2256 + 6144) hWf3a).2.1 hC3)
    (by rw [extEnvGet_eval, hE3_11]; rfl) (by rw [extEnvGet_eval, hE3_7]; rfl)
    (by rw [extEnvGet_eval, hE3_5]; rfl) fun hWf3b => ?_
  have hS3bEq : replaceMemsetSegs 2256 6144 s3 = segs3bLit (ab 0) outPtr := hS3b; rw [hS3bEq] at hWf3b ⊢
  have hEnv3b : (.int .w64 (ab 0 + BitVec.ofNat 64 2256) :: e3.map (ExtVal.eval bases)) = senv3bLit.map (ExtVal.eval bases) := by rw [← hE3b]; rfl
  rw [hEnv3b]
  exact hCont hWf3b
private theorem phase1A_b1_c456_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {k : List Val → SepProp} {seedPtr outPtr : BitVec 64} {R : SepProp}
    (hCalls : GenKpSampleCallsOk envCtx) (hBase : (ab 0).toNat + 29968 ≤ 2 ^ 64) (hWf3b : ∀ s ∈ segs3bLit (ab 0) outPtr, s.wf)
    (hCont : ∀ stack0 : List (BitVec 8), stack0.length = 29968 → ((stack0.drop 48).take 8 = Val.encodeLE .w64 (.int .w64 outPtr) ∧
       (stack0.drop 160).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10296#64)) ∧
       (stack0.drop 168).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 8464#64))) →
      (ptsTo (ab 0) .full stack0 ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) ((genKpBlk 1).ops.drop 67)
        (senv67List.map (ExtVal.eval (basesGenKp (ab 0) seedPtr envCtx))) k) :
    (interpStackSegs (ab 0) (segs3bLit (ab 0) outPtr) ∗ R) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) ((genKpBlk 1).ops.drop 37)
      (senv3bLit.map (ExtVal.eval (basesGenKp (ab 0) seedPtr envCtx))) k := by
  let bases := basesGenKp (ab 0) seedPtr envCtx
  have hAlloca := allocaMapGenKpExt_sound (bases := bases) (ab := ab) rfl
  have hSym0 : ∀ s a ev, (fun _ _ => (none : Option ExtVal)) s a = some ev →
      ev.Matches bases (.int .w64 (envCtx.symAddr s + BitVec.ofInt 64 a)) := fun _ _ _ h => nomatch h
  let blk1 := genKpBlk 1
  have hSplit : blk1.ops.drop 37 = ((blk1.ops.drop 37).take 9 ++ (.call 1 1 [3, 7, 5] :: ((blk1.ops.drop 47).take 12 ++ (.call 1 1 [4, 2, 6] ::
          ((blk1.ops.drop 60).take 6 ++ (.call 1 1 [4, 0, 2] :: (.load .w128 64 :: blk1.ops.drop 68))))))) := rfl
  change _ ⊢ wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) (blk1.ops.drop 37) _ _
  rw [hSplit]; have hC456 :
      (stepUninitOpsFast { align0 := false, allowAny := false } bases (fun _ _ => none) allocaMapGenKpExt ((blk1.ops.drop 37).take 9) senv3bLit (segs3bLit (ab 0) outPtr)).bind (fun (e4, s4) =>
        match partitionSegs 17424 (17424 + 6176) s4 with
        | (pre4D, mid4D, post4D) =>
            match partitionSegs 2256 (2256 + 6176) pre4D with
            | (pre4S, mid4S, post4S) =>
                let s4b := pre4S ++ [.zero 2256 6176] ++ post4S ++ [.zero 17424 6176] ++ post4D
                (stepUninitOpsFast { align0 := false, allowAny := false } bases (fun _ _ => none) allocaMapGenKpExt ((blk1.ops.drop 47).take 12) (.ptr 0 17424 :: e4) s4b).bind (fun (e5, s5) =>
                  match partitionSegs 8464 (8464 + 1568) s5 with
                  | (pre5D, mid5D, post5D) =>
                      match partitionSegs 10032 (10032 + 1568) post5D with
                      | (pre5S, mid5S, post5S) =>
                          let s5b := pre5D ++ [.zero 8464 1568] ++ pre5S ++ [.zero 10032 1568] ++ post5S
                          (stepUninitOpsFast { align0 := false, allowAny := false } bases (fun _ _ => none) allocaMapGenKpExt ((blk1.ops.drop 60).take 6) (.ptr 0 8464 :: e5) s5b).map (fun (e6, s6) =>
                            match partitionSegs 2256 (2256 + 6208) s6 with
                            | (pre6D, mid6D, post6D) =>
                                match partitionSegs 17424 (17424 + 6208) post6D with
                                | (pre6S, mid6S, post6S) =>
                                    let s6b := pre6D ++ [.zero 2256 6208] ++ pre6S ++ [.zero 17424 6208] ++ post6S
                                    (checkSegsContig 17424 mid4D (17424 + 6176), mid4S, [extEnvGet e4 3, extEnvGet e4 7, extEnvGet e4 5],
                                     checkSegsContig 8464 mid5D (8464 + 1568),
                                     mid5S,
                                     [extEnvGet e5 4, extEnvGet e5 2, extEnvGet e5 6],
                                     checkSegsContig 2256 mid6D (2256 + 6208),
                                     mid6S,
                                     [extEnvGet e6 4, extEnvGet e6 0, extEnvGet e6 2],
                                     checkSegsContig 0 s6b 29968,
                                     lookupInitSeg 48 8 s6b, lookupInitSeg 160 8 s6b, lookupInitSeg 168 8 s6b,
                                     .ptr 0 2256 :: e6)))) =
      some (true, [.zero 2256 6144, .init 8400 16 (Val.encodeLE .w128 (.v128 0#128)), .init 8416 16 (Val.encodeLE .w128 (.v128 0#128))],
            [.ptr 0 17424, .ptr 0 2256, .val (.int .w64 6176#64)],
            true,
            [.zero 10032 1536, .init 11568 16 (Val.encodeLE .w128 (.v128 0#128)), .init 11584 16 (Val.encodeLE .w128 (.v128 0#128))],
            [.ptr 0 8464, .ptr 0 10032, .val (.int .w64 1568#64)],
            true,
            [.zero 17424 6176, .init 23600 16 (Val.encodeLE .w128 (.v128 0#128)), .init 23616 16 (Val.encodeLE .w128 (.v128 0#128))],
            [.ptr 0 2256, .ptr 0 17424, .val (.int .w64 6208#64)],
            true,
            some (Val.encodeLE .w64 (.int .w64 outPtr)),
            some (Val.encodeLE .w64 (.int .w64 (ab 0 + 10296#64))),
            some (Val.encodeLE .w64 (.int .w64 (ab 0 + 8464#64))),
            senv67List) := rfl
  rcases Option.bind_eq_some_iff.mp hC456 with ⟨⟨e4, s4⟩, hS4a, hR4⟩; dsimp only at hR4
  rcases Option.bind_eq_some_iff.mp hR4 with ⟨⟨e5, s5⟩, hS5a, hR5⟩; dsimp only at hR5
  rcases Option.map_eq_some_iff.mp hR5 with ⟨⟨e6, s6⟩, hS6a, hOut⟩; simp only [Prod.mk.injEq, List.cons.injEq, and_true] at hOut
  rcases hOut with ⟨hC4, hMid4, ⟨hE4_3, hE4_7, hE4_5⟩, hC5, hMid5, ⟨hE5_4, hE5_2, hE5_6⟩, hC6, hMid6, ⟨hE6_4, hE6_0, hE6_2⟩,
    hCFinal, hLk48, hLk160, hLk168, hSenv67⟩
  have ⟨hEx4a, hWf4a⟩ := stepUninitOpsFast_wf_exact rfl hWf3b hS4a; have hB0Eq : interpStackSegs (ab 0) (segs3bLit (ab 0) outPtr) =
      interpStackSegs (bases 0) (segs3bLit (ab 0) outPtr) := rfl
  rw [hB0Eq]
  refine wpOps_of_stepUninitOpsFast (fun h => Bool.noConfusion h) hSym0 hAlloca rfl hWf3b hS4a ?_
  refine stepUninitMemcpyZero 17424 2256 6176 hBase (by omega) (by omega) (hCalls.memcpy_ok _) hWf4a false
    (segsContig_of_check (partitionSegs_wf 17424 (17424 + 6176) hWf4a).2.1 hC4)
    (by
      simp only [Bool.false_eq_true, ↓reduceIte]; rw [hMid4]
      exact ⟨rfl, by omega, rfl, val_encodeLE_w128_zero, by omega, rfl, val_encodeLE_w128_zero, by omega, rfl⟩)
    (by rw [extEnvGet_eval, hE4_3]; rfl) (by rw [extEnvGet_eval, hE4_7]; rfl)
    (by rw [extEnvGet_eval, hE4_5]; rfl) fun hWf4b => ?_
  change stepUninitOpsFast _ _ _ _ _ _ (replaceMemcpyZeroSegs 17424 2256 6176 false s4) = _ at hS5a; have ⟨hEx5a, hWf5a⟩ := stepUninitOpsFast_wf_exact (by simp [extEnvAllExact, extValIsExact, hEx4a]) hWf4b hS5a
  refine wpOps_of_stepUninitOpsFast (fun h => Bool.noConfusion h) hSym0 hAlloca (by simp [extEnvAllExact, extValIsExact, hEx4a]) hWf4b hS5a ?_
  refine stepUninitMemcpyZero 8464 10032 1568 hBase (by omega) (by omega) (hCalls.memcpy_ok _) hWf5a true
    (segsContig_of_check (partitionSegs_wf 8464 (8464 + 1568) hWf5a).2.1 hC5)
    (by
      simp only [↓reduceIte]; rw [hMid5]
      exact ⟨rfl, by omega, rfl, val_encodeLE_w128_zero, by omega, rfl, val_encodeLE_w128_zero, by omega, rfl⟩)
    (by rw [extEnvGet_eval, hE5_4]; rfl) (by rw [extEnvGet_eval, hE5_2]; rfl)
    (by rw [extEnvGet_eval, hE5_6]; rfl) fun hWf5b => ?_
  change stepUninitOpsFast _ _ _ _ _ _ (replaceMemcpyZeroSegs 8464 10032 1568 true s5) = _ at hS6a; have ⟨hEx6a, hWf6a⟩ := stepUninitOpsFast_wf_exact (by simp [extEnvAllExact, extValIsExact, hEx5a]) hWf5b hS6a
  refine wpOps_of_stepUninitOpsFast (fun h => Bool.noConfusion h) hSym0 hAlloca (by simp [extEnvAllExact, extValIsExact, hEx5a]) hWf5b hS6a ?_
  refine stepUninitMemcpyZero 2256 17424 6208 hBase (by omega) (by omega) (hCalls.memcpy_ok _) hWf6a true
    (segsContig_of_check (partitionSegs_wf 2256 (2256 + 6208) hWf6a).2.1 hC6)
    (by
      simp only [↓reduceIte]; rw [hMid6]
      exact ⟨rfl, by omega, rfl, val_encodeLE_w128_zero, by omega, rfl, val_encodeLE_w128_zero, by omega, rfl⟩)
    (by rw [extEnvGet_eval, hE6_4]; rfl) (by rw [extEnvGet_eval, hE6_0]; rfl)
    (by rw [extEnvGet_eval, hE6_2]; rfl) fun hWf6b => ?_
  change checkSegsContig 0 (replaceMemcpyZeroSegs 2256 17424 6208 true s6) 29968 = true at hCFinal
  change lookupInitSeg 48 8 (replaceMemcpyZeroSegs 2256 17424 6208 true s6) = _ at hLk48
  change lookupInitSeg 160 8 (replaceMemcpyZeroSegs 2256 17424 6208 true s6) = _ at hLk160
  change lookupInitSeg 168 8 (replaceMemcpyZeroSegs 2256 17424 6208 true s6) = _ at hLk168
  refine materializeStackSegs (ab 0) (segsContig_of_check hWf6b hCFinal) (by omega) fun stack0 hLen0 hMatch0 => ?_
  have hBv0 : (ab 0) + BitVec.ofNat 64 0 = ab 0 := by simp
  simp only [Nat.sub_zero, hBv0] at hLen0 ⊢; have hSpills0 : (stack0.drop 48).take 8 = Val.encodeLE .w64 (.int .w64 outPtr) ∧
      (stack0.drop 160).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10296#64)) ∧
      (stack0.drop 168).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 8464#64)) :=
    ⟨stackMatchesSegs_of_lookup _ hMatch0 hLk48, stackMatchesSegs_of_lookup _ hMatch0 hLk160, stackMatchesSegs_of_lookup _ hMatch0 hLk168⟩
  have hDrop67 : (.load .w128 64 :: blk1.ops.drop 68) = blk1.ops.drop 67 := rfl
  have hEnv67 : (.int .w64 (ab 0 + BitVec.ofNat 64 2256) :: e6.map (ExtVal.eval bases)) =
      senv67List.map (ExtVal.eval bases) := congrArg (List.map (ExtVal.eval bases)) hSenv67
  rw [hDrop67, hEnv67]
  exact hCont stack0 hLen0 hSpills0
private theorem phase1A_b1uninit_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {seedPtr outPtr : BitVec 64} {R : SepProp}
    (hCalls : GenKpSampleCallsOk envCtx) (hBase : (ab 0).toNat + 29968 ≤ 2 ^ 64) (hWf0 : ∀ s ∈ segs0Lit outPtr, s.wf)
    (hCont : ∀ stack0 : List (BitVec 8), stack0.length = 29968 → ((stack0.drop 48).take 8 = Val.encodeLE .w64 (.int .w64 outPtr) ∧
       (stack0.drop 160).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10296#64)) ∧
       (stack0.drop 168).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 8464#64))) →
      (ptsTo (ab 0) .full stack0 ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) ((genKpBlk 1).ops.drop 67)
        (senv67List.map (ExtVal.eval (basesGenKp (ab 0) seedPtr envCtx)))
        (fun env => wpTerm arm64V4Arch .erased envCtx 1 (wpBlockTerm arm64V4Arch .erased envCtx cfg mlkemV5GenKp_l1 ab
            (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5GenKp_l1.allocas ab ∗ post rets))
            (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5GenKp_l1.allocas ab ∗ tailPost rets))
            (fun o _ => onExit o))
          (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5GenKp_l1.allocas ab ∗ post rets))
          (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5GenKp_l1.allocas ab ∗ tailPost rets))
          (genKpBlk 1).term env)) :
    (interpStackSegs (ab 0) (segs0Lit outPtr) ∗ R) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) (genKpBlk 1).ops (senv1InLit.map (ExtVal.eval (basesGenKp (ab 0) seedPtr envCtx)))
      (fun env => wpTerm arm64V4Arch .erased envCtx 1 (wpBlockTerm arm64V4Arch .erased envCtx cfg mlkemV5GenKp_l1 ab
          (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5GenKp_l1.allocas ab ∗ post rets))
          (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5GenKp_l1.allocas ab ∗ tailPost rets))
          (fun o _ => onExit o))
        (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5GenKp_l1.allocas ab ∗ post rets))
        (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5GenKp_l1.allocas ab ∗ tailPost rets))
        (genKpBlk 1).term env) :=
  phase1A_b1_c123_ok hCalls hBase hWf0 fun hWf3b =>
    phase1A_b1_c456_ok hCalls hBase hWf3b hCont
private def sargs2Lit : List ExtVal :=
  [.ptr 0 29072, .ptr 0 10032, .ptr 0 17424, .val (.int .w64 33#64), .ptr 0 17424,
   .ptr 0 28152, .ptr 0 27888, .ptr 0 10032, .ptr 0 27888, .ptr 0 30032, .val (.v128 0#128), .ptr 0 29072, .ptr 0 2256, .ptr 0 17424, .ptr 0 8464]
private def senvB2PreCall : List ExtVal :=
  [.ptr 0 29096, .ptr 0 29088, .ptr 0 29080, .ptr 0 10032, .ptr 0 10048] ++ sargs2Lit.reverse

private abbrev Phase1AFullSep (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (dqSeed : Dfrac) (seedPtr : BitVec 64) (seed : List.Vector (BitVec 8) 64) (stack : List (BitVec 8)) (F : SepProp) : SepProp :=
  ptsTo (ab 0) .full stack ∗ ptsTo seedPtr dqSeed seed.toList ∗
  ptsTo (envCtx.symAddr 3) .discarded keccakRcAtom.bytes ∗ ptsTo (envCtx.symAddr 4) .discarded cst16_offbe0Atom.bytes ∗
  ptsTo (envCtx.symAddr 5) .discarded cst16_offc00Atom.bytes ∗ ptsTo (envCtx.symAddr 6) .discarded cst16_offc10Atom.bytes ∗
  ptsTo (envCtx.symAddr 7) .discarded cst16_offbf0Atom.bytes ∗ F

private theorem extBuf_unchanged_const {bases : Nat → BitVec 64} {eb : ExtBuf} {c : BufCell} {cb : List (BitVec 8)}
    (hM : eb.Matches bases c) (hCb : eb.constBytes = some cb) (hCl : eb.clobbered = []) (hL : cb.length = eb.len) :
    c = .init eb.base eb.dq cb := by
  rcases hM with ⟨bs', rfl, hLen', _, hCb', _⟩; have hEq := hCb' cb 0 bs'.length hCb (by simp [hCl, allDisjoint])
  simp only [List.drop_zero, List.take_length] at hEq
  rw [show cb.take bs'.length = cb by rw [hLen', ← hL, List.take_length]] at hEq; subst hEq; rfl
set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
private theorem phase1A_b2post_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : StepOutcome → SepProp} {Qtail : List Val → SepProp}
    {dqSeed : Dfrac} {seedPtr outPtr : BitVec 64} {seed : List.Vector (BitVec 8) 64} {F : SepProp}
    {st4 : List (BitVec 8)} {rv : Val} (hAlign : (ab 0).toNat % 16 = 0) (hSt4Len : st4.length = 29968)
    (hSt4Hash : (st4.drop 10032).take 64 = sha3_512List (seed.toList.take 32 ++ [3#8]))
    (hSpills4 : (st4.drop 40).take 8 = Val.encodeLE .w64 (.int .w64 seedPtr) ∧ (st4.drop 48).take 8 = Val.encodeLE .w64 (.int .w64 outPtr) ∧
      (st4.drop 160).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10296#64)) ∧
      (st4.drop 168).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 8464#64)))
    (hCont : ∀ stack : List (BitVec 8), Phase1AStack (ab 0) seedPtr outPtr seed stack → Phase1AFullSep envCtx ab dqSeed seedPtr seed stack F ⊢
      Q (.jump 4 (b4Args (ab 0) (envCtx.symAddr 3) 0) [])) :
    (interpBufMem arm64V4Arch.logic [.init (ab 0) .full st4, .init seedPtr dqSeed seed.toList,
       .init (envCtx.symAddr 4) .discarded cst16_offbe0Atom.bytes,
       .init (envCtx.symAddr 5) .discarded cst16_offc00Atom.bytes,
       .init (envCtx.symAddr 6) .discarded cst16_offc10Atom.bytes,
       .init (envCtx.symAddr 7) .discarded cst16_offbf0Atom.bytes] ∗
     (ptsTo (envCtx.symAddr 3) .discarded keccakRcAtom.bytes ∗ F)) ⊢
    arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (((genKpBlk 2).ops.drop 11).map PromotedOp.orig)
        (rv :: senvB2PreCall.map (ExtVal.eval (basesGenKp (ab 0) seedPtr envCtx))) []
        fun e r => evalPromotedTerm (genKpBlk 2).term e r) := by
  let blk2 := genKpBlk 2
  let bases := basesGenKp (ab 0) seedPtr envCtx
  have hAlloca := allocaMapGenKpExt_sound (bases := bases) (ab := ab) rfl
  have hSym := symMapGenKpExt_sound (bases := bases) (symAddr := envCtx.symAddr) rfl rfl rfl rfl rfl
  let msg := seed.toList.take 32 ++ [3#8]
  let hash64 := sha3_512List msg
  have hHashLen : hash64.length = 64 := sha3_512List_length msg
  have hSt4Hash16 : ∀ k < 4, (st4.drop (10032 + 16 * k)).take 16 = Val.encodeLE .w128 (.v128 (word128OfBytesLE hash64 (16 * k))) := by
    intro k hk
    have hSl : (st4.drop (10032 + 16 * k)).take 16 = (hash64.drop (16 * k)).take 16 := by
      have h1 : (st4.drop (10032 + 16 * k)).take 16 = (((st4.drop 10032).take 64).drop (16 * k)).take 16 := by
        rw [List.drop_take, List.drop_drop, List.take_take]; simp [Nat.min_eq_left (by omega : 16 ≤ 64 - 16 * k)]
      rw [h1, hSt4Hash]
    rw [hSl, leBytes128_word128OfBytesLE_slice (by omega)]
  let h0 := word128OfBytesLE hash64 0
  let h1 := word128OfBytesLE hash64 16
  let h2 := word128OfBytesLE hash64 32
  let h3 := word128OfBytesLE hash64 48
  let ebSt4 : ExtBuf := stackExtBuf (ab 0) st4 [(10032, .w128, .val (.v128 h0)), (10048, .w128, .val (.v128 h1)),
       (10064, .w128, .val (.v128 h2)), (10080, .w128, .val (.v128 h3)),
       (40, .w64, .val (.int .w64 seedPtr)), (48, .w64, .val (.int .w64 outPtr)),
       (160, .w64, .ptr 0 10296), (168, .w64, .ptr 0 8464)]
  let ebSeed := seedExtBuf seedPtr dqSeed seed
  let ebBe0 := rodata16ExtBuf (envCtx.symAddr 4) cst16_offbe0Atom.bytes cstBe0Val
  let ebC00 := rodata16ExtBuf (envCtx.symAddr 5) cst16_offc00Atom.bytes cstC00Val
  let ebC10 := rodata16ExtBuf (envCtx.symAddr 6) cst16_offc10Atom.bytes cstC10Val
  let ebBf0 := rodata16ExtBuf (envCtx.symAddr 7) cst16_offbf0Atom.bytes cstBf0Val
  let ebufs4 : List ExtBuf := [ebSt4, ebSeed, ebBe0, ebC00, ebC10, ebBf0]
  have hBases4 : ∀ i eb, ebufs4[i]? = some eb → eb.base = bases i := by
    intro i eb h; rcases i with _ | _ | _ | _ | _ | _ | _ <;>
      simp [ebufs4, ebSt4, stackExtBuf, ebSeed, seedExtBuf, ebBe0, ebC00, ebC10, ebBf0, rodata16ExtBuf, bases, basesGenKp] at h ⊢ <;>
      (subst h; rfl)
  have hMatch4 : ExtBufsMatch bases ebufs4 [.init (ab 0) .full st4, .init seedPtr dqSeed seed.toList,
       .init (envCtx.symAddr 4) .discarded cst16_offbe0Atom.bytes,
       .init (envCtx.symAddr 5) .discarded cst16_offc00Atom.bytes,
       .init (envCtx.symAddr 6) .discarded cst16_offc10Atom.bytes,
       .init (envCtx.symAddr 7) .discarded cst16_offbf0Atom.bytes] := by
    refine extBufsMatch_cons ?_ (extBufsMatch_cons (seedExtBuf_matches _ _ _) (extBufsMatch_cons (rodata16ExtBuf_matches _ _ _ cstBe0_bytes_eq)
      (extBufsMatch_cons (rodata16ExtBuf_matches _ _ _ cstC00_bytes_eq)
      (extBufsMatch_cons (rodata16ExtBuf_matches _ _ _ cstC10_bytes_eq)
      (extBufsMatch_cons (rodata16ExtBuf_matches _ _ _ cstBf0_bytes_eq) (extBufsMatch_nil bases))))))
    refine stackExtBuf_matches hSt4Len (fun off w ev hm => ?_) (fun _ _ h => by cases h)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact extBuf_slot128_of_slice (by decide) (hSt4Hash16 0 (by decide))
    · exact extBuf_slot128_of_slice (by decide) (hSt4Hash16 1 (by decide))
    · exact extBuf_slot128_of_slice (by decide) (hSt4Hash16 2 (by decide))
    · exact extBuf_slot128_of_slice (by decide) (hSt4Hash16 3 (by decide))
    · exact extBuf_slot64_of_slice (by decide) hSpills4.1
    · exact extBuf_slot64_of_slice (by decide) hSpills4.2.1
    · exact extBuf_slotPtr_of_slice (by decide) (by simpa [val_encodeLE_w64_eq, bases, basesGenKp] using hSpills4.2.2.1)
    · exact extBuf_slotPtr_of_slice (by decide) (by simpa [val_encodeLE_w64_eq, bases, basesGenKp] using hSpills4.2.2.2)
  let senv4In : List ExtVal := .val rv :: senvB2PreCall
  have hSenv4 : (rv :: senvB2PreCall.map (ExtVal.eval bases)) = senv4In.map (ExtVal.eval bases) := rfl
  change _ ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (evalPromotedOps envCtx.symAddr ab cfg.tlsBase ((blk2.ops.drop 11).map PromotedOp.orig)
      (rv :: senvB2PreCall.map (ExtVal.eval bases)) [] fun e r => evalPromotedTerm blk2.term e r)
  rw [hSenv4]; have hB2DropSplit : blk2.ops.drop 11 = (blk2.ops.drop 11).take 35 ++ ((blk2.ops.drop 46).take 35 ++ blk2.ops.drop 81) := by
    have h1 := (List.take_append_drop 35 (blk2.ops.drop 11)).symm; have h2 := (List.take_append_drop 35 (blk2.ops.drop 46)).symm
    simp only [List.drop_drop, show 35 + 11 = 46 from rfl, show 35 + 46 = 81 from rfl] at h1 h2
    exact h1.trans (congrArg _ h2)
  have hT4All : ((stepExtOpsFast ecfgGenKp symMapGenKpExt allocaMapGenKpExt ((blk2.ops.drop 11).take 35) senv4In ebufs4).bind fun (e4a, b4a) =>
      (stepExtOpsFast ecfgGenKp symMapGenKpExt allocaMapGenKpExt ((blk2.ops.drop 46).take 35) e4a b4a).bind fun (e4b, b4b) =>
      (stepExtOpsFast ecfgGenKp symMapGenKpExt allocaMapGenKpExt (blk2.ops.drop 81) e4b b4b).bind fun (e4, b4) =>
        match b4 with
        | [eb4_0, eb4_1, eb4_2, eb4_3, eb4_4, eb4_5] =>
          some (extEnvAllExact e4a, extEnvAllExact e4b, extEnvAllExact e4,
            [67, 56, 100, 37, 35, 97, 96, 94, 92, 91, 58].map (extEnvGet e4), eb4_0.base, eb4_0.len, eb4_0.dq,
            eb4_1, eb4_2, eb4_3, eb4_4, eb4_5,
            lookupSlot 0 .w128 eb4_0.slots, lookupSlot 16 .w128 eb4_0.slots, lookupSlot 80 .w128 eb4_0.slots,
            lookupSlot 96 .w128 eb4_0.slots, lookupSlot 112 .w128 eb4_0.slots, lookupSlot 384 .w128 eb4_0.slots,
            lookupSlot 400 .w128 eb4_0.slots, lookupSlot 416 .w128 eb4_0.slots, lookupSlot 432 .w128 eb4_0.slots,
            lookupSlot 448 .w128 eb4_0.slots, lookupSlot 29456 .w128 eb4_0.slots, lookupSlot 29472 .w128 eb4_0.slots,
            lookupSlot 40 .w64 eb4_0.slots, lookupSlot 48 .w64 eb4_0.slots, lookupSlot 56 .w64 eb4_0.slots,
            lookupSlot 64 .w64 eb4_0.slots, lookupSlot 72 .w64 eb4_0.slots, lookupSlot 136 .w64 eb4_0.slots,
            lookupSlot 144 .w64 eb4_0.slots, lookupSlot 152 .w64 eb4_0.slots, lookupSlot 160 .w64 eb4_0.slots, lookupSlot 168 .w64 eb4_0.slots)
        | _ => none) =
      some (true, true, true, [.val (.int .w64 0#64), .ptr 0 27899, .ptr 0 28152, .val (.int .w64 544#64), .val (.int .w64 256#64),
         .ptr 0 27888, .ptr 0 30032, .ptr 0 29072, .ptr 0 17424, .ptr 0 8464, .ptr 6 0],
        ab 0, 29968, .full, ebSeed, ebBe0, ebC00, ebC10, ebBf0,
        some (.val (.v128 h0)), some (.val (.v128 h1)), some (.val (.v128 cstC10Val)), some (.val (.v128 cstC00Val)),
        some (.val (.v128 cstBf0Val)), some (.val (.v128 cstBe0Val)), some (.val (.v128 (dup2x64 (lane64 h1 1)))),
        some (.val (.v128 (dup2x64 (lane64 h1 0)))), some (.val (.v128 (dup2x64 (lane64 h0 1)))),
        some (.val (.v128 (dup2x64 (lane64 h0 0)))), some (.val (.v128 h2)), some (.val (.v128 h3)),
        some (.val (.int .w64 seedPtr)), some (.val (.int .w64 outPtr)), some (.ptr 0 3792), some (.ptr 0 17440),
        some (.ptr 0 28152), some (.ptr 0 27899), some (.ptr 0 10043), some (.ptr 0 11336), some (.ptr 0 10296), some (.ptr 0 8464)) := rfl
  rcases Option.bind_eq_some_iff.mp hT4All with ⟨⟨e4a, b4a⟩, hT4a, hT4bcAll⟩
  rcases Option.bind_eq_some_iff.mp hT4bcAll with ⟨⟨e4b, b4b⟩, hT4b, hT4cAll⟩
  rcases Option.bind_eq_some_iff.mp hT4cAll with ⟨⟨e4, b4⟩, hT4c, hB4Match⟩
  have hBases4a := stepExtOpsFast_preserves_bases hT4a hBases4; have hBases4b := stepExtOpsFast_preserves_bases hT4b hBases4a
  rcases b4 with _ | ⟨eb4_0, _ | ⟨eb4_1, _ | ⟨eb4_2, _ | ⟨eb4_3, _ | ⟨eb4_4, _ | ⟨eb4_5, _ | _⟩⟩⟩⟩⟩⟩ <;> try cases hB4Match
  simp only [Option.some.injEq, Prod.mk.injEq] at hB4Match
  rcases hB4Match with ⟨hEx4a, hEx4b, hEx4, hB4Sargs, hEb4Base, hEb4Len, hEb4Dq, hEb4_1, hEb4_2, hEb4_3, hEb4_4, hEb4_5,
    hLk0, hLk16, hLk80, hLk96, hLk112, hLk384,
    hLk400, hLk416, hLk432, hLk448, hLk29456, hLk29472,
    hLk40', hLk48', hLk56', hLk64', hLk72', hLk136',
    hLk144', hLk152', hLk160', hLk168'⟩
  subst hEb4_1 hEb4_2 hEb4_3 hEb4_4 hEb4_5; rw [hB2DropSplit, List.map_append, List.map_append]
  refine arm64WpFuncM_of_stepExtOpsFast (ecfg := ecfgGenKp) (bases := bases)
    (fun _ => hAlign) hBases4 hSym hAlloca rfl hEx4a hT4a hMatch4 fun m4a hM4a => ?_
  refine arm64WpFuncM_of_stepExtOpsFast (ecfg := ecfgGenKp) (bases := bases)
    (fun _ => hAlign) hBases4a hSym hAlloca hEx4a hEx4b hT4b hM4a fun m4b hM4b => ?_
  have hAppendNil : (blk2.ops.drop 81).map PromotedOp.orig = (blk2.ops.drop 81).map PromotedOp.orig ++ [] := (List.append_nil _).symm
  rw [hAppendNil]
  refine arm64WpFuncM_of_stepExtOpsFast (ecfg := ecfgGenKp) (bases := bases)
    (fun _ => hAlign) hBases4b hSym hAlloca hEx4b hEx4 hT4c hM4b fun m4 hM4 => ?_
  rcases extBufsMatch_cons_elim hM4 with ⟨c0_4, m4_1, rfl, hC0_4, hM4_1⟩; rcases extBufsMatch_cons_elim hM4_1 with ⟨c1_4, m4_2, rfl, hC1_4, hM4_2⟩
  rcases extBufsMatch_cons_elim hM4_2 with ⟨c2_4, m4_3, rfl, hC2_4, hM4_3⟩; rcases extBufsMatch_cons_elim hM4_3 with ⟨c3_4, m4_4, rfl, hC3_4, hM4_4⟩
  rcases extBufsMatch_cons_elim hM4_4 with ⟨c4_4, m4_5, rfl, hC4_4, hM4_5⟩; rcases extBufsMatch_cons_elim hM4_5 with ⟨c5_4, m4_6, rfl, hC5_4, hM4_6⟩
  have hNil4 := extBufsMatch_nil_elim hM4_6; subst hNil4; have hC1Eq := extBuf_unchanged_const hC1_4 rfl rfl seed.toList_length
  have hC2Eq := extBuf_unchanged_const hC2_4 rfl rfl (by rw [cstBe0_bytes_eq]; rfl)
  have hC3Eq := extBuf_unchanged_const hC3_4 rfl rfl (by rw [cstC00_bytes_eq]; rfl)
  have hC4Eq := extBuf_unchanged_const hC4_4 rfl rfl (by rw [cstC10_bytes_eq]; rfl)
  have hC5Eq := extBuf_unchanged_const hC5_4 rfl rfl (by rw [cstBf0_bytes_eq]; rfl); subst hC1Eq hC2Eq hC3Eq hC4Eq hC5Eq
  rcases hC0_4 with ⟨st5, hC0Eq, hSt5Len, hB5, hCb5, hCh5, hSl5⟩
  have hC0Match : eb4_0.Matches bases (.init eb4_0.base eb4_0.dq st5) := ⟨st5, rfl, hSt5Len, hB5, hCb5, hCh5, hSl5⟩
  rw [hC0Eq, hEb4Base, hEb4Dq]; rw [hEb4Len] at hSt5Len
  have hB2Term : blk2.term = .br 4 [67, 56, 100, 37, 35, 97, 96, 94, 92, 91, 58] := rfl; rw [hB2Term]
  simp only [evalPromotedOps, evalPromotedTerm, arm64WpFuncM_ret]; have hB4ArgsEq : envGetList (e4.map (ExtVal.eval bases))
      [67, 56, 100, 37, 35, 97, 96, 94, 92, 91, 58] = b4Args (ab 0) (envCtx.symAddr 3) 0 := by
    rw [envGetList_extVal_eval, hB4Sargs]; rfl
  rw [hB4ArgsEq]
  have hW128_rho : ∀ k < 2, word128OfBytesLE hash64 (16 * k) = word128OfBytesLE (hash64.take 32) (16 * k) := by
    have hGen : ∀ (bs : List (BitVec 8)) (k : Nat), k < 2 → word128OfBytesLE bs (16 * k) = word128OfBytesLE (bs.take 32) (16 * k) := by
      intro bs k hk
      have hW32 : ∀ off, off + 4 ≤ 32 → AsmCore.word32OfBytesLE bs off = AsmCore.word32OfBytesLE (bs.take 32) off := by
        intro off hOff
        have hB : ∀ j < 4, bs.getD (off + j) 0#8 = (bs.take 32).getD (off + j) 0#8 := by
          intro j hj; simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : off + j < 32)]
        have hB0 : bs.getD off 0#8 = (bs.take 32).getD off 0#8 := by simpa using hB 0 (by omega)
        simp only [AsmCore.word32OfBytesLE, hB0, hB 1 (by omega), hB 2 (by omega), hB 3 (by omega)]
      simp only [word128OfBytesLE, word64OfBytesLE, hW32 (16 * k) (by omega), hW32 (16 * k + 4) (by omega),
        hW32 (16 * k + 8) (by omega), hW32 (16 * k + 8 + 4) (by omega)]
    exact hGen hash64
  have hInv5 : Phase1AStack (ab 0) seedPtr outPtr seed st5 := by
    have hP64 : ∀ {o d}, lookupSlot o .w64 eb4_0.slots = some (.ptr 0 d) → (st5.drop o).take 8 = leBytes64 (ab 0 + BitVec.ofNat 64 d) :=
      fun h => by simpa only [val_encodeLE_w64_eq, bases, basesGenKp] using extBuf_get_slotPtr hC0Match h
    have hV128 : ∀ {o v}, lookupSlot o .w128 eb4_0.slots = some (.val (.v128 v)) → (st5.drop o).take 16 = leBytes128 v :=
      fun h => by simpa only [val_encodeLE_w128_eq] using (hC0Match.get_slot128 h).2
    refine ⟨hSt5Len, ?_, by simpa only [val_encodeLE_w64_eq] using (hC0Match.get_slot64 hLk40').2,
      by simpa only [val_encodeLE_w64_eq] using (hC0Match.get_slot64 hLk48').2,
      hP64 hLk56', hP64 hLk64', hP64 hLk72', hV128 hLk80, hV128 hLk96, hV128 hLk112,
      hP64 hLk136', hP64 hLk144', hP64 hLk152', hP64 hLk160', hP64 hLk168', hV128 hLk384, ?_, ?_, ?_, ?_, ?_⟩
    · have hA : (st5.drop 0).take 16 = hash64.take 16 := by
        rw [(hC0Match.get_slot128 hLk0).2, leBytes128_word128OfBytesLE_slice (by omega), List.drop_zero]
      have hB : (st5.drop 16).take 16 = (hash64.drop 16).take 16 := by
        rw [(hC0Match.get_slot128 hLk16).2, leBytes128_word128OfBytesLE_slice (by omega)]
      have hD := slice_eq_of_concat16 (bs := hash64) (off := 0) (a := hash64.take 16) (by simp) rfl
      simpa only [List.drop_zero] using (slice_eq_of_concat16 hA hB).trans hD.symm
    · have h := (hC0Match.get_slot128 hLk400).2
      rw [val_encodeLE_w128_eq, show h1 = word128OfBytesLE (hash64.take 32) 16 from hW128_rho 1 (by decide),
        rhoDupVec_eq_dup2d1 (k := 1)] at h; exact h
    · have h := (hC0Match.get_slot128 hLk416).2
      rw [val_encodeLE_w128_eq, show h1 = word128OfBytesLE (hash64.take 32) 16 from hW128_rho 1 (by decide),
        rhoDupVec_eq_dup2d0 (k := 1)] at h; exact h
    · have h := (hC0Match.get_slot128 hLk432).2
      rw [val_encodeLE_w128_eq, show h0 = word128OfBytesLE (hash64.take 32) 0 from hW128_rho 0 (by decide),
        rhoDupVec_eq_dup2d1 (k := 0)] at h; exact h
    · have h := (hC0Match.get_slot128 hLk448).2
      rw [val_encodeLE_w128_eq, show h0 = word128OfBytesLE (hash64.take 32) 0 from hW128_rho 0 (by decide),
        rhoDupVec_eq_dup2d0 (k := 0)] at h; exact h
    · have hA : (st5.drop 29456).take 16 = (hash64.drop 32).take 16 := by
        rw [(hC0Match.get_slot128 hLk29456).2, leBytes128_word128OfBytesLE_slice (by omega)]
      have hB : (st5.drop 29472).take 16 = (hash64.drop 48).take 16 := by
        rw [(hC0Match.get_slot128 hLk29472).2, leBytes128_word128OfBytesLE_slice (by omega)]
      exact (slice_eq_of_concat16 hA hB).trans (slice_eq_of_concat16 (bs := hash64) (off := 32) rfl rfl).symm
  have hEndEq : (interpBufMem arm64V4Arch.logic [.init (ab 0) .full st5, .init ebSeed.base ebSeed.dq seed.toList,
       .init ebBe0.base ebBe0.dq cst16_offbe0Atom.bytes,
       .init ebC00.base ebC00.dq cst16_offc00Atom.bytes,
       .init ebC10.base ebC10.dq cst16_offc10Atom.bytes,
       .init ebBf0.base ebBf0.dq cst16_offbf0Atom.bytes] ∗
     (ptsTo (envCtx.symAddr 3) .discarded keccakRcAtom.bytes ∗ F)) =
    Phase1AFullSep envCtx ab dqSeed seedPtr seed st5 F := by
    simp only [Phase1AFullSep, ebSeed, seedExtBuf, ebBe0, ebC00, ebC10, ebBf0, rodata16ExtBuf,
      interpBufMem_arm64_init, interpBufMem_arm64_nil, AtomSep.sepConj_emp]; sep_perm
  exact AtomSep.Entails.trans (entails_of_eq hEndEq) (hCont st5 hInv5)

set_option maxHeartbeats 400000 in
private theorem phase1A_b1tail_b2_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {dqSeed : Dfrac} {seedPtr outPtr : BitVec 64}
    {seed : List.Vector (BitVec 8) 64} {F : SepProp} {stack0 : List (BitVec 8)}
    (hCalls : GenKpSampleCallsOk envCtx) (hAlign : (ab 0).toNat % 16 = 0) (hBase : (ab 0).toNat + 29968 ≤ 2 ^ 64) (hLen0 : stack0.length = 29968)
    (hSpills0 : (stack0.drop 48).take 8 = Val.encodeLE .w64 (.int .w64 outPtr) ∧
      (stack0.drop 160).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10296#64)) ∧
      (stack0.drop 168).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 8464#64)))
    (hCont : ∀ stack : List (BitVec 8), Phase1AStack (ab 0) seedPtr outPtr seed stack → Phase1AFullSep envCtx ab dqSeed seedPtr seed stack F ⊢
      GenKpWpBlk envCtx cfg ab onExit post tailPost 4 (b4Args (ab 0) (envCtx.symAddr 3) 0)) :
    Phase1AFullSep envCtx ab dqSeed seedPtr seed stack0 F ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) ((genKpBlk 1).ops.drop 67)
      (senv67List.map (ExtVal.eval (basesGenKp (ab 0) seedPtr envCtx)))
      (fun env => wpTerm arm64V4Arch .erased envCtx 1 (wpBlockTerm arm64V4Arch .erased envCtx cfg mlkemV5GenKp_l1 ab
          (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5GenKp_l1.allocas ab ∗ post rets))
          (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5GenKp_l1.allocas ab ∗ tailPost rets))
          (fun o _ => onExit o))
        (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5GenKp_l1.allocas ab ∗ post rets))
        (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5GenKp_l1.allocas ab ∗ tailPost rets))
        (genKpBlk 1).term env) := by
  let blk1 := genKpBlk 1
  let blk2 := genKpBlk 2
  let bases := basesGenKp (ab 0) seedPtr envCtx
  have hAlloca := allocaMapGenKpExt_sound (bases := bases) (ab := ab) rfl
  have hSym := symMapGenKpExt_sound (bases := bases) (symAddr := envCtx.symAddr) rfl rfl rfl rfl rfl
  let F1 := ptsTo (envCtx.symAddr 3) .discarded keccakRcAtom.bytes ∗ ptsTo (envCtx.symAddr 4) .discarded cst16_offbe0Atom.bytes ∗
    ptsTo (envCtx.symAddr 5) .discarded cst16_offc00Atom.bytes ∗
    ptsTo (envCtx.symAddr 6) .discarded cst16_offc10Atom.bytes ∗
    ptsTo (envCtx.symAddr 7) .discarded cst16_offbf0Atom.bytes ∗ F
  let ebSt0 := stackExtBuf (ab 0) stack0 [(48, .w64, .val (.int .w64 outPtr)), (160, .w64, .ptr 0 10296), (168, .w64, .ptr 0 8464)]
  let ebSeed := seedExtBuf seedPtr dqSeed seed
  have hBases1 : ∀ i eb, ([ebSt0, ebSeed] : List ExtBuf)[i]? = some eb → eb.base = bases i := by
    intro i eb h; rcases i with _ | _ | _ <;>
      simp [ebSt0, stackExtBuf, ebSeed, seedExtBuf, bases, basesGenKp] at h ⊢ <;> subst h <;> rfl
  have hMatch1 : ExtBufsMatch bases [ebSt0, ebSeed] [.init (ab 0) .full stack0, .init seedPtr dqSeed seed.toList] := by
    refine extBufsMatch_cons ?_ (extBufsMatch_cons (seedExtBuf_matches _ _ _) (extBufsMatch_nil bases))
    refine stackExtBuf_matches hLen0 (fun off w ev hm => ?_) (fun _ _ h => by cases h)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact extBuf_slot64_of_slice (by decide) hSpills0.1
    · exact extBuf_slotPtr_of_slice (by decide) (by simpa [val_encodeLE_w64_eq, bases, basesGenKp] using hSpills0.2.1)
    · exact extBuf_slotPtr_of_slice (by decide) (by simpa [val_encodeLE_w64_eq, bases, basesGenKp] using hSpills0.2.2)
  have hT12 : (stepExtOpsFast ecfgGenKp symMapGenKpExt allocaMapGenKpExt (blk1.ops.drop 67) senv67List [ebSt0, ebSeed]).bind (fun (e2, b2) =>
          let sargs2 := [21, 19, 15, 10, 2, 96, 95, 94, 93, 92, 17, 5, 67, 53, 41].map (extEnvGet e2)
          (stepExtOpsFast ecfgGenKp symMapGenKpExt allocaMapGenKpExt (blk2.ops.take 10) sargs2.reverse b2).bind (fun (e3, b3) =>
              match b3 with
              | [eb3_0, eb3_1] =>
                  some (extEnvAllExact e2, sargs2, e3, eb3_0.base, eb3_0.len, eb3_0.dq, eb3_1,
                        lookupSlot 27888 .w128 eb3_0.slots, lookupSlot 27904 .w128 eb3_0.slots,
                        lookupSlot 27920 .w8 eb3_0.slots,
                        lookupSlot 29072 .w64 eb3_0.slots, lookupSlot 29080 .w64 eb3_0.slots,
                        lookupSlot 29088 .w64 eb3_0.slots, lookupSlot 29096 .w64 eb3_0.slots,
                        lookupSlot 40 .w64 eb3_0.slots, lookupSlot 48 .w64 eb3_0.slots,
                        lookupSlot 160 .w64 eb3_0.slots, lookupSlot 168 .w64 eb3_0.slots)
              | _ => none)) =
      some (true, sargs2Lit, senvB2PreCall, ab 0, 29968, .full, ebSeed, some (.val (.v128 (word128OfBytesLE seed.toList 0))),
            some (.val (.v128 (word128OfBytesLE seed.toList 16))),
            some (.val (.int .w8 3#8)),
            some (.ptr 0 27888), some (.val (.int .w64 33#64)),
            some (.ptr 0 27888), some (.val (.int .w64 33#64)),
            some (.ptr 1 0), some (.val (.int .w64 outPtr)),
            some (.ptr 0 10296), some (.ptr 0 8464)) := rfl
  rcases Option.bind_eq_some_iff.mp hT12 with ⟨⟨e2, b2⟩, hT1, hRest2⟩; rcases Option.bind_eq_some_iff.mp hRest2 with ⟨⟨e3, b3⟩, hT3, hB3Match⟩
  rcases b3 with _ | ⟨eb3_0, _ | ⟨eb3_1, _ | _⟩⟩ <;> try cases hB3Match
  simp only [Option.some.injEq, Prod.mk.injEq] at hB3Match
  rcases hB3Match with ⟨hEx2, hSargs2Eq, hE3Eq, hEb3Base, hEb3Len, hEb3Dq, hEb3_1,
    hLk27888, hLk27904, hLk27920, hLk29072, hLk29080, hLk29088, hLk29096,
    hLk40, hLk48, hLk160, hLk168⟩
  subst hE3Eq hEb3_1; rw [hSargs2Eq] at hT3; have hBases2 := stepExtOpsFast_preserves_bases hT1 hBases1
  have hM1Eq : Phase1AFullSep envCtx ab dqSeed seedPtr seed stack0 F =
      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack0, .init seedPtr dqSeed seed.toList] ∗ F1) := by
    simp only [Phase1AFullSep, F1, interpBufMem_arm64_init, interpBufMem_arm64_nil, AtomSep.sepConj_emp]; sep_perm
  refine AtomSep.Entails.trans (entails_of_eq hM1Eq) ?_
  have hAppNil : blk1.ops.drop 67 = blk1.ops.drop 67 ++ [] := (List.append_nil _).symm
  change _ ⊢ wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) (blk1.ops.drop 67) _ _
  rw [hAppNil]
  refine wpOps_of_stepExtOpsFast (ecfg := ecfgGenKp) (bases := bases) (fun _ => hAlign) hBases1 hSym hAlloca rfl hEx2 hT1 hMatch1 fun m2 hM2 => ?_
  simp only [wpOps]
  have hB1Term : (genKpBlk 1).term = .br 2 [21, 19, 15, 10, 2, 96, 95, 94, 93, 92, 17, 5, 67, 53, 41] := rfl; rw [hB1Term]; simp only [wpTerm]
  refine arm64WpPromotedBlock_kept29968_elim hBase ?_
  have hB2 : mlkemV5GenKp_l1.blocks[2]? = some blk2 := rfl
  have hPromote2 : (promoteBlock (keptAllocaPlan 29968) 2 blk2).ops = blk2.ops.map .orig := by simp [promoteBlock, keptAllocaPlan, promoteOps_empty]
  refine AtomSep.Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_genKp_sample)
  rw [evalPromotedBlockStep_of_eq mlkemV5GenKp_l1 (keptAllocaPlan 29968) envCtx.symAddr ab cfg.tlsBase 2 hB2 _ [], hPromote2]
  have hArgs2 : envGetList (e2.map (ExtVal.eval bases))
      [21, 19, 15, 10, 2, 96, 95, 94, 93, 92, 17, 5, 67, 53, 41] = sargs2Lit.map (ExtVal.eval bases) := by
    rw [envGetList_extVal_eval, hSargs2Eq]
  rw [hArgs2]; have hBlk2Split : blk2.ops.map PromotedOp.orig = (blk2.ops.take 10).map PromotedOp.orig ++
      (PromotedOp.orig (.call 2 1 [19, 18, 17]) :: (blk2.ops.drop 11).map PromotedOp.orig) := rfl
  rw [hBlk2Split, ← List.map_reverse]
  refine arm64WpFuncM_of_stepExtOpsFast (ecfg := ecfgGenKp) (bases := bases) (fun _ => hAlign) hBases2 hSym hAlloca rfl rfl hT3 hM2 fun m3 hM3 => ?_
  rcases extBufsMatch_cons_elim hM3 with ⟨c0_3, m3', rfl, hC0_3, hM3'⟩; rcases extBufsMatch_cons_elim hM3' with ⟨c1_3, m3'', rfl, hC1_3, hM3''⟩
  have hNil3 := extBufsMatch_nil_elim hM3''; subst hNil3; have hC1Eq := extBuf_unchanged_const hC1_3 rfl rfl seed.toList_length; subst hC1Eq
  rcases hC0_3 with ⟨st3, hC0Eq, hSt3Len, hB3, hCb3, hCh3, hSl3⟩
  have hC0Match : eb3_0.Matches bases (.init eb3_0.base eb3_0.dq st3) := ⟨st3, rfl, hSt3Len, hB3, hCb3, hCh3, hSl3⟩
  rw [hC0Eq, hEb3Base, hEb3Dq]; rw [hEb3Len] at hSt3Len
  let msg := seed.toList.take 32 ++ [3#8]
  have hMsgLen : msg.length = 33 := by simp [msg, seed.toList_length]
  have hMsgSlice : (st3.drop 27888).take 33 = msg := by
    have h0 : (st3.drop 27888).take 16 = (seed.toList.drop 0).take 16 := by
      rw [(hC0Match.get_slot128 hLk27888).2, leBytes128_word128OfBytesLE_slice (by rw [seed.toList_length]; decide)]
    have h1 : (st3.drop 27904).take 16 = (seed.toList.drop 16).take 16 := by
      rw [(hC0Match.get_slot128 hLk27904).2, leBytes128_word128OfBytesLE_slice (by rw [seed.toList_length]; decide)]
    have h2 : (st3.drop 27920).take 1 = [3#8] := extBuf_get_slot8 hC0Match hLk27920
    have h32 : (st3.drop 27888).take 32 = seed.toList.take 32 := by
      rw [slice_eq_of_concat16 h0 h1]; simpa only [List.drop_zero] using (slice_eq_of_concat16 (bs := seed.toList) (off := 0) rfl rfl).symm
    have hSp : (st3.drop 27888).take 33 = (st3.drop 27888).take 32 ++ ((st3.drop 27888).drop 32).take 1 := by
      have hEq := (List.take_append_drop 32 ((st3.drop 27888).take 33)).symm; rw [List.take_take, List.drop_take] at hEq; simpa using hEq
    rw [hSp, h32, List.drop_drop, h2]
  have hDescSlice : (st3.drop 29072).take 32 = keccakSlicePairBytes (ab 0 + 27888#64) msg.length (ab 0 + 27888#64) msg.length := by
    have h0 : (st3.drop 29072).take 8 = leBytes64 (ab 0 + 27888#64) := by
      simpa only [val_encodeLE_w64_eq, bases, basesGenKp] using extBuf_get_slotPtr hC0Match hLk29072
    have h1 : (st3.drop 29080).take 8 = leBytes64 33#64 := by simpa only [val_encodeLE_w64_eq] using (hC0Match.get_slot64 hLk29080).2
    have h2 : (st3.drop 29088).take 8 = leBytes64 (ab 0 + 27888#64) := by
      simpa only [val_encodeLE_w64_eq, bases, basesGenKp] using extBuf_get_slotPtr hC0Match hLk29088
    have h3 : (st3.drop 29096).take 8 = leBytes64 33#64 := by simpa only [val_encodeLE_w64_eq] using (hC0Match.get_slot64 hLk29096).2
    have h01 : (st3.drop 29072).take 16 = leBytes64 (ab 0 + 27888#64) ++ leBytes64 33#64 := by
      have hSp := (List.take_append_drop 8 ((st3.drop 29072).take 16)).symm
      rw [List.take_take, List.drop_take, List.drop_drop] at hSp; simpa [h0, h1] using hSp
    have h23 : (st3.drop 29088).take 16 = leBytes64 (ab 0 + 27888#64) ++ leBytes64 33#64 := by
      have hSp := (List.take_append_drop 8 ((st3.drop 29088).take 16)).symm
      rw [List.take_take, List.drop_take, List.drop_drop] at hSp; simpa [h2, h3] using hSp
    rw [slice_eq_of_concat16 h01 h23, hMsgLen]; simp [keccakSlicePairBytes, List.append_assoc]
  simp only [evalPromotedOps]; have hKArgs : envGetList (senvB2PreCall.map (ExtVal.eval bases)) [19, 18, 17] =
      [.int .w64 (ab 0 + 29072#64), .int .w64 (ab 0 + 10032#64), .int .w64 (ab 0 + 17424#64)] := by
    simp only [envGetList, List.map_cons, List.map_nil, extEnvGet_eval]; rfl
  rw [hKArgs]
  let old0 := (st3.drop 10032).take 64
  let old1 := (st3.drop 17424).take 64
  let Fk := (ptsTo (ab 0) .full (st3.take 10032) ∗ ptsTo (ab 0 + 10096#64) .full ((st3.drop 10096).take (17424 - 10096)) ∗
     ptsTo (ab 0 + 17488#64) .full ((st3.drop 17488).take (27888 - 17488)) ∗
     ptsTo (ab 0 + 27921#64) .full ((st3.drop 27921).take (29072 - 27921)) ∗
     ptsTo (ab 0 + 29104#64) .full (st3.drop 29104)) ∗
    ptsTo seedPtr dqSeed seed.toList ∗ F1
  refine arm64WpFuncM_call (spec := keccak2_72_06FullV4Spec 1 .full .full (ab 0 + 27888#64) msg old0 old1)
    (F := Fk) (hCalls.keccak72_06_ok (ab 0 + 27888#64) msg old0 old1) ?_ ?_
  · have hSplit := ptsTo_keccak_split4 (base := ab 0) hSt3Len
    have hPreEq : (interpBufMem arm64V4Arch.logic [.init (ab 0) .full st3, .init ebSeed.base ebSeed.dq seed.toList] ∗ F1) =
        ((ptsTo (ab 0 + 29072#64) .full (keccakSlicePairBytes (ab 0 + 27888#64) msg.length (ab 0 + 27888#64) msg.length) ∗
          ptsTo (ab 0 + 27888#64) .full msg ∗
          ptsTo (ab 0 + 10032#64) .full old0 ∗
          ptsTo (ab 0 + 17424#64) .full old1) ∗ Fk) := by
      simp only [ebSeed, seedExtBuf, interpBufMem_arm64_init, interpBufMem_arm64_nil, AtomSep.sepConj_emp, Fk, old0, old1]
      rw [hSplit, hDescSlice, hMsgSlice]; sep_perm
    refine AtomSep.Entails.trans (entails_of_eq hPreEq) ?_
    simp only [keccak2_72_06FullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
    have hMsgBnd : (ab 0 + 27888#64).toNat + msg.length ≤ 2 ^ 64 := bv64_add_toNat_le hBase (by rw [hMsgLen]; omega)
    refine arm64V4Arch.logic.sepConj_mono (arm64V4Arch.logic.pure_sepConj_intro_left
        ⟨by omega, hMsgBnd, by simp [old0, hSt3Len], by simp [old1, hSt3Len]⟩ (AtomSep.Entails.refl _))
      (AtomSep.Entails.refl _)
  · intro retVals
    simp only [keccak2_72_06FullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
    let hash64 := sha3_512List msg
    have hHashLen : hash64.length = 64 := sha3_512List_length msg
    let st4 := st3.take 10032 ++ hash64 ++ (st3.drop 10096).take (17424 - 10096) ++ hash64 ++
      (st3.drop 17488).take (27888 - 17488) ++ (st3.drop 27888).take 33 ++
      (st3.drop 27921).take (29072 - 27921) ++ (st3.drop 29072).take 32 ++
      st3.drop 29104
    have hJoin := ptsTo_keccak_join4 (base := ab 0) hSt3Len hHashLen hHashLen
    have hPostEq : (Fk ∗ (ptsTo (ab 0 + 29072#64) .full (keccakSlicePairBytes (ab 0 + 27888#64) msg.length (ab 0 + 27888#64) msg.length) ∗
        ptsTo (ab 0 + 27888#64) .full msg ∗
        ptsTo (ab 0 + 10032#64) .full hash64 ∗
        ptsTo (ab 0 + 17424#64) .full hash64 ∗ ⌜retVals.length = 1⌝)) =
        (⌜retVals.length = 1⌝ ∗ (interpBufMem arm64V4Arch.logic [.init (ab 0) .full st4, .init seedPtr dqSeed seed.toList,
             .init (envCtx.symAddr 4) .discarded cst16_offbe0Atom.bytes,
             .init (envCtx.symAddr 5) .discarded cst16_offc00Atom.bytes,
             .init (envCtx.symAddr 6) .discarded cst16_offc10Atom.bytes,
             .init (envCtx.symAddr 7) .discarded cst16_offbf0Atom.bytes] ∗
           (ptsTo (envCtx.symAddr 3) .discarded keccakRcAtom.bytes ∗ F))) := by
      simp only [Fk, F1, interpBufMem_arm64_init, interpBufMem_arm64_nil, AtomSep.sepConj_emp]
      rw [← hDescSlice, ← hMsgSlice]; have hJ := hJoin; dsimp only at hJ; rw [← hJ]; sep_perm
    refine AtomSep.Entails.trans (entails_of_eq hPostEq) (arm64V4Arch.logic.pure_sepConj_elim_left fun hRetLen => ?_)
    cases retVals with | nil => cases hRetLen | cons rv restR =>
    cases restR with | cons _ _ => cases hRetLen | nil =>
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
    have hSt4Len : st4.length = 29968 := by simp [st4, hSt3Len, hHashLen]
    have hSt4Prefix : ∀ {qOff qLen : Nat}, qOff + qLen ≤ 10032 → (st4.drop qOff).take qLen = (st3.drop qOff).take qLen := by
      intro qOff qLen hQ; simp only [st4, List.append_assoc]
      have hL : (st3.take 10032).length = 10032 := by simp [hSt3Len]
      rw [List.drop_append, hL, show qOff - 10032 = 0 by omega, List.drop_zero,
        List.take_append_of_le_length (by simp [hSt3Len]; omega), List.drop_take, List.take_take]
      simp [Nat.min_eq_left (by omega : qLen ≤ 10032 - qOff)]
    have hSt4Hash : (st4.drop 10032).take 64 = hash64 := by
      simp only [st4, List.append_assoc]
      have hL : (st3.take 10032).length = 10032 := by simp [hSt3Len]
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hL,
        Nat.sub_self, List.drop_zero, List.take_append_of_le_length (by omega),
        show 64 = hash64.length from hHashLen.symm, List.take_length]
    have hSpills4 : (st4.drop 40).take 8 = Val.encodeLE .w64 (.int .w64 seedPtr) ∧ (st4.drop 48).take 8 = Val.encodeLE .w64 (.int .w64 outPtr) ∧
        (st4.drop 160).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10296#64)) ∧
        (st4.drop 168).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 8464#64)) :=
      ⟨by rw [hSt4Prefix (by decide)]; simpa [bases, basesGenKp] using extBuf_get_slotPtr hC0Match hLk40,
       by rw [hSt4Prefix (by decide)]; exact (hC0Match.get_slot64 hLk48).2,
       by rw [hSt4Prefix (by decide)]; simpa [bases, basesGenKp] using extBuf_get_slotPtr hC0Match hLk160,
       by rw [hSt4Prefix (by decide)]; simpa [bases, basesGenKp] using extBuf_get_slotPtr hC0Match hLk168⟩
    exact phase1A_b2post_ok hAlign hSt4Len hSt4Hash hSpills4 hCont
private theorem phase1A_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {dqSeed : Dfrac} {seedPtr outPtr : BitVec 64}
    {seed : List.Vector (BitVec 8) 64} {F : SepProp} (hCalls : GenKpSampleCallsOk envCtx) (hAlign : (ab 0).toNat % 16 = 0)
    (hBase : (ab 0).toNat + 29968 ≤ 2 ^ 64)
    (hCont : ∀ stack : List (BitVec 8), Phase1AStack (ab 0) seedPtr outPtr seed stack →
      (ptsTo (ab 0) .full stack ∗ ptsTo seedPtr dqSeed seed.toList ∗
       ptsTo (envCtx.symAddr 3) .discarded keccakRcAtom.bytes ∗ ptsTo (envCtx.symAddr 4) .discarded cst16_offbe0Atom.bytes ∗
       ptsTo (envCtx.symAddr 5) .discarded cst16_offc00Atom.bytes ∗ ptsTo (envCtx.symAddr 6) .discarded cst16_offc10Atom.bytes ∗
       ptsTo (envCtx.symAddr 7) .discarded cst16_offbf0Atom.bytes ∗ F) ⊢
      GenKpWpBlk envCtx cfg ab onExit post tailPost 4 (b4Args (ab 0) (envCtx.symAddr 3) 0)) :
    (ptsToUninit (ab 0) 29968 ∗ ptsTo seedPtr dqSeed seed.toList ∗ ptsTo (envCtx.symAddr 3) .discarded keccakRcAtom.bytes ∗
     ptsTo (envCtx.symAddr 4) .discarded cst16_offbe0Atom.bytes ∗
     ptsTo (envCtx.symAddr 5) .discarded cst16_offc00Atom.bytes ∗
     ptsTo (envCtx.symAddr 6) .discarded cst16_offc10Atom.bytes ∗
     ptsTo (envCtx.symAddr 7) .discarded cst16_offbf0Atom.bytes ∗ F) ⊢
    GenKpWpBlk envCtx cfg ab onExit post tailPost 0 [.int .w64 seedPtr, .int .w64 outPtr] :=
  phase1A_b0_ok fun hWf0 =>
    phase1A_b1uninit_ok hCalls hBase hWf0 fun _ hLen0 hSpills0 =>
      phase1A_b1tail_b2_ok hCalls hAlign hBase hLen0 hSpills0 hCont

/-! ## Section 5: Phase 1B Keccak-f1600 Automation & All 8 24-Round Loops -/

private def basesKeccak (stackBase rcBase : BitVec 64) (r : Nat) : Nat → BitVec 64
  | 0 => stackBase
  | 1 => rcBase
  | 2 => BitVec.ofNat 64 (8 * r)
  | 99 => rcBase + BitVec.ofNat 64 (8 * r)
  | _ => 0#64
private def keepOutside (lo hi : Nat) (qOff qLen : Nat) : Bool := Nat.ble (qOff + qLen) lo || Nat.ble hi qOff
private def keepDisjointSlots16 (slots : List Nat) (qOff qLen : Nat) : Bool :=
  slots.all fun s => decide (qOff + qLen ≤ s ∨ s + 16 ≤ qOff)
private def keccakLanesVal (lanes : List Nat) (s0 s1 : KeccakState) : List Val := lanes.map fun k => .v128 (dualLane s0 s1 k)
private theorem keepDisjoint_of_keccakPres {slots writtenOffs : List Nat}
    {stack stack' : List (BitVec 8)} (hSub : ∀ o ∈ slots, o ∈ writtenOffs)
    (hPres : ∀ i, (∀ o ∈ slots, i < o ∨ o + 16 ≤ i) → stack'[i]? = stack[i]?) :
    ∀ qOff qLen, keepDisjointSlots16 writtenOffs qOff qLen = true → (stack'.drop qOff).take qLen = (stack.drop qOff).take qLen := by
  intro qOff qLen hK; simp only [keepDisjointSlots16, List.all_eq_true, decide_eq_true_eq] at hK
  exact MlKemV5RejKeccak.list_take_drop_eq_of_getElem? fun k hk =>
    hPres (qOff + k) fun o ho => by have := hK o (hSub o ho); omega
private theorem keccakLoop_flat_genKp {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {bid exitBid : BlockId} {kcfg : MlKemV5RejKeccak.KeccakLoopCfg}
    {writtenOffs : List Nat} {inSpills : List (Nat × Nat)} {s0_k s1_k : KeccakState} {passVals : List Val}
    {stack : List (BitVec 8)} (hChk : MlKemV5RejKeccak.checkKeccak24Flat mlkemV5GenKp_l1 bid exitBid 29968 kcfg = true)
    (hSub : ∀ o ∈ kcfg.slots.map Prod.fst, o ∈ writtenOffs)
    (hInSub : kcfg.inSlots.all (fun p => match p.2 with | none => true | some k => (p.1.toNat, k) ∈ inSpills) = true)
    (hLen : stack.length = 29968) (hIn : ∀ o k, (o, k) ∈ inSpills → (stack.drop o).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0_k s1_k k)))
    (hNext : ∀ stack', stack'.length = 29968 → (∀ qOff qLen, keepDisjointSlots16 writtenOffs qOff qLen = true →
        (stack'.drop qOff).take qLen = (stack.drop qOff).take qLen) →
      (∀ p ∈ kcfg.outSlots, ∀ k, p.2 = some k →
        (stack'.drop p.1.toNat).take 16 = Val.encodeLE .w128 (.v128 (dualLane (keccakF1600 s0_k) (keccakF1600 s1_k) k))) →
      GenKpReach symAddr ab tls Stop rs exitBid
        (KeccakNeonPermute.evalLoopExitArgs (ab 0) (keccakF1600 s0_k) (keccakF1600 s1_k) (symAddr 3) passVals kcfg.exitArgs) stack') :
    GenKpReach symAddr ab tls Stop rs bid (KeccakNeonPermute.evalLoopParams (ab 0) s0_k s1_k (symAddr 3) 0#64 passVals kcfg.params) stack := by
  refine MlKemV5RejKeccak.bufReaches_keccak24_of_check (stkIdx := 0) (rcIdx := 1) kcfg hChk (by decide) (by decide) hLen ?_ rfl rfl ?_
  · intro p hp k hk
    have hMem := List.all_eq_true.mp hInSub p hp; simp only [hk, decide_eq_true_eq] at hMem
    exact (hIn p.1.toNat k hMem).trans (val_encodeLE_w128_eq _)
  · intro stack' hLen' hOut' hPres'
    exact hNext stack' hLen' (keepDisjoint_of_keccakPres hSub hPres') (fun p hp k hk => (hOut' p hp k hk).trans (val_encodeLE_w128_eq _).symm)
private def kLoop1Slots : List Nat := [1600, 1616, 1632, 1648, 1664, 1680, 2192, 2208, 2240]
private def kLoop1Lanes : List Nat := [18, 19, 2, 7, 8, 11, 15, 0, 5, 10, 23, 22, 24, 12, 1, 21, 20, 17, 16, 6, 9, 14, 13]
private def kLoop1ExitLanes : List Nat := [18, 19, 2, 7, 8, 11, 15, 0, 5, 10, 23, 22, 24, 12, 21, 20, 17, 16, 6, 9, 14, 13]
private def kLoop1Cfg : MlKemV5RejKeccak.KeccakLoopCfg :=
  .ofSpills (.rcOff :: (List.range 10).map .pass ++ [.rcBase] ++ kLoop1Lanes.map .lane)
    [(1648, 3), (2208, 4)] [(1648, 3), (2208, 4), (1600, 1)] kLoop1Slots
    ((List.range 10).map .pass ++ [.rcBase] ++ kLoop1ExitLanes.map .lane)
private theorem checkKLoop1 : MlKemV5RejKeccak.checkKeccak24Flat mlkemV5GenKp_l1 5 9 29968 kLoop1Cfg = true := by decide
private def kLoop2Slots : List Nat := [1408, 1424, 1520, 1536, 1552, 1568, 1584, 1936, 2112, 2160, 2224, 2240]
private def kLoop2Lanes : List Nat := [5, 8, 22, 10, 16, 11, 9, 14, 0, 24, 6, 20, 17, 12, 21, 2, 13, 15, 1, 19, 18, 3, 23]
private def kLoop2ExitLanes : List Nat := [5, 8, 22, 10, 16, 11, 9, 14, 0, 24, 6, 20, 17, 12, 21, 13, 15, 19, 18, 3, 23]
private def kLoop2Cfg : MlKemV5RejKeccak.KeccakLoopCfg :=
  .ofSpills (.rcOff :: (List.range 10).map .pass ++ [.rcBase] ++ kLoop2Lanes.map .lane)
    [(2224, 4), (1520, 7)] [(2224, 4), (1520, 7), (1408, 1), (1424, 2)] kLoop2Slots
    ((List.range 10).map .pass ++ [.rcBase] ++ kLoop2ExitLanes.map .lane)
private theorem checkKLoop2 : MlKemV5RejKeccak.checkKeccak24Flat mlkemV5GenKp_l1 10 14 29968 kLoop2Cfg = true := by decide
private def kLoop3Slots : List Nat := [1376, 1392, 1456, 1472, 1488, 1504, 1856, 1920, 2192, 2240]
private def kLoop3Lanes : List Nat := [10, 13, 18, 11, 6, 14, 7, 9, 20, 22, 24, 21, 16, 17, 12, 15, 1, 2, 19, 23, 5, 3, 0]
private def kLoop3Cfg : MlKemV5RejKeccak.KeccakLoopCfg :=
  .ofSpills (.rcOff :: (List.range 10).map .pass ++ [.rcBase] ++ kLoop3Lanes.map .lane)
    [(1920, 4), (1856, 8)] [(1920, 4), (1856, 8), (1376, 1), (1392, 2)] kLoop3Slots
    ((List.range 10).map .pass ++ [.rcBase] ++ kLoop3Lanes.map .lane)
private theorem checkKLoop3 : MlKemV5RejKeccak.checkKeccak24Flat mlkemV5GenKp_l1 15 19 29968 kLoop3Cfg = true := by decide
private def kLoop4Slots : List Nat := [1696, 1824, 1872, 1888, 2032, 2080, 2096, 2128, 2176, 2192, 2240]
private def kLoop4Lanes : List Nat := [10, 8, 13, 15, 20, 14, 4, 22, 24, 9, 21, 16, 11, 18, 17, 12, 6, 19, 23, 5, 3, 0]
private def kLoop4ExitLanes : List Nat := [10, 8, 13, 15, 20, 14, 4, 22, 24, 9, 21, 16, 11, 18, 17, 12, 6, 19, 23, 0]
private def kLoop4Cfg : MlKemV5RejKeccak.KeccakLoopCfg :=
  .ofSpills (.rcOff :: (List.range 10).map .pass ++ [.rcBase] ++ kLoop4Lanes.map .lane)
    [(1824, 1), (2032, 2), (1888, 7)] [(1824, 1), (2032, 2), (1888, 7), (2176, 3), (1696, 5)] kLoop4Slots
    ((List.range 10).map .pass ++ [.rcBase] ++ kLoop4ExitLanes.map .lane)
private theorem checkKLoop4 : MlKemV5RejKeccak.checkKeccak24Flat mlkemV5GenKp_l1 20 24 29968 kLoop4Cfg = true := by decide
private def kLoop5Slots : List Nat := [1264, 1280, 1296, 1312, 1328, 1344, 1360, 1440, 1952, 2112, 2144, 2160]
private def kLoop5Lanes : List Nat := [2, 0, 22, 10, 18, 24, 8, 4, 13, 19, 16, 11, 5, 12, 20, 1, 21, 9, 15, 14, 23, 6, 17]
private def kLoop5Cfg : MlKemV5RejKeccak.KeccakLoopCfg :=
  .ofSpills (.rcOff :: (List.range 10).map .pass ++ [.rcBase] ++ kLoop5Lanes.map .lane)
    [(1440, 3), (1952, 7)] [(1440, 3), (1952, 7), (1264, 2)] kLoop5Slots
    ((List.range 10).map .pass ++ [.rcBase] ++ kLoop5Lanes.map .lane)
private theorem checkKLoop5 : MlKemV5RejKeccak.checkKeccak24Flat mlkemV5GenKp_l1 25 29 29968 kLoop5Cfg = true := by decide
private def kLoop6Slots : List Nat := [1712, 1728, 1744, 1760, 1776, 1792, 1808, 1904, 2016, 2048, 2064, 2112, 2144, 2160]
private def kLoop6Lanes : List Nat := [22, 15, 8, 24, 9, 0, 12, 16, 21, 3, 11, 20, 19, 23, 17, 18, 14]
private def kLoop6Cfg : MlKemV5RejKeccak.KeccakLoopCfg :=
  .ofSpills (.rcOff :: (List.range 10).map .pass ++ [.rcBase] ++ kLoop6Lanes.map .lane)
    [(1760, 1), (1792, 2), (2144, 4), (1728, 5), (1776, 6), (1808, 7), (1712, 10), (1904, 13)]
    [(1760, 1), (1792, 2), (2144, 4), (1728, 5), (1776, 6), (1808, 7), (1712, 10), (1904, 13)] kLoop6Slots
    ((List.range 10).map .pass ++ [.rcBase] ++ kLoop6Lanes.map .lane)
private theorem checkKLoop6 : MlKemV5RejKeccak.checkKeccak24Flat mlkemV5GenKp_l1 30 34 29968 kLoop6Cfg = true := by decide
private def kLoop7Slots : List Nat := [1968, 1984, 2000, 2032, 2080, 2096, 2128, 2176, 2192, 2208, 2240]
private def kLoop7Lanes : List Nat := [19, 21, 9, 12, 17, 8, 20, 15, 11, 1, 23, 24, 14, 16, 10, 13, 18, 22, 7, 5, 6, 0]
private def kLoop7Cfg : MlKemV5RejKeccak.KeccakLoopCfg :=
  .ofSpills (.pass 0 :: .rcOff :: (List.range 10).map (fun i => .pass (i + 1)) ++ [.rcBase] ++ kLoop7Lanes.map .lane)
    [(2032, 2), (2176, 3), (2240, 4)] [(2032, 2), (2176, 3), (2240, 4)] kLoop7Slots
    (.pass 0 :: (List.range 10).map (fun i => .pass (i + 1)) ++ [.rcBase] ++ kLoop7Lanes.map .lane)
private theorem checkKLoop7 : MlKemV5RejKeccak.checkKeccak24Flat mlkemV5GenKp_l1 85 89 29968 kLoop7Cfg = true := by decide
private def kLoop8Slots : List Nat := [1904, 1920, 1936, 1952, 2016, 2048, 2064, 2112, 2144, 2160, 2208, 2224]
private def kLoop8LanesA : List Nat := [19, 1, 20, 11, 10, 15, 5, 9, 8, 22, 24, 12, 14, 18, 16, 17, 6, 7, 13, 21]
private def kLoop8LanesB : List Nat := [2, 23, 0]
private def kLoop8Cfg : MlKemV5RejKeccak.KeccakLoopCfg :=
  .ofSpills ((List.range 12).map .pass ++ [.rcBase] ++ kLoop8LanesA.map .lane ++ [.pass 12] ++ kLoop8LanesB.map .lane ++ [.rcOff])
    [(2224, 3), (2144, 4)] [(2224, 3), (2144, 4)] kLoop8Slots
    ((List.range 12).map .pass ++ [.rcBase] ++ kLoop8LanesA.map .lane ++ [.pass 12] ++ kLoop8LanesB.map .lane)
private theorem checkKLoop8 : MlKemV5RejKeccak.checkKeccak24Flat mlkemV5GenKp_l1 91 95 29968 kLoop8Cfg = true := by decide
private theorem keccakLoop1_b5_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : BitVec 64}
    {s0_k s1_k : KeccakState} {stack : List (BitVec 8)} (_hAlign : (ab 0).toNat % 16 = 0) (hLen : stack.length = 29968)
    (hSp3 : (stack.drop 1648).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0_k s1_k 3)))
    (hSp4 : (stack.drop 2208).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0_k s1_k 4)))
    (hNext :
      let s0' := keccakF1600 s0_k; let s1' := keccakF1600 s1_k
      let scVals : List Val := [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, symAddr 3].map (.int .w64)
      ∀ stack', stack'.length = 29968 → (∀ qOff qLen, keepDisjointSlots16 kLoop1Slots qOff qLen = true →
          (stack'.drop qOff).take qLen = (stack.drop qOff).take qLen) →
        (stack'.drop 1648).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0' s1' 3)) →
        (stack'.drop 2208).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0' s1' 4)) →
        (stack'.drop 1600).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0' s1' 1)) →
        GenKpReach symAddr ab tls Stop rs 9 (scVals ++ keccakLanesVal kLoop1ExitLanes s0' s1') stack') :
    let scVals : List Val := [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, symAddr 3].map (.int .w64)
    GenKpReach symAddr ab tls Stop rs 5 (.int .w64 0#64 :: scVals ++ keccakLanesVal kLoop1Lanes s0_k s1_k) stack := by
  refine keccakLoop_flat_genKp (passVals := [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10].map (.int .w64))
    (writtenOffs := kLoop1Slots) (inSpills := [(1648, 3), (2208, 4)]) checkKLoop1 (by decide) (by decide) hLen ?_ ?_
  · intro o k hm; simp at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hSp3, hSp4]
  · intro st' hL' hK' hOut'
    exact hNext st' hL' hK' (hOut' (1648#64, some 3) (by decide) 3 rfl) (hOut' (2208#64, some 4) (by decide) 4 rfl) (hOut' (1600#64, some 1) (by decide) 1 rfl)
private theorem keccakLoop2_b10_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : BitVec 64}
    {s0_k s1_k : KeccakState} {stack : List (BitVec 8)} (_hAlign : (ab 0).toNat % 16 = 0) (hLen : stack.length = 29968)
    (hSp4 : (stack.drop 2224).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0_k s1_k 4)))
    (hSp7 : (stack.drop 1520).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0_k s1_k 7)))
    (hNext : ∀ stack', stack'.length = 29968 → (∀ qOff qLen, keepDisjointSlots16 kLoop2Slots qOff qLen = true →
        (stack'.drop qOff).take qLen = (stack.drop qOff).take qLen) →
      (stack'.drop 2224).take 16 = Val.encodeLE .w128 (.v128 (dualLane (keccakF1600 s0_k) (keccakF1600 s1_k) 4)) →
      (stack'.drop 1520).take 16 = Val.encodeLE .w128 (.v128 (dualLane (keccakF1600 s0_k) (keccakF1600 s1_k) 7)) →
      (stack'.drop 1408).take 16 = Val.encodeLE .w128 (.v128 (dualLane (keccakF1600 s0_k) (keccakF1600 s1_k) 1)) →
      (stack'.drop 1424).take 16 = Val.encodeLE .w128 (.v128 (dualLane (keccakF1600 s0_k) (keccakF1600 s1_k) 2)) →
      GenKpReach symAddr ab tls Stop rs 14 ([s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, symAddr 3].map (.int .w64) ++
          keccakLanesVal kLoop2ExitLanes (keccakF1600 s0_k) (keccakF1600 s1_k)) stack') :
    GenKpReach symAddr ab tls Stop rs 10 (.int .w64 0#64 :: [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, symAddr 3].map (.int .w64) ++
        keccakLanesVal kLoop2Lanes s0_k s1_k) stack := by
  refine keccakLoop_flat_genKp (passVals := [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10].map (.int .w64))
    (writtenOffs := kLoop2Slots) (inSpills := [(2224, 4), (1520, 7)]) checkKLoop2 (by decide) (by decide) hLen ?_ ?_
  · intro o k hm; simp at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hSp4, hSp7]
  · intro st' hL' hK' hOut'
    exact hNext st' hL' hK' (hOut' (2224#64, some 4) (by decide) 4 rfl) (hOut' (1520#64, some 7) (by decide) 7 rfl)
      (hOut' (1408#64, some 1) (by decide) 1 rfl) (hOut' (1424#64, some 2) (by decide) 2 rfl)
private theorem keccakLoop3_b15_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : BitVec 64}
    {s0_k s1_k : KeccakState} {stack : List (BitVec 8)} (_hAlign : (ab 0).toNat % 16 = 0) (hLen : stack.length = 29968)
    (hSp4 : (stack.drop 1920).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0_k s1_k 4)))
    (hSp8 : (stack.drop 1856).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0_k s1_k 8)))
    (hNext : ∀ stack', stack'.length = 29968 → (∀ qOff qLen, keepDisjointSlots16 kLoop3Slots qOff qLen = true →
        (stack'.drop qOff).take qLen = (stack.drop qOff).take qLen) →
      (stack'.drop 1920).take 16 = Val.encodeLE .w128 (.v128 (dualLane (keccakF1600 s0_k) (keccakF1600 s1_k) 4)) →
      (stack'.drop 1856).take 16 = Val.encodeLE .w128 (.v128 (dualLane (keccakF1600 s0_k) (keccakF1600 s1_k) 8)) →
      (stack'.drop 1376).take 16 = Val.encodeLE .w128 (.v128 (dualLane (keccakF1600 s0_k) (keccakF1600 s1_k) 1)) →
      (stack'.drop 1392).take 16 = Val.encodeLE .w128 (.v128 (dualLane (keccakF1600 s0_k) (keccakF1600 s1_k) 2)) →
      GenKpReach symAddr ab tls Stop rs 19 ([s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, symAddr 3].map (.int .w64) ++
          keccakLanesVal kLoop3Lanes (keccakF1600 s0_k) (keccakF1600 s1_k)) stack') :
    GenKpReach symAddr ab tls Stop rs 15 (.int .w64 0#64 :: [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, symAddr 3].map (.int .w64) ++
        keccakLanesVal kLoop3Lanes s0_k s1_k) stack := by
  refine keccakLoop_flat_genKp (passVals := [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10].map (.int .w64))
    (writtenOffs := kLoop3Slots) (inSpills := [(1920, 4), (1856, 8)]) checkKLoop3 (by decide) (by decide) hLen ?_ ?_
  · intro o k hm; simp at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hSp4, hSp8]
  · intro st' hL' hK' hOut'
    exact hNext st' hL' hK' (hOut' (1920#64, some 4) (by decide) 4 rfl) (hOut' (1856#64, some 8) (by decide) 8 rfl)
      (hOut' (1376#64, some 1) (by decide) 1 rfl) (hOut' (1392#64, some 2) (by decide) 2 rfl)
private theorem keccakLoop4_b20_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : BitVec 64}
    {s0_k s1_k : KeccakState} {stack : List (BitVec 8)} (_hAlign : (ab 0).toNat % 16 = 0) (hLen : stack.length = 29968)
    (hSp1 : (stack.drop 1824).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0_k s1_k 1)))
    (hSp2 : (stack.drop 2032).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0_k s1_k 2)))
    (hSp7 : (stack.drop 1888).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0_k s1_k 7)))
    (hNext : ∀ stack', stack'.length = 29968 → (∀ qOff qLen, keepDisjointSlots16 kLoop4Slots qOff qLen = true →
        (stack'.drop qOff).take qLen = (stack.drop qOff).take qLen) →
      (stack'.drop 1824).take 16 = Val.encodeLE .w128 (.v128 (dualLane (keccakF1600 s0_k) (keccakF1600 s1_k) 1)) →
      (stack'.drop 2032).take 16 = Val.encodeLE .w128 (.v128 (dualLane (keccakF1600 s0_k) (keccakF1600 s1_k) 2)) →
      (stack'.drop 1888).take 16 = Val.encodeLE .w128 (.v128 (dualLane (keccakF1600 s0_k) (keccakF1600 s1_k) 7)) →
      (stack'.drop 2176).take 16 = Val.encodeLE .w128 (.v128 (dualLane (keccakF1600 s0_k) (keccakF1600 s1_k) 3)) →
      (stack'.drop 1696).take 16 = Val.encodeLE .w128 (.v128 (dualLane (keccakF1600 s0_k) (keccakF1600 s1_k) 5)) →
      GenKpReach symAddr ab tls Stop rs 24 ([s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, symAddr 3].map (.int .w64) ++
          keccakLanesVal kLoop4ExitLanes (keccakF1600 s0_k) (keccakF1600 s1_k)) stack') :
    GenKpReach symAddr ab tls Stop rs 20 (.int .w64 0#64 :: [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, symAddr 3].map (.int .w64) ++
        keccakLanesVal kLoop4Lanes s0_k s1_k) stack := by
  refine keccakLoop_flat_genKp (passVals := [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10].map (.int .w64))
    (writtenOffs := kLoop4Slots) (inSpills := [(1824, 1), (2032, 2), (1888, 7)]) checkKLoop4 (by decide) (by decide) hLen ?_ ?_
  · intro o k hm; simp at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hSp1, hSp2, hSp7]
  · intro st' hL' hK' hOut'
    exact hNext st' hL' hK' (hOut' (1824#64, some 1) (by decide) 1 rfl) (hOut' (2032#64, some 2) (by decide) 2 rfl)
      (hOut' (1888#64, some 7) (by decide) 7 rfl) (hOut' (2176#64, some 3) (by decide) 3 rfl) (hOut' (1696#64, some 5) (by decide) 5 rfl)
private theorem keccakLoop5_b25_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : BitVec 64}
    {s0_k s1_k : KeccakState} {stack : List (BitVec 8)} (_hAlign : (ab 0).toNat % 16 = 0) (hLen : stack.length = 29968)
    (hSp3 : (stack.drop 1440).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0_k s1_k 3)))
    (hSp7 : (stack.drop 1952).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0_k s1_k 7)))
    (hNext : ∀ stack', stack'.length = 29968 → (∀ qOff qLen, keepDisjointSlots16 kLoop5Slots qOff qLen = true →
        (stack'.drop qOff).take qLen = (stack.drop qOff).take qLen) →
      (stack'.drop 1440).take 16 = Val.encodeLE .w128 (.v128 (dualLane (keccakF1600 s0_k) (keccakF1600 s1_k) 3)) →
      (stack'.drop 1952).take 16 = Val.encodeLE .w128 (.v128 (dualLane (keccakF1600 s0_k) (keccakF1600 s1_k) 7)) →
      (stack'.drop 1264).take 16 = Val.encodeLE .w128 (.v128 (dualLane (keccakF1600 s0_k) (keccakF1600 s1_k) 2)) →
      GenKpReach symAddr ab tls Stop rs 29 ([s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, symAddr 3].map (.int .w64) ++
          keccakLanesVal kLoop5Lanes (keccakF1600 s0_k) (keccakF1600 s1_k)) stack') :
    GenKpReach symAddr ab tls Stop rs 25 (.int .w64 0#64 :: [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, symAddr 3].map (.int .w64) ++
        keccakLanesVal kLoop5Lanes s0_k s1_k) stack := by
  refine keccakLoop_flat_genKp (passVals := [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10].map (.int .w64))
    (writtenOffs := kLoop5Slots) (inSpills := [(1440, 3), (1952, 7)]) checkKLoop5 (by decide) (by decide) hLen ?_ ?_
  · intro o k hm; simp at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hSp3, hSp7]
  · intro st' hL' hK' hOut'
    exact hNext st' hL' hK' (hOut' (1440#64, some 3) (by decide) 3 rfl) (hOut' (1952#64, some 7) (by decide) 7 rfl)
      (hOut' (1264#64, some 2) (by decide) 2 rfl)
private theorem keccakLoop6_b30_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : BitVec 64}
    {s0_k s1_k : KeccakState} {stack : List (BitVec 8)} (_hAlign : (ab 0).toNat % 16 = 0) (hLen : stack.length = 29968)
    (hSp1 : (stack.drop 1760).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0_k s1_k 1)))
    (hSp2 : (stack.drop 1792).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0_k s1_k 2)))
    (hSp4 : (stack.drop 2144).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0_k s1_k 4)))
    (hSp5 : (stack.drop 1728).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0_k s1_k 5)))
    (hSp6 : (stack.drop 1776).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0_k s1_k 6)))
    (hSp7 : (stack.drop 1808).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0_k s1_k 7)))
    (hSp10 : (stack.drop 1712).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0_k s1_k 10)))
    (hSp13 : (stack.drop 1904).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0_k s1_k 13)))
    (hNext : ∀ stack', stack'.length = 29968 → (∀ qOff qLen, keepDisjointSlots16 kLoop6Slots qOff qLen = true →
        (stack'.drop qOff).take qLen = (stack.drop qOff).take qLen) →
      (stack'.drop 1760).take 16 = Val.encodeLE .w128 (.v128 (dualLane (keccakF1600 s0_k) (keccakF1600 s1_k) 1)) →
      (stack'.drop 1792).take 16 = Val.encodeLE .w128 (.v128 (dualLane (keccakF1600 s0_k) (keccakF1600 s1_k) 2)) →
      (stack'.drop 2144).take 16 = Val.encodeLE .w128 (.v128 (dualLane (keccakF1600 s0_k) (keccakF1600 s1_k) 4)) →
      (stack'.drop 1728).take 16 = Val.encodeLE .w128 (.v128 (dualLane (keccakF1600 s0_k) (keccakF1600 s1_k) 5)) →
      (stack'.drop 1776).take 16 = Val.encodeLE .w128 (.v128 (dualLane (keccakF1600 s0_k) (keccakF1600 s1_k) 6)) →
      (stack'.drop 1808).take 16 = Val.encodeLE .w128 (.v128 (dualLane (keccakF1600 s0_k) (keccakF1600 s1_k) 7)) →
      (stack'.drop 1712).take 16 = Val.encodeLE .w128 (.v128 (dualLane (keccakF1600 s0_k) (keccakF1600 s1_k) 10)) →
      (stack'.drop 1904).take 16 = Val.encodeLE .w128 (.v128 (dualLane (keccakF1600 s0_k) (keccakF1600 s1_k) 13)) →
      GenKpReach symAddr ab tls Stop rs 34 ([s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, symAddr 3].map (.int .w64) ++
          keccakLanesVal kLoop6Lanes (keccakF1600 s0_k) (keccakF1600 s1_k)) stack') :
    GenKpReach symAddr ab tls Stop rs 30 (.int .w64 0#64 :: [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, symAddr 3].map (.int .w64) ++
        keccakLanesVal kLoop6Lanes s0_k s1_k) stack := by
  refine keccakLoop_flat_genKp (passVals := [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10].map (.int .w64))
    (writtenOffs := kLoop6Slots) (inSpills := [(1760, 1), (1792, 2), (2144, 4), (1728, 5), (1776, 6), (1808, 7), (1712, 10), (1904, 13)])
    checkKLoop6 (by decide) (by decide) hLen ?_ ?_
  · intro o k hm; simp at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hSp1, hSp2, hSp4, hSp5, hSp6, hSp7, hSp10, hSp13]
  · intro st' hL' hK' hOut'
    exact hNext st' hL' hK' (hOut' (1760#64, some 1) (by decide) 1 rfl) (hOut' (1792#64, some 2) (by decide) 2 rfl)
      (hOut' (2144#64, some 4) (by decide) 4 rfl) (hOut' (1728#64, some 5) (by decide) 5 rfl) (hOut' (1776#64, some 6) (by decide) 6 rfl)
      (hOut' (1808#64, some 7) (by decide) 7 rfl) (hOut' (1712#64, some 10) (by decide) 10 rfl) (hOut' (1904#64, some 13) (by decide) 13 rfl)
private theorem keccakLoop7_b85_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {s0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : BitVec 64}
    {s0_k s1_k : KeccakState} {stack : List (BitVec 8)} (_hAlign : (ab 0).toNat % 16 = 0) (hLen : stack.length = 29968)
    (hSp2 : (stack.drop 2032).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0_k s1_k 2)))
    (hSp3 : (stack.drop 2176).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0_k s1_k 3)))
    (hSp4 : (stack.drop 2240).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0_k s1_k 4)))
    (hNext : ∀ stack', stack'.length = 29968 → (∀ qOff qLen, keepDisjointSlots16 kLoop7Slots qOff qLen = true →
        (stack'.drop qOff).take qLen = (stack.drop qOff).take qLen) →
      (stack'.drop 2032).take 16 = Val.encodeLE .w128 (.v128 (dualLane (keccakF1600 s0_k) (keccakF1600 s1_k) 2)) →
      (stack'.drop 2176).take 16 = Val.encodeLE .w128 (.v128 (dualLane (keccakF1600 s0_k) (keccakF1600 s1_k) 3)) →
      (stack'.drop 2240).take 16 = Val.encodeLE .w128 (.v128 (dualLane (keccakF1600 s0_k) (keccakF1600 s1_k) 4)) →
      GenKpReach symAddr ab tls Stop rs 89 (.int .w64 s0 :: [s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, symAddr 3].map (.int .w64) ++
          keccakLanesVal kLoop7Lanes (keccakF1600 s0_k) (keccakF1600 s1_k)) stack') :
    GenKpReach symAddr ab tls Stop rs 85 (.int .w64 s0 :: .int .w64 0#64 :: [s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, symAddr 3].map (.int .w64) ++
        keccakLanesVal kLoop7Lanes s0_k s1_k) stack := by
  refine keccakLoop_flat_genKp (passVals := [s0, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11].map (.int .w64))
    (writtenOffs := kLoop7Slots) (inSpills := [(2032, 2), (2176, 3), (2240, 4)]) checkKLoop7 (by decide) (by decide) hLen ?_ ?_
  · intro o k hm; simp at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hSp2, hSp3, hSp4]
  · intro st' hL' hK' hOut'
    exact hNext st' hL' hK' (hOut' (2032#64, some 2) (by decide) 2 rfl) (hOut' (2176#64, some 3) (by decide) 3 rfl) (hOut' (2240#64, some 4) (by decide) 4 rfl)
private theorem keccakLoop8_b91_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s33 : BitVec 64}
    {s0_k s1_k : KeccakState} {stack : List (BitVec 8)} (_hAlign : (ab 0).toNat % 16 = 0) (hLen : stack.length = 29968)
    (hSp3 : (stack.drop 2224).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0_k s1_k 3)))
    (hSp4 : (stack.drop 2144).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0_k s1_k 4)))
    (hNext : ∀ stack', stack'.length = 29968 → (∀ qOff qLen, keepDisjointSlots16 kLoop8Slots qOff qLen = true →
        (stack'.drop qOff).take qLen = (stack.drop qOff).take qLen) →
      (stack'.drop 2224).take 16 = Val.encodeLE .w128 (.v128 (dualLane (keccakF1600 s0_k) (keccakF1600 s1_k) 3)) →
      (stack'.drop 2144).take 16 = Val.encodeLE .w128 (.v128 (dualLane (keccakF1600 s0_k) (keccakF1600 s1_k) 4)) →
      GenKpReach symAddr ab tls Stop rs 95 ([s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, symAddr 3].map (.int .w64) ++
          keccakLanesVal kLoop8LanesA (keccakF1600 s0_k) (keccakF1600 s1_k) ++ [.int .w64 s33] ++
          keccakLanesVal kLoop8LanesB (keccakF1600 s0_k) (keccakF1600 s1_k)) stack') :
    GenKpReach symAddr ab tls Stop rs 91 ([s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, symAddr 3].map (.int .w64) ++
        keccakLanesVal kLoop8LanesA s0_k s1_k ++ [.int .w64 s33] ++
        keccakLanesVal kLoop8LanesB s0_k s1_k ++ [.int .w64 0#64]) stack := by
  refine keccakLoop_flat_genKp (passVals := [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s33].map (.int .w64))
    (writtenOffs := kLoop8Slots) (inSpills := [(2224, 3), (2144, 4)]) checkKLoop8 (by decide) (by decide) hLen ?_ ?_
  · intro o k hm; simp at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hSp3, hSp4]
  · intro st' hL' hK' hOut'
    exact hNext st' hL' hK' (hOut' (2224#64, some 3) (by decide) 3 rfl) (hOut' (2144#64, some 4) (by decide) 4 rfl)

/-! ### 6. Straight-Line Keccak Bridges & Squeezes (`b4[18..68]..b39` and `b84..b96`) -/

private theorem val_encodeLE_w64_eq_unpackLane64 (x : BitVec 64) :
    Val.encodeLE .w64 (.int .w64 x) = unpackLane64 x := by
  rw [val_encodeLE_w64_eq, KeccakNeonDefs.leBytes64_eq_unpackLane64]
private theorem val_encodeLE_w128_eq_append_w64 (v : BitVec 128) :
    Val.encodeLE .w128 (.v128 v) = Val.encodeLE .w64 (.int .w64 (lane64 v ⟨0, by decide⟩)) ++
      Val.encodeLE .w64 (.int .w64 (lane64 v ⟨1, by decide⟩)) := by
  rw [val_encodeLE_w128_eq, val_encodeLE_w64_eq, val_encodeLE_w64_eq]; simp only [leBytes128, leBytes64, lane64, List.cons_append, List.nil_append]
private theorem slice_take8_of_take16_lo {bs : List (BitVec 8)} {off : Nat} {v : BitVec 128}
    (h : (bs.drop off).take 16 = Val.encodeLE .w128 (.v128 v)) :
    (bs.drop off).take 8 = Val.encodeLE .w64 (.int .w64 (lane64 v ⟨0, by decide⟩)) := by
  have h1 := congrArg (List.take 8) h; rw [List.take_take, Nat.min_eq_left (by decide), val_encodeLE_w128_eq_append_w64] at h1
  have hLen0 : (Val.encodeLE .w64 (.int .w64 (lane64 v ⟨0, by decide⟩))).length = 8 := by rw [val_encodeLE_w64_eq]; simp [leBytes64]
  exact h1.trans (List.take_left' hLen0)
private theorem slice_take8_of_take16_hi {bs : List (BitVec 8)} {off : Nat} {v : BitVec 128}
    (h : (bs.drop off).take 16 = Val.encodeLE .w128 (.v128 v)) :
    (bs.drop (off + 8)).take 8 = Val.encodeLE .w64 (.int .w64 (lane64 v ⟨1, by decide⟩)) := by
  have h1 := congrArg (List.drop 8) h; rw [List.drop_take, List.drop_drop, val_encodeLE_w128_eq_append_w64] at h1
  have hLen0 : (Val.encodeLE .w64 (.int .w64 (lane64 v ⟨0, by decide⟩))).length = 8 := by rw [val_encodeLE_w64_eq]; simp [leBytes64]
  exact h1.trans (List.drop_left' hLen0)
private theorem setWidth_64_eq_lane64_0 (v : BitVec 128) :
    BitVec.setWidth 64 v = lane64 v ⟨0, by decide⟩ := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lane64, hi]
private theorem lane64_dualLane_0 (s0 s1 : KeccakState) (k : Nat) :
    lane64 (dualLane s0 s1 k) ⟨0, by decide⟩ = s0.getD k 0#64 := by
  simp [dualLane, HookDischarge.CryptoMlKem.Poly.Lane16.lane64_pack2x64]
private theorem lane64_dualLane_1 (s0 s1 : KeccakState) (k : Nat) :
    lane64 (dualLane s0 s1 k) ⟨1, by decide⟩ = s1.getD k 0#64 := by
  simp [dualLane, HookDischarge.CryptoMlKem.Poly.Lane16.lane64_pack2x64]
private theorem setWidth_64_dualLane (s0 s1 : KeccakState) (k : Nat) :
    BitVec.setWidth 64 (dualLane s0 s1 k) = s0.getD k 0#64 := by
  rw [setWidth_64_eq_lane64_0, lane64_dualLane_0]
private theorem lane64_simdZip1_2d_0 (a b : BitVec 128) :
    lane64 (Ntt768SimdBase.simdZip1_2d a b) ⟨0, by decide⟩ = lane64 a ⟨0, by decide⟩ := by
  simp [Ntt768SimdBase.simdZip1_2d, HookDischarge.CryptoMlKem.Poly.Lane16.lane64_pack2x64]
private theorem lane64_simdZip1_2d_1 (a b : BitVec 128) :
    lane64 (Ntt768SimdBase.simdZip1_2d a b) ⟨1, by decide⟩ = lane64 b ⟨0, by decide⟩ := by
  simp [Ntt768SimdBase.simdZip1_2d, HookDischarge.CryptoMlKem.Poly.Lane16.lane64_pack2x64]
private theorem lane64_simdZip2_2d_0 (a b : BitVec 128) :
    lane64 (Ntt768SimdBase.simdZip2_2d a b) ⟨0, by decide⟩ = lane64 a ⟨1, by decide⟩ := by
  simp [Ntt768SimdBase.simdZip2_2d, HookDischarge.CryptoMlKem.Poly.Lane16.lane64_pack2x64]
private theorem lane64_simdZip2_2d_1 (a b : BitVec 128) :
    lane64 (Ntt768SimdBase.simdZip2_2d a b) ⟨1, by decide⟩ = lane64 b ⟨1, by decide⟩ := by
  simp [Ntt768SimdBase.simdZip2_2d, HookDischarge.CryptoMlKem.Poly.Lane16.lane64_pack2x64]
private theorem slice_take8_zip1_lo {bs : List (BitVec 8)} {off : Nat} {s0 s1 : KeccakState} {a b : Nat}
    (h : (bs.drop off).take 16 = Val.encodeLE .w128 (.v128 (Ntt768SimdBase.simdZip1_2d (dualLane s0 s1 a) (dualLane s0 s1 b)))) :
    (bs.drop off).take 8 = Val.encodeLE .w64 (.int .w64 (s0.getD a 0#64)) := by
  rw [slice_take8_of_take16_lo h, lane64_simdZip1_2d_0, lane64_dualLane_0]
private theorem slice_take8_zip1_hi {bs : List (BitVec 8)} {off : Nat} {s0 s1 : KeccakState} {a b : Nat}
    (h : (bs.drop off).take 16 = Val.encodeLE .w128 (.v128 (Ntt768SimdBase.simdZip1_2d (dualLane s0 s1 a) (dualLane s0 s1 b)))) :
    (bs.drop (off + 8)).take 8 = Val.encodeLE .w64 (.int .w64 (s0.getD b 0#64)) := by
  rw [slice_take8_of_take16_hi h, lane64_simdZip1_2d_1, lane64_dualLane_0]
private theorem slice_take8_zip2_lo {bs : List (BitVec 8)} {off : Nat} {s0 s1 : KeccakState} {a b : Nat}
    (h : (bs.drop off).take 16 = Val.encodeLE .w128 (.v128 (Ntt768SimdBase.simdZip2_2d (dualLane s0 s1 a) (dualLane s0 s1 b)))) :
    (bs.drop off).take 8 = Val.encodeLE .w64 (.int .w64 (s1.getD a 0#64)) := by
  rw [slice_take8_of_take16_lo h, lane64_simdZip2_2d_0, lane64_dualLane_1]
private theorem slice_take8_zip2_hi {bs : List (BitVec 8)} {off : Nat} {s0 s1 : KeccakState} {a b : Nat}
    (h : (bs.drop off).take 16 = Val.encodeLE .w128 (.v128 (Ntt768SimdBase.simdZip2_2d (dualLane s0 s1 a) (dualLane s0 s1 b)))) :
    (bs.drop (off + 8)).take 8 = Val.encodeLE .w64 (.int .w64 (s1.getD b 0#64)) := by
  rw [slice_take8_of_take16_hi h, lane64_simdZip2_2d_1, lane64_dualLane_1]
private theorem slice_eq_keccakExtractRate_of_words8 {bs : List (BitVec 8)} {base : Nat}
    {s : KeccakState} (_hBound : base + 168 ≤ bs.length) (hWords : ∀ k < 21, (bs.drop (base + 8 * k)).take 8 =
      Val.encodeLE .w64 (.int .w64 (s.getD k 0#64))) :
    (bs.drop base).take 168 = keccakExtractRate 21 s := by
  have hAux : ∀ n, n ≤ 21 → (bs.drop base).take (8 * n) = ((List.range n).map (fun k => unpackLane64 (s.getD k 0#64))).flatten := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n' ih =>
        intro hn; have hSplit : (bs.drop base).take (8 * (n' + 1)) = (bs.drop base).take (8 * n') ++ (bs.drop (base + 8 * n')).take 8 := by
          have h1 := List.take_add (l := bs.drop base) (i := 8 * n') (j := 8); rw [List.drop_drop] at h1; simpa [Nat.mul_succ] using h1
        rw [hSplit, ih (by omega), hWords n' (by omega), val_encodeLE_w64_eq_unpackLane64,
          List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
          List.flatten_singleton]
  have h21 := hAux 21 (le_refl 21); simpa [keccakExtractRate] using h21
private theorem slice_504_eq_shake128FirstBlocks {bs : List (BitVec 8)} {base : Nat}
    {seed34 : List (BitVec 8)} {s1 : KeccakState} (hAbsorb : s1 = keccakAbsorb 21 0x1f#8 seed34)
    (h0 : (bs.drop base).take 168 = keccakExtractRate 21 s1) (h1 : (bs.drop (base + 168)).take 168 = keccakExtractRate 21 (keccakF1600 s1))
    (h2 : (bs.drop (base + 336)).take 168 = keccakExtractRate 21 (keccakF1600 (keccakF1600 s1))) :
    (bs.drop base).take 504 = shake128FirstBlocks seed34 3 := by
  have hSplit1 : (bs.drop base).take 504 = (bs.drop base).take 168 ++ (bs.drop (base + 168)).take 336 := by
    have h := List.take_add (l := bs.drop base) (i := 168) (j := 336); rw [List.drop_drop] at h; exact h
  have hSplit2 : (bs.drop (base + 168)).take 336 = (bs.drop (base + 168)).take 168 ++ (bs.drop (base + 336)).take 168 := by
    have h := List.take_add (l := bs.drop (base + 168)) (i := 168) (j := 168); rw [List.drop_drop, Nat.add_assoc] at h; exact h
  rw [hSplit1, hSplit2, h0, h1, h2, ← List.append_assoc,
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.shake128FirstBlocks_succ,
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.shake128FirstBlocks_succ,
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.shake128FirstBlocks_succ,
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.shake128FirstBlocks_zero,
    List.nil_append]
  rw [show shake128BlockAt seed34 0 = keccakExtractRate 21 s1 by
        simp [shake128BlockAt, keccakPermuteN, hAbsorb],
      show shake128BlockAt seed34 1 = keccakExtractRate 21 (keccakF1600 s1) by
        simp [shake128BlockAt, keccakPermuteN, hAbsorb],
      show shake128BlockAt seed34 2 = keccakExtractRate 21 (keccakF1600 (keccakF1600 s1)) by
        simp [shake128BlockAt, keccakPermuteN, hAbsorb]]
private theorem keccakF1600_shake128InitState_bytes {rho : List (BitVec 8)}
    (hrho : rho.length = 32) (b0 b1 : BitVec 8) :
    keccakF1600 (SampleNttLoopDefs.shake128InitState rho b0 b1) = keccakAbsorb 21 0x1f#8 (rho ++ [b0, b1]) :=
  (SampleNttLoopDefs.keccakAbsorb_shake128_seed34 hrho b0 b1).symm
private def StackSlots16 (stack : List (BitVec 8)) (slots : List (Nat × BitVec 128)) : Prop :=
  ∀ off v, (off, v) ∈ slots → (stack.drop off).take 16 = Val.encodeLE .w128 (.v128 v)
private theorem stackSlots16_preserve {stack stack' : List (BitVec 8)}
    {slots : List (Nat × BitVec 128)} {keep : Nat → Nat → Bool} (offs : List Nat)
    (hKeep : ∀ qOff qLen, keep qOff qLen = true → (stack'.drop qOff).take qLen = (stack.drop qOff).take qLen)
    (hMap : slots.map Prod.fst = offs) (hAll : offs.all (fun o => keep o 16) = true) (hS : StackSlots16 stack slots) :
    StackSlots16 stack' slots := by
  intro off v hMem; have hO : off ∈ offs := hMap ▸ List.mem_map.mpr ⟨(off, v), hMem, rfl⟩; rw [hKeep off 16 (List.all_eq_true.mp hAll off hO)]
  exact hS off v hMem
private theorem stackSlots16_append {stack : List (BitVec 8)} {s1 s2 : List (Nat × BitVec 128)}
    (h1 : StackSlots16 stack s1) (h2 : StackSlots16 stack s2) :
    StackSlots16 stack (s1 ++ s2) := by
  intro off v hMem; rcases List.mem_append.mp hMem with hm | hm
  · exact h1 off v hm
  · exact h2 off v hm
private theorem stackSlots16_mono {stack : List (BitVec 8)} {s1 s2 : List (Nat × BitVec 128)}
    (hSub : ∀ p, p ∈ s1 → p ∈ s2) (h2 : StackSlots16 stack s2) :
    StackSlots16 stack s1 :=
  fun off v hMem => h2 off v (hSub (off, v) hMem)
private def slots16ToExt (s : List (Nat × BitVec 128)) : List (Nat × MemW × ExtVal) := s.map fun p => (p.1, .w128, .val (.v128 p.2))
private theorem offs16_le_of_all {s16 : List (Nat × BitVec 128)} {offs : List Nat}
    (hMap : s16.map Prod.fst = offs) (hAll : offs.all (fun o => Nat.ble (o + 16) 29968) = true) :
    ∀ p ∈ s16, p.1 + 16 ≤ 29968 := by
  intro p hp; have hm : p.1 ∈ offs := hMap ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
  exact Nat.ble_eq.mp (List.all_eq_true.mp hAll p.1 hm)
private theorem stackExtBuf_matches_slots16 {bases : Nat → BitVec 64} {ab0 : BitVec 64}
    {stack : List (BitVec 8)} {s16 : List (Nat × BitVec 128)} {extra : List (Nat × MemW × ExtVal)} (hLen : stack.length = 29968)
    (hOffs : ∀ p ∈ s16, p.1 + 16 ≤ 29968) (hS16 : StackSlots16 stack s16) (hExtra : ∀ off w ev, (off, w, ev) ∈ extra →
      off + w.bytes ≤ 29968 ∧ ev.Matches bases (Val.decodeLE w ((stack.drop off).take w.bytes))) :
    (stackExtBuf ab0 stack (slots16ToExt s16 ++ extra)).Matches bases (.init ab0 .full stack) := by
  refine stackExtBuf_matches hLen (fun off w ev hm => ?_) (fun _ _ h => by cases h)
  rcases List.mem_append.mp hm with hm1 | hm2
  · rcases List.mem_map.mp hm1 with ⟨⟨o, v⟩, hp, hEq⟩
    cases hEq
    exact extBuf_slot128_of_slice (hOffs _ hp) (hS16 o v hp)
  · exact hExtra off w ev hm2
private def checkSlots16InExt (ebSlots : List (Nat × MemW × ExtVal)) :
    List (Nat × BitVec 128) → Prop
  | [] => True
  | (o, v) :: rest => lookupSlot o .w128 ebSlots = some (.val (.v128 v)) ∧ checkSlots16InExt ebSlots rest
private theorem stackSlots16_of_check {bases : Nat → BitVec 64} {eb : ExtBuf}
    {base : BitVec 64} {dq : Dfrac} {st : List (BitVec 8)} (hM : eb.Matches bases (.init base dq st)) :
    ∀ {slots : List (Nat × BitVec 128)}, checkSlots16InExt eb.slots slots → StackSlots16 st slots
  | [], _ => fun _ _ h => by cases h
  | (_, _) :: _, ⟨h1, h2⟩ => fun _ _ hm => by
      rcases List.mem_cons.mp hm with hEq | ht
      · cases hEq; exact (hM.get_slot128 h1).2
      · exact stackSlots16_of_check hM h2 _ _ ht
private theorem stackSlots16_of_list {bases : Nat → BitVec 64} {eb : ExtBuf}
    {base : BitVec 64} {dq : Dfrac} {st : List (BitVec 8)} (hM : eb.Matches bases (.init base dq st))
    {slots : List (Nat × BitVec 128)}
    (hCheck : slots.map (fun p => some (.val (.v128 p.2))) =
              slots.map (fun p => lookupSlot p.1 .w128 eb.slots)) :
    StackSlots16 st slots := by
  intro off v hMem
  rcases List.mem_iff_getElem.mp hMem with ⟨i, hi, hEq⟩
  have hAt := congrArg (fun l => l[i]?) hCheck.symm
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, hEq, Option.some.injEq] at hAt
  exact (hM.get_slot128 hAt).2
private theorem stackSlots16_of_idx {stack : List (BitVec 8)} {src dst : List (Nat × BitVec 128)}
    (hS : StackSlots16 stack src) (idxs : List Nat)
    (hEq : dst = idxs.map (fun i => src.getD i (0, 0#128)))
    (hBnd : idxs.all (fun i => decide (i < src.length)) = true) :
    StackSlots16 stack dst := by
  intro off v hMem
  rw [hEq] at hMem
  rcases List.mem_map.mp hMem with ⟨i, hiMem, hGet⟩
  have hiLt : i < src.length := of_decide_eq_true (List.all_eq_true.mp hBnd i hiMem)
  have hPair : src[i]'hiLt = (off, v) := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiLt] using hGet
  exact hS off v (hPair ▸ List.getElem_mem hiLt)
private theorem list_mem_of_subset_all {xs ys : List Nat}
    (h : xs.all (fun x => ys.contains x) = true) {s : Nat} (hs : s ∈ xs) : s ∈ ys :=
  List.contains_iff_mem.mp (List.all_eq_true.mp h s hs)
private theorem keepOutside_mono {a b a' b' qOff qLen : Nat}
    (h : keepOutside a' b' qOff qLen = true) (hSub : decide (a' ≤ a && b ≤ b') = true) :
    keepOutside a b qOff qLen = true := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hSub
  simp only [keepOutside, Bool.or_eq_true, Nat.ble_eq] at h ⊢; omega
private theorem keepOutside_of_bounds {lo hi qOff qLen : Nat}
    (h : qOff + qLen ≤ lo ∨ hi ≤ qOff) : keepOutside lo hi qOff qLen = true := by
  simp only [keepOutside, Bool.or_eq_true, Nat.ble_eq]; exact h
private theorem keepDisjointSlots16_of_subset {xs ys : List Nat} {qOff qLen : Nat}
    (hSub : xs.all (fun x => ys.contains x) = true) (hY : keepDisjointSlots16 ys qOff qLen = true) :
    keepDisjointSlots16 xs qOff qLen = true := by
  simp only [keepDisjointSlots16, List.all_eq_true] at hY ⊢
  exact fun s hs => hY s (list_mem_of_subset_all hSub hs)
private theorem wlogDisjoint_of_keep_slots_range {wlog : List WriteEntry} {slots : List Nat}
    {lo hi qOff qLen : Nat}
    (hIn : wlog.all (fun w =>
      slots.any (fun s => decide (s ≤ w.off ∧ w.off + w.w.bytes ≤ s + 16)) ||
      decide (lo ≤ w.off ∧ w.off + w.w.bytes ≤ hi)) = true)
    (hSlots : keepDisjointSlots16 slots qOff qLen = true)
    (hRange : keepOutside lo hi qOff qLen = true) :
    wlogDisjoint qOff qLen wlog = true := by
  simp only [wlogDisjoint, List.all_eq_true, disjointRange_iff]
  intro w hw
  have hW := List.all_eq_true.mp hIn w hw
  simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hW
  rcases hW with ⟨s, hs, h1, h2⟩ | ⟨h1, h2⟩
  · have hD := List.all_eq_true.mp hSlots s hs
    simp only [decide_eq_true_eq] at hD; omega
  · simp only [keepOutside, Bool.or_eq_true, Nat.ble_eq] at hRange; omega
private theorem wlog_slots16_of_list {bases : Nat → BitVec 64} {stack : List (BitVec 8)}
    {wlog : List WriteEntry} {slots : List (Nat × BitVec 128)}
    (hLen : stack.length = 29968) (hVal : wlogValid 29968 wlog = true)
    (hFind : slots.map (fun p => some { off := p.1, w := .w128, sval := .val (.v128 p.2) }) =
             slots.map (fun p => wlog.find? (fun e => Nat.beq e.off p.1 && (e.w == .w128))))
    (hDisj : slots.all (fun p => wlogDisjoint p.1 16 (wlog.takeWhile (fun e => !(Nat.beq e.off p.1 && (e.w == .w128))))) = true) :
    StackSlots16 (applyWritesRev bases stack wlog) slots := by
  intro off v hMem
  rcases List.mem_iff_getElem.mp hMem with ⟨i, hi, hEq⟩
  have hAt := congrArg (fun l => l[i]?) hFind.symm
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, hEq, Option.some.injEq] at hAt
  have hD := List.all_eq_true.mp hDisj (off, v) hMem
  exact (wlog_extract_at (bases := bases) (off := off) (w := .w128) (ev := .val (.v128 v)) hLen hVal hAt hD).trans rfl
private theorem stackSlots16_zip1_range10 {st : List (BitVec 8)} {base : Nat} {s0 s1 : KeccakState}
    {slots : List (Nat × BitVec 128)} (hS : StackSlots16 st slots)
    (hEq : slots = (List.range 10).map (fun i =>
      (base + 16 * i, Ntt768SimdBase.simdZip1_2d (dualLane s0 s1 (2 * i)) (dualLane s0 s1 (2 * i + 1))))) :
    ∀ i < 10, (st.drop (base + 16 * i)).take 16 =
      Val.encodeLE .w128 (.v128 (Ntt768SimdBase.simdZip1_2d (dualLane s0 s1 (2 * i)) (dualLane s0 s1 (2 * i + 1)))) := by
  intro i hi
  refine hS _ _ ?_
  rw [hEq]
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
local elab "slots16_subset " hSrcT:term : tactic => do
  Lean.Elab.Tactic.withMainContext do
    let hSrcE ← Lean.Elab.Tactic.elabTerm hSrcT none
    let hSrcTy := (← Lean.instantiateMVars (← Lean.Meta.inferType hSrcE)).consumeMData
    let goal ← Lean.Elab.Tactic.getMainGoal
    let goalTy := (← Lean.instantiateMVars (← goal.getType)).consumeMData
    unless hSrcTy.isAppOfArity ``StackSlots16 2 && goalTy.isAppOfArity ``StackSlots16 2 do
      Lean.throwError "slots16_subset: expected StackSlots16 types, got {hSrcTy} and {goalTy}"
    let srcElems ← collectListSpine (hSrcTy.getArg! 1)
    let dstElems ← collectListSpine (goalTy.getArg! 1)
    let getOff (p : Lean.Expr) : Lean.MetaM (Option Nat) := do
      let pw ← Lean.Meta.whnf p
      if pw.isAppOfArity ``Prod.mk 4 then
        let o ← Lean.Meta.whnf (pw.getArg! 2)
        return o.rawNatLit?
      return none
    let mut srcOffs : Array (Option Nat) := #[]
    for s in srcElems do srcOffs := srcOffs.push (← getOff s)
    let mut idxs : Array Nat := #[]
    for d in dstElems do
      let dOff ← getOff d
      let mut found? : Option Nat := none
      for i in [0:srcElems.size] do
        if dOff == srcOffs[i]! then
          if ← Lean.Meta.isDefEq d srcElems[i]! then
            found? := some i; break
      match found? with
      | some i => idxs := idxs.push i
      | none => Lean.throwError "slots16_subset: could not match element {d}"
    let idxsE := mkNatListExpr idxs
    let dstE := goalTy.getArg! 1
    let srcE := hSrcTy.getArg! 1
    let stackE := goalTy.getArg! 0
    let hEqPf ← Lean.Meta.mkEqRefl dstE
    let hBndPf ← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.true)
    let pf := Lean.mkAppN (Lean.mkConst ``stackSlots16_of_idx)
      #[stackE, srcE, dstE, hSrcE, idxsE, hEqPf, hBndPf]
    goal.assign pf
private theorem extBuf_untouched_slots16 {bases : Nat → BitVec 64} {eb : ExtBuf}
    {base : BitVec 64} {dq : Dfrac} {st0 st1 : List (BitVec 8)} {slots : List Nat}
    (hM : eb.Matches bases (.init base dq st1)) (hCb : eb.constBytes = some st0) (hIn : eb.clobbered.all (fun p =>
      slots.any (fun s => Nat.ble s p.1 && Nat.ble (p.1 + p.2) (s + 16))) = true) :
    ∀ qOff qLen, keepDisjointSlots16 slots qOff qLen = true → (st1.drop qOff).take qLen = (st0.drop qOff).take qLen := by
  refine extBuf_untouched_of_all hM hCb fun p hp qOff qLen hK => ?_
  have hP := List.all_eq_true.mp hIn p hp; rcases List.any_eq_true.mp hP with ⟨s, hs, hSub⟩; simp only [Bool.and_eq_true, Nat.ble_eq] at hSub
  have hD := List.all_eq_true.mp hK s hs; simp only [decide_eq_true_eq] at hD; omega
private theorem extBuf_untouched_slots_ranges {bases : Nat → BitVec 64} {eb : ExtBuf}
    {base : BitVec 64} {dq : Dfrac} {st0 st1 : List (BitVec 8)} {slots : List Nat} {ranges : List (Nat × Nat)}
    (hM : eb.Matches bases (.init base dq st1)) (hCb : eb.constBytes = some st0) (hIn : eb.clobbered.all (fun p =>
      slots.any (fun s => Nat.ble s p.1 && Nat.ble (p.1 + p.2) (s + 16)) ||
      ranges.any (fun r => Nat.ble r.1 p.1 && Nat.ble (p.1 + p.2) r.2)) = true) :
    ∀ qOff qLen, (keepDisjointSlots16 slots qOff qLen && ranges.all (fun r => keepOutside r.1 r.2 qOff qLen)) = true →
      (st1.drop qOff).take qLen = (st0.drop qOff).take qLen := by
  refine extBuf_untouched_of_all hM hCb fun p hp qOff qLen hK => ?_
  simp only [Bool.and_eq_true] at hK; have hP := List.all_eq_true.mp hIn p hp; simp only [Bool.or_eq_true] at hP; rcases hP with hS | hR
  · rcases List.any_eq_true.mp hS with ⟨s, hs, hSub⟩
    simp only [Bool.and_eq_true, Nat.ble_eq] at hSub; have hD := List.all_eq_true.mp hK.1 s hs; simp only [decide_eq_true_eq] at hD; omega
  · rcases List.any_eq_true.mp hR with ⟨r, hr, hSub⟩
    simp only [Bool.and_eq_true, Nat.ble_eq] at hSub; have hD := List.all_eq_true.mp hK.2 r hr
    simp only [keepOutside, Bool.or_eq_true, Nat.ble_eq] at hD; omega
private theorem extract160_of_zip {bs : List (BitVec 8)} {base : Nat} {s0 s1 : KeccakState}
    (zip2 : Bool) (h10 : ∀ i < 10, (bs.drop (base + 16 * i)).take 16 =
      Val.encodeLE .w128 (.v128 ((if zip2 then Ntt768SimdBase.simdZip2_2d else Ntt768SimdBase.simdZip1_2d)
        (dualLane s0 s1 (2 * i)) (dualLane s0 s1 (2 * i + 1))))) :
    ∀ k < 20, (bs.drop (base + 8 * k)).take 8 = Val.encodeLE .w64 (.int .w64 ((if zip2 then s1 else s0).getD k 0#64)) := by
  intro k hk; have h := h10 (k / 2) (by omega)
  cases zip2
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hOdd : k % 2 = 0
    · have hEq : base + 16 * (k / 2) = base + 8 * k := by omega
      have hK : 2 * (k / 2) = k := by omega
      rw [hEq, hK] at h; exact slice_take8_zip1_lo h
    · have hEq : base + 16 * (k / 2) + 8 = base + 8 * k := by omega
      have hK : 2 * (k / 2) + 1 = k := by omega
      have hLo := slice_take8_zip1_hi h; rw [hEq, hK] at hLo; exact hLo
  · simp only [↓reduceIte] at h ⊢
    by_cases hOdd : k % 2 = 0
    · have hEq : base + 16 * (k / 2) = base + 8 * k := by omega
      have hK : 2 * (k / 2) = k := by omega
      rw [hEq, hK] at h; exact slice_take8_zip2_lo h
    · have hEq : base + 16 * (k / 2) + 8 = base + 8 * k := by omega
      have hK : 2 * (k / 2) + 1 = k := by omega
      have hLo := slice_take8_zip2_hi h; rw [hEq, hK] at hLo; exact hLo
private theorem extract168_of_zip {bs : List (BitVec 8)} {base : Nat} {s0 s1 : KeccakState}
    (zip2 : Bool) (hB : base + 168 ≤ bs.length) (h10 : ∀ i < 10, (bs.drop (base + 16 * i)).take 16 =
      Val.encodeLE .w128 (.v128 ((if zip2 then Ntt768SimdBase.simdZip2_2d else Ntt768SimdBase.simdZip1_2d)
        (dualLane s0 s1 (2 * i)) (dualLane s0 s1 (2 * i + 1)))))
    (h20 : (bs.drop (base + 160)).take 8 = Val.encodeLE .w64 (.int .w64 ((if zip2 then s1 else s0).getD 20 0#64))) :
    (bs.drop base).take 168 = keccakExtractRate 21 (if zip2 then s1 else s0) := by
  refine slice_eq_keccakExtractRate_of_words8 hB fun k hk => ?_
  by_cases hEq : k = 20
  · subst hEq; exact h20
  · exact extract160_of_zip zip2 h10 k (by omega)
private theorem extract160_of_ext {bases : Nat → BitVec 64} {eb : ExtBuf}
    {baseAddr : BitVec 64} {dq : Dfrac} {st : List (BitVec 8)} {base : Nat} {s0 s1 : KeccakState} (zip2 : Bool)
    (hM : eb.Matches bases (.init baseAddr dq st)) (h10 : ∀ i : Fin 10, lookupSlot (base + 16 * i.val) .w128 eb.slots =
      some (.val (.v128 ((if zip2 then Ntt768SimdBase.simdZip2_2d else Ntt768SimdBase.simdZip1_2d)
        (dualLane s0 s1 (2 * i.val)) (dualLane s0 s1 (2 * i.val + 1)))))) :
    ∀ k < 20, (st.drop (base + 8 * k)).take 8 = Val.encodeLE .w64 (.int .w64 ((if zip2 then s1 else s0).getD k 0#64)) :=
  extract160_of_zip zip2 fun i hi => (hM.get_slot128 (h10 ⟨i, hi⟩)).2
private theorem extract168_of_ext {bases : Nat → BitVec 64} {eb : ExtBuf}
    {baseAddr : BitVec 64} {dq : Dfrac} {st : List (BitVec 8)} {base : Nat}
    {s0 s1 : KeccakState} (zip2 : Bool) (hB : base + 168 ≤ st.length) (hM : eb.Matches bases (.init baseAddr dq st))
    (h10 : ∀ i : Fin 10, lookupSlot (base + 16 * i.val) .w128 eb.slots =
      some (.val (.v128 ((if zip2 then Ntt768SimdBase.simdZip2_2d else Ntt768SimdBase.simdZip1_2d)
        (dualLane s0 s1 (2 * i.val)) (dualLane s0 s1 (2 * i.val + 1))))))
    (h20 : (st.drop (base + 160)).take 8 = Val.encodeLE .w64 (.int .w64 ((if zip2 then s1 else s0).getD 20 0#64))) :
    (st.drop base).take 168 = keccakExtractRate 21 (if zip2 then s1 else s0) :=
  extract168_of_zip zip2 hB (fun i hi => (hM.get_slot128 (h10 ⟨i, hi⟩)).2) h20
private theorem extract160_of_ext_list {bases : Nat → BitVec 64} {eb : ExtBuf}
    {baseAddr : BitVec 64} {dq : Dfrac} {st : List (BitVec 8)} {base : Nat} {s0 s1 : KeccakState} (zip2 : Bool)
    (hM : eb.Matches bases (.init baseAddr dq st))
    (h10 : (List.range 10).map (fun i => some (.val (.v128
             ((if zip2 then Ntt768SimdBase.simdZip2_2d else Ntt768SimdBase.simdZip1_2d)
               (dualLane s0 s1 (2 * i)) (dualLane s0 s1 (2 * i + 1)))))) =
           (List.range 10).map (fun i => lookupSlot (base + 16 * i) .w128 eb.slots)) :
    ∀ k < 20, (st.drop (base + 8 * k)).take 8 = Val.encodeLE .w64 (.int .w64 ((if zip2 then s1 else s0).getD k 0#64)) := by
  refine extract160_of_zip zip2 fun i hi => ?_
  have hAt := congrArg (fun l => l[i]?) h10.symm
  simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.some.injEq] at hAt
  exact (hM.get_slot128 hAt).2
private theorem extract168_of_ext_list {bases : Nat → BitVec 64} {eb : ExtBuf}
    {baseAddr : BitVec 64} {dq : Dfrac} {st : List (BitVec 8)} {base : Nat}
    {s0 s1 : KeccakState} (zip2 : Bool) (hB : base + 168 ≤ st.length) (hM : eb.Matches bases (.init baseAddr dq st))
    (h10 : (List.range 10).map (fun i => some (.val (.v128
             ((if zip2 then Ntt768SimdBase.simdZip2_2d else Ntt768SimdBase.simdZip1_2d)
               (dualLane s0 s1 (2 * i)) (dualLane s0 s1 (2 * i + 1)))))) =
           (List.range 10).map (fun i => lookupSlot (base + 16 * i) .w128 eb.slots))
    (h20 : (st.drop (base + 160)).take 8 = Val.encodeLE .w64 (.int .w64 ((if zip2 then s1 else s0).getD 20 0#64))) :
    (st.drop base).take 168 = keccakExtractRate 21 (if zip2 then s1 else s0) := by
  refine extract168_of_zip zip2 hB (fun i hi => ?_) h20
  have hAt := congrArg (fun l => l[i]?) h10.symm
  simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.some.injEq] at hAt
  exact (hM.get_slot128 hAt).2
private def keccakLanesExt (lanes : List Nat) (s0 s1 : KeccakState) : List ExtVal :=
  lanes.map fun k => .val (.v128 (dualLane s0 s1 k))
private def refillInS01Slots (s0 s1 : KeccakState) : List (Nat × BitVec 128) :=
  [(1072, dualLane s0 s1 20), (1104, dualLane s0 s1 15), (1200, dualLane s0 s1 17), (1216, dualLane s0 s1 6),  (2032, dualLane s0 s1 2)]
private def refillInS22Slots (s2 : KeccakState) : List (Nat × BitVec 128) :=
  [(1232, dualLane s2 s2 21), (1552, dualLane s2 s2 17), (1584, dualLane s2 s2 18),
   (1712, dualLane s2 s2 10), (1744, dualLane s2 s2 16), (1776, dualLane s2 s2 6),
   (1792, dualLane s2 s2 2),  (1904, dualLane s2 s2 13), (1920, dualLane s2 s2 8),
   (1936, dualLane s2 s2 11), (2016, dualLane s2 s2 22), (2048, dualLane s2 s2 14),
   (2064, dualLane s2 s2 9),  (2144, dualLane s2 s2 4),  (2160, dualLane s2 s2 24), (2224, dualLane s2 s2 3)]
private def b84ExtraS22Slots (s2 : KeccakState) : List (Nat × BitVec 128) :=
  [(1440, dualLane s2 s2 20), (1520, dualLane s2 s2 0),  (1536, dualLane s2 s2 15),
   (1568, dualLane s2 s2 12), (1728, dualLane s2 s2 5),  (1760, dualLane s2 s2 1),
   (1808, dualLane s2 s2 7),  (1952, dualLane s2 s2 19), (2112, dualLane s2 s2 23)]
private def b136S01Slots (s0 s1 : KeccakState) : List (Nat × BitVec 128) :=
  [(1088, dualLane s0 s1 0),  (1120, dualLane s0 s1 10), (1136, dualLane s0 s1 16),
   (1152, dualLane s0 s1 11), (1168, dualLane s0 s1 12), (1184, dualLane s0 s1 13),
   (1248, dualLane s0 s1 21), (1696, dualLane s0 s1 5),  (1824, dualLane s0 s1 1),
   (1872, dualLane s0 s1 22), (1888, dualLane s0 s1 7),  (1968, dualLane s0 s1 8),
   (1984, dualLane s0 s1 14), (2000, dualLane s0 s1 9),  (2080, dualLane s0 s1 18),
   (2096, dualLane s0 s1 19), (2128, dualLane s0 s1 24), (2176, dualLane s0 s1 3), (2192, dualLane s0 s1 23), (2240, dualLane s0 s1 4)]
private def b95S01ZipSlots (s0 s1 : KeccakState) : List (Nat × BitVec 128) :=
  [(1296, Ntt768SimdBase.simdZip1_2d (dualLane s0 s1 18) (dualLane s0 s1 19)),
   (1312, Ntt768SimdBase.simdZip1_2d (dualLane s0 s1 16) (dualLane s0 s1 17)),
   (1328, Ntt768SimdBase.simdZip1_2d (dualLane s0 s1 14) (dualLane s0 s1 15)),
   (1344, Ntt768SimdBase.simdZip1_2d (dualLane s0 s1 12) (dualLane s0 s1 13)),
   (1360, Ntt768SimdBase.simdZip1_2d (dualLane s0 s1 10) (dualLane s0 s1 11)),
   (1376, Ntt768SimdBase.simdZip1_2d (dualLane s0 s1 8)  (dualLane s0 s1 9)),
   (1392, Ntt768SimdBase.simdZip1_2d (dualLane s0 s1 6)  (dualLane s0 s1 7)),
   (1408, Ntt768SimdBase.simdZip1_2d (dualLane s0 s1 4)  (dualLane s0 s1 5)),
   (1424, Ntt768SimdBase.simdZip1_2d (dualLane s0 s1 2)  (dualLane s0 s1 3)),
   (1456, Ntt768SimdBase.simdZip1_2d (dualLane s0 s1 0)  (dualLane s0 s1 1)),
   (1472, Ntt768SimdBase.simdZip2_2d (dualLane s0 s1 18) (dualLane s0 s1 19)),
   (1488, Ntt768SimdBase.simdZip2_2d (dualLane s0 s1 16) (dualLane s0 s1 17)),
   (1504, Ntt768SimdBase.simdZip2_2d (dualLane s0 s1 14) (dualLane s0 s1 15)),
   (1600, Ntt768SimdBase.simdZip2_2d (dualLane s0 s1 12) (dualLane s0 s1 13)),
   (1616, Ntt768SimdBase.simdZip2_2d (dualLane s0 s1 10) (dualLane s0 s1 11)),
   (1632, Ntt768SimdBase.simdZip2_2d (dualLane s0 s1 8)  (dualLane s0 s1 9)),
   (1648, Ntt768SimdBase.simdZip2_2d (dualLane s0 s1 6)  (dualLane s0 s1 7)),
   (1664, Ntt768SimdBase.simdZip2_2d (dualLane s0 s1 4)  (dualLane s0 s1 5)),
   (1680, Ntt768SimdBase.simdZip2_2d (dualLane s0 s1 2)  (dualLane s0 s1 3)),
   (1856, Ntt768SimdBase.simdZip2_2d (dualLane s0 s1 0)  (dualLane s0 s1 1))]
private def b98S22Slots (s2 : KeccakState) : List (Nat × BitVec 128) :=
  [(1584, dualLane s2 s2 18), (1712, dualLane s2 s2 10), (1792, dualLane s2 s2 2), (2144, dualLane s2 s2 4),  (2224, dualLane s2 s2 3)]
private def b84ExtArgs (col : Nat) (s0 s1 s2 : KeccakState) : List ExtVal :=
  [.val (.int .w64 (BitVec.ofNat 64 col + 1#64)), .ptr 0 27899, .ptr 0 28152,
   .val (.int .w64 544#64), .val (.int .w64 256#64), .ptr 0 27888, .ptr 0 30032,
   .val (.v128 (dualLane s0 s1 22)), .ptr 0 29072, .val (.int .w64 (BitVec.ofNat 64 col)), .ptr 0 17424, .ptr 0 8464, .ptr 1 0,
   .val (.v128 (dualLane s2 s2 12)), .val (.v128 (dualLane s2 s2 0)),  .val (.v128 (dualLane s2 s2 20)),
   .val (.v128 (dualLane s0 s1 12)), .val (.v128 (dualLane s2 s2 23)), .val (.v128 (dualLane s0 s1 8)),
   .val (.v128 (dualLane s2 s2 19)), .val (.v128 (dualLane s0 s1 11)), .val (.v128 (dualLane s0 s1 1)),
   .val (.v128 (dualLane s0 s1 23)), .val (.v128 (dualLane s0 s1 3)),  .val (.v128 (dualLane s2 s2 15)),
   .val (.v128 (dualLane s0 s1 16)), .val (.v128 (dualLane s0 s1 10)), .val (.v128 (dualLane s0 s1 13)),
   .val (.v128 (dualLane s0 s1 19)), .val (.v128 (dualLane s0 s1 18)), .val (.v128 (dualLane s0 s1 9)),
   .val (.v128 (dualLane s0 s1 14)), .val (.v128 (dualLane s0 s1 7)),  .val (.v128 (dualLane s0 s1 5)),
   .val (.v128 (dualLane s2 s2 1)),  .val (.v128 (dualLane s2 s2 5)),  .val (.v128 (dualLane s2 s2 7)),
   .val (.v128 (dualLane s0 s1 21)), .val (.v128 (dualLane s0 s1 4)),  .val (.v128 (dualLane s0 s1 24)), .val (.v128 (dualLane s0 s1 0))]
private def b84Args (ab0 rcAddr : BitVec 64) (col : Nat) (s0 s1 s2 : KeccakState) : List Val :=
  (b84ExtArgs col s0 s1 s2).map (ExtVal.eval (basesKeccak ab0 rcAddr 0))
private def b98ExtArgs (col : Nat) (s2 : KeccakState) (inOff row : Nat) : List ExtVal :=
  [.val (.int .w64 (BitVec.ofNat 64 col + 1#64)), .ptr 0 inOff, .ptr 0 27899, .ptr 0 28152,
   .val (.int .w64 544#64), .val (.int .w64 256#64), .ptr 0 27888, .ptr 0 30032,
   .val (.v128 (dualLane s2 s2 9)), .ptr 0 29072, .val (.int .w64 (BitVec.ofNat 64 col)), .ptr 0 17424, .ptr 0 8464, .ptr 1 0,
   .val (.v128 (dualLane s2 s2 19)), .val (.v128 (dualLane s2 s2 0)), .val (.v128 (dualLane s2 s2 20)), .val (.v128 (dualLane s2 s2 23)),
   .val (.v128 (dualLane s2 s2 11)), .val (.v128 (dualLane s2 s2 22)), .val (.v128 (dualLane s2 s2 24)), .val (.v128 (dualLane s2 s2 12)),
   .val (.v128 (dualLane s2 s2 15)), .val (.v128 (dualLane s2 s2 16)), .val (.v128 (dualLane s2 s2 17)), .val (.v128 (dualLane s2 s2 7)),
   .val (.v128 (dualLane s2 s2 13)), .val (.v128 (dualLane s2 s2 21)), .val (.v128 (dualLane s2 s2 1)),  .val (.v128 (dualLane s2 s2 5)),
   .val (.v128 (dualLane s2 s2 8)),  .val (.v128 (dualLane s2 s2 6)), .val (.v128 (dualLane s2 s2 14)), .val (.int .w64 (BitVec.ofNat 64 row))]
private def b98Args (ab0 rcAddr : BitVec 64) (col : Nat) (s2 : KeccakState) (row : Nat) : List Val :=
  (b98ExtArgs col s2 27899 row).map (ExtVal.eval (basesKeccak ab0 rcAddr 0))
private def b84StoreSlots : List Nat := [1440, 1520, 1536, 1568, 1728, 1760, 1808, 1952, 2112, 2176, 2240]
private def b89b90StoreSlots : List Nat :=
  [1072, 1088, 1104, 1120, 1136, 1152, 1168, 1184, 1200, 1216, 1248,
   1296, 1312, 1328, 1344, 1360, 1376, 1392, 1408, 1424, 1456, 1472, 1488, 1504, 1600, 1616, 1632, 1648, 1664, 1680, 1696,
   1824, 1856, 1872, 1888, 1968, 1984, 2000, 2080, 2096, 2128, 2192]
private def b95b96Keep (qOff qLen : Nat) : Bool :=
  keepDisjointSlots16 [1584, 1712, 1792] qOff qLen && keepOutside 27888 28392 qOff qLen
private def keepRefillSqueeze (qOff qLen : Nat) : Bool := keepOutside 1072 2256 qOff qLen && keepOutside 27888 28392 qOff qLen
private def refillInS01Offs : List Nat := [1072, 1104, 1200, 1216, 2032]
private def refillInS22Offs : List Nat := [1232, 1552, 1584, 1712, 1744, 1776, 1792, 1904, 1920, 1936, 2016, 2048, 2064, 2144, 2160, 2224]
private def b84ExtraS22Offs : List Nat := [1440, 1520, 1536, 1568, 1728, 1760, 1808, 1952, 2112]
private def b136S01Offs : List Nat :=
  [1088, 1120, 1136, 1152, 1168, 1184, 1248, 1696, 1824, 1872, 1888, 1968, 1984, 2000, 2080, 2096, 2128, 2176, 2192, 2240]
private def b95S01ZipOffs : List Nat :=
  [1296, 1312, 1328, 1344, 1360, 1376, 1392, 1408, 1424, 1456, 1472, 1488, 1504, 1600, 1616, 1632, 1648, 1664, 1680, 1856]
private theorem b84_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {col : Nat} {s0 s1 s2 : KeccakState} {stack : List (BitVec 8)}
    (hAlign : (ab 0).toNat % 16 = 0) (hLen : stack.length = 29968) (hS01 : StackSlots16 stack (refillInS01Slots s0 s1))
    (hNext : ∀ st1, st1.length = 29968 → (∀ qOff qLen, keepDisjointSlots16 b84StoreSlots qOff qLen = true →
        (st1.drop qOff).take qLen = (stack.drop qOff).take qLen) →
      StackSlots16 st1 (b84ExtraS22Slots s2) → (st1.drop 2032).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0 s1 2)) →
      (st1.drop 2176).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0 s1 3)) →
      (st1.drop 2240).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0 s1 4)) →
      GenKpReach symAddr ab tls Stop rs 85 (.int .w64 (BitVec.ofNat 64 col + 1#64) :: .int .w64 0#64 ::
          [ab 0 + 27899#64, ab 0 + 28152#64, 544#64, 256#64, ab 0 + 27888#64, ab 0 + 30032#64,
           ab 0 + 29072#64, BitVec.ofNat 64 col, ab 0 + 17424#64, ab 0 + 8464#64, symAddr 3].map (.int .w64) ++
          keccakLanesVal kLoop7Lanes s0 s1) st1) :
    GenKpReach symAddr ab tls Stop rs 84 (b84Args (ab 0) (symAddr 3) col s0 s1 s2) stack := by
  let bases := basesKeccak (ab 0) (symAddr 3) 0
  let sargs84 := b84ExtArgs col s0 s1 s2
  let eb0 := stackExtBuf (ab 0) stack (slots16ToExt (refillInS01Slots s0 s1) ++ [])
  have hChain : runExtBrChain ecfgGenKp mlkemV5GenKp_l1 symMapKeccakExt allocaMapGenKpExt 1 84 sargs84 [eb0, rcExtBuf (symAddr 3)] = runExtBrChain ecfgGenKp mlkemV5GenKp_l1 symMapKeccakExt allocaMapGenKpExt 1 84 sargs84 [eb0, rcExtBuf (symAddr 3)] := rfl
  reduce_ext_rhs_let hChain eb1; have hArgs : sargs84.map (ExtVal.eval bases) = b84Args (ab 0) (symAddr 3) col s0 s1 s2 := rfl; rw [← hArgs]
  refine bufReaches_chain_ext_two (bases := bases) rfl rfl hAlign rfl
    (stackExtBuf_matches_slots16 hLen (offs16_le_of_all (offs := refillInS01Offs) rfl (by decide)) hS01 (fun _ _ _ h => by cases h))
    rfl hChain rfl rfl rfl rfl fun st1 hLen1 hM1 => ?_
  have hKeep1 := extBuf_untouched_slots16 hM1 rfl (slots := b84StoreSlots) rfl
  have hB84S22 : StackSlots16 st1 (b84ExtraS22Slots s2) :=
    stackSlots16_of_list hM1 rfl
  convert hNext st1 hLen1 hKeep1 hB84S22
    (hM1.get_slot128 (off := 2032) rfl).2 (hM1.get_slot128 (off := 2176) rfl).2 (hM1.get_slot128 (off := 2240) rfl).2 using 2
  simp [keccakLanesVal, kLoop7Lanes, ExtVal.eval, bases, basesKeccak]
private theorem b89_b90_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {col : Nat} {s0' s1' s2 : KeccakState} {stack : List (BitVec 8)}
    (hAlign : (ab 0).toNat % 16 = 0) (hLen : stack.length = 29968)
    (hSp2 : (stack.drop 2032).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0' s1' 2)))
    (hSp3 : (stack.drop 2176).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0' s1' 3)))
    (hSp4 : (stack.drop 2240).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0' s1' 4)))
    (hS22 : StackSlots16 stack (refillInS22Slots s2)) (hB84S22 : StackSlots16 stack (b84ExtraS22Slots s2))
    (hNext : ∀ st3, st3.length = 29968 → (∀ qOff qLen, keepDisjointSlots16 b89b90StoreSlots qOff qLen = true →
        (st3.drop qOff).take qLen = (stack.drop qOff).take qLen) →
      StackSlots16 st3 (refillInS01Slots s0' s1') → StackSlots16 st3 (b136S01Slots s0' s1') → StackSlots16 st3 (b95S01ZipSlots s0' s1') →
      (st3.drop 2224).take 16 = Val.encodeLE .w128 (.v128 (dualLane s2 s2 3)) →
      (st3.drop 2144).take 16 = Val.encodeLE .w128 (.v128 (dualLane s2 s2 4)) →
      GenKpReach symAddr ab tls Stop rs 91 ([BitVec.ofNat 64 col + 1#64, s1'.getD 20 0#64, ab 0 + 27899#64, ab 0 + 28152#64,
          544#64, 256#64, ab 0 + 27888#64, ab 0 + 30032#64, ab 0 + 29072#64,
          BitVec.ofNat 64 col, ab 0 + 17424#64, ab 0 + 8464#64, symAddr 3].map (.int .w64) ++
          keccakLanesVal kLoop8LanesA s2 s2 ++
          [.int .w64 (s0'.getD 20 0#64)] ++
          keccakLanesVal kLoop8LanesB s2 s2 ++ [.int .w64 0#64]) st3) :
    GenKpReach symAddr ab tls Stop rs 89 (.int .w64 (BitVec.ofNat 64 col + 1#64) ::
        [ab 0 + 27899#64, ab 0 + 28152#64, 544#64, 256#64, ab 0 + 27888#64, ab 0 + 30032#64,
         ab 0 + 29072#64, BitVec.ofNat 64 col, ab 0 + 17424#64, ab 0 + 8464#64, symAddr 3].map (.int .w64) ++
        keccakLanesVal kLoop7Lanes s0' s1') stack := by
  let bases := basesKeccak (ab 0) (symAddr 3) 0
  let c16 := [(2032, dualLane s0' s1' 2), (2176, dualLane s0' s1' 3), (2240, dualLane s0' s1' 4)] ++ refillInS22Slots s2 ++ b84ExtraS22Slots s2
  have hC16 : StackSlots16 stack c16 := stackSlots16_append (stackSlots16_append (fun _ _ hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption) hS22) hB84S22
  let sargs89 : List ExtVal := [.val (.int .w64 (BitVec.ofNat 64 col + 1#64)), .ptr 0 27899, .ptr 0 28152,
     .val (.int .w64 544#64), .val (.int .w64 256#64), .ptr 0 27888, .ptr 0 30032,
     .ptr 0 29072, .val (.int .w64 (BitVec.ofNat 64 col)), .ptr 0 17424, .ptr 0 8464, .ptr 1 0] ++
    keccakLanesExt kLoop7Lanes s0' s1'
  let eb0 := stackExtBuf (ab 0) stack (slots16ToExt c16 ++ [])
  have hChain : runExtBrChain ecfgGenKp mlkemV5GenKp_l1 symMapKeccakExt allocaMapGenKpExt 2 89 sargs89 [eb0, rcExtBuf (symAddr 3)] = runExtBrChain ecfgGenKp mlkemV5GenKp_l1 symMapKeccakExt allocaMapGenKpExt 2 89 sargs89 [eb0, rcExtBuf (symAddr 3)] := rfl
  reduce_ext_rhs_let hChain eb3; have hArgs : sargs89.map (ExtVal.eval bases) = .int .w64 (BitVec.ofNat 64 col + 1#64) ::
        [ab 0 + 27899#64, ab 0 + 28152#64, 544#64, 256#64, ab 0 + 27888#64, ab 0 + 30032#64,
         ab 0 + 29072#64, BitVec.ofNat 64 col, ab 0 + 17424#64, ab 0 + 8464#64, symAddr 3].map (.int .w64) ++
        keccakLanesVal kLoop7Lanes s0' s1' := by
    simp [sargs89, keccakLanesExt, keccakLanesVal, kLoop7Lanes, ExtVal.eval, bases, basesKeccak]
  rw [← hArgs]
  refine bufReaches_chain_ext_two (bases := bases) rfl rfl hAlign rfl (stackExtBuf_matches_slots16 hLen
      (offs16_le_of_all (offs := [2032, 2176, 2240] ++ refillInS22Offs ++ b84ExtraS22Offs) rfl (by decide))
      hC16 (fun _ _ _ h => by cases h))
    rfl hChain rfl rfl rfl rfl fun st3 hLen3 hM3 => ?_
  have hKeep3 := extBuf_untouched_slots16 hM3 rfl (slots := b89b90StoreSlots) rfl
  have hS01_3 : StackSlots16 st3 (refillInS01Slots s0' s1') := stackSlots16_of_list hM3 rfl
  have hB136_3 : StackSlots16 st3 (b136S01Slots s0' s1') := stackSlots16_of_list hM3 rfl
  have hB95_3 : StackSlots16 st3 (b95S01ZipSlots s0' s1') := stackSlots16_of_list hM3 rfl
  convert hNext st3 hLen3 hKeep3 hS01_3 hB136_3 hB95_3 (hM3.get_slot128 (off := 2224) rfl).2 (hM3.get_slot128 (off := 2144) rfl).2 using 2
  simp [keccakLanesVal, kLoop8LanesA, kLoop8LanesB, ExtVal.eval, bases, basesKeccak, setWidth_64_dualLane]
private theorem keepDisjointSlots16_of_keepOutside {slots : List Nat} {lo hi qOff qLen : Nat}
    (hAll : slots.all (fun s => decide (lo ≤ s ∧ s + 16 ≤ hi)) = true) (hOut : keepOutside lo hi qOff qLen = true) :
    keepDisjointSlots16 slots qOff qLen = true := by
  simp only [keepOutside, Bool.or_eq_true, Nat.ble_eq] at hOut; simp only [keepDisjointSlots16, List.all_eq_true, decide_eq_true_eq]; intro s hs
  have hB := List.all_eq_true.mp hAll s hs; simp only [decide_eq_true_eq] at hB; omega
private theorem b95_b96_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {col : Nat} {s0' s1' s2' : KeccakState} {stack : List (BitVec 8)}
    (hAlign : (ab 0).toNat % 16 = 0) (hLen : stack.length = 29968)
    (hSp3 : (stack.drop 2224).take 16 = Val.encodeLE .w128 (.v128 (dualLane s2' s2' 3)))
    (hSp4 : (stack.drop 2144).take 16 = Val.encodeLE .w128 (.v128 (dualLane s2' s2' 4))) (hZip : StackSlots16 stack (b95S01ZipSlots s0' s1'))
    (hNext : ∀ st5, st5.length = 29968 → (∀ qOff qLen, b95b96Keep qOff qLen = true → (st5.drop qOff).take qLen = (stack.drop qOff).take qLen) →
      (st5.drop 27888).take 168 = keccakExtractRate 21 s0' → (st5.drop 28056).take 168 = keccakExtractRate 21 s1' →
      (st5.drop 28224).take 168 = keccakExtractRate 21 s2' → StackSlots16 st5 (b98S22Slots s2') →
      GenKpReach symAddr ab tls Stop rs 98 (b98Args (ab 0) (symAddr 3) col s2' 0) st5) :
    GenKpReach symAddr ab tls Stop rs 95 ([BitVec.ofNat 64 col + 1#64, s1'.getD 20 0#64, ab 0 + 27899#64, ab 0 + 28152#64,
        544#64, 256#64, ab 0 + 27888#64, ab 0 + 30032#64, ab 0 + 29072#64,
        BitVec.ofNat 64 col, ab 0 + 17424#64, ab 0 + 8464#64, symAddr 3].map (.int .w64) ++
        keccakLanesVal kLoop8LanesA s2' s2' ++
        [.int .w64 (s0'.getD 20 0#64)] ++
        keccakLanesVal kLoop8LanesB s2' s2') stack := by
  let bases := basesKeccak (ab 0) (symAddr 3) 0
  let c16 := [(2224, dualLane s2' s2' 3), (2144, dualLane s2' s2' 4)] ++ b95S01ZipSlots s0' s1'
  have hC16 : StackSlots16 stack c16 := stackSlots16_append (fun _ _ hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption) hZip
  let sargs95 : List ExtVal := [.val (.int .w64 (BitVec.ofNat 64 col + 1#64)), .val (.int .w64 (s1'.getD 20 0#64)),
     .ptr 0 27899, .ptr 0 28152, .val (.int .w64 544#64), .val (.int .w64 256#64),
     .ptr 0 27888, .ptr 0 30032, .ptr 0 29072, .val (.int .w64 (BitVec.ofNat 64 col)),
     .ptr 0 17424, .ptr 0 8464, .ptr 1 0] ++
    keccakLanesExt kLoop8LanesA s2' s2' ++ [.val (.int .w64 (s0'.getD 20 0#64))] ++
    keccakLanesExt kLoop8LanesB s2' s2'
  let eb0 := stackExtBuf (ab 0) stack (slots16ToExt c16 ++ [])
  have hChain : runExtBrChain ecfgGenKp mlkemV5GenKp_l1 symMapKeccakExt allocaMapGenKpExt 2 95 sargs95 [eb0, rcExtBuf (symAddr 3)] = runExtBrChain ecfgGenKp mlkemV5GenKp_l1 symMapKeccakExt allocaMapGenKpExt 2 95 sargs95 [eb0, rcExtBuf (symAddr 3)] := rfl
  reduce_ext_rhs_let hChain eb5; have hArgs : sargs95.map (ExtVal.eval bases) =
      [BitVec.ofNat 64 col + 1#64, s1'.getD 20 0#64, ab 0 + 27899#64, ab 0 + 28152#64,
       544#64, 256#64, ab 0 + 27888#64, ab 0 + 30032#64, ab 0 + 29072#64,
       BitVec.ofNat 64 col, ab 0 + 17424#64, ab 0 + 8464#64, symAddr 3].map (.int .w64) ++
      keccakLanesVal kLoop8LanesA s2' s2' ++ [.int .w64 (s0'.getD 20 0#64)] ++
      keccakLanesVal kLoop8LanesB s2' s2' := by
    simp [sargs95, keccakLanesExt, keccakLanesVal, kLoop8LanesA, kLoop8LanesB, ExtVal.eval, bases, basesKeccak]
  rw [← hArgs]
  refine bufReaches_chain_ext_two (bases := bases) rfl rfl hAlign rfl (stackExtBuf_matches_slots16 hLen
      (offs16_le_of_all (offs := [2224, 2144] ++ b95S01ZipOffs) rfl (by decide))
      hC16 (fun _ _ _ h => by cases h))
    rfl hChain rfl rfl rfl rfl fun st5 hLen5 hM5 => ?_
  have hKeep5 : ∀ qOff qLen, b95b96Keep qOff qLen = true → (st5.drop qOff).take qLen = (stack.drop qOff).take qLen :=
    fun qOff qLen hQ => extBuf_untouched_slots_ranges hM5 rfl (slots := [1584, 1712, 1792]) (ranges := [(27888, 28392)])
      rfl qOff qLen (by simpa only [b95b96Keep, List.all_cons, List.all_nil, Bool.and_true] using hQ)
  have hB98S22 : StackSlots16 st5 (b98S22Slots s2') :=
    stackSlots16_of_list hM5 (by solve_eq_or_self)
  have hSq0 : (st5.drop 27888).take 168 = keccakExtractRate 21 s0' :=
    extract168_of_ext_list false (s1 := s1') (by omega) hM5 (by solve_eq_or_self)
      (hM5.get_slot64 (off := 28048) (by solve_eq_or_self)).2
  have hSq1 : (st5.drop 28056).take 168 = keccakExtractRate 21 s1' :=
    extract168_of_ext_list true (s0 := s0') (by omega) hM5 (by solve_eq_or_self)
      (hM5.get_slot64 (off := 28216) (by solve_eq_or_self)).2
  have hSq2 : (st5.drop 28224).take 168 = keccakExtractRate 21 s2' := extract168_of_ext_list false (s1 := s2') (by omega) hM5
      (by solve_eq_or_self)
      (by simpa [setWidth_64_dualLane] using (hM5.get_slot64 (off := 28384) (v := BitVec.truncate 64 (dualLane s2' s2' 20)) (by solve_eq_or_self)).2)
  convert hNext st5 hLen5 hKeep5 hSq0 hSq1 hSq2 hB98S22 using 2
  dsimp only [b98Args, b98ExtArgs, List.map, List.append, ExtVal.eval, bases, basesKeccak]
  simp only [BitVec.or_self]
private theorem phase1B_refillSqueeze_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {col : Nat} {s0 s1 s2 : KeccakState} {stack : List (BitVec 8)}
    (hAlign : (ab 0).toNat % 16 = 0) (hLen : stack.length = 29968) (hS01 : StackSlots16 stack (refillInS01Slots s0 s1))
    (hS22 : StackSlots16 stack (refillInS22Slots s2))
    (hNext : ∀ stack', stack'.length = 29968 → (∀ qOff qLen, keepRefillSqueeze qOff qLen = true →
        (stack'.drop qOff).take qLen = (stack.drop qOff).take qLen) →
      (stack'.drop 27888).take 168 = keccakExtractRate 21 (keccakF1600 s0) → (stack'.drop 28056).take 168 = keccakExtractRate 21 (keccakF1600 s1) →
      (stack'.drop 28224).take 168 = keccakExtractRate 21 (keccakF1600 s2) →
      StackSlots16 stack' (refillInS01Slots (keccakF1600 s0) (keccakF1600 s1)) →
      StackSlots16 stack' (b136S01Slots (keccakF1600 s0) (keccakF1600 s1)) → StackSlots16 stack' (b98S22Slots (keccakF1600 s2)) →
      GenKpReach symAddr ab tls Stop rs 98 (b98Args (ab 0) (symAddr 3) col (keccakF1600 s2) 0) stack') :
    GenKpReach symAddr ab tls Stop rs 84 (b84Args (ab 0) (symAddr 3) col s0 s1 s2) stack := by
  refine b84_ok hAlign hLen hS01 ?_
  intro st1 hLen1 hKeep1 hB84S22 hSp2_85 hSp3_85 hSp4_85
  have hS22_1 : StackSlots16 st1 (refillInS22Slots s2) := stackSlots16_preserve refillInS22Offs hKeep1 rfl (by decide) hS22
  refine keccakLoop7_b85_ok hAlign hLen1 hSp2_85 hSp3_85 hSp4_85 ?_
  intro st2 hLen2 hKeep2 hSp2_89 hSp3_89 hSp4_89
  have hS22_2 : StackSlots16 st2 (refillInS22Slots s2) := stackSlots16_preserve refillInS22Offs hKeep2 rfl (by decide) hS22_1
  have hB84S22_2 : StackSlots16 st2 (b84ExtraS22Slots s2) := stackSlots16_preserve b84ExtraS22Offs hKeep2 rfl (by decide) hB84S22
  refine b89_b90_ok hAlign hLen2 hSp2_89 hSp3_89 hSp4_89 hS22_2 hB84S22_2 ?_
  intro st3 hLen3 hKeep3 hS01_3 hB136_3 hB95_3 hSp3_91 hSp4_91
  refine keccakLoop8_b91_ok hAlign hLen3 hSp3_91 hSp4_91 ?_
  intro st4 hLen4 hKeep4 hSp3_95 hSp4_95
  have hS01_4 : StackSlots16 st4 (refillInS01Slots (keccakF1600 s0) (keccakF1600 s1)) :=
    stackSlots16_preserve refillInS01Offs hKeep4 rfl (by decide) hS01_3
  have hB136_4 : StackSlots16 st4 (b136S01Slots (keccakF1600 s0) (keccakF1600 s1)) :=
    stackSlots16_preserve b136S01Offs hKeep4 rfl (by decide) hB136_3
  have hB95_4 : StackSlots16 st4 (b95S01ZipSlots (keccakF1600 s0) (keccakF1600 s1)) :=
    stackSlots16_preserve b95S01ZipOffs hKeep4 rfl (by decide) hB95_3
  refine b95_b96_ok hAlign hLen4 hSp3_95 hSp4_95 hB95_4 ?_
  intro st5 hLen5 hKeep5 hSq0 hSq1 hSq2 hB98S22; have hKeepAll : ∀ qOff qLen, keepRefillSqueeze qOff qLen = true →
      (st5.drop qOff).take qLen = (stack.drop qOff).take qLen := by
    intro qOff qLen hQ; simp only [keepRefillSqueeze, Bool.and_eq_true] at hQ
    have hK1 := keepDisjointSlots16_of_keepOutside (slots := b84StoreSlots) (by decide) hQ.1
    have hK2 := keepDisjointSlots16_of_keepOutside (slots := kLoop7Slots) (by decide) hQ.1
    have hK3 := keepDisjointSlots16_of_keepOutside (slots := b89b90StoreSlots) (by decide) hQ.1
    have hK4 := keepDisjointSlots16_of_keepOutside (slots := kLoop8Slots) (by decide) hQ.1
    have hK5 : b95b96Keep qOff qLen = true := by
      simp only [b95b96Keep, Bool.and_eq_true]
      exact ⟨keepDisjointSlots16_of_keepOutside (slots := [1584, 1712, 1792]) (by decide) hQ.1, hQ.2⟩
    rw [hKeep5 _ _ hK5, hKeep4 _ _ hK4, hKeep3 _ _ hK3, hKeep2 _ _ hK2, hKeep1 _ _ hK1]
  have hS01_5 : StackSlots16 st5 (refillInS01Slots (keccakF1600 s0) (keccakF1600 s1)) :=
    stackSlots16_preserve refillInS01Offs hKeep5 rfl (by decide) hS01_4
  have hB136_5 : StackSlots16 st5 (b136S01Slots (keccakF1600 s0) (keccakF1600 s1)) :=
    stackSlots16_preserve b136S01Offs hKeep5 rfl (by decide) hB136_4
  exact hNext st5 hLen5 hKeepAll hSq0 hSq1 hSq2 hS01_5 hB136_5 hB98S22

/-! ### Section 6B: Initial Squeeze (`b4[18..68] → L1 → b9 → L2 → b14 → L3 → b19 → L4 → b24 → L5 → b29 → L6 → b34..b39 → b41`) -/

private theorem bsl_xor_eq_and_or (vd vn vm : BitVec 128) :
    ((vn ^^^ vm) &&& vd) ^^^ vm = (vd &&& vn) ||| (~~~vd &&& vm) := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_xor, BitVec.getLsbD_and,
    BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases vd.getLsbD i <;> cases vn.getLsbD i <;> cases vm.getLsbD i <;> rfl
private theorem bvInsertBits_64_64_eq_simdIns64 (a b : BitVec 128) :
    bvInsertBits 64 64 a b = Ntt768SimdBase.simdIns64 a 1 (lane64 b ⟨0, by decide⟩) := by
  have hL0 : lane64 (bvInsertBits 64 64 a b) ⟨0, by decide⟩ = lane64 a ⟨0, by decide⟩ := by
    apply BitVec.eq_of_getElem_eq; intro i hi
    simp [← BitVec.getLsbD_eq_getElem, lane64, bvInsertBits, hi]
  have hL1 : lane64 (bvInsertBits 64 64 a b) ⟨1, by decide⟩ = lane64 b ⟨0, by decide⟩ := by
    apply BitVec.eq_of_getElem_eq; intro i hi
    simp [← BitVec.getLsbD_eq_getElem, lane64, bvInsertBits, hi, show 64 + i < 128 by omega]
  apply BitVec.eq_of_getElem_eq; intro i hi
  by_cases h64 : i < 64
  · have h := congrArg (fun x : BitVec 64 => x.getLsbD i)
      (hL0.trans (Ntt768SimdBase.lane64_simdIns64 a 1 (lane64 b ⟨0, by decide⟩) ⟨0, by decide⟩).symm)
    simpa [← BitVec.getLsbD_eq_getElem, lane64, h64] using h
  · have hi' : i - 64 < 64 := by omega
    have h := congrArg (fun x : BitVec 64 => x.getLsbD (i - 64))
      (hL1.trans (Ntt768SimdBase.lane64_simdIns64 a 1 (lane64 b ⟨0, by decide⟩) ⟨1, by decide⟩).symm)
    simpa [← BitVec.getLsbD_eq_getElem, lane64, hi', show 64 + (i - 64) = i by omega] using h
private theorem setWidth_64_zeroExtend_lane64_1 (s0 s1 : KeccakState) (k : Nat) :
    BitVec.setWidth 64 (BitVec.zeroExtend 128 (lane64 (dualLane s0 s1 k) 1)) = s1.getD k 0#64 := by
  have h1 : lane64 (dualLane s0 s1 k) 1 = s1.getD k 0#64 := lane64_dualLane_1 s0 s1 k; rw [h1]; apply BitVec.eq_of_getElem_eq; intro i hi
  simp [BitVec.zeroExtend]
private def scExtCol (col : Nat) : List ExtVal :=
  [.ptr 0 27899, .ptr 0 28152, .val (.int .w64 544#64), .val (.int .w64 256#64),
   .ptr 0 27888, .ptr 0 30032, .ptr 0 29072, .val (.int .w64 (BitVec.ofNat 64 col)), .ptr 0 17424, .ptr 0 8464, .ptr 1 0]
private def scValsCol (ab0 rcAddr : BitVec 64) (col : Nat) : List Val := (scExtCol col).map (ExtVal.eval (basesKeccak ab0 rcAddr 0))
private def b4TailInitSlots (rho : List (BitVec 8)) : List (Nat × BitVec 128) :=
  [(112, FromSeedSampleNttBase.cstBf0Val), (384, FromSeedSampleNttBase.cstBe0Val),
   (400, rhoDupVec rho 3), (416, rhoDupVec rho 2), (432, rhoDupVec rho 1), (448, rhoDupVec rho 0)]
private def b4TailInitOffs : List Nat := [112, 384, 400, 416, 432, 448]
private def b4TailStoreSlots : List Nat := [1648, 2208, 2224]
private theorem b4_tail_ok {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rs : RegEnv} {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop}
    {col : Nat} {rho : List (BitVec 8)} {stack : List (BitVec 8)} {u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u13 u14 u15 u26 : Val}
    (hCol : col < 256) (hAlign : (ab 0).toNat % 16 = 0) (hLen : stack.length = 29968) (hInit : StackSlots16 stack (b4TailInitSlots rho))
    (hNext :
      let s0 := SampleNttLoopDefs.shake128InitState rho (BitVec.ofNat 8 col) 0#8
      let s1 := SampleNttLoopDefs.shake128InitState rho (BitVec.ofNat 8 col) 1#8
      ∀ env' stack', stack'.length = 29968 → (∀ qOff qLen, keepDisjointSlots16 b4TailStoreSlots qOff qLen = true →
          (stack'.drop qOff).take qLen = (stack.drop qOff).take qLen) →
        (stack'.drop 1648).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0 s1 3)) →
        (stack'.drop 2208).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0 s1 4)) →
        (stack'.drop 2224).take 16 = Val.encodeLE .w128 (.v128 (Ntt768SimdBase.simdIns8 0#128 0 ((BitVec.ofNat 64 col).truncate 8))) →
        envGetList env' [39, 73, 72, 71, 70, 69, 68, 67, 60, 66, 65, 64, 26, 35, 5, 11, 12,
            19, 23, 30, 3, 18, 42, 37, 43, 20, 33, 36, 28, 25, 24, 4, 13, 22, 21] =
          .int .w64 0#64 :: scValsCol (ab 0) (symAddr 3) col ++ keccakLanesVal kLoop1Lanes s0 s1 →
        BufFuncMReaches [.init (ab 0) .full stack', .init (symAddr 3) .discarded keccakRcAtom.bytes] (k env' rs) Q arm64BufRawSem) :
    let env18 : List Val := [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, .int .w64 (BitVec.ofNat 64 col), u13, u14, u15,
       .int .w64 (symAddr 3), .int .w64 (ab 0 + 8464#64), .int .w64 (ab 0 + 17424#64),
       .int .w64 (ab 0 + 29072#64), .int .w64 (ab 0 + 30032#64), .int .w64 (ab 0 + 27888#64),
       .int .w64 256#64, .int .w64 544#64, .int .w64 (ab 0 + 28152#64),
       .int .w64 (ab 0 + 27899#64), u26]
    BufFuncMReaches [.init (ab 0) .full stack, .init (symAddr 3) .discarded keccakRcAtom.bytes]
      (evalPromotedOps symAddr ab tls (((genKpBlk 4).ops.drop 18).map .orig) env18 rs k)
      Q arm64BufRawSem := by
  dsimp only
  let bases := basesKeccak (ab 0) (symAddr 3) 0
  let senv0 : List ExtVal := [.val u0, .val u1, .val u2, .val u3, .val u4, .val u5, .val u6, .val u7,
     .val u8, .val u9, .val u10, .val u11, .val (.int .w64 (BitVec.ofNat 64 col)),
     .val u13, .val u14, .val u15,
     .ptr 1 0, .ptr 0 8464, .ptr 0 17424, .ptr 0 29072, .ptr 0 30032, .ptr 0 27888,
     .val (.int .w64 256#64), .val (.int .w64 544#64), .ptr 0 28152, .ptr 0 27899, .val u26]
  let outVars : List VarId := [39, 73, 72, 71, 70, 69, 68, 67, 60, 66, 65, 64, 26, 35, 5, 11, 12,
     19, 23, 30, 3, 18, 42, 37, 43, 20, 33, 36, 28, 25, 24, 4, 13, 22, 21]
  let eb0 := stackExtBuf (ab 0) stack (slots16ToExt (b4TailInitSlots rho) ++ [])
  have hStep : stepExtOpsFast ecfgGenKp symMapKeccakExt allocaMapGenKpExt ((genKpBlk 4).ops.drop 18) senv0 [eb0, rcExtBuf (symAddr 3)] =
      stepExtOpsFast ecfgGenKp symMapKeccakExt allocaMapGenKpExt ((genKpBlk 4).ops.drop 18) senv0
      [eb0, rcExtBuf (symAddr 3)] := rfl
  reduce_ext_rhs hStep; have hEnv0 : senv0.map (ExtVal.eval bases) = [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11,
       .int .w64 (BitVec.ofNat 64 col), u13, u14, u15,
       .int .w64 (symAddr 3), .int .w64 (ab 0 + 8464#64), .int .w64 (ab 0 + 17424#64),
       .int .w64 (ab 0 + 29072#64), .int .w64 (ab 0 + 30032#64), .int .w64 (ab 0 + 27888#64),
       .int .w64 256#64, .int .w64 544#64, .int .w64 (ab 0 + 28152#64),
       .int .w64 (ab 0 + 27899#64), u26] := rfl
  have hAppNil : ((genKpBlk 4).ops.drop 18).map PromotedOp.orig = ((genKpBlk 4).ops.drop 18).map PromotedOp.orig ++ [] := (List.append_nil _).symm
  rw [← hEnv0, hAppNil]
  refine bufFuncMReaches_of_stepExtOpsFast (ecfg := ecfgGenKp) (bases := bases) (fun _ => hAlign)
    (bases_pair rfl rfl)
    (symMapKeccakExt_sound rfl) (allocaMapGenKpExt_sound rfl) rfl rfl hStep
    (extBufsMatch_cons
      (stackExtBuf_matches_slots16 hLen (offs16_le_of_all (offs := b4TailInitOffs) rfl (by decide)) hInit (fun _ _ _ h => by cases h))
      (extBufsMatch_cons (rcExtBuf_matches bases (symAddr 3)) (extBufsMatch_nil bases)))
    fun m' hM' => ?_
  rcases extBufsMatch_two_extract (bases := bases) rfl rfl rfl hM' with ⟨st', rfl, hLen', hM0'⟩
  have hKeep := extBuf_untouched_slots16 hM0' rfl (slots := b4TailStoreSlots) rfl
  let s0 := SampleNttLoopDefs.shake128InitState rho (BitVec.ofNat 8 col) 0#8
  let s1 := SampleNttLoopDefs.shake128InitState rho (BitVec.ofNat 8 col) 1#8
  have hSp3 : (st'.drop 1648).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0 s1 3)) := by
    rw [(hM0'.get_slot128 (off := 1648) rfl).2, FromSeedSampleNttBase.hw_rho_dual rho (BitVec.ofNat 8 col) 0#8 (BitVec.ofNat 8 col) 1#8 (by decide)]
  have hSp4 : (st'.drop 2208).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0 s1 4)) := by
    rw [(hM0'.get_slot128 (off := 2208) rfl).2]
    apply congrArg (fun v => Val.encodeLE .w128 (.v128 v))
    simp only [argAt, Val.as128, BitVec.or_self]; rw [bvInsertBits_64_64_eq_simdIns64, bsl_xor_eq_and_or, bsl_xor_eq_and_or]
    exact FromSeedSampleNttBase.hw_lane4_pair01 rho hCol
  have hSp2224 := (hM0'.get_slot128 (off := 2224) rfl).2; simp only [evalPromotedOps]
  refine hNext _ st' hLen' hKeep hSp3 hSp4 hSp2224 ?_
  have hr0 := FromSeedSampleNttBase.hw_rho_dual rho (BitVec.ofNat 8 col) 0#8 (BitVec.ofNat 8 col) 1#8 (k := 0) (by decide)
  have hr1 := FromSeedSampleNttBase.hw_rho_dual rho (BitVec.ofNat 8 col) 0#8 (BitVec.ofNat 8 col) 1#8 (k := 1) (by decide)
  have hr2 := FromSeedSampleNttBase.hw_rho_dual rho (BitVec.ofNat 8 col) 0#8 (BitVec.ofNat 8 col) 1#8 (k := 2) (by decide)
  have hf20 := FromSeedSampleNttBase.hw_fneg_zero_dual rho (BitVec.ofNat 8 col) 0#8 (BitVec.ofNat 8 col) 1#8
  have hz := fun (k : Nat) (h1 : ¬ k < 4) (h2 : k ≠ 4) (h3 : k ≠ 20) (h4 : k < 25) =>
    FromSeedSampleNttBase.hw_zero_dual rho (BitVec.ofNat 8 col) 0#8 (BitVec.ofNat 8 col) 1#8 h1 h2 h3 h4
  dsimp only [envGetList, List.map, envGet, ExtVal.eval, bases, basesKeccak, scValsCol, scExtCol, keccakLanesVal, kLoop1Lanes, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.cons_append, List.nil_append]
  simp only [List.cons.injEq, and_true, true_and, Val.v128.injEq]
  exact ⟨hz 18 (by decide) (by decide) (by decide) (by decide), hz 19 (by decide) (by decide) (by decide) (by decide), hr2,
    hz 7 (by decide) (by decide) (by decide) (by decide),
    hz 8 (by decide) (by decide) (by decide) (by decide),
    hz 11 (by decide) (by decide) (by decide) (by decide),
    hz 15 (by decide) (by decide) (by decide) (by decide), hr0,
    hz 5 (by decide) (by decide) (by decide) (by decide),
    hz 10 (by decide) (by decide) (by decide) (by decide),
    hz 23 (by decide) (by decide) (by decide) (by decide),
    hz 22 (by decide) (by decide) (by decide) (by decide),
    hz 24 (by decide) (by decide) (by decide) (by decide),
    hz 12 (by decide) (by decide) (by decide) (by decide), hr1,
    hz 21 (by decide) (by decide) (by decide) (by decide), hf20,
    hz 17 (by decide) (by decide) (by decide) (by decide),
    hz 16 (by decide) (by decide) (by decide) (by decide),
    hz 6 (by decide) (by decide) (by decide) (by decide),
    hz 9 (by decide) (by decide) (by decide) (by decide),
    hz 14 (by decide) (by decide) (by decide) (by decide),
    hz 13 (by decide) (by decide) (by decide) (by decide)⟩
private def b9InitSlots (rho : List (BitVec 8)) (col : Nat) : List (Nat × BitVec 128) :=
  [(96, FromSeedSampleNttBase.cstC00Val), (384, FromSeedSampleNttBase.cstBe0Val),
   (400, rhoDupVec rho 3), (416, rhoDupVec rho 2), (432, rhoDupVec rho 1), (448, rhoDupVec rho 0),
   (2224, Ntt768SimdBase.simdIns8 0#128 0 ((BitVec.ofNat 64 col).truncate 8))]
private def b9InitOffs : List Nat := [96, 384, 400, 416, 432, 448, 2224]
private def b9StoreSlots : List Nat :=
  [848, 864, 880, 896, 912, 928, 944, 960, 976, 992, 1008, 1024, 1040, 1056, 1248, 1520, 1616, 1632, 1664, 1680, 1872, 2128, 2192, 2224]
private def f1_01_b9Slots (s0 s1 : KeccakState) : List (Nat × BitVec 128) :=
  [(848, dualLane s0 s1 0),  (864, dualLane s0 s1 10), (880, dualLane s0 s1 20),
   (896, dualLane s0 s1 15), (912, dualLane s0 s1 16), (928, dualLane s0 s1 12),
   (944, dualLane s0 s1 13), (960, dualLane s0 s1 5),  (976, dualLane s0 s1 6),
   (992, dualLane s0 s1 11), (1008, dualLane s0 s1 17), (1024, dualLane s0 s1 2),
   (1040, dualLane s0 s1 7), (1056, dualLane s0 s1 18), (1248, dualLane s0 s1 21),
   (1616, dualLane s0 s1 8), (1632, dualLane s0 s1 9),  (1664, dualLane s0 s1 19),
   (1680, dualLane s0 s1 14), (1872, dualLane s0 s1 22), (2128, dualLane s0 s1 24), (2192, dualLane s0 s1 23)]
private def f1_01_b9Offs : List Nat :=
  [848, 864, 880, 896, 912, 928, 944, 960, 976, 992, 1008, 1024, 1040, 1056, 1248, 1616, 1632, 1664, 1680, 1872, 2128, 2192]
private def f1_01_allSlots (s0 s1 : KeccakState) : List (Nat × BitVec 128) :=
  [(1600, dualLane s0 s1 1), (1648, dualLane s0 s1 3), (2208, dualLane s0 s1 4)] ++ f1_01_b9Slots s0 s1
private def f1_01_allOffs : List Nat := [1600, 1648, 2208] ++ f1_01_b9Offs
private theorem b9_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {col : Nat} {rho : List (BitVec 8)} {f1_0 f1_1 : KeccakState} {stack : List (BitVec 8)}
    (hCol : col < 256) (hAlign : (ab 0).toNat % 16 = 0) (hLen : stack.length = 29968) (hInit : StackSlots16 stack (b9InitSlots rho col))
    (hNext :
      let s2 := SampleNttLoopDefs.shake128InitState rho (BitVec.ofNat 8 col) 2#8
      ∀ st', st'.length = 29968 → (∀ qOff qLen, keepDisjointSlots16 b9StoreSlots qOff qLen = true →
          (st'.drop qOff).take qLen = (stack.drop qOff).take qLen) →
        StackSlots16 st' (f1_01_b9Slots f1_0 f1_1) → (st'.drop 2224).take 16 = Val.encodeLE .w128 (.v128 (dualLane s2 s2 4)) →
        (st'.drop 1520).take 16 = Val.encodeLE .w128 (.v128 (dualLane s2 s2 7)) →
        GenKpReach symAddr ab tls Stop rs 10 (.int .w64 0#64 :: scValsCol (ab 0) (symAddr 3) col ++ keccakLanesVal kLoop2Lanes s2 s2) st') :
    GenKpReach symAddr ab tls Stop rs 9 (scValsCol (ab 0) (symAddr 3) col ++ keccakLanesVal kLoop1ExitLanes f1_0 f1_1) stack := by
  let bases := basesKeccak (ab 0) (symAddr 3) 0
  let sargs9 := scExtCol col ++ keccakLanesExt kLoop1ExitLanes f1_0 f1_1
  let eb0 := stackExtBuf (ab 0) stack (slots16ToExt (b9InitSlots rho col) ++ [])
  have hChain : runExtBrChain ecfgGenKp mlkemV5GenKp_l1 symMapKeccakExt allocaMapGenKpExt 1 9 sargs9 [eb0, rcExtBuf (symAddr 3)] = runExtBrChain ecfgGenKp mlkemV5GenKp_l1 symMapKeccakExt allocaMapGenKpExt 1 9 sargs9 [eb0, rcExtBuf (symAddr 3)] := rfl
  reduce_ext_rhs_let hChain eb9; have hArgs : sargs9.map (ExtVal.eval bases) =
      scValsCol (ab 0) (symAddr 3) col ++ keccakLanesVal kLoop1ExitLanes f1_0 f1_1 := by
    simp [sargs9, scValsCol, keccakLanesExt, keccakLanesVal, kLoop1ExitLanes, ExtVal.eval, bases]
  rw [← hArgs]
  refine bufReaches_chain_ext_two (bases := bases) rfl rfl hAlign rfl
    (stackExtBuf_matches_slots16 hLen (offs16_le_of_all (offs := b9InitOffs) rfl (by decide)) hInit (fun _ _ _ h => by cases h))
    rfl hChain rfl rfl rfl rfl fun st' hLen' hM' => ?_
  have hKeep' := extBuf_untouched_slots16 hM' rfl (slots := b9StoreSlots) rfl
  let s2 := SampleNttLoopDefs.shake128InitState rho (BitVec.ofNat 8 col) 2#8
  have hF1 : StackSlots16 st' (f1_01_b9Slots f1_0 f1_1) := stackSlots16_of_list hM' rfl
  have hSp4 : (st'.drop 2224).take 16 = Val.encodeLE .w128 (.v128 (dualLane s2 s2 4)) := by
    rw [(hM'.get_slot128 (off := 2224) rfl).2]; apply congrArg (fun v => Val.encodeLE .w128 (.v128 v))
    rw [bsl_xor_eq_and_or]; exact FromSeedSampleNttBase.hw_lane4_pair22 rho hCol
  have hSp7 : (st'.drop 1520).take 16 = Val.encodeLE .w128 (.v128 (dualLane s2 s2 7)) := by
    rw [(hM'.get_slot128 (off := 1520) rfl).2]; apply congrArg (fun v => Val.encodeLE .w128 (.v128 v))
    exact FromSeedSampleNttBase.hw_zero_dual rho (BitVec.ofNat 8 col) 2#8 (BitVec.ofNat 8 col) 2#8 (by decide) (by decide) (by decide) (by decide)
  convert hNext st' hLen' hKeep' hF1 hSp4 hSp7 using 2
  have hl5 : dup2x64 (lane64 (((Ntt768SimdBase.simdIns8 0#128 0 ((BitVec.ofNat 64 col).truncate 8) ^^^
          FromSeedSampleNttBase.cstC00Val) &&& FromSeedSampleNttBase.cstBe0Val) ^^^
          FromSeedSampleNttBase.cstC00Val) 1) = dualLane s2 s2 5 := by
    rw [bsl_xor_eq_and_or]; exact FromSeedSampleNttBase.hw_lane5_pair22 rho hCol
  have hr0 := FromSeedSampleNttBase.hw_rho_dual rho (BitVec.ofNat 8 col) 2#8 (BitVec.ofNat 8 col) 2#8 (k := 0) (by decide)
  have hr1 := FromSeedSampleNttBase.hw_rho_dual rho (BitVec.ofNat 8 col) 2#8 (BitVec.ofNat 8 col) 2#8 (k := 1) (by decide)
  have hr2 := FromSeedSampleNttBase.hw_rho_dual rho (BitVec.ofNat 8 col) 2#8 (BitVec.ofNat 8 col) 2#8 (k := 2) (by decide)
  have hr3 := FromSeedSampleNttBase.hw_rho_dual rho (BitVec.ofNat 8 col) 2#8 (BitVec.ofNat 8 col) 2#8 (k := 3) (by decide)
  have hf20 := FromSeedSampleNttBase.hw_fneg_zero_dual rho (BitVec.ofNat 8 col) 2#8 (BitVec.ofNat 8 col) 2#8
  have hz := fun (k : Nat) (h1 : ¬ k < 4) (h2 : k ≠ 4) (h3 : k ≠ 20) (h4 : k < 25) =>
    FromSeedSampleNttBase.hw_zero_dual rho (BitVec.ofNat 8 col) 2#8 (BitVec.ofNat 8 col) 2#8 h1 h2 h3 h4
  dsimp only [List.map, ExtVal.eval, bases, basesKeccak, scValsCol, scExtCol, keccakLanesVal, kLoop2Lanes, HAppend.hAppend, Append.append, List.append]
  simp only [List.cons.injEq, and_true, true_and, Val.v128.injEq]
  exact ⟨hl5, hz 8 (by decide) (by decide) (by decide) (by decide), hz 22 (by decide) (by decide) (by decide) (by decide),
    hz 10 (by decide) (by decide) (by decide) (by decide), hz 16 (by decide) (by decide) (by decide) (by decide),
    hz 11 (by decide) (by decide) (by decide) (by decide), hz 9 (by decide) (by decide) (by decide) (by decide),
    hz 14 (by decide) (by decide) (by decide) (by decide), hr0,
    hz 24 (by decide) (by decide) (by decide) (by decide), hz 6 (by decide) (by decide) (by decide) (by decide),
    hf20, hz 17 (by decide) (by decide) (by decide) (by decide), hz 12 (by decide) (by decide) (by decide) (by decide),
    hz 21 (by decide) (by decide) (by decide) (by decide), hr2,
    hz 13 (by decide) (by decide) (by decide) (by decide), hz 15 (by decide) (by decide) (by decide) (by decide),
    hr1, hz 19 (by decide) (by decide) (by decide) (by decide), hz 18 (by decide) (by decide) (by decide) (by decide),
    hr3, hz 23 (by decide) (by decide) (by decide) (by decide)⟩
private def b14LowStoreSlots : List Nat :=
  [656, 672, 688, 704, 720, 736, 752, 768, 784, 800, 816, 832, 1232, 1536, 1552, 1568, 1584, 1856, 1920, 1936, 2016, 2112, 2160]
private def b14Keep (qOff qLen : Nat) : Bool := keepDisjointSlots16 b14LowStoreSlots qOff qLen && keepOutside 11336 11544 qOff qLen
private def f1_22_b14Slots (s2 : KeccakState) : List (Nat × BitVec 128) :=
  [(656, dualLane s2 s2 0),  (672, dualLane s2 s2 20), (688, dualLane s2 s2 15),
   (704, dualLane s2 s2 5),  (720, dualLane s2 s2 10), (736, dualLane s2 s2 16),
   (752, dualLane s2 s2 17), (768, dualLane s2 s2 11), (784, dualLane s2 s2 6),
   (800, dualLane s2 s2 12), (816, dualLane s2 s2 18), (832, dualLane s2 s2 3),
   (1232, dualLane s2 s2 21), (1536, dualLane s2 s2 19), (1552, dualLane s2 s2 13),
   (1568, dualLane s2 s2 8), (1584, dualLane s2 s2 14), (1936, dualLane s2 s2 9),
   (2016, dualLane s2 s2 22), (2112, dualLane s2 s2 23), (2160, dualLane s2 s2 24)]
private def f1_22_b14Offs : List Nat :=
  [656, 672, 688, 704, 720, 736, 752, 768, 784, 800, 816, 832, 1232, 1536, 1552, 1568, 1584, 1936, 2016, 2112, 2160]
private def f1_22_allSlots (s2 : KeccakState) : List (Nat × BitVec 128) :=
  [(1408, dualLane s2 s2 1), (1424, dualLane s2 s2 2), (1520, dualLane s2 s2 7), (2224, dualLane s2 s2 4)] ++ f1_22_b14Slots s2
private def f1_22_allOffs : List Nat := [1408, 1424, 1520, 2224] ++ f1_22_b14Offs
private theorem b14_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {col : Nat} {f1_0 f1_1 f1_2 : KeccakState} {stack : List (BitVec 8)}
    (hAlign : (ab 0).toNat % 16 = 0) (hLen : stack.length = 29968)
    (hPtr152 : (stack.drop 152).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 11336#64))) (hF1_01 : StackSlots16 stack (f1_01_allSlots f1_0 f1_1))
    (hNext : ∀ st', st'.length = 29968 → (∀ qOff qLen, b14Keep qOff qLen = true → (st'.drop qOff).take qLen = (stack.drop qOff).take qLen) →
      StackSlots16 st' (f1_22_b14Slots f1_2) → (st'.drop 1856).take 16 = Val.encodeLE .w128 (.v128 (dualLane f1_0 f1_1 8)) →
      (st'.drop 1920).take 16 = Val.encodeLE .w128 (.v128 (dualLane f1_0 f1_1 4)) →
      GenKpReach symAddr ab tls Stop rs 15 (.int .w64 0#64 :: scValsCol (ab 0) (symAddr 3) col ++ keccakLanesVal kLoop3Lanes f1_0 f1_1) st') :
    GenKpReach symAddr ab tls Stop rs 14 (scValsCol (ab 0) (symAddr 3) col ++ keccakLanesVal kLoop2ExitLanes f1_2 f1_2) stack := by
  let bases := basesKeccak (ab 0) (symAddr 3) 0
  let sargs14 := scExtCol col ++ keccakLanesExt kLoop2ExitLanes f1_2 f1_2
  let eb0 := stackExtBuf (ab 0) stack (slots16ToExt (f1_01_allSlots f1_0 f1_1) ++ [(152, .w64, .ptr 0 11336)])
  have hChain : runExtBrChain ecfgGenKp mlkemV5GenKp_l1 symMapKeccakExt allocaMapGenKpExt 1 14 sargs14 [eb0, rcExtBuf (symAddr 3)] = runExtBrChain ecfgGenKp mlkemV5GenKp_l1 symMapKeccakExt allocaMapGenKpExt 1 14 sargs14 [eb0, rcExtBuf (symAddr 3)] := rfl
  reduce_ext_rhs_let hChain eb14; have hArgs : sargs14.map (ExtVal.eval bases) =
      scValsCol (ab 0) (symAddr 3) col ++ keccakLanesVal kLoop2ExitLanes f1_2 f1_2 := by
    simp [sargs14, scValsCol, keccakLanesExt, keccakLanesVal, kLoop2ExitLanes, ExtVal.eval, bases]
  rw [← hArgs]
  refine bufReaches_chain_ext_two (bases := bases) rfl rfl hAlign rfl
    (stackExtBuf_matches_slots16 hLen (offs16_le_of_all (offs := f1_01_allOffs) rfl (by decide)) hF1_01 fun _ _ _ hm => by
      simp only [List.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
      exact extBuf_slotPtr_of_slice (by decide) (by simpa [val_encodeLE_w64_eq, bases, basesKeccak] using hPtr152))
    rfl hChain rfl rfl rfl rfl fun st' hLen' hM' => ?_
  have hKeep' : ∀ qOff qLen, b14Keep qOff qLen = true → (st'.drop qOff).take qLen = (stack.drop qOff).take qLen :=
    fun qOff qLen hQ => extBuf_untouched_slots_ranges hM' rfl (slots := b14LowStoreSlots) (ranges := [(11336, 11544)])
      rfl qOff qLen (by simpa only [b14Keep, List.all_cons, List.all_nil, Bool.and_true] using hQ)
  have hF1_22 : StackSlots16 st' (f1_22_b14Slots f1_2) := stackSlots16_of_list hM' rfl
  convert hNext st' hLen' hKeep' hF1_22 (hM'.get_slot128 (off := 1856) rfl).2 (hM'.get_slot128 (off := 1920) rfl).2 using 2
  dsimp only [scValsCol, scExtCol, keccakLanesVal, kLoop3Lanes, List.map, List.append, ExtVal.eval, bases, basesKeccak]; rfl
private def b19StoreSlots : List Nat := [368, 464, 480, 496, 512, 528, 544, 560, 576, 592, 608, 624, 640, 1456, 1472, 1488, 1504, 1824, 1888, 2032]
private def f2_01_b19Slots (s0 s1 : KeccakState) : List (Nat × BitVec 128) :=
  [(368, dualLane s0 s1 20), (464, dualLane s0 s1 0),  (480, dualLane s0 s1 10),
   (496, dualLane s0 s1 5),  (512, dualLane s0 s1 15), (528, dualLane s0 s1 6),
   (544, dualLane s0 s1 16), (560, dualLane s0 s1 11), (576, dualLane s0 s1 17),
   (592, dualLane s0 s1 12), (608, dualLane s0 s1 7),  (624, dualLane s0 s1 3),
   (640, dualLane s0 s1 18), (1456, dualLane s0 s1 13), (1472, dualLane s0 s1 19), (1488, dualLane s0 s1 9), (1504, dualLane s0 s1 14)]
private def f2_01_b19Offs : List Nat := [368, 464, 480, 496, 512, 528, 544, 560, 576, 592, 608, 624, 640, 1456, 1472, 1488, 1504]
private theorem b19_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {col : Nat} {f2_0 f2_1 : KeccakState} {stack : List (BitVec 8)}
    (hAlign : (ab 0).toNat % 16 = 0) (hLen : stack.length = 29968)
    (hSp8 : (stack.drop 1856).take 16 = Val.encodeLE .w128 (.v128 (dualLane f2_0 f2_1 8)))
    (hSp4 : (stack.drop 1920).take 16 = Val.encodeLE .w128 (.v128 (dualLane f2_0 f2_1 4)))
    (hNext : ∀ st', st'.length = 29968 → (∀ qOff qLen, keepDisjointSlots16 b19StoreSlots qOff qLen = true →
        (st'.drop qOff).take qLen = (stack.drop qOff).take qLen) →
      StackSlots16 st' (f2_01_b19Slots f2_0 f2_1) → (st'.drop 1824).take 16 = Val.encodeLE .w128 (.v128 (dualLane f2_0 f2_1 1)) →
      (st'.drop 1888).take 16 = Val.encodeLE .w128 (.v128 (dualLane f2_0 f2_1 7)) →
      (st'.drop 2032).take 16 = Val.encodeLE .w128 (.v128 (dualLane f2_0 f2_1 2)) →
      GenKpReach symAddr ab tls Stop rs 20 (.int .w64 0#64 :: scValsCol (ab 0) (symAddr 3) col ++ keccakLanesVal kLoop4Lanes f2_0 f2_1) st') :
    GenKpReach symAddr ab tls Stop rs 19 (scValsCol (ab 0) (symAddr 3) col ++ keccakLanesVal kLoop3Lanes f2_0 f2_1) stack := by
  let bases := basesKeccak (ab 0) (symAddr 3) 0
  let sargs19 := scExtCol col ++ keccakLanesExt kLoop3Lanes f2_0 f2_1
  let eb0 := stackExtBuf (ab 0) stack [(1856, .w128, .val (.v128 (dualLane f2_0 f2_1 8))), (1920, .w128, .val (.v128 (dualLane f2_0 f2_1 4)))]
  have hChain : runExtBrChain ecfgGenKp mlkemV5GenKp_l1 symMapKeccakExt allocaMapGenKpExt 1 19 sargs19 [eb0, rcExtBuf (symAddr 3)] = runExtBrChain ecfgGenKp mlkemV5GenKp_l1 symMapKeccakExt allocaMapGenKpExt 1 19 sargs19 [eb0, rcExtBuf (symAddr 3)] := rfl
  reduce_ext_rhs_let hChain eb19; have hArgs : sargs19.map (ExtVal.eval bases) =
      scValsCol (ab 0) (symAddr 3) col ++ keccakLanesVal kLoop3Lanes f2_0 f2_1 := by
    simp [sargs19, scValsCol, keccakLanesExt, keccakLanesVal, kLoop3Lanes, ExtVal.eval, bases]
  rw [← hArgs]
  refine bufReaches_chain_ext_two (bases := bases) rfl rfl hAlign rfl (stackExtBuf_matches hLen (fun _ _ _ hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact extBuf_slot128_of_slice (by decide) hSp8
      · exact extBuf_slot128_of_slice (by decide) hSp4) (fun _ _ h => by cases h))
    rfl hChain rfl rfl rfl rfl fun st' hLen' hM' => ?_
  have hKeep' := extBuf_untouched_slots16 hM' rfl (slots := b19StoreSlots) rfl
  have hF2 : StackSlots16 st' (f2_01_b19Slots f2_0 f2_1) := stackSlots16_of_list hM' (by solve_eq_or_self)
  convert hNext st' hLen' hKeep' hF2
    (hM'.get_slot128 (off := 1824) (by solve_eq_or_self)).2 (hM'.get_slot128 (off := 1888) (by solve_eq_or_self)).2 (hM'.get_slot128 (off := 2032) (by solve_eq_or_self)).2 using 2
  dsimp only [scValsCol, scExtCol, keccakLanesVal, kLoop4Lanes, List.map, HAppend.hAppend, Append.append, List.append, ExtVal.eval, bases, basesKeccak]
  simp only [BitVec.or_self]
private def b24StoreSlots : List Nat :=
  [1072, 1088, 1104, 1120, 1136, 1152, 1168, 1184, 1200, 1216, 1248, 1440, 1872, 1952, 1968, 1984, 2000, 2080, 2096, 2128, 2192, 2240]
private def f3_01_b24Slots (s0 s1 : KeccakState) : List (Nat × BitVec 128) :=
  [(1072, dualLane s0 s1 20), (1088, dualLane s0 s1 0),  (1104, dualLane s0 s1 15),
   (1120, dualLane s0 s1 10), (1136, dualLane s0 s1 16), (1152, dualLane s0 s1 11),
   (1168, dualLane s0 s1 12), (1184, dualLane s0 s1 13), (1200, dualLane s0 s1 17),
   (1216, dualLane s0 s1 6),  (1248, dualLane s0 s1 21), (1872, dualLane s0 s1 22),
   (1968, dualLane s0 s1 8),  (1984, dualLane s0 s1 14), (2000, dualLane s0 s1 9),
   (2080, dualLane s0 s1 18), (2096, dualLane s0 s1 19), (2128, dualLane s0 s1 24), (2192, dualLane s0 s1 23), (2240, dualLane s0 s1 4)]
private def f3_01_b24Offs : List Nat :=
  [1072, 1088, 1104, 1120, 1136, 1152, 1168, 1184, 1200, 1216, 1248, 1872, 1968, 1984, 2000, 2080, 2096, 2128, 2192, 2240]
private theorem b24_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {col : Nat} {f3_0 f3_1 f1_2 : KeccakState} {stack : List (BitVec 8)}
    (hAlign : (ab 0).toNat % 16 = 0) (hLen : stack.length = 29968) (hF1_22 : StackSlots16 stack (f1_22_allSlots f1_2))
    (hNext : ∀ st', st'.length = 29968 → (∀ qOff qLen, keepDisjointSlots16 b24StoreSlots qOff qLen = true →
        (st'.drop qOff).take qLen = (stack.drop qOff).take qLen) →
      StackSlots16 st' (f3_01_b24Slots f3_0 f3_1) → (st'.drop 1440).take 16 = Val.encodeLE .w128 (.v128 (dualLane f1_2 f1_2 3)) →
      (st'.drop 1952).take 16 = Val.encodeLE .w128 (.v128 (dualLane f1_2 f1_2 7)) →
      GenKpReach symAddr ab tls Stop rs 25 (.int .w64 0#64 :: scValsCol (ab 0) (symAddr 3) col ++ keccakLanesVal kLoop5Lanes f1_2 f1_2) st') :
    GenKpReach symAddr ab tls Stop rs 24 (scValsCol (ab 0) (symAddr 3) col ++ keccakLanesVal kLoop4ExitLanes f3_0 f3_1) stack := by
  let bases := basesKeccak (ab 0) (symAddr 3) 0
  let sargs24 := scExtCol col ++ keccakLanesExt kLoop4ExitLanes f3_0 f3_1
  let eb0 := stackExtBuf (ab 0) stack (slots16ToExt (f1_22_allSlots f1_2) ++ [])
  have hChain : runExtBrChain ecfgGenKp mlkemV5GenKp_l1 symMapKeccakExt allocaMapGenKpExt 1 24 sargs24 [eb0, rcExtBuf (symAddr 3)] = runExtBrChain ecfgGenKp mlkemV5GenKp_l1 symMapKeccakExt allocaMapGenKpExt 1 24 sargs24 [eb0, rcExtBuf (symAddr 3)] := rfl
  reduce_ext_rhs_let hChain eb24; have hArgs : sargs24.map (ExtVal.eval bases) =
      scValsCol (ab 0) (symAddr 3) col ++ keccakLanesVal kLoop4ExitLanes f3_0 f3_1 := by
    simp [sargs24, scValsCol, keccakLanesExt, keccakLanesVal, kLoop4ExitLanes, ExtVal.eval, bases]
  rw [← hArgs]
  refine bufReaches_chain_ext_two (bases := bases) rfl rfl hAlign rfl
    (stackExtBuf_matches_slots16 hLen (offs16_le_of_all (offs := f1_22_allOffs) rfl (by decide)) hF1_22 (fun _ _ _ h => by cases h))
    rfl hChain rfl rfl rfl rfl fun st' hLen' hM' => ?_
  have hKeep' := extBuf_untouched_slots16 hM' rfl (slots := b24StoreSlots) rfl
  have hF3 : StackSlots16 st' (f3_01_b24Slots f3_0 f3_1) := stackSlots16_of_list hM' rfl
  convert hNext st' hLen' hKeep' hF3 (hM'.get_slot128 (off := 1440) rfl).2 (hM'.get_slot128 (off := 1952) rfl).2 using 2
  dsimp only [scValsCol, scExtCol, keccakLanesVal, kLoop5Lanes, List.map, List.append, ExtVal.eval, bases, basesKeccak]; rfl
private def b29StoreSlots : List Nat :=
  [176, 192, 208, 224, 240, 256, 272, 288, 304, 320, 336, 352, 1280, 1296, 1312, 1328, 1344, 1360, 1712, 1728, 1760, 1776, 1792, 1808, 1904, 2144]
private def f2_22_b29Slots (s2 : KeccakState) : List (Nat × BitVec 128) :=
  [(176, dualLane s2 s2 20), (192, dualLane s2 s2 0),  (208, dualLane s2 s2 10),
   (224, dualLane s2 s2 15), (240, dualLane s2 s2 5),  (256, dualLane s2 s2 1),
   (272, dualLane s2 s2 16), (288, dualLane s2 s2 6),  (304, dualLane s2 s2 11),
   (320, dualLane s2 s2 12), (336, dualLane s2 s2 18), (352, dualLane s2 s2 8),
   (1280, dualLane s2 s2 17), (1296, dualLane s2 s2 13), (1312, dualLane s2 s2 19),
   (1328, dualLane s2 s2 9), (1344, dualLane s2 s2 14), (1360, dualLane s2 s2 4)]
private def f2_22_b29Offs : List Nat := [176, 192, 208, 224, 240, 256, 272, 288, 304, 320, 336, 352, 1280, 1296, 1312, 1328, 1344, 1360]
private theorem b29_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {col : Nat} {f2_2 : KeccakState} {stack : List (BitVec 8)}
    (hAlign : (ab 0).toNat % 16 = 0) (hLen : stack.length = 29968)
    (hSp3 : (stack.drop 1440).take 16 = Val.encodeLE .w128 (.v128 (dualLane f2_2 f2_2 3)))
    (hSp7 : (stack.drop 1952).take 16 = Val.encodeLE .w128 (.v128 (dualLane f2_2 f2_2 7)))
    (hNext : ∀ st', st'.length = 29968 → (∀ qOff qLen, keepDisjointSlots16 b29StoreSlots qOff qLen = true →
        (st'.drop qOff).take qLen = (stack.drop qOff).take qLen) →
      StackSlots16 st' (f2_22_b29Slots f2_2) → (st'.drop 1712).take 16 = Val.encodeLE .w128 (.v128 (dualLane f2_2 f2_2 10)) →
      (st'.drop 1728).take 16 = Val.encodeLE .w128 (.v128 (dualLane f2_2 f2_2 5)) →
      (st'.drop 1760).take 16 = Val.encodeLE .w128 (.v128 (dualLane f2_2 f2_2 1)) →
      (st'.drop 1776).take 16 = Val.encodeLE .w128 (.v128 (dualLane f2_2 f2_2 6)) →
      (st'.drop 1792).take 16 = Val.encodeLE .w128 (.v128 (dualLane f2_2 f2_2 2)) →
      (st'.drop 1808).take 16 = Val.encodeLE .w128 (.v128 (dualLane f2_2 f2_2 7)) →
      (st'.drop 1904).take 16 = Val.encodeLE .w128 (.v128 (dualLane f2_2 f2_2 13)) →
      (st'.drop 2144).take 16 = Val.encodeLE .w128 (.v128 (dualLane f2_2 f2_2 4)) →
      GenKpReach symAddr ab tls Stop rs 30 (.int .w64 0#64 :: scValsCol (ab 0) (symAddr 3) col ++ keccakLanesVal kLoop6Lanes f2_2 f2_2) st') :
    GenKpReach symAddr ab tls Stop rs 29 (scValsCol (ab 0) (symAddr 3) col ++ keccakLanesVal kLoop5Lanes f2_2 f2_2) stack := by
  let bases := basesKeccak (ab 0) (symAddr 3) 0
  let sargs29 := scExtCol col ++ keccakLanesExt kLoop5Lanes f2_2 f2_2
  let eb0 := stackExtBuf (ab 0) stack [(1440, .w128, .val (.v128 (dualLane f2_2 f2_2 3))), (1952, .w128, .val (.v128 (dualLane f2_2 f2_2 7)))]
  have hChain : runExtBrChain ecfgGenKp mlkemV5GenKp_l1 symMapKeccakExt allocaMapGenKpExt 1 29 sargs29 [eb0, rcExtBuf (symAddr 3)] = runExtBrChain ecfgGenKp mlkemV5GenKp_l1 symMapKeccakExt allocaMapGenKpExt 1 29 sargs29 [eb0, rcExtBuf (symAddr 3)] := rfl
  reduce_ext_rhs_let hChain eb29; have hArgs : sargs29.map (ExtVal.eval bases) =
      scValsCol (ab 0) (symAddr 3) col ++ keccakLanesVal kLoop5Lanes f2_2 f2_2 := by
    simp [sargs29, scValsCol, keccakLanesExt, keccakLanesVal, kLoop5Lanes, ExtVal.eval, bases]
  rw [← hArgs]
  refine bufReaches_chain_ext_two (bases := bases) rfl rfl hAlign rfl (stackExtBuf_matches hLen (fun _ _ _ hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact extBuf_slot128_of_slice (by decide) hSp3
      · exact extBuf_slot128_of_slice (by decide) hSp7) (fun _ _ h => by cases h))
    rfl hChain rfl rfl rfl rfl fun st' hLen' hM' => ?_
  have hKeep' := extBuf_untouched_slots16 hM' rfl (slots := b29StoreSlots) rfl
  have hF2 : StackSlots16 st' (f2_22_b29Slots f2_2) := stackSlots16_of_list hM' (by solve_eq_or_self)
  convert hNext st' hLen' hKeep' hF2 (hM'.get_slot128 (off := 1712) (by solve_eq_or_self)).2 (hM'.get_slot128 (off := 1728) (by solve_eq_or_self)).2
    (hM'.get_slot128 (off := 1760) (by solve_eq_or_self)).2 (hM'.get_slot128 (off := 1776) (by solve_eq_or_self)).2
    (hM'.get_slot128 (off := 1792) (by solve_eq_or_self)).2 (hM'.get_slot128 (off := 1808) (by solve_eq_or_self)).2
    (hM'.get_slot128 (off := 1904) (by solve_eq_or_self)).2 (hM'.get_slot128 (off := 2144) (by solve_eq_or_self)).2 using 2
  dsimp only [scValsCol, scExtCol, keccakLanesVal, kLoop6Lanes, List.map, HAppend.hAppend, Append.append, List.append, ExtVal.eval, bases, basesKeccak]
  simp only [BitVec.or_self]

/-! ### Section 6B-2: Initial Squeeze Extraction (`b34..b39 → b41`) and Full Initial Squeeze -/
private def b34_39LowStoreSlots : List Nat :=
  [736, 752, 768, 784, 800, 816, 832, 1232, 1264, 1296, 1328, 1344, 1360,
   1408, 1424, 1440, 1520, 1536, 1552, 1568, 1584, 1744, 1920, 1936, 1952, 2016, 2048, 2064, 2112, 2160, 2224]
private def b34_39Keep (qOff qLen : Nat) : Bool :=
  keepDisjointSlots16 b34_39LowStoreSlots qOff qLen && keepOutside 10032 11544 qOff qLen
private def f1_01_b34Slots (s0 s1 : KeccakState) : List (Nat × BitVec 128) :=
  [(848, dualLane s0 s1 0),  (864, dualLane s0 s1 10), (880, dualLane s0 s1 20),
   (896, dualLane s0 s1 15), (912, dualLane s0 s1 16), (928, dualLane s0 s1 12),
   (944, dualLane s0 s1 13), (960, dualLane s0 s1 5),  (976, dualLane s0 s1 6),
   (992, dualLane s0 s1 11), (1008, dualLane s0 s1 17), (1024, dualLane s0 s1 2),
   (1040, dualLane s0 s1 7), (1056, dualLane s0 s1 18), (1600, dualLane s0 s1 1),
   (1616, dualLane s0 s1 8), (1632, dualLane s0 s1 9),  (1648, dualLane s0 s1 3),
   (1664, dualLane s0 s1 19), (1680, dualLane s0 s1 14), (2208, dualLane s0 s1 4)]
private def f1_01_b34Offs : List Nat :=
  [848, 864, 880, 896, 912, 928, 944, 960, 976, 992, 1008, 1024, 1040, 1056, 1600, 1616, 1632, 1648, 1664, 1680, 2208]
private def f1_22_b34Slots (s2 : KeccakState) : List (Nat × BitVec 128) :=
  [(656, dualLane s2 s2 0),  (672, dualLane s2 s2 20), (688, dualLane s2 s2 15),
   (704, dualLane s2 s2 5),  (720, dualLane s2 s2 10), (736, dualLane s2 s2 16),
   (752, dualLane s2 s2 17), (768, dualLane s2 s2 11), (784, dualLane s2 s2 6),
   (800, dualLane s2 s2 12), (816, dualLane s2 s2 18), (832, dualLane s2 s2 3),
   (1408, dualLane s2 s2 1), (1424, dualLane s2 s2 2), (1520, dualLane s2 s2 7),
   (1536, dualLane s2 s2 19), (1552, dualLane s2 s2 13), (1568, dualLane s2 s2 8),
   (1584, dualLane s2 s2 14), (1936, dualLane s2 s2 9), (2224, dualLane s2 s2 4)]
private def f1_22_b34Offs : List Nat :=
  [656, 672, 688, 704, 720, 736, 752, 768, 784, 800, 816, 832, 1408, 1424, 1520, 1536, 1552, 1568, 1584, 1936, 2224]
private def f2_01_b34Slots (s0 s1 : KeccakState) : List (Nat × BitVec 128) :=
  [(1376, dualLane s0 s1 1), (1392, dualLane s0 s1 2), (1856, dualLane s0 s1 8), (1920, dualLane s0 s1 4)] ++ f2_01_b19Slots s0 s1
private def f2_01_b34Offs : List Nat := [1376, 1392, 1856, 1920] ++ f2_01_b19Offs
private def f2_22_b34Slots (s2 : KeccakState) : List (Nat × BitVec 128) :=
  [(1264, dualLane s2 s2 2), (1440, dualLane s2 s2 3), (1952, dualLane s2 s2 7)] ++ f2_22_b29Slots s2
private def f2_22_b34Offs : List Nat := [1264, 1440, 1952] ++ f2_22_b29Offs
private def f3_01_b34Slots (s0 s1 : KeccakState) : List (Nat × BitVec 128) :=
  [(1696, dualLane s0 s1 5), (1824, dualLane s0 s1 1), (1888, dualLane s0 s1 7),
   (2032, dualLane s0 s1 2), (2176, dualLane s0 s1 3)] ++ f3_01_b24Slots s0 s1
private def f3_01_b34Offs : List Nat := [1696, 1824, 1888, 2032, 2176] ++ f3_01_b24Offs
private def f3_22_b34Slots (s2 : KeccakState) : List (Nat × BitVec 128) :=
  [(1712, dualLane s2 s2 10), (1728, dualLane s2 s2 5), (1760, dualLane s2 s2 1),
   (1776, dualLane s2 s2 6),  (1792, dualLane s2 s2 2), (1808, dualLane s2 s2 7), (1904, dualLane s2 s2 13), (2144, dualLane s2 s2 4)]
private def f3_22_b34Offs : List Nat := [1712, 1728, 1760, 1776, 1792, 1808, 1904, 2144]
private def b34InSlots (f1_0 f1_1 f1_2 f2_0 f2_1 f2_2 f3_0 f3_1 f3_2 : KeccakState) :
    List (Nat × BitVec 128) :=
  f1_01_b34Slots f1_0 f1_1 ++ f1_22_b34Slots f1_2 ++ f2_01_b34Slots f2_0 f2_1 ++
  f2_22_b34Slots f2_2 ++ f3_01_b34Slots f3_0 f3_1 ++ f3_22_b34Slots f3_2
private def b79ExtraSlots (f3_0 f3_1 f3_2 : KeccakState) : List (Nat × BitVec 128) :=
  [(1248, dualLane f3_0 f3_1 21), (1872, dualLane f3_0 f3_1 22), (2128, dualLane f3_0 f3_1 24), (2192, dualLane f3_0 f3_1 23),
   (2176, dualLane f3_0 f3_1 3),  (2112, dualLane f3_2 f3_2 23)]
private def b79ExtraOffs : List Nat := [1248, 1872, 2128, 2192, 2176, 2112]
private def b41ExtArgs (col : Nat) (f3_0 f3_1 f3_2 : KeccakState) (row inOff : Nat) : List ExtVal :=
  [.val (.int .w64 (BitVec.ofNat 64 col + 1#64)), .val (.int .w64 (BitVec.ofNat 64 row)),
   .ptr 0 27899, .ptr 0 28152, .val (.int .w64 544#64), .val (.int .w64 256#64),
   .ptr 0 27888, .ptr 0 30032, .ptr 0 29072, .val (.int .w64 (BitVec.ofNat 64 col)), .ptr 0 17424, .ptr 0 8464, .ptr 1 0,
   .val (.v128 (dualLane f3_2 f3_2 12)), .val (.v128 (dualLane f3_2 f3_2 0)),
   .val (.v128 (dualLane f3_2 f3_2 20)), .val (.v128 (dualLane f3_0 f3_1 12)),
   .val (.v128 (dualLane f3_0 f3_1 8)),  .val (.v128 (dualLane f3_2 f3_2 19)),
   .val (.v128 (dualLane f3_0 f3_1 11)), .val (.v128 (dualLane f3_0 f3_1 1)),
   .val (.v128 (dualLane f3_2 f3_2 15)), .val (.v128 (dualLane f3_0 f3_1 16)),
   .val (.v128 (dualLane f3_0 f3_1 10)), .val (.v128 (dualLane f3_0 f3_1 13)),
   .val (.v128 (dualLane f3_0 f3_1 19)), .val (.v128 (dualLane f3_0 f3_1 18)),
   .val (.v128 (dualLane f3_0 f3_1 9)),  .val (.v128 (dualLane f3_0 f3_1 14)),
   .val (.v128 (dualLane f3_0 f3_1 7)),  .val (.v128 (dualLane f3_0 f3_1 5)), .ptr 0 inOff,
   .val (.v128 (dualLane f3_2 f3_2 1)),  .val (.v128 (dualLane f3_2 f3_2 5)),
   .val (.v128 (dualLane f3_2 f3_2 7)),  .val (.v128 (dualLane f3_0 f3_1 4)), .val (.v128 (dualLane f3_0 f3_1 0))]
private def b41Args (ab0 rcAddr : BitVec 64) (col : Nat) (f3_0 f3_1 f3_2 : KeccakState) (row : Nat) (inPtr : BitVec 64) : List Val :=
  ((b41ExtArgs col f3_0 f3_1 f3_2 row 10043).map (ExtVal.eval (basesKeccak ab0 rcAddr 0))).set 31 (.int .w64 inPtr)
private def b34_35LowStoreSlots : List Nat :=
  [736, 752, 768, 784, 800, 816, 832, 1232, 1264, 1296, 1328, 1344, 1360,
   1408, 1424, 1440, 1520, 1536, 1552, 1568, 1584, 1744, 1936, 1952, 2016, 2048, 2064, 2112, 2160, 2224]
private def b34_35Keep (qOff qLen : Nat) : Bool :=
  keepDisjointSlots16 b34_35LowStoreSlots qOff qLen &&
  keepOutside 11040 11136 qOff qLen && keepOutside 11200 11208 qOff qLen && keepOutside 11368 11376 qOff qLen
private def b35ZipSlots (f1_2 f2_2 : KeccakState) : List (Nat × BitVec 128) :=
  [(736,  Ntt768SimdBase.simdZip1_2d (dualLane f2_2 f2_2 10) (dualLane f2_2 f2_2 11)),
   (752,  Ntt768SimdBase.simdZip1_2d (dualLane f2_2 f2_2 14) (dualLane f2_2 f2_2 15)),
   (768,  Ntt768SimdBase.simdZip1_2d (dualLane f2_2 f2_2 8)  (dualLane f2_2 f2_2 9)),
   (784,  Ntt768SimdBase.simdZip1_2d (dualLane f2_2 f2_2 6)  (dualLane f2_2 f2_2 7)),
   (800,  Ntt768SimdBase.simdZip1_2d (dualLane f1_2 f1_2 16) (dualLane f1_2 f1_2 17)),
   (816,  Ntt768SimdBase.simdZip1_2d (dualLane f1_2 f1_2 18) (dualLane f1_2 f1_2 19)),
   (832,  Ntt768SimdBase.simdZip1_2d (dualLane f1_2 f1_2 14) (dualLane f1_2 f1_2 15)),
   (1264, Ntt768SimdBase.simdZip1_2d (dualLane f2_2 f2_2 2)  (dualLane f2_2 f2_2 3)),
   (1296, Ntt768SimdBase.simdZip1_2d (dualLane f2_2 f2_2 12) (dualLane f2_2 f2_2 13)),
   (1328, Ntt768SimdBase.simdZip1_2d (dualLane f2_2 f2_2 18) (dualLane f2_2 f2_2 19)),
   (1344, Ntt768SimdBase.simdZip1_2d (dualLane f2_2 f2_2 16) (dualLane f2_2 f2_2 17)),
   (1360, Ntt768SimdBase.simdZip1_2d (dualLane f2_2 f2_2 4)  (dualLane f2_2 f2_2 5)),
   (1408, Ntt768SimdBase.simdZip1_2d (dualLane f1_2 f1_2 12) (dualLane f1_2 f1_2 13)),
   (1424, Ntt768SimdBase.simdZip1_2d (dualLane f2_2 f2_2 0)  (dualLane f2_2 f2_2 1))]
private def b35ZipOffs : List Nat := [736, 752, 768, 784, 800, 816, 832, 1264, 1296, 1328, 1344, 1360, 1408, 1424]
private def b35F3_22Slots (f3_2 : KeccakState) : List (Nat × BitVec 128) :=
  [(1232, dualLane f3_2 f3_2 21), (1440, dualLane f3_2 f3_2 20), (1520, dualLane f3_2 f3_2 0),
   (1536, dualLane f3_2 f3_2 15), (1552, dualLane f3_2 f3_2 17), (1568, dualLane f3_2 f3_2 12),
   (1584, dualLane f3_2 f3_2 18), (1744, dualLane f3_2 f3_2 16), (1936, dualLane f3_2 f3_2 11),
   (1952, dualLane f3_2 f3_2 19), (2016, dualLane f3_2 f3_2 22), (2048, dualLane f3_2 f3_2 14),
   (2064, dualLane f3_2 f3_2 9),  (2112, dualLane f3_2 f3_2 23), (2160, dualLane f3_2 f3_2 24), (2224, dualLane f3_2 f3_2 3)]
private def b35F3_22Offs : List Nat := [1232, 1440, 1520, 1536, 1552, 1568, 1584, 1744, 1936, 1952, 2016, 2048, 2064, 2112, 2160, 2224]
private def b36ExtArgs (col : Nat) (f1_0 f1_1 f3_0 f3_1 f3_2 : KeccakState) : List ExtVal :=
  [.val (.int .w64 (BitVec.ofNat 64 col + 1#64)), .val (.int .w64 0#64),
   .ptr 0 27899, .ptr 0 28152, .val (.int .w64 544#64), .val (.int .w64 256#64), .ptr 0 27888, .ptr 0 30032, .val (.v128 (dualLane f1_0 f1_1 1)),
   .ptr 0 29072, .val (.int .w64 (BitVec.ofNat 64 col)), .ptr 0 17424, .ptr 0 8464, .ptr 1 0,
   .val (.v128 (dualLane f1_0 f1_1 6)), .val (.v128 (dualLane f1_0 f1_1 16)), .val (.v128 (dualLane f1_0 f1_1 12)),
   .val (.v128 (dualLane f3_0 f3_1 12)), .val (.v128 (dualLane f3_0 f3_1 14)), .val (.v128 (dualLane f3_2 f3_2 8)),
   .val (.v128 (dualLane f3_0 f3_1 8)), .val (.v128 (dualLane f3_2 f3_2 15)), .val (.v128 (dualLane f3_0 f3_1 11)),
   .val (.v128 (dualLane f3_0 f3_1 1)), .val (.v128 (dualLane f1_0 f1_1 1)), .val (.v128 (dualLane f3_0 f3_1 3)),
   .val (.v128 (dualLane f1_0 f1_1 10)), .val (.v128 (dualLane f3_0 f3_1 19)), .val (.v128 (dualLane f3_0 f3_1 16)),
   .val (.v128 (dualLane f3_0 f3_1 10)), .val (.v128 (dualLane f3_0 f3_1 13)), .val (.v128 (dualLane f1_0 f1_1 9)),
   .val (.v128 (dualLane f3_0 f3_1 18)), .val (.v128 (dualLane f3_0 f3_1 9)), .val (.v128 (dualLane f1_0 f1_1 13)),
   .val (.v128 (dualLane f3_0 f3_1 7)), .val (.v128 (dualLane f3_0 f3_1 5)), .ptr 0 10032,
   .val (.v128 (Ntt768SimdBase.simdZip1_2d (dualLane f1_0 f1_1 2) (dualLane f1_0 f1_1 3))),
   .val (.v128 (Ntt768SimdBase.simdZip1_2d (dualLane f1_0 f1_1 4) (dualLane f1_0 f1_1 5))),
   .val (.v128 (dualLane f1_0 f1_1 7)), .val (.v128 (dualLane f3_0 f3_1 15)), .val (.v128 (dualLane f1_0 f1_1 18)),
   .val (.v128 (dualLane f1_0 f1_1 15)), .val (.v128 (dualLane f1_0 f1_1 0)), .val (.v128 (dualLane f3_0 f3_1 0))]
private def b36Args (ab0 rcAddr : BitVec 64) (col : Nat)
    (f1_0 f1_1 f3_0 f3_1 f3_2 : KeccakState) : List Val :=
  (b36ExtArgs col f1_0 f1_1 f3_0 f3_1 f3_2).map (ExtVal.eval (basesKeccak ab0 rcAddr 0))
private def b38ExtArgs (col : Nat) (f1_0 f1_1 f2_0 f2_1 f3_0 f3_1 f3_2 : KeccakState) : List ExtVal :=
  [.val (.int .w64 (BitVec.ofNat 64 col + 1#64)), .val (.int .w64 0#64),
   .ptr 0 27899, .ptr 0 28152, .val (.int .w64 544#64), .val (.int .w64 256#64), .ptr 0 27888, .ptr 0 30032, .val (.v128 (dualLane f1_0 f1_1 20)),
   .ptr 0 29072, .val (.int .w64 (BitVec.ofNat 64 col)), .ptr 0 17424, .ptr 0 8464, .ptr 1 0,
   .val (.v128 (dualLane f2_0 f2_1 20)), .val (.v128 (dualLane f2_0 f2_1 6)), .val (.v128 (dualLane f3_2 f3_2 20)),
   .val (.v128 (dualLane f3_0 f3_1 12)), .val (.v128 (dualLane f3_0 f3_1 14)), .val (.v128 (dualLane f3_2 f3_2 8)),
   .val (.v128 (dualLane f3_0 f3_1 8)), .val (.v128 (dualLane f3_2 f3_2 15)), .val (.v128 (dualLane f3_0 f3_1 11)),
   .val (.v128 (dualLane f3_0 f3_1 1)), .val (.v128 (dualLane f3_2 f3_2 12)), .val (.v128 (dualLane f3_0 f3_1 3)),
   .val (.v128 (dualLane f3_2 f3_2 0)), .val (.v128 (dualLane f3_0 f3_1 19)), .val (.v128 (dualLane f3_0 f3_1 16)),
   .val (.v128 (dualLane f3_0 f3_1 10)), .val (.v128 (dualLane f3_0 f3_1 13)), .val (.v128 (dualLane f3_0 f3_1 19)),
   .val (.v128 (dualLane f3_0 f3_1 18)), .val (.v128 (dualLane f3_0 f3_1 9)), .val (.v128 (dualLane f3_0 f3_1 14)),
   .val (.v128 (dualLane f3_0 f3_1 7)), .val (.v128 (dualLane f3_0 f3_1 5)), .ptr 0 10296, .val (.v128 (dualLane f2_0 f2_1 2)),
   .val (.v128 (Ntt768SimdBase.simdZip2_2d (dualLane f2_0 f2_1 0) (dualLane f2_0 f2_1 1))),
   .val (.v128 (dualLane f2_0 f2_1 3)), .val (.v128 (dualLane f3_0 f3_1 15)), .val (.v128 (dualLane f3_0 f3_1 4)),
   .val (.v128 (dualLane f3_0 f3_1 20)), .val (.v128 (dualLane f2_0 f2_1 4)), .val (.v128 (dualLane f3_0 f3_1 0))]
private def b38Args (ab0 rcAddr : BitVec 64) (col : Nat)
    (f1_0 f1_1 f2_0 f2_1 f3_0 f3_1 f3_2 : KeccakState) : List Val :=
  (b38ExtArgs col f1_0 f1_1 f2_0 f2_1 f3_0 f3_1 f3_2).map (ExtVal.eval (basesKeccak ab0 rcAddr 0))
private def b34_35InSlots (f1_0 f1_1 f1_2 f2_2 f3_0 f3_1 : KeccakState) : List (Nat × BitVec 128) :=
  f1_01_b34Slots f1_0 f1_1 ++ f1_22_b34Slots f1_2 ++ f2_22_b34Slots f2_2 ++ f3_01_b34Slots f3_0 f3_1
private def b34_35InOffs : List Nat := f1_01_b34Offs ++ f1_22_b34Offs ++ f2_22_b34Offs ++ f3_01_b34Offs
private def b34HiSlots (f1_2 : KeccakState) : List (Nat × BitVec 128) :=
  [(11040, Ntt768SimdBase.simdZip1_2d (dualLane f1_2 f1_2 0)  (dualLane f1_2 f1_2 1)),
   (11056, Ntt768SimdBase.simdZip1_2d (dualLane f1_2 f1_2 2)  (dualLane f1_2 f1_2 3)),
   (11072, Ntt768SimdBase.simdZip1_2d (dualLane f1_2 f1_2 4)  (dualLane f1_2 f1_2 5)),
   (11088, Ntt768SimdBase.simdZip1_2d (dualLane f1_2 f1_2 6)  (dualLane f1_2 f1_2 7)),
   (11104, Ntt768SimdBase.simdZip1_2d (dualLane f1_2 f1_2 8)  (dualLane f1_2 f1_2 9)),
   (11120, Ntt768SimdBase.simdZip1_2d (dualLane f1_2 f1_2 10) (dualLane f1_2 f1_2 11))]
private theorem b34_b35_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {col : Nat} {f1_0 f1_1 f1_2 f2_2 f3_0 f3_1 f3_2 : KeccakState}
    {stack : List (BitVec 8)} (hAlign : (ab 0).toNat % 16 = 0) (hLen : stack.length = 29968)
    (hIn : StackSlots16 stack (b34_35InSlots f1_0 f1_1 f1_2 f2_2 f3_0 f3_1))
    (hNext : ∀ st1, st1.length = 29968 → (∀ qOff qLen, b34_35Keep qOff qLen = true → (st1.drop qOff).take qLen = (stack.drop qOff).take qLen) →
      StackSlots16 st1 (b35ZipSlots f1_2 f2_2) → StackSlots16 st1 (b35F3_22Slots f3_2) → StackSlots16 st1 (b34HiSlots f1_2) →
      (st1.drop 11200).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.setWidth 64 (dualLane f1_2 f1_2 20))) →
      (st1.drop 11368).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.setWidth 64 (dualLane f2_2 f2_2 20))) →
      GenKpReach symAddr ab tls Stop rs 36 (b36Args (ab 0) (symAddr 3) col f1_0 f1_1 f3_0 f3_1 f3_2) st1) :
    GenKpReach symAddr ab tls Stop rs 34 (scValsCol (ab 0) (symAddr 3) col ++ keccakLanesVal kLoop6Lanes f3_2 f3_2) stack := by
  let bases := basesKeccak (ab 0) (symAddr 3) 0
  let sargs34 := scExtCol col ++ keccakLanesExt kLoop6Lanes f3_2 f3_2
  let eb0 := stackExtBuf (ab 0) stack (slots16ToExt (b34_35InSlots f1_0 f1_1 f1_2 f2_2 f3_0 f3_1) ++ [])
  have hChain : runExtBrChain ecfgGenKp mlkemV5GenKp_l1 symMapKeccakExt allocaMapGenKpExt 2 34 sargs34 [eb0, rcExtBuf (symAddr 3)] = runExtBrChain ecfgGenKp mlkemV5GenKp_l1 symMapKeccakExt allocaMapGenKpExt 2 34 sargs34 [eb0, rcExtBuf (symAddr 3)] := rfl
  reduce_ext_rhs_let hChain eb34; have hArgs : sargs34.map (ExtVal.eval bases) =
      scValsCol (ab 0) (symAddr 3) col ++ keccakLanesVal kLoop6Lanes f3_2 f3_2 := by
    simp [sargs34, scValsCol, keccakLanesExt, keccakLanesVal, kLoop6Lanes, ExtVal.eval, bases]
  rw [← hArgs]
  refine bufReaches_chain_ext_two (bases := bases) rfl rfl hAlign rfl
    (stackExtBuf_matches_slots16 hLen (offs16_le_of_all (offs := b34_35InOffs) rfl (by decide)) hIn (fun _ _ _ h => by cases h))
    rfl hChain rfl rfl rfl rfl fun st1 hLen1 hM1 => ?_
  have hKeep1 : ∀ qOff qLen, b34_35Keep qOff qLen = true → (st1.drop qOff).take qLen = (stack.drop qOff).take qLen :=
    fun qOff qLen hQ => extBuf_untouched_slots_ranges hM1 rfl (slots := b34_35LowStoreSlots)
      (ranges := [(11040, 11136), (11200, 11208), (11368, 11376)]) rfl qOff qLen
      (by simpa only [b34_35Keep, List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc] using hQ)
  have hZip : StackSlots16 st1 (b35ZipSlots f1_2 f2_2) := stackSlots16_of_list hM1 rfl
  have hF322 : StackSlots16 st1 (b35F3_22Slots f3_2) := stackSlots16_of_list hM1 rfl
  have hHi : StackSlots16 st1 (b34HiSlots f1_2) := stackSlots16_of_list hM1 rfl
  convert hNext st1 hLen1 hKeep1 hZip hF322 hHi (hM1.get_slot64 (off := 11200) rfl).2 (hM1.get_slot64 (off := 11368) rfl).2 using 2
  dsimp only [b36Args, b36ExtArgs, List.map, List.append, ExtVal.eval, bases, basesKeccak]
  simp only [evalCorePureOp, evalBinOp, Val.asInt, argAt, List.getD_cons_zero, List.getD_cons_succ, ↓reduceDIte]
private def b36_37Keep (qOff qLen : Nat) : Bool :=
  keepDisjointSlots16 [1920] qOff qLen && keepOutside 10032 10192 qOff qLen &&
  keepOutside 10200 10696 qOff qLen && keepOutside 11536 11544 qOff qLen
private def b36_37InSlots (f1_0 f1_1 f2_0 f2_1 f3_0 f3_1 f3_2 : KeccakState) : List (Nat × BitVec 128) :=
  [(1440, dualLane f3_2 f3_2 20), (1520, dualLane f3_2 f3_2 0), (1568, dualLane f3_2 f3_2 12)] ++
  f1_01_b34Slots f1_0 f1_1 ++ f2_01_b34Slots f2_0 f2_1 ++ f3_01_b34Slots f3_0 f3_1
private def b36_37InOffs : List Nat := [1440, 1520, 1568] ++ f1_01_b34Offs ++ f2_01_b34Offs ++ f3_01_b34Offs
private def f1_0_hiSlots (f1_0 f1_1 : KeccakState) : List (Nat × BitVec 128) :=
  [(10032, Ntt768SimdBase.simdZip1_2d (dualLane f1_0 f1_1 0)  (dualLane f1_0 f1_1 1)),
   (10048, Ntt768SimdBase.simdZip1_2d (dualLane f1_0 f1_1 2)  (dualLane f1_0 f1_1 3)),
   (10064, Ntt768SimdBase.simdZip1_2d (dualLane f1_0 f1_1 4)  (dualLane f1_0 f1_1 5)),
   (10080, Ntt768SimdBase.simdZip1_2d (dualLane f1_0 f1_1 6)  (dualLane f1_0 f1_1 7)),
   (10096, Ntt768SimdBase.simdZip1_2d (dualLane f1_0 f1_1 8)  (dualLane f1_0 f1_1 9)),
   (10112, Ntt768SimdBase.simdZip1_2d (dualLane f1_0 f1_1 10) (dualLane f1_0 f1_1 11)),
   (10128, Ntt768SimdBase.simdZip1_2d (dualLane f1_0 f1_1 12) (dualLane f1_0 f1_1 13)),
   (10144, Ntt768SimdBase.simdZip1_2d (dualLane f1_0 f1_1 14) (dualLane f1_0 f1_1 15)),
   (10160, Ntt768SimdBase.simdZip1_2d (dualLane f1_0 f1_1 16) (dualLane f1_0 f1_1 17)),
   (10176, Ntt768SimdBase.simdZip1_2d (dualLane f1_0 f1_1 18) (dualLane f1_0 f1_1 19))]
private theorem b36_b37_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {col : Nat} {f1_0 f1_1 f2_0 f2_1 f3_0 f3_1 f3_2 : KeccakState}
    {stack : List (BitVec 8)} (hAlign : (ab 0).toNat % 16 = 0) (hLen : stack.length = 29968)
    (hPtr160 : (stack.drop 160).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10296#64)))
    (hIn : StackSlots16 stack (b36_37InSlots f1_0 f1_1 f2_0 f2_1 f3_0 f3_1 f3_2))
    (hNext : ∀ st2, st2.length = 29968 → (∀ qOff qLen, b36_37Keep qOff qLen = true → (st2.drop qOff).take qLen = (stack.drop qOff).take qLen) →
      (st2.drop 1920).take 16 = Val.encodeLE .w128 (.v128 (dualLane f3_2 f3_2 8)) → StackSlots16 st2 (f1_0_hiSlots f1_0 f1_1) →
      (st2.drop 10200).take 168 = keccakExtractRate 21 f2_0 → (st2.drop 10368).take 168 = keccakExtractRate 21 f3_0 →
      (∀ k < 20, (st2.drop (10536 + 8 * k)).take 8 = Val.encodeLE .w64 (.int .w64 (f1_1.getD k 0#64))) →
      (st2.drop 11536).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.setWidth 64 (dualLane f3_2 f3_2 20))) →
      GenKpReach symAddr ab tls Stop rs 38 (b38Args (ab 0) (symAddr 3) col f1_0 f1_1 f2_0 f2_1 f3_0 f3_1 f3_2) st2) :
    GenKpReach symAddr ab tls Stop rs 36 (b36Args (ab 0) (symAddr 3) col f1_0 f1_1 f3_0 f3_1 f3_2) stack := by
  let bases := basesKeccak (ab 0) (symAddr 3) 0
  let sargs36 := b36ExtArgs col f1_0 f1_1 f3_0 f3_1 f3_2
  let eb0 := stackExtBuf (ab 0) stack (slots16ToExt (b36_37InSlots f1_0 f1_1 f2_0 f2_1 f3_0 f3_1 f3_2) ++ [(160, .w64, .ptr 0 10296)])
  have hChain : runExtBrChain ecfgGenKp mlkemV5GenKp_l1 symMapKeccakExt allocaMapGenKpExt 2 36 sargs36 [eb0, rcExtBuf (symAddr 3)] = runExtBrChain ecfgGenKp mlkemV5GenKp_l1 symMapKeccakExt allocaMapGenKpExt 2 36 sargs36 [eb0, rcExtBuf (symAddr 3)] := rfl
  reduce_ext_rhs_let hChain eb36
  refine bufReaches_chain_ext_two (bases := bases) rfl rfl hAlign rfl
    (stackExtBuf_matches_slots16 hLen (offs16_le_of_all (offs := b36_37InOffs) rfl (by decide)) hIn fun _ _ _ hm => by
      simp only [List.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
      exact extBuf_slotPtr_of_slice (by decide) (by simpa [val_encodeLE_w64_eq, bases, basesKeccak] using hPtr160))
    rfl hChain rfl rfl rfl rfl fun st2 hLen2 hM2 => ?_
  have hKeep2 : ∀ qOff qLen, b36_37Keep qOff qLen = true → (st2.drop qOff).take qLen = (stack.drop qOff).take qLen :=
    fun qOff qLen hQ => extBuf_untouched_slots_ranges hM2 rfl (slots := [1920])
      (ranges := [(10032, 10192), (10200, 10696), (11536, 11544)]) rfl qOff qLen
      (by simpa only [b36_37Keep, List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc] using hQ)
  have hF10Hi : StackSlots16 st2 (f1_0_hiSlots f1_0 f1_1) := stackSlots16_of_list hM2 rfl
  have hSq20 : (st2.drop 10200).take 168 = keccakExtractRate 21 f2_0 :=
    extract168_of_ext_list false (s1 := f2_1) (by omega) hM2 rfl
      (by simpa [setWidth_64_dualLane] using (hM2.get_slot64 (off := 10360) rfl).2)
  have hSq30 : (st2.drop 10368).take 168 = keccakExtractRate 21 f3_0 :=
    extract168_of_ext_list false (s1 := f3_1) (by omega) hM2 rfl
      (by simpa [setWidth_64_dualLane] using (hM2.get_slot64 (off := 10528) rfl).2)
  have hF11Pre : ∀ k < 20, (st2.drop (10536 + 8 * k)).take 8 = Val.encodeLE .w64 (.int .w64 (f1_1.getD k 0#64)) :=
    extract160_of_ext_list true (s0 := f1_0) hM2 rfl
  convert hNext st2 hLen2 hKeep2 (hM2.get_slot128 (off := 1920) rfl).2 hF10Hi hSq20 hSq30 hF11Pre (hM2.get_slot64 (off := 11536) rfl).2 using 2
  dsimp only [b38Args, b38ExtArgs, List.map, List.append, ExtVal.eval, bases, basesKeccak]
  simp only [BitVec.or_self]
private def b38_39Keep (qOff qLen : Nat) : Bool :=
  keepOutside 10192 10200 qOff qLen && keepOutside 10696 11040 qOff qLen &&
  keepOutside 11136 11200 qOff qLen && keepOutside 11208 11368 qOff qLen &&
  keepOutside 11376 11536 qOff qLen
private def b38_39InSlots (f1_2 f2_0 f2_1 f2_2 f3_0 f3_1 f3_2 : KeccakState) : List (Nat × BitVec 128) :=
  [(480, dualLane f2_0 f2_1 10), (496, dualLane f2_0 f2_1 5),  (512, dualLane f2_0 f2_1 15),
   (544, dualLane f2_0 f2_1 16), (560, dualLane f2_0 f2_1 11), (576, dualLane f2_0 f2_1 17),
   (592, dualLane f2_0 f2_1 12), (608, dualLane f2_0 f2_1 7),  (640, dualLane f2_0 f2_1 18),
   (1200, dualLane f3_0 f3_1 17), (1216, dualLane f3_0 f3_1 6),
   (1456, dualLane f2_0 f2_1 13), (1472, dualLane f2_0 f2_1 19), (1488, dualLane f2_0 f2_1 9),
   (1504, dualLane f2_0 f2_1 14), (1856, dualLane f2_0 f2_1 8), (2032, dualLane f3_0 f3_1 2)] ++
  b35ZipSlots f1_2 f2_2 ++ b35F3_22Slots f3_2 ++ f3_22_b34Slots f3_2
private def b38_39InOffs : List Nat :=
  [480, 496, 512, 544, 560, 576, 592, 608, 640, 1200, 1216, 1456, 1472, 1488, 1504, 1856, 2032] ++
  b35ZipOffs ++ b35F3_22Offs ++ f3_22_b34Offs
private def f1_2_tailHiSlots (f1_2 : KeccakState) : List (Nat × BitVec 128) :=
  [(11136, Ntt768SimdBase.simdZip1_2d (dualLane f1_2 f1_2 12) (dualLane f1_2 f1_2 13)),
   (11152, Ntt768SimdBase.simdZip1_2d (dualLane f1_2 f1_2 14) (dualLane f1_2 f1_2 15)),
   (11168, Ntt768SimdBase.simdZip1_2d (dualLane f1_2 f1_2 16) (dualLane f1_2 f1_2 17)),
   (11184, Ntt768SimdBase.simdZip1_2d (dualLane f1_2 f1_2 18) (dualLane f1_2 f1_2 19))]
private def f3_2_hiSlots (f3_2 : KeccakState) : List (Nat × BitVec 128) :=
  [(11376, Ntt768SimdBase.simdZip1_2d (dualLane f3_2 f3_2 0)  (dualLane f3_2 f3_2 1)),
   (11392, Ntt768SimdBase.simdZip1_2d (dualLane f3_2 f3_2 2)  (dualLane f3_2 f3_2 3)),
   (11408, Ntt768SimdBase.simdZip1_2d (dualLane f3_2 f3_2 4)  (dualLane f3_2 f3_2 5)),
   (11424, Ntt768SimdBase.simdZip1_2d (dualLane f3_2 f3_2 6)  (dualLane f3_2 f3_2 7)),
   (11440, Ntt768SimdBase.simdZip1_2d (dualLane f3_2 f3_2 8)  (dualLane f3_2 f3_2 9)),
   (11456, Ntt768SimdBase.simdZip1_2d (dualLane f3_2 f3_2 10) (dualLane f3_2 f3_2 11)),
   (11472, Ntt768SimdBase.simdZip1_2d (dualLane f3_2 f3_2 12) (dualLane f3_2 f3_2 13)),
   (11488, Ntt768SimdBase.simdZip1_2d (dualLane f3_2 f3_2 14) (dualLane f3_2 f3_2 15)),
   (11504, Ntt768SimdBase.simdZip1_2d (dualLane f3_2 f3_2 16) (dualLane f3_2 f3_2 17)),
   (11520, Ntt768SimdBase.simdZip1_2d (dualLane f3_2 f3_2 18) (dualLane f3_2 f3_2 19))]
private theorem b38_b39_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {col : Nat} {f1_0 f1_1 f2_0 f2_1 f2_2 f3_0 f3_1 f3_2 : KeccakState}
    {f1_2 : KeccakState} {stack : List (BitVec 8)} (hAlign : (ab 0).toNat % 16 = 0) (hLen : stack.length = 29968)
    (hPtr144 : (stack.drop 144).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10043#64)))
    (hIn : StackSlots16 stack (b38_39InSlots f1_2 f2_0 f2_1 f2_2 f3_0 f3_1 f3_2))
    (hNext : ∀ st3, st3.length = 29968 → (∀ qOff qLen, b38_39Keep qOff qLen = true → (st3.drop qOff).take qLen = (stack.drop qOff).take qLen) →
      (st3.drop 10192).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.setWidth 64 (dualLane f1_0 f1_1 20))) →
      (st3.drop 10696).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.setWidth 64 (BitVec.zeroExtend 128 (lane64 (dualLane f1_0 f1_1 20) 1)))) →
      (st3.drop 10704).take 168 = keccakExtractRate 21 f2_1 → (st3.drop 10872).take 168 = keccakExtractRate 21 f3_1 →
      StackSlots16 st3 (f1_2_tailHiSlots f1_2) →
      (∀ k < 20, (st3.drop (11208 + 8 * k)).take 8 = Val.encodeLE .w64 (.int .w64 (f2_2.getD k 0#64))) → StackSlots16 st3 (f3_2_hiSlots f3_2) →
      GenKpReach symAddr ab tls Stop rs 41 (b41Args (ab 0) (symAddr 3) col f3_0 f3_1 f3_2 0 (ab 0 + 10043#64)) st3) :
    GenKpReach symAddr ab tls Stop rs 38 (b38Args (ab 0) (symAddr 3) col f1_0 f1_1 f2_0 f2_1 f3_0 f3_1 f3_2) stack := by
  let bases := basesKeccak (ab 0) (symAddr 3) 0
  let sargs38 := b38ExtArgs col f1_0 f1_1 f2_0 f2_1 f3_0 f3_1 f3_2
  let eb0 := stackExtBuf (ab 0) stack (slots16ToExt (b38_39InSlots f1_2 f2_0 f2_1 f2_2 f3_0 f3_1 f3_2) ++ [(144, .w64, .ptr 0 10043)])
  have hChain : runExtBrChain ecfgGenKp mlkemV5GenKp_l1 symMapKeccakExt allocaMapGenKpExt 2 38 sargs38 [eb0, rcExtBuf (symAddr 3)] = runExtBrChain ecfgGenKp mlkemV5GenKp_l1 symMapKeccakExt allocaMapGenKpExt 2 38 sargs38 [eb0, rcExtBuf (symAddr 3)] := rfl
  reduce_ext_rhs_let hChain eb38
  refine bufReaches_chain_ext_two (bases := bases) rfl rfl hAlign rfl
    (stackExtBuf_matches_slots16 hLen (offs16_le_of_all (offs := b38_39InOffs) rfl (by decide)) hIn fun _ _ _ hm => by
      simp only [List.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
      exact extBuf_slotPtr_of_slice (by decide) (by simpa [val_encodeLE_w64_eq, bases, basesKeccak] using hPtr144))
    rfl hChain rfl rfl rfl rfl fun st3 hLen3 hM3 => ?_
  have hKeep3 : ∀ qOff qLen, b38_39Keep qOff qLen = true → (st3.drop qOff).take qLen = (stack.drop qOff).take qLen :=
    fun qOff qLen hQ => extBuf_untouched_slots_ranges hM3 rfl (slots := [])
      (ranges := [(10192, 10200), (10696, 11040), (11136, 11200), (11208, 11368), (11376, 11536)]) rfl qOff qLen
      (by simp only [b38_39Keep, keepDisjointSlots16, List.all_nil, Bool.true_and, List.all_cons, Bool.and_true, Bool.and_assoc] at hQ ⊢; exact hQ)
  have hSq21 : (st3.drop 10704).take 168 = keccakExtractRate 21 f2_1 :=
    extract168_of_ext_list true (s0 := f2_0) (by omega) hM3 rfl
      (by simpa [setWidth_64_zeroExtend_lane64_1] using (hM3.get_slot64 (off := 10864) rfl).2)
  have hSq31 : (st3.drop 10872).take 168 = keccakExtractRate 21 f3_1 :=
    extract168_of_ext_list true (s0 := f3_0) (by omega) hM3 rfl
      (by simpa [setWidth_64_zeroExtend_lane64_1] using (hM3.get_slot64 (off := 11032) rfl).2)
  have hF12Tail : StackSlots16 st3 (f1_2_tailHiSlots f1_2) := stackSlots16_of_list hM3 rfl
  have hF22Pre : ∀ k < 20, (st3.drop (11208 + 8 * k)).take 8 = Val.encodeLE .w64 (.int .w64 (f2_2.getD k 0#64)) :=
    extract160_of_ext_list false (s1 := f2_2) hM3 rfl
  have hF32Hi : StackSlots16 st3 (f3_2_hiSlots f3_2) := stackSlots16_of_list hM3 rfl
  convert hNext st3 hLen3 hKeep3 (hM3.get_slot64 (off := 10192) rfl).2 (hM3.get_slot64 (off := 10696) rfl).2
    hSq21 hSq31 hF12Tail hF22Pre hF32Hi using 2
  dsimp only [b41Args, b41ExtArgs, List.map, HAppend.hAppend, Append.append, List.append, List.set, ExtVal.eval, bases, basesKeccak]
  simp only [BitVec.or_self]
private abbrev InitSqueezePost (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (Stop : StepOutcome → BufMem → Prop) (rs : RegEnv)
    (col : Nat) (keepPred : Nat → Nat → Bool) (stack : List (BitVec 8))
    (f1_0 f2_0 f3_0 f1_1 f2_1 f3_1 f1_2 f2_2 f3_2 : KeccakState) : Prop :=
  ∀ st', st'.length = 29968 → (∀ qOff qLen, keepPred qOff qLen = true → (st'.drop qOff).take qLen = (stack.drop qOff).take qLen) →
    (st'.drop 10032).take 168 = keccakExtractRate 21 f1_0 → (st'.drop 10200).take 168 = keccakExtractRate 21 f2_0 →
    (st'.drop 10368).take 168 = keccakExtractRate 21 f3_0 → (st'.drop 10536).take 168 = keccakExtractRate 21 f1_1 →
    (st'.drop 10704).take 168 = keccakExtractRate 21 f2_1 → (st'.drop 10872).take 168 = keccakExtractRate 21 f3_1 →
    (st'.drop 11040).take 168 = keccakExtractRate 21 f1_2 → (st'.drop 11208).take 168 = keccakExtractRate 21 f2_2 →
    (st'.drop 11376).take 168 = keccakExtractRate 21 f3_2 →
    StackSlots16 st' (refillInS01Slots f3_0 f3_1) → StackSlots16 st' (refillInS22Slots f3_2) → StackSlots16 st' (b79ExtraSlots f3_0 f3_1 f3_2) →
    GenKpReach symAddr ab tls Stop rs 41 (b41Args (ab 0) (symAddr 3) col f3_0 f3_1 f3_2 0 (ab 0 + 10043#64)) st'
private theorem b34_b39_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {col : Nat} {f1_0 f1_1 f1_2 f2_0 f2_1 f2_2 f3_0 f3_1 f3_2 : KeccakState}
    {stack : List (BitVec 8)} (hAlign : (ab 0).toNat % 16 = 0) (hLen : stack.length = 29968)
    (hPtr144 : (stack.drop 144).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10043#64)))
    (hPtr160 : (stack.drop 160).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10296#64)))
    (hIn : StackSlots16 stack (b34InSlots f1_0 f1_1 f1_2 f2_0 f2_1 f2_2 f3_0 f3_1 f3_2))
    (hNext : InitSqueezePost symAddr ab tls Stop rs col b34_39Keep stack f1_0 f2_0 f3_0 f1_1 f2_1 f3_1 f1_2 f2_2 f3_2) :
    GenKpReach symAddr ab tls Stop rs 34 (scValsCol (ab 0) (symAddr 3) col ++ keccakLanesVal kLoop6Lanes f3_2 f3_2) stack := by
  have hF101 : StackSlots16 stack (f1_01_b34Slots f1_0 f1_1) := stackSlots16_mono (fun _ h => by simp only [b34InSlots, List.mem_append]; tauto) hIn
  have hF122 : StackSlots16 stack (f1_22_b34Slots f1_2) := stackSlots16_mono (fun _ h => by simp only [b34InSlots, List.mem_append]; tauto) hIn
  have hF201 : StackSlots16 stack (f2_01_b34Slots f2_0 f2_1) := stackSlots16_mono (fun _ h => by simp only [b34InSlots, List.mem_append]; tauto) hIn
  have hF222 : StackSlots16 stack (f2_22_b34Slots f2_2) := stackSlots16_mono (fun _ h => by simp only [b34InSlots, List.mem_append]; tauto) hIn
  have hF301 : StackSlots16 stack (f3_01_b34Slots f3_0 f3_1) := stackSlots16_mono (fun _ h => by simp only [b34InSlots, List.mem_append]; tauto) hIn
  have hF322 : StackSlots16 stack (f3_22_b34Slots f3_2) := stackSlots16_mono (fun _ h => by simp only [b34InSlots, List.mem_append]; tauto) hIn
  have hIn1 : StackSlots16 stack (b34_35InSlots f1_0 f1_1 f1_2 f2_2 f3_0 f3_1) :=
    stackSlots16_append (stackSlots16_append (stackSlots16_append hF101 hF122) hF222) hF301
  refine b34_b35_ok hAlign hLen hIn1 ?_
  intro st1 hLen1 hKeep1 hZip1 hF322_1 hHi1 h11200_1 h11368_1
  have hPtr160_1 : (st1.drop 160).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10296#64)) := by rw [hKeep1 160 8 (by decide)]; exact hPtr160
  have hF101_1 := stackSlots16_preserve f1_01_b34Offs hKeep1 rfl (by decide) hF101
  have hF201_1 := stackSlots16_preserve f2_01_b34Offs hKeep1 rfl (by decide) hF201
  have hF301_1 := stackSlots16_preserve f3_01_b34Offs hKeep1 rfl (by decide) hF301
  have hF322_b34_1 := stackSlots16_preserve f3_22_b34Offs hKeep1 rfl (by decide) hF322
  have hIn2 : StackSlots16 st1 (b36_37InSlots f1_0 f1_1 f2_0 f2_1 f3_0 f3_1 f3_2) := by
    refine stackSlots16_append (stackSlots16_append (stackSlots16_append ?_ hF101_1) hF201_1) hF301_1
    slots16_subset hF322_1
  refine b36_b37_ok hAlign hLen1 hPtr160_1 hIn2 ?_
  intro st2 hLen2 hKeep2 h1920_2 hF10Hi_2 hSq20_2 hSq30_2 hF11Pre_2 h11536_2
  have hPtr144_2 : (st2.drop 144).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10043#64)) := by
    rw [hKeep2 144 8 (by decide), hKeep1 144 8 (by decide)]; exact hPtr144
  have hZip2 := stackSlots16_preserve b35ZipOffs hKeep2 rfl (by decide) hZip1
  have hF322_2 := stackSlots16_preserve b35F3_22Offs hKeep2 rfl (by decide) hF322_1
  have hF322_b34_2 := stackSlots16_preserve f3_22_b34Offs hKeep2 rfl (by decide) hF322_b34_1
  have hF301_2 := stackSlots16_preserve f3_01_b34Offs hKeep2 rfl (by decide) hF301_1
  have hF201_sub1 : StackSlots16 st1 ((1856, dualLane f2_0 f2_1 8) :: f2_01_b19Slots f2_0 f2_1) := by
    slots16_subset hF201_1
  have hF201_2 := stackSlots16_preserve (1856 :: f2_01_b19Offs) hKeep2 rfl (by decide) hF201_sub1
  have hIn3 : StackSlots16 st2 (b38_39InSlots f1_2 f2_0 f2_1 f2_2 f3_0 f3_1 f3_2) := by
    refine stackSlots16_append (stackSlots16_append (stackSlots16_append ?_ hZip2) hF322_2) hF322_b34_2
    slots16_subset (stackSlots16_append hF201_2 hF301_2)
  refine b38_b39_ok hAlign hLen2 hPtr144_2 hIn3 ?_
  intro st3 hLen3 hKeep3 h10192_3 h10696_3 hSq21_3 hSq31_3 hF12Tail_3 hF22Pre_3 hF32Hi_3; have hKeepAll : ∀ qOff qLen, b34_39Keep qOff qLen = true →
      (st3.drop qOff).take qLen = (stack.drop qOff).take qLen := by
    intro qOff qLen hQ
    have hQ' : keepDisjointSlots16 b34_39LowStoreSlots qOff qLen = true ∧ keepOutside 10032 11544 qOff qLen = true :=
      Bool.and_eq_true _ _ |>.mp hQ
    have hK1 : b34_35Keep qOff qLen = true := by
      simp only [b34_35Keep, Bool.and_eq_true]
      exact ⟨⟨⟨keepDisjointSlots16_of_subset (by decide) hQ'.1,
        keepOutside_mono hQ'.2 (by decide)⟩, keepOutside_mono hQ'.2 (by decide)⟩, keepOutside_mono hQ'.2 (by decide)⟩
    have hK2 : b36_37Keep qOff qLen = true := by
      simp only [b36_37Keep, Bool.and_eq_true]
      exact ⟨⟨⟨keepDisjointSlots16_of_subset (by decide) hQ'.1,
        keepOutside_mono hQ'.2 (by decide)⟩, keepOutside_mono hQ'.2 (by decide)⟩, keepOutside_mono hQ'.2 (by decide)⟩
    have hK3 : b38_39Keep qOff qLen = true := by
      simp only [b38_39Keep, Bool.and_eq_true]
      exact ⟨⟨⟨⟨keepOutside_mono hQ'.2 (by decide), keepOutside_mono hQ'.2 (by decide)⟩,
        keepOutside_mono hQ'.2 (by decide)⟩, keepOutside_mono hQ'.2 (by decide)⟩, keepOutside_mono hQ'.2 (by decide)⟩
    rw [hKeep3 _ _ hK3, hKeep2 _ _ hK2, hKeep1 _ _ hK1]
  have hF10Hi_3 := stackSlots16_preserve [10032, 10048, 10064, 10080, 10096, 10112, 10128, 10144, 10160, 10176] hKeep3 rfl (by decide) hF10Hi_2
  have hSq10 : (st3.drop 10032).take 168 = keccakExtractRate 21 f1_0 := extract168_of_zip false (s1 := f1_1) (by omega)
      (stackSlots16_zip1_range10 hF10Hi_3 rfl)
      (by simpa [setWidth_64_dualLane] using h10192_3)
  have hSq20 : (st3.drop 10200).take 168 = keccakExtractRate 21 f2_0 := by rw [hKeep3 10200 168 (by decide)]; exact hSq20_2
  have hSq30 : (st3.drop 10368).take 168 = keccakExtractRate 21 f3_0 := by rw [hKeep3 10368 168 (by decide)]; exact hSq30_2
  have hSq11 : (st3.drop 10536).take 168 = keccakExtractRate 21 f1_1 := by
    refine slice_eq_keccakExtractRate_of_words8 (by omega) ?_
    intro k hk
    by_cases h20 : k = 20
    · subst h20; rw [h10696_3, setWidth_64_zeroExtend_lane64_1]
    · have hk20 : k < 20 := by omega
      have hK : b38_39Keep (10536 + 8 * k) 8 = true := by simp only [b38_39Keep, keepOutside, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]; omega
      rw [hKeep3 _ _ hK]; exact hF11Pre_2 k hk20
  have hHi1_2 := stackSlots16_preserve [11040, 11056, 11072, 11088, 11104, 11120] hKeep2 rfl (by decide) hHi1
  have hHi1_3 := stackSlots16_preserve [11040, 11056, 11072, 11088, 11104, 11120] hKeep3 rfl (by decide) hHi1_2
  have hSq12 : (st3.drop 11040).take 168 = keccakExtractRate 21 f1_2 := extract168_of_zip false (s1 := f1_2) (by omega)
      (stackSlots16_zip1_range10 (stackSlots16_append hHi1_3 hF12Tail_3) rfl)
      (by rw [hKeep3 11200 8 (by decide), hKeep2 11200 8 (by decide)]; simpa [setWidth_64_dualLane] using h11200_1)
  have hSq22 : (st3.drop 11208).take 168 = keccakExtractRate 21 f2_2 := by
    refine slice_eq_keccakExtractRate_of_words8 (by omega) ?_
    intro k hk
    by_cases h20 : k = 20
    · subst h20; rw [hKeep3 11368 8 (by decide), hKeep2 11368 8 (by decide), h11368_1, setWidth_64_dualLane]
    · exact hF22Pre_3 k (by omega)
  have hSq32 : (st3.drop 11376).take 168 = keccakExtractRate 21 f3_2 := extract168_of_zip false (s1 := f3_2) (by omega)
      (stackSlots16_zip1_range10 hF32Hi_3 rfl)
      (by rw [hKeep3 11536 8 (by decide)]; simpa [setWidth_64_dualLane] using h11536_2)
  have hF301_3 := stackSlots16_preserve f3_01_b34Offs hKeep3 rfl (by decide) hF301_2
  have hF322_3 := stackSlots16_preserve b35F3_22Offs hKeep3 rfl (by decide) hF322_2
  have hF322_b34_3 := stackSlots16_preserve f3_22_b34Offs hKeep3 rfl (by decide) hF322_b34_2
  have h1920_3 : StackSlots16 st3 [(1920, dualLane f3_2 f3_2 8)] := by
    intro o v hm; simp only [List.mem_singleton, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩; rw [hKeep3 1920 16 (by decide)]; exact h1920_2
  have hRefS01 : StackSlots16 st3 (refillInS01Slots f3_0 f3_1) := by slots16_subset hF301_3
  have hRefS22 : StackSlots16 st3 (refillInS22Slots f3_2) := by
    slots16_subset (stackSlots16_append h1920_3 (stackSlots16_append hF322_3 hF322_b34_3))
  have hB79 : StackSlots16 st3 (b79ExtraSlots f3_0 f3_1 f3_2) := by
    slots16_subset (stackSlots16_append hF301_3 hF322_3)
  exact hNext st3 hLen3 hKeepAll hSq10 hSq20 hSq30 hSq11 hSq21_3 hSq31_3 hSq12 hSq22 hSq32 hRefS01 hRefS22 hB79
private def keepInitSqueeze (qOff qLen : Nat) : Bool :=
  keepOutside 176 384 qOff qLen && keepOutside 464 2256 qOff qLen && keepOutside 10032 11544 qOff qLen
private theorem keepDisjointSlots16_of_keepInitSqueeze {slots : List Nat} {qOff qLen : Nat}
    (hAll : slots.all (fun s => decide ((176 ≤ s ∧ s + 16 ≤ 384) ∨ (464 ≤ s ∧ s + 16 ≤ 2256))) = true) (hOut : keepInitSqueeze qOff qLen = true) :
    keepDisjointSlots16 slots qOff qLen = true := by
  simp only [keepInitSqueeze, keepOutside, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hOut
  simp only [keepDisjointSlots16, List.all_eq_true, decide_eq_true_eq]; intro s hs; have hB := List.all_eq_true.mp hAll s hs
  simp only [decide_eq_true_eq] at hB; omega
private theorem phase1B_initSqueeze_from_b25 {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {col : Nat} {f1_0 f1_1 f1_2 f2_0 f2_1 f3_0 f3_1 : KeccakState} {stack : List (BitVec 8)} (hAlign : (ab 0).toNat % 16 = 0)
    (hLen : stack.length = 29968) (hPtr144 : (stack.drop 144).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10043#64)))
    (hPtr160 : (stack.drop 160).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10296#64)))
    (hF1_01 : StackSlots16 stack (f1_01_b34Slots f1_0 f1_1)) (hF1_22 : StackSlots16 stack (f1_22_b34Slots f1_2))
    (hF2_01 : StackSlots16 stack (f2_01_b34Slots f2_0 f2_1)) (hF3_01 : StackSlots16 stack (f3_01_b34Slots f3_0 f3_1))
    (hSp3 : (stack.drop 1440).take 16 = Val.encodeLE .w128 (.v128 (dualLane f1_2 f1_2 3)))
    (hSp7 : (stack.drop 1952).take 16 = Val.encodeLE .w128 (.v128 (dualLane f1_2 f1_2 7)))
    (hNext : InitSqueezePost symAddr ab tls Stop rs col keepInitSqueeze stack f1_0 f2_0 f3_0 f1_1 f2_1 f3_1 f1_2 (keccakF1600 f1_2) (keccakF1600 (keccakF1600 f1_2))) :
    GenKpReach symAddr ab tls Stop rs 25 (.int .w64 0#64 :: scValsCol (ab 0) (symAddr 3) col ++ keccakLanesVal kLoop5Lanes f1_2 f1_2) stack := by
  let f2_2 := keccakF1600 f1_2
  let f3_2 := keccakF1600 f2_2
  -- Loop 5 (b25..b28)
  refine keccakLoop5_b25_ok hAlign hLen hSp3 hSp7 ?_
  intro st10 hLen10 hKeep10 hSp3_10 hSp7_10 hSp2_10; have hF1_01_10 := stackSlots16_preserve f1_01_b34Offs hKeep10 rfl (by decide) hF1_01
  have hF1_22_10 := stackSlots16_preserve f1_22_b34Offs hKeep10 rfl (by decide) hF1_22
  have hF2_01_10 := stackSlots16_preserve f2_01_b34Offs hKeep10 rfl (by decide) hF2_01
  have hF3_01_10 := stackSlots16_preserve f3_01_b34Offs hKeep10 rfl (by decide) hF3_01
  -- b29
  refine b29_ok hAlign hLen10 hSp3_10 hSp7_10 ?_
  intro st11 hLen11 hKeep11 hF2_22_b29 hSp10_11 hSp5_11 hSp1_11 hSp6_11 hSp2_11 hSp7_11 hSp13_11 hSp4_11
  have hF1_01_11 := stackSlots16_preserve f1_01_b34Offs hKeep11 rfl (by decide) hF1_01_10
  have hF1_22_11 := stackSlots16_preserve f1_22_b34Offs hKeep11 rfl (by decide) hF1_22_10
  have hF2_01_11 := stackSlots16_preserve f2_01_b34Offs hKeep11 rfl (by decide) hF2_01_10
  have hF3_01_11 := stackSlots16_preserve f3_01_b34Offs hKeep11 rfl (by decide) hF3_01_10
  have hF2_22_11 : StackSlots16 st11 (f2_22_b34Slots f2_2) := by
    refine stackSlots16_append ?_ hF2_22_b29
    intro off v hMem; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
    rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hKeep11 _ _ (by decide)]; exact hSp2_10
    · rw [hKeep11 _ _ (by decide)]; exact hSp3_10
    · rw [hKeep11 _ _ (by decide)]; exact hSp7_10
  -- Loop 6 (b30..b33)
  refine keccakLoop6_b30_ok hAlign hLen11 hSp1_11 hSp2_11 hSp4_11 hSp5_11 hSp6_11 hSp7_11 hSp10_11 hSp13_11 ?_
  intro st12 hLen12 hKeep12 hSp1_12 hSp2_12 hSp4_12 hSp5_12 hSp6_12 hSp7_12 hSp10_12 hSp13_12
  have hF1_01_12 := stackSlots16_preserve f1_01_b34Offs hKeep12 rfl (by decide) hF1_01_11
  have hF1_22_12 := stackSlots16_preserve f1_22_b34Offs hKeep12 rfl (by decide) hF1_22_11
  have hF2_01_12 := stackSlots16_preserve f2_01_b34Offs hKeep12 rfl (by decide) hF2_01_11
  have hF2_22_12 := stackSlots16_preserve f2_22_b34Offs hKeep12 rfl (by decide) hF2_22_11
  have hF3_01_12 := stackSlots16_preserve f3_01_b34Offs hKeep12 rfl (by decide) hF3_01_11
  have hF3_22_12 : StackSlots16 st12 (f3_22_b34Slots f3_2) := by
    intro off v hMem; simp only [f3_22_b34Slots, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
    rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hSp10_12, hSp5_12, hSp1_12, hSp6_12, hSp2_12, hSp7_12, hSp13_12, hSp4_12]
  have hB34In : StackSlots16 st12 (b34InSlots f1_0 f1_1 f1_2 f2_0 f2_1 f2_2 f3_0 f3_1 f3_2) := stackSlots16_append (stackSlots16_append
        (stackSlots16_append (stackSlots16_append (stackSlots16_append hF1_01_12 hF1_22_12) hF2_01_12) hF2_22_12)
        hF3_01_12)
      hF3_22_12
  have hKeepPre12 : ∀ qOff qLen, keepInitSqueeze qOff qLen = true → (st12.drop qOff).take qLen = (stack.drop qOff).take qLen := by
    intro qOff qLen hQ
    rw [hKeep12 _ _ (keepDisjointSlots16_of_keepInitSqueeze (slots := kLoop6Slots) (by decide) hQ),
      hKeep11 _ _ (keepDisjointSlots16_of_keepInitSqueeze (slots := b29StoreSlots) (by decide) hQ),
      hKeep10 _ _ (keepDisjointSlots16_of_keepInitSqueeze (slots := kLoop5Slots) (by decide) hQ)]
  have hPtr144_12 : (st12.drop 144).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10043#64)) := by rw [hKeepPre12 144 8 (by decide)]; exact hPtr144
  have hPtr160_12 : (st12.drop 160).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10296#64)) := by rw [hKeepPre12 160 8 (by decide)]; exact hPtr160
  -- b34..b39
  refine b34_b39_ok hAlign hLen12 hPtr144_12 hPtr160_12 hB34In ?_
  intro st13 hLen13 hKeep13 hSq10 hSq20 hSq30 hSq11 hSq21 hSq31 hSq12 hSq22 hSq32 hRefS01 hRefS22 hB79
  have hKeepAll : ∀ qOff qLen, keepInitSqueeze qOff qLen = true → (st13.drop qOff).take qLen = (stack.drop qOff).take qLen := by
    intro qOff qLen hQ
    have hK13 : b34_39Keep qOff qLen = true := by
      simp only [b34_39Keep, Bool.and_eq_true]
      refine ⟨keepDisjointSlots16_of_keepInitSqueeze (slots := b34_39LowStoreSlots) (by decide) hQ, ?_⟩
      simp only [keepInitSqueeze, Bool.and_eq_true] at hQ
      exact hQ.2
    rw [hKeep13 _ _ hK13, hKeepPre12 _ _ hQ]
  exact hNext st13 hLen13 hKeepAll hSq10 hSq20 hSq30 hSq11 hSq21 hSq31 hSq12 hSq22 hSq32 hRefS01 hRefS22 hB79
private theorem phase1B_initSqueeze_from_b20 {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {col : Nat} {f1_0 f1_1 f1_2 f2_0 f2_1 : KeccakState} {stack : List (BitVec 8)} (hAlign : (ab 0).toNat % 16 = 0)
    (hLen : stack.length = 29968) (hPtr144 : (stack.drop 144).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10043#64)))
    (hPtr160 : (stack.drop 160).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10296#64)))
    (hF1_01 : StackSlots16 stack (f1_01_b34Slots f1_0 f1_1)) (hF1_22 : StackSlots16 stack (f1_22_allSlots f1_2))
    (hF2_01 : StackSlots16 stack (f2_01_b34Slots f2_0 f2_1)) (hSp1 : (stack.drop 1824).take 16 = Val.encodeLE .w128 (.v128 (dualLane f2_0 f2_1 1)))
    (hSp2 : (stack.drop 2032).take 16 = Val.encodeLE .w128 (.v128 (dualLane f2_0 f2_1 2)))
    (hSp7 : (stack.drop 1888).take 16 = Val.encodeLE .w128 (.v128 (dualLane f2_0 f2_1 7)))
    (hNext : InitSqueezePost symAddr ab tls Stop rs col keepInitSqueeze stack f1_0 f2_0 (keccakF1600 f2_0) f1_1 f2_1 (keccakF1600 f2_1) f1_2 (keccakF1600 f1_2) (keccakF1600 (keccakF1600 f1_2))) :
    GenKpReach symAddr ab tls Stop rs 20 (.int .w64 0#64 :: scValsCol (ab 0) (symAddr 3) col ++ keccakLanesVal kLoop4Lanes f2_0 f2_1) stack := by
  let f3_0 := keccakF1600 f2_0
  let f3_1 := keccakF1600 f2_1
  -- Loop 4 (b20..b23)
  refine keccakLoop4_b20_ok hAlign hLen hSp1 hSp2 hSp7 ?_
  intro st8 hLen8 hKeep8 hSp1_8 hSp2_8 hSp7_8 hSp3_8 hSp5_8; have hF1_01_8 := stackSlots16_preserve f1_01_b34Offs hKeep8 rfl (by decide) hF1_01
  have hF1_22_8 := stackSlots16_preserve f1_22_allOffs hKeep8 rfl (by decide) hF1_22
  have hF2_01_8 := stackSlots16_preserve f2_01_b34Offs hKeep8 rfl (by decide) hF2_01
  -- b24
  refine b24_ok hAlign hLen8 hF1_22_8 ?_
  intro st9 hLen9 hKeep9 hF3_01_b24 hSp3_9 hSp7_9; have hF1_01_9 := stackSlots16_preserve f1_01_b34Offs hKeep9 rfl (by decide) hF1_01_8
  have hF1_22_b34_9 : StackSlots16 st9 (f1_22_b34Slots f1_2) := stackSlots16_preserve f1_22_b34Offs hKeep9 rfl (by decide)
      (stackSlots16_mono (fun _ h => by simp only [f1_22_b34Slots, f1_22_allSlots, f1_22_b14Slots, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto) hF1_22_8)
  have hF2_01_9 := stackSlots16_preserve f2_01_b34Offs hKeep9 rfl (by decide) hF2_01_8
  have hF3_01_9 : StackSlots16 st9 (f3_01_b34Slots f3_0 f3_1) := by
    refine stackSlots16_append ?_ hF3_01_b24
    intro off v hMem; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
    rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hKeep9 _ _ (by decide)]
    exacts [hSp5_8, hSp1_8, hSp7_8, hSp2_8, hSp3_8]
  have hKeepPre9 : ∀ qOff qLen, keepInitSqueeze qOff qLen = true → (st9.drop qOff).take qLen = (stack.drop qOff).take qLen := by
    intro qOff qLen hQ
    rw [hKeep9 _ _ (keepDisjointSlots16_of_keepInitSqueeze (slots := b24StoreSlots) (by decide) hQ),
      hKeep8 _ _ (keepDisjointSlots16_of_keepInitSqueeze (slots := kLoop4Slots) (by decide) hQ)]
  have hPtr144_9 : (st9.drop 144).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10043#64)) := by rw [hKeepPre9 144 8 (by decide)]; exact hPtr144
  have hPtr160_9 : (st9.drop 160).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10296#64)) := by rw [hKeepPre9 160 8 (by decide)]; exact hPtr160
  refine phase1B_initSqueeze_from_b25 hAlign hLen9 hPtr144_9 hPtr160_9 hF1_01_9 hF1_22_b34_9 hF2_01_9 hF3_01_9 hSp3_9 hSp7_9 ?_
  intro st13 hLen13 hKeep13 hSq10 hSq20 hSq30 hSq11 hSq21 hSq31 hSq12 hSq22 hSq32 hRefS01 hRefS22 hB79
  exact hNext st13 hLen13 (fun qOff qLen hQ => by rw [hKeep13 _ _ hQ, hKeepPre9 _ _ hQ])
    hSq10 hSq20 hSq30 hSq11 hSq21 hSq31 hSq12 hSq22 hSq32 hRefS01 hRefS22 hB79
private theorem phase1B_initSqueeze_from_b14 {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {col : Nat} {f1_0 f1_1 f1_2 : KeccakState} {stack : List (BitVec 8)}
    (hAlign : (ab 0).toNat % 16 = 0) (hLen : stack.length = 29968)
    (hPtr144 : (stack.drop 144).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10043#64)))
    (hPtr152 : (stack.drop 152).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 11336#64)))
    (hPtr160 : (stack.drop 160).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10296#64))) (hF1_01 : StackSlots16 stack (f1_01_allSlots f1_0 f1_1))
    (hSp4 : (stack.drop 2224).take 16 = Val.encodeLE .w128 (.v128 (dualLane f1_2 f1_2 4)))
    (hSp7 : (stack.drop 1520).take 16 = Val.encodeLE .w128 (.v128 (dualLane f1_2 f1_2 7)))
    (hSp1 : (stack.drop 1408).take 16 = Val.encodeLE .w128 (.v128 (dualLane f1_2 f1_2 1)))
    (hSp2 : (stack.drop 1424).take 16 = Val.encodeLE .w128 (.v128 (dualLane f1_2 f1_2 2)))
    (hNext : InitSqueezePost symAddr ab tls Stop rs col keepInitSqueeze stack f1_0 (keccakF1600 f1_0) (keccakF1600 (keccakF1600 f1_0)) f1_1 (keccakF1600 f1_1) (keccakF1600 (keccakF1600 f1_1)) f1_2 (keccakF1600 f1_2) (keccakF1600 (keccakF1600 f1_2))) :
    GenKpReach symAddr ab tls Stop rs 14 (scValsCol (ab 0) (symAddr 3) col ++ keccakLanesVal kLoop2ExitLanes f1_2 f1_2) stack := by
  let f2_0 := keccakF1600 f1_0
  let f2_1 := keccakF1600 f1_1
  -- b14
  refine b14_ok hAlign hLen hPtr152 hF1_01 ?_
  intro st5 hLen5 hKeep5 hF1_22_b14 hSp8_5 hSp4_5
  have hF1_01_b34_5 : StackSlots16 st5 (f1_01_b34Slots f1_0 f1_1) := stackSlots16_preserve f1_01_b34Offs hKeep5 rfl (by decide)
      (stackSlots16_mono (fun _ h => by simp only [f1_01_b34Slots, f1_01_allSlots, f1_01_b9Slots, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto) hF1_01)
  have hF1_22_all5 : StackSlots16 st5 (f1_22_allSlots f1_2) := by
    refine stackSlots16_append ?_ hF1_22_b14
    intro off v hMem; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
    rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hKeep5 _ _ (by decide)]; exacts [hSp1, hSp2, hSp7, hSp4]
  -- Loop 3 (b15..b18)
  refine keccakLoop3_b15_ok hAlign hLen5 hSp4_5 hSp8_5 ?_
  intro st6 hLen6 hKeep6 hSp4_6 hSp8_6 hSp1_6 hSp2_6; have hF1_01_6 := stackSlots16_preserve f1_01_b34Offs hKeep6 rfl (by decide) hF1_01_b34_5
  have hF1_22_6 := stackSlots16_preserve f1_22_allOffs hKeep6 rfl (by decide) hF1_22_all5
  -- b19
  refine b19_ok hAlign hLen6 hSp8_6 hSp4_6 ?_
  intro st7 hLen7 hKeep7 hF2_01_b19 hSp1_7 hSp7_7 hSp2_7; have hF1_01_7 := stackSlots16_preserve f1_01_b34Offs hKeep7 rfl (by decide) hF1_01_6
  have hF1_22_7 := stackSlots16_preserve f1_22_allOffs hKeep7 rfl (by decide) hF1_22_6
  have hF2_01_7 : StackSlots16 st7 (f2_01_b34Slots f2_0 f2_1) := by
    refine stackSlots16_append ?_ hF2_01_b19
    intro off v hMem; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
    rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hKeep7 _ _ (by decide)]; exacts [hSp1_6, hSp2_6, hSp8_6, hSp4_6]
  have hKeepPre7 : ∀ qOff qLen, keepInitSqueeze qOff qLen = true → (st7.drop qOff).take qLen = (stack.drop qOff).take qLen := by
    intro qOff qLen hQ
    have hK5 : b14Keep qOff qLen = true := by
      simp only [b14Keep, Bool.and_eq_true]
      refine ⟨keepDisjointSlots16_of_keepInitSqueeze (slots := b14LowStoreSlots) (by decide) hQ, ?_⟩
      simp only [keepInitSqueeze, keepOutside, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hQ ⊢; omega
    rw [hKeep7 _ _ (keepDisjointSlots16_of_keepInitSqueeze (slots := b19StoreSlots) (by decide) hQ),
      hKeep6 _ _ (keepDisjointSlots16_of_keepInitSqueeze (slots := kLoop3Slots) (by decide) hQ),
      hKeep5 _ _ hK5]
  have hPtr144_7 : (st7.drop 144).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10043#64)) := by rw [hKeepPre7 144 8 (by decide)]; exact hPtr144
  have hPtr160_7 : (st7.drop 160).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10296#64)) := by rw [hKeepPre7 160 8 (by decide)]; exact hPtr160
  refine phase1B_initSqueeze_from_b20 hAlign hLen7 hPtr144_7 hPtr160_7 hF1_01_7 hF1_22_7 hF2_01_7 hSp1_7 hSp2_7 hSp7_7 ?_
  intro st13 hLen13 hKeep13 hSq10 hSq20 hSq30 hSq11 hSq21 hSq31 hSq12 hSq22 hSq32 hRefS01 hRefS22 hB79
  exact hNext st13 hLen13 (fun qOff qLen hQ => by rw [hKeep13 _ _ hQ, hKeepPre7 _ _ hQ])
    hSq10 hSq20 hSq30 hSq11 hSq21 hSq31 hSq12 hSq22 hSq32 hRefS01 hRefS22 hB79
private theorem phase1B_initSqueeze_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {col : Nat} {rho : List (BitVec 8)} {stack : List (BitVec 8)}
    {u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u13 u14 u15 u26 : Val} (hCol : col < 256) (hRhoLen : rho.length = 32)
    (hAlign : (ab 0).toNat % 16 = 0) (hLen : stack.length = 29968)
    (hC00 : (stack.drop 96).take 16 = Val.encodeLE .w128 (.v128 FromSeedSampleNttBase.cstC00Val))
    (hPtr144 : (stack.drop 144).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10043#64)))
    (hPtr152 : (stack.drop 152).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 11336#64)))
    (hPtr160 : (stack.drop 160).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10296#64))) (hInit : StackSlots16 stack (b4TailInitSlots rho))
    (hNext :
      let f1_0 := keccakAbsorb 21 0x1f#8 (shake128Seed3 rho col 0)
      let f1_1 := keccakAbsorb 21 0x1f#8 (shake128Seed3 rho col 1)
      let f1_2 := keccakAbsorb 21 0x1f#8 (shake128Seed3 rho col 2)
      let f3_0 := keccakF1600 (keccakF1600 f1_0)
      let f3_1 := keccakF1600 (keccakF1600 f1_1)
      let f3_2 := keccakF1600 (keccakF1600 f1_2)
      ∀ st', st'.length = 29968 → (∀ qOff qLen, keepInitSqueeze qOff qLen = true → (st'.drop qOff).take qLen = (stack.drop qOff).take qLen) →
        (st'.drop 10032).take 504 = shake128FirstBlocks (shake128Seed3 rho col 0) 3 →
        (st'.drop 10536).take 504 = shake128FirstBlocks (shake128Seed3 rho col 1) 3 →
        (st'.drop 11040).take 504 = shake128FirstBlocks (shake128Seed3 rho col 2) 3 → StackSlots16 st' (refillInS01Slots f3_0 f3_1) →
        StackSlots16 st' (refillInS22Slots f3_2) → StackSlots16 st' (b79ExtraSlots f3_0 f3_1 f3_2) →
        GenKpReach symAddr ab tls Stop rs 41 (b41Args (ab 0) (symAddr 3) col f3_0 f3_1 f3_2 0 (ab 0 + 10043#64)) st') :
    let env18 : List Val := [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, .int .w64 (BitVec.ofNat 64 col), u13, u14, u15,
       .int .w64 (symAddr 3), .int .w64 (ab 0 + 8464#64), .int .w64 (ab 0 + 17424#64),
       .int .w64 (ab 0 + 29072#64), .int .w64 (ab 0 + 30032#64), .int .w64 (ab 0 + 27888#64),
       .int .w64 256#64, .int .w64 544#64, .int .w64 (ab 0 + 28152#64),
       .int .w64 (ab 0 + 27899#64), u26]
    BufFuncMReaches [.init (ab 0) .full stack, .init (symAddr 3) .discarded keccakRcAtom.bytes]
      (evalPromotedOps symAddr ab tls (((genKpBlk 4).ops.drop 18).map .orig) env18 rs
        (fun env' regs' => evalPromotedTerm (genKpBlk 4).term env' regs'))
      (fun out m' =>
        match out with
        | .jump nb nvs nrs => BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop nb nvs nrs m' arm64BufRawSem
        | _ => False)
      arm64BufRawSem := by
  dsimp only; have hAbs0 := keccakF1600_shake128InitState_bytes hRhoLen (BitVec.ofNat 8 col) 0#8
  have hAbs1 := keccakF1600_shake128InitState_bytes hRhoLen (BitVec.ofNat 8 col) 1#8
  have hAbs2 := keccakF1600_shake128InitState_bytes hRhoLen (BitVec.ofNat 8 col) 2#8
  refine b4_tail_ok hCol hAlign hLen hInit ?_
  dsimp only; intro env' st1 hLen1 hKeep1 hSp3_1 hSp4_1 hSp2224_1 hArgs5; have hTerm4 : (genKpBlk 4).term = .br 5
      [39, 73, 72, 71, 70, 69, 68, 67, 60, 66, 65, 64, 26, 35, 5, 11, 12,
       19, 23, 30, 3, 18, 42, 37, 43, 20, 33, 36, 28, 25, 24, 4, 13, 22, 21] := rfl
  rw [hTerm4, evalPromotedTerm, hArgs5]
  refine BufFuncMReaches.ret ?_
  dsimp only
  refine keccakLoop1_b5_ok hAlign hLen1 hSp3_1 hSp4_1 ?_
  dsimp only; intro st2 hLen2 hKeep2 hSp3_2 hSp4_2 hSp1_2; rw [hAbs0, hAbs1] at hSp3_2 hSp4_2 hSp1_2 ⊢
  have hB9Init : StackSlots16 st2 (b9InitSlots rho col) := by
    intro off v hMem; simp only [b9InitSlots, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
    rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      solve | (rw [hKeep2 _ _ (by decide), hKeep1 _ _ (by decide)]; solve | exact hC00 | (refine hInit _ _ ?_; simp [b4TailInitSlots]))
            | (rw [hKeep2 _ _ (by decide)]; exact hSp2224_1)
  refine b9_ok hCol hAlign hLen2 hB9Init ?_
  dsimp only; intro st3 hLen3 hKeep3 hF1_01_b9 hSp4_3 hSp7_3
  have hF1_01_all3 : StackSlots16 st3 (f1_01_allSlots (keccakAbsorb 21 0x1f#8 (shake128Seed3 rho col 0))
      (keccakAbsorb 21 0x1f#8 (shake128Seed3 rho col 1))) := by
    refine stackSlots16_append ?_ hF1_01_b9
    intro off v hMem; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
    rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hKeep3 _ _ (by decide)]; exact hSp1_2
    · rw [hKeep3 _ _ (by decide)]; exact hSp3_2
    · rw [hKeep3 _ _ (by decide)]; exact hSp4_2
  refine keccakLoop2_b10_ok hAlign hLen3 hSp4_3 hSp7_3 ?_
  intro st4 hLen4 hKeep4 hSp4_4 hSp7_4 hSp1_4 hSp2_4
  rw [hAbs2] at hSp4_4 hSp7_4 hSp1_4 hSp2_4 ⊢; have hF1_01_all4 := stackSlots16_preserve f1_01_allOffs hKeep4 rfl (by decide) hF1_01_all3
  have hKeepPre4 : ∀ qOff qLen, keepInitSqueeze qOff qLen = true → (st4.drop qOff).take qLen = (stack.drop qOff).take qLen := by
    intro qOff qLen hQ
    rw [hKeep4 _ _ (keepDisjointSlots16_of_keepInitSqueeze (slots := kLoop2Slots) (by decide) hQ),
      hKeep3 _ _ (keepDisjointSlots16_of_keepInitSqueeze (slots := b9StoreSlots) (by decide) hQ),
      hKeep2 _ _ (keepDisjointSlots16_of_keepInitSqueeze (slots := kLoop1Slots) (by decide) hQ),
      hKeep1 _ _ (keepDisjointSlots16_of_keepInitSqueeze (slots := b4TailStoreSlots) (by decide) hQ)]
  have hPtr144_4 : (st4.drop 144).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10043#64)) := by rw [hKeepPre4 144 8 (by decide)]; exact hPtr144
  have hPtr152_4 : (st4.drop 152).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 11336#64)) := by rw [hKeepPre4 152 8 (by decide)]; exact hPtr152
  have hPtr160_4 : (st4.drop 160).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10296#64)) := by rw [hKeepPre4 160 8 (by decide)]; exact hPtr160
  refine phase1B_initSqueeze_from_b14 hAlign hLen4 hPtr144_4 hPtr152_4 hPtr160_4 hF1_01_all4 hSp4_4 hSp7_4 hSp1_4 hSp2_4 ?_
  intro st13 hLen13 hKeep13 hSq10 hSq20 hSq30 hSq11 hSq21 hSq31 hSq12 hSq22 hSq32 hRefS01 hRefS22 hB79
  have hKeepAll : ∀ qOff qLen, keepInitSqueeze qOff qLen = true → (st13.drop qOff).take qLen = (stack.drop qOff).take qLen := by
    intro qOff qLen hQ; rw [hKeep13 _ _ hQ, hKeepPre4 _ _ hQ]
  exact hNext st13 hLen13 hKeepAll (slice_504_eq_shake128FirstBlocks rfl hSq10 hSq20 hSq30) (slice_504_eq_shake128FirstBlocks rfl hSq11 hSq21 hSq31)
    (slice_504_eq_shake128FirstBlocks rfl hSq12 hSq22 hSq32)
    hRefS01 hRefS22 hB79

/-!
### Section 7A: Pure `decide`-Certified Rejection Sampling Ladder (`b45..b78 → b42`, `b102..b135 → b99`)
-/

private def rejInitEnv (n : Nat) : List MlKemV5RejKeccak.RVal :=
  (List.range n).map .pass ++ [.sampled, .slotPtr, .ldAddr 11, .pass n]
private def rejExitEnv (n : Nat) : List MlKemV5RejKeccak.RVal :=
  (List.range n).map .pass ++ [.sampled, .slotPtr, .ldAddr 11, .pass n, .acc 0]
private def genKpRejNodeEnv (n rel : Nat) : List MlKemV5RejKeccak.RVal :=
  let b := rejInitEnv n
  match rel with
  | 0  => b
  | 1  => b ++ [.wbPtr, .b64 1, .c64 0]
  | 2  => b ++ [.wbPtr, .acc 0]
  | 3  => b ++ [.wbPtr, .b64 1]
  | 4  => b ++ [.wbPtr, .c64 1, .acc 0]
  | 5  | 7  | 9  | 11 | 13 | 15 | 17 => b ++ [.wbPtr, .acc 0]
  | 6  => b ++ [.wbPtr, .b64 4, .acc 0]
  | 8  => b ++ [.wbPtr, .b64 7, .acc 0]
  | 10 => b ++ [.wbPtr, .b64 10, .acc 0]
  | 12 => b ++ [.wbPtr, .b64 13, .acc 0]
  | 14 => b ++ [.wbPtr, .b64 16, .acc 0, .b64 17]
  | 16 => b ++ [.wbPtr, .b64 19, .acc 0, .b64 20]
  | 18 => b ++ [.wbPtr, .b64 22, .acc 0, .b64 23]
  | 19 | 33 => b ++ [.wbPtr, .c64 15, .acc 0]
  | 20 => b ++ [.wbPtr, .b64 4, .acc 0, .c64 2]
  | 21 => b ++ [.wbPtr, .c64 3, .acc 0]
  | 22 => b ++ [.wbPtr, .b64 7, .acc 0, .c64 4]
  | 23 => b ++ [.wbPtr, .c64 5, .acc 0]
  | 24 => b ++ [.wbPtr, .b64 10, .acc 0, .c64 6]
  | 25 => b ++ [.wbPtr, .c64 7, .acc 0]
  | 26 => b ++ [.wbPtr, .b64 13, .acc 0, .c64 8]
  | 27 => b ++ [.wbPtr, .c64 9, .acc 0]
  | 28 => .c64 10 :: b ++ [.wbPtr, .b64 16, .acc 0, .b64 17]
  | 29 => b ++ [.wbPtr, .c64 11, .acc 0]
  | 30 => .c64 12 :: b ++ [.wbPtr, .b64 19, .acc 0, .b64 20]
  | 31 => b ++ [.wbPtr, .c64 13, .acc 0]
  | 32 => .c64 14 :: b ++ [.wbPtr, .b64 22, .acc 0, .b64 23]
  | _  => b ++ [.acc 0]
private def genKpRejNodes (base n : Nat) : List MlKemV5RejKeccak.RejNode :=
  [0, 1, 2, 3, 4, 5, 20, 6, 21, 7, 22, 8, 23, 9, 24, 10, 25, 11, 26, 12, 27, 13, 28, 14, 29, 15, 30, 16, 31, 17, 32, 18, 19, 33].map fun rel =>
    let stage := match rel with
      | 0 => 0 | 1 | 3 => 1 | 2 | 4 => 2 | 19 | 33 => 16
      | r => if r ≤ 18 then r - 3 else r - 17
    let pend := match rel with
      | 1 => some 0 | 4 => some 1 | 19 | 33 => some 15
      | r => if 20 ≤ r && r ≤ 32 then some (r - 18) else none
    { bid := base + rel, envIn := genKpRejNodeEnv n rel, stage, pend, accIsZero := rel == 0 || rel == 1 || rel == 3 }
private theorem checkRejLadder1_ok :
    MlKemV5RejKeccak.checkRejNodes mlkemV5GenKp_l1 42 (rejExitEnv 38) (genKpRejNodes 45 38) = true := by
  decide +kernel
private theorem checkRejLadder2_ok :
    MlKemV5RejKeccak.checkRejNodes mlkemV5GenKp_l1 99 (rejExitEnv 35) (genKpRejNodes 102 35) = true := by
  decide +kernel
private theorem rejLadder_genKp_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {base exitBid n : Nat}
    (hChk : MlKemV5RejKeccak.checkRejNodes mlkemV5GenKp_l1 exitBid (rejExitEnv n) (genKpRejNodes base n) = true)
    {chunkOff dstOff sampled : Nat} {chunk : List (BitVec 8)} {basePref : List Val} {chunksLeft : Val} {extraCells : BufMem}
    {stack0 : List (BitVec 8)} {hws0 : List (BitVec 16)} (hPrefLen : basePref.length = n) (hChunkBound : chunkOff + 24 ≤ 29968)
    (hDstBound : dstOff + 544 ≤ 29968) (hDisj : chunkOff + 24 ≤ dstOff ∨ dstOff + 544 ≤ chunkOff) (hSampled : sampled < 256)
    (hLen0 : stack0.length = 29968) (hChunk0 : (stack0.drop chunkOff).take 24 = chunk) (hHwsLen0 : hws0.length = 272)
    (hHws0 : (stack0.drop dstOff).take 544 = packHalfwordsLE hws0)
    (hNext : ∀ stack', stack'.length = 29968 → (∀ qOff qLen, keepOutside dstOff (dstOff + 544) qOff qLen = true →
        (stack'.drop qOff).take qLen = (stack0.drop qOff).take qLen) →
      (stack'.drop dstOff).take 544 = packHalfwordsLE (rejWriteCandidates hws0 sampled (parseRej12Chunk24 chunk)) →
      BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop exitBid (basePref ++ [.int .w64 (BitVec.ofNat 64 sampled),
           .int .w64 (ab 0 + BitVec.ofNat 64 dstOff),
           .int .w64 (ab 0 + BitVec.ofNat 64 (chunkOff + 11)),
           chunksLeft,
           .int .w64 (BitVec.ofNat 64 (parseRej12Chunk24 chunk).length)]) rs
        (.init (ab 0) .full stack' :: extraCells) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop base (basePref ++ [.int .w64 (BitVec.ofNat 64 sampled),
         .int .w64 (ab 0 + BitVec.ofNat 64 dstOff),
         .int .w64 (ab 0 + BitVec.ofNat 64 (chunkOff + 11)),
         chunksLeft]) rs
      (.init (ab 0) .full stack0 :: extraCells) arm64BufRawSem := by
  let pref := basePref ++ [chunksLeft]
  have hMapPref : ∀ acc, ((List.range n).map MlKemV5RejKeccak.RVal.pass).map
      (MlKemV5RejKeccak.RVal.denote pref sampled (ab 0 + BitVec.ofNat 64 dstOff) (ab 0 + BitVec.ofNat 64 chunkOff) chunk acc) = basePref := by
    intro acc
    refine List.ext_getElem (by simp [hPrefLen]) ?_
    intro i h1 h2; simp only [List.getElem_map, List.getElem_range, MlKemV5RejKeccak.RVal.denote, List.getD, pref]
    have hi : i < basePref.length := by omega
    rw [List.getElem?_eq_getElem (by simp; omega), Option.getD_some, List.getElem_append_left hi]
  have hLast : pref.getD n (.int .w64 0#64) = chunksLeft := by
    simp only [List.getD, pref]; rw [List.getElem?_eq_getElem (by simp [hPrefLen]), Option.getD_some, List.getElem_append_right (by omega)]
    simp [hPrefLen]
  have hAddr11 : ab 0 + BitVec.ofNat 64 chunkOff + BitVec.ofNat 64 11 =
      ab 0 + BitVec.ofNat 64 (chunkOff + 11) := bv64_add_ofNat_assoc (ab 0) chunkOff 11
  have hEntry : (rejInitEnv n).map (MlKemV5RejKeccak.RVal.denote pref sampled (ab 0 + BitVec.ofNat 64 dstOff)
        (ab 0 + BitVec.ofNat 64 chunkOff) ((stack0.drop chunkOff).take 24) 0) =
      basePref ++ [.int .w64 (BitVec.ofNat 64 sampled), .int .w64 (ab 0 + BitVec.ofNat 64 dstOff),
        .int .w64 (ab 0 + BitVec.ofNat 64 (chunkOff + 11)), chunksLeft] := by
    rw [hChunk0]; simp only [rejInitEnv, List.map_append, hMapPref 0, List.map_cons, List.map_nil, MlKemV5RejKeccak.RVal.denote, hLast, hAddr11]
  rw [← hEntry]
  have hLive : ∀ nd ∈ genKpRejNodes base n, nd.stage ≤ 16 ∧ ∀ v ∈ nd.envIn, v.isLive = true := by
    intro nd hMem; rcases List.mem_map.mp hMem with ⟨rel, hRel, rfl⟩
    have hInitLive : ∀ v ∈ rejInitEnv n, v.isLive = true := by
      intro v hv; simp only [rejInitEnv, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with ⟨_, _, rfl⟩ | rfl | rfl | rfl | rfl <;> rfl
    have hAppLive : ∀ l2 : List MlKemV5RejKeccak.RVal, l2.all MlKemV5RejKeccak.RVal.isLive = true →
        ∀ v ∈ rejInitEnv n ++ l2, v.isLive = true := fun l2 h2 v hv =>
      (List.mem_append.mp hv).elim (hInitLive v) (List.all_eq_true.mp h2 v)
    have hConsAppLive : ∀ (x : MlKemV5RejKeccak.RVal) (l2 : List MlKemV5RejKeccak.RVal),
        x.isLive = true → l2.all MlKemV5RejKeccak.RVal.isLive = true →
        ∀ v ∈ x :: (rejInitEnv n ++ l2), v.isLive = true := fun x l2 hx h2 v hv =>
      (List.mem_cons.mp hv).elim (fun hEq => hEq ▸ hx) (hAppLive l2 h2 v)
    have hEnvLive : ∀ r, ∀ v ∈ genKpRejNodeEnv n r, v.isLive = true := by
      intro r; unfold genKpRejNodeEnv; split
      · exact hInitLive
      all_goals first
        | exact hAppLive _ (by decide)
        | exact hConsAppLive _ _ rfl (by decide)
    refine ⟨?_, hEnvLive rel⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRel
    rcases hRel with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
  have hMem0 : ({ bid := base, envIn := rejInitEnv n, stage := 0, pend := none, accIsZero := true } : MlKemV5RejKeccak.RejNode) ∈
      genKpRejNodes base n := List.mem_map.mpr ⟨0, List.mem_cons_self, by simp [genKpRejNodeEnv]⟩
  refine MlKemV5RejKeccak.bufReaches_rejNodes_flat_of_check (stkIdx := 0) hSampled
    hDstBound hChunkBound hDisj.symm hLen0 (by decide) hChk hLive hMem0 (acc := 0)
    (fun _ => rfl) (Nat.zero_le _) (by simp) hHwsLen0 hHws0 rfl ?_
  intro stack' hLen' hHws' hPres'; rw [MlKemV5RejKeccak.rejCandsFrom_0_eq_parseRej12Chunk24, hChunk0] at hHws' ⊢
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add, MlKemV5RejKeccak.rejWritePend] at hHws' ⊢
  have hExit : (rejExitEnv n).map (MlKemV5RejKeccak.RVal.denote pref sampled (ab 0 + BitVec.ofNat 64 dstOff)
        (ab 0 + BitVec.ofNat 64 chunkOff) chunk (parseRej12Chunk24 chunk).length) =
      basePref ++ [.int .w64 (BitVec.ofNat 64 sampled), .int .w64 (ab 0 + BitVec.ofNat 64 dstOff),
        .int .w64 (ab 0 + BitVec.ofNat 64 (chunkOff + 11)), chunksLeft,
        .int .w64 (BitVec.ofNat 64 (parseRej12Chunk24 chunk).length)] := by
    simp only [rejExitEnv, List.map_append, hMapPref, List.map_cons, List.map_nil, MlKemV5RejKeccak.RVal.denote, hLast, hAddr11, Nat.add_zero]
  rw [hExit]
  refine hNext stack' hLen' ?_ hHws'
  intro qOff qLen hK; simp only [keepOutside, Bool.or_eq_true, Nat.ble_eq] at hK
  exact MlKemV5RejKeccak.list_take_drop_eq_of_getElem? fun k hk => hPres' (qOff + k) (by omega)

/-!
### Section 7B: Rejection Chunk/Row Loops, Clamping, and Refill Loop (`b41 → b139`)
-/

private def rejChunksFoldFrom (buf : List (BitVec 8)) (done : Nat) :
    Nat → Nat → List (BitVec 16) → Nat × List (BitVec 16)
  | 0, s, h => (s, h)
  | rem + 1, s, h =>
      let res := rejChunkStepPure s h ((buf.drop (24 * done)).take 24)
      rejChunksFoldFrom buf (done + 1) rem res.1 res.2
private theorem rejChunksFoldFrom_eq_foldl (buf : List (BitVec 8)) (done rem : Nat)
    (s : Nat) (h : List (BitVec 16)) :
    rejChunksFoldFrom buf done rem s h = ((List.range rem).map (fun i => done + i)).foldl
        (fun acc i => rejChunkStepPure acc.1 acc.2 ((buf.drop (24 * i)).take 24)) (s, h) := by
  induction rem generalizing done s h with
  | zero => rfl
  | succ rem ih =>
      rw [rejChunksFoldFrom, List.range_succ_eq_map, List.map_cons, List.map_map, List.foldl_cons, Nat.add_zero, ih]
      congr 1; apply List.map_congr_left; intro a _; simp only [Function.comp_apply]; omega
private theorem rejChunksFoldFrom_zero (buf : List (BitVec 8)) (n : Nat) (s : Nat) (h : List (BitVec 16)) :
    rejChunksFoldFrom buf 0 n s h = rejChunksFoldPure buf n s h := by
  rw [rejChunksFoldFrom_eq_foldl]; unfold rejChunksFoldPure; simp
private theorem keccakF1600_keccakPermuteN (n : Nat) (s : KeccakState) :
    keccakF1600 (keccakPermuteN n s) = keccakPermuteN (n + 1) s := by
  induction n generalizing s with | zero => rfl | succ k ih => exact ih (keccakF1600 s)
private theorem rejSlotRawInv_sampled_le_271 {cands : List Nat} {s : Nat} {hws : List (BitVec 16)}
    (h : RejSlotRawInv cands s hws) : s ≤ 271 := by
  rcases h.2.1 with ⟨h1, _⟩ | ⟨_, h2, _⟩ <;> omega
private theorem gt_255_eq_decide {s : Nat} (hs : s ≤ 271) :
    ((255#64).ule (BitVec.ofNat 64 s) && !(BitVec.ofNat 64 s - 255#64 == 0#64)) = decide (256 ≤ s) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, BitVec.ule_iff_le, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_iff]
  have h1 : (255#64 ≤ BitVec.ofNat 64 s) ↔ 255 ≤ (BitVec.ofNat 64 s).toNat := BitVec.le_def
  have h2 : (BitVec.ofNat 64 s).toNat = s := by simp; omega
  have h3 : (BitVec.ofNat 64 s - 255#64 ≠ 0#64) ↔ s ≠ 255 := by
    constructor
    · intro hNe hEq; apply hNe; subst hEq; rfl
    · intro hNe hEq; apply hNe
      have hEq' : BitVec.ofNat 64 s = 255#64 := by bv_solve
      have := congrArg BitVec.toNat hEq'; simp [h2] at this; exact this
  rw [h1, h2, h3]; omega
private theorem evalCorePureOp_select_w64 (c : Bool) (a b : BitVec 64) :
    evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.select (.int .w64))
      [.bool c, .int .w64 a, .int .w64 b] = .int .w64 (if c then a else b) := by
  cases c <;> rfl
private theorem clampVal_encodeLE_eq {s : Nat} (hs : s ≤ 271) :
    Val.encodeLE .w64 (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.select (.int .w64))
      [.bool ((255#64).ule (BitVec.ofNat 64 s) && !(BitVec.ofNat 64 s - 255#64 == 0#64)), .int .w64 256#64, .int .w64 (BitVec.ofNat 64 s)]) =
    Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (clampSampled s))) := by
  rw [evalCorePureOp_select_w64, gt_255_eq_decide hs]; unfold clampSampled
  by_cases h : 256 ≤ s <;> simp [h, show (255 < s) ↔ 256 ≤ s by omega]
private theorem uge_256_eq_decide {s : Nat} (hs : s ≤ 271) :
    (256#64).ule (BitVec.ofNat 64 s) = decide (256 ≤ s) := by
  rw [Bool.eq_iff_iff, BitVec.ule_iff_le, decide_eq_true_iff]
  have h1 : (256#64 ≤ BitVec.ofNat 64 s) ↔ 256 ≤ (BitVec.ofNat 64 s).toNat := BitVec.le_def
  have h2 : (BitVec.ofNat 64 s).toNat = s := by simp; omega
  rw [h1, h2]
private theorem not_uge_256_eq_decide {s : Nat} (hs : s ≤ 271) :
    (!(256#64).ule (BitVec.ofNat 64 s)) = decide (s < 256) := by
  rw [uge_256_eq_decide hs, Bool.eq_iff_iff]; simp
private def b44ExtPrefix (col : Nat) (f3_0 f3_1 f3_2 : KeccakState) (row inOff : Nat) : List ExtVal :=
  [.val (.int .w64 (BitVec.ofNat 64 col + 1#64)), .val (.int .w64 (BitVec.ofNat 64 row + 1#64))] ++
   (b41ExtArgs col f3_0 f3_1 f3_2 row inOff).drop 2 ++ [.val (.int .w64 (BitVec.ofNat 64 row))]
private def b79ExtArgs (col : Nat) (f3_0 f3_1 f3_2 : KeccakState) : List ExtVal :=
  [.val (.int .w64 (BitVec.ofNat 64 col + 1#64))] ++
  ((b41ExtArgs col f3_0 f3_1 f3_2 0 0).drop 2).take 29 ++
  ((b41ExtArgs col f3_0 f3_1 f3_2 0 0).drop 32)
private def b101ExtPrefix (col : Nat) (s2 : KeccakState) (inOff row : Nat) : List ExtVal :=
  [.val (.int .w64 (BitVec.ofNat 64 col + 1#64)), .ptr 0 inOff, .ptr 0 27899, .ptr 0 28152,
   .val (.int .w64 544#64), .val (.int .w64 256#64), .ptr 0 27888, .ptr 0 30032,
   .val (.v128 (dualLane s2 s2 9)), .ptr 0 29072, .val (.int .w64 (BitVec.ofNat 64 col)), .ptr 0 17424, .ptr 0 8464, .ptr 1 0,
   .val (.v128 (dualLane s2 s2 19)), .val (.v128 (dualLane s2 s2 0)), .val (.v128 (dualLane s2 s2 20)), .val (.v128 (dualLane s2 s2 23)),
   .val (.v128 (dualLane s2 s2 11)), .val (.v128 (dualLane s2 s2 22)), .val (.v128 (dualLane s2 s2 24)), .val (.v128 (dualLane s2 s2 12)),
   .val (.v128 (dualLane s2 s2 15)), .val (.v128 (dualLane s2 s2 16)), .val (.v128 (dualLane s2 s2 17)), .val (.v128 (dualLane s2 s2 7)),
   .val (.v128 (dualLane s2 s2 13)), .val (.v128 (dualLane s2 s2 21)), .val (.int .w64 (BitVec.ofNat 64 row)),
   .val (.v128 (dualLane s2 s2 1)),  .val (.v128 (dualLane s2 s2 5)),
   .val (.v128 (dualLane s2 s2 8)),  .val (.v128 (dualLane s2 s2 6)), .val (.v128 (dualLane s2 s2 14)),
   .val (.int .w64 (BitVec.ofNat 64 row + 1#64))]
private def b136ExtArgs (col : Nat) (s2 : KeccakState) : List ExtVal :=
  [.val (.int .w64 (BitVec.ofNat 64 col + 1#64))] ++
  ((b98ExtArgs col s2 0 0).drop 2).take 31
private def b139Args (ab0 rcAddr : BitVec 64) (col : Nat) : List Val :=
  [.int .w64 (BitVec.ofNat 64 col + 1#64), .int .w64 544#64, .int .w64 (ab0 + 27888#64),
   .int .w64 (ab0 + 30032#64), .int .w64 (ab0 + 29072#64), .int .w64 (BitVec.ofNat 64 col),
   .int .w64 (ab0 + 17424#64), .int .w64 (ab0 + 8464#64), .int .w64 rcAddr]
private def b83ExtArgs (col cnt0 : Nat) (s0 s1 s2 : KeccakState) : List ExtVal :=
  [.val (.int .w64 (BitVec.ofNat 64 col + 1#64)), .val (.int .w64 (BitVec.ofNat 64 cnt0))] ++
  (b84ExtArgs col s0 s1 s2).tail
private def rejHdrArgs (pref : List ExtVal) (dstOff chunkOff sampled chunksLeft : Nat) : List ExtVal :=
  pref ++ [ExtVal.val (.int .w64 (BitVec.ofNat 64 sampled)), .ptr 0 dstOff, .ptr 0 (chunkOff + 11), .val (.int .w64 (BitVec.ofNat 64 chunksLeft))]
private def rejAddArgs (pref : List ExtVal) (dstOff chunkOff sampled chunksLeft acc : Nat) : List ExtVal :=
  rejHdrArgs pref dstOff chunkOff sampled chunksLeft ++ [.val (.int .w64 (BitVec.ofNat 64 acc))]

/-- Unified chunk-loop proof for both initial (`b44/45/42/43 -> b40`, 21 chunks) and
    refill (`b101/102/99/100 -> b97`, 7 chunks) rejection-sampling loops. -/
private theorem rejChunkLoop_genKp_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {bHdr bBody bAdd bLatch bExit nChunks prefLen : Nat}
    {pref : List ExtVal} {rowBufOff dstOff : Nat} {rowBuf : List (BitVec 8)} (hPrefLen : pref.length = prefLen)
    (hPrefEx : extEnvAllExact pref = true)
    (hLadder : MlKemV5RejKeccak.checkRejNodes mlkemV5GenKp_l1 bAdd (rejExitEnv prefLen) (genKpRejNodes bBody prefLen) = true)
    (hRowBufBound : rowBufOff + 24 * nChunks ≤ 29968) (hDstBound : dstOff + 544 ≤ 29968)
    (hDisj : rowBufOff + 24 * nChunks ≤ dstOff ∨ dstOff + 544 ≤ rowBufOff)
    (hHdrStep : ∀ (chunkOff sampled chunksLeft : Nat) (stack : List (BitVec 8)), stack.length = 29968 → sampled ≤ 271 → (if 256 ≤ sampled then
        GenKpReach symAddr ab tls Stop rs bLatch
          ((rejHdrArgs pref dstOff chunkOff sampled chunksLeft).map (ExtVal.eval (basesKeccak (ab 0) (symAddr 3) 0))) stack
       else GenKpReach symAddr ab tls Stop rs bBody
          ((rejHdrArgs pref dstOff chunkOff sampled chunksLeft).map (ExtVal.eval (basesKeccak (ab 0) (symAddr 3) 0))) stack) →
      GenKpReach symAddr ab tls Stop rs bHdr
        ((rejHdrArgs pref dstOff chunkOff sampled chunksLeft).map (ExtVal.eval (basesKeccak (ab 0) (symAddr 3) 0))) stack)
    (hAddStep : ∀ (chunkOff sampled chunksLeft acc : Nat) (stack : List (BitVec 8)), stack.length = 29968 → GenKpReach symAddr ab tls Stop rs bLatch
        ((rejHdrArgs pref dstOff chunkOff (sampled + acc) chunksLeft).map (ExtVal.eval (basesKeccak (ab 0) (symAddr 3) 0))) stack →
      GenKpReach symAddr ab tls Stop rs bAdd
        ((rejAddArgs pref dstOff chunkOff sampled chunksLeft acc).map (ExtVal.eval (basesKeccak (ab 0) (symAddr 3) 0))) stack)
    (hLatchStep : ∀ (chunkOff sampled rem : Nat) (stack : List (BitVec 8)), stack.length = 29968 → rem < nChunks → (if rem = 0 then
        GenKpReach symAddr ab tls Stop rs bExit
          ((pref ++ [ExtVal.val (.int .w64 (BitVec.ofNat 64 sampled))]).map (ExtVal.eval (basesKeccak (ab 0) (symAddr 3) 0))) stack
       else GenKpReach symAddr ab tls Stop rs bHdr
          ((rejHdrArgs pref dstOff (chunkOff + 24) sampled rem).map (ExtVal.eval (basesKeccak (ab 0) (symAddr 3) 0))) stack) →
      GenKpReach symAddr ab tls Stop rs bLatch
        ((rejHdrArgs pref dstOff chunkOff sampled (rem + 1)).map (ExtVal.eval (basesKeccak (ab 0) (symAddr 3) 0))) stack) :
    ∀ (rem done sampled : Nat) (hws : List (BitVec 16)) (stack : List (BitVec 8)),
      done + (rem + 1) = nChunks → sampled ≤ 271 → hws.length = 272 → stack.length = 29968 →
      (stack.drop rowBufOff).take (24 * nChunks) = rowBuf → (stack.drop dstOff).take 544 = packHalfwordsLE hws →
      (∀ stack', stack'.length = 29968 →
        (∀ qOff qLen, keepOutside dstOff (dstOff + 544) qOff qLen = true → (stack'.drop qOff).take qLen = (stack.drop qOff).take qLen) →
        (stack'.drop dstOff).take 544 = packHalfwordsLE (rejChunksFoldFrom rowBuf done (rem + 1) sampled hws).2 →
        GenKpReach symAddr ab tls Stop rs bExit
          ((pref ++ [ExtVal.val (.int .w64 (BitVec.ofNat 64 (rejChunksFoldFrom rowBuf done (rem + 1) sampled hws).1))]).map
            (ExtVal.eval (basesKeccak (ab 0) (symAddr 3) 0))) stack') →
      GenKpReach symAddr ab tls Stop rs bHdr ((rejHdrArgs pref dstOff (rowBufOff + 24 * done) sampled (rem + 1)).map
          (ExtVal.eval (basesKeccak (ab 0) (symAddr 3) 0))) stack := by
  let _ := hPrefEx
  intro rem; induction rem with
  | zero =>
      intro done sampled hws stack hSum hSamp hHwsLen hLen hBuf hHws hNext
      have hChunkSlice : (stack.drop (rowBufOff + 24 * done)).take 24 = (rowBuf.drop (24 * done)).take 24 := by
        rw [← hBuf, List.drop_take, List.drop_drop, List.take_take]; congr 1; omega
      refine hHdrStep _ sampled 1 stack hLen hSamp ?_
      by_cases hGe : 256 ≤ sampled
      · simp only [hGe, ↓reduceIte]
        have hFold : rejChunksFoldFrom rowBuf done 1 sampled hws = (sampled, hws) := by
          simp [rejChunksFoldFrom, rejChunkStepPure, show ¬ (sampled < 256) by omega]
        rw [hFold] at hNext
        exact hLatchStep _ sampled 0 stack hLen (by omega) (hNext stack hLen (fun _ _ _ => rfl) hHws)
      · simp only [hGe, ↓reduceIte]
        have hLt : sampled < 256 := by omega
        rw [rejHdrArgs, List.map_append]
        generalize hBp : pref.map (ExtVal.eval (basesKeccak (ab 0) (symAddr 3) 0)) = bp
        have hMapLen : bp.length = prefLen := by rw [← hBp]; simp [hPrefLen]
        simp only [List.map_cons, List.map_nil, extVal_eval_ptr]; simp only [ExtVal.eval, basesKeccak]
        refine rejLadder_genKp_ok hLadder hMapLen (by omega) hDstBound (by omega) hLt hLen hChunkSlice hHwsLen hHws ?_
        intro st1 hLen1 hKeep1 hHws1; have hFold : rejChunksFoldFrom rowBuf done 1 sampled hws =
            (sampled + (parseRej12Chunk24 ((rowBuf.drop (24 * done)).take 24)).length,
             rejWriteCandidates hws sampled (parseRej12Chunk24 ((rowBuf.drop (24 * done)).take 24))) := by
          simp [rejChunksFoldFrom, rejChunkStepPure, hLt]
        rw [hFold] at hNext; have hAdd := hAddStep (rowBufOff + 24 * done) sampled 1
          (parseRej12Chunk24 ((rowBuf.drop (24 * done)).take 24)).length st1 hLen1
          (hLatchStep _ _ 0 st1 hLen1 (by omega) (hNext st1 hLen1 hKeep1 hHws1))
        rw [rejAddArgs, rejHdrArgs, List.append_assoc, List.map_append, hBp] at hAdd
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, extVal_eval_ptr] at hAdd; simp only [ExtVal.eval, basesKeccak] at hAdd; exact hAdd
  | succ rem' ih =>
      intro done sampled hws stack hSum hSamp hHwsLen hLen hBuf hHws hNext
      have hChunkSlice : (stack.drop (rowBufOff + 24 * done)).take 24 = (rowBuf.drop (24 * done)).take 24 := by
        rw [← hBuf, List.drop_take, List.drop_drop, List.take_take]; congr 1; omega
      let chunk := (rowBuf.drop (24 * done)).take 24
      have hFoldEq : rejChunksFoldFrom rowBuf done (rem' + 2) sampled hws = rejChunksFoldFrom rowBuf (done + 1) (rem' + 1)
            (rejChunkStepPure sampled hws chunk).1 (rejChunkStepPure sampled hws chunk).2 := rfl
      rw [hFoldEq] at hNext
      refine hHdrStep _ sampled (rem' + 2) stack hLen hSamp ?_
      by_cases hGe : 256 ≤ sampled
      · simp only [hGe, ↓reduceIte]
        have hStepEq : rejChunkStepPure sampled hws chunk = (sampled, hws) := by simp [rejChunkStepPure, show ¬ (sampled < 256) by omega]
        refine hLatchStep _ sampled (rem' + 1) stack hLen (by omega) ?_
        simp only [Nat.add_one_ne_zero, ↓reduceIte]
        rw [show rowBufOff + 24 * done + 24 = rowBufOff + 24 * (done + 1) by omega]; rw [hStepEq] at hNext
        exact ih (done + 1) sampled hws stack (by omega) hSamp hHwsLen hLen hBuf hHws hNext
      · simp only [hGe, ↓reduceIte]
        have hLt : sampled < 256 := by omega
        rw [rejHdrArgs, List.map_append]
        generalize hBp : pref.map (ExtVal.eval (basesKeccak (ab 0) (symAddr 3) 0)) = bp
        have hMapLen : bp.length = prefLen := by rw [← hBp]; simp [hPrefLen]
        simp only [List.map_cons, List.map_nil, extVal_eval_ptr]; simp only [ExtVal.eval, basesKeccak]
        refine rejLadder_genKp_ok hLadder hMapLen (by omega) hDstBound (by omega) hLt hLen hChunkSlice hHwsLen hHws ?_
        intro st1 hLen1 hKeep1 hHws1; have hStepEq : rejChunkStepPure sampled hws chunk =
            (sampled + (parseRej12Chunk24 chunk).length, rejWriteCandidates hws sampled (parseRej12Chunk24 chunk)) := by
          simp [rejChunkStepPure, hLt]
        have hBuf1 : (st1.drop rowBufOff).take (24 * nChunks) = rowBuf := by
          rw [hKeep1 rowBufOff (24 * nChunks) (by simp [keepOutside]; omega), hBuf]
        have hSamp1 : sampled + (parseRej12Chunk24 chunk).length ≤ 271 := by
          have := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24_length_le_16 chunk; omega
        have hL1 := hLatchStep (rowBufOff + 24 * done) (sampled + (parseRej12Chunk24 chunk).length) (rem' + 1) st1 hLen1 (by omega) (by
          simp only [Nat.add_one_ne_zero, ↓reduceIte]
          rw [show rowBufOff + 24 * done + 24 = rowBufOff + 24 * (done + 1) by omega]; rw [hStepEq] at hNext; dsimp only at hNext
          exact ih (done + 1) _ _ st1 (by omega) hSamp1 (by simp [hHwsLen]) hLen1 hBuf1 hHws1
            fun st2 hLen2 hKeep2 hHws2 => hNext st2 hLen2 (fun qOff qLen hQ => by rw [hKeep2 _ _ hQ, hKeep1 _ _ hQ]) hHws2)
        have hAdd := hAddStep (rowBufOff + 24 * done) sampled (rem' + 2) (parseRej12Chunk24 chunk).length st1 hLen1 hL1
        rw [rejAddArgs, rejHdrArgs, List.append_assoc, List.map_append, hBp] at hAdd
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, extVal_eval_ptr] at hAdd; simp only [ExtVal.eval, basesKeccak] at hAdd; exact hAdd
private theorem rej_hdr_step_of_ext {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {blk tb eb sampled : Nat} {sargs : List ExtVal} {stack : List (BitVec 8)}
    (hBlk : mlkemV5GenKp_l1.blocks[blk]? = some (genKpBlk blk))
    (hAlign : (ab 0).toNat % 16 = 0) (hLen : stack.length = 29968) (hSamp : sampled ≤ 271) (hEx : extEnvAllExact sargs = true)
    (hStep : stepExtCondBr ecfgGenKp symMapKeccakExt allocaMapGenKpExt (genKpBlk blk) sargs [stackExtBuf (ab 0) stack [], rcExtBuf (symAddr 3)] =
      some (.val (.bool ((256#64).ule (BitVec.ofNat 64 sampled))), tb, sargs, eb, sargs, [stackExtBuf (ab 0) stack [], rcExtBuf (symAddr 3)]))
    (hNext : if 256 ≤ sampled then GenKpReach symAddr ab tls Stop rs tb (sargs.map (ExtVal.eval (basesKeccak (ab 0) (symAddr 3) 0))) stack else
        GenKpReach symAddr ab tls Stop rs eb (sargs.map (ExtVal.eval (basesKeccak (ab 0) (symAddr 3) 0))) stack) :
    GenKpReach symAddr ab tls Stop rs blk (sargs.map (ExtVal.eval (basesKeccak (ab 0) (symAddr 3) 0))) stack := by
  refine bufReaches_condBr_ext_two (cond := decide (256 ≤ sampled)) rfl rfl hBlk hAlign rfl
    (stackExtBuf_matches hLen (fun _ _ _ h => by cases h) (fun _ _ h => by cases h))
    (by simp [hEx]) hStep
    (by simp [hEx])
    (by simp [hEx])
    rfl (by simp [ExtVal.eval, uge_256_eq_decide hSamp]) rfl rfl rfl ?_
  intro st' hLen' hM'; have hEq : st' = stack := extBuf_untouched_all hM' rfl rfl hLen hLen'; subst hEq; simpa only [decide_eq_true_eq] using hNext
private theorem rej_add_step_of_ext {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {blk nxt dstOff chunkOff sampled chunksLeft acc : Nat} {pref : List ExtVal} {stack : List (BitVec 8)}
    (hBlk : mlkemV5GenKp_l1.blocks[blk]? = some (genKpBlk blk))
    (hAlign : (ab 0).toNat % 16 = 0) (hLen : stack.length = 29968) (hEx : extEnvAllExact pref = true)
    (hStep : stepExtBr ecfgGenKp symMapKeccakExt allocaMapGenKpExt (genKpBlk blk) (rejAddArgs pref dstOff chunkOff sampled chunksLeft acc)
      [stackExtBuf (ab 0) stack [], rcExtBuf (symAddr 3)] =
      some (nxt, pref ++ [ExtVal.val (.int .w64 (BitVec.ofNat 64 acc + BitVec.ofNat 64 sampled)),
        .ptr 0 dstOff, .ptr 0 (chunkOff + 11), .val (.int .w64 (BitVec.ofNat 64 chunksLeft))],
        [stackExtBuf (ab 0) stack [], rcExtBuf (symAddr 3)]))
    (hNext : GenKpReach symAddr ab tls Stop rs nxt
      ((rejHdrArgs pref dstOff chunkOff (sampled + acc) chunksLeft).map (ExtVal.eval (basesKeccak (ab 0) (symAddr 3) 0))) stack) :
    GenKpReach symAddr ab tls Stop rs blk
      ((rejAddArgs pref dstOff chunkOff sampled chunksLeft acc).map (ExtVal.eval (basesKeccak (ab 0) (symAddr 3) 0))) stack := by
  have hEx0 : extEnvAllExact (rejAddArgs pref dstOff chunkOff sampled chunksLeft acc) = true := by
    simp [rejAddArgs, rejHdrArgs, extEnvAllExact_append, hEx, extEnvAllExact, extValIsExact]
  have hEx1 : extEnvAllExact (pref ++ [ExtVal.val (.int .w64 (BitVec.ofNat 64 acc + BitVec.ofNat 64 sampled)),
      .ptr 0 dstOff, .ptr 0 (chunkOff + 11), .val (.int .w64 (BitVec.ofNat 64 chunksLeft))]) = true := by
    simp [extEnvAllExact_append, hEx, extEnvAllExact, extValIsExact]
  refine bufReaches_br_ext_two rfl rfl hBlk hAlign rfl (stackExtBuf_matches hLen (fun _ _ _ h => by cases h) (fun _ _ h => by cases h))
    hEx0 hStep hEx1 rfl rfl rfl ?_
  intro st' hLen' hM'; have hEq : st' = stack := extBuf_untouched_all hM' rfl rfl hLen hLen'; subst hEq
  simpa only [rejHdrArgs, BitVec.add_comm, BitVec.ofNat_add] using hNext
private theorem rej_latch_step_of_ext {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {blk bExit bHdr dstOff chunkOff sampled rem : Nat} {pref : List ExtVal} {stack : List (BitVec 8)}
    (hBlk : mlkemV5GenKp_l1.blocks[blk]? = some (genKpBlk blk))
    (hAlign : (ab 0).toNat % 16 = 0) (hLen : stack.length = 29968) (hRem : rem < 21) (hEx : extEnvAllExact pref = true)
    (hStep : stepExtCondBr ecfgGenKp symMapKeccakExt allocaMapGenKpExt (genKpBlk blk) (rejHdrArgs pref dstOff chunkOff sampled (rem + 1))
      [stackExtBuf (ab 0) stack [], rcExtBuf (symAddr 3)] =
      some (.val (.bool (BitVec.ofNat 64 (rem + 1) - 1#64 == 0#64)), bExit, pref ++ [ExtVal.val (.int .w64 (BitVec.ofNat 64 sampled))],
        bHdr, pref ++ [ExtVal.val (.int .w64 (BitVec.ofNat 64 sampled)), .ptr 0 dstOff,
          .ptr 0 (chunkOff + 11 + 24), .val (.int .w64 (BitVec.ofNat 64 (rem + 1) - 1#64))],
        [stackExtBuf (ab 0) stack [], rcExtBuf (symAddr 3)]))
    (hNext : if rem = 0 then GenKpReach symAddr ab tls Stop rs bExit
          ((pref ++ [ExtVal.val (.int .w64 (BitVec.ofNat 64 sampled))]).map (ExtVal.eval (basesKeccak (ab 0) (symAddr 3) 0))) stack
      else GenKpReach symAddr ab tls Stop rs bHdr
          ((rejHdrArgs pref dstOff (chunkOff + 24) sampled rem).map (ExtVal.eval (basesKeccak (ab 0) (symAddr 3) 0))) stack) :
    GenKpReach symAddr ab tls Stop rs blk
      ((rejHdrArgs pref dstOff chunkOff sampled (rem + 1)).map (ExtVal.eval (basesKeccak (ab 0) (symAddr 3) 0))) stack := by
  have hSubEq : BitVec.ofNat 64 (rem + 1) - 1#64 = BitVec.ofNat 64 rem := by apply BitVec.eq_of_toNat_eq; simp; omega
  have hCondEq : (BitVec.ofNat 64 (rem + 1) - 1#64 == 0#64) = decide (rem = 0) := by
    rw [hSubEq, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]; constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; subst h; rfl
  have hEx0 : extEnvAllExact (rejHdrArgs pref dstOff chunkOff sampled (rem + 1)) = true := by
    simp [rejHdrArgs, extEnvAllExact_append, hEx, extEnvAllExact, extValIsExact]
  have hExT : extEnvAllExact (pref ++ [ExtVal.val (.int .w64 (BitVec.ofNat 64 sampled))]) = true := by
    simp [extEnvAllExact_append, hEx, extEnvAllExact, extValIsExact]
  have hExE : extEnvAllExact (pref ++ [ExtVal.val (.int .w64 (BitVec.ofNat 64 sampled)), .ptr 0 dstOff,
      .ptr 0 (chunkOff + 11 + 24), .val (.int .w64 (BitVec.ofNat 64 (rem + 1) - 1#64))]) = true := by
    simp [extEnvAllExact_append, hEx, extEnvAllExact, extValIsExact]
  refine bufReaches_condBr_ext_two (cond := decide (rem = 0)) rfl rfl hBlk hAlign rfl
    (stackExtBuf_matches hLen (fun _ _ _ h => by cases h) (fun _ _ h => by cases h))
    hEx0 hStep hExT hExE rfl (by simp [ExtVal.eval, hCondEq]) rfl rfl rfl ?_
  intro st' hLen' hM'; have hEq : st' = stack := extBuf_untouched_all hM' rfl rfl hLen hLen'; subst hEq
  by_cases hZ : rem = 0
  · simp only [hZ, decide_true, ↓reduceIte] at hNext ⊢; exact hNext
  · simp only [hZ, decide_false, Bool.false_eq_true, ↓reduceIte] at hNext ⊢
    simpa only [rejHdrArgs, hSubEq, show chunkOff + 11 + 24 = chunkOff + 24 + 11 by omega] using hNext
private def keepRejLoops (qOff qLen : Nat) : Bool := keepOutside 17424 19056 qOff qLen && keepOutside 29072 29096 qOff qLen

set_option maxRecDepth 4096 in
private theorem initRejRowLoop_b41_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {col : Nat} {f3_0 f3_1 f3_2 : KeccakState}
    {buf0 buf1 buf2 : List (BitVec 8)} {s0 s1 s2 : Nat} {hws0 hws1 hws2 : List (BitVec 16)} {stack : List (BitVec 8)}
    (hAlign : (ab 0).toNat % 16 = 0) (_hBuf0Len : buf0.length = 504) (_hBuf1Len : buf1.length = 504) (_hBuf2Len : buf2.length = 504)
    (hS0 : s0 ≤ 271) (hS1 : s1 ≤ 271) (hS2 : s2 ≤ 271)
    (hHws0Len : hws0.length = 272) (hHws1Len : hws1.length = 272) (hHws2Len : hws2.length = 272) (hLen : stack.length = 29968)
    (hCnt0 : (stack.drop 29072).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 s0)))
    (hCnt1 : (stack.drop 29080).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 s1)))
    (hCnt2 : (stack.drop 29088).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 s2)))
    (hBuf0 : (stack.drop 10032).take 504 = buf0) (hBuf1 : (stack.drop 10536).take 504 = buf1)
    (hBuf2 : (stack.drop 11040).take 504 = buf2) (hHws0 : (stack.drop 17424).take 544 = packHalfwordsLE hws0)
    (hHws1 : (stack.drop 17968).take 544 = packHalfwordsLE hws1) (hHws2 : (stack.drop 18512).take 544 = packHalfwordsLE hws2)
    (hNext : ∀ st', st'.length = 29968 → (∀ qOff qLen, keepRejLoops qOff qLen = true → (st'.drop qOff).take qLen = (stack.drop qOff).take qLen) →
      (st'.drop 17424).take 544 = packHalfwordsLE (rejChunksFoldPure buf0 21 s0 hws0).2 →
      (st'.drop 17968).take 544 = packHalfwordsLE (rejChunksFoldPure buf1 21 s1 hws1).2 →
      (st'.drop 18512).take 544 = packHalfwordsLE (rejChunksFoldPure buf2 21 s2 hws2).2 →
      (st'.drop 29072).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (rejChunksFoldPure buf0 21 s0 hws0).1)) →
      (st'.drop 29080).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (rejChunksFoldPure buf1 21 s1 hws1).1)) →
      (st'.drop 29088).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (rejChunksFoldPure buf2 21 s2 hws2).1)) →
      GenKpReach symAddr ab tls Stop rs 79 ((b79ExtArgs col f3_0 f3_1 f3_2).map (ExtVal.eval (basesKeccak (ab 0) (symAddr 3) 0))) st') :
    GenKpReach symAddr ab tls Stop rs 41 (b41Args (ab 0) (symAddr 3) col f3_0 f3_1 f3_2 0 (ab 0 + 10043#64)) stack := by
  let bases := basesKeccak (ab 0) (symAddr 3) 0
  have hRowStep : ∀ (r : Fin 3) (rowBuf : List (BitVec 8)) (sampled : Nat) (hws : List (BitVec 16)) (st : List (BitVec 8)),
      sampled ≤ 271 → hws.length = 272 → st.length = 29968 →
      (st.drop (29072 + 8 * r.1)).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 sampled)) →
      (st.drop (10032 + 504 * r.1)).take 504 = rowBuf → (st.drop (17424 + 544 * r.1)).take 544 = packHalfwordsLE hws →
      (∀ st', st'.length = 29968 → (∀ qOff qLen, (keepOutside (17424 + 544 * r.1) (17424 + 544 * r.1 + 544) qOff qLen &&
          keepOutside (29072 + 8 * r.1) (29072 + 8 * r.1 + 8) qOff qLen) = true →
          (st'.drop qOff).take qLen = (st.drop qOff).take qLen) →
        (st'.drop (17424 + 544 * r.1)).take 544 = packHalfwordsLE (rejChunksFoldPure rowBuf 21 sampled hws).2 →
        (st'.drop (29072 + 8 * r.1)).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (rejChunksFoldPure rowBuf 21 sampled hws).1)) →
        if r.1 = 2 then GenKpReach symAddr ab tls Stop rs 79 ((b79ExtArgs col f3_0 f3_1 f3_2).map (ExtVal.eval bases)) st'
        else
          GenKpReach symAddr ab tls Stop rs 41 ((b41ExtArgs col f3_0 f3_1 f3_2 (r.1 + 1) (10043 + 504 * (r.1 + 1))).map (ExtVal.eval bases)) st') →
      GenKpReach symAddr ab tls Stop rs 41 ((b41ExtArgs col f3_0 f3_1 f3_2 r.1 (10043 + 504 * r.1)).map (ExtVal.eval bases)) st := by
    intro ⟨rv, hrv⟩ rowBuf sampled hws st hSamp hHL hL hCnt hBuf hHws hN
    have hLoop : ∀ (rIdx inOff dstOff rowBufOff : Nat) (hD : rowBufOff + 504 ≤ 29968) (hB : dstOff + 544 ≤ 29968)
        (hDj : rowBufOff + 504 ≤ dstOff ∨ dstOff + 544 ≤ rowBufOff),
        (st.drop rowBufOff).take 504 = rowBuf → (st.drop dstOff).take 544 = packHalfwordsLE hws →
        (∀ st1, st1.length = 29968 →
          (∀ qOff qLen, keepOutside dstOff (dstOff + 544) qOff qLen = true → (st1.drop qOff).take qLen = (st.drop qOff).take qLen) →
          (st1.drop dstOff).take 544 = packHalfwordsLE (rejChunksFoldPure rowBuf 21 sampled hws).2 →
          GenKpReach symAddr ab tls Stop rs 40
            ((b44ExtPrefix col f3_0 f3_1 f3_2 rIdx inOff ++ [ExtVal.val (.int .w64 (BitVec.ofNat 64 (rejChunksFoldPure rowBuf 21 sampled hws).1))]).map
              (ExtVal.eval bases)) st1) →
        GenKpReach symAddr ab tls Stop rs 44
          ((rejHdrArgs (b44ExtPrefix col f3_0 f3_1 f3_2 rIdx inOff) dstOff rowBufOff sampled 21).map (ExtVal.eval bases)) st := by
      intro rIdx inOff dstOff rowBufOff hD hB hDj hBf hHw hC
      refine rejChunkLoop_genKp_ok (bHdr := 44) (bBody := 45) (bAdd := 42) (bLatch := 43) (bExit := 40)
        (nChunks := 21) (prefLen := 38) (pref := b44ExtPrefix col f3_0 f3_1 f3_2 rIdx inOff)
        (rowBufOff := rowBufOff) (dstOff := dstOff) (rowBuf := rowBuf)
        rfl rfl checkRejLadder1_ok hD hB hDj
        (fun co sa cl s hLs hSs hNx => rej_hdr_step_of_ext rfl hAlign hLs hSs rfl (by dsimp only [b44ExtPrefix, rejHdrArgs]; solve_ext_step) hNx)
        (fun co sa cl ac s hLs hNx => rej_add_step_of_ext rfl hAlign hLs rfl (by dsimp only [b44ExtPrefix, rejAddArgs, rejHdrArgs]; solve_ext_step) hNx)
        (fun co sa rm s hLs hRm hNx => rej_latch_step_of_ext rfl hAlign hLs hRm rfl (by dsimp only [b44ExtPrefix, rejHdrArgs]; solve_ext_step) hNx)
        20 0 sampled hws st rfl hSamp hHL hL hBf hHw
        fun st1 hL1 hK1 hH1 => by rw [rejChunksFoldFrom_zero] at hH1 ⊢; exact hC st1 hL1 hK1 hH1
    let rIdx := rv
    let offCnt := 29072 + 8 * rv
    let offDst := 17424 + 544 * rv
    let offBuf := 10032 + 504 * rv
    let offIn := 10043 + 504 * rv
    let condEnd := decide (rv = 2)
    rcases (show rv = 0 ∨ rv = 1 ∨ rv = 2 by omega) with rfl | rfl | rfl <;> (
        dsimp only [rIdx, offCnt, offDst, offBuf, offIn, condEnd] at hCnt hBuf hHws hN ⊢
        let eb0 := stackExtBuf (ab 0) st [(offCnt, .w64, .val (.int .w64 (BitVec.ofNat 64 sampled)))]
        have hEb0 : eb0.Matches bases (.init (ab 0) .full st) := stackExtBuf_matches hL (fun o w ev hm => by
            simp at hm; rcases hm with ⟨rfl, rfl, rfl⟩; exact extBuf_slot64_of_slice (by decide) hCnt) (fun _ _ h => by cases h)
        have hS41 : stepExtBr ecfgGenKp symMapKeccakExt allocaMapGenKpExt (genKpBlk 41) (b41ExtArgs col f3_0 f3_1 f3_2 rIdx offIn) [eb0, rcExtBuf (symAddr 3)] = stepExtBr ecfgGenKp symMapKeccakExt allocaMapGenKpExt (genKpBlk 41) (b41ExtArgs col f3_0 f3_1 f3_2 rIdx offIn) [eb0, rcExtBuf (symAddr 3)] := rfl
        reduce_ext_rhs hS41
        refine bufReaches_br_ext_two (eb0 := eb0) rfl rfl rfl hAlign rfl hEb0 rfl hS41 rfl rfl rfl rfl fun st0 hL0 hM0 => ?_
        have hEq0 : st0 = st := extBuf_untouched_all hM0 rfl rfl hL hL0; subst hEq0
        refine hLoop rIdx offIn offDst offBuf (by decide) (by decide) (Or.inl (by decide)) hBuf hHws fun st1 hL1 hK1 hH1 => ?_
        let eb1 := stackExtBuf (ab 0) st1 []
        have hS40 : stepExtCondBr ecfgGenKp symMapKeccakExt allocaMapGenKpExt (genKpBlk 40)
            (b44ExtPrefix col f3_0 f3_1 f3_2 rIdx offIn ++ [ExtVal.val (.int .w64 (BitVec.ofNat 64 (rejChunksFoldPure rowBuf 21 sampled hws).1))])
            [eb1, rcExtBuf (symAddr 3)] =
            stepExtCondBr ecfgGenKp symMapKeccakExt allocaMapGenKpExt (genKpBlk 40)
            (b44ExtPrefix col f3_0 f3_1 f3_2 rIdx offIn ++ [ExtVal.val (.int .w64 (BitVec.ofNat 64 (rejChunksFoldPure rowBuf 21 sampled hws).1))])
            [eb1, rcExtBuf (symAddr 3)] := rfl
        reduce_ext_rhs hS40
        refine bufReaches_condBr_ext_two (eb0 := eb1) (cond := condEnd) rfl rfl rfl hAlign rfl
          (stackExtBuf_matches hL1 (fun _ _ _ h => by cases h) (fun _ _ h => by cases h))
          rfl hS40 rfl rfl rfl (by simp [ExtVal.eval, evalCorePureOp, evalCmpPred, evalBinOp, argAt, Val.asInt]; decide) rfl rfl rfl fun st2 hL2 hM2 => ?_
        have hK2 := extBuf_untouched_range (lo := offCnt) (hi := offCnt + 8) hM2 rfl rfl
        refine hN st2 hL2 (fun qOff qLen hQ => by simp only [Bool.and_eq_true] at hQ; rw [hK2 _ _ hQ.2, hK1 _ _ hQ.1])
          (by rw [hK2 _ 544 (by decide)]; exact hH1) (hM2.get_slot64 rfl).2)
  have hEntry : (b41ExtArgs col f3_0 f3_1 f3_2 0 10043).map (ExtVal.eval bases) = b41Args (ab 0) (symAddr 3) col f3_0 f3_1 f3_2 0 (ab 0 + 10043#64) := rfl
  rw [← hEntry]
  refine hRowStep ⟨0, by decide⟩ buf0 s0 hws0 stack hS0 hHws0Len hLen hCnt0 hBuf0 hHws0 fun st1 hL1 hK1 hH0_1 hC0_1 => ?_
  refine hRowStep ⟨1, by decide⟩ buf1 s1 hws1 st1 hS1 hHws1Len hL1 (by dsimp only; rw [hK1 29080 8 (by decide)]; exact hCnt1)
    (by dsimp only; rw [hK1 10536 504 (by decide)]; exact hBuf1)
    (by dsimp only; rw [hK1 17968 544 (by decide)]; exact hHws1) fun st2 hL2 hK2 hH1_2 hC1_2 => ?_
  refine hRowStep ⟨2, by decide⟩ buf2 s2 hws2 st2 hS2 hHws2Len hL2
    (by dsimp only; rw [hK2 29088 8 (by decide), hK1 29088 8 (by decide)]; exact hCnt2)
    (by dsimp only; rw [hK2 11040 504 (by decide), hK1 11040 504 (by decide)]; exact hBuf2)
    (by dsimp only; rw [hK2 18512 544 (by decide), hK1 18512 544 (by decide)]; exact hHws2) fun st3 hL3 hK3 hH2_3 hC2_3 => ?_
  refine hNext st3 hL3 ?_
    (by dsimp only at hH0_1 ⊢; rw [hK3 17424 544 (by decide), hK2 17424 544 (by decide)]; exact hH0_1)
    (by dsimp only at hH1_2 ⊢; rw [hK3 17968 544 (by decide)]; exact hH1_2) hH2_3
    (by dsimp only at hC0_1 ⊢; rw [hK3 29072 8 (by decide), hK2 29072 8 (by decide)]; exact hC0_1)
    (by dsimp only at hC1_2 ⊢; rw [hK3 29080 8 (by decide)]; exact hC1_2) hC2_3
  intro qOff qLen hQ; simp only [keepRejLoops, keepOutside, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hQ
  rw [hK3 qOff qLen (by simp only [keepOutside, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]; omega),
      hK2 qOff qLen (by simp only [keepOutside, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]; omega),
      hK1 qOff qLen (by simp only [keepOutside, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]; omega)]

set_option maxRecDepth 4096 in
private theorem refillRejRowLoop_b98_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {col : Nat} {s2 : KeccakState}
    {buf0 buf1 buf2 : List (BitVec 8)} {s0 s1 s2_c : Nat} {hws0 hws1 hws2 : List (BitVec 16)} {stack : List (BitVec 8)}
    (hAlign : (ab 0).toNat % 16 = 0) (_hBuf0Len : buf0.length = 168) (_hBuf1Len : buf1.length = 168) (_hBuf2Len : buf2.length = 168)
    (hS0 : s0 ≤ 271) (hS1 : s1 ≤ 271) (hS2 : s2_c ≤ 271)
    (hHws0Len : hws0.length = 272) (hHws1Len : hws1.length = 272) (hHws2Len : hws2.length = 272) (hLen : stack.length = 29968)
    (hCnt0 : (stack.drop 29072).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 s0)))
    (hCnt1 : (stack.drop 29080).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 s1)))
    (hCnt2 : (stack.drop 29088).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 s2_c)))
    (hBuf0 : (stack.drop 27888).take 168 = buf0) (hBuf1 : (stack.drop 28056).take 168 = buf1)
    (hBuf2 : (stack.drop 28224).take 168 = buf2) (hHws0 : (stack.drop 17424).take 544 = packHalfwordsLE hws0)
    (hHws1 : (stack.drop 17968).take 544 = packHalfwordsLE hws1) (hHws2 : (stack.drop 18512).take 544 = packHalfwordsLE hws2)
    (hNext : ∀ st', st'.length = 29968 → (∀ qOff qLen, keepRejLoops qOff qLen = true → (st'.drop qOff).take qLen = (stack.drop qOff).take qLen) →
      (st'.drop 17424).take 544 = packHalfwordsLE (rejChunksFoldPure buf0 7 s0 hws0).2 →
      (st'.drop 17968).take 544 = packHalfwordsLE (rejChunksFoldPure buf1 7 s1 hws1).2 →
      (st'.drop 18512).take 544 = packHalfwordsLE (rejChunksFoldPure buf2 7 s2_c hws2).2 →
      (st'.drop 29072).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (rejChunksFoldPure buf0 7 s0 hws0).1)) →
      (st'.drop 29080).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (rejChunksFoldPure buf1 7 s1 hws1).1)) →
      (st'.drop 29088).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (rejChunksFoldPure buf2 7 s2_c hws2).1)) →
      GenKpReach symAddr ab tls Stop rs 136 ((b136ExtArgs col s2).map (ExtVal.eval (basesKeccak (ab 0) (symAddr 3) 0))) st') :
    GenKpReach symAddr ab tls Stop rs 98 (b98Args (ab 0) (symAddr 3) col s2 0) stack := by
  let bases := basesKeccak (ab 0) (symAddr 3) 0
  have hRowStep : ∀ (r : Fin 3) (rowBuf : List (BitVec 8)) (sampled : Nat) (hws : List (BitVec 16)) (st : List (BitVec 8)),
      sampled ≤ 271 → hws.length = 272 → st.length = 29968 →
      (st.drop (29072 + 8 * r.1)).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 sampled)) →
      (st.drop (27888 + 168 * r.1)).take 168 = rowBuf → (st.drop (17424 + 544 * r.1)).take 544 = packHalfwordsLE hws →
      (∀ st', st'.length = 29968 → (∀ qOff qLen, (keepOutside (17424 + 544 * r.1) (17424 + 544 * r.1 + 544) qOff qLen &&
          keepOutside (29072 + 8 * r.1) (29072 + 8 * r.1 + 8) qOff qLen) = true →
          (st'.drop qOff).take qLen = (st.drop qOff).take qLen) →
        (st'.drop (17424 + 544 * r.1)).take 544 = packHalfwordsLE (rejChunksFoldPure rowBuf 7 sampled hws).2 →
        (st'.drop (29072 + 8 * r.1)).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (rejChunksFoldPure rowBuf 7 sampled hws).1)) →
        if r.1 = 2 then GenKpReach symAddr ab tls Stop rs 136 ((b136ExtArgs col s2).map (ExtVal.eval bases)) st'
        else GenKpReach symAddr ab tls Stop rs 98 ((b98ExtArgs col s2 (27899 + 168 * (r.1 + 1)) (r.1 + 1)).map (ExtVal.eval bases)) st') →
      GenKpReach symAddr ab tls Stop rs 98 ((b98ExtArgs col s2 (27899 + 168 * r.1) r.1).map (ExtVal.eval bases)) st := by
    intro ⟨rv, hrv⟩ rowBuf sampled hws st hSamp hHL hL hCnt hBuf hHws hN
    have hLoop : ∀ (rIdx inOff dstOff rowBufOff : Nat) (hD : rowBufOff + 168 ≤ 29968) (hB : dstOff + 544 ≤ 29968)
        (hDj : rowBufOff + 168 ≤ dstOff ∨ dstOff + 544 ≤ rowBufOff),
        (st.drop rowBufOff).take 168 = rowBuf → (st.drop dstOff).take 544 = packHalfwordsLE hws →
        (∀ st1, st1.length = 29968 →
          (∀ qOff qLen, keepOutside dstOff (dstOff + 544) qOff qLen = true → (st1.drop qOff).take qLen = (st.drop qOff).take qLen) →
          (st1.drop dstOff).take 544 = packHalfwordsLE (rejChunksFoldPure rowBuf 7 sampled hws).2 →
          GenKpReach symAddr ab tls Stop rs 97
            ((b101ExtPrefix col s2 inOff rIdx ++ [ExtVal.val (.int .w64 (BitVec.ofNat 64 (rejChunksFoldPure rowBuf 7 sampled hws).1))]).map
              (ExtVal.eval bases)) st1) →
        GenKpReach symAddr ab tls Stop rs 101
          ((rejHdrArgs (b101ExtPrefix col s2 inOff rIdx) dstOff rowBufOff sampled 7).map (ExtVal.eval bases)) st := by
      intro rIdx inOff dstOff rowBufOff hD hB hDj hBf hHw hC
      refine rejChunkLoop_genKp_ok (bHdr := 101) (bBody := 102) (bAdd := 99) (bLatch := 100) (bExit := 97)
        (nChunks := 7) (prefLen := 35) (pref := b101ExtPrefix col s2 inOff rIdx)
        (rowBufOff := rowBufOff) (dstOff := dstOff) (rowBuf := rowBuf)
        rfl rfl checkRejLadder2_ok hD hB hDj
        (fun co sa cl s hLs hSs hNx => rej_hdr_step_of_ext rfl hAlign hLs hSs rfl (by dsimp only [b101ExtPrefix, rejHdrArgs]; solve_ext_step) hNx)
        (fun co sa cl ac s hLs hNx => rej_add_step_of_ext rfl hAlign hLs rfl (by dsimp only [b101ExtPrefix, rejAddArgs, rejHdrArgs]; solve_ext_step) hNx)
        (fun co sa rm s hLs hRm hNx => rej_latch_step_of_ext rfl hAlign hLs (by omega) rfl (by dsimp only [b101ExtPrefix, rejHdrArgs]; solve_ext_step) hNx)
        6 0 sampled hws st rfl hSamp hHL hL hBf hHw
        fun st1 hL1 hK1 hH1 => by rw [rejChunksFoldFrom_zero] at hH1 ⊢; exact hC st1 hL1 hK1 hH1
    let rIdx := rv
    let offCnt := 29072 + 8 * rv
    let offDst := 17424 + 544 * rv
    let offBuf := 27888 + 168 * rv
    let offIn := 27899 + 168 * rv
    let condEnd := decide (rv = 2)
    rcases (show rv = 0 ∨ rv = 1 ∨ rv = 2 by omega) with rfl | rfl | rfl <;> (
        dsimp only [rIdx, offCnt, offDst, offBuf, offIn, condEnd] at hCnt hBuf hHws hN ⊢
        let eb0 := stackExtBuf (ab 0) st [(offCnt, .w64, .val (.int .w64 (BitVec.ofNat 64 sampled)))]
        have hEb0 : eb0.Matches bases (.init (ab 0) .full st) := stackExtBuf_matches hL (fun o w ev hm => by
            simp at hm; rcases hm with ⟨rfl, rfl, rfl⟩; exact extBuf_slot64_of_slice (by decide) hCnt) (fun _ _ h => by cases h)
        have hS98 : stepExtBr ecfgGenKp symMapKeccakExt allocaMapGenKpExt (genKpBlk 98) (b98ExtArgs col s2 offIn rIdx) [eb0, rcExtBuf (symAddr 3)] = stepExtBr ecfgGenKp symMapKeccakExt allocaMapGenKpExt (genKpBlk 98) (b98ExtArgs col s2 offIn rIdx) [eb0, rcExtBuf (symAddr 3)] := rfl
        reduce_ext_rhs hS98
        refine bufReaches_br_ext_two (eb0 := eb0) rfl rfl rfl hAlign rfl hEb0 rfl hS98 rfl rfl rfl rfl fun st0 hL0 hM0 => ?_
        have hEq0 : st0 = st := extBuf_untouched_all hM0 rfl rfl hL hL0; subst hEq0
        refine hLoop rIdx offIn offDst offBuf (by decide) (by decide) (Or.inr (by decide)) hBuf hHws fun st1 hL1 hK1 hH1 => ?_
        let eb1 := stackExtBuf (ab 0) st1 []
        have hS97 : stepExtCondBr ecfgGenKp symMapKeccakExt allocaMapGenKpExt (genKpBlk 97)
            (b101ExtPrefix col s2 offIn rIdx ++ [ExtVal.val (.int .w64 (BitVec.ofNat 64 (rejChunksFoldPure rowBuf 7 sampled hws).1))])
            [eb1, rcExtBuf (symAddr 3)] =
            stepExtCondBr ecfgGenKp symMapKeccakExt allocaMapGenKpExt (genKpBlk 97)
            (b101ExtPrefix col s2 offIn rIdx ++ [ExtVal.val (.int .w64 (BitVec.ofNat 64 (rejChunksFoldPure rowBuf 7 sampled hws).1))])
            [eb1, rcExtBuf (symAddr 3)] := rfl
        reduce_ext_rhs hS97
        refine bufReaches_condBr_ext_two (eb0 := eb1) (cond := condEnd) rfl rfl rfl hAlign rfl
          (stackExtBuf_matches hL1 (fun _ _ _ h => by cases h) (fun _ _ h => by cases h))
          rfl hS97 rfl rfl rfl (by simp [ExtVal.eval, evalCorePureOp, evalCmpPred, evalBinOp, argAt, Val.asInt]; decide) rfl rfl rfl fun st2 hL2 hM2 => ?_
        have hK2 := extBuf_untouched_range (lo := offCnt) (hi := offCnt + 8) hM2 rfl rfl
        refine hN st2 hL2 (fun qOff qLen hQ => by simp only [Bool.and_eq_true] at hQ; rw [hK2 _ _ hQ.2, hK1 _ _ hQ.1])
          (by rw [hK2 _ 544 (by decide)]; exact hH1) (hM2.get_slot64 rfl).2)
  have hEntry : (b98ExtArgs col s2 27899 0).map (ExtVal.eval bases) = b98Args (ab 0) (symAddr 3) col s2 0 := rfl; rw [← hEntry]
  refine hRowStep ⟨0, by decide⟩ buf0 s0 hws0 stack hS0 hHws0Len hLen hCnt0 hBuf0 hHws0 fun st1 hL1 hK1 hH0_1 hC0_1 => ?_
  refine hRowStep ⟨1, by decide⟩ buf1 s1 hws1 st1 hS1 hHws1Len hL1 (by dsimp only; rw [hK1 29080 8 (by decide)]; exact hCnt1)
    (by dsimp only; rw [hK1 28056 168 (by decide)]; exact hBuf1)
    (by dsimp only; rw [hK1 17968 544 (by decide)]; exact hHws1) fun st2 hL2 hK2 hH1_2 hC1_2 => ?_
  refine hRowStep ⟨2, by decide⟩ buf2 s2_c hws2 st2 hS2 hHws2Len hL2
    (by dsimp only; rw [hK2 29088 8 (by decide), hK1 29088 8 (by decide)]; exact hCnt2)
    (by dsimp only; rw [hK2 28224 168 (by decide), hK1 28224 168 (by decide)]; exact hBuf2)
    (by dsimp only; rw [hK2 18512 544 (by decide), hK1 18512 544 (by decide)]; exact hHws2) fun st3 hL3 hK3 hH2_3 hC2_3 => ?_
  refine hNext st3 hL3 ?_
    (by dsimp only at hH0_1 ⊢; rw [hK3 17424 544 (by decide), hK2 17424 544 (by decide)]; exact hH0_1)
    (by dsimp only at hH1_2 ⊢; rw [hK3 17968 544 (by decide)]; exact hH1_2) hH2_3
    (by dsimp only at hC0_1 ⊢; rw [hK3 29072 8 (by decide), hK2 29072 8 (by decide)]; exact hC0_1)
    (by dsimp only at hC1_2 ⊢; rw [hK3 29080 8 (by decide)]; exact hC1_2) hC2_3
  intro qOff qLen hQ; simp only [keepRejLoops, keepOutside, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hQ
  rw [hK3 qOff qLen (by simp only [keepOutside, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]; omega),
      hK2 qOff qLen (by simp only [keepOutside, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]; omega),
      hK1 qOff qLen (by simp only [keepOutside, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]; omega)]
private theorem b83_step_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {col cnt0 : Nat} {s0 s1 s2 : KeccakState} {stack : List (BitVec 8)}
    (hAlign : (ab 0).toNat % 16 = 0) (hCnt0 : cnt0 ≤ 271) (hLen : stack.length = 29968)
    (hNext : if 256 ≤ cnt0 then GenKpReach symAddr ab tls Stop rs 139 (b139Args (ab 0) (symAddr 3) col) stack else
        GenKpReach symAddr ab tls Stop rs 84 (b84Args (ab 0) (symAddr 3) col s0 s1 s2) stack) :
    GenKpReach symAddr ab tls Stop rs 83 ((b83ExtArgs col cnt0 s0 s1 s2).map (ExtVal.eval (basesKeccak (ab 0) (symAddr 3) 0))) stack := by
  have hS83 : stepExtCondBr ecfgGenKp symMapKeccakExt allocaMapGenKpExt (genKpBlk 83) (b83ExtArgs col cnt0 s0 s1 s2) [stackExtBuf (ab 0) stack [], rcExtBuf (symAddr 3)] = stepExtCondBr ecfgGenKp symMapKeccakExt allocaMapGenKpExt (genKpBlk 83) (b83ExtArgs col cnt0 s0 s1 s2) [stackExtBuf (ab 0) stack [], rcExtBuf (symAddr 3)] := rfl
  reduce_ext_rhs hS83
  refine bufReaches_condBr_ext_two (eb0 := stackExtBuf (ab 0) stack []) (cond := decide (256 ≤ cnt0)) rfl rfl rfl hAlign rfl
    (stackExtBuf_matches hLen (fun _ _ _ h => by cases h) (fun _ _ h => by cases h))
    rfl hS83 rfl rfl rfl (by simp [ExtVal.eval, evalCorePureOp, evalCmpPred, evalBinOp, argAt, Val.asInt, gt_255_eq_decide hCnt0]) rfl rfl rfl fun st' hLen' hM' => ?_
  have hEq : st' = stack := extBuf_untouched_all hM' rfl rfl hLen hLen'; subst hEq
  by_cases hGe : 256 ≤ cnt0
  · simp only [hGe, decide_true, ↓reduceIte] at hNext ⊢
    convert hNext using 2; dsimp only [b139Args, List.map, ExtVal.eval, basesKeccak]; rfl
  · simp only [hGe, decide_false, Bool.false_eq_true, ↓reduceIte] at hNext ⊢
    convert hNext using 2; dsimp only [b84Args, b84ExtArgs, List.map, ExtVal.eval, basesKeccak]
private theorem b79_b83_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {col s0 s1 s2 : Nat} {f3_0 f3_1 f3_2 : KeccakState} {stack : List (BitVec 8)} (hAlign : (ab 0).toNat % 16 = 0)
    (hS0 : s0 ≤ 271) (hS1 : s1 ≤ 271) (hS2 : s2 ≤ 271) (hLen : stack.length = 29968)
    (hCnt0 : (stack.drop 29072).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 s0)))
    (hCnt1 : (stack.drop 29080).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 s1)))
    (hCnt2 : (stack.drop 29088).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 s2)))
    (hB79 : StackSlots16 stack (b79ExtraSlots f3_0 f3_1 f3_2))
    (hNext : ∀ st', st'.length = 29968 →
      (∀ qOff qLen, keepOutside 29072 29096 qOff qLen = true → (st'.drop qOff).take qLen = (stack.drop qOff).take qLen) →
      (st'.drop 29072).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (clampSampled s0))) →
      (st'.drop 29080).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (clampSampled s1))) →
      (st'.drop 29088).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (clampSampled s2))) →
      if 256 ≤ s0 ∧ 256 ≤ s1 ∧ 256 ≤ s2 then GenKpReach symAddr ab tls Stop rs 139 (b139Args (ab 0) (symAddr 3) col) st'
      else GenKpReach symAddr ab tls Stop rs 84 (b84Args (ab 0) (symAddr 3) col f3_0 f3_1 f3_2) st') :
    GenKpReach symAddr ab tls Stop rs 79 ((b79ExtArgs col f3_0 f3_1 f3_2).map (ExtVal.eval (basesKeccak (ab 0) (symAddr 3) 0))) stack := by
  let bases := basesKeccak (ab 0) (symAddr 3) 0
  let rd79 : Nat → MemW → Nat → Option ExtVal
    | 0, .w64, 29072 => some (.val (.int .w64 (BitVec.ofNat 64 s0)))
    | 0, .w64, 29080 => some (.val (.int .w64 (BitVec.ofNat 64 s1)))
    | 0, .w64, 29088 => some (.val (.int .w64 (BitVec.ofNat 64 s2)))
    | 0, .w128, off => (lookupNat (b79ExtraSlots f3_0 f3_1 f3_2) off).map fun v => .val (.v128 v)
    | _, _, _ => none
  have hRd0 : ∀ w off ev, rd79 0 w off = some ev → off + w.bytes ≤ 29968 ∧ Val.decodeLE w ((stack.drop off).take w.bytes) = ev.eval bases := by
    intro w off ev h; unfold rd79 at h; split at h
    · cases h; exact ⟨by decide, by rw [hCnt0]; exact Val.decodeLE_encodeLE .w64 rfl⟩
    · cases h; exact ⟨by decide, by rw [hCnt1]; exact Val.decodeLE_encodeLE .w64 rfl⟩
    · cases h; exact ⟨by decide, by rw [hCnt2]; exact Val.decodeLE_encodeLE .w64 rfl⟩
    · rcases Option.map_eq_some_iff.mp h with ⟨v, hLk, rfl⟩
      have hMem := MlKemV5SymEngine.lookupNat_mem hLk
      exact ⟨offs16_le_of_all (offs := b79ExtraOffs) rfl (by decide) (_, v) hMem, by rw [hB79 _ v hMem]; exact Val.decodeLE_encodeLE .w128 rfl⟩
    · cases h
  have hEval79 : stepLogOpsFast ecfgGenKp 29968 (fun _ _ => none) allocaMapGenKpExt rd79 (genKpBlk 79).ops (b79ExtArgs col f3_0 f3_1 f3_2).reverse [] = stepLogOpsFast ecfgGenKp 29968 (fun _ _ => none) allocaMapGenKpExt rd79 (genKpBlk 79).ops (b79ExtArgs col f3_0 f3_1 f3_2).reverse [] := rfl
  reduce_ext_rhs hEval79
  refine bufReaches_condBr_log_two (cond := decide (s2 < 256)) rfl rfl rfl hAlign hLen hRd0
    (fun bi w off ev h => by cases bi <;> simp [rd79] at h) rfl hEval79
    (by dsimp only [extEnvGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ExtVal.eval]
        simp only [evalCorePureOp, evalCmpPred, argAt, Val.asBool, Val.asInt,
          List.getD_cons_zero, List.getD_cons_succ, ↓reduceDIte, not_uge_256_eq_decide hS2]) ?_
  intro hVal'
  set st1 := applyWritesRev bases stack _
  have hLen1 : st1.length = 29968 := by rw [applyWritesRev_length bases stack _ (by rw [hLen]; exact hVal'), hLen]
  have hKeep1 : ∀ qOff qLen, keepOutside 29072 29096 qOff qLen = true → (st1.drop qOff).take qLen = (stack.drop qOff).take qLen := by
    intro qOff qLen hK
    refine applyWritesRev_disjoint bases stack _ (by rw [hLen]; exact hVal') ?_
    simp only [keepOutside, Bool.or_eq_true, Nat.ble_eq] at hK
    simp only [wlogDisjoint, MemW.bytes, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, disjointRange_iff]; omega
  have hCl0 : (st1.drop 29072).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (clampSampled s0))) :=
    (wlog_extract_at (bases := bases) (off := 29072) (w := .w64) hLen hVal' rfl rfl).trans (clampVal_encodeLE_eq hS0)
  have hCl1 : (st1.drop 29080).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (clampSampled s1))) :=
    (wlog_extract_at (bases := bases) (off := 29080) (w := .w64) hLen hVal' rfl rfl).trans (clampVal_encodeLE_eq hS1)
  have hCl2 : (st1.drop 29088).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (clampSampled s2))) :=
    (wlog_extract_at (bases := bases) (off := 29088) (w := .w64) hLen hVal' rfl rfl).trans (clampVal_encodeLE_eq hS2)
  have hB79_1 : StackSlots16 st1 (b79ExtraSlots f3_0 f3_1 f3_2) := stackSlots16_preserve b79ExtraOffs hKeep1 rfl (by decide) hB79
  have hNext1 := hNext st1 hLen1 hKeep1 hCl0 hCl1 hCl2
  clear hVal' hEval79 hCl0 hCl1 hCl2 hKeep1; generalize st1 = st1g at hLen1 hB79_1 hNext1 ⊢; clear st1; revert hLen1 hB79_1 hNext1; revert st1g; intro st1 hLen1 hB79_1 hNext1
  let eb1 := stackExtBuf (ab 0) st1 ((b79ExtraSlots f3_0 f3_1 f3_2).map fun p => (p.1, .w128, .val (.v128 p.2)))
  have hEb1 : eb1.Matches bases (.init (ab 0) .full st1) := stackExtBuf_matches hLen1 (fun o w ev hm => by
      simp only [List.mem_map] at hm; rcases hm with ⟨⟨o', v'⟩, hMem, hEq⟩; cases hEq
      have hBnd : o' + 16 ≤ 29968 := by
        simp only [b79ExtraSlots, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
        rcases hMem with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
      exact extBuf_slot128_of_slice hBnd (hB79_1 o' v' hMem)) (fun _ _ h => by cases h)
  by_cases hLt2 : s2 < 256
  · simp only [hLt2, decide_true, ↓reduceIte]
    refine' bufReaches_br_ext_two (eb0 := eb1) rfl rfl rfl hAlign rfl hEb1 rfl ?hS80 ?hEx80 ?hB80 ?hD80 ?hL80 ?hN80
    case hS80 => solve_ext_step
    all_goals try rfl
    intro st2 hL2 hM2; have hEq2 : st2 = st1 := extBuf_untouched_all hM2 rfl rfl hLen1 hL2
    subst hEq2; simp only [show ¬ (256 ≤ s0 ∧ 256 ≤ s1 ∧ 256 ≤ s2) by omega, ↓reduceIte] at hNext1
    convert hNext1 using 2; dsimp only [b84Args, b84ExtArgs, List.map, ExtVal.eval, basesKeccak]
  · simp only [hLt2, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine' bufReaches_condBr_ext_two (eb0 := eb1) (cond := decide (256 ≤ s1)) rfl rfl rfl hAlign rfl hEb1 rfl ?hS81 ?hExT81 ?hExE81 ?hCEx81
      ?hC81 ?hB81 ?hD81 ?hL81 ?hN81
    case hS81 => solve_ext_step
    case hC81 => simp [ExtVal.eval, evalCorePureOp, evalCmpPred, argAt, Val.asInt, uge_256_eq_decide hS1]
    all_goals try rfl
    intro st2 hL2 hM2; have hEq2 : st2 = st1 := extBuf_untouched_all hM2 rfl rfl hLen1 hL2; subst hEq2
    by_cases hGe1 : 256 ≤ s1
    · simp only [hGe1, decide_true, ↓reduceIte]
      have hB83 := b83_step_ok (col := col) (cnt0 := s0) (s0 := f3_0) (s1 := f3_1) (s2 := f3_2) hAlign hS0 hL2 (by
        by_cases hGe0 : 256 ≤ s0
        · simp only [hGe0, hGe1, show 256 ≤ s2 by omega, and_self, ↓reduceIte] at hNext1 ⊢; exact hNext1
        · simp only [hGe0, false_and, ↓reduceIte] at hNext1 ⊢; exact hNext1)
      convert hB83 using 2; dsimp only [b83ExtArgs, b84ExtArgs, List.map, ExtVal.eval, basesKeccak]; rfl
    · simp only [hGe1, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine' bufReaches_br_ext_two (eb0 := stackExtBuf (ab 0) st2 []) rfl rfl rfl hAlign rfl
        (stackExtBuf_matches hL2 (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)) rfl ?hS82 ?hEx82 ?hB82 ?hD82 ?hL82 ?hN82
      case hS82 => solve_ext_step
      all_goals try rfl
      intro st3 hL3 hM3; have hEq3 : st3 = st2 := extBuf_untouched_all hM3 rfl rfl hL2 hL3
      subst hEq3; simp only [show ¬ (256 ≤ s0 ∧ 256 ≤ s1 ∧ 256 ≤ s2) by omega, ↓reduceIte] at hNext1
      convert hNext1 using 2; dsimp only [b84Args, b84ExtArgs, List.map, ExtVal.eval, basesKeccak]
private def b136StoreSlots : List Nat := [1232, 1552, 1744, 1776, 1904, 1920, 1936, 2016, 2048, 2064, 2160]
private def b136Keep (qOff qLen : Nat) : Bool := keepDisjointSlots16 b136StoreSlots qOff qLen && keepOutside 29072 29096 qOff qLen
private theorem b136_b138_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {col s0 s1 s2 : Nat} {s0_k s1_k s2_k : KeccakState} {stack : List (BitVec 8)} (hAlign : (ab 0).toNat % 16 = 0)
    (hS0 : s0 ≤ 271) (hS1 : s1 ≤ 271) (hS2 : s2 ≤ 271) (hLen : stack.length = 29968)
    (hCnt0 : (stack.drop 29072).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 s0)))
    (hCnt1 : (stack.drop 29080).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 s1)))
    (hCnt2 : (stack.drop 29088).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 s2)))
    (hB136S01 : StackSlots16 stack (b136S01Slots s0_k s1_k)) (hB98S22 : StackSlots16 stack (b98S22Slots s2_k))
    (hNext : ∀ st', st'.length = 29968 → (∀ qOff qLen, b136Keep qOff qLen = true → (st'.drop qOff).take qLen = (stack.drop qOff).take qLen) →
      StackSlots16 st' (refillInS22Slots s2_k) → (st'.drop 29072).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (clampSampled s0))) →
      (st'.drop 29080).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (clampSampled s1))) →
      (st'.drop 29088).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (clampSampled s2))) →
      if 256 ≤ s0 ∧ 256 ≤ s1 ∧ 256 ≤ s2 then GenKpReach symAddr ab tls Stop rs 139 (b139Args (ab 0) (symAddr 3) col) st'
      else GenKpReach symAddr ab tls Stop rs 84 (b84Args (ab 0) (symAddr 3) col s0_k s1_k s2_k) st') :
    GenKpReach symAddr ab tls Stop rs 136 ((b136ExtArgs col s2_k).map (ExtVal.eval (basesKeccak (ab 0) (symAddr 3) 0))) stack := by
  let bases := basesKeccak (ab 0) (symAddr 3) 0
  let rd136 : Nat → MemW → Nat → Option ExtVal
    | 0, .w64, 29072 => some (.val (.int .w64 (BitVec.ofNat 64 s0)))
    | 0, .w64, 29080 => some (.val (.int .w64 (BitVec.ofNat 64 s1)))
    | 0, .w64, 29088 => some (.val (.int .w64 (BitVec.ofNat 64 s2)))
    | 0, .w128, off => (lookupNat (b136S01Slots s0_k s1_k) off).map fun v => .val (.v128 v)
    | _, _, _ => none
  have hRd0 : ∀ w off ev, rd136 0 w off = some ev → off + w.bytes ≤ 29968 ∧ Val.decodeLE w ((stack.drop off).take w.bytes) = ev.eval bases := by
    intro w off ev h; unfold rd136 at h; split at h
    · cases h; exact ⟨by decide, by rw [hCnt0]; exact Val.decodeLE_encodeLE .w64 rfl⟩
    · cases h; exact ⟨by decide, by rw [hCnt1]; exact Val.decodeLE_encodeLE .w64 rfl⟩
    · cases h; exact ⟨by decide, by rw [hCnt2]; exact Val.decodeLE_encodeLE .w64 rfl⟩
    · rcases Option.map_eq_some_iff.mp h with ⟨v, hLk, rfl⟩
      have hMem := MlKemV5SymEngine.lookupNat_mem hLk
      exact ⟨offs16_le_of_all (offs := b136S01Offs) rfl (by decide) (_, v) hMem, by rw [hB136S01 _ v hMem]; exact Val.decodeLE_encodeLE .w128 rfl⟩
    · cases h
  have hEval136 : stepLogOpsFast ecfgGenKp 29968 (fun _ _ => none) allocaMapGenKpExt rd136 (genKpBlk 136).ops (b136ExtArgs col s2_k).reverse [] = stepLogOpsFast ecfgGenKp 29968 (fun _ _ => none) allocaMapGenKpExt rd136 (genKpBlk 136).ops (b136ExtArgs col s2_k).reverse [] := rfl
  reduce_ext_rhs hEval136
  refine bufReaches_condBr_log_two (cond := decide (s2 < 256)) rfl rfl rfl hAlign hLen hRd0
    (fun bi w off ev h => by cases bi <;> simp [rd136] at h) rfl hEval136
    (by dsimp only [extEnvGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ExtVal.eval]
        simp only [evalCorePureOp, evalCmpPred, argAt, Val.asBool, Val.asInt,
          List.getD_cons_zero, List.getD_cons_succ, ↓reduceDIte, not_uge_256_eq_decide hS2]) ?_
  intro hVal'
  set st1 := applyWritesRev bases stack _
  have hLen1 : st1.length = 29968 := by rw [applyWritesRev_length bases stack _ (by rw [hLen]; exact hVal'), hLen]
  have hKeep1 : ∀ qOff qLen, b136Keep qOff qLen = true → (st1.drop qOff).take qLen = (stack.drop qOff).take qLen := by
    intro qOff qLen hK
    have hK' : keepDisjointSlots16 b136StoreSlots qOff qLen = true ∧ keepOutside 29072 29096 qOff qLen = true :=
      Bool.and_eq_true _ _ |>.mp hK
    exact applyWritesRev_disjoint bases stack _ (by rw [hLen]; exact hVal')
      (wlogDisjoint_of_keep_slots_range (slots := b136StoreSlots) (lo := 29072) (hi := 29096) rfl hK'.1 hK'.2)
  have hCl0 : (st1.drop 29072).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (clampSampled s0))) :=
    (wlog_extract_at (bases := bases) (off := 29072) (w := .w64) hLen hVal' rfl rfl).trans (clampVal_encodeLE_eq hS0)
  have hCl1 : (st1.drop 29080).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (clampSampled s1))) :=
    (wlog_extract_at (bases := bases) (off := 29080) (w := .w64) hLen hVal' rfl rfl).trans (clampVal_encodeLE_eq hS1)
  have hCl2 : (st1.drop 29088).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (clampSampled s2))) :=
    (wlog_extract_at (bases := bases) (off := 29088) (w := .w64) hLen hVal' rfl rfl).trans (clampVal_encodeLE_eq hS2)
  have hB98_1 := stackSlots16_preserve [1584, 1712, 1792, 2144, 2224] hKeep1 rfl (by decide) hB98S22
  have hWlog1 : StackSlots16 st1
      [(1232, dualLane s2_k s2_k 21), (1552, dualLane s2_k s2_k 17), (1744, dualLane s2_k s2_k 16),
       (1776, dualLane s2_k s2_k 6), (1904, dualLane s2_k s2_k 13), (1920, dualLane s2_k s2_k 8),
       (1936, dualLane s2_k s2_k 11), (2016, dualLane s2_k s2_k 22), (2048, dualLane s2_k s2_k 14),
       (2064, dualLane s2_k s2_k 9), (2160, dualLane s2_k s2_k 24)] :=
    wlog_slots16_of_list hLen hVal' rfl rfl
  have hS22_1 : StackSlots16 st1 (refillInS22Slots s2_k) := by
    slots16_subset (stackSlots16_append hB98_1 hWlog1)
  have hNext1 := hNext st1 hLen1 hKeep1 hS22_1 hCl0 hCl1 hCl2
  clear hVal' hEval136 hCl0 hCl1 hCl2 hKeep1 hS22_1 hB98_1 hWlog1; generalize st1 = st1g at hLen1 hNext1 ⊢; clear st1; revert hLen1 hNext1; revert st1g; intro st1 hLen1 hNext1
  by_cases hLt2 : s2 < 256
  · simp only [hLt2, decide_true, ↓reduceIte]
    simp only [show ¬ (256 ≤ s0 ∧ 256 ≤ s1 ∧ 256 ≤ s2) by omega, ↓reduceIte] at hNext1
    convert hNext1 using 2
    dsimp only [extEnvGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, b84Args, b84ExtArgs, ExtVal.eval, basesKeccak]
    simp only [BitVec.or_self]
  · simp only [hLt2, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine' bufReaches_condBr_ext_two (eb0 := stackExtBuf (ab 0) st1 []) (cond := decide (256 ≤ s1)) rfl rfl rfl hAlign rfl
      (stackExtBuf_matches hLen1 (fun _ _ _ h => by cases h) (fun _ _ h => by cases h))
      rfl ?hS137 ?hExT137 ?hExE137 ?hCEx137 ?hC137 ?hB137 ?hD137 ?hL137 ?hN137
    case hS137 => solve_ext_step
    case hC137 => simp [ExtVal.eval, evalCorePureOp, evalCmpPred, argAt, Val.asInt, uge_256_eq_decide hS1]
    all_goals try rfl
    intro st2 hL2 hM2; have hEq2 : st2 = st1 := extBuf_untouched_all hM2 rfl rfl hLen1 hL2; subst hEq2
    by_cases hGe1 : 256 ≤ s1
    · simp only [hGe1, decide_true, ↓reduceIte]
      have hB83 := b83_step_ok (col := col) (cnt0 := s0) (s0 := s0_k) (s1 := s1_k) (s2 := s2_k) hAlign hS0 hL2 (by
        by_cases hGe0 : 256 ≤ s0
        · simp only [hGe0, hGe1, show 256 ≤ s2 by omega, and_self, ↓reduceIte] at hNext1 ⊢; exact hNext1
        · simp only [hGe0, false_and, ↓reduceIte] at hNext1 ⊢; exact hNext1)
      convert hB83 using 2
      dsimp only [b83ExtArgs, b84ExtArgs, List.map, HAppend.hAppend, Append.append, List.append, List.tail, ExtVal.eval, basesKeccak]
      simp only [BitVec.or_self]
    · simp only [hGe1, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine' bufReaches_br_ext_two (eb0 := stackExtBuf (ab 0) st2 []) rfl rfl rfl hAlign rfl
        (stackExtBuf_matches hL2 (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)) rfl ?hS138 ?hEx138 ?hB138 ?hD138 ?hL138 ?hN138
      case hS138 => solve_ext_step
      all_goals try rfl
      intro st3 hL3 hM3; have hEq3 : st3 = st2 := extBuf_untouched_all hM3 rfl rfl hL2 hL3
      subst hEq3; simp only [show ¬ (256 ≤ s0 ∧ 256 ≤ s1 ∧ 256 ≤ s2) by omega, ↓reduceIte] at hNext1
      convert hNext1 using 2
      dsimp only [b84Args, b84ExtArgs, List.map, ExtVal.eval, basesKeccak]
      simp only [BitVec.or_self]
private def keepSampleLoop (qOff qLen : Nat) : Bool :=
  keepOutside 176 384 qOff qLen &&
  keepOutside 464 2256 qOff qLen &&
  keepOutside 10032 11544 qOff qLen &&
  keepOutside 17424 19056 qOff qLen &&
  keepOutside 27888 28392 qOff qLen &&
  keepOutside 29072 29096 qOff qLen
private theorem keepInitSqueeze_of_keepSampleLoop {qOff qLen : Nat}
    (h : keepSampleLoop qOff qLen = true) : keepInitSqueeze qOff qLen = true := by
  simp only [keepSampleLoop, keepInitSqueeze, Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1.1.1.1, h.1.1.1.1.2⟩, h.1.1.1.2⟩
private theorem keepRefillSqueeze_of_keepSampleLoop {qOff qLen : Nat}
    (h : keepSampleLoop qOff qLen = true) : keepRefillSqueeze qOff qLen = true := by
  simp only [keepSampleLoop, keepRefillSqueeze, keepOutside, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h ⊢; omega
private theorem keepRejLoops_of_keepSampleLoop {qOff qLen : Nat}
    (h : keepSampleLoop qOff qLen = true) : keepRejLoops qOff qLen = true := by
  simp only [keepSampleLoop, keepRejLoops, Bool.and_eq_true] at h ⊢
  exact ⟨h.1.1.2, h.2⟩
private theorem b136Keep_of_keepSampleLoop {qOff qLen : Nat}
    (h : keepSampleLoop qOff qLen = true) : b136Keep qOff qLen = true := by
  simp only [keepSampleLoop, b136Keep, Bool.and_eq_true] at h ⊢
  have h1 : keepOutside 1072 2256 qOff qLen = true := by simp only [keepOutside, Bool.or_eq_true, Nat.ble_eq] at h ⊢; omega
  exact ⟨keepDisjointSlots16_of_keepOutside (slots := b136StoreSlots) (by decide) h1, h.2⟩
private theorem keepOutside_29072_of_keepSampleLoop {qOff qLen : Nat}
    (h : keepSampleLoop qOff qLen = true) : keepOutside 29072 29096 qOff qLen = true := by
  simp only [keepSampleLoop, Bool.and_eq_true] at h; exact h.2
private theorem clampSampled_eq_256 {n : Nat} (h : 256 ≤ n) : clampSampled n = 256 := by unfold clampSampled; split <;> omega
private theorem clampSampled_lt256_of_not_all {a b c : Nat} (h : ¬ (256 ≤ a ∧ 256 ≤ b ∧ 256 ≤ c)) :
    clampSampled a < 256 ∨ clampSampled b < 256 ∨ clampSampled c < 256 := by
  unfold clampSampled; split <;> split <;> split <;> omega
private theorem refillLoop_b84_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {col : Nat} {rho : List (BitVec 8)} (hCol : col < 3)
    (hRhoLen : rho.length = 32) (hMat : CryptoGames.MLKEM.Shake128MatrixTerminates rho 3) (hAlign : (ab 0).toNat % 16 = 0)
    {extra c0 c1 c2 : Nat} {hws0 hws1 hws2 : List (BitVec 16)} {stack : List (BitVec 8)} (hNeed : c0 < 256 ∨ c1 < 256 ∨ c2 < 256)
    (hCl0 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed3 rho col 0) (extra + 3))) c0 hws0)
    (hCl1 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed3 rho col 1) (extra + 3))) c1 hws1)
    (hCl2 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed3 rho col 2) (extra + 3))) c2 hws2)
    (hLen : stack.length = 29968) (hCnt0 : (stack.drop 29072).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 c0)))
    (hCnt1 : (stack.drop 29080).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 c1)))
    (hCnt2 : (stack.drop 29088).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 c2)))
    (hHws0 : (stack.drop 17424).take 544 = packHalfwordsLE hws0) (hHws1 : (stack.drop 17968).take 544 = packHalfwordsLE hws1)
    (hHws2 : (stack.drop 18512).take 544 = packHalfwordsLE hws2) (hS01 : StackSlots16 stack (refillInS01Slots
      (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed3 rho col 0)))
      (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed3 rho col 1)))))
    (hS22 : StackSlots16 stack (refillInS22Slots (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed3 rho col 2)))))
    (hNext : ∀ st' extra' hws0' hws1' hws2', st'.length = 29968 → (∀ qOff qLen, keepSampleLoop qOff qLen = true →
        (st'.drop qOff).take qLen = (stack.drop qOff).take qLen) →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed3 rho col 0) (extra' + 3))) 256 hws0' →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed3 rho col 1) (extra' + 3))) 256 hws1' →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed3 rho col 2) (extra' + 3))) 256 hws2' →
      (st'.drop 17424).take 544 = packHalfwordsLE hws0' → (st'.drop 17968).take 544 = packHalfwordsLE hws1' →
      (st'.drop 18512).take 544 = packHalfwordsLE hws2' →
      GenKpReach symAddr ab tls Stop rs 139 (b139Args (ab 0) (symAddr 3) col) st') :
    GenKpReach symAddr ab tls Stop rs 84 (b84Args (ab 0) (symAddr 3) col
        (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed3 rho col 0)))
        (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed3 rho col 1)))
        (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed3 rho col 2)))) stack := by
  have hT : ∀ r < 3, CryptoGames.MLKEM.Shake128SeedTerminates (shake128Seed3 rho col r) := fun r hr => by
    have h := Shake128MatrixTerminates_seed hMat hCol hr; rw [List.take_of_length_le (le_of_eq hRhoLen)] at h; exact h
  rcases hT 0 (by decide) with ⟨w0, hw0⟩; rcases hT 1 (by decide) with ⟨w1, hw1⟩; rcases hT 2 (by decide) with ⟨w2, hw2⟩
  let maxWit := max w0 (max w1 w2)
  have hExtraLt : ∀ {e a0 a1 a2 x0 x1 x2}, (a0 < 256 ∨ a1 < 256 ∨ a2 < 256) →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed3 rho col 0) (e + 3))) a0 x0 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed3 rho col 1) (e + 3))) a1 x1 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed3 rho col 2) (e + 3))) a2 x2 →
      e < maxWit := by
    intro e a0 a1 a2 x0 x1 x2 hN hc0 hc1 hc2; rcases hN with h0 | h1 | h2
    · have := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.extra_lt_of_lt256 (hc0.lt256_iff.mp h0) hw0; omega
    · have := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.extra_lt_of_lt256 (hc1.lt256_iff.mp h1) hw1; omega
    · have := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.extra_lt_of_lt256 (hc2.lt256_iff.mp h2) hw2; omega
  have hSumInit : extra + (maxWit - extra) = maxWit := by have := hExtraLt hNeed hCl0 hCl1 hCl2; omega
  generalize hRem : maxWit - extra = rem at hSumInit
  clear hRem
  induction rem generalizing extra c0 c1 c2 hws0 hws1 hws2 stack with
  | zero => have := hExtraLt hNeed hCl0 hCl1 hCl2; omega
  | succ rem' ih =>
    let st0 := keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed3 rho col 0))
    let st1_k := keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed3 rho col 1))
    let st2_k := keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed3 rho col 2))
    refine phase1B_refillSqueeze_ok (s0 := st0) (s1 := st1_k) (s2 := st2_k) hAlign hLen hS01 hS22 ?_
    intro st1 hLen1 hKeep1 hSq0 hSq1 hSq2 hS01_1 hB136_1 hB98_1
    have hBlkEq : ∀ r, keccakExtractRate 21 (keccakF1600 (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed3 rho col r)))) =
        shake128BlockAt (shake128Seed3 rho col r) (extra + 3) := fun r => by
      rw [shake128BlockAt_eq_extract, keccakF1600_keccakPermuteN]
    rw [hBlkEq 0] at hSq0; rw [hBlkEq 1] at hSq1; rw [hBlkEq 2] at hSq2
    refine refillRejRowLoop_b98_ok (s0 := c0) (s1 := c1) (s2_c := c2) (hws0 := hws0) (hws1 := hws1) (hws2 := hws2) hAlign
      (shake128BlockAt_length _ _) (shake128BlockAt_length _ _) (shake128BlockAt_length _ _)
      (by have := hCl0.sampled_le_256; omega) (by have := hCl1.sampled_le_256; omega) (by have := hCl2.sampled_le_256; omega)
      hCl0.1.1 hCl1.1.1 hCl2.1.1 hLen1
      (by rw [hKeep1 29072 8 (by decide)]; exact hCnt0) (by rw [hKeep1 29080 8 (by decide)]; exact hCnt1) (by rw [hKeep1 29088 8 (by decide)]; exact hCnt2)
      hSq0 hSq1 hSq2
      (by rw [hKeep1 17424 544 (by decide)]; exact hHws0) (by rw [hKeep1 17968 544 (by decide)]; exact hHws1) (by rw [hKeep1 18512 544 (by decide)]; exact hHws2) ?_
    intro st2 hLen2 hKeep2 hHws0_2 hHws1_2 hHws2_2 hCnt0_2 hCnt1_2 hCnt2_2
    have hRawStep : ∀ r c hws, RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed3 rho col r) (extra + 3))) c hws →
        RejSlotRawInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed3 rho col r) (extra + 1 + 3)))
          (rejChunksFoldPure (shake128BlockAt (shake128Seed3 rho col r) (extra + 3)) 7 c hws).1
          (rejChunksFoldPure (shake128BlockAt (shake128Seed3 rho col r) (extra + 3)) 7 c hws).2 := fun r c hws hc => by
      have h := hc.1.step_chunks (shake128BlockAt (shake128Seed3 rho col r) (extra + 3)) 7 (by rw [shake128BlockAt_length])
      rw [List.take_of_length_le (by rw [shake128BlockAt_length]), ← parseRej12Candidates_shake128FirstBlocks_succ] at h
      simpa only [show extra + 3 + 1 = extra + 1 + 3 by omega] using h
    have hRaw0 := hRawStep 0 c0 hws0 hCl0; have hRaw1 := hRawStep 1 c1 hws1 hCl1; have hRaw2 := hRawStep 2 c2 hws2 hCl2
    have hS01_2 := stackSlots16_preserve refillInS01Offs hKeep2 rfl (by decide) hS01_1
    have hB136_2 := stackSlots16_preserve b136S01Offs hKeep2 rfl (by decide) hB136_1
    have hB98_2 := stackSlots16_preserve [1584, 1712, 1792, 2144, 2224] hKeep2 rfl (by decide) hB98_1
    refine b136_b138_ok hAlign (rejSlotRawInv_sampled_le_271 hRaw0) (rejSlotRawInv_sampled_le_271 hRaw1) (rejSlotRawInv_sampled_le_271 hRaw2)
      hLen2 hCnt0_2 hCnt1_2 hCnt2_2 hB136_2 hB98_2 ?_
    intro st3 hLen3 hKeep3 hS22_3 hCl0_3 hCl1_3 hCl2_3
    have hKeepStep : ∀ qOff qLen, keepSampleLoop qOff qLen = true → (st3.drop qOff).take qLen = (stack.drop qOff).take qLen :=
      fun qOff qLen hQ => by rw [hKeep3 _ _ (b136Keep_of_keepSampleLoop hQ), hKeep2 _ _ (keepRejLoops_of_keepSampleLoop hQ), hKeep1 _ _ (keepRefillSqueeze_of_keepSampleLoop hQ)]
    have hClInv0 := hRaw0.clamp; have hClInv1 := hRaw1.clamp; have hClInv2 := hRaw2.clamp
    have hHws0_3 := (hKeep3 17424 544 (by decide)).trans hHws0_2
    have hHws1_3 := (hKeep3 17968 544 (by decide)).trans hHws1_2
    have hHws2_3 := (hKeep3 18512 544 (by decide)).trans hHws2_2
    by_cases hAll : 256 ≤ (rejChunksFoldPure (shake128BlockAt (shake128Seed3 rho col 0) (extra + 3)) 7 c0 hws0).1 ∧
        256 ≤ (rejChunksFoldPure (shake128BlockAt (shake128Seed3 rho col 1) (extra + 3)) 7 c1 hws1).1 ∧
        256 ≤ (rejChunksFoldPure (shake128BlockAt (shake128Seed3 rho col 2) (extra + 3)) 7 c2 hws2).1
    · simp only [hAll]
      rw [clampSampled_eq_256 hAll.1] at hClInv0; rw [clampSampled_eq_256 hAll.2.1] at hClInv1; rw [clampSampled_eq_256 hAll.2.2] at hClInv2
      exact hNext st3 (extra + 1) _ _ _ hLen3 hKeepStep hClInv0 hClInv1 hClInv2 hHws0_3 hHws1_3 hHws2_3
    · simp only [hAll]
      have hS01_3 := stackSlots16_preserve refillInS01Offs hKeep3 rfl (by decide) hS01_2
      have hP : ∀ r, keccakF1600 (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed3 rho col r))) =
          keccakPermuteN (extra + 1 + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed3 rho col r)) := fun r => by
        rw [keccakF1600_keccakPermuteN, show extra + 2 + 1 = extra + 1 + 2 by omega]
      rw [hP 0, hP 1] at hS01_3; rw [hP 2] at hS22_3; rw [hP 0, hP 1, hP 2]
      exact ih (extra := extra + 1) (clampSampled_lt256_of_not_all hAll) hClInv0 hClInv1 hClInv2
        hLen3 hCl0_3 hCl1_3 hCl2_3 hHws0_3 hHws1_3 hHws2_3 hS01_3 hS22_3
        (fun st' extra' h0 h1 h2 hL' hK' hc0' hc1' hc2' hh0' hh1' hh2' =>
          hNext st' extra' h0 h1 h2 hL' (fun qOff qLen hQ => by rw [hK' _ _ hQ, hKeepStep _ _ hQ]) hc0' hc1' hc2' hh0' hh1' hh2') (by omega)
private theorem phase1B_col_to_b139_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {col : Nat} {rho : List (BitVec 8)} {stack : List (BitVec 8)}
    {u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u13 u14 u15 u26 : Val} (hCol : col < 3) (hRhoLen : rho.length = 32)
    (hMat : CryptoGames.MLKEM.Shake128MatrixTerminates rho 3) (hAlign : (ab 0).toNat % 16 = 0) (hLen : stack.length = 29968)
    (hC00 : (stack.drop 96).take 16 = Val.encodeLE .w128 (.v128 FromSeedSampleNttBase.cstC00Val))
    (hPtr144 : (stack.drop 144).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10043#64)))
    (hPtr152 : (stack.drop 152).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 11336#64)))
    (hPtr160 : (stack.drop 160).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10296#64)))
    (hInit : StackSlots16 stack (b4TailInitSlots rho)) (hCnt0 : (stack.drop 29072).take 8 = Val.encodeLE .w64 (.int .w64 0#64))
    (hCnt1 : (stack.drop 29080).take 8 = Val.encodeLE .w64 (.int .w64 0#64))
    (hCnt2 : (stack.drop 29088).take 8 = Val.encodeLE .w64 (.int .w64 0#64))
    (hHws0 : (stack.drop 17424).take 544 = packHalfwordsLE (List.replicate 272 0#16))
    (hHws1 : (stack.drop 17968).take 544 = packHalfwordsLE (List.replicate 272 0#16))
    (hHws2 : (stack.drop 18512).take 544 = packHalfwordsLE (List.replicate 272 0#16))
    (hNext : ∀ st' extra hws0 hws1 hws2, st'.length = 29968 → (∀ qOff qLen, keepSampleLoop qOff qLen = true →
        (st'.drop qOff).take qLen = (stack.drop qOff).take qLen) →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed3 rho col 0) (extra + 3))) 256 hws0 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed3 rho col 1) (extra + 3))) 256 hws1 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed3 rho col 2) (extra + 3))) 256 hws2 →
      (st'.drop 17424).take 544 = packHalfwordsLE hws0 → (st'.drop 17968).take 544 = packHalfwordsLE hws1 →
      (st'.drop 18512).take 544 = packHalfwordsLE hws2 →
      GenKpReach symAddr ab tls Stop rs 139 (b139Args (ab 0) (symAddr 3) col) st') :
    let env18 : List Val := [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, .int .w64 (BitVec.ofNat 64 col), u13, u14, u15,
       .int .w64 (symAddr 3), .int .w64 (ab 0 + 8464#64), .int .w64 (ab 0 + 17424#64),
       .int .w64 (ab 0 + 29072#64), .int .w64 (ab 0 + 30032#64), .int .w64 (ab 0 + 27888#64),
       .int .w64 256#64, .int .w64 544#64, .int .w64 (ab 0 + 28152#64),
       .int .w64 (ab 0 + 27899#64), u26]
    BufFuncMReaches [.init (ab 0) .full stack, .init (symAddr 3) .discarded keccakRcAtom.bytes]
      (evalPromotedOps symAddr ab tls (((genKpBlk 4).ops.drop 18).map .orig) env18 rs
        (fun env' regs' => evalPromotedTerm (genKpBlk 4).term env' regs'))
      (fun out m' =>
        match out with
        | .jump nb nvs nrs => BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop nb nvs nrs m' arm64BufRawSem
        | _ => False)
      arm64BufRawSem := by
  refine phase1B_initSqueeze_ok (by omega) hRhoLen hAlign hLen hC00 hPtr144 hPtr152 hPtr160 hInit ?_
  dsimp only
  generalize hf3_0 : keccakF1600 (keccakF1600 (keccakAbsorb 21 0x1f#8 (shake128Seed3 rho col 0))) = f3_0
  generalize hf3_1 : keccakF1600 (keccakF1600 (keccakAbsorb 21 0x1f#8 (shake128Seed3 rho col 1))) = f3_1
  generalize hf3_2 : keccakF1600 (keccakF1600 (keccakAbsorb 21 0x1f#8 (shake128Seed3 rho col 2))) = f3_2
  intro st1 hLen1 hKeep1 hSq0 hSq1 hSq2 hS01_1 hS22_1 hB79_1
  generalize hBlk0 : shake128FirstBlocks (shake128Seed3 rho col 0) 3 = blk0 at hSq0 ⊢
  generalize hBlk1 : shake128FirstBlocks (shake128Seed3 rho col 1) 3 = blk1 at hSq1 ⊢
  generalize hBlk2 : shake128FirstBlocks (shake128Seed3 rho col 2) 3 = blk2 at hSq2 ⊢
  have hLenB0 : blk0.length = 504 := by rw [← hBlk0, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.shake128FirstBlocks_length]
  have hLenB1 : blk1.length = 504 := by rw [← hBlk1, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.shake128FirstBlocks_length]
  have hLenB2 : blk2.length = 504 := by rw [← hBlk2, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.shake128FirstBlocks_length]
  refine initRejRowLoop_b41_ok (s0 := 0) (s1 := 0) (s2 := 0) (hws0 := List.replicate 272 0#16) (hws1 := List.replicate 272 0#16) (hws2 := List.replicate 272 0#16)
    hAlign hLenB0 hLenB1 hLenB2 (by decide) (by decide) (by decide) List.length_replicate List.length_replicate List.length_replicate hLen1
    (by rw [hKeep1 29072 8 (by decide)]; exact hCnt0) (by rw [hKeep1 29080 8 (by decide)]; exact hCnt1) (by rw [hKeep1 29088 8 (by decide)]; exact hCnt2)
    hSq0 hSq1 hSq2 (by rw [hKeep1 17424 544 (by decide)]; exact hHws0) (by rw [hKeep1 17968 544 (by decide)]; exact hHws1) (by rw [hKeep1 18512 544 (by decide)]; exact hHws2) ?_
  intro st2 hLen2 hKeep2 hHws0_2 hHws1_2 hHws2_2 hCnt0_2 hCnt1_2 hCnt2_2; have hRawOf : ∀ (b : List (BitVec 8)), b.length = 504 →
      RejSlotRawInv (parseRej12Candidates b) (rejChunksFoldPure b 21 0 (List.replicate 272 0#16)).1 (rejChunksFoldPure b 21 0 (List.replicate 272 0#16)).2 := fun b hb => by
    have h := rejSlotClampedInv_init.1.step_chunks b 21 (by rw [hb]); rw [List.take_of_length_le (by rw [hb]), List.nil_append] at h; exact h
  have hRaw0 := hRawOf blk0 hLenB0; have hRaw1 := hRawOf blk1 hLenB1; have hRaw2 := hRawOf blk2 hLenB2
  generalize hRes0 : rejChunksFoldPure blk0 21 0 (List.replicate 272 0#16) = res0 at hHws0_2 hCnt0_2 hRaw0
  generalize hRes1 : rejChunksFoldPure blk1 21 0 (List.replicate 272 0#16) = res1 at hHws1_2 hCnt1_2 hRaw1
  generalize hRes2 : rejChunksFoldPure blk2 21 0 (List.replicate 272 0#16) = res2 at hHws2_2 hCnt2_2 hRaw2
  have hB79_2 := stackSlots16_preserve b79ExtraOffs hKeep2 rfl (by decide) hB79_1
  have hS01_2 := stackSlots16_preserve refillInS01Offs hKeep2 rfl (by decide) hS01_1
  have hS22_2 := stackSlots16_preserve refillInS22Offs hKeep2 rfl (by decide) hS22_1
  refine b79_b83_ok hAlign (rejSlotRawInv_sampled_le_271 hRaw0) (rejSlotRawInv_sampled_le_271 hRaw1) (rejSlotRawInv_sampled_le_271 hRaw2)
    hLen2 hCnt0_2 hCnt1_2 hCnt2_2 hB79_2 ?_
  intro st3 hLen3 hKeep3 hCl0_3 hCl1_3 hCl2_3; have hKeepInit3 : ∀ qOff qLen, keepSampleLoop qOff qLen = true →
      (st3.drop qOff).take qLen = (stack.drop qOff).take qLen := by
    intro qOff qLen hQ
    rw [hKeep3 _ _ (keepOutside_29072_of_keepSampleLoop hQ), hKeep2 _ _ (keepRejLoops_of_keepSampleLoop hQ),
        hKeep1 _ _ (keepInitSqueeze_of_keepSampleLoop hQ)]
  have hClInv0 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed3 rho col 0) (0 + 3))) (clampSampled res0.1) res0.2 := by
    rw [Nat.zero_add, hBlk0]; exact hRaw0.clamp
  have hClInv1 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed3 rho col 1) (0 + 3))) (clampSampled res1.1) res1.2 := by
    rw [Nat.zero_add, hBlk1]; exact hRaw1.clamp
  have hClInv2 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed3 rho col 2) (0 + 3))) (clampSampled res2.1) res2.2 := by
    rw [Nat.zero_add, hBlk2]; exact hRaw2.clamp
  have hHws0_3 : (st3.drop 17424).take 544 = packHalfwordsLE res0.2 := by rw [hKeep3 17424 544 (by decide)]; exact hHws0_2
  have hHws1_3 : (st3.drop 17968).take 544 = packHalfwordsLE res1.2 := by rw [hKeep3 17968 544 (by decide)]; exact hHws1_2
  have hHws2_3 : (st3.drop 18512).take 544 = packHalfwordsLE res2.2 := by rw [hKeep3 18512 544 (by decide)]; exact hHws2_2
  by_cases hAll : 256 ≤ res0.1 ∧ 256 ≤ res1.1 ∧ 256 ≤ res2.1
  · simp only [hAll]
    have hEq0 := clampSampled_eq_256 hAll.1; have hEq1 := clampSampled_eq_256 hAll.2.1; have hEq2 := clampSampled_eq_256 hAll.2.2
    rw [hEq0] at hClInv0; rw [hEq1] at hClInv1; rw [hEq2] at hClInv2
    exact hNext st3 0 _ _ _ hLen3 hKeepInit3 hClInv0 hClInv1 hClInv2 hHws0_3 hHws1_3 hHws2_3
  · simp only [hAll]
    have hNeed' := clampSampled_lt256_of_not_all hAll; have hS01_3 := stackSlots16_preserve refillInS01Offs hKeep3 rfl (by decide) hS01_2
    have hS22_3 := stackSlots16_preserve refillInS22Offs hKeep3 rfl (by decide) hS22_2
    have hEq3_0 : f3_0 = keccakPermuteN (0 + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed3 rho col 0)) := by
      rw [← hf3_0, ← keccakF1600_keccakPermuteN 1, ← keccakF1600_keccakPermuteN 0]; rfl
    have hEq3_1 : f3_1 = keccakPermuteN (0 + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed3 rho col 1)) := by
      rw [← hf3_1, ← keccakF1600_keccakPermuteN 1, ← keccakF1600_keccakPermuteN 0]; rfl
    have hEq3_2 : f3_2 = keccakPermuteN (0 + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed3 rho col 2)) := by
      rw [← hf3_2, ← keccakF1600_keccakPermuteN 1, ← keccakF1600_keccakPermuteN 0]; rfl
    rw [hEq3_0, hEq3_1] at hS01_3; rw [hEq3_2] at hS22_3; rw [hEq3_0, hEq3_1, hEq3_2]
    exact refillLoop_b84_ok (extra := 0) hCol hRhoLen hMat hAlign hNeed'
      hClInv0 hClInv1 hClInv2 hLen3 hCl0_3 hCl1_3 hCl2_3 hHws0_3 hHws1_3 hHws2_3 hS01_3 hS22_3
      (fun st4 extra' x0 x1 x2 hL4 hK4 hx0 hx1 hx2 hh0 hh1 hh2 =>
        hNext st4 extra' x0 x1 x2 hL4 (fun qOff qLen hQ => by rw [hK4 _ _ hQ, hKeepInit3 _ _ hQ]) hx0 hx1 hx2 hh0 hh1 hh2)

/-! ## Section 8: Compaction (`b139..b142`), Copy-Out (`b143..b145`), Latch (`b3`), and Top Assembly -/

private def b143Args (ab0 rcAddr : BitVec 64) (col : Nat) : List Val :=
  [.int .w64 (BitVec.ofNat 64 col + 1#64), .int .w64 0#64, .int .w64 544#64,
   .int .w64 (ab0 + 27888#64), .int .w64 (ab0 + 30032#64), .int .w64 (ab0 + 29072#64),
   .int .w64 (BitVec.ofNat 64 col), .int .w64 (ab0 + 17424#64), .int .w64 (ab0 + 8464#64), .int .w64 rcAddr]
private def b139ExtArgs (col : Nat) : List ExtVal :=
  [.val (.int .w64 (BitVec.ofNat 64 col + 1#64)), .val (.int .w64 544#64),
   .ptr 0 27888, .ptr 0 30032, .ptr 0 29072, .val (.int .w64 (BitVec.ofNat 64 col)), .ptr 0 17424, .ptr 0 8464, .ptr 1 0]
private theorem cstC10Val_lo64 :
    (Val.encodeLE .w128 (.v128 cstC10Val)).take 8 = Val.encodeLE .w64 (.int .w64 0#64) := by decide
private theorem slice512_eq_of_w128_chunks {st0 st1 : List (BitVec 8)} {off0 off1 : Nat}
    (hLen0 : st0.length = 29968) (hB0 : off0 + 512 ≤ 29968) (hSlots : ∀ k : Fin 32, (st1.drop (off1 + 16 * k.1)).take 16 =
        Val.encodeLE .w128 (.v128 (word128OfBytesLE st0 (off0 + 16 * k.1)))) :
    (st1.drop off1).take 512 = (st0.drop off0).take 512 := by
  suffices h : ∀ n, n ≤ 32 → (st1.drop off1).take (16 * n) = (st0.drop off0).take (16 * n) from h 32 (le_refl 32)
  intro n; induction n with
  | zero => intro _; simp
  | succ m ih =>
      intro hm
      rw [show 16 * (m + 1) = 16 * m + 16 by omega, List.take_add, List.take_add, ih (by omega), List.drop_drop, List.drop_drop,
          hSlots ⟨m, by omega⟩, leBytes128_word128OfBytesLE_slice (by omega)]
private theorem slice512_of_ext_list {bases : Nat → BitVec 64} {eb : ExtBuf}
    {baseAddr : BitVec 64} {dq : Dfrac} {st stack : List (BitVec 8)}
    (dstOff srcOff : Nat) (hLen : stack.length = 29968) (hB : srcOff + 512 ≤ 29968)
    (hM : eb.Matches bases (.init baseAddr dq st))
    (h32 : (List.range 32).map (fun k => some (.val (.v128 (word128OfBytesLE stack (srcOff + 16 * k))))) =
           (List.range 32).map (fun k => lookupSlot (dstOff + 16 * k) .w128 eb.slots)) :
    (st.drop dstOff).take 512 = (stack.drop srcOff).take 512 := by
  refine slice512_eq_of_w128_chunks hLen hB fun ⟨k, hk⟩ => ?_
  have hAt := congrArg (fun l => l[k]?) h32.symm
  simp only [List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.some.injEq] at hAt
  exact (hM.get_slot128 hAt).2

set_option maxRecDepth 4096 in
private theorem b139_b142_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {col : Nat} {stack : List (BitVec 8)} (hAlign : (ab 0).toNat % 16 = 0)
    (hLen : stack.length = 29968) (hC10 : (stack.drop 80).take 16 = Val.encodeLE .w128 (.v128 cstC10Val))
    (hNext : ∀ st', st'.length = 29968 → (∀ qOff qLen, keepOutside 17424 18976 qOff qLen = true →
        (st'.drop qOff).take qLen = (stack.drop qOff).take qLen) →
      (st'.drop 17440).take 512 = (stack.drop 17424).take 512 → (st'.drop 17952).take 512 = (stack.drop 17968).take 512 →
      (st'.drop 18464).take 512 = (stack.drop 18512).take 512 →
      GenKpReach symAddr ab tls Stop rs 143 (b143Args (ab 0) (symAddr 3) col) st') :
    GenKpReach symAddr ab tls Stop rs 139 (b139Args (ab 0) (symAddr 3) col) stack := by
  let bases := basesKeccak (ab 0) (symAddr 3) 0
  let eb0 := stackExtBuf (ab 0) stack [(80, .w128, .val (.v128 cstC10Val))] (some (fun k => word128OfBytesLE stack (16 * k)))
  have hEb0 : eb0.Matches bases (.init (ab 0) .full stack) := stackExtBuf_matches hLen
      (fun o w ev hm => by simp at hm; rcases hm with ⟨rfl, rfl, rfl⟩; exact extBuf_slot128_of_slice (by decide) hC10)
      (fun f k hf hLt => by cases hf; exact (leBytes128_word128OfBytesLE_slice (by omega)).symm)
  have hM0 : ExtBufsMatch bases [eb0, rcExtBuf (symAddr 3)] [.init (ab 0) .full stack, .init (symAddr 3) .discarded keccakRcAtom.bytes] :=
    extBufsMatch_cons hEb0 (extBufsMatch_cons (rcExtBuf_matches bases (symAddr 3)) (extBufsMatch_nil bases))
  have hEntry : (b139ExtArgs col).map (ExtVal.eval bases) = b139Args (ab 0) (symAddr 3) col := rfl; rw [← hEntry]
  have hBlk139 : mlkemV5GenKp_l1.blocks[139]? = some (genKpBlk 139) := rfl
  refine' bufReaches_br_of_stepExtOpsFast (ecfg := ecfgGenKp) (bases := bases) (symMap := fun _ _ => none) (allocaMap := allocaMapGenKpExt)
    hBlk139 (fun _ => hAlign)
    (bases_pair rfl rfl)
    (fun _ _ _ h => by cases h) (allocaMapGenKpExt_sound rfl) rfl ?hEx139 ?hS139 hM0 ?hN139
  case hS139 => solve_ext_step
  all_goals try rfl
  intro m1 hM1; have hBlk140 : mlkemV5GenKp_l1.blocks[140]? = some (genKpBlk 140) := rfl
  have hOps140Split : (promoteBlock Mem2RegPlan.empty 140 (genKpBlk 140)).ops =
      ((genKpBlk 140).ops.take 124).map .orig ++ ((genKpBlk 140).ops.drop 124).map .orig := by
    rw [← List.map_append, List.take_append_drop]; simp [promoteBlock, promoteOps_empty]
  refine BufReaches.step_blk_eq hBlk140 hOps140Split ?_
  rw [← List.map_reverse]
  refine' bufFuncMReaches_of_stepExtOpsFast (ecfg := ecfgGenKp) (bases := bases) (symMap := fun _ _ => none) (allocaMap := allocaMapGenKpExt)
    (fun _ => hAlign)
    (bases_pair rfl rfl)
    (fun _ _ _ h => by cases h) (allocaMapGenKpExt_sound rfl) rfl ?hEx140a ?hS140a hM1 ?hN140a
  case hS140a => solve_ext_step
  all_goals try rfl
  intro m2 hM2; rcases extBufsMatch_cons_elim hM2 with ⟨c2_0, r2_0, rfl, hM2_0, hM2_rest⟩; have hLo17424 : ∀ bs, c2_0 = .init (ab 0) .full bs →
      (bs.drop 17424).take 8 = Val.encodeLE .w64 (.int .w64 0#64) := by
    intro bs hEqC; subst hEqC; have h16 := (hM2_0.get_slot128 (off := 17424) (v := cstC10Val) rfl).2; have hT := congrArg (List.take 8) h16
    rw [List.take_take, Nat.min_eq_left (by decide), cstC10Val_lo64] at hT; exact hT
  have hM2' := extBufsMatch_cons (extBuf_add_slot64 hM2_0 (show 17424 + 8 ≤ 29968 by decide) hLo17424) hM2_rest
  rw [← List.append_nil (List.map PromotedOp.orig ((genKpBlk 140).ops.drop 124))]
  refine' bufFuncMReaches_of_stepExtOpsFast (ecfg := ecfgGenKp) (bases := bases) (symMap := fun _ _ => none) (allocaMap := allocaMapGenKpExt)
    (fun _ => hAlign)
    (bases_pair rfl rfl)
    (fun _ _ _ h => by cases h) (allocaMapGenKpExt_sound rfl) rfl ?hEx140b ?hS140b hM2' ?hN140b
  case hS140b => solve_ext_step
  all_goals try rfl
  intro m3 hM3; have hTerm140 : (genKpBlk 140).term = .br 141 [108, 1, 107, 106, 105, 3, 103, 102, 101, 100, 99, 9, 96] := rfl
  simp only [evalPromotedOps, evalPromotedTerm, hTerm140]
  refine BufFuncMReaches.ret ?_
  dsimp only; rw [envGetList_extVal_eval]; have hBlk141 : mlkemV5GenKp_l1.blocks[141]? = some (genKpBlk 141) := rfl
  refine' bufReaches_br_of_stepExtOpsFast (ecfg := ecfgGenKp) (bases := bases) (symMap := fun _ _ => none) (allocaMap := allocaMapGenKpExt)
    hBlk141 (fun _ => hAlign)
    (bases_pair rfl rfl)
    (fun _ _ _ h => by cases h) (allocaMapGenKpExt_sound rfl) rfl ?hEx141 ?hS141 hM3 ?hN141
  case hS141 => solve_ext_step
  all_goals try rfl
  intro m4 hM4; have hBlk142 : mlkemV5GenKp_l1.blocks[142]? = some (genKpBlk 142) := rfl
  refine' bufReaches_condBr_of_stepExtOpsFast (ecfg := ecfgGenKp) (bases := bases)
    (symMap := fun _ _ => none) (allocaMap := allocaMapGenKpExt) (cond := false)
    hBlk142 (fun _ => hAlign)
    (bases_pair rfl rfl)
    (fun _ _ _ h => by cases h) (allocaMapGenKpExt_sound rfl) rfl ?hExT142 ?hExE142 ?hS142 ?hCEx142 ?hC142 hM4 ?hN142
  case hS142 => solve_ext_step
  all_goals try rfl
  intro m5 hM5; simp only [Bool.false_eq_true, ↓reduceIte]; rcases extBufsMatch_two_extract rfl rfl rfl hM5 with ⟨st5, rfl, hLen5, hM05⟩
  have hKeep5 := extBuf_untouched_range (lo := 17424) (hi := 18976) hM05 rfl rfl
  have hR0 := slice512_of_ext_list 17440 17424 hLen (by decide) hM05 rfl
  have hR1 := slice512_of_ext_list 17952 17968 hLen (by decide) hM05 rfl
  have hR2 := slice512_of_ext_list 18464 18512 hLen (by decide) hM05 rfl
  exact hNext st5 hLen5 hKeep5 hR0 hR1 hR2
private theorem stepInitStackMemset {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {dstVar valVar lenVar : VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {stack : List (BitVec 8)} {R : SepProp}
    (lo len : Nat) (hBase : (ab 0).toNat + 29968 ≤ 2 ^ 64) (hLen : stack.length = 29968) (hHi : lo + len ≤ 29968) (hCall : envCtx.calls 0 1
      { memsetUninitV4Spec 1 with pre := fun args => |==> (memsetUninitV4Spec 1).pre args })
    (hDst : envGet env dstVar = .int .w64 (ab 0 + BitVec.ofNat 64 lo)) (hVal : envGet env valVar = .int .w64 0#64)
    (hLenV : envGet env lenVar = .int .w64 (BitVec.ofNat 64 len))
    (hCont : (ptsTo (ab 0) .full (updateBytes stack lo (List.replicate len 0#8)) ∗ R) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) rest (.int .w64 (ab 0 + BitVec.ofNat 64 lo) :: env) k) :
    (ptsTo (ab 0) .full stack ∗ R) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o)
        (.call 0 1 [dstVar, valVar, lenVar] :: rest) env k := by
  have hArgs : envGetList env [dstVar, valVar, lenVar] =
      [.int .w64 (ab 0 + BitVec.ofNat 64 lo), .int .w64 0#64, .int .w64 (BitVec.ofNat 64 len)] := by
    simp only [envGetList, List.map_cons, List.map_nil, hDst, hVal, hLenV]
  have hToNatLen : (BitVec.ofNat 64 len).toNat = len := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hToNatDst : (ab 0 + BitVec.ofNat 64 lo).toNat + len ≤ 2 ^ 64 := bv64_add_toNat_le hBase hHi
  have hSp := ptsTo_split_slice (base := ab 0) (dq := .full) (bs := stack) (off := lo) (len := len) (by omega) (by omega)
  have hMg := ptsTo_merge_slice (base := ab 0) (dq := .full) (bs := stack) (patch := List.replicate len 0#8)
    (off := lo) (len := len) (by omega) (by omega) List.length_replicate
  have hMidU : ptsTo (ab 0 + BitVec.ofNat 64 lo) .full ((stack.drop lo).take len) ⊢
      |==> ptsToUninit (ab 0 + BitVec.ofNat 64 lo) len := by
    have hML : ((stack.drop lo).take len).length = len := by simp; omega
    exact AtomSep.stackFrame_ptsTo_to_uninit_len hML
  refine wpOps_call_bupd_pre_arm64 (spec := memsetUninitV4Spec 1)
    (F := (ptsTo (ab 0) .full (stack.take lo) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (lo + len)) .full (stack.drop (lo + len))) ∗ R)
    hCall ?_ ?_
  · rw [hSp, hArgs]
    have hR : ((ptsTo (ab 0) .full (stack.take lo) ∗ ptsTo (ab 0 + BitVec.ofNat 64 lo) .full ((stack.drop lo).take len) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (lo + len)) .full (stack.drop (lo + len))) ∗ R) =
        (ptsTo (ab 0 + BitVec.ofNat 64 lo) .full ((stack.drop lo).take len) ∗
        ((ptsTo (ab 0) .full (stack.take lo) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (lo + len)) .full (stack.drop (lo + len))) ∗ R)) := by
      sep_perm
    rw [hR]
    refine arm64V4Arch.logic.sepConj_mono (AtomSep.Entails.trans hMidU (arm64V4Arch.logic.bupd_mono ?_)) (AtomSep.Entails.refl _)
    simp only [memsetUninitV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64, hToNatLen]
    exact arm64V4Arch.logic.pure_sepConj_intro_left hToNatDst (AtomSep.Entails.refl _)
  · intro retVals; rw [hArgs]
    simp only [memsetUninitV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64, hToNatLen]
    have hTr0 : (0#64 : BitVec 64).truncate 8 = 0#8 := rfl; rw [hTr0]
    have hRe : (((ptsTo (ab 0) .full (stack.take lo) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (lo + len)) .full (stack.drop (lo + len))) ∗ R) ∗
        (ptsTo (ab 0 + BitVec.ofNat 64 lo) .full (List.replicate len 0#8) ∗ ⌜retVals = [.int .w64 (ab 0 + BitVec.ofNat 64 lo)]⌝)) =
        (⌜retVals = [.int .w64 (ab 0 + BitVec.ofNat 64 lo)]⌝ ∗ (ptsTo (ab 0) .full (updateBytes stack lo (List.replicate len 0#8)) ∗ R)) := by
      rw [← hMg]; sep_perm
    rw [hRe]
    refine arm64V4Arch.logic.pure_sepConj_elim_left fun hRet => ?_
    rw [hRet]; simpa using hCont
private theorem stepInitStackMemcpy {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {dstVar srcVar lenVar : VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {stack : List (BitVec 8)} {R : SepProp}
    (dstLo srcLo len : Nat) (hBase : (ab 0).toNat + 29968 ≤ 2 ^ 64)
    (hLen : stack.length = 29968) (hDstHi : dstLo + len ≤ 29968) (hSrcHi : srcLo + len ≤ 29968)
    (hDisj : dstLo + len ≤ srcLo ∨ srcLo + len ≤ dstLo) (hCall : envCtx.calls 1 1 { memcpyUninitV4Spec 1 .full ((stack.drop srcLo).take len) with
        pre := fun args => |==> (memcpyUninitV4Spec 1 .full ((stack.drop srcLo).take len)).pre args })
    (hDst : envGet env dstVar = .int .w64 (ab 0 + BitVec.ofNat 64 dstLo)) (hSrc : envGet env srcVar = .int .w64 (ab 0 + BitVec.ofNat 64 srcLo))
    (hLenV : envGet env lenVar = .int .w64 (BitVec.ofNat 64 len))
    (hCont : (ptsTo (ab 0) .full (updateBytes stack dstLo ((stack.drop srcLo).take len)) ∗ R) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) rest (.int .w64 (ab 0 + BitVec.ofNat 64 dstLo) :: env) k) :
    (ptsTo (ab 0) .full stack ∗ R) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o)
        (.call 1 1 [dstVar, srcVar, lenVar] :: rest) env k := by
  have hArgs : envGetList env [dstVar, srcVar, lenVar] = [.int .w64 (ab 0 + BitVec.ofNat 64 dstLo), .int .w64 (ab 0 + BitVec.ofNat 64 srcLo),
       .int .w64 (BitVec.ofNat 64 len)] := by
    simp only [envGetList, List.map_cons, List.map_nil, hDst, hSrc, hLenV]
  have hToNatLen : (BitVec.ofNat 64 len).toNat = len := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hToNatDst : (ab 0 + BitVec.ofNat 64 dstLo).toNat + len ≤ 2 ^ 64 := bv64_add_toNat_le hBase hDstHi
  have hToNatSrc : (ab 0 + BitVec.ofNat 64 srcLo).toNat + len ≤ 2 ^ 64 := bv64_add_toNat_le hBase hSrcHi
  have hSrcLen : ((stack.drop srcLo).take len).length = len := by simp; omega
  have hDstLen : ((stack.drop dstLo).take len).length = len := by simp; omega
  obtain ⟨restP, hSplit, hMerge⟩ := ptsTo_split_two_disjoint (base := ab 0) (dq := .full) (bs := stack)
    (o1 := dstLo) (l1 := len) (o2 := srcLo) (l2 := len) (by omega) (by omega) hDisj (by omega)
  have hMidU : ptsTo (ab 0 + BitVec.ofNat 64 dstLo) .full ((stack.drop dstLo).take len) ⊢
      |==> ptsToUninit (ab 0 + BitVec.ofNat 64 dstLo) len := by
    exact AtomSep.stackFrame_ptsTo_to_uninit_len hDstLen
  refine wpOps_call_bupd_pre_arm64 (spec := memcpyUninitV4Spec 1 .full ((stack.drop srcLo).take len)) (F := restP ∗ R) hCall ?_ ?_
  · rw [hSplit, hArgs]
    have hR : ((ptsTo (ab 0 + BitVec.ofNat 64 dstLo) .full ((stack.drop dstLo).take len) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 srcLo) .full ((stack.drop srcLo).take len) ∗ restP) ∗ R) =
        ((ptsTo (ab 0 + BitVec.ofNat 64 dstLo) .full ((stack.drop dstLo).take len) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 srcLo) .full ((stack.drop srcLo).take len)) ∗ (restP ∗ R)) := by sep_perm
    rw [hR]
    refine arm64V4Arch.logic.sepConj_mono (AtomSep.Entails.trans (bupd_sep_r hMidU) (arm64V4Arch.logic.bupd_mono ?_)) (AtomSep.Entails.refl _)
    simp only [memcpyUninitV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64, hToNatLen]
    exact arm64V4Arch.logic.pure_sepConj_intro_left ⟨hSrcLen, hToNatDst, hToNatSrc⟩ (AtomSep.Entails.refl _)
  · intro retVals; rw [hArgs]
    simp only [memcpyUninitV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
    have hRe : ((restP ∗ R) ∗ (ptsTo (ab 0 + BitVec.ofNat 64 dstLo) .full ((stack.drop srcLo).take len) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 srcLo) .full ((stack.drop srcLo).take len) ∗
        ⌜retVals = [.int .w64 (ab 0 + BitVec.ofNat 64 dstLo)]⌝)) =
        (⌜retVals = [.int .w64 (ab 0 + BitVec.ofNat 64 dstLo)]⌝ ∗
         (ptsTo (ab 0) .full (updateBytes stack dstLo ((stack.drop srcLo).take len)) ∗ R)) := by
      rw [← hMerge _ hSrcLen]; sep_perm
    rw [hRe]
    refine arm64V4Arch.logic.pure_sepConj_elim_left fun hRet => ?_
    rw [hRet]; simpa using hCont
private def b4ExtArgs (col : Nat) : List ExtVal :=
  [.val (.int .w64 (BitVec.ofNat 64 col)), .ptr 0 27899, .ptr 0 28152,
   .val (.int .w64 544#64), .val (.int .w64 256#64), .ptr 0 27888, .ptr 0 30032, .ptr 0 29072, .ptr 0 17424, .ptr 0 8464, .ptr 1 0]
private theorem encodeLE_w128_zero_lo8 :
    (Val.encodeLE .w128 (.v128 0#128)).take 8 = Val.encodeLE .w64 (.int .w64 0#64) := by decide
private theorem encodeLE_w128_zero_hi8 :
    ((Val.encodeLE .w128 (.v128 0#128)).drop 8).take 8 = Val.encodeLE .w64 (.int .w64 0#64) := by decide
private theorem replicate_1632_slice544 (k : Nat) (hk : k < 3) :
    ((List.replicate 1632 (0#8 : BitVec 8)).drop (544 * k)).take 544 = packHalfwordsLE (List.replicate 272 0#16) := by
  rw [← packHalfwordsLE_zero_272, List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega)]
private theorem wpOps_br_of_bufFuncMReaches_genKp {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {blkId nextBlk : BlockId} {ops : List Op} {argVars : List VarId} {env : List Val} {m : BufMem} {F : SepProp}
    {Q : StepOutcome → BufMem → Prop} (hReach : BufFuncMReaches m (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig) env []
        (fun e _ => .ret (.jump nextBlk (envGetList e argVars) [])))
      Q arm64BufRawSem)
    (hCont : ∀ env' m', Q (.jump nextBlk (envGetList env' argVars) []) m' → (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg mlkemV5GenKp_l1 ab
          (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5GenKp_l1.allocas ab ∗ post rets))
          (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5GenKp_l1.allocas ab ∗ tailPost rets))
          (fun o _ => onExit o) nextBlk (envGetList env' argVars)) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) ops env
        (fun env' => wpTerm arm64V4Arch .erased envCtx blkId (wpBlockTerm arm64V4Arch .erased envCtx cfg mlkemV5GenKp_l1 ab
            (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5GenKp_l1.allocas ab ∗ post rets))
            (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5GenKp_l1.allocas ab ∗ tailPost rets))
            (fun o _ => onExit o))
          (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5GenKp_l1.allocas ab ∗ post rets))
          (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5GenKp_l1.allocas ab ∗ tailPost rets))
          (.br nextBlk argVars) env') := by
  have hMap : BufFuncMReaches m (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig) env [] (fun e _ => .ret e))
      (fun env' m' => Q (.jump nextBlk (envGetList env' argVars) []) m') arm64BufRawSem := by
    have hGen : ∀ (os : List Op) (e : List Val) (rs : RegEnv) (m0 : BufMem),
        BufFuncMReaches m0 (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (os.map .orig) e rs
          (fun e' _ => .ret (StepOutcome.jump nextBlk (envGetList e' argVars) []))) Q arm64BufRawSem →
        BufFuncMReaches m0 (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (os.map .orig) e rs (fun e' _ => .ret e'))
          (fun env' m' => Q (.jump nextBlk (envGetList env' argVars) []) m') arm64BufRawSem := by
      intro os; induction os with
      | nil => intro e rs m0 h; cases h with | ret hQ => exact .ret hQ
      | cons op os ih =>
        intro e rs m0 h; cases op with
        | pure _ _ => exact ih _ _ _ h
        | load _ _ => cases h with
            | load_at h1 h2 h3 => exact .load_at h1 h2 (ih _ _ _ h3)
            | load_uninit_at h1 h2 h3 h4 h5 => exact .load_uninit_at h1 h2 h3 h4 (fun bs hbs => ih _ _ _ (h5 bs hbs))
        | store _ _ _ => cases h with | store_at h1 h2 h3 => exact .store_at h1 h2 (ih _ _ _ h3)
        | isaRaw _ _ => cases h with | isaRaw h1 h2 => exact .isaRaw h1 (fun outs hr hl => ih _ _ _ (h2 outs hr hl))
        | assert _ => cases h with | assert h1 h2 => exact .assert h1 (ih _ _ _ h2)
        | undef _ => cases h with | undef hK => exact .undef (fun v hv => ih _ _ _ (hK v hv))
        | _ => cases h
    exact hGen _ _ _ _ hReach
  exact wpOps_of_bufFuncMReaches hMap fun env' m' hQ => hCont env' m' hQ
private theorem phase1B_b4_to_b143_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {col : Nat} {rho stack : List (BitVec 8)} {R : SepProp} (hCalls : GenKpSampleCallsOk envCtx)
    (hCol : col < 3) (hRhoLen : rho.length = 32) (hMat : CryptoGames.MLKEM.Shake128MatrixTerminates rho 3)
    (hAlign : (ab 0).toNat % 16 = 0) (hBase : (ab 0).toNat + 29968 ≤ 2 ^ 64) (hLen : stack.length = 29968)
    (hC10 : (stack.drop 80).take 16 = Val.encodeLE .w128 (.v128 cstC10Val)) (hC00 : (stack.drop 96).take 16 = Val.encodeLE .w128 (.v128 cstC00Val))
    (hPtr144 : (stack.drop 144).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10043#64)))
    (hPtr152 : (stack.drop 152).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 11336#64)))
    (hPtr160 : (stack.drop 160).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10296#64))) (hInit : StackSlots16 stack (b4TailInitSlots rho))
    (hCont : ∀ st' extra hws0 hws1 hws2, st'.length = 29968 →
      (∀ qOff qLen, keepSampleLoop qOff qLen = true → (st'.drop qOff).take qLen = (stack.drop qOff).take qLen) →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed3 rho col 0) (extra + 3))) 256 hws0 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed3 rho col 1) (extra + 3))) 256 hws1 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed3 rho col 2) (extra + 3))) 256 hws2 →
      (st'.drop 17440).take 512 = (packHalfwordsLE hws0).take 512 → (st'.drop 17952).take 512 = (packHalfwordsLE hws1).take 512 →
      (st'.drop 18464).take 512 = (packHalfwordsLE hws2).take 512 →
      (ptsTo (ab 0) .full st' ∗ ptsTo (envCtx.symAddr 3) .discarded keccakRcAtom.bytes ∗ R) ⊢
        GenKpWpBlk envCtx cfg ab onExit post tailPost 143 (b143Args (ab 0) (envCtx.symAddr 3) col)) :
    (ptsTo (ab 0) .full stack ∗ ptsTo (envCtx.symAddr 3) .discarded keccakRcAtom.bytes ∗ R) ⊢
    GenKpWpBlk envCtx cfg ab onExit post tailPost 4 (b4Args (ab 0) (envCtx.symAddr 3) col) := by
  refine arm64WpPromotedBlock_kept29968_intro ?_
  have hB4 : mlkemV5GenKp_l1.blocks[4]? = some (genKpBlk 4) := rfl
  refine wpBlockTerm_step_erased hB4 ?_
  have hSplit4 : (genKpBlk 4).ops = (genKpBlk 4).ops.take 17 ++ (.call 0 1 [9, 5, 3] :: (genKpBlk 4).ops.drop 18) := rfl; rw [hSplit4]
  let bases := basesKeccak (ab 0) (envCtx.symAddr 3) 0
  have hEntry4 : (b4Args (ab 0) (envCtx.symAddr 3) col).reverse = (b4ExtArgs col).reverse.map (ExtVal.eval bases) := rfl; rw [hEntry4]
  let eb0 := stackExtBuf (ab 0) stack []
  have hEb0 : eb0.Matches bases (.init (ab 0) .full stack) := stackExtBuf_matches hLen (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
  have hStep4 : stepExtOpsFast ecfgGenKp (fun _ _ => none) allocaMapGenKpExt ((genKpBlk 4).ops.take 17)
      (b4ExtArgs col).reverse [eb0, rcExtBuf (envCtx.symAddr 3)] =
      stepExtOpsFast ecfgGenKp (fun _ _ => none) allocaMapGenKpExt ((genKpBlk 4).ops.take 17)
      (b4ExtArgs col).reverse [eb0, rcExtBuf (envCtx.symAddr 3)] := rfl
  reduce_ext_rhs hStep4
  refine wpOps_ext_two rfl rfl hAlign rfl rfl rfl hEb0 rfl hStep4 rfl rfl rfl rfl fun st1 hLen1 hM1 => ?_
  have hKeep1 := extBuf_untouched_range (lo := 29072) (hi := 29096) hM1 rfl rfl; have hZ128 := (hM1.get_slot128 (off := 29072) (v := 0#128) rfl).2
  have hZ0 : (st1.drop 29072).take 8 = Val.encodeLE .w64 (.int .w64 0#64) := by
    have hT := congrArg (List.take 8) hZ128; rw [List.take_take, Nat.min_eq_left (by decide), encodeLE_w128_zero_lo8] at hT; exact hT
  have hZ1 : (st1.drop 29080).take 8 = Val.encodeLE .w64 (.int .w64 0#64) := by
    have hT := congrArg (fun l => (l.drop 8).take 8) hZ128
    rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by decide), encodeLE_w128_zero_hi8] at hT; exact hT
  have hZ2 : (st1.drop 29088).take 8 = Val.encodeLE .w64 (.int .w64 0#64) := (hM1.get_slot64 (off := 29088) (v := 0#64) rfl).2
  refine stepInitStackMemset 17424 1632 hBase hLen1 (by decide) hCalls.memset_ok rfl rfl rfl ?_
  set st2 := updateBytes st1 17424 (List.replicate 1632 0#8)
  have hLen2 : st2.length = 29968 := (updateBytes_length (by rw [List.length_replicate, hLen1]; decide)).trans hLen1
  have hKeep2 : ∀ qOff qLen, keepOutside 17424 19056 qOff qLen = true → (st2.drop qOff).take qLen = (st1.drop qOff).take qLen := by
    intro qOff qLen hQ; simp only [keepOutside, Bool.or_eq_true, Nat.ble_eq] at hQ
    exact updateBytes_slice_disjoint (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega)
  have hZeroSlice : (st2.drop 17424).take 1632 = List.replicate 1632 0#8 := by
    have h := updateBytes_slice_eq (bs := st1) (patch := List.replicate 1632 0#8) (off := 17424) (by rw [List.length_replicate, hLen1]; decide)
    rw [List.length_replicate] at h; exact h
  have hHws_k : ∀ k, k < 3 → (st2.drop (17424 + 544 * k)).take 544 = packHalfwordsLE (List.replicate 272 0#16) := fun k hk => by
    have h := congrArg (fun l => (l.drop (544 * k)).take 544) hZeroSlice
    rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega), replicate_1632_slice544 k hk] at h; exact h
  have hKeepPre : ∀ qOff qLen, keepSampleLoop qOff qLen = true → (st2.drop qOff).take qLen = (stack.drop qOff).take qLen := by
    intro qOff qLen hQ; simp only [keepSampleLoop, keepOutside, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hQ
    rw [hKeep2 qOff qLen (by simp [keepOutside]; omega), hKeep1 qOff qLen (by simp; omega)]
  have hC10_2 : (st2.drop 80).take 16 = Val.encodeLE .w128 (.v128 cstC10Val) := by rw [hKeepPre 80 16 (by decide)]; exact hC10
  have hC00_2 : (st2.drop 96).take 16 = Val.encodeLE .w128 (.v128 cstC00Val) := by rw [hKeepPre 96 16 (by decide)]; exact hC00
  have hPtr144_2 : (st2.drop 144).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10043#64)) := by rw [hKeepPre 144 8 (by decide)]; exact hPtr144
  have hPtr152_2 : (st2.drop 152).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 11336#64)) := by rw [hKeepPre 152 8 (by decide)]; exact hPtr152
  have hPtr160_2 : (st2.drop 160).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10296#64)) := by rw [hKeepPre 160 8 (by decide)]; exact hPtr160
  have hInit_2 : StackSlots16 st2 (b4TailInitSlots rho) := stackSlots16_preserve b4TailInitOffs hKeepPre rfl (by decide) hInit
  let StopCol : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ st' extra hws0 hws1 hws2, out = .jump 143 (b143Args (ab 0) (envCtx.symAddr 3) col) [] ∧
      m' = [.init (ab 0) .full st', .init (envCtx.symAddr 3) .discarded keccakRcAtom.bytes] ∧
      st'.length = 29968 ∧
      (∀ qOff qLen, keepSampleLoop qOff qLen = true → (st'.drop qOff).take qLen = (stack.drop qOff).take qLen) ∧
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed3 rho col 0) (extra + 3))) 256 hws0 ∧
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed3 rho col 1) (extra + 3))) 256 hws1 ∧
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (shake128Seed3 rho col 2) (extra + 3))) 256 hws2 ∧
      (st'.drop 17440).take 512 = (packHalfwordsLE hws0).take 512 ∧
      (st'.drop 17952).take 512 = (packHalfwordsLE hws1).take 512 ∧
      (st'.drop 18464).take 512 = (packHalfwordsLE hws2).take 512
  have hTerm4 : (genKpBlk 4).term = .br 5 [39, 73, 72, 71, 70, 69, 68, 67, 60, 66, 65, 64, 26, 35, 5, 11, 12,
       19, 23, 30, 3, 18, 42, 37, 43, 20, 33, 36, 28, 25, 24, 4, 13, 22, 21] := rfl
  rw [hTerm4]; have hPair2 : (ptsTo (ab 0) .full st2 ∗ ptsTo (envCtx.symAddr 3) .discarded keccakRcAtom.bytes ∗ R) =
      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full st2, .init (envCtx.symAddr 3) .discarded keccakRcAtom.bytes] ∗ R) := by
    rw [interpBufMem_pair_init]; sep_perm
  rw [hPair2]
  refine wpOps_br_of_bufFuncMReaches_genKp (F := R) (Q := fun out m' => match out with
      | .jump nb nvs nrs => BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase StopCol nb nvs nrs m' arm64BufRawSem
      | _ => False) ?_ fun env' m' hReach => ?_
  · dsimp only [List.map, ExtVal.eval, bases, basesKeccak]
    exact phase1B_col_to_b139_ok (symAddr := envCtx.symAddr) (ab := ab) (tls := cfg.tlsBase) (Stop := StopCol) (rs := [])
      hCol hRhoLen hMat hAlign hLen2 hC00_2 hPtr144_2 hPtr152_2 hPtr160_2 hInit_2
      (by rw [hKeep2 29072 8 (by decide)]; exact hZ0)
      (by rw [hKeep2 29080 8 (by decide)]; exact hZ1)
      (by rw [hKeep2 29088 8 (by decide)]; exact hZ2)
      (hHws_k 0 (by decide)) (hHws_k 1 (by decide)) (hHws_k 2 (by decide))
      (fun st3 extra hws0 hws1 hws2 hLen3 hKeep3 hCl0 hCl1 hCl2 hH0 hH1 hH2 =>
        b139_b142_ok hAlign hLen3 (by rw [hKeep3 80 16 (by decide)]; exact hC10_2) (fun st4 hLen4 hKeep4 hR0 hR1 hR2 =>
            BufReaches.done _ _ _ _ ⟨st4, extra, hws0, hws1, hws2, rfl, rfl, hLen4, (fun qOff qLen hQ => by
                have hK4 : keepOutside 17424 18976 qOff qLen = true := by
                  simp only [keepSampleLoop, keepOutside, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hQ ⊢; omega
                rw [hKeep4 _ _ hK4, hKeep3 _ _ hQ, hKeepPre _ _ hQ]),
              hCl0, hCl1, hCl2,
              (by rw [hR0, ← hH0, List.take_take, Nat.min_eq_left (by decide)]),
              (by rw [hR1, ← hH1, List.take_take, Nat.min_eq_left (by decide)]),
              (by rw [hR2, ← hH2, List.take_take, Nat.min_eq_left (by decide)])⟩))
  dsimp only at hReach
  refine arm64WpPromotedBlock_kept29968_elim hBase ?_
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_genKp_sample (F := R)
    (bufReaches_keptAllocaPlan hReach) ?_ (fun _ _ _ ⟨_, _, _, _, _, hOut, _⟩ => by cases hOut)
  intro nb' nvs' nrs' m'' ⟨st', extra, hws0, hws1, hws2, hOut, hm'', hLen', hKeep', hCl0, hCl1, hCl2, hR0, hR1, hR2⟩
  cases hOut; subst hm''
  have hPair' : (interpBufMem arm64V4Arch.logic [.init (ab 0) .full st', .init (envCtx.symAddr 3) .discarded keccakRcAtom.bytes] ∗ R) =
      (ptsTo (ab 0) .full st' ∗ ptsTo (envCtx.symAddr 3) .discarded keccakRcAtom.bytes ∗ R) := by
    rw [interpBufMem_pair_init]; sep_perm
  rw [hPair']
  exact hCont st' extra hws0 hws1 hws2 hLen' hKeep' hCl0 hCl1 hCl2 hR0 hR1 hR2
private def tripleMemcpy (st : List (BitVec 8)) (srcOff dstAOff : Nat) : List (BitVec 8) :=
  let st1 := updateBytes st 10040 ((st.drop srcOff).take 512)
  let st2 := updateBytes st1 27888 ((st1.drop 10032).take 520)
  updateBytes st2 dstAOff ((st2.drop 27896).take 512)
private theorem tripleMemcpy_length {st : List (BitVec 8)} {srcOff dstAOff : Nat}
    (hLen : st.length = 29968) (_hSrc : srcOff + 512 ≤ 29968) (hDst : dstAOff + 512 ≤ 29968) :
    (tripleMemcpy st srcOff dstAOff).length = 29968 := by
  dsimp only [tripleMemcpy]
  have h1 : (updateBytes st 10040 ((st.drop srcOff).take 512)).length = 29968 :=
    (updateBytes_length (by rw [List.length_take, List.length_drop, hLen]; omega)).trans hLen
  have h2 : (updateBytes (updateBytes st 10040 ((st.drop srcOff).take 512)) 27888
      (((updateBytes st 10040 ((st.drop srcOff).take 512)).drop 10032).take 520)).length = 29968 :=
    (updateBytes_length (by rw [List.length_take, List.length_drop, h1]; omega)).trans h1
  exact (updateBytes_length (by rw [List.length_take, List.length_drop, h2]; omega)).trans h2
private theorem tripleMemcpy_written {st : List (BitVec 8)} {srcOff dstAOff : Nat}
    (hLen : st.length = 29968) (hSrc : srcOff + 512 ≤ 29968) (hDst : dstAOff + 512 ≤ 29968) :
    ((tripleMemcpy st srcOff dstAOff).drop dstAOff).take 512 = (st.drop srcOff).take 512 := by
  dsimp only [tripleMemcpy]
  set st1 := updateBytes st 10040 ((st.drop srcOff).take 512)
  have hL1 : st1.length = 29968 := (updateBytes_length (by rw [List.length_take, List.length_drop, hLen]; omega)).trans hLen
  set st2 := updateBytes st1 27888 ((st1.drop 10032).take 520)
  have hL2 : st2.length = 29968 := (updateBytes_length (by rw [List.length_take, List.length_drop, hL1]; omega)).trans hL1
  have hSl3 := updateBytes_slice_eq (bs := st2) (patch := (st2.drop 27896).take 512) (off := dstAOff) (by simp [hL2]; omega)
  have hSl2 := updateBytes_slice_eq (bs := st1) (patch := (st1.drop 10032).take 520) (off := 27888) (by simp [hL1])
  have hSl1 := updateBytes_slice_eq (bs := st) (patch := (st.drop srcOff).take 512) (off := 10040) (by simp; omega)
  rw [show ((st2.drop 27896).take 512).length = 512 by simp [hL2]] at hSl3; rw [show ((st1.drop 10032).take 520).length = 520 by simp [hL1]] at hSl2
  rw [show ((st.drop srcOff).take 512).length = 512 by simp; omega] at hSl1
  have hT2 := congrArg (fun l => (l.drop 8).take 512) hSl2
  rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by decide),
      List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by decide)] at hT2
  rw [hSl3, hT2, hSl1]
private theorem tripleMemcpy_disjoint {st : List (BitVec 8)} {srcOff dstAOff qOff qLen : Nat}
    (hLen : st.length = 29968) (hSrc : srcOff + 512 ≤ 29968) (hDst : dstAOff + 512 ≤ 29968)
    (hD1 : keepOutside 10040 10552 qOff qLen = true) (hD2 : keepOutside 27888 28408 qOff qLen = true)
    (hD3 : keepOutside dstAOff (dstAOff + 512) qOff qLen = true) :
    ((tripleMemcpy st srcOff dstAOff).drop qOff).take qLen = (st.drop qOff).take qLen := by
  dsimp only [tripleMemcpy]
  set st1 := updateBytes st 10040 ((st.drop srcOff).take 512)
  have hL1 : st1.length = 29968 := (updateBytes_length (by rw [List.length_take, List.length_drop, hLen]; omega)).trans hLen
  set st2 := updateBytes st1 27888 ((st1.drop 10032).take 520)
  have hL2 : st2.length = 29968 := (updateBytes_length (by rw [List.length_take, List.length_drop, hL1]; omega)).trans hL1
  simp only [keepOutside, Bool.or_eq_true, Nat.ble_eq] at hD1 hD2 hD3
  rw [updateBytes_slice_disjoint (by simp [hL2]; omega) (by simp [hL2]; omega), updateBytes_slice_disjoint (by simp [hL1]) (by simp [hL1]; omega),
      updateBytes_slice_disjoint (by simp; omega) (by simp [hLen, show min 512 (29968 - srcOff) = 512 by omega]; omega)]
private def keepCopyOut (col qOff qLen : Nat) : Bool :=
  keepOutside 10040 10552 qOff qLen &&
  keepOutside 18976 18984 qOff qLen &&
  keepOutside 27888 28408 qOff qLen &&
  keepOutside (3792 + 512 * col) (3792 + 512 * col + 512) qOff qLen &&
  keepOutside (3792 + 1536 + 512 * col) (3792 + 1536 + 512 * col + 512) qOff qLen &&
  keepOutside (3792 + 3072 + 512 * col) (3792 + 3072 + 512 * col + 512) qOff qLen
private theorem col_done_eq_decide {col : Nat} (hCol : col < 3) :
    ((BitVec.ofNat 64 col + 1#64) - 3#64 == 0#64) = decide (col = 2) := by
  have : col = 0 ∨ col = 1 ∨ col = 2 := by omega
  rcases this with rfl | rfl | rfl <;> decide
private def b143ExtArgs (col : Nat) : List ExtVal :=
  [.val (.int .w64 (BitVec.ofNat 64 col + 1#64)), .val (.int .w64 0#64), .val (.int .w64 544#64),
   .ptr 0 27888, .ptr 0 30032, .ptr 0 29072, .val (.int .w64 (BitVec.ofNat 64 col)), .ptr 0 17424, .ptr 0 8464, .ptr 1 0]
private def b144ExtArgs (col : Nat) : List ExtVal :=
  [.val (.int .w64 0#64), .val (.int .w64 (BitVec.ofNat 64 col + 1#64)), .val (.int .w64 544#64),
   .val (.int .w64 1#64), .ptr 0 27888, .ptr 0 30032, .ptr 0 29072, .ptr 0 (3792 + 512 * col), .ptr 0 17424, .ptr 0 8464, .ptr 1 0]
private def b145ExtArgs (col : Nat) : List ExtVal :=
  [.val (.int .w64 (BitVec.ofNat 64 col + 1#64)), .val (.int .w64 544#64),
   .ptr 0 27888, .ptr 0 30032, .ptr 0 29072, .ptr 0 (3792 + 512 * col), .ptr 0 17424, .ptr 0 8464, .ptr 1 0]
private def b3ExtArgs (col : Nat) : List ExtVal :=
  [.val (.int .w64 (BitVec.ofNat 64 col + 1#64)), .val (.int .w64 544#64),
   .ptr 0 27888, .ptr 0 30032, .ptr 0 29072, .ptr 0 17424, .ptr 0 8464, .ptr 1 0]
private theorem sepEntails_ite_bool {P : SepProp} {c c' : Bool} {t e : SepProp}
    (hc : c = c') (h : P ⊢ (if c' = true then t else e)) : P ⊢ (if c = true then t else e) := by
  rw [hc]; exact h
private theorem wpBlockTerm_args_eq {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {onExit : ProcessOutcome → Prop} {blk : BlockId} {vs vs' : List Val} {P : SepProp} (hEq : vs = vs')
    (h : P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg mlkemV5GenKp_l1 ab post tailPost (fun o _ => onExit o) blk vs') :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg mlkemV5GenKp_l1 ab post tailPost (fun o _ => onExit o) blk vs := by
  rw [hEq]; exact h
private theorem stepTripleMemcpy {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {k : List Val → SepProp} {R : SepProp} {c1d c1s c1l : VarId} {ops1 ops2 ops3 : List Op}
    {senv0 senv1 senv2 senv3 : List ExtVal} {st : List (BitVec 8)} {srcOff dstAOff : Nat}
    (hCalls : GenKpSampleCallsOk envCtx) (hAlign : (ab 0).toNat % 16 = 0) (hBase : (ab 0).toNat + 29968 ≤ 2 ^ 64) (hLen : st.length = 29968)
    (hSrc : srcOff + 512 ≤ 29968) (hSrcDisj : 10040 + 512 ≤ srcOff) (hDst : dstAOff + 512 ≤ 29968) (hDstDisj : dstAOff + 512 ≤ 27896)
    (hEx0 : extEnvAllExact senv0 = true)
    (h1d : envGet (senv0.map (ExtVal.eval (basesKeccak (ab 0) (envCtx.symAddr 3) 0))) c1d = .int .w64 (ab 0 + 10040#64))
    (h1s : envGet (senv0.map (ExtVal.eval (basesKeccak (ab 0) (envCtx.symAddr 3) 0))) c1s = .int .w64 (ab 0 + BitVec.ofNat 64 srcOff))
    (h1l : envGet (senv0.map (ExtVal.eval (basesKeccak (ab 0) (envCtx.symAddr 3) 0))) c1l = .int .w64 512#64)
    (hS1 : stepExtOpsFast ecfgGenKp (fun _ _ => none) allocaMapGenKpExt ops1 (.ptr 0 10040 :: senv0)
        [stackExtBuf (ab 0) (updateBytes st 10040 ((st.drop srcOff).take 512)) [], rcExtBuf (envCtx.symAddr 3)] =
        some (senv1, [stackExtBuf (ab 0) (updateBytes st 10040 ((st.drop srcOff).take 512)) [], rcExtBuf (envCtx.symAddr 3)]))
    (hEx1 : extEnvAllExact senv1 = true)
    (h2d : envGet (senv1.map (ExtVal.eval (basesKeccak (ab 0) (envCtx.symAddr 3) 0))) 2 = .int .w64 (ab 0 + 27888#64))
    (h2s : envGet (senv1.map (ExtVal.eval (basesKeccak (ab 0) (envCtx.symAddr 3) 0))) 0 = .int .w64 (ab 0 + 10032#64))
    (h2l : envGet (senv1.map (ExtVal.eval (basesKeccak (ab 0) (envCtx.symAddr 3) 0))) 4 = .int .w64 520#64)
    (hS2 : stepExtOpsFast ecfgGenKp (fun _ _ => none) allocaMapGenKpExt ops2 (.ptr 0 27888 :: senv1)
        [stackExtBuf (ab 0) (updateBytes (updateBytes st 10040 ((st.drop srcOff).take 512)) 27888 (((updateBytes st 10040 ((st.drop srcOff).take 512)).drop 10032).take 520)) [], rcExtBuf (envCtx.symAddr 3)] =
        some (senv2, [stackExtBuf (ab 0) (updateBytes (updateBytes st 10040 ((st.drop srcOff).take 512)) 27888 (((updateBytes st 10040 ((st.drop srcOff).take 512)).drop 10032).take 520)) [], rcExtBuf (envCtx.symAddr 3)]))
    (hEx2 : extEnvAllExact senv2 = true)
    (h3d : envGet (senv2.map (ExtVal.eval (basesKeccak (ab 0) (envCtx.symAddr 3) 0))) 6 = .int .w64 (ab 0 + BitVec.ofNat 64 dstAOff))
    (h3s : envGet (senv2.map (ExtVal.eval (basesKeccak (ab 0) (envCtx.symAddr 3) 0))) 0 = .int .w64 (ab 0 + 27896#64))
    (h3l : envGet (senv2.map (ExtVal.eval (basesKeccak (ab 0) (envCtx.symAddr 3) 0))) 4 = .int .w64 512#64)
    (hS3 : stepExtOpsFast ecfgGenKp (fun _ _ => none) allocaMapGenKpExt ops3 (.ptr 0 dstAOff :: senv2)
      [stackExtBuf (ab 0) (tripleMemcpy st srcOff dstAOff) [], rcExtBuf (envCtx.symAddr 3)] =
      some (senv3, [stackExtBuf (ab 0) (tripleMemcpy st srcOff dstAOff) [], rcExtBuf (envCtx.symAddr 3)]))
    (hEx3 : extEnvAllExact senv3 = true)
    (hCont : (ptsTo (ab 0) .full (tripleMemcpy st srcOff dstAOff) ∗ ptsTo (envCtx.symAddr 3) .discarded keccakRcAtom.bytes ∗ R) ⊢
      k (senv3.map (ExtVal.eval (basesKeccak (ab 0) (envCtx.symAddr 3) 0)))) :
    (ptsTo (ab 0) .full st ∗ ptsTo (envCtx.symAddr 3) .discarded keccakRcAtom.bytes ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o)
        (.call 1 1 [c1d, c1s, c1l] :: (ops1 ++ (.call 1 1 [2, 0, 4] :: (ops2 ++ (.call 1 1 [6, 0, 4] :: ops3)))))
        (senv0.map (ExtVal.eval (basesKeccak (ab 0) (envCtx.symAddr 3) 0))) k := by
  let bases := basesKeccak (ab 0) (envCtx.symAddr 3) 0
  have hEmpty : ∀ s, s.length = 29968 → (stackExtBuf (ab 0) s []).Matches bases (.init (ab 0) .full s) :=
    fun s hL => stackExtBuf_matches hL (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
  refine stepInitStackMemcpy 10040 srcOff 512 hBase hLen (by decide) hSrc (Or.inl hSrcDisj) (hCalls.memcpy_ok _) h1d h1s h1l ?_
  set st1 := updateBytes st 10040 ((st.drop srcOff).take 512)
  have hL1 : st1.length = 29968 := (updateBytes_length (by rw [List.length_take, List.length_drop, hLen]; omega)).trans hLen
  change _ ⊢ wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) _ ((ExtVal.ptr 0 10040 :: senv0).map (ExtVal.eval bases)) _
  refine wpOps_ext_two rfl rfl hAlign rfl rfl rfl (hEmpty st1 hL1) (by simp [extEnvAllExact, extValIsExact, hEx0]) hS1 hEx1 rfl rfl rfl fun st1b hL1b hM1b => ?_
  have hEq1 : st1b = st1 := extBuf_untouched_all hM1b rfl rfl hL1 hL1b; subst st1b
  refine stepInitStackMemcpy 27888 10032 520 hBase hL1 (by decide) (by decide) (Or.inr (by decide)) (hCalls.memcpy_ok _) h2d h2s h2l ?_
  set st2 := updateBytes st1 27888 ((st1.drop 10032).take 520)
  have hL2 : st2.length = 29968 := (updateBytes_length (by rw [List.length_take, List.length_drop, hL1]; omega)).trans hL1
  change _ ⊢ wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) _ ((ExtVal.ptr 0 27888 :: senv1).map (ExtVal.eval bases)) _
  refine wpOps_ext_two rfl rfl hAlign rfl rfl rfl (hEmpty st2 hL2) (by simp [extEnvAllExact, extValIsExact, hEx1]) hS2 hEx2 rfl rfl rfl fun st2b hL2b hM2b => ?_
  have hEq2 : st2b = st2 := extBuf_untouched_all hM2b rfl rfl hL2 hL2b; subst st2b
  refine stepInitStackMemcpy dstAOff 27896 512 hBase hL2 hDst (by decide) (Or.inl hDstDisj) (hCalls.memcpy_ok _) h3d h3s h3l ?_
  have hL3 : (tripleMemcpy st srcOff dstAOff).length = 29968 := tripleMemcpy_length hLen hSrc hDst
  change _ ⊢ wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) _ (.int .w64 (bases 0 + BitVec.ofNat 64 dstAOff) :: _) _
  rw [← extVal_eval_ptr bases 0 dstAOff]
  change _ ⊢ wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) _ ((ExtVal.ptr 0 dstAOff :: senv2).map (ExtVal.eval bases)) _
  rw [← List.append_nil ops3]
  refine wpOps_ext_two rfl rfl hAlign rfl rfl rfl (hEmpty _ hL3) (by simp [extEnvAllExact, extValIsExact, hEx2]) hS3 hEx3 rfl rfl rfl fun st3b hL3b hM3b => ?_
  have hEq3 : st3b = tripleMemcpy st srcOff dstAOff := extBuf_untouched_all hM3b rfl rfl hL3 hL3b; subst st3b; simpa only [wpOps] using hCont
set_option maxRecDepth 4096 in
private theorem phase1B_b143_b145_b3_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {col : Nat} {stack : List (BitVec 8)} {R : SepProp}
    (hCalls : GenKpSampleCallsOk envCtx) (hCol : col < 3)
    (hAlign : (ab 0).toNat % 16 = 0) (hBase : (ab 0).toNat + 29968 ≤ 2 ^ 64) (hLen : stack.length = 29968)
    (hSlot56 : (stack.drop 56).take 8 = leBytes64 (ab 0 + 3792#64)) (hSlot64 : (stack.drop 64).take 8 = leBytes64 (ab 0 + 17440#64))
    (hSlot72 : (stack.drop 72).take 8 = leBytes64 (ab 0 + 28152#64)) (hSlot136 : (stack.drop 136).take 8 = leBytes64 (ab 0 + 27899#64))
    (hCont : ∀ st', st'.length = 29968 → (∀ qOff qLen, keepCopyOut col qOff qLen = true → (st'.drop qOff).take qLen = (stack.drop qOff).take qLen) →
      (st'.drop (3792 + 512 * col)).take 512 = (stack.drop 17440).take 512 →
      (st'.drop (3792 + 1536 + 512 * col)).take 512 = (stack.drop 17952).take 512 →
      (st'.drop (3792 + 3072 + 512 * col)).take 512 = (stack.drop 18464).take 512 →
      (ptsTo (ab 0) .full st' ∗ ptsTo (envCtx.symAddr 3) .discarded keccakRcAtom.bytes ∗ R) ⊢
      if col = 2 then GenKpWpBlk envCtx cfg ab onExit post tailPost 146 (b146Args (ab 0))
      else GenKpWpBlk envCtx cfg ab onExit post tailPost 4 (b4Args (ab 0) (envCtx.symAddr 3) (col + 1))) :
    (ptsTo (ab 0) .full stack ∗ ptsTo (envCtx.symAddr 3) .discarded keccakRcAtom.bytes ∗ R) ⊢
    GenKpWpBlk envCtx cfg ab onExit post tailPost 143 (b143Args (ab 0) (envCtx.symAddr 3) col) := by
  let bases := basesKeccak (ab 0) (envCtx.symAddr 3) 0
  have hEmptyBuf : ∀ st, st.length = 29968 → (stackExtBuf (ab 0) st []).Matches bases (.init (ab 0) .full st) :=
    fun st hL => stackExtBuf_matches hL (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
  -- Block 143
  refine arm64WpPromotedBlock_kept29968_intro ?_
  have hB143 : mlkemV5GenKp_l1.blocks[143]? = some (genKpBlk 143) := rfl
  refine wpBlockTerm_step_erased hB143 ?_
  have hSplit143 : (genKpBlk 143).ops = (genKpBlk 143).ops.take 17 ++ (.pure (.bin .add .w64) [15, 0] ::
        (((genKpBlk 143).ops.drop 18).take 4 ++ (.call 1 1 [0, 8, 13] :: (((genKpBlk 143).ops.drop 23).take 8 ++ (.call 1 1 [2, 0, 4] ::
            (((genKpBlk 143).ops.drop 32).take 9 ++ (.call 1 1 [6, 0, 4] :: (genKpBlk 143).ops.drop 42))))))) := rfl
  rw [hSplit143]
  let eb143 := stackExtBuf (ab 0) stack [(56, .w64, .ptr 0 3792), (64, .w64, .ptr 0 17440)]
  have hEb143 : eb143.Matches bases (.init (ab 0) .full stack) := stackExtBuf_matches hLen (fun o w ev hm => by
      simp at hm; rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact extBuf_slotPtr_of_slice (by decide) hSlot56
      · exact extBuf_slotPtr_of_slice (by decide) hSlot64) (fun _ _ h => by cases h)
  have hEntry143 : (b143Args (ab 0) (envCtx.symAddr 3) col).reverse = (b143ExtArgs col).reverse.map (ExtVal.eval bases) := rfl; rw [hEntry143]
  refine' wpOps_ext_two rfl rfl hAlign rfl rfl rfl hEb143 rfl ?hS143a ?hExS143a ?hBS143a ?hDS143a ?hLS143a ?hN143a
  case hS143a => solve_ext_step
  all_goals try rfl
  intro st143_0 hLen143_0 hM143_0; have hEq143_0 : st143_0 = stack := extBuf_untouched_all hM143_0 rfl rfl hLen hLen143_0; subst st143_0
  have hColShlBV : BitVec.ofNat 64 col <<< ((9#64).toNat % W.w64.bits) = BitVec.ofNat 64 (512 * col) := by
    have hC : col = 0 ∨ col = 1 ∨ col = 2 := by omega
    rcases hC with hC | hC | hC <;> (rw [hC]; decide)
  refine wpOps_cons_pure_val_arm64 (.int .w64 (bases 0 + BitVec.ofNat 64 (3792 + 512 * col))) ?_ ?_
  · dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, ExtVal.eval, bases, basesKeccak]
    simp only [evalCorePureOp, evalBinOp, Val.asInt, argAt, List.getD_cons_zero, List.getD_cons_succ,
      ↓reduceDIte, hColShlBV, bv64_add_ofNat_add]
  rw [← extVal_eval_ptr bases 0 (3792 + 512 * col)]
  change _ ⊢ wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) _ ((ExtVal.ptr 0 (3792 + 512 * col) :: _).map (ExtVal.eval bases)) _
  refine' wpOps_ext_two rfl rfl hAlign rfl rfl rfl (hEmptyBuf stack hLen) rfl ?hS143b ?hExS143b ?hBS143b ?hDS143b ?hLS143b ?hN143b
  case hS143b => solve_ext_step
  all_goals try rfl
  intro st143_0b hLen143_0b hM143_0b; have hEq143_0b : st143_0b = stack := extBuf_untouched_all hM143_0b rfl rfl hLen hLen143_0b; subst st143_0b
  set st143_3 := tripleMemcpy stack 17440 (3792 + 512 * col)
  have hSt143Eq : st143_3 = tripleMemcpy stack 17440 (3792 + 512 * col) := rfl
  have hLen143_3 : st143_3.length = 29968 := tripleMemcpy_length hLen (by decide) (by omega)
  refine' stepTripleMemcpy (srcOff := 17440) (dstAOff := 3792 + 512 * col) hCalls hAlign hBase hLen (by decide) (by decide) (by omega) (by omega) rfl rfl rfl rfl
    ?hS143c ?hEx143c ?h2d43 ?h2s43 ?h2l43 ?hS143d ?hEx143d ?h3d43 ?h3s43 ?h3l43 ?hS143e ?hEx143e ?hN143e
  case hS143c => solve_ext_step
  case hS143d => solve_ext_step
  case hS143e => solve_ext_step
  case h3d43 =>
    dsimp only [envGet, List.getD, List.map, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [extVal_eval_ptr]; rfl
  all_goals try rfl
  have hTerm143 : (genKpBlk 143).term = .condBr 2 3 [7, 58, 57, 56, 55, 53, 52, 51] 144 [59, 44, 58, 40, 57, 56, 55, 33, 53, 52, 51] := rfl
  rw [hTerm143]; refine wpTerm_condBr_false_erased ?_ ?_
  · dsimp only [envGet, List.getD, List.map, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, ExtVal.eval]
    simp only [evalCorePureOp, evalCmpPred, evalBinOp, Val.asInt, Val.asBool, argAt,
      List.getD_cons_zero, List.getD_cons_succ, ↓reduceDIte]; decide
  refine wpBlockTerm_args_eq (vs' := (b144ExtArgs col).map (ExtVal.eval bases)) ?_ ?_
  · rw [envGetList_extVal_eval]; rfl
  -- Block 144
  have hB144 : mlkemV5GenKp_l1.blocks[144]? = some (genKpBlk 144) := rfl
  refine wpBlockTerm_step_erased hB144 ?_
  have hSplit144 : (genKpBlk 144).ops = (genKpBlk 144).ops.take 16 ++ (.call 1 1 [0, 8, 11] ::
        (((genKpBlk 144).ops.drop 17).take 8 ++ (.call 1 1 [2, 0, 4] ::
          (((genKpBlk 144).ops.drop 26).take 9 ++ (.call 1 1 [6, 0, 4] :: (genKpBlk 144).ops.drop 36))))) := rfl
  rw [hSplit144, ← List.map_reverse]
  have hSlot64_143 : (st143_3.drop 64).take 8 = leBytes64 (ab 0 + 17440#64) := by
    rw [hSt143Eq, tripleMemcpy_disjoint hLen (by decide) (by omega) (by decide) (by decide)
      (by simp only [keepOutside, Bool.or_eq_true, Nat.ble_eq]; omega)]; exact hSlot64
  let eb144 := stackExtBuf (ab 0) st143_3 [(64, .w64, .ptr 0 17440)]
  have hEb144 : eb144.Matches bases (.init (ab 0) .full st143_3) := stackExtBuf_matches hLen143_3 (fun o w ev hm => by
      simp at hm; rcases hm with ⟨rfl, rfl, rfl⟩; exact extBuf_slotPtr_of_slice (by decide) hSlot64_143) (fun _ _ h => by cases h)
  refine' wpOps_ext_two rfl rfl hAlign rfl rfl rfl hEb144 rfl ?hS144a ?hExS144a ?hBS144a ?hDS144a ?hLS144a ?hN144a
  case hS144a => solve_ext_step
  all_goals try rfl
  intro st144_0 hLen144_0 hM144_0; have hKeep144_0 := extBuf_untouched_range (lo := 18976) (hi := 18984) hM144_0 rfl rfl
  set st144_3 := tripleMemcpy st144_0 17952 (3792 + 1536 + 512 * col)
  have hSt144Eq : st144_3 = tripleMemcpy st144_0 17952 (3792 + 1536 + 512 * col) := rfl
  have hLen144_3 : st144_3.length = 29968 := tripleMemcpy_length hLen144_0 (by decide) (by omega)
  refine' stepTripleMemcpy (srcOff := 17952) (dstAOff := 3792 + 1536 + 512 * col) hCalls hAlign hBase hLen144_0 (by decide) (by decide) (by omega) (by omega) rfl rfl rfl rfl
    ?hS144b ?hEx144b ?h2d44 ?h2s44 ?h2l44 ?hS144c ?hEx144c ?h3d44 ?h3s44 ?h3l44 ?hS144d ?hEx144d ?hN144d
  case hS144b => solve_ext_step
  case hS144c => solve_ext_step
  case hS144d => solve_ext_step
  case h3d44 =>
    dsimp only [envGet, List.getD, List.map, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [extVal_eval_ptr]; dsimp only [basesKeccak]
    apply congrArg (fun n => Val.int .w64 (ab 0 + BitVec.ofNat 64 n)); simp only [Nat.add_eq, Nat.succ_eq_add_one]; omega
  all_goals try rfl
  have hTerm144 : (genKpBlk 144).term = .condBr 0 3 [2, 47, 45, 44, 43, 41, 40, 39] 145 [48, 47, 45, 44, 43, 42, 41, 40, 39] := rfl
  rw [hTerm144]; refine wpTerm_condBr_false_erased ?_ ?_
  · dsimp only [envGet, List.getD, List.map, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, ExtVal.eval]
    simp only [evalCorePureOp, evalCmpPred, Val.asInt, Val.asBool, argAt,
      List.getD_cons_zero, List.getD_cons_succ, ↓reduceDIte]; decide
  refine wpBlockTerm_args_eq (vs' := (b145ExtArgs col).map (ExtVal.eval bases)) ?_ ?_
  · rw [envGetList_extVal_eval]; rfl
  -- Block 145
  have hB145 : mlkemV5GenKp_l1.blocks[145]? = some (genKpBlk 145) := rfl
  refine wpBlockTerm_step_erased hB145 ?_
  have hSplit145 : (genKpBlk 145).ops = (genKpBlk 145).ops.take 16 ++ (.call 1 1 [5, 0, 11] ::
        (((genKpBlk 145).ops.drop 17).take 8 ++ (.call 1 1 [2, 0, 4] ::
          (((genKpBlk 145).ops.drop 26).take 9 ++ (.call 1 1 [6, 0, 4] :: (genKpBlk 145).ops.drop 36))))) := rfl
  rw [hSplit145, ← List.map_reverse]
  have hSlot64_144 : (st144_3.drop 64).take 8 = leBytes64 (ab 0 + 17440#64) := by
    rw [hSt144Eq, tripleMemcpy_disjoint hLen144_0 (by decide) (by omega) (by decide) (by decide)
      (by simp only [keepOutside, Bool.or_eq_true, Nat.ble_eq]; omega), hKeep144_0 64 8 (by decide)]
    exact hSlot64_143
  let eb145 := stackExtBuf (ab 0) st144_3 [(64, .w64, .ptr 0 17440)]
  have hEb145 : eb145.Matches bases (.init (ab 0) .full st144_3) := stackExtBuf_matches hLen144_3 (fun o w ev hm => by
      simp at hm; rcases hm with ⟨rfl, rfl, rfl⟩; exact extBuf_slotPtr_of_slice (by decide) hSlot64_144) (fun _ _ h => by cases h)
  refine' wpOps_ext_two rfl rfl hAlign rfl rfl rfl hEb145 rfl ?hS145a ?hExS145a ?hBS145a ?hDS145a ?hLS145a ?hN145a
  case hS145a => solve_ext_step
  all_goals try rfl
  intro st145_0 hLen145_0 hM145_0; have hKeep145_0 := extBuf_untouched_range (lo := 18976) (hi := 18984) hM145_0 rfl rfl
  set st145_3 := tripleMemcpy st145_0 18464 (3792 + 3072 + 512 * col)
  have hSt145Eq : st145_3 = tripleMemcpy st145_0 18464 (3792 + 3072 + 512 * col) := rfl
  have hLen145_3 : st145_3.length = 29968 := tripleMemcpy_length hLen145_0 (by decide) (by omega)
  refine' stepTripleMemcpy (srcOff := 18464) (dstAOff := 3792 + 3072 + 512 * col) hCalls hAlign hBase hLen145_0 (by decide) (by decide) (by omega) (by omega) rfl rfl rfl rfl
    ?hS145b ?hEx145b ?h2d45 ?h2s45 ?h2l45 ?hS145c ?hEx145c ?h3d45 ?h3s45 ?h3l45 ?hS145d ?hEx145d ?hN145d
  case hS145b => solve_ext_step
  case hS145c => solve_ext_step
  case hS145d => solve_ext_step
  case h3d45 =>
    dsimp only [envGet, List.getD, List.map, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [extVal_eval_ptr]; dsimp only [basesKeccak]
    apply congrArg (fun n => Val.int .w64 (ab 0 + BitVec.ofNat 64 n)); simp only [Nat.add_eq, Nat.succ_eq_add_one]; omega
  all_goals try rfl
  have hKeepAll : ∀ qOff qLen, keepCopyOut col qOff qLen = true → (st145_3.drop qOff).take qLen = (stack.drop qOff).take qLen := by
    intro qOff qLen hQ; simp only [keepCopyOut, Bool.and_eq_true] at hQ; rcases hQ with ⟨⟨⟨⟨⟨hQ1, hQ2⟩, hQ3⟩, hQ4⟩, hQ5⟩, hQ6⟩
    rw [hSt145Eq, tripleMemcpy_disjoint hLen145_0 (by decide) (by omega) hQ1 hQ3 hQ6, hKeep145_0 qOff qLen (by simpa [keepOutside] using hQ2),
        hSt144Eq, tripleMemcpy_disjoint hLen144_0 (by decide) (by omega) hQ1 hQ3 hQ5,
        hKeep144_0 qOff qLen (by simpa [keepOutside] using hQ2),
        hSt143Eq, tripleMemcpy_disjoint hLen (by decide) (by omega) hQ1 hQ3 hQ4]
  have hOut0 : (st145_3.drop (3792 + 512 * col)).take 512 = (stack.drop 17440).take 512 := by
    rw [hSt145Eq, tripleMemcpy_disjoint hLen145_0 (by decide) (by omega)
          (by simp [keepOutside]; omega) (by simp [keepOutside]; omega) (by simp [keepOutside]; omega),
        hKeep145_0 _ _ (by simp; omega),
        hSt144Eq, tripleMemcpy_disjoint hLen144_0 (by decide) (by omega)
          (by simp [keepOutside]; omega) (by simp [keepOutside]; omega) (by simp [keepOutside]; omega),
        hKeep144_0 _ _ (by simp; omega),
        hSt143Eq, tripleMemcpy_written hLen (by decide) (by omega)]
  have hOut1 : (st145_3.drop (3792 + 1536 + 512 * col)).take 512 = (stack.drop 17952).take 512 := by
    rw [hSt145Eq, tripleMemcpy_disjoint hLen145_0 (by decide) (by omega)
          (by simp [keepOutside]; omega) (by simp [keepOutside]; omega) (by simp [keepOutside]; omega),
        hKeep145_0 _ _ (by simp; omega),
        hSt144Eq, tripleMemcpy_written hLen144_0 (by decide) (by omega),
        hKeep144_0 _ _ (by decide),
        hSt143Eq, tripleMemcpy_disjoint hLen (by decide) (by omega) (by decide) (by decide) (by simp [keepOutside]; omega)]
  have hOut2 : (st145_3.drop (3792 + 3072 + 512 * col)).take 512 = (stack.drop 18464).take 512 := by
    rw [hSt145Eq, tripleMemcpy_written hLen145_0 (by decide) (by omega), hKeep145_0 _ _ (by decide),
        hSt144Eq, tripleMemcpy_disjoint hLen144_0 (by decide) (by omega) (by decide) (by decide) (by simp [keepOutside]; omega),
        hKeep144_0 _ _ (by decide),
        hSt143Eq, tripleMemcpy_disjoint hLen (by decide) (by omega) (by decide) (by decide) (by simp [keepOutside]; omega)]
  have hTerm145 : (genKpBlk 145).term = .br 3 [0, 44, 43, 42, 41, 39, 38, 37] := rfl; rw [hTerm145]; refine wpTerm_br_erased ?_
  refine wpBlockTerm_args_eq (vs' := (b3ExtArgs col).map (ExtVal.eval bases)) ?_ ?_
  · rw [envGetList_extVal_eval]; rfl
  -- Block 3: latch
  have hB3 : mlkemV5GenKp_l1.blocks[3]? = some (genKpBlk 3) := rfl
  refine wpBlockTerm_step_erased hB3 ?_
  rw [← List.map_reverse, ← List.append_nil (genKpBlk 3).ops]
  have hSlot72_3 : (st145_3.drop 72).take 8 = leBytes64 (ab 0 + 28152#64) := by
    rw [hKeepAll 72 8 (by simp only [keepCopyOut, keepOutside, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]; omega)]; exact hSlot72
  have hSlot136_3 : (st145_3.drop 136).take 8 = leBytes64 (ab 0 + 27899#64) := by
    rw [hKeepAll 136 8 (by simp only [keepCopyOut, keepOutside, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]; omega)]; exact hSlot136
  let eb3 := stackExtBuf (ab 0) st145_3 [(136, .w64, .ptr 0 27899), (72, .w64, .ptr 0 28152)]
  have hEb3 : eb3.Matches bases (.init (ab 0) .full st145_3) := stackExtBuf_matches hLen145_3 (fun o w ev hm => by
      simp at hm; rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact extBuf_slotPtr_of_slice (by decide) hSlot136_3
      · exact extBuf_slotPtr_of_slice (by decide) hSlot72_3) (fun _ _ h => by cases h)
  refine' wpOps_ext_two rfl rfl hAlign rfl rfl rfl hEb3 rfl ?hS3 ?hExS3 ?hBS3 ?hDS3 ?hLS3 ?hN3
  case hS3 => solve_ext_step
  case hExS3 => rfl
  case hBS3 => rfl
  case hDS3 => rfl
  case hLS3 => rfl
  case hN3 =>
  intro st3_f hLen3_f hM3_f; have hEq3f : st3_f = st145_3 := extBuf_untouched_all hM3_f rfl rfl hLen145_3 hLen3_f; subst hEq3f
  have hTerm3 : (genKpBlk 3).term = .condBr 4 146 [17, 14] 4 [20, 11, 9, 19, 0, 18, 17, 16, 15, 14, 13] := rfl
  rw [hTerm3]; simp only [wpOps]; refine wpTerm_condBr_erased ?_
  refine sepEntails_ite_bool (c' := decide (col = 2)) ?_ ?_
  · dsimp only [envGet, List.getD, List.map, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, ExtVal.eval]
    simp only [evalCmpPred, Val.asInt, Val.asBool, argAt,
      List.getD_cons_zero, List.getD_cons_succ]
    exact col_done_eq_decide hCol
  have hCont' := hCont st145_3 hLen145_3 hKeepAll hOut0 hOut1 hOut2
  by_cases hC2 : col = 2
  · subst hC2; simp only [decide_true, ↓reduceIte] at hCont' ⊢
    exact wpBlockTerm_args_eq (vs' := b146Args (ab 0)) rfl (arm64WpPromotedBlock_kept29968_elim hBase hCont')
  · simp only [hC2, decide_false, Bool.false_eq_true, ↓reduceIte] at hCont' ⊢
    refine wpBlockTerm_args_eq (vs' := b4Args (ab 0) (envCtx.symAddr 3) (col + 1)) ?_ (arm64WpPromotedBlock_kept29968_elim hBase hCont')
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, b4Args, ExtVal.eval, bases, basesKeccak]
    simp only [BitVec.ofNat_add]; rfl
private theorem phase1AStack_preserve {ab0 seedPtr outPtr : BitVec 64}
    {seed : List.Vector (BitVec 8) 64} {stack stack' : List (BitVec 8)} (h1A : Phase1AStack ab0 seedPtr outPtr seed stack)
    (hLen' : stack'.length = 29968) (hPres : ∀ qOff qLen, (qOff + qLen ≤ 176 ∨ (384 ≤ qOff ∧ qOff + qLen ≤ 464) ∨ 29456 ≤ qOff) →
      (stack'.drop qOff).take qLen = (stack.drop qOff).take qLen) :
    Phase1AStack ab0 seedPtr outPtr seed stack' :=
  { len := hLen', rho := by
      have h := hPres 0 32 (by omega); simp only [List.drop_zero] at h; rw [h]; exact h1A.rho
    seedPtrSlot := by rw [hPres 40 8 (by omega)]; exact h1A.seedPtrSlot
    outPtrSlot := by rw [hPres 48 8 (by omega)]; exact h1A.outPtrSlot
    aMatPtrSlot := by rw [hPres 56 8 (by omega)]; exact h1A.aMatPtrSlot
    slot64 := by rw [hPres 64 8 (by omega)]; exact h1A.slot64
    slot72 := by rw [hPres 72 8 (by omega)]; exact h1A.slot72
    slot80 := by rw [hPres 80 16 (by omega)]; exact h1A.slot80
    slot96 := by rw [hPres 96 16 (by omega)]; exact h1A.slot96
    slot112 := by rw [hPres 112 16 (by omega)]; exact h1A.slot112
    slot136 := by rw [hPres 136 8 (by omega)]; exact h1A.slot136
    slot144 := by rw [hPres 144 8 (by omega)]; exact h1A.slot144
    slot152 := by rw [hPres 152 8 (by omega)]; exact h1A.slot152
    slot160 := by rw [hPres 160 8 (by omega)]; exact h1A.slot160
    slot168 := by rw [hPres 168 8 (by omega)]; exact h1A.slot168
    slot384 := by rw [hPres 384 16 (by omega)]; exact h1A.slot384
    rhoDup3 := by rw [hPres 400 16 (by omega)]; exact h1A.rhoDup3
    rhoDup2 := by rw [hPres 416 16 (by omega)]; exact h1A.rhoDup2
    rhoDup1 := by rw [hPres 432 16 (by omega)]; exact h1A.rhoDup1
    rhoDup0 := by rw [hPres 448 16 (by omega)]; exact h1A.rhoDup0
    sigma := by rw [hPres 29456 32 (by omega)]; exact h1A.sigma }
private theorem phase1B_col_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {seedPtr outPtr : BitVec 64} {seed : List.Vector (BitVec 8) 64} {col : Nat} {stack : List (BitVec 8)} {R : SepProp}
    (hCalls : GenKpSampleCallsOk envCtx) (hCol : col < 3) (hMat : CryptoGames.MLKEM.Shake128MatrixTerminates
      ((sha3_512List (seed.toList.take 32 ++ [3#8])).take 32) 3)
    (hAlign : (ab 0).toNat % 16 = 0) (hBase : (ab 0).toNat + 29968 ≤ 2 ^ 64) (h1A : Phase1AStack (ab 0) seedPtr outPtr seed stack)
    (hCont : ∀ (st' : List (BitVec 8)) (p0 p1 p2 : Poly16), Phase1AStack (ab 0) seedPtr outPtr seed st' → (∀ r c : Fin 3, c.1 ≠ col →
        (st'.drop (3792 + 1536 * r.1 + 512 * c.1)).take 512 = (stack.drop (3792 + 1536 * r.1 + 512 * c.1)).take 512) →
      (st'.drop (3792 + 512 * col)).take 512 = poly16VecBytes p0 → (st'.drop (3792 + 1536 + 512 * col)).take 512 = poly16VecBytes p1 →
      (st'.drop (3792 + 3072 + 512 * col)).take 512 = poly16VecBytes p2 →
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul.PolyBounded16 3328 p0 ∧
       LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents p0
         (((sampleMatrixWith sampleNtt 3 ((sha3_512List (seed.toList.take 32 ++ [3#8])).take 32) true).getD 0 #[]).getD col zeroPoly)) →
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul.PolyBounded16 3328 p1 ∧
       LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents p1
         (((sampleMatrixWith sampleNtt 3 ((sha3_512List (seed.toList.take 32 ++ [3#8])).take 32) true).getD 1 #[]).getD col zeroPoly)) →
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul.PolyBounded16 3328 p2 ∧
       LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents p2
         (((sampleMatrixWith sampleNtt 3 ((sha3_512List (seed.toList.take 32 ++ [3#8])).take 32) true).getD 2 #[]).getD col zeroPoly)) →
      (ptsTo (ab 0) .full st' ∗ ptsTo (envCtx.symAddr 3) .discarded keccakRcAtom.bytes ∗ R) ⊢
      if col = 2 then GenKpWpBlk envCtx cfg ab onExit post tailPost 146 (b146Args (ab 0))
      else GenKpWpBlk envCtx cfg ab onExit post tailPost 4 (b4Args (ab 0) (envCtx.symAddr 3) (col + 1))) :
    (ptsTo (ab 0) .full stack ∗ ptsTo (envCtx.symAddr 3) .discarded keccakRcAtom.bytes ∗ R) ⊢
    GenKpWpBlk envCtx cfg ab onExit post tailPost 4 (b4Args (ab 0) (envCtx.symAddr 3) col) := by
  let rho := (sha3_512List (seed.toList.take 32 ++ [3#8])).take 32
  have hRhoLen : rho.length = 32 := by simp only [rho, List.length_take, sha3_512List_length]; decide
  have hInit : StackSlots16 stack (b4TailInitSlots rho) := by
    intro off v hMem; simp only [b4TailInitSlots, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
    rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1A.slot112
    · exact h1A.slot384
    · exact h1A.rhoDup3
    · exact h1A.rhoDup2
    · exact h1A.rhoDup1
    · exact h1A.rhoDup0
  refine phase1B_b4_to_b143_ok hCalls hCol hRhoLen hMat hAlign hBase h1A.len h1A.slot80 h1A.slot96 h1A.slot144 h1A.slot152 h1A.slot160 hInit ?_
  intro st1 extra hws0 hws1 hws2 hLen1 hKeep1 hCl0 hCl1 hCl2 hR0 hR1 hR2
  refine phase1B_b143_b145_b3_ok hCalls hCol hAlign hBase hLen1 (by rw [hKeep1 56 8 (by decide)]; exact h1A.aMatPtrSlot)
    (by rw [hKeep1 64 8 (by decide)]; exact h1A.slot64)
    (by rw [hKeep1 72 8 (by decide)]; exact h1A.slot72)
    (by rw [hKeep1 136 8 (by decide)]; exact h1A.slot136) ?_
  intro st2 hLen2 hKeep2 hW0 hW1 hW2
  have h1A_2 : Phase1AStack (ab 0) seedPtr outPtr seed st2 := phase1AStack_preserve h1A hLen2 fun qOff qLen hReg => by
      have hK2 : keepCopyOut col qOff qLen = true := by simp only [keepCopyOut, keepOutside, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]; omega
      have hK1 : keepSampleLoop qOff qLen = true := by simp only [keepSampleLoop, keepOutside, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]; omega
      rw [hKeep2 _ _ hK2, hKeep1 _ _ hK1]
  have hOtherCols : ∀ r c : Fin 3, c.1 ≠ col → (st2.drop (3792 + 1536 * r.1 + 512 * c.1)).take 512 =
        (stack.drop (3792 + 1536 * r.1 + 512 * c.1)).take 512 := by
    intro ⟨r, hr⟩ ⟨c, hc⟩ hNe; dsimp only at hNe ⊢
    have hK2 : keepCopyOut col (3792 + 1536 * r + 512 * c) 512 = true := by
      simp only [keepCopyOut, keepOutside, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]; omega
    have hK1 : keepSampleLoop (3792 + 1536 * r + 512 * c) 512 = true := by
      simp only [keepSampleLoop, keepOutside, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]; omega
    rw [hKeep2 _ _ hK2, hKeep1 _ _ hK1]
  have hP0 := sampleMatrixPoly3_of_clamped256 hRhoLen (by decide : 0 < 3) hCol hCl0
  have hP1 := sampleMatrixPoly3_of_clamped256 hRhoLen (by decide : 1 < 3) hCol hCl1
  have hP2 := sampleMatrixPoly3_of_clamped256 hRhoLen (by decide : 2 < 3) hCol hCl2
  have hPackLen : ∀ hws : List (BitVec 16), hws.length = 272 → ((packHalfwordsLE hws).take 512).length = 512 := by
    intro hws hL
    have hPL : (packHalfwordsLE hws).length = 544 := by
      rw [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE_length, hL]
    simp [hPL]
  refine hCont st2 (CryptoGames.MLKEM.bytesToPoly16 ((packHalfwordsLE hws0).take 512))
    (CryptoGames.MLKEM.bytesToPoly16 ((packHalfwordsLE hws1).take 512))
    (CryptoGames.MLKEM.bytesToPoly16 ((packHalfwordsLE hws2).take 512))
    h1A_2 hOtherCols
    (by rw [hW0, hR0, poly16VecBytes_bytesToPoly16 (hPackLen hws0 hCl0.1.1)])
    (by rw [hW1, hR1, poly16VecBytes_bytesToPoly16 (hPackLen hws1 hCl1.1.1)])
    (by rw [hW2, hR2, poly16VecBytes_bytesToPoly16 (hPackLen hws2 hCl2.1.1)])
    ⟨hP0.2.1, hP0.2.2⟩ ⟨hP1.2.1, hP1.2.2⟩ ⟨hP2.2.1, hP2.2.2⟩

/-- Phase 1 (`b0..b145` + latch `b3` → `b146`) of `generate_keypair_compressed` under
    `keptAllocaPlan 29968`. -/
theorem genKpV5_sample_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp}
    {dqSeed : Dfrac} {seedPtr outPtr : BitVec 64}
    {seed : List.Vector (BitVec 8) 64} {F : SepProp}
    (hCalls : GenKpSampleCallsOk envCtx)
    (hAlign : (ab 0).toNat % 16 = 0)
    (hBase : (ab 0).toNat + 29968 ≤ 2 ^ 64)
    (hSeedBnd : seedPtr.toNat + 64 ≤ 2 ^ 64)
    (hTerm : Mlkem768FromSeedTerminates seed)
    (hCont : ∀ (stack : List (BitVec 8)) (aMat : Fin 3 → Fin 3 → Poly16),
      GenKpSampleExitStack (ab 0) seedPtr outPtr seed aMat stack →
      (ptsTo (ab 0) .full stack ∗
        ptsTo seedPtr dqSeed seed.toList ∗
        ptsTo (envCtx.symAddr 3) .discarded keccakRcAtom.bytes ∗
        ptsTo (envCtx.symAddr 4) .discarded cst16_offbe0Atom.bytes ∗
        ptsTo (envCtx.symAddr 5) .discarded cst16_offc00Atom.bytes ∗
        ptsTo (envCtx.symAddr 6) .discarded cst16_offc10Atom.bytes ∗
        ptsTo (envCtx.symAddr 7) .discarded cst16_offbf0Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968)
        post tailPost 146 (b146Args (ab 0)) []) :
    (ptsToUninit (ab 0) 29968 ∗
      ptsTo seedPtr dqSeed seed.toList ∗
      ptsTo (envCtx.symAddr 3) .discarded keccakRcAtom.bytes ∗
      ptsTo (envCtx.symAddr 4) .discarded cst16_offbe0Atom.bytes ∗
      ptsTo (envCtx.symAddr 5) .discarded cst16_offc00Atom.bytes ∗
      ptsTo (envCtx.symAddr 6) .discarded cst16_offc10Atom.bytes ∗
      ptsTo (envCtx.symAddr 7) .discarded cst16_offbf0Atom.bytes ∗ F) ⊢
    arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968)
      post tailPost 0 [.int .w64 seedPtr, .int .w64 outPtr] [] := by
  let _ := hSeedBnd
  have hMat := Mlkem768FromSeedTerminates_matrix hTerm
  refine phase1A_ok hCalls hAlign hBase ?_
  intro st0 h1A0
  let Rrest : SepProp :=
    ptsTo seedPtr dqSeed seed.toList ∗
    ptsTo (envCtx.symAddr 4) .discarded cst16_offbe0Atom.bytes ∗
    ptsTo (envCtx.symAddr 5) .discarded cst16_offc00Atom.bytes ∗
    ptsTo (envCtx.symAddr 6) .discarded cst16_offc10Atom.bytes ∗
    ptsTo (envCtx.symAddr 7) .discarded cst16_offbf0Atom.bytes ∗ F
  have hSwap : ∀ st : List (BitVec 8),
      (ptsTo (ab 0) .full st ∗
        ptsTo seedPtr dqSeed seed.toList ∗
        ptsTo (envCtx.symAddr 3) .discarded keccakRcAtom.bytes ∗
        ptsTo (envCtx.symAddr 4) .discarded cst16_offbe0Atom.bytes ∗
        ptsTo (envCtx.symAddr 5) .discarded cst16_offc00Atom.bytes ∗
        ptsTo (envCtx.symAddr 6) .discarded cst16_offc10Atom.bytes ∗
        ptsTo (envCtx.symAddr 7) .discarded cst16_offbf0Atom.bytes ∗ F) =
      (ptsTo (ab 0) .full st ∗
        ptsTo (envCtx.symAddr 3) .discarded keccakRcAtom.bytes ∗ Rrest) := by
    intro st; simp only [Rrest]; sep_perm
  rw [hSwap st0]
  refine phase1B_col_ok (col := 0) (R := Rrest) hCalls (by decide) hMat hAlign hBase h1A0 ?_
  intro st1 p00 p10 p20 h1A1 _ h00_1 h10_1 h20_1 hp00 hp10 hp20
  simp only [show (0 : Nat) ≠ 2 by decide]
  refine phase1B_col_ok (col := 1) (R := Rrest) hCalls (by decide) hMat hAlign hBase h1A1 ?_
  intro st2 p01 p11 p21 h1A2 hPres1 h01_2 h11_2 h21_2 hp01 hp11 hp21
  simp only [show (1 : Nat) ≠ 2 by decide]
  refine phase1B_col_ok (col := 2) (R := Rrest) hCalls (by decide) hMat hAlign hBase h1A2 ?_
  intro st3 p02 p12 p22 h1A3 hPres2 h02_3 h12_3 h22_3 hp02 hp12 hp22
  simp only [↓reduceIte]
  let aMat : Fin 3 → Fin 3 → Poly16 := fun r c =>
    match r.1, c.1 with
    | 0, 0 => p00 | 0, 1 => p01 | 0, _ => p02
    | 1, 0 => p10 | 1, 1 => p11 | 1, _ => p12
    | _, 0 => p20 | _, 1 => p21 | _, _ => p22
  have hExit : GenKpSampleExitStack (ab 0) seedPtr outPtr seed aMat st3 :=
    { len := h1A3.len
      rho_eq := by simpa only [List.drop_zero] using h1A3.rho
      seedPtr_eq := h1A3.seedPtrSlot
      outPtr_eq := h1A3.outPtrSlot
      aPtr_eq := h1A3.aMatPtrSlot
      sHatPtr_eq := h1A3.slot168
      aMat_eq := fun ⟨r, hr⟩ ⟨c, hc⟩ => by
        match r, c with
        | 0, 0 =>
            rw [hPres2 ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide),
                hPres1 ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)]
            exact h00_1
        | 0, 1 =>
            rw [hPres2 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)]
            exact h01_2
        | 0, 2 => exact h02_3
        | 1, 0 =>
            rw [hPres2 ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide),
                hPres1 ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)]
            exact h10_1
        | 1, 1 =>
            rw [hPres2 ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide)]
            exact h11_2
        | 1, 2 => exact h12_3
        | 2, 0 =>
            rw [hPres2 ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide),
                hPres1 ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)]
            exact h20_1
        | 2, 1 =>
            rw [hPres2 ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide)]
            exact h21_2
        | 2, 2 => exact h22_3
        | _ + 3, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hr)
        | _, _ + 3 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hc)
      aMat_spec := fun ⟨r, hr⟩ ⟨c, hc⟩ => by
        match r, c with
        | 0, 0 => exact hp00
        | 0, 1 => exact hp01
        | 0, 2 => exact hp02
        | 1, 0 => exact hp10
        | 1, 1 => exact hp11
        | 1, 2 => exact hp12
        | 2, 0 => exact hp20
        | 2, 1 => exact hp21
        | 2, 2 => exact hp22
        | _ + 3, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hr)
        | _, _ + 3 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hc)
      sigma_eq := h1A3.sigma }
  rw [← hSwap st3]
  exact hCont st3 aMat hExit

end

end LibsignalBinary.Proofs.Crypto.MlKem.GenKpV5Sample
