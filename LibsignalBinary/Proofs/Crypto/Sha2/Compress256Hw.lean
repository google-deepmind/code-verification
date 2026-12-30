/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.Core.ObjUnit
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.AEAD.HMACDefs
public import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Armv8.Defs
public import LibsignalBinary.Proofs.Crypto.Sha2.Compress256HwBase
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Core.BV.Solve
import GeneratedLean.VDec.Sha2V5Compress256HwDecomp
import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Armv8.Pure.BlockEquiv
import LibsignalBinary.Proofs.Crypto.Sha2.HaclPure

/-!
# `AbiCallOk` Verification of `sha2::sha256::aarch64_sha2::compress` (`Compress256Hw`)

Clean-room ProofLib V5 Tier-1 `BufReaches` (`arm64BufRawSem`) verification of
`_RNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compress` in `GeneratedLean.CryptoAtoms`,
handling both `nBlocks = 0` and arbitrary multi-block compression `nBlocks ≥ 1`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Crypto.Sha2.Compress256Hw

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk
  Reaches regsOwn ptsTo ptsToU128 Entails emp
  ptsTo_length_le sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right
  pers_dup
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.HMAC (ShaState chunks64)
open LibsignalBinary.Generated.Crypto (
  rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom
  sha2_cst16_off0Atom sha2_cst16_off10Atom sha2_cst16_off20Atom sha2_cst16_off30Atom
  sha2_cst16_off40Atom sha2_cst16_off50Atom sha2_cst16_off60Atom sha2_cst16_off70Atom
  sha2_cst16_off80Atom sha2_cst16_off90Atom sha2_cst16_offa0Atom sha2_cst16_offb0Atom
  sha2_cst16_offc0Atom sha2_cst16_offd0Atom sha2_cst16_offe0Atom sha2_cst16_offf0Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs (bytesToU128LE)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math (
  sha256CompressState chunks64_eq_map_range
)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Armv8.Defs (
  packSha256State128 shaStateBytes sha256KQuad simdRev32 simdAdd4S
  sha256Su0 sha256Su1 sha256QuadStep sha256SchedStep armv8Sha256Block128
)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Armv8.Pure.BlockEquiv (
  armv8Sha256Block128_pack_eq chunks64_eq_cons_of_le
)
open LibsignalBinary.Proofs.Crypto.Sha2.HaclPure (chunks64_of_length_lt)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress256HwBase (
  Sha2Cst16Loaded Sha2Cst16PtsTo sha2Cst16Loaded_ptsTo shaStateBytes_ptsTo_pair
)
open ProofLib.V4 (Val SymId AllocaId VarId BlockId V4CallSpec envGetList)
open ProofLib.Arm64.V4 (Arm64EnvCtx arm64V4Arch arm64RawSimdEval arm64RawTable)
open ProofLib.Core.V5 (
  PromotedFn PromotedOp Mem2RegPlan RegEnv BufCell BufMem StepOutcome FuncM
  BufReaches BufFuncMReaches evalPromotedOps promoteFn initRegs checkMem2Reg_empty
  interpBufMem val_decodeLE_leBytes128
)
open ProofLib.Arm64.V5 (
  arm64BufRawSem buf_step_isaRaw_sha256h buf_step_isaRaw_orr16b
  buf_step_isaRaw_arm64_simd_eval1 bufWitness_intro abiCallOk_of_funcIR_buf_noTpidr_conseq
)
open GeneratedLean.VDec.Sha2V5Compress256HwDecomp (
  sha2Compress256Hw_cc sha2Compress256Hw_hints sha2Compress256Hw_l2 sha2Compress256Hw_lowerSound
)

/-! ## 1. Constant-Table Environment & Pure Helpers -/

private def sha2SymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0  => pl.atomAddr sha2_cst16_off0Atom.id
  | 1  => pl.atomAddr sha2_cst16_off10Atom.id
  | 2  => pl.atomAddr sha2_cst16_off20Atom.id
  | 3  => pl.atomAddr sha2_cst16_off40Atom.id
  | 4  => pl.atomAddr sha2_cst16_off30Atom.id
  | 5  => pl.atomAddr sha2_cst16_off50Atom.id
  | 6  => pl.atomAddr sha2_cst16_off70Atom.id
  | 7  => pl.atomAddr sha2_cst16_off60Atom.id
  | 8  => pl.atomAddr sha2_cst16_off80Atom.id
  | 9  => pl.atomAddr sha2_cst16_offa0Atom.id
  | 10 => pl.atomAddr sha2_cst16_off90Atom.id
  | 11 => pl.atomAddr sha2_cst16_offb0Atom.id
  | 12 => pl.atomAddr sha2_cst16_offc0Atom.id
  | 13 => pl.atomAddr sha2_cst16_offd0Atom.id
  | 14 => pl.atomAddr sha2_cst16_offe0Atom.id
  | 15 => pl.atomAddr sha2_cst16_offf0Atom.id
  | _  => 0#64

private def sha2EnvCtx (pl : LinkPlacement) : Arm64EnvCtx :=
  Arm64EnvCtx.empty (sha2SymAddr pl)

private def sha2BufMem (pl : LinkPlacement) (statePtr blocksPtr : BitVec 64)
    (dqBlk : Dfrac) (abcd efgh : BitVec 128) (blocksBytes : List (BitVec 8)) : BufMem :=
  [ .init statePtr .full (leBytes128 abcd),
    .init (statePtr + 16#64) .full (leBytes128 efgh),
    .init blocksPtr dqBlk blocksBytes,
    .init (pl.atomAddr sha2_cst16_off0Atom.id) .discarded (leBytes128 (sha256KQuad 0)),
    .init (pl.atomAddr sha2_cst16_off10Atom.id) .discarded (leBytes128 (sha256KQuad 1)),
    .init (pl.atomAddr sha2_cst16_off20Atom.id) .discarded (leBytes128 (sha256KQuad 2)),
    .init (pl.atomAddr sha2_cst16_off30Atom.id) .discarded (leBytes128 (sha256KQuad 3)),
    .init (pl.atomAddr sha2_cst16_off40Atom.id) .discarded (leBytes128 (sha256KQuad 4)),
    .init (pl.atomAddr sha2_cst16_off50Atom.id) .discarded (leBytes128 (sha256KQuad 5)),
    .init (pl.atomAddr sha2_cst16_off60Atom.id) .discarded (leBytes128 (sha256KQuad 6)),
    .init (pl.atomAddr sha2_cst16_off70Atom.id) .discarded (leBytes128 (sha256KQuad 7)),
    .init (pl.atomAddr sha2_cst16_off80Atom.id) .discarded (leBytes128 (sha256KQuad 8)),
    .init (pl.atomAddr sha2_cst16_off90Atom.id) .discarded (leBytes128 (sha256KQuad 9)),
    .init (pl.atomAddr sha2_cst16_offa0Atom.id) .discarded (leBytes128 (sha256KQuad 10)),
    .init (pl.atomAddr sha2_cst16_offb0Atom.id) .discarded (leBytes128 (sha256KQuad 11)),
    .init (pl.atomAddr sha2_cst16_offc0Atom.id) .discarded (leBytes128 (sha256KQuad 12)),
    .init (pl.atomAddr sha2_cst16_offd0Atom.id) .discarded (leBytes128 (sha256KQuad 13)),
    .init (pl.atomAddr sha2_cst16_offe0Atom.id) .discarded (leBytes128 (sha256KQuad 14)),
    .init (pl.atomAddr sha2_cst16_offf0Atom.id) .discarded (leBytes128 (sha256KQuad 15)) ]

private theorem lsl6_ofNat (n : Nat) :
    (BitVec.ofNat 64 n <<< 6) = BitVec.ofNat 64 (64 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  change ((n % 2 ^ 64) * 64) % 2 ^ 64 = (64 * n) % 2 ^ 64
  rw [Nat.mul_comm 64 n, Nat.mod_mul_mod]

private theorem read_u128_exact (addr : BitVec 64) (dq : Dfrac) (v : BitVec 128) :
    (BufCell.init addr dq (leBytes128 v)).read addr .w128 = some (.v128 v) := by
  have h := BufCell.read_init_zero addr dq (leBytes128 v) .w128 (by simp) (by simp)
  rw [List.take_of_length_le (by simp), val_decodeLE_leBytes128] at h
  exact h

private theorem write_u128_exact (addr : BitVec 64) (v0 v1 : BitVec 128) :
    (BufCell.init addr .full (leBytes128 v0)).write addr .w128 (.v128 v1) =
      some [.init addr .full (leBytes128 v1)] := by
  have h := BufCell.write_init_zero addr (leBytes128 v0) .w128 (.v128 v1) (by simp) (by simp)
  rw [h]; congr 2

private theorem word128OfBytesLE_eq_bytesToU128LE (bs : List (BitVec 8)) (off : Nat) :
    AsmCore.word128OfBytesLE bs off = bytesToU128LE ((bs.drop off).take 16) := by
  have hget : ∀ k < 16, ((bs.drop off).take 16).getD k 0#8 = bs.getD (off + k) 0#8 := by
    intro k hk
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk, List.getElem?_drop]
  unfold AsmCore.word128OfBytesLE AsmCore.word64OfBytesLE AsmCore.word32OfBytesLE
    bytesToU128LE LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs.u128OfU32sLE
    LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs.bytesToU32LE
    LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs.u32OfBytesLE
  simp only [Nat.add_assoc, hget 0 (by omega), hget 1 (by omega), hget 2 (by omega),
    hget 3 (by omega), hget 4 (by omega), hget 5 (by omega), hget 6 (by omega),
    hget 7 (by omega), hget 8 (by omega), hget 9 (by omega), hget 10 (by omega),
    hget 11 (by omega), hget 12 (by omega), hget 13 (by omega), hget 14 (by omega),
    hget 15 (by omega), Nat.add_zero]
  bv_solve

/-! ## 2. SHA-256 CE & NEON `Op.isaRaw` Steppers (`arm64BufRawSem`) -/

private theorem simdEval_add4s (vn vm : BitVec 128) :
    arm64RawSimdEval 848 [.v128 vn, .v128 vm] = some [.v128 (simdAdd4S vn vm)] := by
  change some [Val.v128 (Arm64.zipSimdLanes true 32 vn vm (fun a b => a + b))] =
    some [Val.v128 (simdAdd4S vn vm)]
  congr 3
  have hfold : Arm64.zipSimdLanes true 32 vn vm (fun a b => a + b) =
      (List.range 4).foldl (fun acc j =>
        acc ||| (((((vn >>> (j * 32)) &&& 0xffffffff#128) +
          ((vm >>> (j * 32)) &&& 0xffffffff#128)) &&& 0xffffffff#128) <<< (j * 32))) 0#128 := by
    dsimp only [Arm64.zipSimdLanes]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range']
    rfl
  rw [hfold]
  unfold simdAdd4S
  dsimp only [List.range, List.range.loop, List.foldl]
  bv_solve

private theorem simdEval_rev32 (vn : BitVec 128) :
    arm64RawSimdEval 1408 [.v128 vn] = some [.v128 (simdRev32 vn)] := by
  change (ProofLib.Arm64.V4.evalSimdTwoRegMiscVal true true 0#2 0#5 0#128 vn).map
      (fun v => [Val.v128 v]) = some [Val.v128 (simdRev32 vn)]
  unfold ProofLib.Arm64.V4.evalSimdTwoRegMiscVal simdRev32
    LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Armv8.Defs.revBytes32
  have hrev (w : BitVec 32) :
      (Id.run do
        let mut acc : BitVec 32 := 0#32
        let m32 : BitVec 64 := (1#64 <<< 8) - 1#64
        for i in [0:4] do
          let elem := (w >>> (i * 8)) &&& (m32.truncate 32)
          acc := acc ||| (elem <<< ((4 - 1 - i) * 8))
        return acc) =
      (w.extractLsb' 0 8) ++ (w.extractLsb' 8 8) ++
        (w.extractLsb' 16 8) ++ (w.extractLsb' 24 8) := by
    simp only [Std.Legacy.Range.forIn_eq_forIn_range']
    change ((((0#32 ||| (((w >>> 0) &&& 255#32) <<< 24)) |||
      (((w >>> 8) &&& 255#32) <<< 16)) |||
      (((w >>> 16) &&& 255#32) <<< 8)) |||
      (((w >>> 24) &&& 255#32) <<< 0)) = _
    bv_solve
  simp only [beq_self_eq_true, Bool.and_self, BitVec.toNat_ofNat, Nat.reducePow, Nat.zero_mod,
    Nat.reduceLT, ↓reduceIte, Nat.shiftLeft_eq, Nat.pow_zero, Nat.mul_one, Nat.reduceDiv, hrev]
  rfl

private theorem simdEval_su0 (vd vn : BitVec 128) :
    arm64RawSimdEval 2242 [.v128 vd, .v128 vn] = some [.v128 (sha256Su0 vd vn)] := rfl

private theorem simdEval_h2 (vd vn vm : BitVec 128) :
    arm64RawSimdEval 2277 [.v128 vd, .v128 vn, .v128 vm] =
      some [.v128 (sha256Hash vn vd vm false)] := rfl

private theorem simdEval_su1 (vd vn vm : BitVec 128) :
    arm64RawSimdEval 2278 [.v128 vd, .v128 vn, .v128 vm] =
      some [.v128 (sha256Su1 vd vn vm)] := rfl

section RawSteps

variable {m : BufMem} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
  {argVars : List VarId} {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
  {k : List Val → RegEnv → FuncM StepOutcome} {Q : StepOutcome → BufMem → Prop}

private theorem buf_step_mov {v : BitVec 128}
    (hIns : envGetList env argVars = [.v128 v, .v128 v])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 v :: env) regs k)
      Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 835 argVars) :: rest) env regs k)
      Q arm64BufRawSem :=
  buf_step_isaRaw_orr16b hIns (by simpa only [BitVec.or_self] using hCont)

private theorem buf_step_h {vd vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vd, .v128 vn, .v128 vm])
    (hCont : ∀ r : BitVec 128, r = sha256Hash vd vn vm true →
      BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 r :: env) regs k)
        Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 5 argVars) :: rest) env regs k)
      Q arm64BufRawSem :=
  buf_step_isaRaw_sha256h hIns (hCont _ rfl)

private theorem buf_step_simd1 {id : Nat} {ins : List Val} {val : BitVec 128}
    (hGe : 0x100 ≤ id) (hNe : id ≠ 0x118)
    (hTab : arm64RawTable id = some (.pureDet, .ditSafe, [.v128]))
    (hIns : envGetList env argVars = ins) (hEv : arm64RawSimdEval id ins = some [.v128 val])
    (hCont : ∀ r : BitVec 128, r = val →
      BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 r :: env) regs k)
        Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw id argVars) :: rest) env regs k)
      Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_simd_eval1 hGe hNe hTab hIns hEv (hCont _ rfl)

private theorem buf_step_add4s {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : ∀ r, r = simdAdd4S vn vm →
      BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 r :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 848 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_simd1 (by decide +kernel) (by decide +kernel) (by decide +kernel) hIns (simdEval_add4s vn vm) hCont

private theorem buf_step_rev32 {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : ∀ r, r = simdRev32 vn →
      BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 r :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 1408 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_simd1 (by decide +kernel) (by decide +kernel) (by decide +kernel) hIns (simdEval_rev32 vn) hCont

private theorem buf_step_su0 {vd vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vd, .v128 vn])
    (hCont : ∀ r, r = sha256Su0 vd vn →
      BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 r :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 2242 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_simd1 (by decide +kernel) (by decide +kernel) (by decide +kernel) hIns (simdEval_su0 vd vn) hCont

private theorem buf_step_h2 {vd vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vd, .v128 vn, .v128 vm])
    (hCont : ∀ r, r = sha256Hash vn vd vm false →
      BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 r :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 2277 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_simd1 (by decide +kernel) (by decide +kernel) (by decide +kernel) hIns (simdEval_h2 vd vn vm) hCont

private theorem buf_step_su1 {vd vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vd, .v128 vn, .v128 vm])
    (hCont : ∀ r, r = sha256Su1 vd vn vm →
      BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 r :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 2278 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_simd1 (by decide +kernel) (by decide +kernel) (by decide +kernel) hIns (simdEval_su1 vd vn vm) hCont

end RawSteps

/-! ## 3. Tier-1 `BufReaches` Block & Loop Verification -/

private def kQuadArgs : List Val :=
  (List.range 16).map fun q => .v128 (sha256KQuad q)

private theorem read_blocks_quad (blocksPtr : BitVec 64) (dqBlk : Dfrac)
    (blocksBytes : List (BitVec 8)) (off : Nat)
    (hBound : blocksBytes.length ≤ 2 ^ 64) (hRange : off + 16 ≤ blocksBytes.length) :
    (BufCell.init blocksPtr dqBlk blocksBytes).read (blocksPtr + BitVec.ofNat 64 off) .w128 =
      some (.v128 (bytesToU128LE ((blocksBytes.drop off).take 16))) := by
  rw [BufCell.read_init_w128 blocksPtr dqBlk blocksBytes off hBound hRange,
    word128OfBytesLE_eq_bytesToU128LE]

private theorem drop_take_block_quad (bs : List (BitVec 8)) (idx q : Nat) (hq : q < 4) :
    (bs.drop (64 * idx + 16 * q)).take 16 =
      (((bs.drop (64 * idx)).take 64).drop (16 * q)).take 16 := by
  rw [List.drop_take, List.take_take, List.drop_drop,
    Nat.min_eq_left (by omega)]

private theorem buf_block5 {pl : LinkPlacement} {statePtr blocksPtr : BitVec 64}
    {dqBlk : Dfrac} {abcd0 efgh0 abcd1 efgh1 : BitVec 128}
    {blocksBytes : List (BitVec 8)} {ab : AllocaId → BitVec 64} :
    BufReaches (promoteFn sha2Compress256Hw_l2 Mem2RegPlan.empty) (sha2SymAddr pl) ab 0#64
      (fun out m' =>
        (∃ nrs, out = .ret [] nrs) ∧
        m' = sha2BufMem pl statePtr blocksPtr dqBlk abcd1 efgh1 blocksBytes)
      5 [.int .w64 statePtr, .v128 efgh1, .v128 abcd1] (initRegs Mem2RegPlan.empty)
      (sha2BufMem pl statePtr blocksPtr dqBlk abcd0 efgh0 blocksBytes) arm64BufRawSem := by
  buf_enter
  buf_store 0
  · exact write_u128_exact statePtr abcd0 abcd1
  buf_pure 2
  buf_store 1
  · exact write_u128_exact (statePtr + 16#64) efgh0 efgh1
  buf_ret
  exact ⟨⟨_, rfl⟩, rfl⟩

private theorem quad_eq {a b s k wk a' b' : BitVec 128}
    (hwk : wk = simdAdd4S s k)
    (ha : a' = sha256Hash a b wk true) (he : b' = sha256Hash a b wk false) :
    sha256QuadStep a b (simdAdd4S s k) = (a', b') := by
  rw [← hwk, sha256QuadStep, ← ha, ← he]

private theorem sched_eq {s0 s1 s2 s3 u s' : BitVec 128}
    (hu : u = sha256Su0 s0 s1) (hs : s' = sha256Su1 u s2 s3) :
    sha256SchedStep s0 s1 s2 s3 = s' := by
  rw [sha256SchedStep, ← hu, ← hs]

private theorem buf_one_block {pl : LinkPlacement} {statePtr blocksPtr : BitVec 64}
    {dqBlk : Dfrac} {abcd0 efgh0 : BitVec 128} {blocksBytes : List (BitVec 8)}
    {nBlocks idx : Nat} {ab : AllocaId → BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    (hLen : blocksBytes.length = 64 * nBlocks)
    (hBound : blocksBytes.length ≤ 2 ^ 64)
    (hIdx : idx < nBlocks)
    {abcdCur efghCur : BitVec 128}
    (hCont :
      let blk := (blocksBytes.drop (64 * idx)).take 64
      let res := armv8Sha256Block128 abcdCur efghCur blk
      if idx + 1 < nBlocks then
        BufReaches (promoteFn sha2Compress256Hw_l2 Mem2RegPlan.empty) (sha2SymAddr pl) ab 0#64 Stop 2
          ([.int .w64 statePtr, .int .w64 (blocksPtr + BitVec.ofNat 64 (64 * (idx + 1))),
            .v128 res.2, .v128 res.1, .int .w64 (blocksPtr + BitVec.ofNat 64 (64 * nBlocks))] ++ kQuadArgs)
          (initRegs Mem2RegPlan.empty)
          (sha2BufMem pl statePtr blocksPtr dqBlk abcd0 efgh0 blocksBytes) arm64BufRawSem
      else
        BufReaches (promoteFn sha2Compress256Hw_l2 Mem2RegPlan.empty) (sha2SymAddr pl) ab 0#64 Stop 4
          [.int .w64 statePtr, .v128 res.2, .v128 res.1]
          (initRegs Mem2RegPlan.empty)
          (sha2BufMem pl statePtr blocksPtr dqBlk abcd0 efgh0 blocksBytes) arm64BufRawSem) :
    BufReaches (promoteFn sha2Compress256Hw_l2 Mem2RegPlan.empty) (sha2SymAddr pl) ab 0#64 Stop 2
      ([.int .w64 statePtr, .int .w64 (blocksPtr + BitVec.ofNat 64 (64 * idx)),
        .v128 efghCur, .v128 abcdCur, .int .w64 (blocksPtr + BitVec.ofNat 64 (64 * nBlocks))] ++ kQuadArgs)
      (initRegs Mem2RegPlan.empty)
      (sha2BufMem pl statePtr blocksPtr dqBlk abcd0 efgh0 blocksBytes) arm64BufRawSem := by
  let blk := (blocksBytes.drop (64 * idx)).take 64
  have hq (q : Nat) (hq : q < 4) :
      (BufCell.init blocksPtr dqBlk blocksBytes).read
        ((blocksPtr + BitVec.ofNat 64 (64 * idx)) + BitVec.ofNat 64 (16 * q)) .w128 =
      some (.v128 (bytesToU128LE ((blk.drop (16 * q)).take 16))) := by
    have hadd : (blocksPtr + BitVec.ofNat 64 (64 * idx)) + BitVec.ofNat 64 (16 * q) =
        blocksPtr + BitVec.ofNat 64 (64 * idx + 16 * q) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
    rw [hadd]
    have h := read_blocks_quad blocksPtr dqBlk blocksBytes (64 * idx + 16 * q) hBound (by omega)
    have ht : (blocksBytes.drop (64 * idx + 16 * q)).take 16 = (blk.drop (16 * q)).take 16 := by
      simpa [blk] using drop_take_block_quad blocksBytes idx q hq
    simpa [ht] using h
  have hnext : (blocksPtr + BitVec.ofNat 64 (64 * idx)) + 64#64 =
      blocksPtr + BitVec.ofNat 64 (64 * (idx + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  buf_enter
  buf_load 2; · simpa using hq 0 (by omega)
  buf_pure 2; buf_load 2; · exact hq 1 (by omega)
  refine buf_step_mov rfl (buf_step_mov rfl ?_)
  buf_pure 2; buf_load 2; · exact hq 2 (by omega)
  buf_pure 2; buf_load 2; · exact hq 3 (by omega)
  buf_pure 2
  refine buf_step_rev32 rfl fun s0_0 hs0_0 => buf_step_rev32 rfl fun s1_0 hs1_0 => ?_
  buf_pure
  refine buf_step_add4s rfl fun wk0 hwk0 => buf_step_add4s rfl fun wk1 hwk1 =>
    buf_step_su0 rfl fun u0 hu0 => buf_step_h rfl fun a1 ha1 => buf_step_h2 rfl fun e1 he1 =>
    buf_step_rev32 rfl fun s2_0 hs2_0 => buf_step_rev32 rfl fun s3_0 hs3_0 => buf_step_mov rfl (
    buf_step_su1 rfl fun s0_1 hs0_1 => buf_step_su0 rfl fun u1 hu1 =>
    buf_step_h rfl fun a2 ha2 => buf_step_h2 rfl fun e2 he2 => buf_step_add4s rfl fun wk2 hwk2 =>
    buf_step_su0 rfl fun u2 hu2 => buf_step_su1 rfl fun s1_1 hs1_1 => buf_step_mov rfl (
    buf_step_h rfl fun a3 ha3 => buf_step_h2 rfl fun e3 he3 => buf_step_add4s rfl fun wk3 hwk3 =>
    buf_step_su1 rfl fun s2_1 hs2_1 => buf_step_su0 rfl fun u3 hu3 => buf_step_mov rfl (
    buf_step_h rfl fun a4 ha4 => buf_step_h2 rfl fun e4 he4 => buf_step_add4s rfl fun wk4 hwk4 =>
    buf_step_su1 rfl fun s3_1 hs3_1 => buf_step_su0 rfl fun u4 hu4 => buf_step_mov rfl (
    buf_step_su1 rfl fun s0_2 hs0_2 => buf_step_h2 rfl fun e5 he5 => buf_step_h rfl fun a5 ha5 =>
    buf_step_add4s rfl fun wk5 hwk5 => buf_step_su0 rfl fun u5 hu5 => buf_step_mov rfl (
    buf_step_su1 rfl fun s1_2 hs1_2 => buf_step_h2 rfl fun e6 he6 => buf_step_h rfl fun a6 ha6 =>
    buf_step_add4s rfl fun wk6 hwk6 => buf_step_su0 rfl fun u6 hu6 => buf_step_mov rfl (
    buf_step_su1 rfl fun s2_2 hs2_2 => buf_step_h2 rfl fun e7 he7 => buf_step_h rfl fun a7 ha7 =>
    buf_step_add4s rfl fun wk7 hwk7 => buf_step_su0 rfl fun u7 hu7 => buf_step_mov rfl (
    buf_step_su1 rfl fun s3_2 hs3_2 => buf_step_h rfl fun a8 ha8 => buf_step_h2 rfl fun e8 he8 =>
    buf_step_add4s rfl fun wk8 hwk8 => buf_step_su0 rfl fun u8 hu8 => buf_step_mov rfl (
    buf_step_su1 rfl fun s0_3 hs0_3 => buf_step_h2 rfl fun e9 he9 => buf_step_h rfl fun a9 ha9 =>
    buf_step_add4s rfl fun wk9 hwk9 => ?_))))))))
  buf_br; buf_enter
  refine buf_step_su0 rfl fun u9 hu9 => buf_step_mov rfl (
    buf_step_su1 rfl fun s1_3 hs1_3 => buf_step_h2 rfl fun e10 he10 => buf_step_h rfl fun a10 ha10 =>
    buf_step_add4s rfl fun wk10 hwk10 => buf_step_su0 rfl fun u10 hu10 => buf_step_mov rfl (
    buf_step_su1 rfl fun s2_3 hs2_3 => buf_step_h2 rfl fun e11 he11 => buf_step_h rfl fun a11 ha11 =>
    buf_step_add4s rfl fun wk11 hwk11 => buf_step_su0 rfl fun u11 hu11 => buf_step_mov rfl (
    buf_step_su1 rfl fun s3_3 hs3_3 => buf_step_h rfl fun a12 ha12 => buf_step_h2 rfl fun e12 he12 =>
    buf_step_add4s rfl fun wk12 hwk12 => buf_step_mov rfl (
    buf_step_h2 rfl fun e13 he13 => buf_step_h rfl fun a13 ha13 => buf_step_add4s rfl fun wk13 hwk13 =>
    buf_step_mov rfl (buf_step_h2 rfl fun e14 he14 => buf_step_h rfl fun a14 ha14 =>
    buf_step_add4s rfl fun wk14 hwk14 => buf_step_mov rfl (
    buf_step_h2 rfl fun e15 he15 => buf_step_h rfl fun a15 ha15 => buf_step_add4s rfl fun wk15 hwk15 =>
    buf_step_mov rfl (buf_step_h rfl fun a16 ha16 => buf_step_h2 rfl fun e16 he16 =>
    buf_step_add4s rfl fun abcdFin habcdFin => buf_step_add4s rfl fun efghFin hefghFin => ?_)))))))
  buf_pure
  have hres : (abcdFin, efghFin) = armv8Sha256Block128 abcdCur efghCur blk := by
    unfold armv8Sha256Block128
    dsimp only [] at hwk0 hwk1 hwk2 hwk3 hwk4 hwk5 hwk6 hwk7
    dsimp only [] at hwk8 hwk9 hwk10 hwk11 hwk12 hwk13 hwk14 hwk15
    simp only [← hs0_0, ← hs1_0, ← hs2_0, ← hs3_0,
      quad_eq hwk0 ha1 he1, quad_eq hwk1 ha2 he2, quad_eq hwk2 ha3 he3, quad_eq hwk3 ha4 he4,
      sched_eq hu0 hs0_1, quad_eq hwk4 ha5 he5, sched_eq hu1 hs1_1, quad_eq hwk5 ha6 he6,
      sched_eq hu2 hs2_1, quad_eq hwk6 ha7 he7, sched_eq hu3 hs3_1, quad_eq hwk7 ha8 he8,
      sched_eq hu4 hs0_2, quad_eq hwk8 ha9 he9, sched_eq hu5 hs1_2, quad_eq hwk9 ha10 he10,
      sched_eq hu6 hs2_2, quad_eq hwk10 ha11 he11, sched_eq hu7 hs3_2, quad_eq hwk11 ha12 he12,
      sched_eq hu8 hs0_3, quad_eq hwk12 ha13 he13, sched_eq hu9 hs1_3, quad_eq hwk13 ha14 he14,
      sched_eq hu10 hs2_3, quad_eq hwk14 ha15 he15, sched_eq hu11 hs3_3, quad_eq hwk15 ha16 he16,
      ← habcdFin, ← hefghFin]
  have hres1 : (armv8Sha256Block128 abcdCur efghCur blk).1 = abcdFin := by rw [← hres]
  have hres2 : (armv8Sha256Block128 abcdCur efghCur blk).2 = efghFin := by rw [← hres]
  have hreg : initRegs Mem2RegPlan.empty = [] := rfl
  split_ifs with hCond
  · by_cases hMore : idx + 1 < nBlocks
    · exfalso
      have hNe : (blocksPtr + BitVec.ofNat 64 (64 * idx)) + 64#64 ≠
          blocksPtr + BitVec.ofNat 64 (64 * nBlocks) := by
        rw [hnext]; intro heq
        have hp := blocksPtr.isLt
        have ht := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht
        omega
      exact hNe (LawfulBEq.eq_of_beq hCond)
    · simp only [hMore, ↓reduceIte] at hCont
      dsimp only [blk] at hres1 hres2
      rw [hres1, hres2, hreg] at hCont
      exact hCont
  · by_cases hMore : idx + 1 < nBlocks
    · simp only [hMore, ↓reduceIte] at hCont
      dsimp only [blk] at hres1 hres2
      rw [hres1, hres2, hreg] at hCont
      rw [hnext]
      dsimp only []
      simpa only [kQuadArgs, List.range, List.range.loop, List.map, List.cons_append,
        List.nil_append] using hCont
    · exfalso
      have hEq : idx + 1 = nBlocks := by omega
      have hEqPtr : (blocksPtr + BitVec.ofNat 64 (64 * idx)) + 64#64 =
          blocksPtr + BitVec.ofNat 64 (64 * nBlocks) := by
        rw [hnext, hEq]
      simp [hEqPtr] at hCond

private theorem buf_loop {pl : LinkPlacement} {statePtr blocksPtr : BitVec 64}
    {dqBlk : Dfrac} {abcd0 efgh0 : BitVec 128} {blocksBytes : List (BitVec 8)}
    {nBlocks : Nat} {ab : AllocaId → BitVec 64}
    (hLen : blocksBytes.length = 64 * nBlocks)
    (hBound : blocksBytes.length ≤ 2 ^ 64) :
    ∀ (rem idx : Nat) (curSt : ShaState),
      idx + (rem + 1) = nBlocks →
      let finSt := (chunks64 (blocksBytes.drop (64 * idx))).foldl sha256CompressState curSt
      BufReaches (promoteFn sha2Compress256Hw_l2 Mem2RegPlan.empty) (sha2SymAddr pl) ab 0#64
        (fun out m' =>
          (∃ nrs, out = .ret [] nrs) ∧
          m' = sha2BufMem pl statePtr blocksPtr dqBlk
            (packSha256State128 finSt).1 (packSha256State128 finSt).2 blocksBytes)
        2
        ([.int .w64 statePtr, .int .w64 (blocksPtr + BitVec.ofNat 64 (64 * idx)),
          .v128 (packSha256State128 curSt).2, .v128 (packSha256State128 curSt).1,
          .int .w64 (blocksPtr + BitVec.ofNat 64 (64 * nBlocks))] ++ kQuadArgs)
        (initRegs Mem2RegPlan.empty)
        (sha2BufMem pl statePtr blocksPtr dqBlk abcd0 efgh0 blocksBytes) arm64BufRawSem
  | 0, idx, curSt, hSum => by
      dsimp only
      refine buf_one_block hLen hBound (by omega) ?_
      have hNotMore : ¬(idx + 1 < nBlocks) := by omega
      simp only [hNotMore, ↓reduceIte]
      have hblk64 : ((blocksBytes.drop (64 * idx)).take 64).length = 64 :=
        List.length_take_of_le (by rw [List.length_drop]; omega)
      have hpack := armv8Sha256Block128_pack_eq curSt ((blocksBytes.drop (64 * idx)).take 64) hblk64
      have hchunks : chunks64 (blocksBytes.drop (64 * idx)) =
          [(blocksBytes.drop (64 * idx)).take 64] := by
        rw [chunks64_eq_cons_of_le (by rw [List.length_drop]; omega),
          chunks64_of_length_lt (by rw [List.length_drop, List.length_drop]; omega)]
      rw [hpack, hchunks, List.foldl_cons, List.foldl_nil]
      buf_enter
      buf_br
      exact buf_block5
  | rem + 1, idx, curSt, hSum => by
      dsimp only
      refine buf_one_block hLen hBound (by omega) ?_
      have hMore : idx + 1 < nBlocks := by omega
      simp only [hMore, ↓reduceIte]
      have hblk64 : ((blocksBytes.drop (64 * idx)).take 64).length = 64 :=
        List.length_take_of_le (by rw [List.length_drop]; omega)
      have hpack := armv8Sha256Block128_pack_eq curSt ((blocksBytes.drop (64 * idx)).take 64) hblk64
      have hchunks : chunks64 (blocksBytes.drop (64 * idx)) =
          (blocksBytes.drop (64 * idx)).take 64 :: chunks64 (blocksBytes.drop (64 * (idx + 1))) := by
        rw [chunks64_eq_cons_of_le (by rw [List.length_drop]; omega), List.drop_drop,
          show 64 * idx + 64 = 64 * (idx + 1) by omega]
      rw [hpack, hchunks, List.foldl_cons]
      exact buf_loop hLen hBound rem (idx + 1)
        (sha256CompressState curSt ((blocksBytes.drop (64 * idx)).take 64)) (by omega)

private theorem buf_entry {pl : LinkPlacement} {statePtr blocksPtr : BitVec 64}
    {dqBlk : Dfrac} {initState : ShaState} {blocksBytes : List (BitVec 8)}
    {nBlocks : Nat} {ab : AllocaId → BitVec 64}
    (hLen : blocksBytes.length = 64 * nBlocks)
    (hBound : blocksBytes.length ≤ 2 ^ 64) :
    let finSt := (chunks64 blocksBytes).foldl sha256CompressState initState
    BufReaches (promoteFn sha2Compress256Hw_l2 Mem2RegPlan.empty) (sha2SymAddr pl) ab 0#64
      (fun out m' =>
        (∃ nrs, out = .ret [] nrs) ∧
        m' = sha2BufMem pl statePtr blocksPtr dqBlk
          (packSha256State128 finSt).1 (packSha256State128 finSt).2 blocksBytes)
      sha2Compress256Hw_l2.entry
      [.int .w64 statePtr, .int .w64 blocksPtr, .int .w64 (BitVec.ofNat 64 nBlocks)]
      (initRegs Mem2RegPlan.empty)
      (sha2BufMem pl statePtr blocksPtr dqBlk
        (packSha256State128 initState).1 (packSha256State128 initState).2 blocksBytes)
      arm64BufRawSem := by
  dsimp only
  buf_enter
  buf_load 0; · exact read_u128_exact statePtr .full (packSha256State128 initState).1
  buf_pure 2
  buf_load 1; · exact read_u128_exact (statePtr + 16#64) .full (packSha256State128 initState).2
  buf_pure 2
  buf_branch
  · rename_i hZero
    have hn0 : nBlocks = 0 := by
      have heq : BitVec.ofNat 64 nBlocks = 0#64 := LawfulBEq.eq_of_beq hZero
      have ht := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at ht
      omega
    have hchunks : chunks64 blocksBytes = [] := chunks64_of_length_lt (by omega)
    rw [hchunks, List.foldl_nil]
    exact buf_block5
  · rename_i hNonZero
    cases nBlocks with
    | zero => simp at hNonZero
    | succ m =>
      buf_enter
      buf_pure; (buf_load 3; exact read_u128_exact _ _ _); buf_pure; (buf_load 4; exact read_u128_exact _ _ _)
      buf_pure; (buf_load 5; exact read_u128_exact _ _ _); buf_pure; (buf_load 7; exact read_u128_exact _ _ _)
      buf_pure; (buf_load 6; exact read_u128_exact _ _ _); buf_pure; (buf_load 8; exact read_u128_exact _ _ _)
      buf_pure; (buf_load 10; exact read_u128_exact _ _ _); buf_pure; (buf_load 9; exact read_u128_exact _ _ _)
      buf_pure; (buf_load 11; exact read_u128_exact _ _ _); buf_pure; (buf_load 13; exact read_u128_exact _ _ _)
      buf_pure; (buf_load 12; exact read_u128_exact _ _ _); buf_pure; (buf_load 14; exact read_u128_exact _ _ _)
      buf_pure; (buf_load 15; exact read_u128_exact _ _ _); buf_pure; (buf_load 16; exact read_u128_exact _ _ _)
      buf_pure; (buf_load 17; exact read_u128_exact _ _ _); buf_pure; (buf_load 18; exact read_u128_exact _ _ _)
      buf_br
      rw [lsl6_ofNat]
      have hloop := buf_loop (pl := pl) (statePtr := statePtr) (blocksPtr := blocksPtr)
        (dqBlk := dqBlk) (abcd0 := (packSha256State128 initState).1)
        (efgh0 := (packSha256State128 initState).2) (blocksBytes := blocksBytes)
        (nBlocks := m + 1) (ab := ab) hLen hBound m 0 initState (by omega)
      have hreg : initRegs Mem2RegPlan.empty = [] := rfl
      rw [hreg] at hloop
      dsimp only at hloop
      simpa only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero, List.drop_zero,
        kQuadArgs, List.range, List.range.loop, List.map, List.cons_append,
        List.nil_append] using hloop

/-! ## 4. `AbiSpec` & Top-Level `aarch64_sha2_compress_atom_ok` -/

private theorem abiCallOk_absorb_ctx {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx P : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hP : ctx ⊢ P)
    (hok : AbiCallOk onExit entry ctx { spec with pre := fun rb => spec.pre rb ∗ P } .sysv) :
    AbiCallOk onExit entry ctx spec .sysv := by
  rw [AbiCallOk.def_iff] at hok ⊢
  intro rb cap hsp hcap
  have hdup : ctx ⊢ ctx ∗ P :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ hP)
  have hpre : (ctx ∗ regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗ spec.pre rb) ⊢
      (ctx ∗ regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗ (spec.pre rb ∗ P)) :=
    Entails.trans (sepConj_mono_left _ hdup) (by sep_perm)
  exact Reaches.mono_pre hpre (hok rb cap hsp hcap)

private theorem sha2_no_call_relocs :
    ∀ r ∈ rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom.relocs,
      r.kind ≠ .call26 ∧ r.kind ≠ .jump26 := by
  decide +kernel

private theorem sha2_dataRefs_ok (pl : LinkPlacement) :
    ∀ desc ∈ sha2Compress256Hw_hints.dataRefs,
      (sha2EnvCtx pl).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by
  intro desc hmem
  simp only [sha2Compress256Hw_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [sha2EnvCtx, Arm64EnvCtx.empty, sha2SymAddr] <;> rfl

public section

export LibsignalBinary.Proofs.Crypto.Sha2.Compress256HwBase (Sha2Cst16Loaded)

/-- `AbiSpec` for `_RNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compress` (`32` B stack). -/
@[expose] def aarch64Sha2CompressSpec
    (statePtr blocksPtr : BitVec 64) (dqBlk : Dfrac)
    (initState : ShaState) (blocksBytes : List (BitVec 8)) (nBlocks : Nat) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0 = statePtr ∧ rb.x1 = blocksPtr ∧ rb.x2 = BitVec.ofNat 64 nBlocks ∧
      blocksBytes.length = 64 * nBlocks⌝ ∗
    (ptsTo statePtr .full (shaStateBytes initState) ∗ ptsTo blocksPtr dqBlk blocksBytes)
  post := fun _ _ =>
    ptsTo statePtr .full
      (shaStateBytes ((chunks64 blocksBytes).foldl sha256CompressState initState)) ∗
    ptsTo blocksPtr dqBlk blocksBytes

/-- `rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom` satisfies
`aarch64Sha2CompressSpec` (`0-sorry`). -/
theorem aarch64_sha2_compress_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom pl)
    (hcst : ctx ⊢ Sha2Cst16Loaded pl)
    (hcpu : ctx ⊢ AtomSep.cpuSha256)
    (statePtr blocksPtr : BitVec 64) (dqBlk : Dfrac)
    (initState : ShaState) (blocksBytes : List (BitVec 8)) (nBlocks : Nat) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom.id) ctx
      (aarch64Sha2CompressSpec statePtr blocksPtr dqBlk initState blocksBytes nBlocks) := by
  refine abiCallOk_absorb_ctx (Entails.trans hcst (sha2Cst16Loaded_ptsTo pl)) ?_
  have hEmp : ctx ⊢ emp :=
    Entails.trans (Entails.of_eq (AtomSep.sepConj_emp ctx).symm) (sepConj_elim_right ctx emp)
  have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded
      rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom pl :=
    Entails.trans hEmp (AtomSep.ABI.V2.atomVeneersLoaded_of_relocs fun r hr hk => by
      have ⟨h1, h2⟩ := sha2_no_call_relocs r hr
      rcases hk with h | h <;> contradiction)
  have hCpu : ctx ⊢ AtomSep.cpuProp
      (fun c => AtomSep.cpuProfileSupports sha2Compress256Hw_hints.reqCpu c = true) :=
    Entails.trans hcpu (by
      rw [AtomSep.cpuSha256_eq]
      exact AtomSep.cpuProp_mono fun c hc => by
        simp [AtomSep.cpuProfileSupports, sha2Compress256Hw_hints,
          CpuProfile.pmullEnabled, CpuProfile.sha512Enabled, CpuProfile.lrcpc2Enabled, hc])
  have hLower := sha2Compress256Hw_lowerSound onExit pl ctx (sha2EnvCtx pl) hcode hVen hCpu
    (sha2_dataRefs_ok pl)
  let finSt := (chunks64 blocksBytes).foldl sha256CompressState initState
  let v4Spec : V4CallSpec SepProp := {
    cc := 0
    pre := fun args =>
      ⌜args = [.int .w64 statePtr, .int .w64 blocksPtr, .int .w64 (BitVec.ofNat 64 nBlocks)] ∧
        blocksBytes.length = 64 * nBlocks⌝ ∗
      (ptsTo statePtr .full (shaStateBytes initState) ∗ ptsTo blocksPtr dqBlk blocksBytes ∗
        Sha2Cst16PtsTo pl)
    post := fun _ _ =>
      ptsTo statePtr .full (shaStateBytes finSt) ∗ ptsTo blocksPtr dqBlk blocksBytes
  }
  refine abiCallOk_of_funcIR_buf_noTpidr_conseq
    (plan := Mem2RegPlan.empty) (checkMem2Reg_empty sha2Compress256Hw_l2) rfl
    (by dsimp only [aarch64Sha2CompressSpec, sha2Compress256Hw_hints]; omega) hLower v4Spec ?_ ?_ ?_
  · intro rb
    dsimp only [aarch64Sha2CompressSpec, v4Spec, ProofLib.Arm64.V4.readCallConvArgs,
      sha2Compress256Hw_cc]
    rw [AtomSep.sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hLen⟩ => ?_
    refine AtomSep.pure_sepConj_intro_left ?_ (by sep_perm)
    refine ⟨?_, hLen⟩
    change [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2] = _
    rw [hx0, hx1, hx2]
  · intro _ _
    exact Entails.refl _
  · intro args ab
    dsimp only [v4Spec]
    refine AtomSep.pure_sepConj_elim_left fun ⟨hArgs, hLen⟩ => ?_
    subst hArgs
    refine Entails.trans (AtomSep.assert_pure_left
      (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_left _ _)
        (ptsTo_length_le blocksPtr dqBlk blocksBytes))))
      (AtomSep.pure_sepConj_elim_left fun hBound => ?_)
    refine bufWitness_intro (raw := arm64BufRawSem)
      (hLe := ProofLib.Core.V5.instBufRawLeRefl arm64BufRawSem)
      (hReach := buf_entry (pl := pl) (statePtr := statePtr) (blocksPtr := blocksPtr)
        (dqBlk := dqBlk) (initState := initState) (blocksBytes := blocksBytes)
        (nBlocks := nBlocks) (ab := ab) hLen hBound) (F := emp) ?_ ?_
    · rw [shaStateBytes_ptsTo_pair statePtr .full initState]
      simp only [sha2BufMem, ProofLib.Arm64.V5.interpBufMem_arm64_init,
        ProofLib.Arm64.V5.interpBufMem_arm64_nil]
      dsimp only [Sha2Cst16PtsTo, ptsToU128]
      sep_perm
    · rw [shaStateBytes_ptsTo_pair statePtr .full finSt]
      simp only [sha2BufMem, ProofLib.Arm64.V5.interpBufMem_arm64_init,
        ProofLib.Arm64.V5.interpBufMem_arm64_nil]
      dsimp only [ptsToU128]
      exact Entails.trans (by sep_perm)
        (sepConj_elim_left ((ptsTo statePtr .full (leBytes128 (packSha256State128 finSt).1) ∗
          ptsTo (statePtr + 16#64) .full (leBytes128 (packSha256State128 finSt).2)) ∗
          ptsTo blocksPtr dqBlk blocksBytes) _)

end

end LibsignalBinary.Proofs.Crypto.Sha2.Compress256Hw
