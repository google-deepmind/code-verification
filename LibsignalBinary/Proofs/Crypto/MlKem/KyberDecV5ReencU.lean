/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import GeneratedLean.VDec.MlKemV5KyberDecDecompShards.Meta -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024SerBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim -- proof-setup: allow-public-import

import ProofLib.Arm64.Sep.Tactics
import ProofLib.Core.V5.Tier1.FuncBuf
import ProofLib.Arm64.V5.Arm64RawStep
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeMid
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncV5ReencU
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvUnrolledSpec
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Ser11Aux
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2NttMulPure
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedMulBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine
import LibsignalBinary.Proofs.Common.FastSep
import LibsignalBinary.Proofs.Common.RflKernel
meta import Lean

/-!
# Wave 4C Phase 7 (`b288..b332` → `b333`): `kyber_decapsulate` `u'` + `ct1'` (ProofLib V5)

Proves blocks `288..332 → 333` of `GeneratedLean.VDec.MlKemV5KyberDecDecomp.mlkemV5KyberDec_l1`
under `keptAllocaPlan 34800`:
- Part A (`b288..b326 → b327`, entry `b288` `[x29Val]` → mid-cut `b327` `[ab 0 + 12480#64, x29Val]`):
  copies `e2` (`512` B) from `[14560..15072)` to `[1600..2080)` (480 B), `[2096..2112)` (16 B), and
  `[2128..2144)` (16 B), zeroes `u'[0..3]` (`2048` B) at `[30576..32624)` via `memset` (`sym 0`),
  and runs the 4-row outer loop computing `u'[i] = Barrett(InvNTT(A^T[i] · rHat) + e1[i])` for
  `i = 0..3` (reading pre-spilled `ro2150`/`ro2140` at `[144..160)`/`[160..176)` and `zetaAtom` at
  `sym 6`/`sym 8`).
- Part B (`b327..b332 → b333`, exit `b333` `[ab 0 + 12480#64, x29Val]`):
  copies `u'[0..3]` to `[14576..16624)` via `memcpy` (`sym 2`), loads the 3 serialization constants
  (`sym 45..47`), and runs the 4-poly Compress11 + Serialize11 loop writing `ct1'` (`4 × 352 = 1408` B)
  to `[24832..26240)`.
- Preserves every byte of `alloca 0` outside `kyberDecReencUWritten` byte-for-byte via SL framing
  (including `[0..128)` `m'` spill, `[128..136)` `sretPtr`, `[136..144)` `ctPtr`, `[144..176)`
  `ro2150`/`ro2140`, `[2624..2656)` `kGood`, `[2688..4288)` `z‖ct`, `[4288..12480)` `A^T`,
  `[12480..14528)` `t_hat`, `[26448..28496)` `r_hat`, `[28496..30544)` `e1`, and `[34560..34592)`
  `kRej`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecV5ReencU

open scoped LibsignalBinary.Proofs.Common.FastSep
open scoped LibsignalBinary.Proofs.Common.RflKernel

private theorem list_drop_eq_cons {α : Type _} {l : List α} {k : Nat} (h : k < l.length) :
    l.drop k = l[k] :: l.drop (k + 1) := by
  induction l generalizing k with
  | nil => cases h
  | cons _ _ ih =>
      cases k with
      | zero => rfl
      | succ m => exact ih (Nat.lt_of_succ_lt_succ h)

private theorem list_eq_14_cons {α : Type _} (l : List α) (h : 14 ≤ l.length) :
    ∃ v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 rest,
      l = v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: v8 :: v9 :: v10 :: v11 :: v12 :: v13 :: rest := by
  let g (k : Nat) (hk : k < 14) : α := l[k]'(Nat.lt_of_lt_of_le hk h)
  have s : ∀ k, (hk : k < 14) → l.drop k = g k hk :: l.drop (k + 1) :=
    fun _ hk => list_drop_eq_cons (Nat.lt_of_lt_of_le hk h)
  refine ⟨g 0 (by decide), g 1 (by decide), g 2 (by decide), g 3 (by decide), g 4 (by decide),
    g 5 (by decide), g 6 (by decide), g 7 (by decide), g 8 (by decide), g 9 (by decide),
    g 10 (by decide), g 11 (by decide), g 12 (by decide), g 13 (by decide), l.drop 14, ?_⟩
  change l.drop 0 = _
  rw [s 0 (by decide), s 1 (by decide), s 2 (by decide), s 3 (by decide), s 4 (by decide),
      s 5 (by decide), s 6 (by decide), s 7 (by decide), s 8 (by decide), s 9 (by decide),
      s 10 (by decide), s 11 (by decide), s 12 (by decide), s 13 (by decide)]

private theorem list_eq_17 {α : Type _} (l : List α) (h : l.length = 17) :
    ∃ s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16,
      l = [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16] := by
  have hLe : 17 ≤ l.length := Nat.le_of_eq h.symm
  let g (k : Nat) (hk : k < 17) : α := l[k]'(Nat.lt_of_lt_of_le hk hLe)
  have s : ∀ k, (hk : k < 17) → l.drop k = g k hk :: l.drop (k + 1) :=
    fun _ hk => list_drop_eq_cons (Nat.lt_of_lt_of_le hk hLe)
  refine ⟨g 0 (by decide), g 1 (by decide), g 2 (by decide), g 3 (by decide), g 4 (by decide),
    g 5 (by decide), g 6 (by decide), g 7 (by decide), g 8 (by decide), g 9 (by decide),
    g 10 (by decide), g 11 (by decide), g 12 (by decide), g 13 (by decide), g 14 (by decide),
    g 15 (by decide), g 16 (by decide), ?_⟩
  change l.drop 0 = _
  rw [s 0 (by decide), s 1 (by decide), s 2 (by decide), s 3 (by decide), s 4 (by decide),
      s 5 (by decide), s 6 (by decide), s 7 (by decide), s 8 (by decide), s 9 (by decide),
      s 10 (by decide), s 11 (by decide), s 12 (by decide), s 13 (by decide), s 14 (by decide),
      s 15 (by decide), s 16 (by decide), List.drop_eq_nil_of_le (Nat.le_of_eq h)]

private theorem list_eq_23_cons {α : Type _} (l : List α) (h : 23 ≤ l.length) :
    ∃ v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 : α,
      l = v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: v8 :: v9 :: v10 :: v11 ::
          v12 :: v13 :: v14 :: v15 :: v16 :: v17 :: v18 :: v19 :: v20 :: v21 :: v22 :: l.drop 23 := by
  let g (k : Nat) (hk : k < 23) : α := l[k]'(Nat.lt_of_lt_of_le hk h)
  have s : ∀ k, (hk : k < 23) → l.drop k = g k hk :: l.drop (k + 1) :=
    fun _ hk => list_drop_eq_cons (Nat.lt_of_lt_of_le hk h)
  refine ⟨g 0 (by decide), g 1 (by decide), g 2 (by decide), g 3 (by decide), g 4 (by decide),
    g 5 (by decide), g 6 (by decide), g 7 (by decide), g 8 (by decide), g 9 (by decide),
    g 10 (by decide), g 11 (by decide), g 12 (by decide), g 13 (by decide), g 14 (by decide),
    g 15 (by decide), g 16 (by decide), g 17 (by decide), g 18 (by decide), g 19 (by decide),
    g 20 (by decide), g 21 (by decide), g 22 (by decide), ?_⟩
  change l.drop 0 = _
  rw [s 0 (by decide), s 1 (by decide), s 2 (by decide), s 3 (by decide), s 4 (by decide),
      s 5 (by decide), s 6 (by decide), s 7 (by decide), s 8 (by decide), s 9 (by decide),
      s 10 (by decide), s 11 (by decide), s 12 (by decide), s 13 (by decide), s 14 (by decide),
      s 15 (by decide), s 16 (by decide), s 17 (by decide), s 18 (by decide), s 19 (by decide),
      s 20 (by decide), s 21 (by decide), s 22 (by decide)]

open _root_.Arm64 _root_.Arm64.Process
open AtomSep (
  Dfrac Entails SepProp emp emp_sepConj ptsTo ptsTo_append
  pure_sepConj_elim_left pure_sepConj_intro_left sepConj_assoc sepConj_emp sepConj_mono
)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open LibsignalBinary.Generated.Crypto (
  cst16_off2140Atom cst16_off2150Atom cst8_off118Atom cst8_off120Atom cst8_off128Atom
)
open GeneratedLean.VDec.MlKemV5KyberDecDecomp (mlkemV5KyberDec_l1)
open CryptoGames.MLKEM (
  Poly Poly16 polyAdd polyInvNtt compressAndEncode vecDotNtt
  neonBarrettReduce16 neonInvNttMontgomery16 neonPolyNttMul16 bytesToPoly16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (zetaTableAt)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane16 dup8x16 PolyVec128 pack8x16_lane16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdSqdmulh8h simdMla8h simdSshr8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (simdMontMul8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents polyAdd16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (
  neonPolyInvNttFromMontInv16 simdBarrett8h simdBarrett8h_eq_mla
  invNttLayer2VecPair invNttLayer4VecPair
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress (neonCompress8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (
  byteEncodeChunkVec byteEncodeChunkVec_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (dup4x32)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (
  zetaAtom zetaAtom_bytes_len
  cst16_off2140_word128 cst16_off2150_word128
  cst8_off118_word64 cst8_off120_word64 cst8_off128_word64
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024SerBase (
  chunkPrefixBytes chunkPrefixBytes_length
  polyBounded16_imp_compress_bounds compressChunkVec_flatten_eq_compressAndEncode
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs (
  poly16ToBytes poly16ToBytes_length
  word128_eq_polyVec128 readSlice16_word128 polyVec128_bytesToPoly16_poly16ToBytes
  bytesToPoly16_poly16ToBytes zetas_read_u16 zetas_read_u16_ne_0x8000
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2NttMulPure (
  nttMulChunkVecs nttMulChunkVecs_eq_polyVec128
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedMulBase (neonPolyNttMul16_comm)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase (
  invNttLayer2VecPair_eq_polyVec128 invNttLayer4VecPair_eq_polyVec128
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (memcpyFullV4Spec)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (
  evalMlKemRaw evalMlKemRaw_sound
  SymVal SymBuf SymBuf.Matches SymBufsMatch
  symBufsMatch_nil symBufsMatch_cons symBufsMatch_nil_elim symBufsMatch_cons_elim
  symBases symBases_agree lookupNat disjointRange isDfracFull symEnvGet
  stepMlKemPure stepMlKemOp stepMlKemOps stepMlKemOpsFast stepMlKemOp_preserves_bases
  envGet_map_symVal envGetList_map_symVal evalPromotedOps_append_bind
  strictHead strictSymBuf strictSymBufs keptAllocaPlan
  bufFuncMReaches_of_stepMlKemOps bufFuncMReaches_of_stepMlKemOpsFast arm64WpFuncM_of_stepMlKemOpsFast
  bufReaches_br_of_stepMlKemOpsFast bufReaches_condBr_of_stepMlKemOpsFast
  bufReaches_keptAllocaPlan
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (
  poly16Bytes bytesToPoly16_poly16Bytes poly16Bytes_bytesToPoly16
  simdAdd8h_comm tbl_zetaAtom_layer2 tbl_zetaAtom_layer4
  invNttLayer2VecPair_eq_asm invNttLayer4VecPair_eq_asm
  uPostPoly16 uPostPoly16_size polyVec128_uPostPoly16 simdMontMul8h_1441_precomp
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvUnrolledSpec (
  Vec32 invBf8L invBfBarrettL invBfR
  stage8Vec32 stage16Vec32 stage32Vec32 stage64Vec32 stage128Vec32 barrettVec32
  invUnrolledPartAVec32 invUnrolledPartBVec32 invUnrolledVec32 invUnrolledVec32_ofPoly_eq
  invMont_k01 invMont_k02 invMont_k03 invMont_k04 invMont_k05 invMont_k06 invMont_k07
  invMont_k08 invMont_k09 invMont_k10 invMont_k11 invMont_k12 invMont_k13 invMont_k14
  invMont_k15 invMont_k16 invMont_k17 invMont_k18 invMont_k19 invMont_k20 invMont_k21
  invMont_k22 invMont_k23 invMont_k24 invMont_k25 invMont_k26 invMont_k27 invMont_k28
  invMont_k29 invMont_k30 invMont_k31
)

public section

/-! ## 1. Public Plan, Callee Contracts, `.rodata` Context, & Pure Specifications -/

/-- Kept-alloca Mem2Reg plan for `mlkemV5KyberDec_l1` (`alloca 0` = `34800` B). -/
@[expose] def kyberDecPlan : Mem2RegPlan := keptAllocaPlan 34800

theorem checkMem2Reg_kyberDec :
    checkMem2Reg mlkemV5KyberDec_l1 kyberDecPlan = true := by
  have hA : mlkemV5KyberDec_l1.allocas = [{ size := 34800, align := 16 }] := rfl
  simp only [checkMem2Reg, checkPlanValid, checkPlanLayout, checkEntryAbs,
    kyberDecPlan, keptAllocaPlan, hA]
  decide

/-- V4 `memset` specification over initialized destination bytes (`sym 0`, `ccId 1`). -/
@[expose] def kyberDecMemsetFullV4Spec (ccId : CallConvId) (dstBs : List (BitVec 8)) :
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

/-- External call contracts required by Phase 7 (`b288..b332`):
    `sym 0` = `memset` (`ccId 1`) and `sym 2` = `memcpy` (`ccId 1`). -/
structure KyberDecReencUCallsOk (envCtx : Arm64EnvCtx) : Prop where
  memset_ok : ∀ dstBs : List (BitVec 8),
    envCtx.calls 0 1 (kyberDecMemsetFullV4Spec 1 dstBs)
  memcpy_ok : ∀ dstBs srcBs : List (BitVec 8),
    envCtx.calls 2 1 (memcpyFullV4Spec 1 .full dstBs srcBs)

/-- Read-only constant memory required during Phase 7 (`b288..b332`):
    `zetaAtom` (`sym 6` = `zetasPtr`, `sym 8` = `zetasPtr + 134#64`) and the 3 serialization
    constants (`sym 45..47`: `cst8_off128Atom`, `cst8_off120Atom`, `cst8_off118Atom`). -/
@[expose] def kyberDecReencURoSep (envCtx : Arm64EnvCtx) (zetasPtr : BitVec 64)
    (dqZ : Dfrac) : SepProp :=
  ptsTo zetasPtr dqZ zetaAtom.bytes ∗
  ptsTo (envCtx.symAddr 45) .discarded cst8_off128Atom.bytes ∗
  ptsTo (envCtx.symAddr 46) .discarded cst8_off120Atom.bytes ∗
  ptsTo (envCtx.symAddr 47) .discarded cst8_off118Atom.bytes

/-- Stack byte offsets in `alloca 0` (`[0, 34800)`) written during Phase 7 (`b288..b332`).
    Every index outside `kyberDecReencUWritten` is preserved byte-for-byte from `b288` to `b333`. -/
@[expose] def kyberDecReencUWritten (idx : Nat) : Prop :=
  (1600 ≤ idx ∧ idx < 2080) ∨
  (2096 ≤ idx ∧ idx < 2112) ∨
  (2128 ≤ idx ∧ idx < 2144) ∨
  (2160 ≤ idx ∧ idx < 2560) ∨
  (14560 ≤ idx ∧ idx < 16632) ∨
  (24832 ≤ idx ∧ idx < 26240) ∨
  (30576 ≤ idx ∧ idx < 32624) ∨
  (33136 ≤ idx ∧ idx < 33656) ∨
  (33664 ≤ idx ∧ idx < 34368)

/-- Pure 4-term NTT dot product (unreduced sum of 4 `neonPolyNttMul16` products). -/
@[expose] def kyberDecDot4Poly (a0 a1 a2 a3 r0 r1 r2 r3 : Poly16) : Poly16 :=
  polyAdd16
    (polyAdd16
      (polyAdd16 (neonPolyNttMul16 a0 r0) (neonPolyNttMul16 a1 r1))
      (neonPolyNttMul16 a2 r2))
    (neonPolyNttMul16 a3 r3)

/-- Pure single-row Phase 7 polynomial `u'[i] = Barrett(InvNTT(A^T[i] · rHat) + e1[i])`. -/
@[expose] def kyberDecUPoly (a0 a1 a2 a3 r0 r1 r2 r3 e1 : Poly16) : Poly16 :=
  (polyAdd16 (neonPolyInvNttFromMontInv16 (kyberDecDot4Poly a0 a1 a2 a3 r0 r1 r2 r3)) e1).map
    neonBarrettReduce16

theorem kyberDecUPoly_spec
    {a0 a1 a2 a3 r0 r1 r2 r3 e1 : Poly16}
    {fa0 fa1 fa2 fa3 fr0 fr1 fr2 fr3 fe1 : Poly}
    (ha0_b : PolyBounded16 4095 a0) (ha1_b : PolyBounded16 4095 a1)
    (ha2_b : PolyBounded16 4095 a2) (ha3_b : PolyBounded16 4095 a3)
    (hr0_b : PolyBounded16 4095 r0) (hr1_b : PolyBounded16 4095 r1)
    (hr2_b : PolyBounded16 4095 r2) (hr3_b : PolyBounded16 4095 r3)
    (ha0_r : PolyRepresents a0 fa0) (ha1_r : PolyRepresents a1 fa1)
    (ha2_r : PolyRepresents a2 fa2) (ha3_r : PolyRepresents a3 fa3)
    (hr0_r : PolyRepresents r0 fr0) (hr1_r : PolyRepresents r1 fr1)
    (hr2_r : PolyRepresents r2 fr2) (hr3_r : PolyRepresents r3 fr3)
    (he1_b : PolyBounded16 2 e1) (he1_r : PolyRepresents e1 fe1) :
    let fu := polyAdd (polyInvNtt (vecDotNtt 4 #[fa0, fa1, fa2, fa3] #[fr0, fr1, fr2, fr3])) fe1
    PolyBounded16 1664 (kyberDecUPoly a0 a1 a2 a3 r0 r1 r2 r3 e1) ∧
    PolyRepresents (kyberDecUPoly a0 a1 a2 a3 r0 r1 r2 r3 e1) fu :=
  KyberEncV5ReencU.kyberEncUPoly_spec ha0_b ha1_b ha2_b ha3_b hr0_b hr1_b hr2_b hr3_b
    ha0_r ha1_r ha2_r ha3_r hr0_r hr1_r hr2_r hr3_r he1_b he1_r

/-- Pure 352-byte Compress11 + Serialize11 encoding of a `Poly16` polynomial, matching
    `b328..b332` of `kyber_decapsulate`. -/
@[expose] def kyberDecSer11PolyBytes (p : Poly16) : List (BitVec 8) :=
  chunkPrefixBytes
    (fun c =>
      byteEncodeChunkVec 11
        (neonCompress8h 11 (PolyVec128 p ⟨2 * (c % 16), by omega⟩))
        (neonCompress8h 11 (PolyVec128 p ⟨2 * (c % 16) + 1, by omega⟩))) 16

theorem kyberDecSer11PolyBytes_length (p : Poly16) :
    (kyberDecSer11PolyBytes p).length = 352 := by
  simpa [kyberDecSer11PolyBytes] using
    chunkPrefixBytes_length (stride := 22)
      (fun c =>
        byteEncodeChunkVec 11
          (neonCompress8h 11 (PolyVec128 p ⟨2 * (c % 16), by omega⟩))
          (neonCompress8h 11 (PolyVec128 p ⟨2 * (c % 16) + 1, by omega⟩)))
      (fun _ => byteEncodeChunkVec_length 11 _ _) 16

theorem kyberDecSer11PolyBytes_eq_compressAndEncode
    {B : Int} {p : Poly16} {f : Poly}
    (hf : f.size = 256) (hB : B < 3329)
    (hbnd : PolyBounded16 B p) (hrep : PolyRepresents p f) :
    kyberDecSer11PolyBytes p = compressAndEncode 11 f := by
  have hp : p.size = 256 := hbnd.1
  have hbp : bytesToPoly16 (poly16Bytes p) = p := bytesToPoly16_poly16Bytes hp
  have hMain := compressChunkVec_flatten_eq_compressAndEncode (d := 11) (by omega)
    (inBytes := poly16Bytes p) hf
    (by rw [hbp]; exact polyBounded16_imp_compress_bounds hB hbnd)
    (by rw [hbp]; exact hrep)
  simpa [kyberDecSer11PolyBytes, hbp] using hMain

theorem kyberDecCt1_eq_compressAndEncode
    {a0 a1 a2 a3 r0 r1 r2 r3 e1 : Poly16}
    {fa0 fa1 fa2 fa3 fr0 fr1 fr2 fr3 fe1 : Poly}
    (ha0_b : PolyBounded16 4095 a0) (ha1_b : PolyBounded16 4095 a1)
    (ha2_b : PolyBounded16 4095 a2) (ha3_b : PolyBounded16 4095 a3)
    (hr0_b : PolyBounded16 4095 r0) (hr1_b : PolyBounded16 4095 r1)
    (hr2_b : PolyBounded16 4095 r2) (hr3_b : PolyBounded16 4095 r3)
    (ha0_r : PolyRepresents a0 fa0) (ha1_r : PolyRepresents a1 fa1)
    (ha2_r : PolyRepresents a2 fa2) (ha3_r : PolyRepresents a3 fa3)
    (hr0_r : PolyRepresents r0 fr0) (hr1_r : PolyRepresents r1 fr1)
    (hr2_r : PolyRepresents r2 fr2) (hr3_r : PolyRepresents r3 fr3)
    (he1_b : PolyBounded16 2 e1) (he1_r : PolyRepresents e1 fe1) :
    let fu := polyAdd (polyInvNtt (vecDotNtt 4 #[fa0, fa1, fa2, fa3] #[fr0, fr1, fr2, fr3])) fe1
    kyberDecSer11PolyBytes (kyberDecUPoly a0 a1 a2 a3 r0 r1 r2 r3 e1) = compressAndEncode 11 fu := by
  intro fu
  have hU := kyberDecUPoly_spec ha0_b ha1_b ha2_b ha3_b hr0_b hr1_b hr2_b hr3_b
    ha0_r ha1_r ha2_r ha3_r hr0_r hr1_r hr2_r hr3_r he1_b he1_r
  have hSize : fu.size = 256 := by
    simp only [fu, polyAdd, Array.size_ofFn]
  exact kyberDecSer11PolyBytes_eq_compressAndEncode hSize (by omega) hU.1 hU.2

/-! ## 2. Certified Reflective InvNTT Engine (`b303..b324 → b325`, 22 blocks, 2,163 ops) -/

private def vec32Get (s : Vec32) : Nat → BitVec 128
  | 0 => s.v00 | 1 => s.v01 | 2 => s.v02 | 3 => s.v03
  | 4 => s.v04 | 5 => s.v05 | 6 => s.v06 | 7 => s.v07
  | 8 => s.v08 | 9 => s.v09 | 10 => s.v10 | 11 => s.v11
  | 12 => s.v12 | 13 => s.v13 | 14 => s.v14 | 15 => s.v15
  | 16 => s.v16 | 17 => s.v17 | 18 => s.v18 | 19 => s.v19
  | 20 => s.v20 | 21 => s.v21 | 22 => s.v22 | 23 => s.v23
  | 24 => s.v24 | 25 => s.v25 | 26 => s.v26 | 27 => s.v27
  | 28 => s.v28 | 29 => s.v29 | 30 => s.v30 | _ => s.v31

private def invStageVec (s0 : Vec32) : Nat → Vec32
  | 0 => s0
  | 1 => stage8Vec32 s0
  | 2 => stage16Vec32 (stage8Vec32 s0)
  | 3 => stage32Vec32 (stage16Vec32 (stage8Vec32 s0))
  | 4 => stage64Vec32 (stage32Vec32 (stage16Vec32 (stage8Vec32 s0)))
  | 5 => stage128Vec32 (stage64Vec32 (stage32Vec32 (stage16Vec32 (stage8Vec32 s0))))
  | _ => barrettVec32 (stage128Vec32 (stage64Vec32 (stage32Vec32 (stage16Vec32 (stage8Vec32 s0)))))

private theorem invStageVec_6_eq (s0 : Vec32) :
    invStageVec s0 6 = invUnrolledVec32 s0 := rfl

private def invMontHi : Nat → BitVec 16
  | 1 => 64778#16 | 2 => 65177#16 | 3 => 64019#16 | 4 => 1493#16
  | 5 => 1422#16 | 6 => 287#16 | 7 => 202#16 | 8 => 65365#16
  | 9 => 622#16 | 10 => 1577#16 | 11 => 182#16 | 12 => 962#16
  | 13 => 64334#16 | 14 => 64062#16 | 15 => 1468#16 | 16 => 573#16
  | 17 => 64211#16 | 18 => 264#16 | 19 => 383#16 | 20 => 64707#16
  | 21 => 1458#16 | 22 => 63934#16 | 23 => 65406#16 | 24 => 64855#16
  | 25 => 1017#16 | 26 => 732#16 | 27 => 608#16 | 28 => 63994#16
  | 29 => 411#16 | 30 => 65331#16 | 31 => 63965#16 | _ => 0#16

private def invMontLo : Nat → BitVec 16
  | 1 => 31498#16 | 2 => 14745#16 | 3 => 787#16 | 4 => 13525#16
  | 5 => 53134#16 | 6 => 28191#16 | 7 => 48842#16 | 8 => 44629#16
  | 9 => 27758#16 | 10 => 61737#16 | 11 => 49846#16 | 12 => 10690#16
  | 13 => 1358#16 | 14 => 54334#16 | 15 => 31164#16 | 16 => 59709#16
  | 17 => 17363#16 | 18 => 39176#16 | 19 => 36479#16 | 20 => 5571#16
  | 21 => 64434#16 | 22 => 21438#16 | 23 => 39294#16 | 24 => 37463#16
  | 25 => 24313#16 | 26 => 55004#16 | 27 => 8800#16 | 28 => 18426#16
  | 29 => 8859#16 | 30 => 26675#16 | 31 => 49373#16 | _ => 0#16

private theorem invMont_table_sound (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 31) (v : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 (invMontHi k))) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 (invMontLo k))) (dup8x16 3329#16)) 1) =
    simdMontMul8h v (dup8x16 (zetaTableAt k)) := by
  match k with
  | 1 => exact invMont_k01 v | 2 => exact invMont_k02 v | 3 => exact invMont_k03 v
  | 4 => exact invMont_k04 v | 5 => exact invMont_k05 v | 6 => exact invMont_k06 v
  | 7 => exact invMont_k07 v | 8 => exact invMont_k08 v | 9 => exact invMont_k09 v
  | 10 => exact invMont_k10 v | 11 => exact invMont_k11 v | 12 => exact invMont_k12 v
  | 13 => exact invMont_k13 v | 14 => exact invMont_k14 v | 15 => exact invMont_k15 v
  | 16 => exact invMont_k16 v | 17 => exact invMont_k17 v | 18 => exact invMont_k18 v
  | 19 => exact invMont_k19 v | 20 => exact invMont_k20 v | 21 => exact invMont_k21 v
  | 22 => exact invMont_k22 v | 23 => exact invMont_k23 v | 24 => exact invMont_k24 v
  | 25 => exact invMont_k25 v | 26 => exact invMont_k26 v | 27 => exact invMont_k27 v
  | 28 => exact invMont_k28 v | 29 => exact invMont_k29 v | 30 => exact invMont_k30 v
  | 31 => exact invMont_k31 v
  | 0 => omega
  | _ + 32 => omega

private def stageVStep : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | _ => 0

private def stageKInit : Nat → Nat
  | 0 => 31 | 1 => 15 | 2 => 7 | 3 => 3 | 4 => 1 | _ => 0

private def isStagePair (st i0 i1 : Nat) : Bool :=
  let vs := stageVStep st
  Nat.blt st 5 && Nat.blt i0 32 && Nat.blt i1 32 &&
  Nat.beq i1 (i0 + vs) && Nat.blt (i0 % (2 * vs)) vs

private def stagePairK (st i0 : Nat) : Nat :=
  stageKInit st - i0 / (2 * stageVStep st)

private theorem vec32Get_stage8_add (s : Vec32) (i0 i1 : Nat) (h : isStagePair 0 i0 i1 = true) :
    simdAdd8h (vec32Get s i0) (vec32Get s i1) = vec32Get (stage8Vec32 s) i0 := by
  have hi0 : i0 < 32 := by simp [isStagePair, stageVStep] at h; omega
  have hi1 : i1 = i0 + 1 := by simp [isStagePair, stageVStep] at h; omega
  have hmod : i0 % 2 = 0 := by simp [isStagePair, stageVStep] at h; omega
  subst hi1
  match i0 with
  | 0 | 2 | 4 | 6 | 8 | 10 | 12 | 14 | 16 | 18 | 20 | 22 | 24 | 26 | 28 | 30 => rfl
  | 1 | 3 | 5 | 7 | 9 | 11 | 13 | 15 | 17 | 19 | 21 | 23 | 25 | 27 | 29 | 31 => omega
  | _ + 32 => omega

private theorem vec32Get_stageBarrett_add (s0 : Vec32) (st i0 i1 : Nat)
    (hst : 1 ≤ st ∧ st ≤ 4) (h : isStagePair st i0 i1 = true) :
    simdBarrett8h (simdAdd8h (vec32Get (invStageVec s0 st) i0) (vec32Get (invStageVec s0 st) i1)) =
      vec32Get (invStageVec s0 (st + 1)) i0 := by
  have hcore : ∀ (s : Vec32),
      (st = 1 → isStagePair 1 i0 i1 = true → simdBarrett8h (simdAdd8h (vec32Get s i0) (vec32Get s i1)) = vec32Get (stage16Vec32 s) i0) ∧
      (st = 2 → isStagePair 2 i0 i1 = true → simdBarrett8h (simdAdd8h (vec32Get s i0) (vec32Get s i1)) = vec32Get (stage32Vec32 s) i0) ∧
      (st = 3 → isStagePair 3 i0 i1 = true → simdBarrett8h (simdAdd8h (vec32Get s i0) (vec32Get s i1)) = vec32Get (stage64Vec32 s) i0) ∧
      (st = 4 → isStagePair 4 i0 i1 = true → simdBarrett8h (simdAdd8h (vec32Get s i0) (vec32Get s i1)) = vec32Get (stage128Vec32 s) i0) := by
    intro s
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ hp
      have hi0 : i0 < 32 := by simp [isStagePair, stageVStep] at hp; omega
      have hi1 : i1 = i0 + 2 := by simp [isStagePair, stageVStep] at hp; omega
      have hm : i0 % 4 < 2 := by simp [isStagePair, stageVStep] at hp; omega
      subst hi1
      match i0 with
      | 0 | 1 | 4 | 5 | 8 | 9 | 12 | 13 | 16 | 17 | 20 | 21 | 24 | 25 | 28 | 29 =>
          rw [simdAdd8h_comm]; rfl
      | 2 | 3 | 6 | 7 | 10 | 11 | 14 | 15 | 18 | 19 | 22 | 23 | 26 | 27 | 30 | 31 => omega
      | _ + 32 => omega
    · intro _ hp
      have hi0 : i0 < 32 := by simp [isStagePair, stageVStep] at hp; omega
      have hi1 : i1 = i0 + 4 := by simp [isStagePair, stageVStep] at hp; omega
      have hm : i0 % 8 < 4 := by simp [isStagePair, stageVStep] at hp; omega
      subst hi1
      match i0 with
      | 0 | 1 | 2 | 3 | 8 | 9 | 10 | 11 | 16 | 17 | 18 | 19 | 24 | 25 | 26 | 27 =>
          rw [simdAdd8h_comm]; rfl
      | 4 | 5 | 6 | 7 | 12 | 13 | 14 | 15 | 20 | 21 | 22 | 23 | 28 | 29 | 30 | 31 => omega
      | _ + 32 => omega
    · intro _ hp
      have hi0 : i0 < 32 := by simp [isStagePair, stageVStep] at hp; omega
      have hi1 : i1 = i0 + 8 := by simp [isStagePair, stageVStep] at hp; omega
      have hm : i0 % 16 < 8 := by simp [isStagePair, stageVStep] at hp; omega
      subst hi1
      match i0 with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 =>
          rw [simdAdd8h_comm]; rfl
      | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => omega
      | _ + 32 => omega
    · intro _ hp
      have hi0 : i0 < 32 := by simp [isStagePair, stageVStep] at hp; omega
      have hi1 : i1 = i0 + 16 := by simp [isStagePair, stageVStep] at hp; omega
      have hm : i0 < 16 := by simp [isStagePair, stageVStep] at hp; omega
      subst hi1
      match i0 with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 =>
          rw [simdAdd8h_comm]; rfl
      | _ + 16 => omega
  rcases hst with ⟨h1, h2⟩
  match st with
  | 1 => exact (hcore (invStageVec s0 1)).1 rfl h
  | 2 => exact (hcore (invStageVec s0 2)).2.1 rfl h
  | 3 => exact (hcore (invStageVec s0 3)).2.2.1 rfl h
  | 4 => exact (hcore (invStageVec s0 4)).2.2.2 rfl h
  | 0 => omega
  | _ + 5 => omega

private theorem vec32Get_stage_mont (s0 : Vec32) (st i0 i1 : Nat) (h : isStagePair st i0 i1 = true) :
    simdMontMul8h (simdSub8h (vec32Get (invStageVec s0 st) i1) (vec32Get (invStageVec s0 st) i0))
      (dup8x16 (zetaTableAt (stagePairK st i0))) =
      vec32Get (invStageVec s0 (st + 1)) i1 := by
  have hst : st < 5 := by simp [isStagePair] at h; omega
  have hcore : ∀ (s : Vec32),
      (st = 0 → isStagePair 0 i0 i1 = true → simdMontMul8h (simdSub8h (vec32Get s i1) (vec32Get s i0)) (dup8x16 (zetaTableAt (stagePairK 0 i0))) = vec32Get (stage8Vec32 s) i1) ∧
      (st = 1 → isStagePair 1 i0 i1 = true → simdMontMul8h (simdSub8h (vec32Get s i1) (vec32Get s i0)) (dup8x16 (zetaTableAt (stagePairK 1 i0))) = vec32Get (stage16Vec32 s) i1) ∧
      (st = 2 → isStagePair 2 i0 i1 = true → simdMontMul8h (simdSub8h (vec32Get s i1) (vec32Get s i0)) (dup8x16 (zetaTableAt (stagePairK 2 i0))) = vec32Get (stage32Vec32 s) i1) ∧
      (st = 3 → isStagePair 3 i0 i1 = true → simdMontMul8h (simdSub8h (vec32Get s i1) (vec32Get s i0)) (dup8x16 (zetaTableAt (stagePairK 3 i0))) = vec32Get (stage64Vec32 s) i1) ∧
      (st = 4 → isStagePair 4 i0 i1 = true → simdMontMul8h (simdSub8h (vec32Get s i1) (vec32Get s i0)) (dup8x16 (zetaTableAt (stagePairK 4 i0))) = vec32Get (stage128Vec32 s) i1) := by
    intro s
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro _ hp
      have hi0 : i0 < 32 := by simp [isStagePair, stageVStep] at hp; omega
      have hi1 : i1 = i0 + 1 := by simp [isStagePair, stageVStep] at hp; omega
      have hm : i0 % 2 = 0 := by simp [isStagePair, stageVStep] at hp; omega
      subst hi1
      match i0 with
      | 0 | 2 | 4 | 6 | 8 | 10 | 12 | 14 | 16 | 18 | 20 | 22 | 24 | 26 | 28 | 30 => rfl
      | 1 | 3 | 5 | 7 | 9 | 11 | 13 | 15 | 17 | 19 | 21 | 23 | 25 | 27 | 29 | 31 => omega
      | _ + 32 => omega
    · intro _ hp
      have hi0 : i0 < 32 := by simp [isStagePair, stageVStep] at hp; omega
      have hi1 : i1 = i0 + 2 := by simp [isStagePair, stageVStep] at hp; omega
      have hm : i0 % 4 < 2 := by simp [isStagePair, stageVStep] at hp; omega
      subst hi1
      match i0 with
      | 0 | 1 | 4 | 5 | 8 | 9 | 12 | 13 | 16 | 17 | 20 | 21 | 24 | 25 | 28 | 29 => rfl
      | 2 | 3 | 6 | 7 | 10 | 11 | 14 | 15 | 18 | 19 | 22 | 23 | 26 | 27 | 30 | 31 => omega
      | _ + 32 => omega
    · intro _ hp
      have hi0 : i0 < 32 := by simp [isStagePair, stageVStep] at hp; omega
      have hi1 : i1 = i0 + 4 := by simp [isStagePair, stageVStep] at hp; omega
      have hm : i0 % 8 < 4 := by simp [isStagePair, stageVStep] at hp; omega
      subst hi1
      match i0 with
      | 0 | 1 | 2 | 3 | 8 | 9 | 10 | 11 | 16 | 17 | 18 | 19 | 24 | 25 | 26 | 27 => rfl
      | 4 | 5 | 6 | 7 | 12 | 13 | 14 | 15 | 20 | 21 | 22 | 23 | 28 | 29 | 30 | 31 => omega
      | _ + 32 => omega
    · intro _ hp
      have hi0 : i0 < 32 := by simp [isStagePair, stageVStep] at hp; omega
      have hi1 : i1 = i0 + 8 := by simp [isStagePair, stageVStep] at hp; omega
      have hm : i0 % 16 < 8 := by simp [isStagePair, stageVStep] at hp; omega
      subst hi1
      match i0 with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 => rfl
      | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => omega
      | _ + 32 => omega
    · intro _ hp
      have hi0 : i0 < 32 := by simp [isStagePair, stageVStep] at hp; omega
      have hi1 : i1 = i0 + 16 := by simp [isStagePair, stageVStep] at hp; omega
      have hm : i0 < 16 := by simp [isStagePair, stageVStep] at hp; omega
      subst hi1
      match i0 with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
      | _ + 16 => omega
  match st with
  | 0 => exact (hcore (invStageVec s0 0)).1 rfl h
  | 1 => exact (hcore (invStageVec s0 1)).2.1 rfl h
  | 2 => exact (hcore (invStageVec s0 2)).2.2.1 rfl h
  | 3 => exact (hcore (invStageVec s0 3)).2.2.2.1 rfl h
  | 4 => exact (hcore (invStageVec s0 4)).2.2.2.2 rfl h
  | _ + 5 => omega

private theorem vec32Get_barrett (s : Vec32) (i : Nat) (hi : i < 32) :
    simdBarrett8h (vec32Get s i) = vec32Get (barrettVec32 s) i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => rfl
  | _ + 32 => omega

private inductive InvExpr where
  | slot (st idx : Nat)
  | dup16 (c : BitVec 16)
  | add (a b : InvExpr)
  | sub (a b : InvExpr)
  | mul (a b : InvExpr)
  | sqdmulh (a b : InvExpr)
  | mla (d a b : InvExpr)
  | sshr1 (a : InvExpr)
  | sshr11 (a : InvExpr)
  | other (v : BitVec 128)

private def InvExpr.beq : InvExpr → InvExpr → Bool
  | .slot s1 i1, .slot s2 i2 => Nat.beq s1 s2 && Nat.beq i1 i2
  | .dup16 c1, .dup16 c2 => c1 == c2
  | .add a1 b1, .add a2 b2 => a1.beq a2 && b1.beq b2
  | .sub a1 b1, .sub a2 b2 => a1.beq a2 && b1.beq b2
  | .mul a1 b1, .mul a2 b2 => a1.beq a2 && b1.beq b2
  | .sqdmulh a1 b1, .sqdmulh a2 b2 => a1.beq a2 && b1.beq b2
  | .mla d1 a1 b1, .mla d2 a2 b2 => d1.beq d2 && a1.beq a2 && b1.beq b2
  | .sshr1 a1, .sshr1 a2 => a1.beq a2
  | .sshr11 a1, .sshr11 a2 => a1.beq a2
  | _, _ => false

private theorem InvExpr.beq_sound : ∀ {e1 e2 : InvExpr}, e1.beq e2 = true → e1 = e2
  | .slot _ _, .slot _ _, h => by simp [InvExpr.beq] at h; rcases h with ⟨rfl, rfl⟩; rfl
  | .dup16 _, .dup16 _, h => by simp [InvExpr.beq] at h; subst h; rfl
  | .add _ _, .add _ _, h => by
      simp [InvExpr.beq] at h; rw [InvExpr.beq_sound h.1, InvExpr.beq_sound h.2]
  | .sub _ _, .sub _ _, h => by
      simp [InvExpr.beq] at h; rw [InvExpr.beq_sound h.1, InvExpr.beq_sound h.2]
  | .mul _ _, .mul _ _, h => by
      simp [InvExpr.beq] at h; rw [InvExpr.beq_sound h.1, InvExpr.beq_sound h.2]
  | .sqdmulh _ _, .sqdmulh _ _, h => by
      simp [InvExpr.beq] at h; rw [InvExpr.beq_sound h.1, InvExpr.beq_sound h.2]
  | .mla _ _ _, .mla _ _ _, h => by
      simp [InvExpr.beq] at h
      rw [InvExpr.beq_sound h.1.1, InvExpr.beq_sound h.1.2, InvExpr.beq_sound h.2]
  | .sshr1 _, .sshr1 _, h => by
      simp [InvExpr.beq] at h; rw [InvExpr.beq_sound h]
  | .sshr11 _, .sshr11 _, h => by
      simp [InvExpr.beq] at h; rw [InvExpr.beq_sound h]
  | .slot _ _, .dup16 _, h | .slot _ _, .add _ _, h | .slot _ _, .sub _ _, h
  | .slot _ _, .mul _ _, h | .slot _ _, .sqdmulh _ _, h | .slot _ _, .mla _ _ _, h
  | .slot _ _, .sshr1 _, h | .slot _ _, .sshr11 _, h | .slot _ _, .other _, h
  | .dup16 _, .slot _ _, h | .dup16 _, .add _ _, h | .dup16 _, .sub _ _, h
  | .dup16 _, .mul _ _, h | .dup16 _, .sqdmulh _ _, h | .dup16 _, .mla _ _ _, h
  | .dup16 _, .sshr1 _, h | .dup16 _, .sshr11 _, h | .dup16 _, .other _, h
  | .add _ _, .slot _ _, h | .add _ _, .dup16 _, h | .add _ _, .sub _ _, h
  | .add _ _, .mul _ _, h | .add _ _, .sqdmulh _ _, h | .add _ _, .mla _ _ _, h
  | .add _ _, .sshr1 _, h | .add _ _, .sshr11 _, h | .add _ _, .other _, h
  | .sub _ _, .slot _ _, h | .sub _ _, .dup16 _, h | .sub _ _, .add _ _, h
  | .sub _ _, .mul _ _, h | .sub _ _, .sqdmulh _ _, h | .sub _ _, .mla _ _ _, h
  | .sub _ _, .sshr1 _, h | .sub _ _, .sshr11 _, h | .sub _ _, .other _, h
  | .mul _ _, .slot _ _, h | .mul _ _, .dup16 _, h | .mul _ _, .add _ _, h
  | .mul _ _, .sub _ _, h | .mul _ _, .sqdmulh _ _, h | .mul _ _, .mla _ _ _, h
  | .mul _ _, .sshr1 _, h | .mul _ _, .sshr11 _, h | .mul _ _, .other _, h
  | .sqdmulh _ _, .slot _ _, h | .sqdmulh _ _, .dup16 _, h | .sqdmulh _ _, .add _ _, h
  | .sqdmulh _ _, .sub _ _, h | .sqdmulh _ _, .mul _ _, h | .sqdmulh _ _, .mla _ _ _, h
  | .sqdmulh _ _, .sshr1 _, h | .sqdmulh _ _, .sshr11 _, h | .sqdmulh _ _, .other _, h
  | .mla _ _ _, .slot _ _, h | .mla _ _ _, .dup16 _, h | .mla _ _ _, .add _ _, h
  | .mla _ _ _, .sub _ _, h | .mla _ _ _, .mul _ _, h | .mla _ _ _, .sqdmulh _ _, h
  | .mla _ _ _, .sshr1 _, h | .mla _ _ _, .sshr11 _, h | .mla _ _ _, .other _, h
  | .sshr1 _, .slot _ _, h | .sshr1 _, .dup16 _, h | .sshr1 _, .add _ _, h
  | .sshr1 _, .sub _ _, h | .sshr1 _, .mul _ _, h | .sshr1 _, .sqdmulh _ _, h
  | .sshr1 _, .mla _ _ _, h | .sshr1 _, .sshr11 _, h | .sshr1 _, .other _, h
  | .sshr11 _, .slot _ _, h | .sshr11 _, .dup16 _, h | .sshr11 _, .add _ _, h
  | .sshr11 _, .sub _ _, h | .sshr11 _, .mul _ _, h | .sshr11 _, .sqdmulh _ _, h
  | .sshr11 _, .mla _ _ _, h | .sshr11 _, .sshr1 _, h | .sshr11 _, .other _, h
  | .other _, _, h => by simp [InvExpr.beq] at h

private def InvExpr.eval (s0 : Vec32) : InvExpr → BitVec 128
  | .slot st i => vec32Get (invStageVec s0 st) i
  | .dup16 c => dup8x16 c
  | .add a b => simdAdd8h (a.eval s0) (b.eval s0)
  | .sub a b => simdSub8h (a.eval s0) (b.eval s0)
  | .mul a b => simdMul8h (a.eval s0) (b.eval s0)
  | .sqdmulh a b => simdSqdmulh8h (a.eval s0) (b.eval s0)
  | .mla d a b => simdMla8h (d.eval s0) (a.eval s0) (b.eval s0)
  | .sshr1 a => simdSshr8h (a.eval s0) 1
  | .sshr11 a => simdSshr8h (a.eval s0) 11
  | .other v => v

private def foldAdd (a b : InvExpr) : InvExpr :=
  match a, b with
  | .slot 0 i0, .slot 0 i1 =>
      if isStagePair 0 i0 i1 then .slot 1 i0
      else if isStagePair 0 i1 i0 then .slot 1 i1
      else .add a b
  | _, _ => .add a b

private theorem foldAdd_eval (s0 : Vec32) (a b : InvExpr) :
    (foldAdd a b).eval s0 = simdAdd8h (a.eval s0) (b.eval s0) := by
  cases a with
  | slot st1 i1 =>
      cases st1 with
      | zero =>
          cases b with
          | slot st2 i2 =>
              cases st2 with
              | zero =>
                  simp only [foldAdd]
                  by_cases h1 : isStagePair 0 i1 i2 = true
                  · simp only [h1, ↓reduceIte, InvExpr.eval, invStageVec]
                    exact (vec32Get_stage8_add s0 i1 i2 h1).symm
                  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                    by_cases h2 : isStagePair 0 i2 i1 = true
                    · simp only [h2, ↓reduceIte, InvExpr.eval, invStageVec]
                      rw [simdAdd8h_comm]; exact (vec32Get_stage8_add s0 i2 i1 h2).symm
                    · simp only [h2, Bool.false_eq_true, ↓reduceIte]; rfl
              | succ _ => rfl
          | _ => rfl
      | succ _ => rfl
  | _ => rfl

private def matchSqdmulhDup : InvExpr → Option (InvExpr × BitVec 16)
  | .sqdmulh v (.dup16 c) => some (v, c)
  | .sqdmulh (.dup16 c) v => some (v, c)
  | _ => none

private def matchMulDup : InvExpr → Option (InvExpr × BitVec 16)
  | .mul v (.dup16 c) => some (v, c)
  | .mul (.dup16 c) v => some (v, c)
  | _ => none

private theorem simdMul8h_comm (a b : BitVec 128) : simdMul8h a b = simdMul8h b a := by
  rw [← pack8x16_lane16 (simdMul8h a b), ← pack8x16_lane16 (simdMul8h b a)]
  exact congrArg HookDischarge.CryptoMlKem.Poly.Lane16.pack8x16 (funext fun i => by
    simp only [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.lane16_simdMul8h,
      BitVec.mul_comm])

private theorem simdSqdmulh8h_comm (a b : BitVec 128) : simdSqdmulh8h a b = simdSqdmulh8h b a := by
  rw [← pack8x16_lane16 (simdSqdmulh8h a b), ← pack8x16_lane16 (simdSqdmulh8h b a)]
  exact congrArg HookDischarge.CryptoMlKem.Poly.Lane16.pack8x16 (funext fun i => by
    simp only [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.lane16_simdSqdmulh8h,
      CryptoGames.MLKEM.sqdmulh16, Bool.and_comm, BitVec.mul_comm])

private theorem simdMla8h_swap (d a b : BitVec 128) : simdMla8h d a b = simdMla8h d b a := by
  rw [← pack8x16_lane16 (simdMla8h d a b), ← pack8x16_lane16 (simdMla8h d b a)]
  exact congrArg HookDischarge.CryptoMlKem.Poly.Lane16.pack8x16 (funext fun i => by
    simp only [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.lane16_simdMla8h,
      BitVec.mul_comm])

private theorem matchSqdmulhDup_eval (s0 : Vec32) {e v : InvExpr} {c : BitVec 16}
    (h : matchSqdmulhDup e = some (v, c)) :
    e.eval s0 = simdSqdmulh8h (v.eval s0) (dup8x16 c) := by
  cases e <;> simp [matchSqdmulhDup] at h
  rename_i a b
  cases b with
  | dup16 c' =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
  | _ =>
      cases a with
      | dup16 c' =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; exact simdSqdmulh8h_comm _ _
      | _ => simp at h

private theorem matchMulDup_eval (s0 : Vec32) {e v : InvExpr} {c : BitVec 16}
    (h : matchMulDup e = some (v, c)) :
    e.eval s0 = simdMul8h (v.eval s0) (dup8x16 c) := by
  cases e <;> simp [matchMulDup] at h
  rename_i a b
  cases b with
  | dup16 c' =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
  | _ =>
      cases a with
      | dup16 c' =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; exact simdMul8h_comm _ _
      | _ => simp at h

private def foldSub (a b : InvExpr) : InvExpr :=
  match a, b with
  | .sshr1 a0, .sshr1 b0 =>
      match matchSqdmulhDup a0, matchSqdmulhDup b0 with
      | some (.sub (.slot st i1) (.slot st' i0), chi), some (m0, c3329) =>
          match matchMulDup m0 with
          | some (.sub (.slot st2 i1') (.slot st2' i0'), clo) =>
              let k := stagePairK st i0
              if Nat.beq st st' && Nat.beq st st2 && Nat.beq st st2' &&
                 Nat.beq i0 i0' && Nat.beq i1 i1' &&
                 isStagePair st i0 i1 && Nat.ble 1 k && Nat.ble k 31 &&
                 (c3329 == 3329#16) && (chi == invMontHi k) && (clo == invMontLo k) then
                .slot (st + 1) i1
              else .sub a b
          | _ => .sub a b
      | _, _ => .sub a b
  | _, _ => .sub a b

private theorem foldSub_eval (s0 : Vec32) (a b : InvExpr) :
    (foldSub a b).eval s0 = simdSub8h (a.eval s0) (b.eval s0) := by
  cases a with
  | sshr1 a0 =>
      cases b with
      | sshr1 b0 =>
          unfold foldSub
          cases ha0 : matchSqdmulhDup a0 with
          | none => simp only [ha0]; rfl
          | some p1 =>
              rcases p1 with ⟨v1, chi⟩
              cases hb0 : matchSqdmulhDup b0 with
              | none => simp only [ha0, hb0]; rfl
              | some p2 =>
                  rcases p2 with ⟨m0, c3329⟩
                  cases v1 with
                  | sub x1 x0 =>
                      cases x1 with
                      | slot st i1 =>
                          cases x0 with
                          | slot st' i0 =>
                              cases hm0 : matchMulDup m0 with
                              | none => simp only [ha0, hb0, hm0]; rfl
                              | some p3 =>
                                  rcases p3 with ⟨v2, clo⟩
                                  cases v2 with
                                  | sub y1 y0 =>
                                      cases y1 with
                                      | slot st2 i1' =>
                                          cases y0 with
                                          | slot st2' i0' =>
                                              simp only [ha0, hb0, hm0]
                                              split
                                              · rename_i hC
                                                simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, beq_iff_eq] at hC
                                                rcases hC with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hP⟩, hk1⟩, hk2⟩, rfl⟩, rfl⟩, rfl⟩
                                                have haE := matchSqdmulhDup_eval s0 ha0
                                                have hbE := matchSqdmulhDup_eval s0 hb0
                                                have hmE := matchMulDup_eval s0 hm0
                                                simp only [InvExpr.eval, haE, hbE, hmE]
                                                rw [invMont_table_sound (stagePairK st i0) hk1 hk2]
                                                exact (vec32Get_stage_mont s0 st i0 i1 hP).symm
                                              · rfl
                                          | _ => simp only [ha0, hb0, hm0]; rfl
                                      | _ => simp only [ha0, hb0, hm0]; rfl
                                  | _ => simp only [ha0, hb0, hm0]; rfl
                          | _ => simp only [ha0, hb0]; rfl
                      | _ => simp only [ha0, hb0]; rfl
                  | _ => simp only [ha0, hb0]; rfl
      | _ => rfl
  | _ => rfl

private def matchAdd1024 : InvExpr → Option InvExpr
  | .add x (.dup16 c) => if c == 1024#16 then some x else none
  | .add (.dup16 c) x => if c == 1024#16 then some x else none
  | _ => none

private theorem matchAdd1024_eval (s0 : Vec32) {e x : InvExpr}
    (h : matchAdd1024 e = some x) :
    e.eval s0 = simdAdd8h (x.eval s0) (dup8x16 1024#16) := by
  cases e with
  | add a b =>
      cases b with
      | dup16 c =>
          simp only [matchAdd1024] at h
          split at h
          · rename_i hc; simp only [beq_iff_eq] at hc; subst hc
            cases h; rfl
          · cases h
      | _ =>
          cases a with
          | dup16 c =>
              simp only [matchAdd1024] at h
              split at h
              · rename_i hc; simp only [beq_iff_eq] at hc; subst hc
                cases h; exact simdAdd8h_comm _ _
              · cases h
          | _ => simp [matchAdd1024] at h
  | _ => simp [matchAdd1024] at h

private def matchBarrettSshr (d : InvExpr) : InvExpr → Bool
  | .sshr11 inner =>
      match matchAdd1024 inner with
      | some x =>
          match matchSqdmulhDup x with
          | some (v, c20159) => (c20159 == 20159#16) && v.beq d
          | none => false
      | none => false
  | _ => false

private theorem matchBarrettSshr_eval (s0 : Vec32) {d e : InvExpr}
    (h : matchBarrettSshr d e = true) :
    e.eval s0 = simdSshr8h (simdAdd8h (simdSqdmulh8h (d.eval s0) (dup8x16 20159#16)) (dup8x16 1024#16)) 11 := by
  cases e with
  | sshr11 inner =>
      simp only [matchBarrettSshr] at h
      cases hA : matchAdd1024 inner with
      | none => rw [hA] at h; cases h
      | some x =>
          rw [hA] at h; dsimp only at h
          cases hS : matchSqdmulhDup x with
          | none => rw [hS] at h; cases h
          | some p =>
              rw [hS] at h; rcases p with ⟨v, c20159⟩
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              rcases h with ⟨rfl, hvd⟩
              have hveq := InvExpr.beq_sound hvd; subst hveq
              simp only [InvExpr.eval, matchAdd1024_eval s0 hA, matchSqdmulhDup_eval s0 hS]
  | _ => simp [matchBarrettSshr] at h

private def foldBarrettTarget (d : InvExpr) : InvExpr → InvExpr
  | orig =>
      match d with
      | .add (.slot st i0) (.slot st' i1) =>
          if Nat.beq st st' && Nat.ble 1 st && Nat.ble st 4 then
            if isStagePair st i0 i1 then .slot (st + 1) i0
            else if isStagePair st i1 i0 then .slot (st + 1) i1
            else orig
          else orig
      | .slot 5 i => if Nat.blt i 32 then .slot 6 i else orig
      | _ => orig

private def isBarrettPair (d a b : InvExpr) : Bool :=
  match b with
  | .dup16 c => (c == 62207#16) && matchBarrettSshr d a
  | _ =>
      match a with
      | .dup16 c => (c == 62207#16) && matchBarrettSshr d b
      | _ => false

private theorem isBarrettPair_eval (s0 : Vec32) {d a b : InvExpr} (h : isBarrettPair d a b = true) :
    simdMla8h (d.eval s0) (a.eval s0) (b.eval s0) = simdBarrett8h (d.eval s0) := by
  have hcase : (b = .dup16 62207#16 ∧ matchBarrettSshr d a = true) ∨
      (a = .dup16 62207#16 ∧ matchBarrettSshr d b = true) := by
    unfold isBarrettPair at h
    cases b <;> dsimp only at h
    case dup16 c =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact Or.inl ⟨by rw [h.1], h.2⟩
    all_goals
      cases a <;> dsimp only at h <;> try cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact Or.inr ⟨by rw [h.1], h.2⟩
  rcases hcase with ⟨rfl, hS⟩ | ⟨rfl, hS⟩
  · rw [matchBarrettSshr_eval s0 hS]
    exact simdBarrett8h_eq_mla (d.eval s0)
  · rw [matchBarrettSshr_eval s0 hS, simdMla8h_swap]
    exact simdBarrett8h_eq_mla (d.eval s0)

private def foldMla (d a b : InvExpr) : InvExpr :=
  if isBarrettPair d a b then foldBarrettTarget d (.mla d a b) else .mla d a b

private theorem foldBarrettTarget_eval (s0 : Vec32) (d orig : InvExpr)
    (horig : orig.eval s0 = simdBarrett8h (d.eval s0)) :
    (foldBarrettTarget d orig).eval s0 = orig.eval s0 := by
  unfold foldBarrettTarget
  cases d with
  | add x y =>
      cases x <;> cases y <;> try rfl
      rename_i st i0 st' i1
      by_cases hst : (Nat.beq st st' && Nat.ble 1 st && Nat.ble st 4) = true
      · simp only [hst, ↓reduceIte]
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hst
        rcases hst with ⟨⟨rfl, h1⟩, h2⟩
        by_cases hp1 : isStagePair st i0 i1 = true
        · simp only [hp1, ↓reduceIte, InvExpr.eval]
          rw [horig]; exact (vec32Get_stageBarrett_add s0 st i0 i1 ⟨h1, h2⟩ hp1).symm
        · simp only [hp1, Bool.false_eq_true, ↓reduceIte]
          by_cases hp2 : isStagePair st i1 i0 = true
          · simp only [hp2, ↓reduceIte, InvExpr.eval]
            rw [horig]; simp only [InvExpr.eval]; rw [simdAdd8h_comm]
            exact (vec32Get_stageBarrett_add s0 st i1 i0 ⟨h1, h2⟩ hp2).symm
          · simp only [hp2, Bool.false_eq_true, ↓reduceIte]
      · simp only [hst, Bool.false_eq_true, ↓reduceIte]
  | slot st i =>
      cases st with
      | succ n =>
          cases n with
          | succ n =>
              cases n with
              | succ n =>
                  cases n with
                  | succ n =>
                      cases n with
                      | succ n =>
                          cases n with
                          | zero =>
                              by_cases hi : Nat.blt i 32 = true
                              · simp only [hi, ↓reduceIte, InvExpr.eval]
                                rw [horig]; simp only [InvExpr.eval, invStageVec]
                                exact (vec32Get_barrett _ i (Nat.blt_eq.mp hi)).symm
                              · simp only [hi, Bool.false_eq_true, ↓reduceIte]
                          | succ _ => rfl
                      | zero => rfl
                  | zero => rfl
              | zero => rfl
          | zero => rfl
      | zero => rfl
  | _ => rfl

private theorem foldMla_eval (s0 : Vec32) (d a b : InvExpr) :
    (foldMla d a b).eval s0 = simdMla8h (d.eval s0) (a.eval s0) (b.eval s0) := by
  unfold foldMla
  split
  · rename_i hB
    exact foldBarrettTarget_eval s0 d (.mla d a b) (isBarrettPair_eval s0 hB)
  · rfl

private def matchDup16Const (c : BitVec 128) : InvExpr :=
  if c == 5316993114016037027336470557871834112#128 then .dup16 1024#16
  else if c == 323002139300386343124531078118684750591#128 then .dup16 62207#16
  else if c == 339223122199005581086834919937817182003#128 then .dup16 65331#16
  else if c == 339612550405598552548798040340005060478#128 then .dup16 65406#16
  else if c == 945012447998944081030505509309251766#128 then .dup16 182#16
  else if c == 339399662985994394816258201186809020245#128 then .dup16 65365#16
  else if c == 1048859969757069804220670949892686026#128 then .dup16 202#16
  else .other c

private theorem matchDup16Const_eval (s0 : Vec32) (c : BitVec 128) :
    (matchDup16Const c).eval s0 = c := by
  unfold matchDup16Const
  repeat (
    split
    · rename_i h; simp only [beq_iff_eq] at h; subst h
      simp only [InvExpr.eval]; decide)
  rfl

private inductive InvVal where
  | c32 (c : BitVec 32)
  | c64 (c : BitVec 64)
  | s64 (idx : Nat)
  | s128 (idx : Nat)
  | uPtr (off : Nat)
  | spPtr (off : Nat)
  | vec (e : InvExpr)

private def InvVal.beq : InvVal → InvVal → Bool
  | .c32 a, .c32 b => a == b
  | .c64 a, .c64 b => a == b
  | .s64 i, .s64 j => Nat.beq i j
  | .s128 i, .s128 j => Nat.beq i j
  | .uPtr a, .uPtr b => Nat.beq a b
  | .spPtr a, .spPtr b => Nat.beq a b
  | .vec a, .vec b => a.beq b
  | _, _ => false

private theorem InvVal.beq_sound {v1 v2 : InvVal} (h : v1.beq v2 = true) : v1 = v2 := by
  cases v1 <;> cases v2 <;> simp only [InvVal.beq] at h <;> try cases h
  · simp only [beq_iff_eq] at h; rw [h]
  · simp only [beq_iff_eq] at h; rw [h]
  · rw [Nat.beq_eq.mp h]
  · rw [Nat.beq_eq.mp h]
  · rw [Nat.beq_eq.mp h]
  · rw [Nat.beq_eq.mp h]
  · rw [InvExpr.beq_sound h]

private def listInvValBeq : List InvVal → List InvVal → Bool
  | [], [] => true
  | x :: xs, y :: ys => x.beq y && listInvValBeq xs ys
  | _, _ => false

private theorem listInvValBeq_sound : ∀ {xs ys : List InvVal}, listInvValBeq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [listInvValBeq, Bool.and_eq_true] at h
      rw [InvVal.beq_sound h.1, listInvValBeq_sound h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

private def InvVal.eval (s64Env : Nat → BitVec 64) (s128Env : Nat → BitVec 128)
    (uBase spBase : BitVec 64) (s0 : Vec32) : InvVal → Val
  | .c32 c => .int .w32 c
  | .c64 c => .int .w64 c
  | .s64 i => .int .w64 (s64Env i)
  | .s128 i => .v128 (s128Env i)
  | .uPtr off => .int .w64 (uBase + BitVec.ofNat 64 off)
  | .spPtr off => .int .w64 (spBase + BitVec.ofNat 64 off)
  | .vec e => .v128 (e.eval s0)

private def invEnvGet (env : List InvVal) (v : VarId) : InvVal :=
  env.getD v (.c64 0#64)

private theorem invEnvGet_eval (s64Env : Nat → BitVec 64) (s128Env : Nat → BitVec 128)
    (uBase spBase : BitVec 64) (s0 : Vec32) (env : List InvVal) (v : VarId) :
    envGet (env.map (InvVal.eval s64Env s128Env uBase spBase s0)) v =
      (invEnvGet env v).eval s64Env s128Env uBase spBase s0 := by
  simp only [envGet, invEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases env[v]? <;> rfl

private theorem invEnvGetList_eval (s64Env : Nat → BitVec 64) (s128Env : Nat → BitVec 128)
    (uBase spBase : BitVec 64) (s0 : Vec32) (env : List InvVal) (vs : List VarId) :
    envGetList (env.map (InvVal.eval s64Env s128Env uBase spBase s0)) vs =
      (vs.map (invEnvGet env)).map (InvVal.eval s64Env s128Env uBase spBase s0) := by
  simp only [envGetList, List.map_map]
  apply List.map_congr_left
  intro v _; exact invEnvGet_eval s64Env s128Env uBase spBase s0 env v

private def uLookup (uMap : List (Nat × InvExpr)) (off : Nat) : InvExpr :=
  match lookupNat uMap off with
  | some e => e
  | none => .slot 0 (off / 16)

private def invMapSet (m : List (Nat × InvExpr)) (off : Nat) (e : InvExpr) : List (Nat × InvExpr) :=
  (off, e) :: m.filter (fun p => !Nat.beq p.1 off)

private theorem lookupNat_invMapSet_self (m : List (Nat × InvExpr)) (off : Nat) (e : InvExpr) :
    lookupNat (invMapSet m off e) off = some e := by
  simp [invMapSet, lookupNat]

private theorem nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.beq_eq.mp hb) h

private theorem lookupNat_invMapSet_ne (m : List (Nat × InvExpr)) {off off' : Nat} (e : InvExpr)
    (hne : off' ≠ off) :
    lookupNat (invMapSet m off e) off' = lookupNat m off' := by
  simp only [invMapSet, lookupNat]
  have h1 : Nat.beq off off' = false := nat_beq_false_of_ne (Ne.symm hne)
  rw [h1]
  induction m with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨k, v⟩
      by_cases hk : k = off
      · subst hk
        simp only [List.filter, Nat.beq_refl, Bool.not_true, lookupNat, h1]
        exact ih
      · have hkb : Nat.beq k off = false := nat_beq_false_of_ne hk
        simp only [List.filter, hkb, Bool.not_false, lookupNat]
        cases Nat.beq k off'
        · exact ih
        · rfl

private def isZero64 : InvVal → Bool
  | .c64 c => c == 0#64
  | _ => false

private def isVal64 : InvVal → Bool
  | .c64 _ | .s64 _ | .uPtr _ | .spPtr _ => true
  | _ => false

private theorem isZero64_eval (s64Env : Nat → BitVec 64) (s128Env : Nat → BitVec 128)
    (uBase spBase : BitVec 64) (s0 : Vec32) {v : InvVal} (h : isZero64 v = true) :
    v.eval s64Env s128Env uBase spBase s0 = .int .w64 0#64 := by
  cases v <;> simp [isZero64] at h
  subst h; rfl

private theorem isVal64_eval (s64Env : Nat → BitVec 64) (s128Env : Nat → BitVec 128)
    (uBase spBase : BitVec 64) (s0 : Vec32) {v : InvVal} (h : isVal64 v = true) :
    ∃ w : BitVec 64, v.eval s64Env s128Env uBase spBase s0 = .int .w64 w := by
  cases v <;> simp [isVal64] at h
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

private def stepInvPure (p : CorePureOp) (args : List InvVal) : Option InvVal :=
  match p, args with
  | .allocaAddr 0 (.ofNat n), [] =>
      if Nat.ble 2160 n && Nat.ble n 2560 then some (.spPtr (n - 2160)) else none
  | .const .w32 c, [] => some (.c32 c)
  | .const .w64 c, [] => some (.c64 c)
  | .const128 c, [] => some (.vec (matchDup16Const c))
  | .zext .w32 .w64, [.c32 c] => some (.c64 (c.zeroExtend 64))
  | .bin .or .w64, [x, y] =>
      if isZero64 x && isVal64 y then some y
      else if isZero64 y && isVal64 x then some x
      else none
  | .bin .add .w64, [.uPtr off, .c64 k] | .bin .add .w64, [.c64 k, .uPtr off] =>
      if Nat.blt k.toNat 512 then some (.uPtr (off + k.toNat)) else none
  | _, _ => none

private def InvVal.asVec? : InvVal → Option InvExpr
  | .vec e => some e
  | _ => none

private theorem InvVal.asVec?_some {v : InvVal} {e : InvExpr} (h : v.asVec? = some e) : v = .vec e := by
  cases v <;> cases h; rfl

private def invRaw1 (f : InvExpr → InvExpr) : List InvVal → Option InvVal
  | [a] => a.asVec?.map fun x => .vec (f x)
  | _ => none

private def invRaw2 (f : InvExpr → InvExpr → InvExpr) : List InvVal → Option InvVal
  | [a, b] => a.asVec?.bind fun x => b.asVec?.map fun y => .vec (f x y)
  | _ => none

private def invRaw3 (f : InvExpr → InvExpr → InvExpr → InvExpr) : List InvVal → Option InvVal
  | [d, a, b] => d.asVec?.bind fun x => a.asVec?.bind fun y => b.asVec?.map fun z => .vec (f x y z)
  | _ => none

private def invRawDup16 : List InvVal → Option InvVal
  | [.c64 c] => some (.vec (.dup16 (c.truncate 16)))
  | _ => none

private def invRawOrr : List InvVal → Option InvVal
  | [.vec a, .vec b] => if a.beq b then some (.vec a) else none
  | [.s128 i, .s128 j] => if Nat.beq i j then some (.s128 i) else none
  | _ => none

private theorem invRaw1_some {f : InvExpr → InvExpr} {args : List InvVal} {v : InvVal}
    (h : invRaw1 f args = some v) : ∃ x, args = [.vec x] ∧ v = .vec (f x) := by
  match args with
  | [a] =>
      simp only [invRaw1, Option.map_eq_some_iff] at h
      rcases h with ⟨x, hx, rfl⟩
      exact ⟨x, by rw [InvVal.asVec?_some hx], rfl⟩
  | [] | _ :: _ :: _ => cases h

private theorem invRaw2_some {f : InvExpr → InvExpr → InvExpr} {args : List InvVal} {v : InvVal}
    (h : invRaw2 f args = some v) : ∃ x y, args = [.vec x, .vec y] ∧ v = .vec (f x y) := by
  match args with
  | [a, b] =>
      simp only [invRaw2, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      rcases h with ⟨x, hx, y, hy, rfl⟩
      exact ⟨x, y, by rw [InvVal.asVec?_some hx, InvVal.asVec?_some hy], rfl⟩
  | [] | [_] | _ :: _ :: _ :: _ => cases h

private theorem invRaw3_some {f : InvExpr → InvExpr → InvExpr → InvExpr} {args : List InvVal} {v : InvVal}
    (h : invRaw3 f args = some v) : ∃ x y z, args = [.vec x, .vec y, .vec z] ∧ v = .vec (f x y z) := by
  match args with
  | [d, a, b] =>
      simp only [invRaw3, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      rcases h with ⟨x, hx, y, hy, z, hz, rfl⟩
      exact ⟨x, y, z, by rw [InvVal.asVec?_some hx, InvVal.asVec?_some hy, InvVal.asVec?_some hz], rfl⟩
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => cases h

private def stepInvRaw (id : RawId) (args : List InvVal) : Option InvVal :=
  match id with
  | 5153 => invRawDup16 args
  | 816 => invRaw2 foldAdd args
  | 944 => invRaw2 foldSub args
  | 819 => invRaw2 .mul args
  | 822 => invRaw2 .sqdmulh args
  | 818 => invRaw3 foldMla args
  | 835 => invRawOrr args
  | 25568 => invRaw1 .sshr1 args
  | 25248 => invRaw1 .sshr11 args
  | _ => none

private def stepInvOp (op : Op) (env : List InvVal)
    (uMap spMap : List (Nat × InvExpr)) :
    Option (List InvVal × List (Nat × InvExpr) × List (Nat × InvExpr)) :=
  match op with
  | .pure p argVars =>
      (stepInvPure p (argVars.map (invEnvGet env))).map fun v => (v :: env, uMap, spMap)
  | .isaRaw id argVars =>
      (stepInvRaw id (argVars.map (invEnvGet env))).map fun v => (v :: env, uMap, spMap)
  | .load .w128 addrVar =>
      match invEnvGet env addrVar with
      | .uPtr off =>
          if Nat.beq (off % 16) 0 && Nat.ble (off + 16) 512 then
            some (.vec (uLookup uMap off) :: env, uMap, spMap)
          else none
      | .spPtr off =>
          if Nat.beq (off % 16) 0 && Nat.ble (off + 16) 400 then
            (lookupNat spMap off).map fun e => (.vec e :: env, uMap, spMap)
          else none
      | _ => none
  | .store .w128 addrVar valVar =>
      match invEnvGet env addrVar, invEnvGet env valVar with
      | .uPtr off, .vec e =>
          if Nat.beq (off % 16) 0 && Nat.ble (off + 16) 512 then
            some (env, invMapSet uMap off e, spMap)
          else none
      | .spPtr off, .vec e =>
          if Nat.beq (off % 16) 0 && Nat.ble (off + 16) 400 then
            some (env, uMap, invMapSet spMap off e)
          else none
      | _, _ => none
  | _ => none

private def strictInvHead {β : Type} (env : List InvVal) (k : List InvVal → β) : β :=
  match env with
  | [] => k []
  | .c32 c :: r => k (.c32 c :: r)
  | .c64 c :: r => k (.c64 c :: r)
  | .s64 x :: r => k (.s64 x :: r)
  | .s128 x :: r => k (.s128 x :: r)
  | .uPtr o :: r => k (.uPtr o :: r)
  | .spPtr o :: r => k (.spPtr o :: r)
  | .vec e :: r => k (.vec e :: r)

private def strictInvMap {β : Type} : List (Nat × InvExpr) → (List (Nat × InvExpr) → β) → β
  | [], k => k []
  | (o, e) :: r, k => strictInvMap r fun r' => k ((o, e) :: r')

private theorem strictInvHead_eq {β : Type} (env : List InvVal) (k : List InvVal → β) :
    strictInvHead env k = k env := by
  cases env with | nil => rfl | cons v _ => cases v <;> rfl

private theorem strictInvMap_eq {β : Type} (m : List (Nat × InvExpr))
    (k : List (Nat × InvExpr) → β) : strictInvMap m k = k m := by
  induction m generalizing k with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨o, e⟩; simp [strictInvMap, ih]

private def stepInvOps : List Op → List InvVal → List (Nat × InvExpr) → List (Nat × InvExpr) →
    Option (List InvVal × List (Nat × InvExpr) × List (Nat × InvExpr))
  | [], env, uMap, spMap => some (env, uMap, spMap)
  | op :: rest, env, uMap, spMap =>
      match stepInvOp op env uMap spMap with
      | none => none
      | some (env', uMap', spMap') =>
          match op with
          | .store _ _ _ =>
              strictInvMap uMap' fun uMap'' =>
                strictInvMap spMap' fun spMap'' =>
                  stepInvOps rest env' uMap'' spMap''
          | _ => strictInvHead env' fun env'' => stepInvOps rest env'' uMap' spMap'

private def runInvChain (fn : V4Fn) : Nat → BlockId → List InvVal →
    List (Nat × InvExpr) → List (Nat × InvExpr) →
    Option (BlockId × List InvVal × List (Nat × InvExpr) × List (Nat × InvExpr))
  | 0, b, args, uMap, spMap => some (b, args, uMap, spMap)
  | n + 1, b, args, uMap, spMap =>
      match fn.blocks[b]? with
      | some blk =>
          match blk.term with
          | .br nb nextVars =>
              match stepInvOps blk.ops args.reverse uMap spMap with
              | some (env', uMap', spMap') =>
                  runInvChain fn n nb (nextVars.map (invEnvGet env')) uMap' spMap'
              | none => none
          | _ => none
      | none => none

private def InvMemMatches (uBase spBase : BitVec 64) (s0 : Vec32)
    (uMap spMap : List (Nat × InvExpr)) (m : BufMem) : Prop :=
  ∃ uBs spBs : List (BitVec 8),
    m = [.init uBase .full uBs, .init spBase .full spBs] ∧
    uBs.length = 512 ∧ spBs.length = 400 ∧
    (∀ k < 32, (uBs.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 ((uLookup uMap (16 * k)).eval s0))) ∧
    (∀ off e, lookupNat spMap off = some e →
      off % 16 = 0 ∧ off + 16 ≤ 400 ∧
      (spBs.drop off).take 16 = Val.encodeLE .w128 (.v128 (e.eval s0)))

private theorem encodeLE_w128_length (v : BitVec 128) :
    (Val.encodeLE .w128 (.v128 v)).length = 16 :=
  Val.encodeLE_length .w128 (.v128 v)

private theorem decodeLE_encodeLE_w128 (v : BitVec 128) :
    Val.decodeLE .w128 (Val.encodeLE .w128 (.v128 v)) = .v128 v :=
  Val.decodeLE_encodeLE .w128 (v := .v128 v) rfl

private theorem updateBytes_len_eq {bs patch : List (BitVec 8)} {off : Nat}
    (hEnd : off + patch.length ≤ bs.length) :
    (updateBytes bs off patch).length = bs.length := by
  simp only [updateBytes, List.length_append, List.length_take, List.length_drop]
  omega

private theorem updateBytes_slice_self {bs patch : List (BitVec 8)} {off : Nat}
    (hEnd : off + patch.length ≤ bs.length) :
    ((updateBytes bs off patch).drop off).take patch.length = patch := by
  simp only [updateBytes, List.drop_append]
  have h1 : (bs.take off).length = off := by simp; omega
  rw [h1, Nat.sub_self, List.drop_of_length_le (by omega), List.nil_append, List.drop_zero]
  rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]

private theorem updateBytes_slice_disjoint {bs patch : List (BitVec 8)} {off off' len : Nat}
    (hEnd : off + patch.length ≤ bs.length)
    (hDisj : off' + len ≤ off ∨ off + patch.length ≤ off') :
    ((updateBytes bs off patch).drop off').take len = (bs.drop off').take len := by
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · rename_i hj
    simp only [updateBytes]
    rcases hDisj with hL | hR
    · have hLt : off' + j < (bs.take off).length := by simp; omega
      rw [List.getElem?_append_left (by simp; omega),
          List.getElem?_append_left hLt, List.getElem?_take_of_lt (by omega)]
    · have h1 : (bs.take off ++ patch).length = off + patch.length := by
        simp; omega
      rw [List.getElem?_append_right (by omega), h1, List.getElem?_drop]
      congr 1; omega
  · rfl

private theorem stepInvPure_sound {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {s64Env : Nat → BitVec 64} {s128Env : Nat → BitVec 128}
    {tls uBase spBase : BitVec 64} {s0 : Vec32}
    (hSp : spBase = ab 0 + 2160#64)
    {p : CorePureOp} {args : List InvVal} {v : InvVal}
    (h : stepInvPure p args = some v) :
    evalCorePureOp symAddr ab tls p (args.map (InvVal.eval s64Env s128Env uBase spBase s0)) =
      v.eval s64Env s128Env uBase spBase s0 := by
  cases p with
  | allocaAddr slot off =>
      cases slot with
      | succ _ => simp [stepInvPure] at h
      | zero =>
          cases off with
          | negSucc _ => simp [stepInvPure] at h
          | ofNat n =>
              cases args with
              | cons _ _ => simp [stepInvPure] at h
              | nil =>
                  simp only [stepInvPure] at h
                  split at h
                  · rename_i hB; cases h
                    simp only [Bool.and_eq_true, Nat.ble_eq] at hB
                    simp only [evalCorePureOp, InvVal.eval, hSp, BitVec.add_assoc]
                    apply congrArg (Val.int .w64)
                    change ab 0 + BitVec.ofInt 64 (Int.ofNat n) = ab 0 + (2160#64 + BitVec.ofNat 64 (n - 2160))
                    apply congrArg (ab 0 + ·)
                    rw [show Int.ofNat n = (n : Int) from rfl, BitVec.ofInt_natCast]
                    apply BitVec.eq_of_toNat_eq
                    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                  · cases h
  | const w c =>
      cases w <;> cases args <;> simp [stepInvPure] at h
      · subst h; rfl
      · subst h; rfl
  | const128 c =>
      cases args <;> simp [stepInvPure] at h
      subst h; simp only [evalCorePureOp, InvVal.eval, matchDup16Const_eval]
  | zext w1 w2 =>
      cases w1 <;> cases w2 <;> cases args <;> simp [stepInvPure] at h
      rename_i a rest
      cases a <;> cases rest <;> simp at h
      subst h; rfl
  | bin op w =>
      cases op with
      | add =>
          cases w
          · simp [stepInvPure] at h
          · simp [stepInvPure] at h
          · simp [stepInvPure] at h
          · cases args with
            | nil => simp [stepInvPure] at h
            | cons a rest =>
                cases rest with
                | nil => simp [stepInvPure] at h
                | cons b rest2 =>
                    cases rest2 with
                    | cons _ _ => simp [stepInvPure] at h
                    | nil =>
                        cases a <;> cases b <;> simp [stepInvPure] at h
                        · rcases h with ⟨_, rfl⟩
                          simp only [evalCorePureOp, evalBinOp, Val.asInt, argAt, List.map,
                            List.getD_cons_zero, List.getD_cons_succ, InvVal.eval, ↓reduceDIte]
                          apply congrArg (Val.int .w64)
                          change _ + (uBase + BitVec.ofNat 64 _) = uBase + BitVec.ofNat 64 _
                          rw [BitVec.add_comm _ (uBase + _), BitVec.add_assoc]
                          apply congrArg (uBase + ·)
                          apply BitVec.eq_of_toNat_eq
                          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                        · rcases h with ⟨_, rfl⟩
                          simp only [evalCorePureOp, evalBinOp, Val.asInt, argAt, List.map,
                            List.getD_cons_zero, List.getD_cons_succ, InvVal.eval, ↓reduceDIte]
                          apply congrArg (Val.int .w64)
                          change (uBase + BitVec.ofNat 64 _) + _ = uBase + BitVec.ofNat 64 _
                          rw [BitVec.add_assoc]
                          apply congrArg (uBase + ·)
                          apply BitVec.eq_of_toNat_eq
                          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      | or =>
          cases w
          · simp [stepInvPure] at h
          · simp [stepInvPure] at h
          · simp [stepInvPure] at h
          · cases args with
            | nil => simp [stepInvPure] at h
            | cons a rest =>
                cases rest with
                | nil => simp [stepInvPure] at h
                | cons b rest2 =>
                    cases rest2 with
                    | cons _ _ => simp [stepInvPure] at h
                    | nil =>
                      dsimp only [stepInvPure] at h
                      cases h1a : isZero64 a <;> cases h1b : isVal64 b
                      · simp only [h1a, h1b, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
                        cases h2a : isZero64 b <;> cases h2b : isVal64 a
                        · simp [h2a, h2b] at h
                        · simp [h2a, h2b] at h
                        · simp [h2a, h2b] at h
                        · simp only [h2a, h2b, Bool.and_self, ↓reduceIte, Option.some.injEq] at h
                          subst h
                          have hb := isZero64_eval s64Env s128Env uBase spBase s0 h2a
                          rcases isVal64_eval s64Env s128Env uBase spBase s0 h2b with ⟨wv, hw⟩
                          simp only [evalCorePureOp, evalBinOp, argAt, List.map,
                            List.getD_cons_zero, List.getD_cons_succ, hb, hw, Val.asInt, ↓reduceDIte]
                          apply congrArg (Val.int .w64); exact BitVec.or_zero
                      · simp only [h1a, h1b, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
                        cases h2a : isZero64 b <;> cases h2b : isVal64 a
                        · simp [h2a, h2b] at h
                        · simp [h2a, h2b] at h
                        · simp [h2a, h2b] at h
                        · simp only [h2a, h2b, Bool.and_self, ↓reduceIte, Option.some.injEq] at h
                          subst h
                          have hb := isZero64_eval s64Env s128Env uBase spBase s0 h2a
                          rcases isVal64_eval s64Env s128Env uBase spBase s0 h2b with ⟨wv, hw⟩
                          simp only [evalCorePureOp, evalBinOp, argAt, List.map,
                            List.getD_cons_zero, List.getD_cons_succ, hb, hw, Val.asInt, ↓reduceDIte]
                          apply congrArg (Val.int .w64); exact BitVec.or_zero
                      · simp only [h1a, h1b, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
                        cases h2a : isZero64 b <;> cases h2b : isVal64 a
                        · simp [h2a, h2b] at h
                        · simp [h2a, h2b] at h
                        · simp [h2a, h2b] at h
                        · simp only [h2a, h2b, Bool.and_self, ↓reduceIte, Option.some.injEq] at h
                          subst h
                          have hb := isZero64_eval s64Env s128Env uBase spBase s0 h2a
                          rcases isVal64_eval s64Env s128Env uBase spBase s0 h2b with ⟨wv, hw⟩
                          simp only [evalCorePureOp, evalBinOp, argAt, List.map,
                            List.getD_cons_zero, List.getD_cons_succ, hb, hw, Val.asInt, ↓reduceDIte]
                          apply congrArg (Val.int .w64); exact BitVec.or_zero
                      · simp only [h1a, h1b, Bool.and_self, ↓reduceIte, Option.some.injEq] at h
                        subst h
                        have ha := isZero64_eval s64Env s128Env uBase spBase s0 h1a
                        rcases isVal64_eval s64Env s128Env uBase spBase s0 h1b with ⟨wv, hw⟩
                        simp only [evalCorePureOp, evalBinOp, argAt, List.map,
                          List.getD_cons_zero, List.getD_cons_succ, ha, hw, Val.asInt, ↓reduceDIte]
                        apply congrArg (Val.int .w64); exact BitVec.zero_or
      | _ => simp [stepInvPure] at h
  | _ => simp [stepInvPure] at h

private theorem stepInvRaw_sound {s64Env : Nat → BitVec 64} {s128Env : Nat → BitVec 128}
    {uBase spBase : BitVec 64} {s0 : Vec32}
    {id : RawId} {args : List InvVal} {v : InvVal}
    (h : stepInvRaw id args = some v) :
    evalMlKemRaw id (args.map (InvVal.eval s64Env s128Env uBase spBase s0)) =
      some [v.eval s64Env s128Env uBase spBase s0] := by
  unfold stepInvRaw at h
  split at h
  · dsimp only [invRawDup16] at h; split at h
    · cases h; rfl
    · cases h
  · rcases invRaw2_some h with ⟨a, b, rfl, rfl⟩
    simp only [List.map, evalMlKemRaw, InvVal.eval, foldAdd_eval]
  · rcases invRaw2_some h with ⟨a, b, rfl, rfl⟩
    simp only [List.map, evalMlKemRaw, InvVal.eval, foldSub_eval]
  · rcases invRaw2_some h with ⟨a, b, rfl, rfl⟩; rfl
  · rcases invRaw2_some h with ⟨a, b, rfl, rfl⟩; rfl
  · rcases invRaw3_some h with ⟨d, a, b, rfl, rfl⟩
    simp only [List.map, evalMlKemRaw, InvVal.eval, foldMla_eval]
  · dsimp only [invRawOrr] at h; split at h
    · split at h
      · rename_i hEq; cases h; have he := InvExpr.beq_sound hEq; subst he
        simp [evalMlKemRaw, InvVal.eval]
      · cases h
    · split at h
      · rename_i hEq; cases h; have he := Nat.beq_eq.mp hEq; subst he
        simp [evalMlKemRaw, InvVal.eval]
      · cases h
    · cases h
  · rcases invRaw1_some h with ⟨a, rfl, rfl⟩; rfl
  · rcases invRaw1_some h with ⟨a, rfl, rfl⟩; rfl
  · cases h

private theorem stepInvOp_sound {α : Type}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {s64Env : Nat → BitVec 64} {s128Env : Nat → BitVec 128}
    {tls uBase spBase : BitVec 64}
    {s0 : Vec32} (hSp : spBase = ab 0 + 2160#64)
    {op : Op} {rest : List PromotedOp} {env env' : List InvVal}
    {uMap uMap' spMap spMap' : List (Nat × InvExpr)} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop} {m : BufMem}
    (hStep : stepInvOp op env uMap spMap = some (env', uMap', spMap'))
    (hMatch : InvMemMatches uBase spBase s0 uMap spMap m)
    (hCont : ∀ m', InvMemMatches uBase spBase s0 uMap' spMap' m' →
      BufFuncMReaches m'
        (evalPromotedOps symAddr ab tls rest (env'.map (InvVal.eval s64Env s128Env uBase spBase s0)) regs k)
        Q arm64BufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (.orig op :: rest)
        (env.map (InvVal.eval s64Env s128Env uBase spBase s0)) regs k)
      Q arm64BufRawSem := by
  cases op with
  | pure p argVars =>
      simp only [stepInvOp, Option.map_eq_some_iff] at hStep
      rcases hStep with ⟨v, hv, hEq⟩; cases hEq
      simp only [evalPromotedOps]
      have hArgs := invEnvGetList_eval s64Env s128Env uBase spBase s0 env argVars
      rw [hArgs, stepInvPure_sound hSp hv]
      exact hCont m hMatch
  | isaRaw id argVars =>
      simp only [stepInvOp, Option.map_eq_some_iff] at hStep
      rcases hStep with ⟨v, hv, hEq⟩; cases hEq
      simp only [evalPromotedOps]
      have hArgs := invEnvGetList_eval s64Env s128Env uBase spBase s0 env argVars
      rw [hArgs]
      have hEv := stepInvRaw_sound (s64Env := s64Env) (s128Env := s128Env) (uBase := uBase) (spBase := spBase) (s0 := s0) hv
      rcases evalMlKemRaw_sound id _ _ hEv with ⟨eff, timing, retTys, hTab, hDet⟩
      exact BufFuncMReaches.isaRaw_det1 (raw := arm64BufRawSem) hTab
        (fun outs' ⟨c, hRel⟩ => hDet c outs' hRel)
        (by simpa [List.map_cons, InvVal.eval] using hCont m hMatch)
  | load w addrVar =>
      cases w <;> simp only [stepInvOp] at hStep
      · cases hStep
      · cases hStep
      · cases hStep
      · cases hStep
      · rcases hMatch with ⟨uBs, spBs, rfl, hULen, hSpLen, hU, hSpM⟩
        cases hAddr : invEnvGet env addrVar <;> rw [hAddr] at hStep
        all_goals try cases hStep
        · rename_i off
          by_cases hC : (Nat.beq (off % 16) 0 && Nat.ble (off + 16) 512) = true
          · simp only [hC, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep
            rcases hStep with ⟨rfl, rfl, rfl⟩
            simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hC
            have hK : off / 16 < 32 := by omega
            have hMul : 16 * (off / 16) = off := by omega
            have hRead : BufCell.read (.init uBase .full uBs) (uBase + BitVec.ofNat 64 off) .w128 =
                some (.v128 ((uLookup uMap off).eval s0)) := by
              simp only [BufCell.read]
              have hSub : (uBase + BitVec.ofNat 64 off - uBase).toNat = off := by
                rw [BitVec.add_comm, BitVec.add_sub_cancel]; simp [BitVec.toNat_ofNat]; omega
              rw [hSub, hULen]
              simp only [MemW.bytes, show 512 ≤ 2 ^ 64 ∧ off + 16 ≤ 512 by omega, and_self, ↓reduceIte]
              have hSl := hU (off / 16) hK
              rw [hMul] at hSl; rw [hSl, decodeLE_encodeLE_w128]
            simp only [evalPromotedOps]
            have hAd : (envGet (env.map (InvVal.eval s64Env s128Env uBase spBase s0)) addrVar).as64 =
                uBase + BitVec.ofNat 64 off := by
              rw [invEnvGet_eval, hAddr]; rfl
            rw [hAd]
            exact BufFuncMReaches.load_at (idx := 0) rfl hRead
              (by simpa [List.map_cons, InvVal.eval] using hCont _ ⟨uBs, spBs, rfl, hULen, hSpLen, hU, hSpM⟩)
          · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
        · rename_i off
          by_cases hC : (Nat.beq (off % 16) 0 && Nat.ble (off + 16) 400) = true
          · simp only [hC, ↓reduceIte, Option.map_eq_some_iff] at hStep
            rcases hStep with ⟨e, hLk, hEq⟩; cases hEq
            rcases hSpM off e hLk with ⟨_, hEnd, hSl⟩
            have hRead : BufCell.read (.init spBase .full spBs) (spBase + BitVec.ofNat 64 off) .w128 =
                some (.v128 (e.eval s0)) := by
              simp only [BufCell.read]
              have hSub : (spBase + BitVec.ofNat 64 off - spBase).toNat = off := by
                rw [BitVec.add_comm, BitVec.add_sub_cancel]; simp [BitVec.toNat_ofNat]; omega
              rw [hSub, hSpLen]
              simp only [MemW.bytes, show 400 ≤ 2 ^ 64 ∧ off + 16 ≤ 400 by omega, and_self, ↓reduceIte]
              rw [hSl, decodeLE_encodeLE_w128]
            simp only [evalPromotedOps]
            have hAd : (envGet (env.map (InvVal.eval s64Env s128Env uBase spBase s0)) addrVar).as64 =
                spBase + BitVec.ofNat 64 off := by
              rw [invEnvGet_eval, hAddr]; rfl
            rw [hAd]
            exact BufFuncMReaches.load_at (idx := 1) rfl hRead
              (by simpa [List.map_cons, InvVal.eval] using hCont _ ⟨uBs, spBs, rfl, hULen, hSpLen, hU, hSpM⟩)
          · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
  | store w addrVar valVar =>
      cases w <;> simp only [stepInvOp] at hStep
      · cases hStep
      · cases hStep
      · cases hStep
      · cases hStep
      · rcases hMatch with ⟨uBs, spBs, rfl, hULen, hSpLen, hU, hSpM⟩
        cases hAddr : invEnvGet env addrVar <;> rw [hAddr] at hStep
        all_goals try cases hStep
        · rename_i off
          cases hVal : invEnvGet env valVar <;> rw [hVal] at hStep
          all_goals try cases hStep
          rename_i e
          by_cases hC : (Nat.beq (off % 16) 0 && Nat.ble (off + 16) 512) = true
          · simp only [hC, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep
            rcases hStep with ⟨rfl, rfl, rfl⟩
            simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hC
            let uBs' := updateBytes uBs off (Val.encodeLE .w128 (.v128 (e.eval s0)))
            have hWrite : BufCell.write (.init uBase .full uBs) (uBase + BitVec.ofNat 64 off)
                .w128 (.v128 (e.eval s0)) = some [.init uBase .full uBs'] := by
              simp only [BufCell.write]
              have hSub : (uBase + BitVec.ofNat 64 off - uBase).toNat = off := by
                rw [BitVec.add_comm, BitVec.add_sub_cancel]; simp [BitVec.toNat_ofNat]; omega
              rw [hSub, hULen]
              simp only [MemW.bytes]
              split
              · rfl
              · rename_i hN; exact absurd ⟨trivial, by omega, by omega⟩ hN
            have hAd : (envGet (env.map (InvVal.eval s64Env s128Env uBase spBase s0)) addrVar).as64 =
                uBase + BitVec.ofNat 64 off := by
              rw [invEnvGet_eval, hAddr]; rfl
            have hVa : envGet (env.map (InvVal.eval s64Env s128Env uBase spBase s0)) valVar = .v128 (e.eval s0) := by
              rw [invEnvGet_eval, hVal]; rfl
            simp only [evalPromotedOps]
            rw [hAd, hVa]
            refine BufFuncMReaches.store_at (idx := 0) rfl hWrite ?_
            apply hCont
            refine ⟨uBs', spBs, rfl, ?_, hSpLen, ?_, hSpM⟩
            · exact (updateBytes_len_eq (by rw [encodeLE_w128_length, hULen]; omega)).trans hULen
            · intro k hk
              by_cases hEq : 16 * k = off
              · rw [hEq, uLookup, lookupNat_invMapSet_self]
                simpa [uBs', encodeLE_w128_length] using
                  updateBytes_slice_self (bs := uBs) (off := off)
                    (patch := Val.encodeLE .w128 (.v128 (e.eval s0)))
                    (by rw [encodeLE_w128_length, hULen]; omega)
              · rw [uLookup, lookupNat_invMapSet_ne uMap e hEq]
                have hDisj : 16 * k + 16 ≤ off ∨ off + (Val.encodeLE .w128 (.v128 (e.eval s0))).length ≤ 16 * k := by
                  rw [encodeLE_w128_length]; omega
                rw [updateBytes_slice_disjoint (by rw [encodeLE_w128_length, hULen]; omega) hDisj]
                exact hU k hk
          · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
        · rename_i off
          cases hVal : invEnvGet env valVar <;> rw [hVal] at hStep
          all_goals try cases hStep
          rename_i e
          by_cases hC : (Nat.beq (off % 16) 0 && Nat.ble (off + 16) 400) = true
          · simp only [hC, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep
            rcases hStep with ⟨rfl, rfl, rfl⟩
            simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hC
            let spBs' := updateBytes spBs off (Val.encodeLE .w128 (.v128 (e.eval s0)))
            have hWrite : BufCell.write (.init spBase .full spBs) (spBase + BitVec.ofNat 64 off)
                .w128 (.v128 (e.eval s0)) = some [.init spBase .full spBs'] := by
              simp only [BufCell.write]
              have hSub : (spBase + BitVec.ofNat 64 off - spBase).toNat = off := by
                rw [BitVec.add_comm, BitVec.add_sub_cancel]; simp [BitVec.toNat_ofNat]; omega
              rw [hSub, hSpLen]
              simp only [MemW.bytes]
              split
              · rfl
              · rename_i hN; exact absurd ⟨trivial, by omega, by omega⟩ hN
            have hAd : (envGet (env.map (InvVal.eval s64Env s128Env uBase spBase s0)) addrVar).as64 =
                spBase + BitVec.ofNat 64 off := by
              rw [invEnvGet_eval, hAddr]; rfl
            have hVa : envGet (env.map (InvVal.eval s64Env s128Env uBase spBase s0)) valVar = .v128 (e.eval s0) := by
              rw [invEnvGet_eval, hVal]; rfl
            simp only [evalPromotedOps]
            rw [hAd, hVa]
            refine BufFuncMReaches.store_at (idx := 1) rfl hWrite ?_
            apply hCont
            refine ⟨uBs, spBs', rfl, hULen, ?_, hU, ?_⟩
            · exact (updateBytes_len_eq (by rw [encodeLE_w128_length, hSpLen]; omega)).trans hSpLen
            · intro off' e' hLk
              by_cases hEq : off' = off
              · subst hEq
                rw [lookupNat_invMapSet_self] at hLk; cases hLk
                refine ⟨hC.1, hC.2, ?_⟩
                simpa [spBs', encodeLE_w128_length] using
                  updateBytes_slice_self (bs := spBs) (off := off')
                    (patch := Val.encodeLE .w128 (.v128 (e.eval s0)))
                    (by rw [encodeLE_w128_length, hSpLen]; omega)
              · rw [lookupNat_invMapSet_ne spMap e hEq] at hLk
                rcases hSpM off' e' hLk with ⟨hMod', hEnd', hSl'⟩
                refine ⟨hMod', hEnd', ?_⟩
                have hDisj : off' + 16 ≤ off ∨ off + (Val.encodeLE .w128 (.v128 (e.eval s0))).length ≤ off' := by
                  rw [encodeLE_w128_length]; omega
                rw [updateBytes_slice_disjoint (by rw [encodeLE_w128_length, hSpLen]; omega) hDisj]
                exact hSl'
          · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
  | _ => simp [stepInvOp] at hStep

private theorem stepInvOps_sound {α : Type}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {s64Env : Nat → BitVec 64} {s128Env : Nat → BitVec 128}
    {tls uBase spBase : BitVec 64}
    {s0 : Vec32} (hSp : spBase = ab 0 + 2160#64) :
    ∀ (ops : List Op) {rest : List PromotedOp} {env env' : List InvVal}
      {uMap uMap' spMap spMap' : List (Nat × InvExpr)} {regs : RegEnv}
      {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop} {m : BufMem},
      stepInvOps ops env uMap spMap = some (env', uMap', spMap') →
      InvMemMatches uBase spBase s0 uMap spMap m →
      (∀ m', InvMemMatches uBase spBase s0 uMap' spMap' m' →
        BufFuncMReaches m'
          (evalPromotedOps symAddr ab tls rest (env'.map (InvVal.eval s64Env s128Env uBase spBase s0)) regs k)
          Q arm64BufRawSem) →
      BufFuncMReaches m
        (evalPromotedOps symAddr ab tls (ops.map .orig ++ rest)
          (env.map (InvVal.eval s64Env s128Env uBase spBase s0)) regs k)
        Q arm64BufRawSem
  | [], _, _, _, _, _, _, _, _, _, _, _, hStep, hMatch, hCont => by
      simp only [stepInvOps, Option.some.injEq, Prod.mk.injEq] at hStep
      rcases hStep with ⟨rfl, rfl, rfl⟩
      exact hCont _ hMatch
  | op :: ops', rest, env, env', uMap, uMap', spMap, spMap', regs, k, Q, m, hStep, hMatch, hCont => by
      simp only [stepInvOps] at hStep
      cases h1 : stepInvOp op env uMap spMap with
      | none => rw [h1] at hStep; cases hStep
      | some st1 =>
          rcases st1 with ⟨env1, uMap1, spMap1⟩
          rw [h1] at hStep; dsimp only at hStep
          have hRest : stepInvOps ops' env1 uMap1 spMap1 = some (env', uMap', spMap') := by
            cases op <;> simpa [strictInvHead_eq, strictInvMap_eq] using hStep
          simp only [List.map_cons, List.cons_append]
          exact stepInvOp_sound hSp h1 hMatch fun m1 hM1 =>
            stepInvOps_sound hSp ops' hRest hM1 hCont

private theorem bufReaches_runInvChain {fn : V4Fn} {Stop : StepOutcome → BufMem → Prop}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {s64Env : Nat → BitVec 64} {s128Env : Nat → BitVec 128}
    {tls uBase spBase : BitVec 64}
    {s0 : Vec32} (hSp : spBase = ab 0 + 2160#64) {rs : RegEnv} :
    ∀ (n : Nat) {b bEnd : BlockId} {args argsEnd : List InvVal}
      {uMap uMapEnd spMap spMapEnd : List (Nat × InvExpr)} {m : BufMem},
      runInvChain fn n b args uMap spMap = some (bEnd, argsEnd, uMapEnd, spMapEnd) →
      InvMemMatches uBase spBase s0 uMap spMap m →
      (∀ m', InvMemMatches uBase spBase s0 uMapEnd spMapEnd m' →
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop
          bEnd (argsEnd.map (InvVal.eval s64Env s128Env uBase spBase s0)) rs m' arm64BufRawSem) →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop
        b (args.map (InvVal.eval s64Env s128Env uBase spBase s0)) rs m arm64BufRawSem
  | 0, _, _, _, _, _, _, _, _, _, hRun, hM, hNext => by
      simp only [runInvChain, Option.some.injEq, Prod.mk.injEq] at hRun
      rcases hRun with ⟨rfl, rfl, rfl, rfl⟩
      exact hNext _ hM
  | n + 1, b, bEnd, args, argsEnd, uMap, uMapEnd, spMap, spMapEnd, m, hRun, hM, hNext => by
      simp only [runInvChain] at hRun
      cases hBlk : fn.blocks[b]? with
      | none => rw [hBlk] at hRun; cases hRun
      | some blk =>
          rw [hBlk] at hRun; dsimp only at hRun
          cases hTerm : blk.term <;> rw [hTerm] at hRun <;> try cases hRun
          rename_i nb nextVars
          dsimp only at hRun
          cases hOps : stepInvOps blk.ops args.reverse uMap spMap with
          | none => rw [hOps] at hRun; cases hRun
          | some st1 =>
              rcases st1 with ⟨env1, uMap1, spMap1⟩
              rw [hOps] at hRun; dsimp only at hRun
              have hPOps : (promoteBlock Mem2RegPlan.empty b blk).ops = blk.ops.map .orig ++ [] := by
                simp [promoteBlock, promoteOps_empty]
              refine BufReaches.step_blk_eq hBlk hPOps ?_
              rw [← List.map_reverse]
              refine stepInvOps_sound hSp blk.ops hOps hM fun m1 hM1 => ?_
              simp only [evalPromotedOps, hTerm, evalPromotedTerm]
              rw [invEnvGetList_eval]
              exact BufFuncMReaches.ret (bufReaches_runInvChain hSp n hRun hM1 hNext)

private def b303InvArgs : List InvVal :=
  [ .c64 20159#64, .s64 0, .s64 2, .s64 3, .s64 8, .s64 9, .c64 31498#64, .s64 10,
    .s128 0, .c64 64778#64, .c64 1441#64, .c64 55457#64, .s64 4,
    .vec (.dup16 1024#16), .vec (.dup16 3329#16), .vec (.dup16 20159#16),
    .s64 5, .s64 11, .s64 6, .c64 62209#64, .c64 3329#64, .s64 7, .s64 1, .uPtr 0 ]

private def b325InvArgs : List InvVal :=
  [ .c64 20159#64, .c64 16#64, .s64 0, .s64 2, .s64 4, .s64 3, .s64 8, .s64 9,
    .c64 31498#64, .s64 10, .s128 0, .c64 64778#64, .c64 1441#64, .c64 55457#64,
    .s64 4, .vec (.dup16 1024#16), .vec (.dup16 3329#16), .vec (.dup16 20159#16),
    .vec (.dup16 62207#16), .s64 5, .s64 11, .s64 6, .s64 11, .c64 62209#64,
    .c64 3329#64, .s64 7, .s64 1 ]

private def checkU32 (uMap : List (Nat × InvExpr)) : Nat → Bool
  | 0 => true
  | n + 1 => (uLookup uMap (16 * n)).beq (.slot 6 n) && checkU32 uMap n

private theorem checkU32_sound (uMap : List (Nat × InvExpr)) :
    ∀ n, checkU32 uMap n = true → ∀ k < n, uLookup uMap (16 * k) = .slot 6 k
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, h, k, hk => by
      simp only [checkU32, Bool.and_eq_true] at h
      by_cases he : k = n
      · subst he; exact InvExpr.beq_sound h.1
      · exact checkU32_sound uMap n h.2 k (by omega)

private def listInvMapBeq : List (Nat × InvExpr) → List (Nat × InvExpr) → Bool
  | [], [] => true
  | (k1, v1) :: xs, (k2, v2) :: ys => Nat.beq k1 k2 && v1.beq v2 && listInvMapBeq xs ys
  | _, _ => false

private theorem listInvMapBeq_sound :
    ∀ {xs ys : List (Nat × InvExpr)}, listInvMapBeq xs ys = true → xs = ys
  | [], [], _ => rfl
  | (k1, v1) :: xs, (k2, v2) :: ys, h => by
      simp only [listInvMapBeq, Bool.and_eq_true, Nat.beq_eq] at h
      rw [h.1.1, InvExpr.beq_sound h.1.2, listInvMapBeq_sound h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

private theorem runInvChain_add (fn : V4Fn) :
    ∀ (m n : Nat) {b b1 b2 : BlockId} {args args1 args2 : List InvVal}
      {uMap uMap1 uMap2 spMap spMap1 spMap2 : List (Nat × InvExpr)},
      runInvChain fn m b args uMap spMap = some (b1, args1, uMap1, spMap1) →
      runInvChain fn n b1 args1 uMap1 spMap1 = some (b2, args2, uMap2, spMap2) →
      runInvChain fn (m + n) b args uMap spMap = some (b2, args2, uMap2, spMap2)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, h2 => by
      simp only [Nat.zero_add, runInvChain, Option.some.injEq, Prod.mk.injEq] at h1 ⊢
      rcases h1 with ⟨rfl, rfl, rfl, rfl⟩
      exact h2
  | m + 1, n, b, _, _, args, _, _, uMap, _, _, spMap, _, _, h1, h2 => by
      rw [Nat.succ_add]
      simp only [runInvChain] at h1 ⊢
      cases hBlk : fn.blocks[b]? with
      | none => rw [hBlk] at h1; cases h1
      | some blk =>
          rw [hBlk] at h1; dsimp only at h1 ⊢
          cases hTerm : blk.term <;> rw [hTerm] at h1 <;> try cases h1
          dsimp only at h1 ⊢
          cases hOps : stepInvOps blk.ops args.reverse uMap spMap with
          | none => rw [hOps] at h1; cases h1
          | some st1 =>
              rcases st1 with ⟨env1, uMap', spMap'⟩
              rw [hOps] at h1; dsimp only at h1 ⊢
              exact runInvChain_add fn m n h1 h2

private def checkInvChunkCore (fn : V4Fn) (n : Nat) (b : BlockId) (args : List InvVal)
    (uMap spMap : List (Nat × InvExpr))
    (bEnd : BlockId) (argsEnd : List InvVal) (uMapEnd spMapEnd : List (Nat × InvExpr)) : Bool :=
  match runInvChain fn n b args uMap spMap with
  | some (b', args', uMap', spMap') =>
      Nat.beq b' bEnd && listInvValBeq args' argsEnd &&
      listInvMapBeq uMap' uMapEnd && listInvMapBeq spMap' spMapEnd
  | none => false

private theorem checkInvChunkCore_elim {fn : V4Fn} {n : Nat} {b : BlockId} {args : List InvVal}
    {uMap spMap : List (Nat × InvExpr)}
    {bEnd : BlockId} {argsEnd : List InvVal} {uMapEnd spMapEnd : List (Nat × InvExpr)}
    (h : checkInvChunkCore fn n b args uMap spMap bEnd argsEnd uMapEnd spMapEnd = true) :
    runInvChain fn n b args uMap spMap = some (bEnd, argsEnd, uMapEnd, spMapEnd) := by
  unfold checkInvChunkCore at h
  cases hRun : runInvChain fn n b args uMap spMap with
  | none => rw [hRun] at h; cases h
  | some res =>
      rcases res with ⟨b', args', uMap', spMap'⟩
      rw [hRun] at h
      simp only [Bool.and_eq_true, Nat.beq_eq] at h
      rcases h with ⟨⟨⟨rfl, hA⟩, hU⟩, hS⟩
      rw [listInvValBeq_sound hA, listInvMapBeq_sound hU, listInvMapBeq_sound hS]

private def checkInvFinalCore (fn : V4Fn) (n : Nat) (b : BlockId) (args : List InvVal)
    (uMap spMap : List (Nat × InvExpr))
    (bEnd : BlockId) (argsEnd : List InvVal) : Bool :=
  match runInvChain fn n b args uMap spMap with
  | some (b', args', uMap', _) =>
      Nat.beq b' bEnd && listInvValBeq args' argsEnd && checkU32 uMap' 32
  | none => false

private theorem checkInvFinalCore_elim {fn : V4Fn} {n : Nat} {b : BlockId} {args : List InvVal}
    {uMap spMap : List (Nat × InvExpr)}
    {bEnd : BlockId} {argsEnd : List InvVal}
    (h : checkInvFinalCore fn n b args uMap spMap bEnd argsEnd = true) :
    ∃ uMapEnd spMapEnd,
      runInvChain fn n b args uMap spMap = some (bEnd, argsEnd, uMapEnd, spMapEnd) ∧
      ∀ k < 32, uLookup uMapEnd (16 * k) = .slot 6 k := by
  unfold checkInvFinalCore at h
  cases hRun : runInvChain fn n b args uMap spMap with
  | none => rw [hRun] at h; cases h
  | some res =>
      rcases res with ⟨b', args', uMap', spMap'⟩
      rw [hRun] at h
      simp only [Bool.and_eq_true, Nat.beq_eq] at h
      rcases h with ⟨⟨rfl, hA⟩, hU⟩
      rw [listInvValBeq_sound hA]
      exact ⟨uMap', spMap', rfl, checkU32_sound uMap' 32 hU⟩

private def invArgs307 : List InvVal :=
  [InvVal.c64 20159#64, InvVal.c64 16#64, InvVal.s64 0, InvVal.s64 2, InvVal.s64 3,
      InvVal.s64 8, InvVal.s64 9, InvVal.c64 31498#64, InvVal.s64 10, InvVal.s128 0,
      InvVal.vec (((InvExpr.slot 1 3).sub (InvExpr.slot 1 1)).mul (InvExpr.dup16 31164#16)),
      InvVal.c64 64778#64, InvVal.c64 1441#64, InvVal.c64 55457#64,
      InvVal.s64 4, InvVal.vec (InvExpr.dup16 1024#16),
      InvVal.vec ((InvExpr.slot 1 2).sub (InvExpr.slot 1 0)), InvVal.vec ((InvExpr.slot 1 3).add (InvExpr.slot 1 1)),
      InvVal.vec ((InvExpr.slot 1 2).add (InvExpr.slot 1 0)),
      InvVal.vec (((InvExpr.slot 1 2).sub (InvExpr.slot 1 0)).sqdmulh (InvExpr.dup16 1468#16)),
      InvVal.vec (InvExpr.dup16 1024#16), InvVal.vec (InvExpr.dup16 3329#16),
      InvVal.vec (InvExpr.dup16 20159#16), InvVal.vec (InvExpr.slot 1 31),
      InvVal.vec (((InvExpr.slot 1 3).sub (InvExpr.slot 1 1)).sqdmulh (InvExpr.dup16 1468#16)),
      InvVal.vec ((InvExpr.slot 1 7).add (InvExpr.slot 1 5)), InvVal.vec ((InvExpr.slot 1 7).sub (InvExpr.slot 1 5)),
      InvVal.vec
        ((((InvExpr.slot 1 2).add (InvExpr.slot 1 0)).sqdmulh (InvExpr.dup16 20159#16)).add
          (InvExpr.dup16 1024#16)),
      InvVal.vec ((InvExpr.slot 1 6).add (InvExpr.slot 1 4)),
      InvVal.vec
        ((((InvExpr.slot 1 3).add (InvExpr.slot 1 1)).sqdmulh (InvExpr.dup16 20159#16)).add
          (InvExpr.dup16 1024#16)),
      InvVal.vec (InvExpr.dup16 31164#16), InvVal.vec ((InvExpr.slot 1 6).sub (InvExpr.slot 1 4)),
      InvVal.vec (InvExpr.dup16 54334#16), InvVal.vec (InvExpr.dup16 64062#16),
      InvVal.s64 5, InvVal.s64 11, InvVal.s64 6, InvVal.s64 11, InvVal.c64 62209#64,
      InvVal.c64 3329#64, InvVal.s64 7, InvVal.s64 1, InvVal.uPtr 0]

private def invUMap307 : List (Nat × InvExpr) :=
  [(368, InvExpr.slot 1 23), (352, InvExpr.slot 1 22), (336, InvExpr.slot 1 21), (320, InvExpr.slot 1 20),
      (304, InvExpr.slot 1 19), (288, InvExpr.slot 1 18), (272, InvExpr.slot 1 17), (256, InvExpr.slot 1 16),
      (240, InvExpr.slot 1 15), (224, InvExpr.slot 1 14), (208, InvExpr.slot 1 13), (192, InvExpr.slot 1 12),
      (144, InvExpr.slot 1 9), (128, InvExpr.slot 1 8), (176, InvExpr.slot 1 11), (160, InvExpr.slot 1 10),
      (112, InvExpr.slot 1 7), (96, InvExpr.slot 1 6), (80, InvExpr.slot 1 5), (64, InvExpr.slot 1 4),
      (48, InvExpr.slot 1 3), (16, InvExpr.slot 1 1), (0, InvExpr.slot 1 0), (32, InvExpr.slot 1 2)]

private def invSpMap307 : List (Nat × InvExpr) :=
  [(336, InvExpr.slot 1 30), (384, InvExpr.slot 1 29), (352, InvExpr.slot 1 28), (320, InvExpr.slot 1 25),
      (224, InvExpr.slot 1 27), (240, InvExpr.slot 1 24), (144, InvExpr.slot 1 26)]

private def invArgs311 : List InvVal :=
  [InvVal.c64 20159#64, InvVal.c64 16#64, InvVal.s64 0, InvVal.s64 2,
      InvVal.c64 287#64, InvVal.s64 3, InvVal.s64 8, InvVal.s64 9, InvVal.c64 31498#64,
      InvVal.s64 10, InvVal.s128 0, InvVal.vec ((InvExpr.slot 2 4).add (InvExpr.slot 2 0)),
      InvVal.vec
        ((((InvExpr.slot 1 31).add (InvExpr.slot 1 29)).sqdmulh (InvExpr.dup16 20159#16)).add
          (InvExpr.dup16 1024#16)),
      InvVal.c64 64778#64, InvVal.c64 1441#64, InvVal.vec (InvExpr.slot 2 7),
      InvVal.c64 55457#64, InvVal.s64 4,
      InvVal.vec
        ((((InvExpr.slot 1 30).add (InvExpr.slot 1 28)).sqdmulh (InvExpr.dup16 20159#16)).add
            (InvExpr.dup16 1024#16)).sshr11,
      InvVal.vec
        ((((InvExpr.slot 1 30).sub (InvExpr.slot 1 28)).mul (InvExpr.dup16 44629#16)).sqdmulh
            (InvExpr.dup16 3329#16)).sshr1,
      InvVal.vec (InvExpr.dup16 65365#16), InvVal.vec (InvExpr.dup16 62207#16),
      InvVal.vec ((InvExpr.slot 1 31).add (InvExpr.slot 1 29)),
      InvVal.vec (((InvExpr.slot 1 31).sub (InvExpr.slot 1 29)).mul (InvExpr.dup16 44629#16)),
      InvVal.vec (InvExpr.dup16 3329#16), InvVal.vec (InvExpr.dup16 20159#16),
      InvVal.vec ((InvExpr.slot 1 31).sub (InvExpr.slot 1 29)), InvVal.vec (InvExpr.slot 2 20),
      InvVal.vec (InvExpr.dup16 28191#16),
      InvVal.vec (((InvExpr.slot 2 4).sub (InvExpr.slot 2 0)).mul (InvExpr.dup16 48842#16)),
      InvVal.vec (InvExpr.slot 2 13), InvVal.vec (InvExpr.slot 2 5),
      InvVal.vec ((InvExpr.slot 2 4).sub (InvExpr.slot 2 0)), InvVal.vec (InvExpr.slot 2 12),
      InvVal.vec (InvExpr.slot 2 1), InvVal.vec (InvExpr.dup16 48842#16),
      InvVal.vec (InvExpr.dup16 1024#16),
      InvVal.vec (((InvExpr.slot 1 30).sub (InvExpr.slot 1 28)).sqdmulh (InvExpr.dup16 65365#16)).sshr1,
      InvVal.vec (InvExpr.slot 2 21), InvVal.vec ((InvExpr.slot 1 30).add (InvExpr.slot 1 28)),
      InvVal.vec (InvExpr.slot 2 9), InvVal.s64 5, InvVal.s64 11, InvVal.s64 6, InvVal.vec (InvExpr.slot 2 17),
      InvVal.vec (((InvExpr.slot 2 4).add (InvExpr.slot 2 0)).sqdmulh (InvExpr.dup16 20159#16)),
      InvVal.s64 11, InvVal.c64 62209#64, InvVal.c64 3329#64, InvVal.s64 7, InvVal.s64 1,
      InvVal.uPtr 0]

private def invUMap311 : List (Nat × InvExpr) :=
  [(480, InvExpr.slot 1 30), (464, InvExpr.slot 1 29), (448, InvExpr.slot 1 28), (432, InvExpr.slot 1 27),
      (416, InvExpr.slot 1 26), (400, InvExpr.slot 1 25), (384, InvExpr.slot 1 24), (496, InvExpr.slot 1 31),
      (368, InvExpr.slot 1 23), (352, InvExpr.slot 1 22), (336, InvExpr.slot 1 21), (320, InvExpr.slot 1 20),
      (304, InvExpr.slot 1 19), (288, InvExpr.slot 1 18), (272, InvExpr.slot 1 17), (256, InvExpr.slot 1 16),
      (240, InvExpr.slot 1 15), (224, InvExpr.slot 1 14), (208, InvExpr.slot 1 13), (192, InvExpr.slot 1 12),
      (144, InvExpr.slot 1 9), (128, InvExpr.slot 1 8), (176, InvExpr.slot 1 11), (160, InvExpr.slot 1 10),
      (112, InvExpr.slot 1 7), (96, InvExpr.slot 1 6), (80, InvExpr.slot 1 5), (64, InvExpr.slot 1 4),
      (48, InvExpr.slot 1 3), (16, InvExpr.slot 1 1), (0, InvExpr.slot 1 0), (32, InvExpr.slot 1 2)]

private def invSpMap311 : List (Nat × InvExpr) :=
  [(240, InvExpr.slot 2 27), (80, InvExpr.slot 2 24), (320, InvExpr.slot 2 26), (96, InvExpr.slot 2 25),
      (0, InvExpr.slot 2 23), (64, InvExpr.slot 2 22), (112, InvExpr.slot 2 19), (32, InvExpr.slot 2 16),
      (16, InvExpr.slot 2 15), (288, InvExpr.slot 2 18), (176, InvExpr.slot 2 14), (192, InvExpr.slot 2 10),
      (208, InvExpr.slot 2 11), (256, InvExpr.slot 2 8), (160, InvExpr.slot 2 1), (128, InvExpr.slot 2 0),
      (272, InvExpr.slot 2 6), (304, InvExpr.slot 2 2), (368, InvExpr.slot 2 3), (336, InvExpr.slot 1 30),
      (384, InvExpr.slot 1 29), (352, InvExpr.slot 1 28), (224, InvExpr.slot 1 27), (144, InvExpr.slot 1 26)]

private def invArgs315 : List InvVal :=
  [InvVal.c64 20159#64, InvVal.c64 16#64, InvVal.s64 0, InvVal.s64 2,
      InvVal.c64 64019#64, InvVal.s64 3, InvVal.s64 8, InvVal.s64 9, InvVal.c64 31498#64,
      InvVal.s64 10, InvVal.s128 0, InvVal.vec ((InvExpr.slot 3 9).add (InvExpr.slot 3 1)),
      InvVal.vec (((InvExpr.slot 2 31).sub (InvExpr.slot 2 27)).sqdmulh (InvExpr.dup16 1493#16)),
      InvVal.c64 64778#64, InvVal.c64 1441#64, InvVal.vec (InvExpr.slot 3 1),
      InvVal.c64 55457#64, InvVal.s64 4,
      InvVal.vec (((InvExpr.slot 2 31).sub (InvExpr.slot 2 27)).mul (InvExpr.dup16 13525#16)),
      InvVal.vec ((InvExpr.slot 3 8).sub (InvExpr.slot 3 0)), InvVal.vec (InvExpr.dup16 787#16),
      InvVal.vec
        ((((InvExpr.slot 2 31).add (InvExpr.slot 2 27)).sqdmulh (InvExpr.dup16 20159#16)).add
            (InvExpr.dup16 1024#16)).sshr11,
      InvVal.vec (InvExpr.dup16 62207#16), InvVal.vec (InvExpr.dup16 1024#16),
      InvVal.vec (InvExpr.dup16 3329#16), InvVal.vec (InvExpr.dup16 20159#16),
      InvVal.vec (InvExpr.slot 3 10), InvVal.vec (InvExpr.slot 3 3), InvVal.vec (InvExpr.slot 3 11),
      InvVal.vec
        ((((InvExpr.slot 2 30).sub (InvExpr.slot 2 26)).mul (InvExpr.dup16 13525#16)).sqdmulh
          (InvExpr.dup16 3329#16)),
      InvVal.vec ((InvExpr.slot 3 8).add (InvExpr.slot 3 0)), InvVal.vec (InvExpr.slot 3 9),
      InvVal.vec (((InvExpr.slot 2 30).sub (InvExpr.slot 2 26)).sqdmulh (InvExpr.dup16 1493#16)).sshr1,
      InvVal.vec ((InvExpr.slot 2 31).add (InvExpr.slot 2 27)),
      InvVal.vec (((InvExpr.slot 3 8).add (InvExpr.slot 3 0)).sqdmulh (InvExpr.dup16 20159#16)),
      InvVal.vec (InvExpr.slot 3 26), InvVal.vec (InvExpr.slot 3 15), InvVal.vec (InvExpr.slot 3 14), InvVal.s64 5,
      InvVal.s64 11, InvVal.s64 6, InvVal.s64 11, InvVal.c64 62209#64, InvVal.c64 3329#64,
      InvVal.s64 7, InvVal.s64 1, InvVal.uPtr 0]

private def invUMap315 : List (Nat × InvExpr) :=
  [(464, InvExpr.slot 3 29), (448, InvExpr.slot 3 28), (400, InvExpr.slot 3 25), (384, InvExpr.slot 3 24),
      (368, InvExpr.slot 3 23), (352, InvExpr.slot 3 22), (304, InvExpr.slot 3 19), (288, InvExpr.slot 3 18),
      (336, InvExpr.slot 3 21), (320, InvExpr.slot 3 20), (272, InvExpr.slot 3 17), (256, InvExpr.slot 3 16),
      (480, InvExpr.slot 1 30), (432, InvExpr.slot 1 27), (416, InvExpr.slot 1 26), (496, InvExpr.slot 1 31),
      (240, InvExpr.slot 1 15), (224, InvExpr.slot 1 14), (208, InvExpr.slot 1 13), (192, InvExpr.slot 1 12),
      (144, InvExpr.slot 1 9), (128, InvExpr.slot 1 8), (176, InvExpr.slot 1 11), (160, InvExpr.slot 1 10),
      (112, InvExpr.slot 1 7), (96, InvExpr.slot 1 6), (80, InvExpr.slot 1 5), (64, InvExpr.slot 1 4),
      (48, InvExpr.slot 1 3), (16, InvExpr.slot 1 1), (0, InvExpr.slot 1 0), (32, InvExpr.slot 1 2)]

private def invSpMap315 : List (Nat × InvExpr) :=
  [(144, InvExpr.slot 3 13), (160, InvExpr.slot 3 12), (256, InvExpr.slot 3 3), (368, InvExpr.slot 3 7),
      (352, InvExpr.slot 3 6), (272, InvExpr.slot 3 2), (336, InvExpr.slot 3 5), (384, InvExpr.slot 3 4),
      (224, InvExpr.slot 3 0), (304, InvExpr.slot 3 1), (48, InvExpr.slot 2 31), (128, InvExpr.slot 2 30),
      (240, InvExpr.slot 2 27), (80, InvExpr.slot 2 24), (320, InvExpr.slot 2 26), (96, InvExpr.slot 2 25),
      (0, InvExpr.slot 2 23), (64, InvExpr.slot 2 22), (112, InvExpr.slot 2 19), (32, InvExpr.slot 2 16),
      (16, InvExpr.slot 2 15), (288, InvExpr.slot 2 18), (176, InvExpr.slot 2 14), (192, InvExpr.slot 2 10),
      (208, InvExpr.slot 2 11)]

private def invArgs319 : List InvVal :=
  [InvVal.c64 20159#64, InvVal.c64 16#64, InvVal.s64 0, InvVal.s64 2, InvVal.s64 4,
      InvVal.s64 3, InvVal.s64 8, InvVal.s64 9, InvVal.c64 31498#64, InvVal.s64 10, InvVal.s128 0,
      InvVal.vec ((InvExpr.slot 4 18).add (InvExpr.slot 4 2)), InvVal.vec ((InvExpr.slot 4 19).add (InvExpr.slot 4 3)),
      InvVal.c64 64778#64, InvVal.c64 1441#64, InvVal.c64 55457#64,
      InvVal.s64 4,
      InvVal.vec
        ((((InvExpr.slot 4 16).add (InvExpr.slot 4 0)).sqdmulh (InvExpr.dup16 20159#16)).add
            (InvExpr.dup16 1024#16)).sshr11,
      InvVal.vec ((InvExpr.slot 4 16).add (InvExpr.slot 4 0)),
      InvVal.vec
        ((((InvExpr.slot 4 17).add (InvExpr.slot 4 1)).sqdmulh (InvExpr.dup16 20159#16)).add
            (InvExpr.dup16 1024#16)).sshr11,
      InvVal.vec ((InvExpr.slot 4 17).add (InvExpr.slot 4 1)), InvVal.vec (InvExpr.slot 4 30),
      InvVal.vec (InvExpr.dup16 62207#16), InvVal.vec (InvExpr.dup16 1024#16),
      InvVal.vec (InvExpr.dup16 3329#16), InvVal.vec (InvExpr.dup16 20159#16),
      InvVal.vec (InvExpr.dup16 64778#16),
      InvVal.vec
        ((((InvExpr.slot 4 16).sub (InvExpr.slot 4 0)).mul (InvExpr.dup16 31498#16)).sqdmulh
          (InvExpr.dup16 3329#16)),
      InvVal.vec (((InvExpr.slot 4 17).sub (InvExpr.slot 4 1)).sqdmulh (InvExpr.dup16 64778#16)),
      InvVal.vec (((InvExpr.slot 4 17).sub (InvExpr.slot 4 1)).mul (InvExpr.dup16 31498#16)),
      InvVal.vec (InvExpr.slot 4 19), InvVal.vec (InvExpr.slot 4 31),
      InvVal.vec (((InvExpr.slot 4 16).sub (InvExpr.slot 4 0)).sqdmulh (InvExpr.dup16 64778#16)),
      InvVal.vec (InvExpr.dup16 31498#16), InvVal.vec (InvExpr.slot 4 2), InvVal.vec (InvExpr.slot 4 3),
      InvVal.vec (InvExpr.slot 4 18), InvVal.s64 5, InvVal.s64 11, InvVal.s64 6, InvVal.s64 11,
      InvVal.c64 62209#64, InvVal.c64 3329#64, InvVal.s64 7, InvVal.s64 1, InvVal.uPtr 0]

private def invUMap319 : List (Nat × InvExpr) :=
  [(368, InvExpr.slot 4 23), (352, InvExpr.slot 4 22), (464, InvExpr.slot 4 29), (448, InvExpr.slot 4 28),
      (336, InvExpr.slot 4 21), (320, InvExpr.slot 4 20), (432, InvExpr.slot 4 27), (416, InvExpr.slot 4 26),
      (304, InvExpr.slot 4 19), (288, InvExpr.slot 4 18), (400, InvExpr.slot 4 25), (384, InvExpr.slot 4 24),
      (272, InvExpr.slot 4 17), (256, InvExpr.slot 4 16), (240, InvExpr.slot 4 15), (224, InvExpr.slot 4 14),
      (112, InvExpr.slot 4 7), (96, InvExpr.slot 4 6), (208, InvExpr.slot 4 13), (192, InvExpr.slot 4 12),
      (80, InvExpr.slot 4 5), (64, InvExpr.slot 4 4), (176, InvExpr.slot 4 11), (160, InvExpr.slot 4 10),
      (48, InvExpr.slot 4 3), (32, InvExpr.slot 4 2), (144, InvExpr.slot 4 9), (128, InvExpr.slot 4 8),
      (16, InvExpr.slot 4 1), (0, InvExpr.slot 4 0), (496, InvExpr.slot 3 31), (480, InvExpr.slot 3 30)]

private def invArgs322 : List InvVal :=
  [InvVal.c64 20159#64, InvVal.c64 16#64, InvVal.s64 0, InvVal.s64 2, InvVal.s64 4,
      InvVal.s64 3, InvVal.s64 8, InvVal.s64 9, InvVal.c64 31498#64, InvVal.s64 10, InvVal.s128 0,
      InvVal.vec (InvExpr.slot 5 0), InvVal.vec (InvExpr.slot 5 1), InvVal.c64 64778#64,
      InvVal.c64 1441#64, InvVal.c64 55457#64, InvVal.s64 4,
      InvVal.vec (((InvExpr.slot 4 30).sub (InvExpr.slot 4 14)).sqdmulh (InvExpr.dup16 64778#16)),
      InvVal.vec (InvExpr.slot 5 28), InvVal.vec (InvExpr.slot 5 29),
      InvVal.vec ((InvExpr.slot 4 30).add (InvExpr.slot 4 14)),
      InvVal.vec ((InvExpr.slot 4 31).add (InvExpr.slot 4 15)), InvVal.vec (InvExpr.dup16 62207#16),
      InvVal.vec (InvExpr.dup16 1024#16), InvVal.vec (InvExpr.dup16 3329#16),
      InvVal.vec (InvExpr.dup16 20159#16),
      InvVal.vec (((InvExpr.slot 4 31).sub (InvExpr.slot 4 15)).sqdmulh (InvExpr.dup16 64778#16)),
      InvVal.vec (((InvExpr.slot 4 30).sub (InvExpr.slot 4 14)).mul (InvExpr.dup16 31498#16)),
      InvVal.vec
        ((((InvExpr.slot 4 30).add (InvExpr.slot 4 14)).sqdmulh (InvExpr.dup16 20159#16)).add
            (InvExpr.dup16 1024#16)).sshr11,
      InvVal.vec
        ((((InvExpr.slot 4 31).add (InvExpr.slot 4 15)).sqdmulh (InvExpr.dup16 20159#16)).add
            (InvExpr.dup16 1024#16)).sshr11,
      InvVal.vec (((InvExpr.slot 4 31).sub (InvExpr.slot 4 15)).mul (InvExpr.dup16 31498#16)),
      InvVal.s64 5, InvVal.s64 11, InvVal.s64 6, InvVal.s64 11, InvVal.c64 62209#64,
      InvVal.c64 3329#64, InvVal.s64 7, InvVal.s64 1, InvVal.uPtr 0]

private def invUMap322 : List (Nat × InvExpr) :=
  [(208, InvExpr.slot 5 13), (192, InvExpr.slot 5 12), (432, InvExpr.slot 5 27), (416, InvExpr.slot 5 26),
      (176, InvExpr.slot 5 11), (160, InvExpr.slot 5 10), (400, InvExpr.slot 5 25), (384, InvExpr.slot 5 24),
      (144, InvExpr.slot 5 9), (128, InvExpr.slot 5 8), (368, InvExpr.slot 5 23), (352, InvExpr.slot 5 22),
      (112, InvExpr.slot 5 7), (96, InvExpr.slot 5 6), (336, InvExpr.slot 5 21), (320, InvExpr.slot 5 20),
      (80, InvExpr.slot 5 5), (64, InvExpr.slot 5 4), (304, InvExpr.slot 5 19), (288, InvExpr.slot 5 18),
      (48, InvExpr.slot 5 3), (32, InvExpr.slot 5 2), (272, InvExpr.slot 5 17), (256, InvExpr.slot 5 16),
      (16, InvExpr.slot 5 1), (0, InvExpr.slot 5 0), (496, InvExpr.slot 4 31), (480, InvExpr.slot 4 30),
      (464, InvExpr.slot 4 29), (448, InvExpr.slot 4 28), (240, InvExpr.slot 4 15), (224, InvExpr.slot 4 14)]

private def kyberDecForceNat {β : Type} (n : Nat) (k : Nat → β) : β :=
  match n with | 0 => k 0 | m + 1 => k (m + 1)

private theorem kyberDecForceNat_eq {β : Type} (n : Nat) (k : Nat → β) :
    kyberDecForceNat n k = k n := by
  cases n <;> rfl

private def kyberDecForceIdxTree {α β : Type} :
    ProofLib.Arm64.V4.IdxTree α → (ProofLib.Arm64.V4.IdxTree α → β) → β
  | .empty, k => k .empty
  | .leaf a, k => k (.leaf a)
  | .node s l r, k =>
      kyberDecForceNat s fun s' =>
        kyberDecForceIdxTree l fun l' =>
          kyberDecForceIdxTree r fun r' => k (.node s' l' r')

private theorem kyberDecForceIdxTree_eq {α β : Type} :
    ∀ (t : ProofLib.Arm64.V4.IdxTree α) (k : ProofLib.Arm64.V4.IdxTree α → β),
      kyberDecForceIdxTree t k = k t
  | .empty, _ => rfl
  | .leaf _, _ => rfl
  | .node s l r, k => by
      dsimp only [kyberDecForceIdxTree]
      rw [kyberDecForceNat_eq, kyberDecForceIdxTree_eq l, kyberDecForceIdxTree_eq r]

private def kyberDecBlkTree : ProofLib.Arm64.V4.IdxTree V4Block :=
  MlKemV5SymEngine.idxTreeOfList ((mlkemV5KyberDec_l1.blocks.drop 303).take 22)

private theorem kyberDecBlkTree_get? (i : Nat) (hLo : 303 ≤ i) (hHi : i < 325) :
    kyberDecBlkTree.get? (i - 303) = mlkemV5KyberDec_l1.blocks[i]? := by
  rw [kyberDecBlkTree, MlKemV5SymEngine.get?_idxTreeOfList,
    List.getElem?_take_of_lt (by omega), List.getElem?_drop, show 303 + (i - 303) = i by omega]

private structure InvChunk8 (α : Type) where
  a0 : α
  a1 : α
  a2 : α
  a3 : α
  a4 : α
  a5 : α
  a6 : α
  a7 : α

private def InvChunk8.get {α : Type} (c : InvChunk8 α) (k : Nat) : α :=
  match k with
  | 0 => c.a0 | 1 => c.a1 | 2 => c.a2 | 3 => c.a3
  | 4 => c.a4 | 5 => c.a5 | 6 => c.a6 | _ => c.a7

private def InvChunk8.set {α : Type} (c : InvChunk8 α) (k : Nat) (v : α) : InvChunk8 α :=
  match k with
  | 0 => { c with a0 := v } | 1 => { c with a1 := v }
  | 2 => { c with a2 := v } | 3 => { c with a3 := v }
  | 4 => { c with a4 := v } | 5 => { c with a5 := v }
  | 6 => { c with a6 := v } | _ => { c with a7 := v }

private theorem InvChunk8.get_set {α : Type} (c : InvChunk8 α) {i k : Nat} (hi : i < 8) (hk : k < 8) (v : α) :
    (c.set i v).get k = if k = i then v else c.get k := by
  match i, hi, k, hk with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _
  | 4, _, 4, _ | 5, _, 5, _ | 6, _, 6, _ | 7, _, 7, _ => rfl
  | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _ | 0, _, 6, _ | 0, _, 7, _
  | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _ | 1, _, 6, _ | 1, _, 7, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _ | 2, _, 6, _ | 2, _, 7, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 4, _ | 3, _, 5, _ | 3, _, 6, _ | 3, _, 7, _
  | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 5, _ | 4, _, 6, _ | 4, _, 7, _
  | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _ | 5, _, 4, _ | 5, _, 6, _ | 5, _, 7, _
  | 6, _, 0, _ | 6, _, 1, _ | 6, _, 2, _ | 6, _, 3, _ | 6, _, 4, _ | 6, _, 5, _ | 6, _, 7, _
  | 7, _, 0, _ | 7, _, 1, _ | 7, _, 2, _ | 7, _, 3, _ | 7, _, 4, _ | 7, _, 5, _ | 7, _, 6, _ => rfl

private def invChunksToList {α : Type} : List (InvChunk8 α) → List α
  | [] => []
  | c :: rest => c.a0 :: c.a1 :: c.a2 :: c.a3 :: c.a4 :: c.a5 :: c.a6 :: c.a7 :: invChunksToList rest

private def invChunksGetD {α : Type} (dflt : α) : List (InvChunk8 α) → Nat → Nat → α
  | [], _, _ => dflt
  | c :: _, 0, m => c.get m
  | _ :: rest, q + 1, m => invChunksGetD dflt rest q m

private theorem invChunksGetD_eq {α : Type} (dflt : α) :
    ∀ (cs : List (InvChunk8 α)) (j : Nat),
      invChunksGetD dflt cs (Nat.div j 8) (Nat.mod j 8) = (invChunksToList cs).getD j dflt
  | [], _ => by simp [invChunksGetD, invChunksToList]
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
        exact invChunksGetD_eq dflt rest k

private inductive InvChunkEnv (α : Type) where
  | c0 (r : List (InvChunk8 α))
  | c1 (a0 : α) (r : List (InvChunk8 α))
  | c2 (a0 a1 : α) (r : List (InvChunk8 α))
  | c3 (a0 a1 a2 : α) (r : List (InvChunk8 α))
  | c4 (a0 a1 a2 a3 : α) (r : List (InvChunk8 α))
  | c5 (a0 a1 a2 a3 a4 : α) (r : List (InvChunk8 α))
  | c6 (a0 a1 a2 a3 a4 a5 : α) (r : List (InvChunk8 α))
  | c7 (a0 a1 a2 a3 a4 a5 a6 : α) (r : List (InvChunk8 α))

private def InvChunkEnv.push {α : Type} (e : InvChunkEnv α) (v : α) : InvChunkEnv α :=
  match e with
  | .c0 r => .c1 v r
  | .c1 a0 r => .c2 v a0 r
  | .c2 a0 a1 r => .c3 v a0 a1 r
  | .c3 a0 a1 a2 r => .c4 v a0 a1 a2 r
  | .c4 a0 a1 a2 a3 r => .c5 v a0 a1 a2 a3 r
  | .c5 a0 a1 a2 a3 a4 r => .c6 v a0 a1 a2 a3 a4 r
  | .c6 a0 a1 a2 a3 a4 a5 r => .c7 v a0 a1 a2 a3 a4 a5 r
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => .c0 (⟨v, a0, a1, a2, a3, a4, a5, a6⟩ :: r)

private def InvChunkEnv.pushList {α : Type} (e : InvChunkEnv α) : List α → InvChunkEnv α
  | [] => e
  | v :: vs => pushList (e.push v) vs

private def InvChunkEnv.ofArgs {α : Type} (args : List α) : InvChunkEnv α :=
  (InvChunkEnv.c0 []).pushList args

private def InvChunkEnv.getD {α : Type} (e : InvChunkEnv α) (i : Nat) (dflt : α) : α :=
  match e with
  | .c0 r => invChunksGetD dflt r (Nat.div i 8) (Nat.mod i 8)
  | .c1 a0 r => match i with | 0 => a0 | j + 1 => invChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c2 a0 a1 r => match i with | 0 => a0 | 1 => a1 | j + 2 => invChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c3 a0 a1 a2 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | j + 3 => invChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c4 a0 a1 a2 a3 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | j + 4 => invChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c5 a0 a1 a2 a3 a4 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | j + 5 => invChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c6 a0 a1 a2 a3 a4 a5 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | j + 6 => invChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | j + 7 => invChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)

private def InvChunkEnv.toList {α : Type} : InvChunkEnv α → List α
  | .c0 r => invChunksToList r
  | .c1 a0 r => a0 :: invChunksToList r
  | .c2 a0 a1 r => a0 :: a1 :: invChunksToList r
  | .c3 a0 a1 a2 r => a0 :: a1 :: a2 :: invChunksToList r
  | .c4 a0 a1 a2 a3 r => a0 :: a1 :: a2 :: a3 :: invChunksToList r
  | .c5 a0 a1 a2 a3 a4 r => a0 :: a1 :: a2 :: a3 :: a4 :: invChunksToList r
  | .c6 a0 a1 a2 a3 a4 a5 r => a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: invChunksToList r
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: invChunksToList r

private theorem InvChunkEnv.toList_push {α : Type} (e : InvChunkEnv α) (v : α) :
    (e.push v).toList = v :: e.toList := by cases e <;> rfl

private theorem InvChunkEnv.toList_pushList {α : Type} :
    ∀ (e : InvChunkEnv α) (vs : List α), (e.pushList vs).toList = vs.reverse ++ e.toList
  | _, [] => rfl
  | e, v :: vs => by simp [InvChunkEnv.pushList, toList_pushList, toList_push]

private theorem InvChunkEnv.toList_ofArgs {α : Type} (args : List α) :
    (InvChunkEnv.ofArgs args).toList = args.reverse := by
  simpa [InvChunkEnv.ofArgs, InvChunkEnv.toList, invChunksToList] using
    InvChunkEnv.toList_pushList (InvChunkEnv.c0 []) args

private theorem InvChunkEnv.getD_eq {α : Type} (e : InvChunkEnv α) (i : Nat) (dflt : α) :
    e.getD i dflt = e.toList.getD i dflt := by
  cases e <;> dsimp only [InvChunkEnv.getD, InvChunkEnv.toList]
  · exact invChunksGetD_eq dflt _ i
  · rcases i with _ | j <;> first | rfl | exact invChunksGetD_eq dflt _ j
  · rcases i with _ | _ | j <;> first | rfl | exact invChunksGetD_eq dflt _ j
  · rcases i with _ | _ | _ | j <;> first | rfl | exact invChunksGetD_eq dflt _ j
  · rcases i with _ | _ | _ | _ | j <;> first | rfl | exact invChunksGetD_eq dflt _ j
  · rcases i with _ | _ | _ | _ | _ | j <;> first | rfl | exact invChunksGetD_eq dflt _ j
  · rcases i with _ | _ | _ | _ | _ | _ | j <;> first | rfl | exact invChunksGetD_eq dflt _ j
  · rcases i with _ | _ | _ | _ | _ | _ | _ | j <;> first | rfl | exact invChunksGetD_eq dflt _ j

private structure InvArr32 (α : Type) where
  g0 : InvChunk8 α
  g1 : InvChunk8 α
  g2 : InvChunk8 α
  g3 : InvChunk8 α

private def InvArr32.get {α : Type} (a : InvArr32 α) (k : Nat) : α :=
  match Nat.div k 8 with
  | 0 => a.g0.get (Nat.mod k 8)
  | 1 => a.g1.get (Nat.mod k 8)
  | 2 => a.g2.get (Nat.mod k 8)
  | _ => a.g3.get (Nat.mod k 8)

private def InvArr32.set {α : Type} (a : InvArr32 α) (k : Nat) (v : α) : InvArr32 α :=
  match Nat.div k 8 with
  | 0 => { a with g0 := a.g0.set (Nat.mod k 8) v }
  | 1 => { a with g1 := a.g1.set (Nat.mod k 8) v }
  | 2 => { a with g2 := a.g2.set (Nat.mod k 8) v }
  | _ => { a with g3 := a.g3.set (Nat.mod k 8) v }

private theorem InvArr32.get_set {α : Type} (a : InvArr32 α) {i k : Nat} (hi : i < 32) (hk : k < 32) (v : α) :
    (a.set i v).get k = if k = i then v else a.get k := by
  have hmi : Nat.mod i 8 < 8 := Nat.mod_lt i (by decide)
  have hmk : Nat.mod k 8 < 8 := Nat.mod_lt k (by decide)
  have hdi : Nat.div i 8 < 4 := by change i / 8 < 4; omega
  have hdk : Nat.div k 8 < 4 := by change k / 8 < 4; omega
  dsimp only [InvArr32.get, InvArr32.set]
  by_cases hEqD : Nat.div k 8 = Nat.div i 8
  · have hEqM : (k = i) ↔ (Nat.mod k 8 = Nat.mod i 8) := by
      change (k = i) ↔ (k % 8 = i % 8)
      have : k / 8 = i / 8 := hEqD
      omega
    rw [hEqD]
    rcases h : Nat.div i 8 with _ | _ | _ | _ | n
    · change (a.g0.set (Nat.mod i 8) v).get (Nat.mod k 8) = if k = i then v else a.g0.get (Nat.mod k 8)
      rw [InvChunk8.get_set _ hmi hmk]; simp only [hEqM]
    · change (a.g1.set (Nat.mod i 8) v).get (Nat.mod k 8) = if k = i then v else a.g1.get (Nat.mod k 8)
      rw [InvChunk8.get_set _ hmi hmk]; simp only [hEqM]
    · change (a.g2.set (Nat.mod i 8) v).get (Nat.mod k 8) = if k = i then v else a.g2.get (Nat.mod k 8)
      rw [InvChunk8.get_set _ hmi hmk]; simp only [hEqM]
    · change (a.g3.set (Nat.mod i 8) v).get (Nat.mod k 8) = if k = i then v else a.g3.get (Nat.mod k 8)
      rw [InvChunk8.get_set _ hmi hmk]; simp only [hEqM]
    · omega
  · have hNe : k ≠ i := fun h => hEqD (by rw [h])
    simp only [hNe, ↓reduceIte]
    rcases h1 : Nat.div i 8 with _ | _ | _ | _ | n <;>
    rcases h2 : Nat.div k 8 with _ | _ | _ | _ | m <;>
    first | rfl | omega

private def invInitUArr : InvArr32 InvExpr :=
  { g0 := ⟨.slot 0 0, .slot 0 1, .slot 0 2, .slot 0 3, .slot 0 4, .slot 0 5, .slot 0 6, .slot 0 7⟩,
    g1 := ⟨.slot 0 8, .slot 0 9, .slot 0 10, .slot 0 11, .slot 0 12, .slot 0 13, .slot 0 14, .slot 0 15⟩,
    g2 := ⟨.slot 0 16, .slot 0 17, .slot 0 18, .slot 0 19, .slot 0 20, .slot 0 21, .slot 0 22, .slot 0 23⟩,
    g3 := ⟨.slot 0 24, .slot 0 25, .slot 0 26, .slot 0 27, .slot 0 28, .slot 0 29, .slot 0 30, .slot 0 31⟩ }

private def invInitSpArr : InvArr32 (Option InvExpr) :=
  let c : InvChunk8 (Option InvExpr) := ⟨none, none, none, none, none, none, none, none⟩
  ⟨c, c, c, c⟩

private theorem invInitUArr_get {k : Nat} (hk : k < 32) :
    invInitUArr.get k = .slot 0 k := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _
  | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _
  | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ => rfl
  | _ + 32, hk => omega

private theorem invInitSpArr_get {k : Nat} (hk : k < 32) :
    invInitSpArr.get k = none := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _
  | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _
  | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ => rfl
  | _ + 32, hk => omega

private def strictInvExpr {β : Type} (e : InvExpr) (k : InvExpr → β) : β :=
  match e with
  | .slot s i => k (.slot s i)
  | .dup16 c => k (.dup16 c)
  | .add a b => k (.add a b)
  | .sub a b => k (.sub a b)
  | .mul a b => k (.mul a b)
  | .sqdmulh a b => k (.sqdmulh a b)
  | .mla d a b => k (.mla d a b)
  | .sshr1 a => k (.sshr1 a)
  | .sshr11 a => k (.sshr11 a)
  | .other v => k (.other v)

private def strictInvVal {β : Type} (v : InvVal) (k : InvVal → β) : β :=
  match v with
  | .c32 c => k (.c32 c)
  | .c64 c => k (.c64 c)
  | .s64 i => k (.s64 i)
  | .s128 i => k (.s128 i)
  | .uPtr o => k (.uPtr o)
  | .spPtr o => k (.spPtr o)
  | .vec e => strictInvExpr e fun e' => k (.vec e')

private def strictInvEnv {β : Type} (fe : InvChunkEnv InvVal) (k : InvChunkEnv InvVal → β) : β :=
  match fe with
  | .c0 r => k (.c0 r) | .c1 a0 r => k (.c1 a0 r)
  | .c2 a0 a1 r => k (.c2 a0 a1 r) | .c3 a0 a1 a2 r => k (.c3 a0 a1 a2 r)
  | .c4 a0 a1 a2 a3 r => k (.c4 a0 a1 a2 a3 r) | .c5 a0 a1 a2 a3 a4 r => k (.c5 a0 a1 a2 a3 a4 r)
  | .c6 a0 a1 a2 a3 a4 a5 r => k (.c6 a0 a1 a2 a3 a4 a5 r)
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => k (.c7 a0 a1 a2 a3 a4 a5 a6 r)

private theorem strictInvExpr_eq {β : Type} (e : InvExpr) (k : InvExpr → β) :
    strictInvExpr e k = k e := by cases e <;> rfl

private theorem strictInvVal_eq {β : Type} (v : InvVal) (k : InvVal → β) :
    strictInvVal v k = k v := by cases v <;> simp [strictInvVal, strictInvExpr_eq]

private def strictInvChunk8 {α β : Type} (c : InvChunk8 α) (k : InvChunk8 α → β) : β :=
  match c with | ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ => k ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩

private def strictInvArr32 {α β : Type} (a : InvArr32 α) (k : InvArr32 α → β) : β :=
  match a with
  | ⟨g0, g1, g2, g3⟩ =>
      strictInvChunk8 g0 fun g0' => strictInvChunk8 g1 fun g1' =>
        strictInvChunk8 g2 fun g2' => strictInvChunk8 g3 fun g3' => k ⟨g0', g1', g2', g3'⟩

private theorem strictInvChunk8_eq {α β : Type} (c : InvChunk8 α) (k : InvChunk8 α → β) :
    strictInvChunk8 c k = k c := by cases c; rfl

private theorem strictInvArr32_eq {α β : Type} (a : InvArr32 α) (k : InvArr32 α → β) :
    strictInvArr32 a k = k a := by cases a; simp [strictInvArr32, strictInvChunk8_eq]

private theorem strictInvEnv_eq {β : Type} (fe : InvChunkEnv InvVal) (k : InvChunkEnv InvVal → β) :
    strictInvEnv fe k = k fe := by cases fe <;> rfl

private theorem inv_land15_eq_mod16 (n : Nat) : Nat.land n 15 = n % 16 :=
  Nat.and_two_pow_sub_one_eq_mod n 4

private theorem inv_shr4_eq_div16 (n : Nat) : Nat.shiftRight n 4 = n / 16 :=
  Nat.shiftRight_eq_div_pow n 4

private def invEnvGetFast (fe : InvChunkEnv InvVal) (v : VarId) : InvVal :=
  fe.getD v (.c64 0#64)

private theorem invEnvGetFast_eq {fe : InvChunkEnv InvVal} {env : List InvVal}
    (hE : fe.toList = env) (v : VarId) : invEnvGetFast fe v = invEnvGet env v := by
  rw [← hE]; exact fe.getD_eq v (.c64 0#64)

private def stepInvOpFast (op : Op) (fe : InvChunkEnv InvVal)
    (uArr : InvArr32 InvExpr) (spArr : InvArr32 (Option InvExpr)) :
    Option (InvChunkEnv InvVal × InvArr32 InvExpr × InvArr32 (Option InvExpr)) :=
  match op with
  | .pure p argVars =>
      match stepInvPure p (argVars.map (invEnvGetFast fe)) with
      | some v => strictInvVal v fun v' => some (fe.push v', uArr, spArr)
      | none => none
  | .isaRaw id argVars =>
      match stepInvRaw id (argVars.map (invEnvGetFast fe)) with
      | some v => strictInvVal v fun v' => some (fe.push v', uArr, spArr)
      | none => none
  | .load .w128 addrVar =>
      match invEnvGetFast fe addrVar with
      | .uPtr off =>
          if Nat.beq (Nat.land off 15) 0 && Nat.ble (off + 16) 512 then
            some (fe.push (.vec (uArr.get (Nat.shiftRight off 4))), uArr, spArr)
          else none
      | .spPtr off =>
          if Nat.beq (Nat.land off 15) 0 && Nat.ble (off + 16) 400 then
            match spArr.get (Nat.shiftRight off 4) with
            | some e => some (fe.push (.vec e), uArr, spArr)
            | none => none
          else none
      | _ => none
  | .store .w128 addrVar valVar =>
      match invEnvGetFast fe addrVar, invEnvGetFast fe valVar with
      | .uPtr off, .vec e =>
          if Nat.beq (Nat.land off 15) 0 && Nat.ble (off + 16) 512 then
            some (fe, uArr.set (Nat.shiftRight off 4) e, spArr)
          else none
      | .spPtr off, .vec e =>
          if Nat.beq (Nat.land off 15) 0 && Nat.ble (off + 16) 400 then
            some (fe, uArr, spArr.set (Nat.shiftRight off 4) (some e))
          else none
      | _, _ => none
  | _ => none

private def stepInvOpsFast : List Op → InvChunkEnv InvVal →
    InvArr32 InvExpr → InvArr32 (Option InvExpr) →
    Option (InvChunkEnv InvVal × InvArr32 InvExpr × InvArr32 (Option InvExpr))
  | [], fe, uArr, spArr => some (fe, uArr, spArr)
  | op :: rest, fe, uArr, spArr =>
      match stepInvOpFast op fe uArr spArr with
      | none => none
      | some (fe', uArr', spArr') =>
          match op with
          | .store _ _ _ =>
              strictInvArr32 uArr' fun uArr'' =>
                strictInvArr32 spArr' fun spArr'' =>
                  stepInvOpsFast rest fe' uArr'' spArr''
          | _ =>
              strictInvEnv fe' fun fe'' => stepInvOpsFast rest fe'' uArr' spArr'

private def runInvChainFast (bt : ProofLib.Arm64.V4.IdxTree V4Block) : Nat → BlockId → List InvVal →
    InvArr32 InvExpr → InvArr32 (Option InvExpr) →
    Option (BlockId × List InvVal × InvArr32 InvExpr × InvArr32 (Option InvExpr))
  | 0, b, args, uArr, spArr => some (b, args, uArr, spArr)
  | n + 1, b, args, uArr, spArr =>
      if Nat.ble 303 b && Nat.blt b 325 then
        match bt.get? (b - 303) with
        | some blk =>
            match blk.term with
            | .br nb nextVars =>
                match stepInvOpsFast blk.ops (InvChunkEnv.ofArgs args) uArr spArr with
                | some (fe', uArr', spArr') =>
                    runInvChainFast bt n nb (nextVars.map (invEnvGetFast fe')) uArr' spArr'
                | none => none
            | _ => none
        | none => none
      else none

private def InvMemEquiv (uArr : InvArr32 InvExpr) (spArr : InvArr32 (Option InvExpr))
    (uMap spMap : List (Nat × InvExpr)) : Prop :=
  (∀ k < 32, uArr.get k = uLookup uMap (16 * k)) ∧
  (∀ k < 25, spArr.get k = lookupNat spMap (16 * k))

private theorem stepInvOpFast_sound {op : Op} {fe : InvChunkEnv InvVal} {env : List InvVal}
    {uArr : InvArr32 InvExpr} {spArr : InvArr32 (Option InvExpr)}
    {uMap spMap : List (Nat × InvExpr)}
    {fe' : InvChunkEnv InvVal} {uArr' : InvArr32 InvExpr} {spArr' : InvArr32 (Option InvExpr)}
    (hE : fe.toList = env) (hM : InvMemEquiv uArr spArr uMap spMap)
    (hStep : stepInvOpFast op fe uArr spArr = some (fe', uArr', spArr')) :
    ∃ env' uMap' spMap',
      stepInvOp op env uMap spMap = some (env', uMap', spMap') ∧
      fe'.toList = env' ∧ InvMemEquiv uArr' spArr' uMap' spMap' := by
  have hMap : ∀ vs : List VarId, vs.map (invEnvGetFast fe) = vs.map (invEnvGet env) :=
    fun vs => List.map_congr_left fun v _ => invEnvGetFast_eq hE v
  cases op with
  | pure p argVars =>
      simp only [stepInvOpFast, hMap] at hStep
      cases hP : stepInvPure p (argVars.map (invEnvGet env)) with
      | none => rw [hP] at hStep; cases hStep
      | some v =>
          rw [hP] at hStep; dsimp only at hStep; rw [strictInvVal_eq] at hStep; cases hStep
          exact ⟨v :: env, uMap, spMap, by simp [stepInvOp, hP], by rw [InvChunkEnv.toList_push, hE], hM⟩
  | isaRaw id argVars =>
      simp only [stepInvOpFast, hMap] at hStep
      cases hR : stepInvRaw id (argVars.map (invEnvGet env)) with
      | none => rw [hR] at hStep; cases hStep
      | some v =>
          rw [hR] at hStep; dsimp only at hStep; rw [strictInvVal_eq] at hStep; cases hStep
          exact ⟨v :: env, uMap, spMap, by simp [stepInvOp, hR], by rw [InvChunkEnv.toList_push, hE], hM⟩
  | load w addrVar =>
      cases w with
      | w128 =>
          simp only [stepInvOpFast, invEnvGetFast_eq hE] at hStep
          cases hA : invEnvGet env addrVar with
          | uPtr off =>
              rw [hA] at hStep; dsimp only at hStep
              cases hC : (Nat.beq (Nat.land off 15) 0 && Nat.ble (off + 16) 512) with
              | false => rw [hC] at hStep; cases hStep
              | true =>
                  simp only [hC, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep
                  rcases hStep with ⟨rfl, rfl, rfl⟩
                  have hC' : (Nat.beq (off % 16) 0 && Nat.ble (off + 16) 512) = true := by
                    simpa only [inv_land15_eq_mod16] using hC
                  have hMod : off % 16 = 0 := Nat.beq_eq.mp ((Bool.and_eq_true _ _).mp hC').1
                  have hLe : off + 16 ≤ 512 := Nat.ble_eq.mp ((Bool.and_eq_true _ _).mp hC').2
                  have hDivLt : off / 16 < 32 := by omega
                  have hMul : 16 * (off / 16) = off := by omega
                  have hGet : uArr.get (Nat.shiftRight off 4) = uLookup uMap off := by
                    rw [inv_shr4_eq_div16, hM.1 (off / 16) hDivLt, hMul]
                  exact ⟨.vec (uLookup uMap off) :: env, uMap, spMap,
                    by simp [stepInvOp, hA, hC'], by rw [InvChunkEnv.toList_push, hE, hGet], hM⟩
          | spPtr off =>
              rw [hA] at hStep; dsimp only at hStep
              cases hC : (Nat.beq (Nat.land off 15) 0 && Nat.ble (off + 16) 400) with
              | false => rw [hC] at hStep; cases hStep
              | true =>
                  simp only [hC, ↓reduceIte] at hStep
                  have hC' : (Nat.beq (off % 16) 0 && Nat.ble (off + 16) 400) = true := by
                    simpa only [inv_land15_eq_mod16] using hC
                  have hMod : off % 16 = 0 := Nat.beq_eq.mp ((Bool.and_eq_true _ _).mp hC').1
                  have hLe : off + 16 ≤ 400 := Nat.ble_eq.mp ((Bool.and_eq_true _ _).mp hC').2
                  have hDivLt : off / 16 < 25 := by omega
                  have hMul : 16 * (off / 16) = off := by omega
                  have hGet : spArr.get (Nat.shiftRight off 4) = lookupNat spMap off := by
                    rw [inv_shr4_eq_div16, hM.2 (off / 16) hDivLt, hMul]
                  rw [hGet] at hStep
                  cases hLk : lookupNat spMap off with
                  | none => rw [hLk] at hStep; cases hStep
                  | some e =>
                      rw [hLk] at hStep; cases hStep
                      exact ⟨.vec e :: env, uMap, spMap,
                        by simp [stepInvOp, hA, hC', hLk], by rw [InvChunkEnv.toList_push, hE], hM⟩
          | _ => rw [hA] at hStep; cases hStep
      | _ => cases hStep
  | store w addrVar valVar =>
      cases w with
      | w128 =>
          simp only [stepInvOpFast, invEnvGetFast_eq hE] at hStep
          cases hA : invEnvGet env addrVar <;> cases hV : invEnvGet env valVar <;>
            simp only [hA, hV] at hStep
          all_goals try cases hStep
          · rename_i off e
            cases hC : (Nat.beq (Nat.land off 15) 0 && Nat.ble (off + 16) 512) with
            | false => rw [hC] at hStep; cases hStep
            | true =>
                simp only [hC, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep
                rcases hStep with ⟨rfl, rfl, rfl⟩
                have hC' : (Nat.beq (off % 16) 0 && Nat.ble (off + 16) 512) = true := by
                  simpa only [inv_land15_eq_mod16] using hC
                have hMod : off % 16 = 0 := Nat.beq_eq.mp ((Bool.and_eq_true _ _).mp hC').1
                have hLe : off + 16 ≤ 512 := Nat.ble_eq.mp ((Bool.and_eq_true _ _).mp hC').2
                have hDivLt : off / 16 < 32 := by omega
                refine ⟨env, invMapSet uMap off e, spMap, by simp [stepInvOp, hA, hV, hC'], hE, ?_, hM.2⟩
                intro k hk
                rw [inv_shr4_eq_div16, InvArr32.get_set _ hDivLt hk]
                by_cases hEq : k = off / 16
                · subst hEq
                  have hMul : 16 * (off / 16) = off := by omega
                  simp [hMul, uLookup, lookupNat_invMapSet_self]
                · have hNe : 16 * k ≠ off := by omega
                  simp only [hEq, ↓reduceIte, uLookup, lookupNat_invMapSet_ne uMap e hNe]
                  exact hM.1 k hk
          · rename_i off e
            cases hC : (Nat.beq (Nat.land off 15) 0 && Nat.ble (off + 16) 400) with
            | false => rw [hC] at hStep; cases hStep
            | true =>
                simp only [hC, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep
                rcases hStep with ⟨rfl, rfl, rfl⟩
                have hC' : (Nat.beq (off % 16) 0 && Nat.ble (off + 16) 400) = true := by
                  simpa only [inv_land15_eq_mod16] using hC
                have hMod : off % 16 = 0 := Nat.beq_eq.mp ((Bool.and_eq_true _ _).mp hC').1
                have hLe : off + 16 ≤ 400 := Nat.ble_eq.mp ((Bool.and_eq_true _ _).mp hC').2
                have hDivLt : off / 16 < 25 := by omega
                refine ⟨env, uMap, invMapSet spMap off e, by simp [stepInvOp, hA, hV, hC'], hE, hM.1, ?_⟩
                intro k hk
                rw [inv_shr4_eq_div16, InvArr32.get_set _ (by omega) (by omega)]
                by_cases hEq : k = off / 16
                · subst hEq
                  have hMul : 16 * (off / 16) = off := by omega
                  simp [hMul, lookupNat_invMapSet_self]
                · have hNe : 16 * k ≠ off := by omega
                  simp only [hEq, ↓reduceIte, lookupNat_invMapSet_ne spMap e hNe]
                  exact hM.2 k hk
      | _ => cases hStep
  | _ => cases hStep

private theorem stepInvOpsFast_sound :
    ∀ (ops : List Op) {fe fe' : InvChunkEnv InvVal} {env : List InvVal}
      {uArr uArr' : InvArr32 InvExpr} {spArr spArr' : InvArr32 (Option InvExpr)}
      {uMap spMap : List (Nat × InvExpr)},
      fe.toList = env → InvMemEquiv uArr spArr uMap spMap →
      stepInvOpsFast ops fe uArr spArr = some (fe', uArr', spArr') →
      ∃ env' uMap' spMap',
        stepInvOps ops env uMap spMap = some (env', uMap', spMap') ∧
        fe'.toList = env' ∧ InvMemEquiv uArr' spArr' uMap' spMap'
  | [], _, _, _, _, _, _, _, _, _, hE, hM, hStep => by
      cases hStep; exact ⟨_, _, _, rfl, hE, hM⟩
  | op :: rest, fe, fe', env, uArr, uArr', spArr, spArr', uMap, spMap, hE, hM, hStep => by
      simp only [stepInvOpsFast] at hStep
      cases h1 : stepInvOpFast op fe uArr spArr with
      | none => rw [h1] at hStep; cases hStep
      | some p =>
          rcases p with ⟨fe1, u1, sp1⟩
          rw [h1] at hStep; dsimp only at hStep
          have hStep' : stepInvOpsFast rest fe1 u1 sp1 = some (fe', uArr', spArr') := by
            cases op <;> simp only [strictInvEnv_eq, strictInvArr32_eq] at hStep <;> exact hStep
          obtain ⟨env1, uMap1, spMap1, hO1, hE1, hM1⟩ := stepInvOpFast_sound hE hM h1
          obtain ⟨env2, uMap2, spMap2, hO2, hE2, hM2⟩ := stepInvOpsFast_sound rest hE1 hM1 hStep'
          refine ⟨env2, uMap2, spMap2, ?_, hE2, hM2⟩
          simp only [stepInvOps, hO1]
          cases op <;> simp only [strictInvHead_eq, strictInvMap_eq] <;> exact hO2

private theorem runInvChainFast_sound (bt : ProofLib.Arm64.V4.IdxTree V4Block)
    (hBt : ∀ b, 303 ≤ b → b < 325 → bt.get? (b - 303) = mlkemV5KyberDec_l1.blocks[b]?) :
    ∀ (n : Nat) {b bEnd : BlockId} {args argsEnd : List InvVal}
      {uArr uArr' : InvArr32 InvExpr} {spArr spArr' : InvArr32 (Option InvExpr)}
      {uMap spMap : List (Nat × InvExpr)},
      InvMemEquiv uArr spArr uMap spMap →
      runInvChainFast bt n b args uArr spArr = some (bEnd, argsEnd, uArr', spArr') →
      ∃ uMapEnd spMapEnd,
        runInvChain mlkemV5KyberDec_l1 n b args uMap spMap = some (bEnd, argsEnd, uMapEnd, spMapEnd) ∧
        InvMemEquiv uArr' spArr' uMapEnd spMapEnd
  | 0, _, _, _, _, _, _, _, _, _, _, hM, hRun => by
      cases hRun; exact ⟨_, _, rfl, hM⟩
  | n + 1, b, bEnd, args, argsEnd, uArr, uArr', spArr, spArr', uMap, spMap, hM, hRun => by
      simp only [runInvChainFast] at hRun
      split at hRun
      · rename_i hRng
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hRng
        rw [hBt b hRng.1 hRng.2] at hRun
        cases hBlk : mlkemV5KyberDec_l1.blocks[b]? with
        | none => rw [hBlk] at hRun; cases hRun
        | some blk =>
            rw [hBlk] at hRun; dsimp only at hRun
            cases hTerm : blk.term with
            | br nb nextVars =>
                rw [hTerm] at hRun; dsimp only at hRun
                cases hOps : stepInvOpsFast blk.ops (InvChunkEnv.ofArgs args) uArr spArr with
                | none => rw [hOps] at hRun; cases hRun
                | some p =>
                    rcases p with ⟨fe1, u1, sp1⟩
                    rw [hOps] at hRun; dsimp only at hRun
                    obtain ⟨env1, uMap1, spMap1, hO1, hE1, hM1⟩ :=
                      stepInvOpsFast_sound blk.ops (InvChunkEnv.toList_ofArgs args) hM hOps
                    have hMap : nextVars.map (invEnvGetFast fe1) = nextVars.map (invEnvGet env1) :=
                      List.map_congr_left fun v _ => invEnvGetFast_eq hE1 v
                    rw [hMap] at hRun
                    obtain ⟨uMapEnd, spMapEnd, hRest, hMEnd⟩ := runInvChainFast_sound bt hBt n hM1 hRun
                    exact ⟨uMapEnd, spMapEnd, by simp only [runInvChain, hBlk, hTerm, hO1]; exact hRest, hMEnd⟩
            | _ => rw [hTerm] at hRun; cases hRun
      · cases hRun

private def checkU32Fast (uArr : InvArr32 InvExpr) : Nat → Bool
  | 0 => true
  | n + 1 => (uArr.get n).beq (.slot 6 n) && checkU32Fast uArr n

private theorem checkU32Fast_sound (uArr : InvArr32 InvExpr) :
    ∀ n, checkU32Fast uArr n = true → ∀ k < n, uArr.get k = .slot 6 k
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, h, k, hk => by
      simp only [checkU32Fast, Bool.and_eq_true] at h
      by_cases he : k = n
      · subst he; exact InvExpr.beq_sound h.1
      · exact checkU32Fast_sound uArr n h.2 k (by omega)

private def checkInvChainFastAll (bt : ProofLib.Arm64.V4.IdxTree V4Block) : Bool :=
  match runInvChainFast bt 22 303 b303InvArgs invInitUArr invInitSpArr with
  | some (b', args', uArr', _) =>
      Nat.beq b' 325 && listInvValBeq args' b325InvArgs && checkU32Fast uArr' 32
  | none => false

private theorem invChain_303_325_fast_chk :
    checkInvChainFastAll kyberDecBlkTree = true := by
  have h : kyberDecForceIdxTree kyberDecBlkTree checkInvChainFastAll = true := by
    rfl_kernel
  rw [kyberDecForceIdxTree_eq] at h
  exact h

private theorem runInvChain_of_checkInvChainFastAll (bt : ProofLib.Arm64.V4.IdxTree V4Block)
    (hBt : ∀ b, 303 ≤ b → b < 325 → bt.get? (b - 303) = mlkemV5KyberDec_l1.blocks[b]?)
    (hChk : checkInvChainFastAll bt = true) :
    ∃ uMapEnd spMapEnd,
      runInvChain mlkemV5KyberDec_l1 22 303 b303InvArgs [] [] =
        some (325, b325InvArgs, uMapEnd, spMapEnd) ∧
      ∀ k < 32, uLookup uMapEnd (16 * k) = .slot 6 k := by
  unfold checkInvChainFastAll at hChk
  cases hRun : runInvChainFast bt 22 303 b303InvArgs invInitUArr invInitSpArr with
  | none => rw [hRun] at hChk; cases hChk
  | some res =>
      rcases res with ⟨b', args', uArr', spArr'⟩
      rw [hRun] at hChk
      simp only [Bool.and_eq_true, Nat.beq_eq] at hChk
      rcases hChk with ⟨⟨rfl, hA⟩, hU⟩
      rw [listInvValBeq_sound hA] at hRun
      have hM0 : InvMemEquiv invInitUArr invInitSpArr [] [] :=
        ⟨fun k hk => by rw [invInitUArr_get hk]; simp [uLookup, lookupNat, show 16 * k / 16 = k by omega],
         fun k hk => by rw [invInitSpArr_get (by omega)]; rfl⟩
      obtain ⟨uMapEnd, spMapEnd, hSlow, hMEnd⟩ := runInvChainFast_sound bt hBt 22 hM0 hRun
      refine ⟨uMapEnd, spMapEnd, hSlow, fun k hk => ?_⟩
      rw [← hMEnd.1 k hk]
      exact checkU32Fast_sound uArr' 32 hU k hk

private theorem runInvChain_303_325 :
    ∃ uMapEnd spMapEnd,
      runInvChain mlkemV5KyberDec_l1 22 303 b303InvArgs [] [] =
        some (325, b325InvArgs, uMapEnd, spMapEnd) ∧
      ∀ k < 32, uLookup uMapEnd (16 * k) = .slot 6 k :=
  runInvChain_of_checkInvChainFastAll kyberDecBlkTree kyberDecBlkTree_get? invChain_303_325_fast_chk

private theorem b303_to_b325_bufReaches {Stop : StepOutcome → BufMem → Prop}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {x2 x5 x8 x10 x11 x12 x13 x14 x18 x19 x20 x29 uBase spBase : BitVec 64}
    {v0 : BitVec 128} {rs : RegEnv} {s0 : Vec32}
    {uBs spBs : List (BitVec 8)}
    (hSp : spBase = ab 0 + 2160#64)
    (hULen : uBs.length = 512) (hSpLen : spBs.length = 400)
    (hU0 : ∀ k < 32, (uBs.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (vec32Get s0 k)))
    (hNext : ∀ uBs' spBs' : List (BitVec 8),
      uBs'.length = 512 → spBs'.length = 400 →
      (∀ k < 32, (uBs'.drop (16 * k)).take 16 =
        Val.encodeLE .w128 (.v128 (vec32Get (invUnrolledVec32 s0) k))) →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        325
        [ .int .w64 20159#64, .int .w64 16#64, .int .w64 x2, .int .w64 x8, .int .w64 x11,
          .int .w64 x10, .int .w64 x19, .int .w64 x20, .int .w64 31498#64, .int .w64 x29,
          .v128 v0, .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64, .int .w64 x11,
          .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16), .v128 (dup8x16 20159#16),
          .v128 (dup8x16 62207#16), .int .w64 x12, .int .w64 x13, .int .w64 x14,
          .int .w64 x13, .int .w64 62209#64, .int .w64 3329#64, .int .w64 x18, .int .w64 x5 ]
        rs [.init uBase .full uBs', .init spBase .full spBs'] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      303
      [ .int .w64 20159#64, .int .w64 x2, .int .w64 x8, .int .w64 x10, .int .w64 x19,
        .int .w64 x20, .int .w64 31498#64, .int .w64 x29, .v128 v0, .int .w64 64778#64,
        .int .w64 1441#64, .int .w64 55457#64, .int .w64 x11,
        .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16), .v128 (dup8x16 20159#16),
        .int .w64 x12, .int .w64 x13, .int .w64 x14, .int .w64 62209#64, .int .w64 3329#64,
        .int .w64 x18, .int .w64 x5, .int .w64 uBase ]
      rs [.init uBase .full uBs, .init spBase .full spBs] arm64BufRawSem := by
  let s64Env : Nat → BitVec 64
    | 0 => x2 | 1 => x5 | 2 => x8 | 3 => x10 | 4 => x11 | 5 => x12
    | 6 => x14 | 7 => x18 | 8 => x19 | 9 => x20 | 10 => x29 | _ => x13
  let s128Env : Nat → BitVec 128 := fun _ => v0
  rcases runInvChain_303_325 with ⟨uMapEnd, spMapEnd, hRun, hUEnd⟩
  have hM0 : InvMemMatches uBase spBase s0 [] [] [.init uBase .full uBs, .init spBase .full spBs] := by
    refine ⟨uBs, spBs, rfl, hULen, hSpLen, ?_, fun _ _ h => by cases h⟩
    intro k hk
    simpa [uLookup, lookupNat, InvExpr.eval, invStageVec, Nat.mul_div_right k (by decide : 0 < 16)]
      using hU0 k hk
  have hMain := bufReaches_runInvChain (s64Env := s64Env) (s128Env := s128Env)
    (uBase := uBase) (spBase := spBase) (s0 := s0) hSp 22 hRun hM0 fun m' hM' => by
      rcases hM' with ⟨uBs', spBs', rfl, hULen', hSpLen', hU', _⟩
      have hUFin : ∀ k < 32, (uBs'.drop (16 * k)).take 16 =
          Val.encodeLE .w128 (.v128 (vec32Get (invUnrolledVec32 s0) k)) := by
        intro k hk
        have hk' := hU' k hk
        rw [hUEnd k hk] at hk'
        exact hk'
      simpa [b325InvArgs, InvVal.eval, InvExpr.eval, s64Env, s128Env] using
        hNext uBs' spBs' hULen' hSpLen' hUFin
  simpa [b303InvArgs, InvVal.eval, InvExpr.eval, s64Env, s128Env, BitVec.add_zero] using hMain

/-! ### Section 3: Slice-Aware Symbolic Stepping & Byte-Slice Helpers -/

private def lookupSlice (slices : List (Nat × Nat × Nat)) (off : Nat) : Option SymVal :=
  match slices with
  | [] => none
  | (start, len, bufIdx) :: rest =>
      if Nat.ble start off && Nat.ble off (start + len) then
        some (.ptr bufIdx (off - start))
      else lookupSlice rest off

private theorem lookupSlice_sound {ab : AllocaId → BitVec 64} {bases : Nat → BitVec 64}
    (slices : List (Nat × Nat × Nat))
    (hSlices : ∀ s l i, (s, l, i) ∈ slices → bases i = ab 0 + BitVec.ofNat 64 s)
    {off : Nat} {sv : SymVal} (h : lookupSlice slices off = some sv) :
    sv.eval bases = .int .w64 (ab 0 + BitVec.ofNat 64 off) := by
  induction slices with
  | nil => cases h
  | cons entry rest ih =>
      rcases entry with ⟨start, len, bufIdx⟩
      simp only [lookupSlice] at h
      by_cases hC : (Nat.ble start off && Nat.ble off (start + len)) = true
      · simp only [hC, ↓reduceIte, Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, Nat.ble_eq] at hC
        have hB := hSlices start len bufIdx (List.mem_cons_self ..)
        have hPtr : (SymVal.ptr bufIdx (off - start)).eval bases =
            .int .w64 (bases bufIdx + BitVec.ofNat 64 (off - start)) := by
          cases hd : off - start with
          | zero => simp [SymVal.eval]
          | succ _ => rfl
        rw [hPtr, hB, BitVec.add_assoc, ← BitVec.ofNat_add, show start + (off - start) = off by omega]
      · simp only [hC, Bool.false_eq_true, ↓reduceIte] at h
        exact ih (fun s l i hm => hSlices s l i (List.mem_cons_of_mem _ hm)) h

private def stepSliceOp (slices : List (Nat × Nat × Nat))
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (op : Op) (senv : List SymVal) (sbufs : List SymBuf) :
    Option (List SymVal × List SymBuf) :=
  match op with
  | .pure (.allocaAddr 0 (.ofNat off)) [] =>
      match lookupSlice slices off with
      | some sv => some (sv :: senv, sbufs)
      | none => stepMlKemOp symMap allocaMap op senv sbufs
  | _ => stepMlKemOp symMap allocaMap op senv sbufs

private def stepSliceOpsFast (slices : List (Nat × Nat × Nat))
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal) :
    List Op → List SymVal → List SymBuf → Option (List SymVal × List SymBuf)
  | [], senv, sbufs => some (senv, sbufs)
  | op :: rest, senv, sbufs =>
      match stepSliceOp slices symMap allocaMap op senv sbufs with
      | none => none
      | some (senv', sbufs') =>
          match op with
          | .store _ _ _ =>
              strictSymBufs sbufs' fun sbufs'' =>
                stepSliceOpsFast slices symMap allocaMap rest senv' sbufs''
          | _ =>
              strictHead senv' fun senv'' =>
                stepSliceOpsFast slices symMap allocaMap rest senv'' sbufs'

private theorem strictHead_val_eq {β : Type} (senv : List SymVal) (k : List SymVal → β) :
    strictHead senv k = k senv := by
  cases senv with | nil => rfl | cons v _ => cases v <;> rfl

private theorem strictList_val_eq {α β : Type} (l : List α) (k : List α → β) :
    MlKemV5BufSim.strictList l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih => simp [MlKemV5BufSim.strictList, ih]

private theorem strictSymBufs_val_eq {β : Type} (sbufs : List SymBuf) (k : List SymBuf → β) :
    strictSymBufs sbufs k = k sbufs := by
  induction sbufs generalizing k with
  | nil => rfl
  | cons sb rest ih =>
      simp only [strictSymBufs, strictSymBuf, strictList_val_eq, ih]

private theorem stepSliceOp_preserves_bases {slices : List (Nat × Nat × Nat)}
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {op : Op} {senv senv' : List SymVal} {sbufs sbufs' : List SymBuf} {bases : Nat → BitVec 64}
    (hStep : stepSliceOp slices symMap allocaMap op senv sbufs = some (senv', sbufs'))
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i) :
    ∀ i sb, sbufs'[i]? = some sb → sb.base = bases i := by
  unfold stepSliceOp at hStep
  split at hStep
  · split at hStep
    · cases hStep; exact hBases
    · exact stepMlKemOp_preserves_bases hStep hBases
  · exact stepMlKemOp_preserves_bases hStep hBases

private theorem bufFuncMReaches_of_stepSliceOpsFast {α : Type}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {bases : Nat → BitVec 64} {slices : List (Nat × Nat × Nat)}
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    (hSlices : ∀ s l i, (s, l, i) ∈ slices → bases i = ab 0 + BitVec.ofNat 64 s)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot)) :
    ∀ (ops : List Op) {rest : List PromotedOp} {senv senv' : List SymVal}
      {sbufs sbufs' : List SymBuf} {regs : RegEnv}
      {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop} {m : BufMem},
      (∀ i sb, sbufs[i]? = some sb → sb.base = bases i) →
      stepSliceOpsFast slices symMap allocaMap ops senv sbufs = some (senv', sbufs') →
      SymBufsMatch sbufs m →
      (∀ m', SymBufsMatch sbufs' m' →
        BufFuncMReaches m'
          (evalPromotedOps symAddr ab tls rest (senv'.map (SymVal.eval bases)) regs k)
          Q arm64BufRawSem) →
      BufFuncMReaches m
        (evalPromotedOps symAddr ab tls (ops.map .orig ++ rest)
          (senv.map (SymVal.eval bases)) regs k)
        Q arm64BufRawSem
  | [], _, _, _, _, _, _, _, _, _, _, hStep, hM, hCont => by
      simp only [stepSliceOpsFast, Option.some.injEq, Prod.mk.injEq] at hStep
      rcases hStep with ⟨rfl, rfl⟩
      exact hCont _ hM
  | op :: ops', rest, senv, senv', sbufs, sbufs', regs, k, Q, m, hBases, hStep, hM, hCont => by
      simp only [stepSliceOpsFast] at hStep
      cases h1 : stepSliceOp slices symMap allocaMap op senv sbufs with
      | none => rw [h1] at hStep; cases hStep
      | some st1 =>
          rcases st1 with ⟨senv1, sbufs1⟩
          rw [h1] at hStep; dsimp only at hStep
          have hRest : stepSliceOpsFast slices symMap allocaMap ops' senv1 sbufs1 = some (senv', sbufs') := by
            cases op <;> simpa [strictHead_val_eq, strictSymBufs_val_eq] using hStep
          have hBases1 := stepSliceOp_preserves_bases h1 hBases
          simp only [List.map_cons, List.cons_append]
          have hStep1 : ∀ m1, SymBufsMatch sbufs1 m1 →
              BufFuncMReaches m1
                (evalPromotedOps symAddr ab tls (ops'.map .orig ++ rest)
                  (senv1.map (SymVal.eval bases)) regs k)
                Q arm64BufRawSem :=
            fun m1 hM1 => bufFuncMReaches_of_stepSliceOpsFast hSlices hSym hAlloca
              ops' hBases1 hRest hM1 hCont
          have hFall : stepMlKemOp symMap allocaMap op senv sbufs = some (senv1, sbufs1) →
              BufFuncMReaches m
                (evalPromotedOps symAddr ab tls (.orig op :: (ops'.map .orig ++ rest))
                  (senv.map (SymVal.eval bases)) regs k)
                Q arm64BufRawSem := fun hEq =>
            bufFuncMReaches_of_stepMlKemOps (ops := [op]) hBases hSym hAlloca
              (by simp only [stepMlKemOps, hEq, Option.bind_some]) hM hStep1
          cases op with
          | pure p argVars =>
              cases p with
              | allocaAddr slot off =>
                  cases slot with
                  | zero =>
                      cases off with
                      | ofNat n =>
                          cases argVars with
                          | nil =>
                              simp only [stepSliceOp] at h1
                              cases hLk : lookupSlice slices n with
                              | some sv =>
                                  rw [hLk] at h1
                                  simp only [Option.some.injEq, Prod.mk.injEq] at h1
                                  rcases h1 with ⟨rfl, rfl⟩
                                  simp only [evalPromotedOps, evalCorePureOp]
                                  have hEv := lookupSlice_sound slices hSlices hLk
                                  rw [show Int.ofNat n = (n : Int) from rfl, BitVec.ofInt_natCast]
                                  have hM1 := hStep1 m hM
                                  simpa [List.map_cons, hEv] using hM1
                              | none => rw [hLk] at h1; exact hFall h1
                          | cons _ _ => exact hFall h1
                      | negSucc _ => exact hFall h1
                  | succ _ => exact hFall h1
              | _ => exact hFall h1
          | _ => exact hFall h1

private theorem bufReaches_br_of_stepSliceOpsFast {fn : V4Fn} {Stop : StepOutcome → BufMem → Prop}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {bases : Nat → BitVec 64} {slices : List (Nat × Nat × Nat)}
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {b nextBlk : BlockId} {blk : V4Block} {nextArgs : List VarId}
    {sargs senv' : List SymVal} {sbufs sbufs' : List SymBuf} {rs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[b]? = some blk) (hTerm : blk.term = .br nextBlk nextArgs)
    (hSlices : ∀ s l i, (s, l, i) ∈ slices → bases i = ab 0 + BitVec.ofNat 64 s)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepSliceOpsFast slices symMap allocaMap blk.ops sargs.reverse sbufs = some (senv', sbufs'))
    (hMatch : SymBufsMatch sbufs m)
    (hNext : ∀ m', SymBufsMatch sbufs' m' →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop
        nextBlk ((nextArgs.map (symEnvGet senv')).map (SymVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop
      b (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem := by
  have hPOps : (promoteBlock Mem2RegPlan.empty b blk).ops = blk.ops.map .orig ++ [] := by
    simp [promoteBlock, promoteOps_empty]
  refine BufReaches.step_blk_eq hBlk hPOps ?_
  rw [← List.map_reverse]
  refine bufFuncMReaches_of_stepSliceOpsFast hSlices hSym hAlloca blk.ops hBases hStep hMatch fun m' hM' => ?_
  simp only [evalPromotedOps, hTerm, evalPromotedTerm, envGetList_map_symVal]
  exact BufFuncMReaches.ret (hNext m' hM')

private theorem bufReaches_condBr_of_stepSliceOpsFast {fn : V4Fn} {Stop : StepOutcome → BufMem → Prop}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {bases : Nat → BitVec 64} {slices : List (Nat × Nat × Nat)}
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {b tb eb : BlockId} {blk : V4Block} {condVar : VarId} {tArgs eArgs : List VarId} {cond : Bool}
    {sargs senv' : List SymVal} {sbufs sbufs' : List SymBuf} {rs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[b]? = some blk) (hTerm : blk.term = .condBr condVar tb tArgs eb eArgs)
    (hSlices : ∀ s l i, (s, l, i) ∈ slices → bases i = ab 0 + BitVec.ofNat 64 s)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepSliceOpsFast slices symMap allocaMap blk.ops sargs.reverse sbufs = some (senv', sbufs'))
    (hCond : (symEnvGet senv' condVar).eval bases = .bool cond)
    (hMatch : SymBufsMatch sbufs m)
    (hNext : ∀ m', SymBufsMatch sbufs' m' →
      if cond then
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop
          tb ((tArgs.map (symEnvGet senv')).map (SymVal.eval bases)) rs m' arm64BufRawSem
      else
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop
          eb ((eArgs.map (symEnvGet senv')).map (SymVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop
      b (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem := by
  have hPOps : (promoteBlock Mem2RegPlan.empty b blk).ops = blk.ops.map .orig ++ [] := by
    simp [promoteBlock, promoteOps_empty]
  refine BufReaches.step_blk_eq hBlk hPOps ?_
  rw [← List.map_reverse]
  refine bufFuncMReaches_of_stepSliceOpsFast hSlices hSym hAlloca blk.ops hBases hStep hMatch fun m' hM' => ?_
  simp only [evalPromotedOps, hTerm, evalPromotedTerm, envGet_map_symVal, hCond, envGetList_map_symVal]
  cases cond
  · exact BufFuncMReaches.ret (hNext m' hM')
  · exact BufFuncMReaches.ret (hNext m' hM')

private theorem arm64WpFuncM_of_stepSliceOpsFast {α : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {bases : Nat → BitVec 64} {slices : List (Nat × Nat × Nat)}
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {ops : List Op} {rest : List PromotedOp} {senv senv' : List SymVal}
    {sbufs sbufs' : List SymBuf} {m : BufMem} {F : SepProp} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α}
    (hSlices : ∀ s l i, (s, l, i) ∈ slices → bases i = ab 0 + BitVec.ofNat 64 s)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepSliceOpsFast slices symMap allocaMap ops senv sbufs = some (senv', sbufs'))
    (hMatch : SymBufsMatch sbufs m)
    (hCont : ∀ m', SymBufsMatch sbufs' m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (senv'.map (SymVal.eval bases)) regs k)) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest)
          (senv.map (SymVal.eval bases)) regs k) := by
  rw [evalPromotedOps_append_bind]
  have hBuf : BufFuncMReaches m
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ [])
        (senv.map (SymVal.eval bases)) regs (fun e r => .ret (e, r)))
      (fun p m' => p = (senv'.map (SymVal.eval bases), regs) ∧ SymBufsMatch sbufs' m')
      arm64BufRawSem :=
    bufFuncMReaches_of_stepSliceOpsFast hSlices hSym hAlloca ops hBases hStep hMatch fun m' hM' =>
      BufFuncMReaches.ret ⟨rfl, hM'⟩
  rw [List.append_nil] at hBuf
  unfold arm64WpFuncM
  rw [wpFuncM_bind arm64V4Arch envCtx cfg]
  refine wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o) hBuf ?_
  intro p m' ⟨hp, hM'⟩
  subst hp
  exact hCont m' hM'

private theorem evalPromotedOps_call {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {rest : List PromotedOp} {env : List Val} {regs : RegEnv} {k : List Val → RegEnv → FuncM α} :
    evalPromotedOps symAddr ab tls (.orig (.call sym cc argVars) :: rest) env regs k =
      .call sym cc (envGetList env argVars) (fun rets =>
        evalPromotedOps symAddr ab tls rest (rets.reverse ++ env) regs k) := rfl

private theorem arm64WpFuncM_preserveLow64 {α : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {argVars : List VarId} {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α} {P : SepProp} {v : BitVec 128}
    (hIns : envGetList env argVars = [.v128 v])
    (hCont : ∀ v' : BitVec 128, v'.truncate 64 = v.truncate 64 →
      P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (.v128 v' :: env) regs k)) :
    P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (.orig (.isaRaw 280 argVars) :: rest) env regs k) := by
  have hSplit : (.orig (.isaRaw 280 argVars) :: rest) = ([.isaRaw 280 argVars].map .orig ++ rest) := rfl
  rw [hSplit, evalPromotedOps_append_bind]
  have hBuf : BufFuncMReaches []
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (.orig (.isaRaw 0x118 argVars) :: [])
        env regs (fun e r => .ret (e, r)))
      (fun p m' => m' = [] ∧ ∃ v' : BitVec 128, v'.truncate 64 = v.truncate 64 ∧ p = (.v128 v' :: env, regs))
      arm64BufRawSem :=
    buf_step_isaRaw_preserveLow64 hIns fun v' hv' => BufFuncMReaches.ret ⟨rfl, v', hv', rfl⟩
  have hEmp : P ⊢ (interpBufMem arm64V4Arch.logic [] ∗ P) := by
    change P ⊢ (emp ∗ P); rw [emp_sepConj]; exact Entails.refl _
  refine Entails.trans hEmp ?_
  unfold arm64WpFuncM
  rw [wpFuncM_bind arm64V4Arch envCtx cfg]
  refine wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o) hBuf ?_
  intro p m' ⟨hm, v', hv', hp⟩
  subst hm; subst hp
  refine Entails.trans ?_ (hCont v' hv')
  change (emp ∗ P) ⊢ P; rw [emp_sepConj]; exact Entails.refl _

/-! ### Section 3B: Byte-Slice, Chunk16, and `BufCell` Helpers -/

private theorem decodeLE_w128_eq_word128 (bs : List (BitVec 8)) :
    Val.decodeLE .w128 bs = .v128 (word128OfBytesLE bs 0) := rfl

private theorem decodeLE_w64_eq_word64 (bs : List (BitVec 8)) :
    Val.decodeLE .w64 bs = .int .w64 (word64OfBytesLE bs 0) := rfl

private theorem decodeLE_w32_eq_word32 (bs : List (BitVec 8)) :
    Val.decodeLE .w32 bs = .int .w32 (word32OfBytesLE bs 0) := rfl

private theorem decodeLE_w16_eq_word16 (bs : List (BitVec 8)) :
    Val.decodeLE .w16 bs = .int .w16 (word16OfBytesLE bs 0) := rfl

private theorem chunk16_of_bytes512 {bs : List (BitVec 8)} (hLen : bs.length = 512)
    {k : Nat} (hk : k < 32) :
    (bs.drop (16 * k)).take 16 =
      Val.encodeLE .w128 (.v128 (PolyVec128 (bytesToPoly16 bs) ⟨k, hk⟩)) := by
  have hSlLen : ((bs.drop (16 * k)).take 16).length = 16 := by simp; omega
  have h1 := Val.encodeLE_decodeLE .w128 hSlLen
  rw [decodeLE_w128_eq_word128] at h1
  have hW : word128OfBytesLE ((bs.drop (16 * k)).take 16) 0 = word128OfBytesLE bs (16 * k) :=
    readSlice16_word128 bs (16 * k) (by omega)
  rw [hW, word128_eq_polyVec128 bs ⟨k, hk⟩] at h1
  exact h1.symm

private theorem chunk16_of_poly16ToBytes (p : Poly16) {k : Nat} (hk : k < 32) :
    ((poly16ToBytes p).drop (16 * k)).take 16 =
      Val.encodeLE .w128 (.v128 (PolyVec128 p ⟨k, hk⟩)) := by
  have h := chunk16_of_bytes512 (poly16ToBytes_length p) hk
  rwa [polyVec128_bytesToPoly16_poly16ToBytes] at h

private theorem eq_of_chunk16 {bs1 bs2 : List (BitVec 8)} {n : Nat}
    (h1 : bs1.length = 16 * n) (h2 : bs2.length = 16 * n)
    (hCh : ∀ k < n, (bs1.drop (16 * k)).take 16 = (bs2.drop (16 * k)).take 16) :
    bs1 = bs2 := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 16 * n
  · have hk : i / 16 < n := by omega
    have hr : i % 16 < 16 := by omega
    have hEq := congrArg (fun l => l[i % 16]?) (hCh (i / 16) hk)
    simp only [List.getElem?_take_of_lt hr, List.getElem?_drop] at hEq
    have hDiv : 16 * (i / 16) + i % 16 = i := by omega
    rwa [hDiv] at hEq
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

private theorem eq_poly16ToBytes_of_chunk16 {bs : List (BitVec 8)} {p : Poly16}
    (hLen : bs.length = 512)
    (hCh : ∀ (k : Nat) (hk : k < 32), (bs.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 p ⟨k, hk⟩))) :
    bs = poly16ToBytes p :=
  eq_of_chunk16 (n := 32) hLen (poly16ToBytes_length p) fun k hk =>
    (hCh k hk).trans (chunk16_of_poly16ToBytes p hk).symm

private theorem polyVec128_zero (k : Fin 32) :
    PolyVec128 (Array.replicate 256 0#16) k = 0#128 := by
  rw [← pack8x16_lane16 (PolyVec128 (Array.replicate 256 0#16) k), ← pack8x16_lane16 0#128]
  exact congrArg HookDischarge.CryptoMlKem.Poly.Lane16.pack8x16 (funext fun i => by
    have h0 : (Array.replicate 256 (0#16)).getD (8 * k.val + i.val) 0#16 = 0#16 := by
      simp [Array.getD, show 8 * k.val + i.val < 256 by omega]
    rw [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane16_polyVec128, h0]
    simp only [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane16]
    bv_solve)

private theorem replicate_zero512_eq_poly16ToBytes :
    List.replicate 512 0#8 = poly16ToBytes (Array.replicate 256 0#16) := by
  refine eq_poly16ToBytes_of_chunk16 (by simp) fun k hk => ?_
  rw [polyVec128_zero]
  simp only [List.drop_replicate, List.take_replicate]
  have hMin : min 16 (512 - 16 * k) = 16 := by omega
  rw [hMin]
  decide

private theorem polyVec128_polyAdd16 (a b : Poly16) (k : Fin 32) :
    simdAdd8h (PolyVec128 a k) (PolyVec128 b k) = PolyVec128 (polyAdd16 a b) k := by
  rw [← pack8x16_lane16 (simdAdd8h (PolyVec128 a k) (PolyVec128 b k)),
      ← pack8x16_lane16 (PolyVec128 (polyAdd16 a b) k)]
  exact congrArg HookDischarge.CryptoMlKem.Poly.Lane16.pack8x16 (funext fun i => by
    simp only [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.lane16_simdAdd8h,
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane16_polyVec128,
      polyAdd16, Array.getD, Array.size_ofFn]
    have hLt : 8 * k.val + i.val < 256 := by omega
    simp [hLt])

private def polySymBuf (base : BitVec 64) (p : Poly16) : SymBuf :=
  { base := base, len := 512, dq := .full, constBytes := none,
    chunk16 := some (fun k => if h : k < 32 then PolyVec128 p ⟨k, h⟩ else 0#128),
    cache16 := [], cache8 := [] }

private theorem polySymBuf_matches (base : BitVec 64) (p : Poly16) :
    SymBuf.Matches (polySymBuf base p) (.init base .full (poly16ToBytes p)) := by
  refine ⟨poly16ToBytes p, rfl, poly16ToBytes_length p, by dsimp [polySymBuf]; decide,
    (fun _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), ?_⟩
  intro f k hF _ hLt
  simp only [polySymBuf, Option.some.injEq] at hF hLt; subst hF
  have hk32 : k < 32 := by omega
  simp only [hk32, ↓reduceDIte]
  exact chunk16_of_poly16ToBytes p hk32

private def bytesSymBuf (base : BitVec 64) (len : Nat) (bs : List (BitVec 8)) : SymBuf :=
  { base := base, len := len, dq := .full, constBytes := none,
    chunk16 := some (fun k => (Val.decodeLE .w128 ((bs.drop (16 * k)).take 16)).as128),
    cache16 := [], cache8 := [] }

private theorem bytesSymBuf_matches {base : BitVec 64} {len : Nat} {bs : List (BitVec 8)}
    (hLen : bs.length = len) (hB : len ≤ 2 ^ 64) :
    SymBuf.Matches (bytesSymBuf base len bs) (.init base .full bs) := by
  refine ⟨bs, rfl, hLen, hB,
    (fun _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), ?_⟩
  intro f k hF _ hLt
  simp only [bytesSymBuf, Option.some.injEq] at hF hLt; subst hF
  have hSlLen : ((bs.drop (16 * k)).take 16).length = 16 := by simp; omega
  have hDec := decodeLE_w128_eq_word128 ((bs.drop (16 * k)).take 16)
  have hEnc := Val.encodeLE_decodeLE .w128 hSlLen
  dsimp only
  rw [hDec] at hEnc ⊢
  exact hEnc.symm

private def scratchSymBuf (base : BitVec 64) (len : Nat) : SymBuf :=
  { base := base, len := len, dq := .full, constBytes := none,
    chunk16 := none, cache16 := [], cache8 := [] }

private theorem scratchSymBuf_matches {base : BitVec 64} {len : Nat} {bs : List (BitVec 8)}
    (hLen : bs.length = len) (hB : len ≤ 2 ^ 64) :
    SymBuf.Matches (scratchSymBuf base len) (.init base .full bs) :=
  ⟨bs, rfl, hLen, hB, (fun _ h => nomatch h), (fun _ _ h => nomatch h),
    (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩

private theorem bufCell_read_w128_off {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off : Nat} {v : BitVec 128}
    (hBound : bs.length ≤ 2 ^ 64) (hRange : off + 16 ≤ bs.length)
    (hSl : (bs.drop off).take 16 = Val.encodeLE .w128 (.v128 v)) :
    BufCell.read (.init base dq bs) (base + BitVec.ofNat 64 off) .w128 = some (.v128 v) := by
  simp only [BufCell.read]
  have hSub : (base + BitVec.ofNat 64 off - base).toNat = off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]; simp [BitVec.toNat_ofNat]; omega
  rw [hSub]
  simp only [MemW.bytes, show bs.length ≤ 2 ^ 64 ∧ off + 16 ≤ bs.length from ⟨hBound, hRange⟩,
    and_self, ↓reduceIte, hSl, decodeLE_encodeLE_w128]

private theorem bufCell_write_w128_off {base : BitVec 64} {bs : List (BitVec 8)}
    {off : Nat} (v : BitVec 128)
    (hBound : bs.length ≤ 2 ^ 64) (hRange : off + 16 ≤ bs.length) :
    BufCell.write (.init base .full bs) (base + BitVec.ofNat 64 off) .w128 (.v128 v) =
      some [.init base .full (updateBytes bs off (Val.encodeLE .w128 (.v128 v)))] := by
  simp only [BufCell.write]
  have hSub : (base + BitVec.ofNat 64 off - base).toNat = off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]; simp [BitVec.toNat_ofNat]; omega
  rw [hSub]
  simp only [MemW.bytes]
  split
  · rfl
  · rename_i hN; exact absurd ⟨trivial, hBound, hRange⟩ hN

private theorem bufCell_read_w16_zeta {zetasPtr : BitVec 64} {k : Nat} (hk : k < 128) :
    BufCell.read (.init zetasPtr .discarded zetaAtom.bytes) (zetasPtr + BitVec.ofNat 64 (2 * k)) .w16 =
      some (.int .w16 (zetaTableAt k)) := by
  simp only [BufCell.read]
  have hSub : (zetasPtr + BitVec.ofNat 64 (2 * k) - zetasPtr).toNat = 2 * k := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]; simp [BitVec.toNat_ofNat]; omega
  rw [hSub, zetaAtom_bytes_len]
  simp only [MemW.bytes, show 256 ≤ 2 ^ 64 ∧ 2 * k + 2 ≤ 256 by omega, and_self, ↓reduceIte]
  rw [decodeLE_w16_eq_word16]
  exact congrArg (fun x : BitVec 16 => some (Val.int .w16 x)) (zetas_read_u16 ⟨k, hk⟩)

private theorem bufCell_read_w64_zeta {zetasPtr : BitVec 64} {off : Nat} (hOff : off + 8 ≤ 256) :
    BufCell.read (.init zetasPtr .discarded zetaAtom.bytes) (zetasPtr + BitVec.ofNat 64 off) .w64 =
      some (.int .w64 (word64OfBytesLE zetaAtom.bytes off)) := by
  simp only [BufCell.read]
  have hSub : (zetasPtr + BitVec.ofNat 64 off - zetasPtr).toNat = off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]; simp [BitVec.toNat_ofNat]; omega
  rw [hSub, zetaAtom_bytes_len]
  simp only [MemW.bytes, show 256 ≤ 2 ^ 64 ∧ off + 8 ≤ 256 by omega, and_self, ↓reduceIte]
  rw [decodeLE_w64_eq_word64]
  apply congrArg (fun x : BitVec 64 => some (Val.int .w64 x))
  have hEq : ∀ j < 8, ((zetaAtom.bytes.drop off).take 8).getD j 0#8 = zetaAtom.bytes.getD (off + j) 0#8 := by
    intro j hj
    simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, List.getElem?_drop]
  simp only [word64OfBytesLE, word32OfBytesLE, hEq 0 (by omega), hEq 1 (by omega),
    hEq 2 (by omega), hEq 3 (by omega), hEq 4 (by omega), hEq 5 (by omega), hEq 6 (by omega),
    hEq 7 (by omega), Nat.add_zero]

private theorem bufCell_read_w32_zeta {zetasPtr : BitVec 64} {off : Nat} (hOff : off + 4 ≤ 256) :
    BufCell.read (.init zetasPtr .discarded zetaAtom.bytes) (zetasPtr + BitVec.ofNat 64 off) .w32 =
      some (.int .w32 (word32OfBytesLE zetaAtom.bytes off)) := by
  simp only [BufCell.read]
  have hSub : (zetasPtr + BitVec.ofNat 64 off - zetasPtr).toNat = off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]; simp [BitVec.toNat_ofNat]; omega
  rw [hSub, zetaAtom_bytes_len]
  simp only [MemW.bytes, show 256 ≤ 2 ^ 64 ∧ off + 4 ≤ 256 by omega, and_self, ↓reduceIte]
  rw [decodeLE_w32_eq_word32]
  apply congrArg (fun x : BitVec 32 => some (Val.int .w32 x))
  have hEq : ∀ j < 4, ((zetaAtom.bytes.drop off).take 4).getD j 0#8 = zetaAtom.bytes.getD (off + j) 0#8 := by
    intro j hj
    simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, List.getElem?_drop]
  simp only [word32OfBytesLE, hEq 0 (by omega), hEq 1 (by omega),
    hEq 2 (by omega), hEq 3 (by omega), Nat.add_zero]

private theorem ptsTo_split_at {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {k : Nat} (hk : k ≤ bs.length) (hB : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take k) ∗ ptsTo (base + BitVec.ofNat 64 k) dq (bs.drop k)) := by
  have hTakeLen : (bs.take k).length = k := by simp; omega
  have hApp := ptsTo_append (addr := base) (dq := dq) (bs1 := bs.take k) (bs2 := bs.drop k)
    (by simp; omega)
  rwa [List.take_append_drop, hTakeLen] at hApp

private theorem ptsTo_join_at {base : BitVec 64} {dq : Dfrac} {bs1 bs2 : List (BitVec 8)}
    {k : Nat} (h1 : bs1.length = k) (hB : bs1.length + bs2.length ≤ 2 ^ 64) :
    (ptsTo base dq bs1 ∗ ptsTo (base + BitVec.ofNat 64 k) dq bs2) = ptsTo base dq (bs1 ++ bs2) := by
  rw [← h1, ← ptsTo_append hB]

/-! ### Section 4A: Part A Stage 0 (`b288..b289` → `b290`) -/

private theorem b288_to_b289_step_eq (ab : AllocaId → BitVec 64) (x29Val : BitVec 64)
    (e2Bytes : List (BitVec 8)) :
    let slices : List (Nat × Nat × Nat) := [(14560, 512, 0), (1600, 480, 1)]
    let allocaMap : AllocaId → Option SymVal := fun s => if s == 0 then some (.val (.int .w64 (ab 0))) else none
    let sbufs0 : List SymBuf := [
      bytesSymBuf (ab 0 + 14560#64) 512 e2Bytes,
      { base := ab 0 + 1600#64, len := 480, dq := .full, constBytes := none,
        chunk16 := none, cache16 := [], cache8 := [] }
    ]
    let blk288 := (mlkemV5KyberDec_l1.blocks[288]?).getD default
    ∃ senv1 sb1,
      stepSliceOpsFast slices (fun _ => none) allocaMap blk288.ops [.val (.int .w64 x29Val)] sbufs0 =
        some (senv1, [bytesSymBuf (ab 0 + 14560#64) 512 e2Bytes, sb1]) ∧
      ([90, 92, 88, 82, 99].map (symEnvGet senv1)).map (SymVal.eval (symBases sbufs0)) =
        [ .int .w64 (ab 0 + 30576#64), .int .w64 0#64, .int .w64 2048#64,
          .int .w64 (ab 0 + 30576#64), .int .w64 x29Val ] ∧
      sb1.base = ab 0 + 1600#64 ∧ sb1.len = 480 ∧ sb1.dq = .full ∧
      ∀ k < 29, lookupNat sb1.cache16 (16 * k) =
        some (Val.decodeLE .w128 ((e2Bytes.drop (16 * k)).take 16)).as128 := by
  refine ⟨_, _, rfl, ?_, rfl, rfl, rfl, ?_⟩
  · dsimp only [List.map, symEnvGet]
    simp only [List.getD_cons_zero, List.getD_cons_succ, SymVal.eval,
      evalCorePureOp, evalBinOp, argAt, Val.asInt, ↓reduceDIte]
    have hAdd : ab 0 + BitVec.ofInt 64 28672 + 1904#64 = ab 0 + 30576#64 := by bv_solve
    have hZ0 : BitVec.zeroExtend W.w64.bits (0#32 ||| 0#32) = 0#64 := by decide
    have hZ2048 : BitVec.zeroExtend W.w64.bits 2048#32 = 2048#64 := by decide
    simp only [hAdd, hZ0, hZ2048]
  · intro k hk
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14
    | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 => rfl
    | _ + 29 => omega

private theorem b289_pre_step_eq (ab : AllocaId → BitVec 64) (x29Val : BitVec 64)
    (e2Bytes e2Dst0 : List (BitVec 8)) :
    let slices : List (Nat × Nat × Nat) := [(14560, 512, 0), (1600, 480, 1), (2096, 16, 2), (2128, 16, 3)]
    let allocaMap : AllocaId → Option SymVal := fun s => if s == 0 then some (.val (.int .w64 (ab 0))) else none
    let sbufs0 : List SymBuf := [
      bytesSymBuf (ab 0 + 14560#64) 512 e2Bytes,
      bytesSymBuf (ab 0 + 1600#64) 480 e2Dst0,
      { base := ab 0 + 2096#64, len := 16, dq := .full, constBytes := none,
        chunk16 := none, cache16 := [], cache8 := [] },
      { base := ab 0 + 2128#64, len := 16, dq := .full, constBytes := none,
        chunk16 := none, cache16 := [], cache8 := [] }
    ]
    let opsPre := ((mlkemV5KyberDec_l1.blocks[289]?).getD default).ops.take 12
    let sargs := [ .val (.int .w64 (ab 0 + 30576#64)), .val (.int .w64 0#64),
                   .val (.int .w64 2048#64), .val (.int .w64 (ab 0 + 30576#64)),
                   .val (.int .w64 x29Val) ]
    ∃ senv1 sbufs1,
      stepSliceOpsFast slices (fun _ => none) allocaMap opsPre sargs.reverse sbufs0 =
        some (senv1, sbufs1) ∧
      senv1.length = 14 ∧
      senv1[13]? = some (.val (.int .w64 (ab 0 + 30576#64))) ∧
      senv1[12]? = some (.val (.int .w64 0#64)) ∧
      senv1[11]? = some (.val (.int .w64 2048#64)) ∧
      senv1[10]? = some (.val (.int .w64 (ab 0 + 30576#64))) ∧
      senv1[9]? = some (.val (.int .w64 x29Val)) ∧
      sbufs1 = [
        bytesSymBuf (ab 0 + 14560#64) 512 e2Bytes,
        { bytesSymBuf (ab 0 + 1600#64) 480 e2Dst0 with
          cache16 := [(464, (Val.decodeLE .w128 ((e2Bytes.drop 464).take 16)).as128)] },
        { base := ab 0 + 2096#64, len := 16, dq := .full, constBytes := none,
          chunk16 := none,
          cache16 := [(0, (Val.decodeLE .w128 ((e2Bytes.drop 480).take 16)).as128)], cache8 := [] },
        { base := ab 0 + 2128#64, len := 16, dq := .full, constBytes := none,
          chunk16 := none,
          cache16 := [(0, (Val.decodeLE .w128 ((e2Bytes.drop 496).take 16)).as128)], cache8 := [] }
      ] :=
  ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem b289_post_step_eq (ab : AllocaId → BitVec 64) (zetasPtr x29Val : BitVec 64)
    (vRet v0 v1 v2 v3 v4 v5 v6 v7 v8 v11 v12 v13 : Val) :
    let slices : List (Nat × Nat × Nat) := [(160, 16, 0)]
    let symMap : SymId → Option SymVal := fun s => if s == 8 then some (.val (.int .w64 (zetasPtr + 134#64))) else none
    let allocaMap : AllocaId → Option SymVal := fun s => if s == 0 then some (.val (.int .w64 (ab 0))) else none
    let ro2140Buf : SymBuf := {
      base := ab 0 + 160#64, len := 16, dq := .full, constBytes := none,
      chunk16 := some (fun _ => 0x01000100050405040302030207060706#128),
      cache16 := [], cache8 := []
    }
    let opsPost := ((mlkemV5KyberDec_l1.blocks[289]?).getD default).ops.drop 13
    let senv0 : List SymVal :=
      [.val vRet, .val v0, .val v1, .val v2, .val v3, .val v4, .val v5, .val v6, .val v7, .val v8,
       .val (.int .w64 x29Val), .val (.int .w64 (ab 0 + 30576#64)), .val v11, .val v12, .val v13]
    ∃ senv1,
      stepSliceOpsFast slices symMap allocaMap opsPost senv0 [ro2140Buf] = some (senv1, [ro2140Buf]) ∧
      ([10, 41, 33, 28, 26, 57, 4, 56, 21, 6, 2, 0, 24, 9, 36, 8, 30, 22, 19, 16, 14, 12, 18].map
        (symEnvGet senv1)).map (SymVal.eval (symBases [ro2140Buf])) =
        [ .int .w64 20159#64, .int .w64 (ab 0 + 4288#64), .int .w64 0#64,
          .int .w64 (ab 0 + 30592#64), .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
          .int .w64 31498#64, .int .w64 x29Val, .v128 0#128, .int .w64 64778#64,
          .int .w64 1441#64, .int .w64 55457#64, .int .w64 (ab 0 + 28512#64),
          .v128 (dup8x16 1024#16), .v128 0x01000100050405040302030207060706#128,
          .v128 (dup8x16 62207#16), .int .w64 0#64, .int .w64 16#64,
          .int .w64 (ab 0 + 26448#64), .int .w64 62209#64, .int .w64 3329#64,
          .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64) ] := by
  refine ⟨_, rfl, ?_⟩
  simp only [List.map, symEnvGet, SymVal.eval, evalCorePureOp, evalBinOp,
    argAt, Val.asInt, List.getD_cons_zero, List.getD_cons_succ, ↓reduceDIte]
  have h1 : ab 0 + BitVec.ofInt 64 4096 + 192#64 = ab 0 + 4288#64 := by bv_solve
  have h2 : ab 0 + 30576#64 + 16#64 = ab 0 + 30592#64 := by bv_solve
  have h3 : ab 0 + 4288#64 + 8192#64 = ab 0 + 12480#64 := by bv_solve
  have h4 : ab 0 + BitVec.ofInt 64 24576 + 3920#64 + 16#64 = ab 0 + 28512#64 := by bv_solve
  have h5 : ab 0 + BitVec.ofInt 64 24576 + 1872#64 = ab 0 + 26448#64 := by bv_solve
  have h6 : ab 0 + BitVec.ofInt 64 12288 + 2272#64 = ab 0 + 14560#64 := by bv_solve
  have h7 : zetasPtr + 134#64 + BitVec.ofInt 64 0 = zetasPtr + 134#64 := by bv_solve
  have h1024 : dup8x16 1024#16 = 5316993114016037027336470557871834112#128 := by decide
  have h62207 : dup8x16 62207#16 = 323002139300386343124531078118684750591#128 := by decide
  simp only [h1, h2, h3, h4, h5, h6, h7, h1024, h62207, W.bits,
    List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and]
  decide

private theorem bytesSymBuf_matches_eq {base : BitVec 64} {n : Nat} {bs bs' : List (BitVec 8)}
    (hLen : bs.length = 16 * n) (hM : (bytesSymBuf base (16 * n) bs).Matches (.init base .full bs')) :
    bs' = bs := by
  rcases hM with ⟨bsM, hCell, hLenM, _, _, _, _, hChM⟩
  cases hCell
  refine eq_of_chunk16 (n := n) hLenM hLen fun k hk => ?_
  have hCh := hChM _ k rfl rfl (by dsimp [bytesSymBuf]; omega)
  have hSlLen : ((bs.drop (16 * k)).take 16).length = 16 := by simp; omega
  have hEnc := Val.encodeLE_decodeLE .w128 hSlLen
  rw [decodeLE_w128_eq_word128] at hEnc
  simpa [bytesSymBuf, decodeLE_w128_eq_word128, hEnc] using hCh

private theorem ab_slice_noWrap {base : BitVec 64} {off n : Nat}
    (hBound : base.toNat + 34800 ≤ 2 ^ 64) (hRange : off + n ≤ 34800) :
    (base + BitVec.ofNat 64 off).toNat + n ≤ 2 ^ 64 := by
  by_cases hn : n = 0
  · subst hn; exact Nat.le_of_lt (BitVec.isLt _)
  · have hMod : (base + BitVec.ofNat 64 off).toNat = (base.toNat + off % 2 ^ 64) % 2 ^ 64 := by
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [hMod, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
    omega

private theorem b288_to_b290_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetasPtr x29Val : BitVec 64} {e2Bytes e2Dst0 e2Dst1 e2Dst2 uBuf0 : List (BitVec 8)}
    {F : SepProp}
    (hCalls : KyberDecReencUCallsOk envCtx)
    (hAbBound : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hSym8 : envCtx.symAddr 8 = zetasPtr + 134#64)
    (hE2Len : e2Bytes.length = 512) (hD0Len : e2Dst0.length = 480)
    (hD1Len : e2Dst1.length = 16) (hD2Len : e2Dst2.length = 16)
    (hULen : uBuf0.length = 2048)
    (hCont :
      (ptsTo (ab 0 + 160#64) .full cst16_off2140Atom.bytes ∗
       ptsTo (ab 0 + 1600#64) .full (e2Bytes.take 480) ∗
       ptsTo (ab 0 + 2096#64) .full ((e2Bytes.drop 480).take 16) ∗
       ptsTo (ab 0 + 2128#64) .full ((e2Bytes.drop 496).take 16) ∗
       ptsTo (ab 0 + 14560#64) .full e2Bytes ∗
       ptsTo (ab 0 + 30576#64) .full (List.replicate 2048 0#8) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 kyberDecPlan post tailPost 290
        [ .int .w64 20159#64, .int .w64 (ab 0 + 4288#64), .int .w64 0#64,
          .int .w64 (ab 0 + 30592#64), .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
          .int .w64 31498#64, .int .w64 x29Val, .v128 0#128, .int .w64 64778#64,
          .int .w64 1441#64, .int .w64 55457#64, .int .w64 (ab 0 + 28512#64),
          .v128 (dup8x16 1024#16), .v128 0x01000100050405040302030207060706#128,
          .v128 (dup8x16 62207#16), .int .w64 0#64, .int .w64 16#64,
          .int .w64 (ab 0 + 26448#64), .int .w64 62209#64, .int .w64 3329#64,
          .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64) ] []) :
    (ptsTo (ab 0 + 160#64) .full cst16_off2140Atom.bytes ∗
     ptsTo (ab 0 + 1600#64) .full e2Dst0 ∗
     ptsTo (ab 0 + 2096#64) .full e2Dst1 ∗
     ptsTo (ab 0 + 2128#64) .full e2Dst2 ∗
     ptsTo (ab 0 + 14560#64) .full e2Bytes ∗
     ptsTo (ab 0 + 30576#64) .full uBuf0 ∗ F) ⊢
    arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 kyberDecPlan post tailPost 288
      [.int .w64 x29Val] [] := by
  -- Step 1: b288 -> b289 via BufReaches on [e2Src, e2Dst0]
  rcases b288_to_b289_step_eq ab x29Val e2Bytes with
    ⟨senv288, sb1, hSt288, hArgs288, hSb1B, hSb1L, hSb1D, hC1⟩
  let sbufs288_0 : List SymBuf := [
    bytesSymBuf (ab 0 + 14560#64) 512 e2Bytes,
    { base := ab 0 + 1600#64, len := 480, dq := .full, constBytes := none,
      chunk16 := none, cache16 := [], cache8 := [] }
  ]
  have hM288 : SymBufsMatch sbufs288_0
      [.init (ab 0 + 14560#64) .full e2Bytes, .init (ab 0 + 1600#64) .full e2Dst0] :=
    symBufsMatch_cons (bytesSymBuf_matches hE2Len (by decide))
      (symBufsMatch_cons (scratchSymBuf_matches hD0Len (by decide)) symBufsMatch_nil)
  have hBlk288 : mlkemV5KyberDec_l1.blocks[288]? = some ((mlkemV5KyberDec_l1.blocks[288]?).getD default) := rfl
  have hTerm288 : ((mlkemV5KyberDec_l1.blocks[288]?).getD default).term = .br 289 [90, 92, 88, 82, 99] := rfl
  have hReach288 : BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
      (fun out m' => ∃ e2Dst0' : List (BitVec 8),
        out = .jump 289 [ .int .w64 (ab 0 + 30576#64), .int .w64 0#64, .int .w64 2048#64,
                          .int .w64 (ab 0 + 30576#64), .int .w64 x29Val ] [] ∧
        m' = [.init (ab 0 + 14560#64) .full e2Bytes, .init (ab 0 + 1600#64) .full e2Dst0'] ∧
        e2Dst0'.length = 480 ∧
        ∀ k < 29, (e2Dst0'.drop (16 * k)).take 16 = (e2Bytes.drop (16 * k)).take 16)
      288 [.int .w64 x29Val] []
      [.init (ab 0 + 14560#64) .full e2Bytes, .init (ab 0 + 1600#64) .full e2Dst0] arm64BufRawSem := by
    have hMap288 : ([.int .w64 x29Val] : List Val) =
        ([.val (.int .w64 x29Val)]).map (SymVal.eval (symBases sbufs288_0)) := rfl
    rw [hMap288]
    refine bufReaches_br_of_stepSliceOpsFast hBlk288 hTerm288
      (slices := [(14560, 512, 0), (1600, 480, 1)])
      (bases := symBases sbufs288_0)
      (sargs := [.val (.int .w64 x29Val)])
      (symMap := fun _ => none)
      (allocaMap := fun s => if s == 0 then some (.val (.int .w64 (ab 0))) else none)
      (by intro s l i hm; simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
          rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rfl)
      (symBases_agree sbufs288_0)
      (fun _ _ h => by cases h)
      (fun slot sv h => by
        cases slot with | zero => simp at h; subst h; rfl | succ _ => simp at h)
      hSt288 hM288 fun m' hM' => by
        rw [hArgs288]
        rcases symBufsMatch_cons_elim hM' with ⟨c0, m1, rfl, hMc0, hMt1⟩
        rcases symBufsMatch_cons_elim hMt1 with ⟨c1, m2, rfl, hMc1, hMt2⟩
        have hm2 := symBufsMatch_nil_elim hMt2; subst hm2
        rcases hMc0 with ⟨bs0, rfl, hLen0, hB0, hConst0, hC16_0, hC8_0, hCh16_0⟩
        have hBs0 : bs0 = e2Bytes :=
          bytesSymBuf_matches_eq (n := 32) hE2Len ⟨bs0, rfl, hLen0, hB0, hConst0, hC16_0, hC8_0, hCh16_0⟩
        rw [hBs0]
        rcases hMc1 with ⟨bs1, rfl, hLen1, _, _, hC16_1, _, _⟩
        rw [hSb1B, hSb1D]
        refine BufReaches.done 289 _ _ _ ⟨bs1, rfl, rfl, hLen1.trans hSb1L, fun k hk => ?_⟩
        have hC := (hC16_1 (16 * k) _ (hC1 k hk)).2.2
        have hSlLen : ((e2Bytes.drop (16 * k)).take 16).length = 16 := by simp; omega
        have hEnc := Val.encodeLE_decodeLE .w128 hSlLen
        rw [decodeLE_w128_eq_word128] at hEnc
        simpa [decodeLE_w128_eq_word128, hEnc] using hC
  refine Entails.trans (by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]
    sep_perm :
    (ptsTo (ab 0 + 160#64) .full cst16_off2140Atom.bytes ∗
     ptsTo (ab 0 + 1600#64) .full e2Dst0 ∗
     ptsTo (ab 0 + 2096#64) .full e2Dst1 ∗
     ptsTo (ab 0 + 2128#64) .full e2Dst2 ∗
     ptsTo (ab 0 + 14560#64) .full e2Bytes ∗
     ptsTo (ab 0 + 30576#64) .full uBuf0 ∗ F) ⊢
    (interpBufMem arm64V4Arch.logic
      [.init (ab 0 + 14560#64) .full e2Bytes, .init (ab 0 + 1600#64) .full e2Dst0] ∗
     (ptsTo (ab 0 + 160#64) .full cst16_off2140Atom.bytes ∗
      ptsTo (ab 0 + 2096#64) .full e2Dst1 ∗
      ptsTo (ab 0 + 2128#64) .full e2Dst2 ∗
      ptsTo (ab 0 + 30576#64) .full uBuf0 ∗ F))) ?_
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_kyberDec
    (bufReaches_keptAllocaPlan hReach288) ?_ (fun _ _ _ h => by rcases h with ⟨_, hEq, _⟩; cases hEq)
  intro nb nvs nrs m' hStop
  rcases hStop with ⟨e2Dst0', hOut, rfl, hD0Len', hD0Chunks⟩
  cases hOut
  -- Step 2: b289 (pre + memset + post -> b290)
  have hBlk289 : mlkemV5KyberDec_l1.blocks[289]? = some ((mlkemV5KyberDec_l1.blocks[289]?).getD default) := rfl
  have hOps289 : (promoteBlock kyberDecPlan 289 ((mlkemV5KyberDec_l1.blocks[289]?).getD default)).ops =
      (((mlkemV5KyberDec_l1.blocks[289]?).getD default).ops.take 12).map .orig ++
      (.orig (.call 0 1 [13, 12, 11]) ::
        ((((mlkemV5KyberDec_l1.blocks[289]?).getD default).ops.drop 13).map .orig ++ [])) := by
    rfl
  have hTerm289 : ((mlkemV5KyberDec_l1.blocks[289]?).getD default).term =
      .br 290 [10, 41, 33, 28, 26, 57, 4, 56, 21, 6, 2, 0, 24, 9, 36, 8, 30, 22, 19, 16, 14, 12, 18] := rfl
  refine Entails.trans ?_
    (wpPromotedBlock_step_blk_eq arm64V4Arch envCtx cfg ab (fun o _ => onExit o)
      (arm64WpSyscall_frame_l .erased cfg _) mlkemV5KyberDec_l1 kyberDecPlan checkMem2Reg_kyberDec
      post tailPost 289 hBlk289 hOps289 _ [])
  -- Step 2a: b289 ops 0..11
  rcases b289_pre_step_eq ab x29Val e2Bytes e2Dst0' with
    ⟨senvPre, sbufsPre, hStPre, hLenPre, hE13, hE12, hE11, hE10, hE9, hSbPre⟩
  let sbufsPre0 : List SymBuf := [
    bytesSymBuf (ab 0 + 14560#64) 512 e2Bytes,
    bytesSymBuf (ab 0 + 1600#64) 480 e2Dst0',
    { base := ab 0 + 2096#64, len := 16, dq := .full, constBytes := none,
      chunk16 := none, cache16 := [], cache8 := [] },
    { base := ab 0 + 2128#64, len := 16, dq := .full, constBytes := none,
      chunk16 := none, cache16 := [], cache8 := [] }
  ]
  have hMPre : SymBufsMatch sbufsPre0
      [.init (ab 0 + 14560#64) .full e2Bytes, .init (ab 0 + 1600#64) .full e2Dst0',
       .init (ab 0 + 2096#64) .full e2Dst1, .init (ab 0 + 2128#64) .full e2Dst2] :=
    symBufsMatch_cons (bytesSymBuf_matches hE2Len (by decide))
      (symBufsMatch_cons (bytesSymBuf_matches hD0Len' (by decide))
        (symBufsMatch_cons (scratchSymBuf_matches hD1Len (by decide))
          (symBufsMatch_cons (scratchSymBuf_matches hD2Len (by decide))
            symBufsMatch_nil)))
  refine Entails.trans (by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]
    sep_perm :
    (interpBufMem arm64V4Arch.logic
      [.init (ab 0 + 14560#64) .full e2Bytes, .init (ab 0 + 1600#64) .full e2Dst0'] ∗
     (ptsTo (ab 0 + 160#64) .full cst16_off2140Atom.bytes ∗
      ptsTo (ab 0 + 2096#64) .full e2Dst1 ∗
      ptsTo (ab 0 + 2128#64) .full e2Dst2 ∗
      ptsTo (ab 0 + 30576#64) .full uBuf0 ∗ F)) ⊢
    (interpBufMem arm64V4Arch.logic
      [.init (ab 0 + 14560#64) .full e2Bytes, .init (ab 0 + 1600#64) .full e2Dst0',
       .init (ab 0 + 2096#64) .full e2Dst1, .init (ab 0 + 2128#64) .full e2Dst2] ∗
     (ptsTo (ab 0 + 160#64) .full cst16_off2140Atom.bytes ∗
      ptsTo (ab 0 + 30576#64) .full uBuf0 ∗ F))) ?_
  have hRevPre : ([.int .w64 (ab 0 + 30576#64), .int .w64 0#64, .int .w64 2048#64,
      .int .w64 (ab 0 + 30576#64), .int .w64 x29Val] : List Val).reverse =
      ([.val (.int .w64 (ab 0 + 30576#64)), .val (.int .w64 0#64), .val (.int .w64 2048#64),
        .val (.int .w64 (ab 0 + 30576#64)), .val (.int .w64 x29Val)].reverse).map (SymVal.eval (symBases sbufsPre0)) := rfl
  rw [hRevPre]
  refine arm64WpFuncM_of_stepSliceOpsFast
    (slices := [(14560, 512, 0), (1600, 480, 1), (2096, 16, 2), (2128, 16, 3)])
    (bases := symBases sbufsPre0)
    (symMap := fun _ => none)
    (allocaMap := fun s => if s == 0 then some (.val (.int .w64 (ab 0))) else none)
    (by intro s l i hm; simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rfl)
    (symBases_agree sbufsPre0)
    (fun _ _ h => by cases h)
    (fun slot sv h => by
      cases slot with | zero => simp at h; subst h; rfl | succ _ => simp at h)
    hStPre hMPre fun mPre hMPre' => ?_
  rw [hSbPre] at hMPre'
  rcases symBufsMatch_cons_elim hMPre' with ⟨c0, m1, rfl, hMc0, hMt1⟩
  rcases symBufsMatch_cons_elim hMt1 with ⟨c1, m2, rfl, hMc1, hMt2⟩
  rcases symBufsMatch_cons_elim hMt2 with ⟨c2, m3, rfl, hMc2, hMt3⟩
  rcases symBufsMatch_cons_elim hMt3 with ⟨c3, m4, rfl, hMc3, hMt4⟩
  have hm4 := symBufsMatch_nil_elim hMt4; subst hm4
  rcases hMc0 with ⟨bs0, rfl, hLen0, hB0, hConst0, hC16_0, hC8_0, hCh16_0⟩
  have hBs0 : bs0 = e2Bytes :=
    bytesSymBuf_matches_eq (n := 32) hE2Len ⟨bs0, rfl, hLen0, hB0, hConst0, hC16_0, hC8_0, hCh16_0⟩
  rw [hBs0]
  rcases hMc1 with ⟨bs1, rfl, hLen1, _, _, hC16_1, _, hCh16_1⟩
  have hBs1 : bs1 = e2Bytes.take 480 := by
    refine eq_of_chunk16 (n := 30) hLen1 (by simp; omega) fun k hk => ?_
    by_cases hk29 : k < 29
    · have hMiss : lookupNat [(464, (Val.decodeLE .w128 ((e2Bytes.drop 464).take 16)).as128)] (16 * k) = none := by
        simp only [lookupNat, nat_beq_false_of_ne (by omega : 464 ≠ 16 * k)]; rfl
      have hCh := hCh16_1 _ k rfl hMiss (by dsimp [bytesSymBuf]; omega)
      have hSlLen : ((e2Dst0'.drop (16 * k)).take 16).length = 16 := by simp; omega
      have hEnc := Val.encodeLE_decodeLE .w128 hSlLen
      rw [decodeLE_w128_eq_word128] at hEnc
      have h1 : (bs1.drop (16 * k)).take 16 = (e2Dst0'.drop (16 * k)).take 16 := by
        simpa [bytesSymBuf, decodeLE_w128_eq_word128, hEnc] using hCh
      rw [h1, hD0Chunks k hk29]
      apply List.ext_getElem?; intro j
      simp only [List.getElem?_take, List.getElem?_drop]
      split
      · simp [show 16 * k + j < 480 by omega]
      · rfl
    · have hkEq : k = 29 := by omega
      subst hkEq
      have hC := (hC16_1 464 _ rfl).2.2
      have hSlLen : ((e2Bytes.drop 464).take 16).length = 16 := by simp; omega
      have hEnc := Val.encodeLE_decodeLE .w128 hSlLen
      rw [decodeLE_w128_eq_word128] at hEnc
      have h1 : (bs1.drop 464).take 16 = (e2Bytes.drop 464).take 16 := by
        simpa [decodeLE_w128_eq_word128, hEnc] using hC
      rw [show 16 * 29 = 464 by decide, h1]
      apply List.ext_getElem?; intro j
      simp only [List.getElem?_take, List.getElem?_drop]
      split
      · simp [show 464 + j < 480 by omega]
      · rfl
  subst hBs1
  rcases hMc2 with ⟨bs2, rfl, hLen2, _, _, hC16_2, _, _⟩
  have hBs2 : bs2 = (e2Bytes.drop 480).take 16 := by
    have hC := (hC16_2 0 _ rfl).2.2
    have hSlLen : ((e2Bytes.drop 480).take 16).length = 16 := by simp; omega
    have hEnc := Val.encodeLE_decodeLE .w128 hSlLen
    rw [decodeLE_w128_eq_word128] at hEnc
    simpa [List.drop_zero, List.take_of_length_le (Nat.le_of_eq hLen2),
      decodeLE_w128_eq_word128, hEnc] using hC
  subst hBs2
  rcases hMc3 with ⟨bs3, rfl, hLen3, _, _, hC16_3, _, _⟩
  have hBs3 : bs3 = (e2Bytes.drop 496).take 16 := by
    have hC := (hC16_3 0 _ rfl).2.2
    have hSlLen : ((e2Bytes.drop 496).take 16).length = 16 := by simp; omega
    have hEnc := Val.encodeLE_decodeLE .w128 hSlLen
    rw [decodeLE_w128_eq_word128] at hEnc
    simpa [List.drop_zero, List.take_of_length_le (Nat.le_of_eq hLen3),
      decodeLE_w128_eq_word128, hEnc] using hC
  subst hBs3
  -- Step 2b: Op.call 0 1 (memset 2048 bytes at ab 0 + 30576)
  let envPre := senvPre.map (SymVal.eval (symBases sbufsPre0))
  have hEnvPreLen : envPre.length = 14 := by simp [envPre, hLenPre]
  have hCallArgs : envGetList envPre [13, 12, 11] =
      [.int .w64 (ab 0 + 30576#64), .int .w64 0#64, .int .w64 2048#64] := by
    simp only [envGetList, List.map, envGet, List.getD_eq_getElem?_getD, envPre,
      List.getElem?_map, hE13, hE12, hE11, Option.map_some, SymVal.eval, Option.getD_some]
  rw [evalPromotedOps_call, show envGetList (List.map (SymVal.eval (symBases sbufsPre0)) senvPre) [13, 12, 11] =
      [.int .w64 (ab 0 + 30576#64), .int .w64 0#64, .int .w64 2048#64] from hCallArgs]
  refine arm64WpFuncM_call (kyberDecMemsetFullV4Spec 1 uBuf0)
    (F := ptsTo (ab 0 + 14560#64) .full e2Bytes ∗
          ptsTo (ab 0 + 1600#64) .full (e2Bytes.take 480) ∗
          ptsTo (ab 0 + 2096#64) .full ((e2Bytes.drop 480).take 16) ∗
          ptsTo (ab 0 + 2128#64) .full ((e2Bytes.drop 496).take 16) ∗
          ptsTo (ab 0 + 160#64) .full cst16_off2140Atom.bytes ∗ F)
    (hCalls.memset_ok uBuf0) ?_ fun rets => ?_
  · have hNW : (ab 0 + 30576#64).toNat + 2048 ≤ 2 ^ 64 := ab_slice_noWrap hAbBound (by omega)
    dsimp only [bytesSymBuf]
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil,
      kyberDecMemsetFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64,
      show (2048#64).toNat = 2048 by rfl]
    refine Entails.trans (by sep_perm)
      (sepConj_mono (pure_sepConj_intro_left ⟨hULen, hNW⟩ (Entails.refl _)) (Entails.refl _))
  · simp only [kyberDecMemsetFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64,
      show (2048#64).toNat = 2048 by rfl]
    refine Entails.trans (by sep_perm :
      _ ⊢ (⌜rets = [.int .w64 (ab 0 + 30576#64)]⌝ ∗
            (ptsTo (ab 0 + 14560#64) .full e2Bytes ∗
             ptsTo (ab 0 + 1600#64) .full (e2Bytes.take 480) ∗
             ptsTo (ab 0 + 2096#64) .full ((e2Bytes.drop 480).take 16) ∗
             ptsTo (ab 0 + 2128#64) .full ((e2Bytes.drop 496).take 16) ∗
             ptsTo (ab 0 + 160#64) .full cst16_off2140Atom.bytes ∗
             ptsTo (ab 0 + 30576#64) .full (List.replicate 2048 (BitVec.truncate 8 0#64)) ∗ F)))
      (pure_sepConj_elim_left fun hRetEq => ?_)
    subst hRetEq
    -- Step 2c: b289 ops 13..58 -> b290
    have hEnvDecomp : ∃ v0 v1 v2 v3 v4 v5 v6 v7 v8 v11 v12 v13 : Val,
        envPre = [v0, v1, v2, v3, v4, v5, v6, v7, v8, .int .w64 x29Val,
                  .int .w64 (ab 0 + 30576#64), v11, v12, v13] := by
      have h9v : envPre[9]? = some (.int .w64 x29Val) := by
        simp [envPre, List.getElem?_map, hE9, SymVal.eval]
      have h10v : envPre[10]? = some (.int .w64 (ab 0 + 30576#64)) := by
        simp [envPre, List.getElem?_map, hE10, SymVal.eval]
      match envPre, hEnvPreLen, h9v, h10v with
      | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13], _, h9v', h10v' =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h9v' h10v'
          subst h9v'; subst h10v'
          exact ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v11, v12, v13, rfl⟩
    rcases hEnvDecomp with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v11, v12, v13, hEnvEq⟩
    let vRet : Val := .int .w64 (ab 0 + 30576#64)
    rcases b289_post_step_eq ab zetasPtr x29Val vRet v0 v1 v2 v3 v4 v5 v6 v7 v8 v11 v12 v13 with
      ⟨senvPost, hStPost, hArgsPost⟩
    let ro2140Buf : SymBuf := {
      base := ab 0 + 160#64, len := 16, dq := .full, constBytes := none,
      chunk16 := some (fun _ => 0x01000100050405040302030207060706#128),
      cache16 := [], cache8 := []
    }
    have hMRo2140 : SymBufsMatch [ro2140Buf] [.init (ab 0 + 160#64) .full cst16_off2140Atom.bytes] := by
      refine symBufsMatch_cons ?_ symBufsMatch_nil
      refine ⟨cst16_off2140Atom.bytes, rfl, by dsimp [ro2140Buf]; decide, by dsimp [ro2140Buf]; decide,
        (fun _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), ?_⟩
      intro f k hF _ hLt
      simp only [ro2140Buf, Option.some.injEq] at hF hLt; subst hF
      have hk0 : k = 0 := by omega
      subst hk0
      decide
    have hEnvPostEq : ([vRet].reverse ++ envPre) =
        ([.val vRet, .val v0, .val v1, .val v2, .val v3, .val v4, .val v5, .val v6, .val v7, .val v8,
          .val (.int .w64 x29Val), .val (.int .w64 (ab 0 + 30576#64)), .val v11, .val v12, .val v13].map
          (SymVal.eval (symBases [ro2140Buf]))) := by
      rw [hEnvEq]; rfl
    rw [hEnvPostEq]
    refine Entails.trans (by
      simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]
      sep_perm)
      (arm64WpFuncM_of_stepSliceOpsFast
        (slices := [(160, 16, 0)])
        (bases := symBases [ro2140Buf])
        (symMap := fun s => if s == 8 then some (.val (.int .w64 (zetasPtr + 134#64))) else none)
        (allocaMap := fun s => if s == 0 then some (.val (.int .w64 (ab 0))) else none)
        (by intro s l i hm; simp at hm; rcases hm with ⟨rfl, rfl, rfl⟩; rfl)
        (symBases_agree [ro2140Buf])
        (fun s sv h => by
          by_cases hs : s = 8
          · subst hs; simp at h; subst h; simp [SymVal.eval, hSym8]
          · simp [hs] at h)
        (fun slot sv h => by
          cases slot with | zero => simp at h; subst h; rfl | succ _ => simp at h)
        hStPost hMRo2140 fun mPost hMPost => ?_)
    rcases symBufsMatch_cons_elim hMPost with ⟨cRo, mNil, rfl, hMcRo, hMNil⟩
    have hNil := symBufsMatch_nil_elim hMNil; subst hNil
    rcases hMcRo with ⟨bsRo, rfl, hLenRo, _, _, _, _, hChRo⟩
    have hBsRo : bsRo = cst16_off2140Atom.bytes := by
      have hCh := hChRo _ 0 rfl rfl (by dsimp [ro2140Buf]; omega)
      dsimp only [ro2140Buf] at hLenRo
      have hEq16 : bsRo = Val.encodeLE .w128 (.v128 0x01000100050405040302030207060706#128) := by
        simpa [List.drop_zero, List.take_of_length_le (Nat.le_of_eq hLenRo)] using hCh
      rw [hEq16]; decide
    subst hBsRo
    dsimp only [ro2140Buf]
    simp only [evalPromotedOps, hTerm289, evalPromotedTerm, envGetList_map_symVal, hArgsPost,
      arm64WpFuncM_ret]
    refine Entails.trans ?_ hCont
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]
    have hTrunc0 : (0#64 : BitVec 64).truncate 8 = 0#8 := rfl
    rw [hTrunc0]
    sep_perm

/-! ### Section 4B: Part A Stage 1 (`b290..b298` → `b299`) -/

private theorem bv64_add_ofNat_assoc (x : BitVec 64) (a b : Nat) :
    x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bv64_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

private theorem b290_step_eq (ab : AllocaId → BitVec 64) (zetasPtr x29Val : BitVec 64)
    (row : Nat) (hRow : row < 4) :
    let sargs : List SymVal :=
      [ .val (.int .w64 20159#64), .val (.int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row))),
        .val (.int .w64 (BitVec.ofNat 64 (2048 * row))),
        .val (.int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row))),
        .val (.int .w64 (ab 0 + 12480#64)), .val (.int .w64 (ab 0 + 30576#64)),
        .val (.int .w64 31498#64), .val (.int .w64 x29Val), .val (.v128 0#128),
        .val (.int .w64 64778#64), .val (.int .w64 1441#64), .val (.int .w64 55457#64),
        .val (.int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row))),
        .val (.v128 (dup8x16 1024#16)), .val (.v128 0x01000100050405040302030207060706#128),
        .val (.v128 (dup8x16 62207#16)), .val (.int .w64 (BitVec.ofNat 64 row)),
        .val (.int .w64 (BitVec.ofNat 64 (16 + 512 * row))),
        .val (.int .w64 (ab 0 + 26448#64)), .val (.int .w64 62209#64),
        .val (.int .w64 3329#64), .val (.int .w64 (ab 0 + 14560#64)),
        .val (.int .w64 (zetasPtr + 134#64)) ]
    let blk290 := (mlkemV5KyberDec_l1.blocks[290]?).getD default
    ∃ senv1,
      stepMlKemOpsFast (fun _ => none) (fun _ => none) blk290.ops sargs.reverse [] = some (senv1, []) ∧
      ([34, 6, 33, 4, 0, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 2, 17, 16, 15, 14, 13, 12, 9].map
        (symEnvGet senv1)).map (SymVal.eval (symBases [])) =
        [ .int .w64 20159#64, .int .w64 0#64,
          .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
          .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
          .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
          .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
          .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
          .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
          .v128 (dup8x16 1024#16), .v128 0x01000100050405040302030207060706#128,
          .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 (row + 1)),
          .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
          .int .w64 (ab 0 + 26448#64), .int .w64 62209#64,
          .int .w64 3329#64, .int .w64 (ab 0 + 14560#64),
          .int .w64 (zetasPtr + 134#64),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ] := by
  have hShl : ab 0 + 30576#64 + (BitVec.ofNat 64 row <<< 9) =
      ab 0 + BitVec.ofNat 64 (30576 + 512 * row) := by
    have h1 : BitVec.ofNat 64 row <<< 9 = BitVec.ofNat 64 (512 * row) := by
      rcases (show row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
    rw [h1]; exact bv64_add_ofNat_assoc (ab 0) 30576 (512 * row)
  have hRow1 : BitVec.ofNat 64 row + 1#64 = BitVec.ofNat 64 (row + 1) :=
    bv64_ofNat_add row 1
  have h2048 : BitVec.ofNat 64 (2048 * row) + 2048#64 = BitVec.ofNat 64 (2048 * (row + 1)) :=
    bv64_ofNat_add (2048 * row) 2048
  refine ⟨_, rfl, ?_⟩
  dsimp only [List.reverse, List.reverseAux, List.map, symEnvGet]
  simp only [List.getD_cons_zero, List.getD_cons_succ, SymVal.eval,
    evalCorePureOp, evalBinOp, argAt, Val.asInt, ↓reduceDIte, W.bits,
    show (9#64).toNat % 64 = 9 by decide, hShl, hRow1, h2048, BitVec.zero_or]

private theorem b291_step_eq (ab : AllocaId → BitVec 64) (zetasPtr x29Val : BitVec 64)
    (row j : Nat) :
    let slices : List (Nat × Nat × Nat) := [(14560, 512, 0)]
    let accBuf0 : SymBuf := {
      base := ab 0 + 14560#64, len := 512, dq := .full, constBytes := none,
      chunk16 := none, cache16 := [], cache8 := []
    }
    let sargs : List SymVal :=
      [ .val (.int .w64 20159#64), .val (.int .w64 (BitVec.ofNat 64 (512 * j))),
        .val (.int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row))),
        .val (.int .w64 (BitVec.ofNat 64 (2048 * (row + 1)))),
        .val (.int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * j))),
        .val (.int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row))),
        .val (.int .w64 (ab 0 + 12480#64)), .val (.int .w64 (ab 0 + 30576#64)),
        .val (.int .w64 31498#64), .val (.int .w64 x29Val), .val (.v128 0#128),
        .val (.int .w64 64778#64), .val (.int .w64 1441#64), .val (.int .w64 55457#64),
        .val (.int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row))),
        .val (.v128 (dup8x16 1024#16)), .val (.v128 0x01000100050405040302030207060706#128),
        .val (.v128 (dup8x16 62207#16)), .val (.int .w64 (BitVec.ofNat 64 (row + 1))),
        .val (.int .w64 (BitVec.ofNat 64 (16 + 512 * row))),
        .val (.int .w64 (ab 0 + 26448#64)), .val (.int .w64 62209#64),
        .val (.int .w64 3329#64), .val (.int .w64 (ab 0 + 14560#64)),
        .val (.int .w64 (zetasPtr + 134#64)),
        .val (.int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row))) ]
    let blk291 := (mlkemV5KyberDec_l1.blocks[291]?).getD default
    ∃ senv1 sb1,
      stepSliceOpsFast slices (fun _ => none) (fun _ => none) blk291.ops sargs.reverse [accBuf0] =
        some (senv1, [sb1]) ∧
      ([65, 34, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 32, 44, 43, 42, 37, 36, 41, 40].map
        (symEnvGet senv1)).map (SymVal.eval (symBases [accBuf0])) =
        [ .int .w64 20159#64, .int .w64 (BitVec.ofNat 64 (512 * (j + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
          .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * j)),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
          .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
          .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
          .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
          .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
          .v128 (dup8x16 1024#16), .v128 0x01000100050405040302030207060706#128,
          .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 (row + 1)),
          .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
          .int .w64 (ab 0 + 26448#64), .int .w64 (zetasPtr + 134#64),
          .int .w64 62209#64, .int .w64 3329#64, .int .w64 (ab 0 + 14560#64),
          .int .w64 0#64, .int .w64 (ab 0 + BitVec.ofNat 64 (26448 + 512 * j)),
          .int .w64 (zetasPtr + 134#64),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ] ∧
      sb1.base = ab 0 + 14560#64 ∧ sb1.len = 512 ∧ sb1.dq = .full := by
  have hAdd : ab 0 + 26448#64 + BitVec.ofNat 64 (512 * j) =
      ab 0 + BitVec.ofNat 64 (26448 + 512 * j) :=
    bv64_add_ofNat_assoc (ab 0) 26448 (512 * j)
  have hJ1 : BitVec.ofNat 64 (512 * j) + 512#64 = BitVec.ofNat 64 (512 * (j + 1)) :=
    bv64_ofNat_add (512 * j) 512
  refine ⟨_, _, rfl, ?_, rfl, rfl, rfl⟩
  dsimp only [List.reverse, List.reverseAux, List.map, symEnvGet,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
  simp only [evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ,
    Val.asInt, ↓reduceDIte, hAdd, hJ1, BitVec.zero_or]

/-! #### Pure-chunk + load/store BufFuncMReaches helpers -/

private theorem bufFuncMReaches_bind_nil {α β : Type} {raw : BufRawSem}
    {m0 m : BufMem} {prog : FuncM α} {k : α → FuncM β}
    {Q : α → BufMem → Prop} {R : β → BufMem → Prop}
    (h : BufFuncMReaches m0 prog Q raw) (hm0 : m0 = [])
    (hk : ∀ a, Q a [] → BufFuncMReaches m (k a) R raw) :
    BufFuncMReaches m (prog.bind k) R raw := by
  induction h with
  | ret hQ => subst hm0; exact hk _ hQ
  | assert hC _ ih => exact BufFuncMReaches.assert hC (ih hm0 hk)
  | undef _ ih => exact BufFuncMReaches.undef (fun v hv => ih v hv hm0 hk)
  | isaRaw hTab _ ih => exact BufFuncMReaches.isaRaw hTab (fun outs hR hL => ih outs hR hL hm0 hk)
  | load_at hGet _ _ _ => subst hm0; simp at hGet
  | load_uninit_at hGet _ _ _ _ _ => subst hm0; simp at hGet
  | store_at hGet _ _ _ => subst hm0; simp at hGet

private theorem bufFuncMReaches_of_stepPureOps {α : Type}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {rest : List PromotedOp} {senv senv' : List SymVal} {m : BufMem}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop}
    (hSym : ∀ s sv, symMap s = some sv → sv.eval (fun _ => 0#64) = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval (fun _ => 0#64) = .int .w64 (ab slot))
    (ops : List Op)
    (hStep : stepMlKemOpsFast symMap allocaMap ops senv [] = some (senv', []))
    (hCont : BufFuncMReaches m
      (evalPromotedOps symAddr ab tls rest (senv'.map (SymVal.eval (fun _ => 0#64))) regs k)
      Q arm64BufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (ops.map .orig ++ rest)
        (senv.map (SymVal.eval (fun _ => 0#64))) regs k)
      Q arm64BufRawSem := by
  rw [evalPromotedOps_append_bind]
  have hNil : BufFuncMReaches []
      (evalPromotedOps symAddr ab tls (ops.map .orig ++ [])
        (senv.map (SymVal.eval (fun _ => 0#64))) regs (fun e r => .ret (e, r)))
      (fun p m' => p = (senv'.map (SymVal.eval (fun _ => 0#64)), regs) ∧ m' = [])
      arm64BufRawSem :=
    bufFuncMReaches_of_stepMlKemOpsFast (bases := fun _ => 0#64)
      (fun _ _ h => by simp at h) hSym hAlloca hStep symBufsMatch_nil fun m' hM' =>
        BufFuncMReaches.ret ⟨rfl, symBufsMatch_nil_elim hM'⟩
  rw [List.append_nil] at hNil
  exact bufFuncMReaches_bind_nil hNil rfl fun p ⟨hp, _⟩ => by
    subst hp; exact hCont

private theorem buf_step_load_cell {α : Type}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {w : MemW} {ptrVar : VarId} {rest : List PromotedOp}
    {env : List Val} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    {m : BufMem} {Q : α → BufMem → Prop} {idx : Nat} {c : BufCell} {a : BitVec 64} {v : Val}
    (hPtr : envGet env ptrVar = .int .w64 a)
    (hGet : m[idx]? = some c)
    (hRead : c.read a w = some v)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (v :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (.orig (.load w ptrVar) :: rest) env regs k) Q arm64BufRawSem := by
  change BufFuncMReaches m
    (.load w (envGet env ptrVar).as64 fun v' =>
      evalPromotedOps symAddr ab tls rest (v' :: env) regs k) Q arm64BufRawSem
  rw [hPtr]; dsimp only [Val.as64]
  exact BufFuncMReaches.load_at hGet hRead hCont

private theorem buf_step_store_cell {α : Type}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {w : MemW} {ptrVar valVar : VarId} {rest : List PromotedOp}
    {env : List Val} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    {m : BufMem} {Q : α → BufMem → Prop} {idx : Nat} {c : BufCell} {a : BitVec 64} {v : Val}
    {rep : List BufCell}
    (hPtr : envGet env ptrVar = .int .w64 a)
    (hVal : envGet env valVar = v)
    (hGet : m[idx]? = some c)
    (hWrite : c.write a w v = some rep)
    (hCont : BufFuncMReaches (m.replaceAt idx rep)
      (evalPromotedOps symAddr ab tls rest env regs k) Q arm64BufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (.orig (.store w ptrVar valVar) :: rest) env regs k)
      Q arm64BufRawSem := by
  change BufFuncMReaches m
    (.store w (envGet env ptrVar).as64 (envGet env valVar)
      (fun () => evalPromotedOps symAddr ab tls rest env regs k)) Q arm64BufRawSem
  rw [hPtr, hVal]; dsimp only [Val.as64]
  exact BufFuncMReaches.store_at hGet hWrite hCont

private theorem buf_step_pure_val {α : Type}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {op : CorePureOp} {args : List VarId} {rest : List PromotedOp}
    {env : List Val} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    {m : BufMem} {Q : α → BufMem → Prop} {v : Val}
    (hEval : evalCorePureOp symAddr ab tls op (envGetList env args) = v)
    (hCont : BufFuncMReaches m
      (evalPromotedOps symAddr ab tls rest (v :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (.orig (.pure op args) :: rest) env regs k)
      Q arm64BufRawSem := by
  change BufFuncMReaches m
    (evalPromotedOps symAddr ab tls rest (evalCorePureOp symAddr ab tls op (envGetList env args) :: env) regs k)
    Q arm64BufRawSem
  rw [hEval]
  exact hCont

private theorem list_map_symVal_eval (bases : Nat → BitVec 64) (xs : List Val) :
    (xs.map SymVal.val).map (SymVal.eval bases) = xs := by
  induction xs with
  | nil => rfl
  | cons x tl ih => simp [SymVal.eval, ih]

private theorem updateBytes_length_eq {bs patch : List (BitVec 8)} {off : Nat}
    (hRange : off + patch.length ≤ bs.length) :
    (updateBytes bs off patch).length = bs.length := by
  simp only [updateBytes, List.length_append, List.length_take, List.length_drop]
  omega

private theorem updateBytes_chunk16_eq {bs : List (BitVec 8)} {k : Nat} {v : BitVec 128}
    (hRange : 16 * k + 16 ≤ bs.length) :
    ((updateBytes bs (16 * k) (Val.encodeLE .w128 (.v128 v))).drop (16 * k)).take 16 =
      Val.encodeLE .w128 (.v128 v) := by
  have hEncLen := encodeLE_w128_length v
  apply List.ext_getElem?; intro i
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · rename_i hi
    simp only [updateBytes]
    rw [List.getElem?_append_left (by simp [hEncLen]; omega)]
    rw [List.getElem?_append_right (by simp)]
    simp [List.length_take, show min (16 * k) bs.length = 16 * k by omega]
  · rename_i hi
    exact (List.getElem?_eq_none (by omega)).symm

private theorem updateBytes_chunk16_ne {bs : List (BitVec 8)} {k j : Nat} {v : BitVec 128}
    (hne : j ≠ k) (hRange : 16 * k + 16 ≤ bs.length) (hRangeJ : 16 * j + 16 ≤ bs.length) :
    ((updateBytes bs (16 * k) (Val.encodeLE .w128 (.v128 v))).drop (16 * j)).take 16 =
      (bs.drop (16 * j)).take 16 := by
  have hEncLen := encodeLE_w128_length v
  apply List.ext_getElem?; intro i
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · rename_i hi
    simp only [updateBytes]
    by_cases hlt : j < k
    · have h1 : 16 * j + i < 16 * k := by omega
      rw [List.getElem?_append_left (by simp [hEncLen]; omega)]
      rw [List.getElem?_append_left (by simp; omega)]
      exact List.getElem?_take_of_lt h1
    · rw [List.getElem?_append_right (by simp [hEncLen]; omega)]
      rw [List.length_append, List.length_take, show min (16 * k) bs.length = 16 * k by omega,
          hEncLen, List.getElem?_drop]
      exact congrArg (bs[·]?) (by omega)
  · rfl

private theorem polyVec128_polyAdd16_comm (a b : Poly16) (k : Fin 32) :
    simdAdd8h (PolyVec128 b k) (PolyVec128 a k) = PolyVec128 (polyAdd16 a b) k := by
  rw [← polyVec128_polyAdd16 a b k]
  rw [← pack8x16_lane16 (simdAdd8h (PolyVec128 b k) (PolyVec128 a k)),
      ← pack8x16_lane16 (simdAdd8h (PolyVec128 a k) (PolyVec128 b k))]
  exact congrArg HookDischarge.CryptoMlKem.Poly.Lane16.pack8x16 (funext fun i => by
    simp only [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.lane16_simdAdd8h]
    exact BitVec.add_comm _ _)

private theorem polyAdd16_zero_left {p : Poly16} (hp : p.size = 256) :
    polyAdd16 (Array.replicate 256 0#16) p = p := by
  apply Array.ext
  · simp [polyAdd16, hp]
  · intro i hi1 hi2
    have h0 : (Array.replicate 256 (0#16)).getD i 0#16 = 0#16 := by
      simp [Array.getD, show i < 256 by omega]
    have hpI : p.getD i 0#16 = p[i] := by
      simp [Array.getD, hi2]
    simp only [polyAdd16, Array.getElem_ofFn, h0, hpI]
    exact BitVec.zero_add _

private theorem zetaTableAt_ne_0x8000 (k : Nat) (hk : k < 128) :
    ((BitVec.zeroExtend 64 (zetaTableAt k)).truncate 32 == 32768#32) = false := by
  have hNe : zetaTableAt k ≠ 0x8000#16 := by
    rw [← Ntt1024Rodata.zetaAtom_word16 hk]
    exact Ntt1024Rodata.zetaAtom_word16_ne_0x8000 hk
  rw [beq_eq_false_iff_ne]
  intro h
  apply hNe
  apply BitVec.eq_of_toNat_eq
  have ht := congrArg BitVec.toNat h
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at ht ⊢
  have hz := (zetaTableAt k).isLt
  omega

private theorem zetaTableAt_sub_32768_ne_zero (k : Nat) (hk : k < 128) :
    (((BitVec.zeroExtend 64 (zetaTableAt k)).truncate 32 - 32768#32) == 0#32) = false := by
  have h0 := zetaTableAt_ne_0x8000 k hk
  rw [beq_eq_false_iff_ne] at h0 ⊢
  intro h
  have h1 := congrArg (· + 32768#32) h
  simp only [BitVec.sub_add_cancel, BitVec.zero_add] at h1
  exact h0 h1

private theorem b292_to_b295_step_eq
    (ab : AllocaId → BitVec 64) (zetasPtr x29Val : BitVec 64) (row j c : Nat) (hc : c < 16) :
    let a292 : List Val :=
      [ .int .w64 20159#64, .int .w64 (BitVec.ofNat 64 (512 * (j + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
        .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * j)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
        .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
        .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
        .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
        .v128 (dup8x16 1024#16), .v128 0x01000100050405040302030207060706#128,
        .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 (row + 1)),
        .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
        .int .w64 (ab 0 + 26448#64), .int .w64 (zetasPtr + BitVec.ofNat 64 (134 + 8 * c)),
        .int .w64 62209#64, .int .w64 3329#64, .int .w64 (ab 0 + 14560#64),
        .int .w64 (BitVec.ofNat 64 (32 * c)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (26448 + 512 * j)),
        .int .w64 (zetasPtr + 134#64),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ]
    let z0 := zetaTableAt (64 + 4 * c)
    let z1 := zetaTableAt (64 + 4 * c + 1)
    let z2 := zetaTableAt (64 + 4 * c + 2)
    let z3 := zetaTableAt (64 + 4 * c + 3)
    let a296 : List Val :=
      [ .int .w64 20159#64, .int .w64 (BitVec.ofNat 64 (512 * (j + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
        .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * j)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
        .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
        .int .w64 (BitVec.zeroExtend 64 z1),
        .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
        .int .w64 (BitVec.zeroExtend 64 z3),
        .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
        .v128 (dup8x16 1024#16), .v128 0x01000100050405040302030207060706#128,
        .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 (row + 1)),
        .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
        .int .w64 (ab 0 + 26448#64), .int .w64 (zetasPtr + BitVec.ofNat 64 (134 + 8 * (c + 1))),
        .int .w64 62209#64, .int .w64 3329#64, .int .w64 (ab 0 + 14560#64),
        .int .w64 (BitVec.ofNat 64 (32 * c)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (26448 + 512 * j)),
        .int .w64 (zetasPtr + 134#64),
        .int .w64 (BitVec.zeroExtend 64 z0),
        .int .w64 (BitVec.zeroExtend 64 z2),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ]
    ∀ {symAddr : SymId → BitVec 64} {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop}
      {restCells : List BufCell},
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        296 a296 [] (.init zetasPtr .discarded zetaAtom.bytes :: restCells) arm64BufRawSem →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        292 a292 [] (.init zetasPtr .discarded zetaAtom.bytes :: restCells) arm64BufRawSem := by
  intro a292 z0 z1 z2 z3 a296 symAddr tls Stop restCells hCont
  have hAddr0 : zetasPtr + BitVec.ofNat 64 (134 + 8 * c) + 18446744073709551610#64 =
      zetasPtr + BitVec.ofNat 64 (2 * (64 + 4 * c)) := by
    rw [BitVec.add_assoc]; apply congrArg (zetasPtr + ·)
    have h1 : BitVec.ofNat 64 (134 + 8 * c) = BitVec.ofNat 64 (2 * (64 + 4 * c)) + 6#64 := by
      rw [bv64_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    rw [h1, BitVec.add_assoc]; exact BitVec.add_zero _
  have hAddr2 : zetasPtr + BitVec.ofNat 64 (134 + 8 * c) + 18446744073709551614#64 =
      zetasPtr + BitVec.ofNat 64 (2 * (64 + 4 * c + 2)) := by
    rw [BitVec.add_assoc]; apply congrArg (zetasPtr + ·)
    have h1 : BitVec.ofNat 64 (134 + 8 * c) = BitVec.ofNat 64 (2 * (64 + 4 * c + 2)) + 2#64 := by
      rw [bv64_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    rw [h1, BitVec.add_assoc]; exact BitVec.add_zero _
  have hAddr1 : zetasPtr + BitVec.ofNat 64 (134 + 8 * c) + 18446744073709551612#64 =
      zetasPtr + BitVec.ofNat 64 (2 * (64 + 4 * c + 1)) := by
    rw [BitVec.add_assoc]; apply congrArg (zetasPtr + ·)
    have h1 : BitVec.ofNat 64 (134 + 8 * c) = BitVec.ofNat 64 (2 * (64 + 4 * c + 1)) + 4#64 := by
      rw [bv64_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    rw [h1, BitVec.add_assoc]; exact BitVec.add_zero _
  have hAddr3 : zetasPtr + BitVec.ofNat 64 (134 + 8 * c) =
      zetasPtr + BitVec.ofNat 64 (2 * (64 + 4 * c + 3)) :=
    congrArg (fun n => zetasPtr + BitVec.ofNat 64 n) (by omega)
  have hAddrNext : zetasPtr + BitVec.ofNat 64 (134 + 8 * c) + 8#64 =
      zetasPtr + BitVec.ofNat 64 (134 + 8 * (c + 1)) := by
    rw [bv64_add_ofNat_assoc]; exact congrArg (fun n => zetasPtr + BitVec.ofNat 64 n) (by omega)
  -- Block 292
  have hBlk292 : mlkemV5KyberDec_l1.blocks[292]? = some ((mlkemV5KyberDec_l1.blocks[292]?).getD default) := rfl
  have hOps292 : (promoteBlock Mem2RegPlan.empty 292 ((mlkemV5KyberDec_l1.blocks[292]?).getD default)).ops =
      (((mlkemV5KyberDec_l1.blocks[292]?).getD default).ops.take 2).map .orig ++
      (.orig (.load .w16 0) ::
        ((((mlkemV5KyberDec_l1.blocks[292]?).getD default).ops.drop 3).map .orig ++ [])) := rfl
  have hTerm292 : ((mlkemV5KyberDec_l1.blocks[292]?).getD default).term =
      .condBr 2 382 [] 293 [40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 8, 12] := rfl
  refine BufReaches.step_blk_eq hBlk292 hOps292 ?_
  let s292 := a292.reverse.map SymVal.val
  have h292Pre : a292.reverse = s292.map (SymVal.eval (fun _ => 0#64)) :=
    (list_map_symVal_eval _ _).symm
  rw [h292Pre]
  refine bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) _ (rfl : stepMlKemOpsFast _ _ _ _ [] = some (_, [])) ?_
  refine buf_step_load_cell (idx := 0) (c := .init zetasPtr .discarded zetaAtom.bytes)
    (a := zetasPtr + BitVec.ofNat 64 (2 * (64 + 4 * c))) (v := .int .w16 z0)
    (by dsimp only [s292, a292, List.reverse, List.reverseAux, List.map, envGet,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
        simp only [evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte, hAddr0])
    rfl (bufCell_read_w16_zeta (by omega)) ?_
  rw [show (.int .w16 z0 :: _) = ((.val (.int .w16 z0) :: _).map (SymVal.eval (fun _ => 0#64))) from rfl]
  refine bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) _
    (rfl : stepMlKemOpsFast _ _ _ _ [] = some (_, [])) ?_
  simp only [evalPromotedOps, hTerm292, evalPromotedTerm, envGet_map_symVal, envGetList_map_symVal]
  dsimp only [symEnvGet, s292, a292, List.reverse, List.reverseAux, List.map,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
  simp only [evalCorePureOp, evalBinOp, evalCmpPred, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, Val.asBool, ↓reduceDIte, W.bits,
    show ((BitVec.zeroExtend 64 z0).truncate 32 - 32768#32 == 0#32) = false from
      zetaTableAt_sub_32768_ne_zero (64 + 4 * c) (by omega), Bool.false_eq_true, ↓reduceIte]
  refine BufFuncMReaches.ret ?_
  -- Block 293
  have hBlk293 : mlkemV5KyberDec_l1.blocks[293]? = some ((mlkemV5KyberDec_l1.blocks[293]?).getD default) := rfl
  have hOps293 : (promoteBlock Mem2RegPlan.empty 293 ((mlkemV5KyberDec_l1.blocks[293]?).getD default)).ops =
      (((mlkemV5KyberDec_l1.blocks[293]?).getD default).ops.take 2).map .orig ++
      (.orig (.load .w16 0) ::
        ((((mlkemV5KyberDec_l1.blocks[293]?).getD default).ops.drop 3).map .orig ++ [])) := rfl
  have hTerm293 : ((mlkemV5KyberDec_l1.blocks[293]?).getD default).term =
      .condBr 2 383 [] 294 [41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 8, 12] := rfl
  let a293 : List Val := a292.take 28 ++ [.int .w64 (BitVec.zeroExtend 64 z0), .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row))]
  change BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop 293 a293 [] _ arm64BufRawSem
  refine BufReaches.step_blk_eq hBlk293 hOps293 ?_
  let s293 := a293.reverse.map SymVal.val
  have h293Pre : a293.reverse = s293.map (SymVal.eval (fun _ => 0#64)) :=
    (list_map_symVal_eval _ _).symm
  rw [h293Pre]
  refine bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) _ (rfl : stepMlKemOpsFast _ _ _ _ [] = some (_, [])) ?_
  refine buf_step_load_cell (idx := 0) (c := .init zetasPtr .discarded zetaAtom.bytes)
    (a := zetasPtr + BitVec.ofNat 64 (2 * (64 + 4 * c + 2))) (v := .int .w16 z2)
    (by dsimp only [s293, a293, a292, List.reverse, List.reverseAux, List.map, List.take, List.append, envGet,
          List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
        simp only [evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte, hAddr2])
    rfl (bufCell_read_w16_zeta (by omega)) ?_
  rw [show (.int .w16 z2 :: _) = ((.val (.int .w16 z2) :: _).map (SymVal.eval (fun _ => 0#64))) from rfl]
  refine bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) _
    (rfl : stepMlKemOpsFast _ _ _ _ [] = some (_, [])) ?_
  simp only [evalPromotedOps, hTerm293, evalPromotedTerm, envGet_map_symVal, envGetList_map_symVal]
  dsimp only [symEnvGet, s293, a293, a292, List.reverse, List.reverseAux, List.map, List.take, List.append,
    List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
  simp only [evalCorePureOp, evalBinOp, evalCmpPred, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, Val.asBool, ↓reduceDIte, W.bits,
    show ((BitVec.zeroExtend 64 z2).truncate 32 - 32768#32 == 0#32) = false from
      zetaTableAt_sub_32768_ne_zero (64 + 4 * c + 2) (by omega), Bool.false_eq_true, ↓reduceIte]
  refine BufFuncMReaches.ret ?_
  -- Block 294
  have hBlk294 : mlkemV5KyberDec_l1.blocks[294]? = some ((mlkemV5KyberDec_l1.blocks[294]?).getD default) := rfl
  have hOps294 : (promoteBlock Mem2RegPlan.empty 294 ((mlkemV5KyberDec_l1.blocks[294]?).getD default)).ops =
      (((mlkemV5KyberDec_l1.blocks[294]?).getD default).ops.take 2).map .orig ++
      (.orig (.load .w16 0) ::
        ((((mlkemV5KyberDec_l1.blocks[294]?).getD default).ops.drop 3).map .orig ++ [])) := rfl
  have hTerm294 : ((mlkemV5KyberDec_l1.blocks[294]?).getD default).term =
      .condBr 2 384 [] 295 [42, 41, 40, 39, 38, 37, 36, 35, 8, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12] := rfl
  let a294 : List Val := a292.take 28 ++ [.int .w64 (BitVec.zeroExtend 64 z0), .int .w64 (BitVec.zeroExtend 64 z2), .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row))]
  change BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop 294 a294 [] _ arm64BufRawSem
  refine BufReaches.step_blk_eq hBlk294 hOps294 ?_
  let s294 := a294.reverse.map SymVal.val
  have h294Pre : a294.reverse = s294.map (SymVal.eval (fun _ => 0#64)) :=
    (list_map_symVal_eval _ _).symm
  rw [h294Pre]
  refine bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) _ (rfl : stepMlKemOpsFast _ _ _ _ [] = some (_, [])) ?_
  refine buf_step_load_cell (idx := 0) (c := .init zetasPtr .discarded zetaAtom.bytes)
    (a := zetasPtr + BitVec.ofNat 64 (2 * (64 + 4 * c + 1))) (v := .int .w16 z1)
    (by dsimp only [s294, a294, a292, List.reverse, List.reverseAux, List.map, List.take, List.append, envGet,
          List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
        simp only [evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte, hAddr1])
    rfl (bufCell_read_w16_zeta (by omega)) ?_
  rw [show (.int .w16 z1 :: _) = ((.val (.int .w16 z1) :: _).map (SymVal.eval (fun _ => 0#64))) from rfl]
  refine bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) _
    (rfl : stepMlKemOpsFast _ _ _ _ [] = some (_, [])) ?_
  simp only [evalPromotedOps, hTerm294, evalPromotedTerm, envGet_map_symVal, envGetList_map_symVal]
  dsimp only [symEnvGet, s294, a294, a292, List.reverse, List.reverseAux, List.map, List.take, List.append,
    List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
  simp only [evalCorePureOp, evalBinOp, evalCmpPred, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, Val.asBool, ↓reduceDIte, W.bits,
    show ((BitVec.zeroExtend 64 z1).truncate 32 - 32768#32 == 0#32) = false from
      zetaTableAt_sub_32768_ne_zero (64 + 4 * c + 1) (by omega), Bool.false_eq_true, ↓reduceIte]
  refine BufFuncMReaches.ret ?_
  -- Block 295
  have hBlk295 : mlkemV5KyberDec_l1.blocks[295]? = some ((mlkemV5KyberDec_l1.blocks[295]?).getD default) := rfl
  have hOps295 : (promoteBlock Mem2RegPlan.empty 295 ((mlkemV5KyberDec_l1.blocks[295]?).getD default)).ops =
      (((mlkemV5KyberDec_l1.blocks[295]?).getD default).ops.take 2).map .orig ++
      (.orig (.load .w16 11) ::
        ((((mlkemV5KyberDec_l1.blocks[295]?).getD default).ops.drop 3).map .orig ++ [])) := rfl
  have hTerm295 : ((mlkemV5KyberDec_l1.blocks[295]?).getD default).term =
      .condBr 2 385 [] 296 [43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 8, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 10, 20, 19, 18, 17, 16, 15, 14, 13, 12] := rfl
  let a295 : List Val := a294.take 8 ++ [.int .w64 (BitVec.zeroExtend 64 z1)] ++ a294.drop 8
  change BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop 295 a295 [] _ arm64BufRawSem
  refine BufReaches.step_blk_eq hBlk295 hOps295 ?_
  let s295 := a295.reverse.map SymVal.val
  have h295Pre : a295.reverse = s295.map (SymVal.eval (fun _ => 0#64)) :=
    (list_map_symVal_eval _ _).symm
  rw [h295Pre]
  refine bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) _ (rfl : stepMlKemOpsFast _ _ _ _ [] = some (_, [])) ?_
  refine buf_step_load_cell (idx := 0) (c := .init zetasPtr .discarded zetaAtom.bytes)
    (a := zetasPtr + BitVec.ofNat 64 (2 * (64 + 4 * c + 3))) (v := .int .w16 z3)
    (by dsimp only [s295, a295, a294, a292, List.take, List.drop, List.cons_append, List.nil_append,
          List.reverse, List.reverseAux, List.map, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
        exact congrArg (Val.int .w64) hAddr3)
    rfl (bufCell_read_w16_zeta (by omega)) ?_
  rw [show (.int .w16 z3 :: _) = ((.val (.int .w16 z3) :: _).map (SymVal.eval (fun _ => 0#64))) from rfl]
  refine bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) _
    (rfl : stepMlKemOpsFast _ _ _ _ [] = some (_, [])) ?_
  simp only [evalPromotedOps, hTerm295, evalPromotedTerm, envGet_map_symVal, envGetList_map_symVal]
  dsimp only [symEnvGet, s295, a295, a294, a292, List.take, List.drop, List.cons_append, List.nil_append,
    List.reverse, List.reverseAux, List.map, List.append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
  simp only [evalCorePureOp, evalBinOp, evalCmpPred, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, Val.asBool, ↓reduceDIte, W.bits,
    show ((BitVec.zeroExtend 64 z3).truncate 32 - 32768#32 == 0#32) = false from
      zetaTableAt_sub_32768_ne_zero (64 + 4 * c + 3) (by omega), Bool.false_eq_true, ↓reduceIte, hAddrNext]
  exact BufFuncMReaches.ret hCont

private theorem b296_neg16_trunc (z : BitVec 16) :
    (BitVec.zeroExtend 64 (0#32 - (BitVec.zeroExtend 64 z).truncate 32)).truncate 16 = -z := by
  bv_solve

private theorem b296_zext128_zext64 (z : BitVec 16) :
    ((BitVec.zeroExtend 64 z).truncate 32).zeroExtend 128 = (z.zeroExtend 32).zeroExtend 128 := by
  bv_solve

private theorem b296_trunc16_zext64 (z : BitVec 16) :
    (BitVec.zeroExtend 64 z).truncate 16 = z := by
  bv_solve

private theorem b296_body_step_eq
    (ab : AllocaId → BitVec 64) (zetasPtr x29Val : BitVec 64) (row j c : Nat) (hc : c < 16)
    (r0 r1 a0 a1 : BitVec 128) (z0 z1 z2 z3 : BitVec 16) :
    let a296 : List Val :=
      [ .int .w64 20159#64, .int .w64 (BitVec.ofNat 64 (512 * (j + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
        .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * j)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
        .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
        .int .w64 (BitVec.zeroExtend 64 z1),
        .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
        .int .w64 (BitVec.zeroExtend 64 z3),
        .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
        .v128 (dup8x16 1024#16), .v128 0x01000100050405040302030207060706#128,
        .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 (row + 1)),
        .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
        .int .w64 (ab 0 + 26448#64), .int .w64 (zetasPtr + BitVec.ofNat 64 (134 + 8 * (c + 1))),
        .int .w64 62209#64, .int .w64 3329#64, .int .w64 (ab 0 + 14560#64),
        .int .w64 (BitVec.ofNat 64 (32 * c)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (26448 + 512 * j)),
        .int .w64 (zetasPtr + 134#64),
        .int .w64 (BitVec.zeroExtend 64 z0),
        .int .w64 (BitVec.zeroExtend 64 z2),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ]
    let sPre : List SymVal :=
      [ .val (.v128 r1),
        .val (.int .w64 (ab 0 + BitVec.ofNat 64 (26448 + 512 * j) + BitVec.ofNat 64 (32 * c) + 16#64)),
        .val (.int .w64 16#64),
        .val (.v128 a1),
        .val (.int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * j) + BitVec.ofNat 64 (32 * c) + 16#64)),
        .val (.int .w64 16#64),
        .val (.v128 a0),
        .val (.v128 r0),
        .val (.int .w64 (ab 0 + BitVec.ofNat 64 (26448 + 512 * j) + BitVec.ofNat 64 (32 * c))),
        .val (.int .w64 (ab 0 + BitVec.ofNat 64 (26448 + 512 * j) + BitVec.ofNat 64 (32 * c))),
        .val (.int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * j) + BitVec.ofNat 64 (32 * c))) ] ++
      a296.reverse.map SymVal.val
    let opsBody := (((mlkemV5KyberDec_l1.blocks[296]?).getD default).ops.drop 11).take 76
    let res := nttMulChunkVecs a0 a1 r0 r1 z0 z1 z2 z3
    ∃ senv1,
      stepMlKemOpsFast (fun _ => none) (fun _ => none) opsBody sPre [] = some (senv1, []) ∧
      (symEnvGet senv1 39).eval (fun _ => 0#64) = .int .w64 (ab 0 + BitVec.ofNat 64 (14560 + 32 * c)) ∧
      (symEnvGet senv1 1).eval (fun _ => 0#64) = .v128 res.1 ∧
      (symEnvGet senv1 0).eval (fun _ => 0#64) = .v128 res.2 ∧
      (symEnvGet senv1 30).eval (fun _ => 0#64) = .bool (decide (c + 1 = 16)) ∧
      ([119, 118, 117, 116, 115, 114, 113, 112, 110, 109, 108, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 37, 91, 90, 87].map
        (symEnvGet senv1)).map (SymVal.eval (fun _ => 0#64)) =
        [ .int .w64 20159#64, .int .w64 (BitVec.ofNat 64 (512 * (j + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
          .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * j)),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
          .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
          .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
          .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
          .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
          .v128 (dup8x16 1024#16), .v128 0x01000100050405040302030207060706#128,
          .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 (row + 1)),
          .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
          .int .w64 (ab 0 + 26448#64), .int .w64 (zetasPtr + BitVec.ofNat 64 (134 + 8 * (c + 1))),
          .int .w64 62209#64, .int .w64 3329#64, .int .w64 (ab 0 + 14560#64),
          .int .w64 (BitVec.ofNat 64 (32 * (c + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (26448 + 512 * j)),
          .int .w64 (zetasPtr + 134#64),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ] ∧
      ([119, 118, 117, 116, 115, 114, 113, 112, 110, 109, 108, 106, 105, 104, 103, 102, 74, 75, 101, 100, 99, 98, 97, 95, 94, 93, 90, 87].map
        (symEnvGet senv1)).map (SymVal.eval (fun _ => 0#64)) =
        [ .int .w64 20159#64, .int .w64 (BitVec.ofNat 64 (512 * (j + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
          .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * j)),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
          .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
          .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
          .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
          .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
          .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16), .v128 (dup8x16 62209#16),
          .v128 0x01000100050405040302030207060706#128,
          .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 (row + 1)),
          .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
          .int .w64 (ab 0 + 26448#64), .int .w64 62209#64, .int .w64 3329#64,
          .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ] := by
  have hAcc : ab 0 + 14560#64 + BitVec.ofNat 64 (32 * c) = ab 0 + BitVec.ofNat 64 (14560 + 32 * c) :=
    bv64_add_ofNat_assoc (ab 0) 14560 (32 * c)
  have hC1 : BitVec.ofNat 64 (32 * c) + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) :=
    bv64_ofNat_add (32 * c) 32
  have hCmp : (BitVec.ofNat 64 (32 * (c + 1)) - 512#64 == 0#64) = decide (c + 1 = 16) := by
    have hAll : ∀ i : Fin 16, (BitVec.ofNat 64 (32 * (i.val + 1)) - 512#64 == 0#64) = decide (i.val + 1 = 16) := by
      decide
    exact hAll ⟨c, hc⟩
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [List.reverse, List.reverseAux, List.append, List.map, symEnvGet,
      List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
    simp only [evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte, hAcc]
  · dsimp only [List.reverse, List.reverseAux, List.append, List.map, symEnvGet,
      List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
    simp only [evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte, W.bits,
      b296_neg16_trunc, b296_zext128_zext64, b296_trunc16_zext64,
      show BitVec.truncate 16 62209#64 = 62209#16 from rfl,
      show BitVec.truncate 16 3329#64 = 3329#16 from rfl,
      nttMulChunkVecs, Encaps2NttMulPure.unshufflePair]
  · dsimp only [List.reverse, List.reverseAux, List.append, List.map, symEnvGet,
      List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
    simp only [evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte, W.bits,
      b296_neg16_trunc, b296_zext128_zext64, b296_trunc16_zext64,
      show BitVec.truncate 16 62209#64 = 62209#16 from rfl,
      show BitVec.truncate 16 3329#64 = 3329#16 from rfl,
      nttMulChunkVecs, Encaps2NttMulPure.unshufflePair]
  · dsimp only [List.reverse, List.reverseAux, List.append, List.map, symEnvGet,
      List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
    simp only [evalCorePureOp, evalBinOp, evalCmpPred, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte, hC1, hCmp]
  · dsimp only [List.reverse, List.reverseAux, List.append, List.map, symEnvGet,
      List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
    simp only [evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte, hC1]
  · dsimp only [List.reverse, List.reverseAux, List.append, List.map, symEnvGet,
      List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
    rfl

private theorem b292_to_b297_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    {zetasPtr x29Val : BitVec 64} {row j : Nat} {aPoly rPoly : Poly16}
    {accBytes0 : List (BitVec 8)}
    (hAccLen : accBytes0.length = 512)
    (hCont :
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop 297
        [ .int .w64 20159#64, .int .w64 (BitVec.ofNat 64 (512 * (j + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
          .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * j)),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
          .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
          .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
          .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
          .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
          .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16), .v128 (dup8x16 62209#16),
          .v128 0x01000100050405040302030207060706#128,
          .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 (row + 1)),
          .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
          .int .w64 (ab 0 + 26448#64), .int .w64 62209#64, .int .w64 3329#64,
          .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ] []
        [ .init zetasPtr .discarded zetaAtom.bytes,
          .init (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * j)) .full (poly16ToBytes aPoly),
          .init (ab 0 + BitVec.ofNat 64 (26448 + 512 * j)) .full (poly16ToBytes rPoly),
          .init (ab 0 + 14560#64) .full (poly16ToBytes (neonPolyNttMul16 aPoly rPoly)) ] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop 292
      [ .int .w64 20159#64, .int .w64 (BitVec.ofNat 64 (512 * (j + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
        .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * j)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
        .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
        .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
        .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
        .v128 (dup8x16 1024#16), .v128 0x01000100050405040302030207060706#128,
        .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 (row + 1)),
        .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
        .int .w64 (ab 0 + 26448#64), .int .w64 (zetasPtr + 134#64),
        .int .w64 62209#64, .int .w64 3329#64, .int .w64 (ab 0 + 14560#64),
        .int .w64 0#64, .int .w64 (ab 0 + BitVec.ofNat 64 (26448 + 512 * j)),
        .int .w64 (zetasPtr + 134#64),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ] []
      [ .init zetasPtr .discarded zetaAtom.bytes,
        .init (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * j)) .full (poly16ToBytes aPoly),
        .init (ab 0 + BitVec.ofNat 64 (26448 + 512 * j)) .full (poly16ToBytes rPoly),
        .init (ab 0 + 14560#64) .full accBytes0 ] arm64BufRawSem := by
  let prodPoly := neonPolyNttMul16 aPoly rPoly
  let Inv : Nat → List Val → RegEnv → BufMem → Prop := fun rem vs rs m =>
    rem ≤ 16 ∧ rem > 0 ∧
    let c := 16 - rem
    rs = [] ∧
    vs = [ .int .w64 20159#64, .int .w64 (BitVec.ofNat 64 (512 * (j + 1))),
           .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
           .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
           .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * j)),
           .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
           .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
           .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
           .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
           .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
           .v128 (dup8x16 1024#16), .v128 0x01000100050405040302030207060706#128,
           .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 (row + 1)),
           .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
           .int .w64 (ab 0 + 26448#64), .int .w64 (zetasPtr + BitVec.ofNat 64 (134 + 8 * c)),
           .int .w64 62209#64, .int .w64 3329#64, .int .w64 (ab 0 + 14560#64),
           .int .w64 (BitVec.ofNat 64 (32 * c)),
           .int .w64 (ab 0 + BitVec.ofNat 64 (26448 + 512 * j)),
           .int .w64 (zetasPtr + 134#64),
           .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ] ∧
    ∃ acc : List (BitVec 8),
      m = [ .init zetasPtr .discarded zetaAtom.bytes,
            .init (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * j)) .full (poly16ToBytes aPoly),
            .init (ab 0 + BitVec.ofNat 64 (26448 + 512 * j)) .full (poly16ToBytes rPoly),
            .init (ab 0 + 14560#64) .full acc ] ∧
      acc.length = 512 ∧
      ∀ (k : Nat) (hk : k < 32), k < 2 * c →
        (acc.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 prodPoly ⟨k, hk⟩))
  refine BufReaches.loop_nat 292 Inv Stop (fun rem vs rs m ih hInv => by
    rcases hInv with ⟨hRemLe, hRemPos, rfl, rfl, acc, rfl, hAccL, hAccCh⟩
    set c := 16 - rem
    have hc : c < 16 := by omega
    refine b292_to_b295_step_eq ab zetasPtr x29Val row j c hc ?_
    -- Block 296
    have hBlk296 : mlkemV5KyberDec_l1.blocks[296]? = some ((mlkemV5KyberDec_l1.blocks[296]?).getD default) := rfl
    let ops296 := ((mlkemV5KyberDec_l1.blocks[296]?).getD default).ops
    have hOps296 : (promoteBlock Mem2RegPlan.empty 296 ((mlkemV5KyberDec_l1.blocks[296]?).getD default)).ops =
        (ops296.take 3).map .orig ++
        (.orig (.load .w128 0) :: .orig (.load .w128 3) ::
          (((ops296.drop 5).take 2).map .orig ++
          (.orig (.load .w128 0) ::
            (((ops296.drop 8).take 2).map .orig ++
            (.orig (.load .w128 0) ::
              (((ops296.drop 11).take 76).map .orig ++
              (.orig (.store .w128 39 1) ::
                .orig (.pure (.const .w64 16#64) []) ::
                .orig (.pure (.bin .add .w64) [40, 0]) ::
                .orig (.store .w128 0 2) ::
                .orig (.pure .boolNot [32]) :: []))))))) := rfl
    have hTerm296 : ((mlkemV5KyberDec_l1.blocks[296]?).getD default).term =
        .condBr 0 292 [122, 121, 120, 119, 118, 117, 116, 115, 113, 112, 111, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 40, 94, 93, 90]
          297 [122, 121, 120, 119, 118, 117, 116, 115, 113, 112, 111, 109, 108, 107, 106, 105, 77, 78, 104, 103, 102, 101, 100, 98, 97, 96, 93, 90] := rfl
    refine BufReaches.step_blk_eq hBlk296 hOps296 ?_
    let r0 := PolyVec128 rPoly ⟨2 * c, by omega⟩
    let r1 := PolyVec128 rPoly ⟨2 * c + 1, by omega⟩
    let a0 := PolyVec128 aPoly ⟨2 * c, by omega⟩
    let a1 := PolyVec128 aPoly ⟨2 * c + 1, by omega⟩
    let z0 := zetaTableAt (64 + 4 * c)
    let z1 := zetaTableAt (64 + 4 * c + 1)
    let z2 := zetaTableAt (64 + 4 * c + 2)
    let z3 := zetaTableAt (64 + 4 * c + 3)
    have hR0 : BufCell.read (.init (ab 0 + BitVec.ofNat 64 (26448 + 512 * j)) .full (poly16ToBytes rPoly))
        (ab 0 + BitVec.ofNat 64 (26448 + 512 * j) + BitVec.ofNat 64 (32 * c)) .w128 = some (.v128 r0) :=
      bufCell_read_w128_off (by rw [poly16ToBytes_length]; decide) (by rw [poly16ToBytes_length]; omega)
        (by rw [show 32 * c = 16 * (2 * c) by omega]; exact chunk16_of_poly16ToBytes rPoly (by omega))
    have hA0 : BufCell.read (.init (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * j)) .full (poly16ToBytes aPoly))
        (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * j) + BitVec.ofNat 64 (32 * c)) .w128 = some (.v128 a0) :=
      bufCell_read_w128_off (by rw [poly16ToBytes_length]; decide) (by rw [poly16ToBytes_length]; omega)
        (by rw [show 32 * c = 16 * (2 * c) by omega]; exact chunk16_of_poly16ToBytes aPoly (by omega))
    have hA1 : BufCell.read (.init (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * j)) .full (poly16ToBytes aPoly))
        (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * j) + BitVec.ofNat 64 (32 * c) + 16#64) .w128 = some (.v128 a1) := by
      rw [bv64_add_ofNat_assoc]
      exact bufCell_read_w128_off (by rw [poly16ToBytes_length]; decide) (by rw [poly16ToBytes_length]; omega)
        (by rw [show 32 * c + 16 = 16 * (2 * c + 1) by omega]; exact chunk16_of_poly16ToBytes aPoly (by omega))
    have hR1 : BufCell.read (.init (ab 0 + BitVec.ofNat 64 (26448 + 512 * j)) .full (poly16ToBytes rPoly))
        (ab 0 + BitVec.ofNat 64 (26448 + 512 * j) + BitVec.ofNat 64 (32 * c) + 16#64) .w128 = some (.v128 r1) := by
      rw [bv64_add_ofNat_assoc]
      exact bufCell_read_w128_off (by rw [poly16ToBytes_length]; decide) (by rw [poly16ToBytes_length]; omega)
        (by rw [show 32 * c + 16 = 16 * (2 * c + 1) by omega]; exact chunk16_of_poly16ToBytes rPoly (by omega))
    -- Step ops 0..10 (3 pure + 4 loads + 4 pure)
    rw [← list_map_symVal_eval (fun _ => 0#64) ([.int .w64 20159#64, .int .w64 (BitVec.ofNat 64 (512 * (j + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
        .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * j)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
        .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
        .int .w64 (BitVec.zeroExtend 64 z1),
        .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
        .int .w64 (BitVec.zeroExtend 64 z3),
        .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
        .v128 (dup8x16 1024#16), .v128 0x01000100050405040302030207060706#128,
        .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 (row + 1)),
        .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
        .int .w64 (ab 0 + 26448#64), .int .w64 (zetasPtr + BitVec.ofNat 64 (134 + 8 * (c + 1))),
        .int .w64 62209#64, .int .w64 3329#64, .int .w64 (ab 0 + 14560#64),
        .int .w64 (BitVec.ofNat 64 (32 * c)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (26448 + 512 * j)),
        .int .w64 (zetasPtr + 134#64),
        .int .w64 (BitVec.zeroExtend 64 z0),
        .int .w64 (BitVec.zeroExtend 64 z2),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row))].reverse)]
    refine bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) _ (rfl : stepMlKemOpsFast _ _ _ _ [] = some (_, [])) ?_
    refine buf_step_load_cell (idx := 2) (hGet := rfl) (hRead := hR0)
      (by dsimp only [List.reverse, List.reverseAux, List.map, envGet]
          simp only [List.getD_cons_zero, List.getD_cons_succ, SymVal.eval, evalCorePureOp,
            evalBinOp, argAt, Val.asInt, ↓reduceDIte]) ?_
    refine buf_step_load_cell (idx := 1) (hGet := rfl) (hRead := hA0)
      (by dsimp only [List.reverse, List.reverseAux, List.map, envGet]
          simp only [List.getD_cons_zero, List.getD_cons_succ, SymVal.eval, evalCorePureOp,
            evalBinOp, argAt, Val.asInt, ↓reduceDIte]) ?_
    rw [show (.v128 a0 :: .v128 r0 :: _) = ((.val (.v128 a0) :: .val (.v128 r0) :: _).map (SymVal.eval (fun _ => 0#64))) from rfl]
    refine bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) _ (rfl : stepMlKemOpsFast _ _ _ _ [] = some (_, [])) ?_
    refine buf_step_load_cell (idx := 1) (hGet := rfl) (hRead := hA1)
      (by dsimp only [List.reverse, List.reverseAux, List.map, envGet]
          simp only [List.getD_cons_zero, List.getD_cons_succ, SymVal.eval, evalCorePureOp,
            evalBinOp, argAt, Val.asInt, ↓reduceDIte]) ?_
    rw [show (.v128 a1 :: _) = ((.val (.v128 a1) :: _).map (SymVal.eval (fun _ => 0#64))) from rfl]
    refine bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) _ (rfl : stepMlKemOpsFast _ _ _ _ [] = some (_, [])) ?_
    refine buf_step_load_cell (idx := 2) (hGet := rfl) (hRead := hR1)
      (by dsimp only [List.reverse, List.reverseAux, List.map, envGet]
          simp only [List.getD_cons_zero, List.getD_cons_succ, SymVal.eval, evalCorePureOp,
            evalBinOp, argAt, Val.asInt, ↓reduceDIte]) ?_
    -- Rewrite env to match b296_body_step_eq
    rcases b296_body_step_eq ab zetasPtr x29Val row j c hc r0 r1 a0 a1 z0 z1 z2 z3 with
      ⟨senv1, hStBody, hPtr0, hOut0, hOut1, hDoneFlag, hArgsLoop, hArgsExit⟩
    refine Eq.ndrec (motive := fun e => BufFuncMReaches _
      (evalPromotedOps symAddr ab tls _ e [] _) _ _)
      (bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
        (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) _ hStBody ?_) ?_
    swap
    · dsimp only [List.reverse, List.reverseAux, List.map]
      simp only [List.cons_append, List.nil_append, SymVal.eval, evalCorePureOp, evalBinOp,
        argAt, Val.asInt, List.getD_cons_zero, List.getD_cons_succ, ↓reduceDIte]
      rfl
    -- Store 0 at ab 0 + 14560 + 32*c
    let res := nttMulChunkVecs a0 a1 r0 r1 z0 z1 z2 z3
    have hResEq : res = (PolyVec128 prodPoly ⟨2 * c, by omega⟩, PolyVec128 prodPoly ⟨2 * c + 1, by omega⟩) :=
      nttMulChunkVecs_eq_polyVec128 aPoly rPoly c hc
    have hW0 : BufCell.write (.init (ab 0 + 14560#64) .full acc)
        (ab 0 + BitVec.ofNat 64 (14560 + 32 * c)) .w128 (.v128 res.1) =
        some [.init (ab 0 + 14560#64) .full (updateBytes acc (32 * c) (Val.encodeLE .w128 (.v128 res.1)))] := by
      rw [show ab 0 + BitVec.ofNat 64 (14560 + 32 * c) = ab 0 + 14560#64 + BitVec.ofNat 64 (32 * c) from
        (bv64_add_ofNat_assoc (ab 0) 14560 (32 * c)).symm]
      exact bufCell_write_w128_off res.1 (by omega) (by omega)
    refine buf_step_store_cell (idx := 3) (hGet := rfl) (hWrite := hW0)
      (by rw [envGet_map_symVal]; exact hPtr0)
      (by rw [envGet_map_symVal]; exact hOut0) ?_
    -- Op 88 (const 16#64) & Op 89 (add [40, 0])
    refine buf_step_pure_val (v := .int .w64 16#64) rfl ?_
    refine buf_step_pure_val (v := .int .w64 (ab 0 + 14560#64 + BitVec.ofNat 64 (32 * c + 16)))
      (by change evalCorePureOp symAddr ab tls (.bin .add .w64)
            [envGet (List.map (SymVal.eval fun _ => 0#64) senv1) 39, .int .w64 16#64] = _
          rw [envGet_map_symVal, hPtr0]
          simp only [evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ,
            Val.asInt, ↓reduceDIte]
          rw [← bv64_add_ofNat_assoc (ab 0) 14560 (32 * c), bv64_add_ofNat_assoc]) ?_
    let acc1 := updateBytes acc (32 * c) (Val.encodeLE .w128 (.v128 res.1))
    have hAcc1L : acc1.length = 512 :=
      (updateBytes_length_eq (by rw [encodeLE_w128_length, hAccL]; omega)).trans hAccL
    have hW1 : BufCell.write (.init (ab 0 + 14560#64) .full acc1)
        (ab 0 + 14560#64 + BitVec.ofNat 64 (32 * c + 16)) .w128 (.v128 res.2) =
        some [.init (ab 0 + 14560#64) .full (updateBytes acc1 (32 * c + 16) (Val.encodeLE .w128 (.v128 res.2)))] :=
      bufCell_write_w128_off res.2 (by omega) (by omega)
    refine buf_step_store_cell (idx := 3) (hGet := rfl) (hWrite := hW1) rfl
      (by change envGet (List.map (SymVal.eval fun _ => 0#64) senv1) 0 = _; rw [envGet_map_symVal]; exact hOut1) ?_
    -- Op 91 (boolNot [32]) + Term.condBr
    refine buf_step_pure_val (v := .bool (!(decide (c + 1 = 16))))
      (by change evalCorePureOp symAddr ab tls .boolNot
            [envGet (List.map (SymVal.eval fun _ => 0#64) senv1) 30] = _
          rw [envGet_map_symVal, hDoneFlag]; rfl) ?_
    simp only [evalPromotedOps, hTerm296, evalPromotedTerm]
    dsimp only [envGet, List.getD_cons_zero]
    let acc2 := updateBytes acc1 (32 * c + 16) (Val.encodeLE .w128 (.v128 res.2))
    have hAcc2L : acc2.length = 512 :=
      (updateBytes_length_eq (by rw [encodeLE_w128_length, hAcc1L]; omega)).trans hAcc1L
    have hAcc2Ch : ∀ (k : Nat) (hk : k < 2 * (c + 1)),
        (acc2.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 prodPoly ⟨k, by omega⟩)) := by
      intro k hk
      by_cases hk1 : k = 2 * c + 1
      · subst hk1
        have hEq := updateBytes_chunk16_eq (bs := acc1) (k := 2 * c + 1) (v := res.2) (by omega)
        rw [show 16 * (2 * c + 1) = 32 * c + 16 by omega] at hEq ⊢
        simpa [acc2, hResEq] using hEq
      · have hNe1 := updateBytes_chunk16_ne (bs := acc1) (k := 2 * c + 1) (j := k) (v := res.2) hk1 (by omega) (by omega)
        rw [show 16 * (2 * c + 1) = 32 * c + 16 by omega] at hNe1
        rw [show (acc2.drop (16 * k)).take 16 = (acc1.drop (16 * k)).take 16 from hNe1]
        by_cases hk0 : k = 2 * c
        · subst hk0
          have hEq := updateBytes_chunk16_eq (bs := acc) (k := 2 * c) (v := res.1) (by omega)
          rw [show 16 * (2 * c) = 32 * c by omega] at hEq ⊢
          simpa [acc1, hResEq] using hEq
        · have hNe0 := updateBytes_chunk16_ne (bs := acc) (k := 2 * c) (j := k) (v := res.1) hk0 (by omega) (by omega)
          rw [show 16 * (2 * c) = 32 * c by omega] at hNe0
          rw [show (acc1.drop (16 * k)).take 16 = (acc.drop (16 * k)).take 16 from hNe0]
          exact hAccCh k (by omega) (by omega)
    by_cases hLast : c + 1 = 16
    · simp only [hLast, decide_true, Bool.not_true, Val.asBool]
      refine BufFuncMReaches.ret ?_
      dsimp only []
      rw [show envGetList (.bool false :: .int .w64 (ab 0 + 14560#64 + BitVec.ofNat 64 (32 * c + 16)) ::
          .int .w64 16#64 :: List.map (SymVal.eval fun _ => 0#64) senv1)
          [122, 121, 120, 119, 118, 117, 116, 115, 113, 112, 111, 109, 108, 107, 106, 105, 77, 78, 104, 103, 102, 101, 100, 98, 97, 96, 93, 90] =
          envGetList (List.map (SymVal.eval fun _ => 0#64) senv1)
          [119, 118, 117, 116, 115, 114, 113, 112, 110, 109, 108, 106, 105, 104, 103, 102, 74, 75, 101, 100, 99, 98, 97, 95, 94, 93, 90, 87] from rfl,
        envGetList_map_symVal, hArgsExit]
      have hAcc2Full : acc2 = poly16ToBytes (neonPolyNttMul16 aPoly rPoly) :=
        eq_poly16ToBytes_of_chunk16 hAcc2L fun k hk => hAcc2Ch k (by omega)
      simpa [BufMem.replaceAt, acc2, hAcc2Full] using hCont
    · simp only [hLast, decide_false, Bool.not_false, Val.asBool]
      refine BufFuncMReaches.ret ?_
      dsimp only []
      rw [show envGetList (.bool true :: .int .w64 (ab 0 + 14560#64 + BitVec.ofNat 64 (32 * c + 16)) ::
          .int .w64 16#64 :: List.map (SymVal.eval fun _ => 0#64) senv1)
          [122, 121, 120, 119, 118, 117, 116, 115, 113, 112, 111, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 40, 94, 93, 90] =
          envGetList (List.map (SymVal.eval fun _ => 0#64) senv1)
          [119, 118, 117, 116, 115, 114, 113, 112, 110, 109, 108, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 37, 91, 90, 87] from rfl,
        envGetList_map_symVal, hArgsLoop]
      refine ih (rem - 1) (by omega) _ [] _ ⟨by omega, by omega, rfl, ?_, acc2, ?_, hAcc2L, ?_⟩
      · have hCeq : 16 - (rem - 1) = c + 1 := by omega
        rw [hCeq]
      · rfl
      · intro k hk hlt
        exact hAcc2Ch k (by omega))
    16 _ [] _ ⟨by omega, by omega, rfl, rfl, accBytes0, rfl, hAccLen, fun k _ hk => by omega⟩

private theorem updateBytes_getElem?_disjoint {bs patch : List (BitVec 8)} {off i : Nat}
    (hRange : off + patch.length ≤ bs.length) (hDisj : i < off ∨ off + patch.length ≤ i) :
    (updateBytes bs off patch)[i]? = bs[i]? := by
  simp only [updateBytes]
  rcases hDisj with hLt | hGe
  · rw [List.getElem?_append_left (by simp; omega),
        List.getElem?_append_left (by simp; omega),
        List.getElem?_take_of_lt hLt]
  · rw [List.getElem?_append_right (by simp; omega),
        List.length_append, List.length_take,
        show min off bs.length = off by omega, List.getElem?_drop]
    exact congrArg (bs[·]?) (by omega)

private theorem updateBytes_take_disjoint {bs patch : List (BitVec 8)} {off off1 len1 : Nat}
    (hRange : off + patch.length ≤ bs.length)
    (hDisj : off1 + len1 ≤ off ∨ off + patch.length ≤ off1) :
    ((updateBytes bs off patch).drop off1).take len1 = (bs.drop off1).take len1 := by
  apply List.ext_getElem?; intro j
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · rename_i hj
    exact updateBytes_getElem?_disjoint hRange (by omega)
  · rfl

private theorem lookupNat_filter_key {α : Type} (l : List (Nat × α)) (q : Nat → Bool) (k : Nat) :
    lookupNat (l.filter (fun p => q p.1)) k = if q k then lookupNat l k else none := by
  induction l with
  | nil => simp [lookupNat]
  | cons hd tl ih =>
      rcases hd with ⟨k0, v0⟩
      by_cases hq : q k0 = true
      · simp only [List.filter_cons, hq, ↓reduceIte, lookupNat]
        by_cases hk : k0.beq k = true
        · have hkEq : k0 = k := Nat.beq_eq.mp hk
          subst hkEq
          simp [hq]
        · simp only [hk, Bool.false_eq_true, ↓reduceIte]
          exact ih
      · simp only [List.filter_cons, hq, Bool.false_eq_true, ↓reduceIte]
        by_cases hk : k0.beq k = true
        · have hkEq : k0 = k := Nat.beq_eq.mp hk
          subst hkEq
          rw [ih]; simp [hq]
        · rw [ih]; simp [lookupNat, hk]

private def symBufStore128Flat (sb : SymBuf) (off : Nat) (v : BitVec 128) : Option SymBuf :=
  match sb with
  | ⟨b, l, .full, _, ch16, c16, c8⟩ =>
      if Nat.ble l (2 ^ 64) && Nat.ble (off + 16) l && Nat.beq (off % 16) 0 then
        some ⟨b, l, .full, none, ch16, (off, v) :: c16,
          match c8 with
          | [] => []
          | _ => c8.filter (fun p => Nat.ble (p.1 + 8) off || Nat.ble (off + 16) p.1)⟩
      else none
  | _ => none

private theorem symBufStore128Flat_base {sb sb' : SymBuf} {off : Nat} {v : BitVec 128}
    (h : symBufStore128Flat sb off v = some sb') : sb'.base = sb.base := by
  unfold symBufStore128Flat at h
  split at h
  · split at h <;> cases h; rfl
  · cases h

private theorem symBufStore128Flat_sound {sb sb' : SymBuf} {c : BufCell} {off : Nat} {v : BitVec 128}
    (hM : sb.Matches c) (hSt : symBufStore128Flat sb off v = some sb') :
    ∃ bs', c.write (sb.base + BitVec.ofNat 64 off) .w128 (.v128 v) =
      some [.init sb.base .full bs'] ∧ sb'.Matches (.init sb.base .full bs') := by
  unfold symBufStore128Flat at hSt
  split at hSt
  · rename_i b l cb ch16 c16 c8
    split at hSt
    · rename_i hCond
      cases hSt
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hCond
      rcases hCond with ⟨⟨hBound, hRange⟩, hMod⟩
      rcases hM with ⟨bs, rfl, hLen, _, _, hC16, hC8, hCh16⟩
      dsimp only at hLen hC16 hC8 hCh16 ⊢
      refine ⟨updateBytes bs off (Val.encodeLE .w128 (.v128 v)),
        bufCell_write_w128_off v (by omega) (by omega), ?_⟩
      have hEncL : (Val.encodeLE .w128 (.v128 v)).length = 16 := encodeLE_w128_length v
      have hNewLen : (updateBytes bs off (Val.encodeLE .w128 (.v128 v))).length = l := by
        rw [updateBytes_length_eq (by omega), hLen]
      refine ⟨_, rfl, hNewLen, hBound, (fun _ h => nomatch h), ?_, ?_, ?_⟩
      · intro off1 v1 hLk
        dsimp only at hLk ⊢
        simp only [lookupNat] at hLk
        by_cases hEq : off.beq off1 = true
        · simp only [hEq, ↓reduceIte, Option.some.injEq] at hLk; subst hLk
          have hOffEq : off = off1 := Nat.beq_eq.mp hEq
          subst hOffEq
          refine ⟨hMod, hRange, ?_⟩
          have hEqCh := updateBytes_chunk16_eq (bs := bs) (k := off / 16) (v := v) (by omega)
          rwa [show 16 * (off / 16) = off by omega] at hEqCh
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hLk
          have hNe : off ≠ off1 := fun h => hEq (Nat.beq_eq.mpr h)
          rcases hC16 off1 v1 hLk with ⟨hM1, hR1, hSl1⟩
          refine ⟨hM1, hR1, ?_⟩
          rw [updateBytes_take_disjoint (by omega) (by omega)]
          exact hSl1
      · intro off1 v1 hLk
        dsimp only at hLk ⊢
        cases c8 with
        | nil => cases hLk
        | cons hd tl =>
            rw [lookupNat_filter_key (q := fun x => Nat.ble (x + 8) off || Nat.ble (off + 16) x)] at hLk
            split at hLk
            · rename_i hDisj
              simp only [Bool.or_eq_true, Nat.ble_eq] at hDisj
              rcases hC8 off1 v1 hLk with ⟨hM1, hR1, hSl1⟩
              refine ⟨hM1, hR1, ?_⟩
              rw [updateBytes_take_disjoint (by omega) (by omega)]
              exact hSl1
            · cases hLk
      · intro f k hF hMiss hLt
        dsimp only at hF hMiss hLt ⊢
        simp only [lookupNat] at hMiss
        by_cases hEq : off.beq (16 * k) = true
        · simp only [hEq, ↓reduceIte] at hMiss; cases hMiss
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hMiss
          have hNe : off ≠ 16 * k := fun h => hEq (Nat.beq_eq.mpr h)
          rw [updateBytes_take_disjoint (by omega) (by omega)]
          exact hCh16 f k hF hMiss hLt
    · cases hSt
  · cases hSt

private def listGetFlat {α : Type} : List α → Nat → Option α
  | [], _ => none
  | hd :: _, 0 => some hd
  | _ :: tl, n + 1 => listGetFlat tl n

private theorem listGetFlat_eq_getElem? {α : Type} : ∀ (l : List α) (n : Nat),
    listGetFlat l n = l[n]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: tl, n + 1 => listGetFlat_eq_getElem? tl n

private def listSetFlat {α : Type} : List α → Nat → α → Option (List α)
  | [], _, _ => none
  | _ :: tl, 0, x => some (x :: tl)
  | hd :: tl, n + 1, x => (listSetFlat tl n x).map (hd :: ·)

private def stepFlatOp (slices : List (Nat × Nat × Nat))
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (op : Op) (senv : List SymVal) (sbufs : List SymBuf) :
    Option (List SymVal × List SymBuf) :=
  match op with
  | .store .w128 ptrVar valVar =>
      match symEnvGet senv ptrVar, symEnvGet senv valVar with
      | .ptr id off, .val (.v128 v) =>
          match listGetFlat sbufs id with
          | some sb =>
              match symBufStore128Flat sb off v with
              | some sb' =>
                  match listSetFlat sbufs id sb' with
                  | some sbufs' => some (senv, sbufs')
                  | none => none
              | none => none
          | none => none
      | _, _ => stepSliceOp slices symMap allocaMap op senv sbufs
  | _ => stepSliceOp slices symMap allocaMap op senv sbufs

private def stepFlatOps (slices : List (Nat × Nat × Nat))
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal) :
    List Op → List SymVal → List SymBuf → Option (List SymVal × List SymBuf)
  | [], senv, sbufs => some (senv, sbufs)
  | op :: rest, senv, sbufs =>
      match stepFlatOp slices symMap allocaMap op senv sbufs with
      | none => none
      | some (senv', sbufs') =>
          match op with
          | .store _ _ _ => stepFlatOps slices symMap allocaMap rest senv' sbufs'
          | _ =>
              strictHead senv' fun senv'' =>
                stepFlatOps slices symMap allocaMap rest senv'' sbufs'

private theorem listSetFlat_preserves_bases {sbufs sbufs' : List SymBuf} {id : Nat} {sb sb' : SymBuf}
    {bases : Nat → BitVec 64}
    (hGet : sbufs[id]? = some sb) (hBase : sb'.base = sb.base)
    (hSet : listSetFlat sbufs id sb' = some sbufs')
    (hBases : ∀ i b, sbufs[i]? = some b → b.base = bases i) :
    ∀ i b, sbufs'[i]? = some b → b.base = bases i := by
  induction sbufs generalizing id sbufs' bases with
  | nil => cases hSet
  | cons hd tl ih =>
      cases id with
      | zero =>
          simp only [listSetFlat, Option.some.injEq] at hSet; subst hSet
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hGet; subst hGet
          intro i b hi
          cases i with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
              rw [hBase]; exact hBases 0 hd rfl
          | succ j => exact hBases (j + 1) b hi
      | succ id' =>
          simp only [listSetFlat, Option.map_eq_some_iff] at hSet
          rcases hSet with ⟨tl', hSet', rfl⟩
          intro i b hi
          cases i with
          | zero => exact hBases 0 b hi
          | succ j =>
              rw [List.getElem?_cons_succ] at hGet hi
              exact ih (bases := fun k => bases (k + 1)) hGet hSet'
                (fun k bk hk => hBases (k + 1) bk (by simpa using hk)) j b hi

private theorem symBufsMatch_replaceAt_flat {sbufs sbufs' : List SymBuf} {m : BufMem}
    {id : Nat} {sb sb' : SymBuf}
    (hMatch : SymBufsMatch sbufs m) (hGet : sbufs[id]? = some sb)
    (hSet : listSetFlat sbufs id sb' = some sbufs') :
    ∃ c, m[id]? = some c ∧ sb.Matches c ∧
      ∀ c', sb'.Matches c' → SymBufsMatch sbufs' (m.replaceAt id [c']) := by
  induction sbufs generalizing id sbufs' m with
  | nil => cases hSet
  | cons hd tl ih =>
      rcases symBufsMatch_cons_elim hMatch with ⟨cm, mrest, rfl, hMhd, hMtl⟩
      cases id with
      | zero =>
          simp only [listSetFlat, Option.some.injEq] at hSet; subst hSet
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hGet; subst hGet
          exact ⟨cm, rfl, hMhd, fun c' hM' => symBufsMatch_cons hM' hMtl⟩
      | succ id' =>
          simp only [listSetFlat, Option.map_eq_some_iff] at hSet
          rcases hSet with ⟨tl', hSet', rfl⟩
          rcases ih hMtl hGet hSet' with ⟨c, hMc, hMsb, hMrep⟩
          exact ⟨c, hMc, hMsb, fun c' hM' => symBufsMatch_cons hMhd (hMrep c' hM')⟩

private theorem bufFuncMReaches_of_stepFlatOps {α : Type}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {bases : Nat → BitVec 64} {slices : List (Nat × Nat × Nat)}
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    (hSlices : ∀ s l i, (s, l, i) ∈ slices → bases i = ab 0 + BitVec.ofNat 64 s)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot)) :
    ∀ (ops : List Op) {rest : List PromotedOp} {senv senv' : List SymVal}
      {sbufs sbufs' : List SymBuf} {regs : RegEnv}
      {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop} {m : BufMem},
      (∀ i sb, sbufs[i]? = some sb → sb.base = bases i) →
      stepFlatOps slices symMap allocaMap ops senv sbufs = some (senv', sbufs') →
      SymBufsMatch sbufs m →
      (∀ m', SymBufsMatch sbufs' m' →
        BufFuncMReaches m'
          (evalPromotedOps symAddr ab tls rest (senv'.map (SymVal.eval bases)) regs k)
          Q arm64BufRawSem) →
      BufFuncMReaches m
        (evalPromotedOps symAddr ab tls (ops.map .orig ++ rest)
          (senv.map (SymVal.eval bases)) regs k)
        Q arm64BufRawSem
  | [], _, _, _, _, _, _, _, _, _, _, hStep, hM, hCont => by
      simp only [stepFlatOps, Option.some.injEq, Prod.mk.injEq] at hStep
      rcases hStep with ⟨rfl, rfl⟩
      exact hCont _ hM
  | op :: ops', rest, senv, senv', sbufs, sbufs', regs, k, Q, m, hBases, hStep, hM, hCont => by
      simp only [stepFlatOps] at hStep
      cases h1 : stepFlatOp slices symMap allocaMap op senv sbufs with
      | none => rw [h1] at hStep; cases hStep
      | some st1 =>
          rcases st1 with ⟨senv1, sbufs1⟩
          rw [h1] at hStep; dsimp only at hStep
          have hRest : stepFlatOps slices symMap allocaMap ops' senv1 sbufs1 = some (senv', sbufs') := by
            cases op <;> simpa [strictHead_val_eq] using hStep
          simp only [List.map_cons, List.cons_append]
          have hFall : stepSliceOp slices symMap allocaMap op senv sbufs = some (senv1, sbufs1) →
              BufFuncMReaches m
                (evalPromotedOps symAddr ab tls (.orig op :: (ops'.map .orig ++ rest))
                  (senv.map (SymVal.eval bases)) regs k)
                Q arm64BufRawSem := fun hEq =>
            bufFuncMReaches_of_stepSliceOpsFast hSlices hSym hAlloca [op] hBases
              (by simp only [stepSliceOpsFast, hEq]; cases op <;> simp [strictHead_val_eq, strictSymBufs_val_eq])
              hM fun m1 hM1 =>
                bufFuncMReaches_of_stepFlatOps hSlices hSym hAlloca ops'
                  (stepSliceOp_preserves_bases hEq hBases) hRest hM1 hCont
          cases op with
          | store w ptrVar valVar =>
              cases w with
              | w128 =>
                  simp only [stepFlatOp] at h1
                  cases hP : symEnvGet senv ptrVar with
                  | ptr id off =>
                      cases hV : symEnvGet senv valVar with
                      | val val0 =>
                          cases val0 with
                          | v128 v =>
                              rw [hP, hV] at h1; dsimp only at h1
                              cases hG : listGetFlat sbufs id with
                              | none => rw [hG] at h1; cases h1
                              | some sb =>
                                  rw [hG] at h1; dsimp only at h1
                                  rw [listGetFlat_eq_getElem?] at hG
                                  cases hSt : symBufStore128Flat sb off v with
                                  | none => rw [hSt] at h1; cases h1
                                  | some sb' =>
                                      rw [hSt] at h1; dsimp only at h1
                                      cases hSet : listSetFlat sbufs id sb' with
                                      | none => rw [hSet] at h1; cases h1
                                      | some sbufsSet =>
                                          rw [hSet] at h1
                                          simp only [Option.some.injEq, Prod.mk.injEq] at h1
                                          rcases h1 with ⟨rfl, rfl⟩
                                          have hBases1 := listSetFlat_preserves_bases hG
                                            (symBufStore128Flat_base hSt) hSet hBases
                                          have hSbBase : sb.base = bases id := hBases id sb hG
                                          rcases symBufsMatch_replaceAt_flat hM hG hSet with ⟨c, hMc, hMsb, hMrep⟩
                                          rcases symBufStore128Flat_sound hMsb hSt with ⟨bs', hWr, hMsb'⟩
                                          have hPtrEval : envGet (senv.map (SymVal.eval bases)) ptrVar =
                                              .int .w64 (sb.base + BitVec.ofNat 64 off) := by
                                            rw [envGet_map_symVal, hP, hSbBase]
                                            cases off with
                                            | zero => simp [SymVal.eval]
                                            | succ _ => rfl
                                          have hValEval : envGet (senv.map (SymVal.eval bases)) valVar = .v128 v := by
                                            rw [envGet_map_symVal, hV]; rfl
                                          exact buf_step_store_cell hPtrEval hValEval hMc hWr
                                            (bufFuncMReaches_of_stepFlatOps hSlices hSym hAlloca ops' hBases1 hRest
                                              (hMrep _ hMsb') hCont)
                          | _ => rw [hP, hV] at h1; exact hFall h1
                      | _ => rw [hP, hV] at h1; exact hFall h1
                  | _ => rw [hP] at h1; exact hFall h1
              | _ => exact hFall h1
          | _ => exact hFall h1

private theorem bufReaches_br_of_stepFlatOps {fn : V4Fn} {Stop : StepOutcome → BufMem → Prop}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {bases : Nat → BitVec 64} {slices : List (Nat × Nat × Nat)}
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {b nextBlk : BlockId} {blk : V4Block} {nextArgs : List VarId}
    {sargs senv' : List SymVal} {sbufs sbufs' : List SymBuf} {rs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[b]? = some blk) (hTerm : blk.term = .br nextBlk nextArgs)
    (hSlices : ∀ s l i, (s, l, i) ∈ slices → bases i = ab 0 + BitVec.ofNat 64 s)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepFlatOps slices symMap allocaMap blk.ops sargs.reverse sbufs = some (senv', sbufs'))
    (hMatch : SymBufsMatch sbufs m)
    (hNext : ∀ m', SymBufsMatch sbufs' m' →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop
        nextBlk ((nextArgs.map (symEnvGet senv')).map (SymVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop
      b (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem := by
  have hPOps : (promoteBlock Mem2RegPlan.empty b blk).ops = blk.ops.map .orig ++ [] := by
    simp [promoteBlock, promoteOps_empty]
  refine BufReaches.step_blk_eq hBlk hPOps ?_
  rw [← List.map_reverse]
  exact bufFuncMReaches_of_stepFlatOps hSlices hSym hAlloca blk.ops hBases hStep hMatch fun m' hM' => by
    simp only [evalPromotedOps, hTerm, evalPromotedTerm, envGetList_map_symVal]
    exact BufFuncMReaches.ret (hNext m' hM')

private theorem bufReaches_condBr_of_stepFlatOps {fn : V4Fn} {Stop : StepOutcome → BufMem → Prop}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {bases : Nat → BitVec 64} {slices : List (Nat × Nat × Nat)}
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {b tBlk fBlk : BlockId} {blk : V4Block} {condVar : VarId} {tArgs fArgs : List VarId}
    {sargs senv' : List SymVal} {sbufs sbufs' : List SymBuf} {rs : RegEnv} {m : BufMem}
    {cond : Bool}
    (hBlk : fn.blocks[b]? = some blk) (hTerm : blk.term = .condBr condVar tBlk tArgs fBlk fArgs)
    (hSlices : ∀ s l i, (s, l, i) ∈ slices → bases i = ab 0 + BitVec.ofNat 64 s)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepFlatOps slices symMap allocaMap blk.ops sargs.reverse sbufs = some (senv', sbufs'))
    (hMatch : SymBufsMatch sbufs m)
    (hCond : (symEnvGet senv' condVar).eval bases = .bool cond)
    (hTrue : cond = true → ∀ m', SymBufsMatch sbufs' m' →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop
        tBlk ((tArgs.map (symEnvGet senv')).map (SymVal.eval bases)) rs m' arm64BufRawSem)
    (hFalse : cond = false → ∀ m', SymBufsMatch sbufs' m' →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop
        fBlk ((fArgs.map (symEnvGet senv')).map (SymVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop
      b (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem := by
  have hPOps : (promoteBlock Mem2RegPlan.empty b blk).ops = blk.ops.map .orig ++ [] := by
    simp [promoteBlock, promoteOps_empty]
  refine BufReaches.step_blk_eq hBlk hPOps ?_
  rw [← List.map_reverse]
  exact bufFuncMReaches_of_stepFlatOps hSlices hSym hAlloca blk.ops hBases hStep hMatch fun m' hM' => by
    simp only [evalPromotedOps, hTerm, evalPromotedTerm, envGet_map_symVal, hCond, envGetList_map_symVal]
    cases hC : cond with
    | true => exact BufFuncMReaches.ret (hTrue hC m' hM')
    | false => exact BufFuncMReaches.ret (hFalse hC m' hM')

private theorem lookupNat_none_of_all {α : Type} {l : List (Nat × α)} {k : Nat}
    (h : ∀ p ∈ l, p.1 ≠ k) : lookupNat l k = none := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
      have hne : hd.1.beq k = false := by
        cases hEq : hd.1.beq k
        · rfl
        · exact absurd (Nat.beq_eq.mp hEq) (h hd (List.mem_cons_self ..))
      simp only [lookupNat, hne, Bool.false_eq_true, ↓reduceIte]
      exact ih fun p hp => h p (List.mem_cons_of_mem _ hp)

private theorem encodeLE_add128_eq {uPoly prodPoly : Poly16} {k : Fin 32} {v : BitVec 128}
    (hv : v = simdAdd8h (PolyVec128 prodPoly k) (PolyVec128 uPoly k)) :
    Val.encodeLE .w128 (.v128 v) = Val.encodeLE .w128 (.v128 (PolyVec128 (polyAdd16 uPoly prodPoly) k)) := by
  rw [hv, polyVec128_polyAdd16_comm]

private theorem nat_ne_mul16_lo {a k : Nat} (ha : a < 288) (hk : 18 ≤ k) : a ≠ 16 * k := by omega

private theorem nat_ne_mul16_hi {a k : Nat} (ha : 288 ≤ a) (hk : k < 18) : a ≠ 16 * k := by omega

private def halfAddSymBuf (base : BitVec 64) (uPoly prodPoly : Poly16) : SymBuf :=
  { base := base, len := 512, dq := .full, constBytes := none,
    chunk16 := some (fun k =>
      if h : k < 18 then PolyVec128 (polyAdd16 uPoly prodPoly) ⟨k, by omega⟩
      else if h2 : k < 32 then PolyVec128 uPoly ⟨k, h2⟩
      else 0#128),
    cache16 := [], cache8 := [] }

private theorem halfAddSymBuf_matches (base : BitVec 64) (uPoly prodPoly : Poly16)
    (bs : List (BitVec 8)) (hLen : bs.length = 512)
    (hLo : ∀ (k : Nat) (hk : k < 18), (bs.drop (16 * k)).take 16 =
      Val.encodeLE .w128 (.v128 (PolyVec128 (polyAdd16 uPoly prodPoly) ⟨k, by omega⟩)))
    (hHi : ∀ (k : Nat) (hk : 18 ≤ k ∧ k < 32), (bs.drop (16 * k)).take 16 =
      Val.encodeLE .w128 (.v128 (PolyVec128 uPoly ⟨k, hk.2⟩))) :
    SymBuf.Matches (halfAddSymBuf base uPoly prodPoly) (.init base .full bs) := by
  refine ⟨bs, rfl, hLen, by dsimp [halfAddSymBuf]; decide,
    (fun _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), ?_⟩
  intro f k hF _ hLt
  simp only [halfAddSymBuf, Option.some.injEq] at hF hLt; subst hF
  have hk32 : k < 32 := by omega
  by_cases h18 : k < 18
  · simp only [h18, ↓reduceDIte]; exact hLo k h18
  · simp only [h18, ↓reduceDIte, hk32]; exact hHi k ⟨by omega, hk32⟩

private theorem lookupNat_none_of_all_lt {c16 : List (Nat × BitVec 128)} {bound off : Nat}
    (hAll : (c16.all fun p => Nat.blt p.1 bound) = true) (hGe : bound ≤ off) :
    lookupNat c16 off = none :=
  lookupNat_none_of_all fun p hp => by
    have hLt := Nat.blt_eq.mp (List.all_eq_true.mp hAll p hp); omega

private theorem lookupNat_none_of_all_ge {c16 : List (Nat × BitVec 128)} {bound off : Nat}
    (hAll : (c16.all fun p => Nat.ble bound p.1) = true) (hLt : off < bound) :
    lookupNat c16 off = none :=
  lookupNat_none_of_all fun p hp => by
    have hGe := Nat.ble_eq.mp (List.all_eq_true.mp hAll p hp); omega

private theorem slice16_polyAdd_of_range {bs : List (BitVec 8)} {c16 : List (Nat × BitVec 128)}
    {uPoly prodPoly : Poly16} {len start n : Nat} (hEnd : start + n ≤ 32)
    (hC16 : ∀ off v, lookupNat c16 off = some v →
      off % 16 = 0 ∧ off + 16 ≤ len ∧ (bs.drop off).take 16 = Val.encodeLE .w128 (.v128 v))
    (hList : (List.range n).map (fun j => lookupNat c16 (16 * (start + j))) =
      (List.range n).map (fun j => some (simdAdd8h
        (PolyVec128 prodPoly ⟨(start + j) % 32, Nat.mod_lt _ (by decide)⟩)
        (PolyVec128 uPoly ⟨(start + j) % 32, Nat.mod_lt _ (by decide)⟩))))
    (k : Nat) (hLo : start ≤ k) (hHi : k < start + n) :
    (bs.drop (16 * k)).take 16 =
      Val.encodeLE .w128 (.v128 (PolyVec128 (polyAdd16 uPoly prodPoly) ⟨k, by omega⟩)) := by
  have hj : k - start < n := by omega
  have hAt := congrArg (fun l => l[k - start]?) hList
  simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at hAt
  have hEqK : start + (k - start) = k := by omega
  have hMod : k % 32 = k := Nat.mod_eq_of_lt (by omega)
  simp only [hEqK, hMod] at hAt
  exact Eq.trans (hC16 _ _ hAt).2.2 (encodeLE_add128_eq rfl)

private theorem b297_to_b298_bufReaches {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop}
    (zetasPtr x29Val : BitVec 64) (row j : Nat) (hj : j < 4) (uPoly prodPoly : Poly16)
    (hCont : ∀ uBsMid : List (BitVec 8), uBsMid.length = 512 →
      (∀ (k : Nat) (hk : k < 18), (uBsMid.drop (16 * k)).take 16 =
        Val.encodeLE .w128 (.v128 (PolyVec128 (polyAdd16 uPoly prodPoly) ⟨k, by omega⟩))) →
      (∀ (k : Nat) (hk : 18 ≤ k ∧ k < 32), (uBsMid.drop (16 * k)).take 16 =
        Val.encodeLE .w128 (.v128 (PolyVec128 uPoly ⟨k, hk.2⟩))) →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        298
        [ .int .w64 20159#64, .int .w64 (BitVec.ofNat 64 (512 * (j + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
          .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * (j + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
          .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
          .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
          .v128 (PolyVec128 (polyAdd16 uPoly prodPoly) ⟨19, by decide⟩),
          .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
          .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
          .v128 (PolyVec128 (polyAdd16 uPoly prodPoly) ⟨18, by decide⟩),
          .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16),
          .v128 (PolyVec128 uPoly ⟨28, by decide⟩),
          .v128 (dup8x16 62209#16),
          .v128 0x01000100050405040302030207060706#128,
          .v128 (dup8x16 62207#16),
          .v128 (PolyVec128 prodPoly ⟨28, by decide⟩),
          .v128 (PolyVec128 prodPoly ⟨29, by decide⟩),
          .v128 (PolyVec128 uPoly ⟨29, by decide⟩),
          .bool (decide (j = 3)),
          .int .w64 (BitVec.ofNat 64 (row + 1)),
          .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
          .int .w64 (ab 0 + 26448#64), .int .w64 62209#64, .int .w64 3329#64,
          .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ]
        []
        [ .init (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) .full uBsMid,
          .init (ab 0 + 14560#64) .full (poly16ToBytes prodPoly) ]
        arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      297
      [ .int .w64 20159#64, .int .w64 (BitVec.ofNat 64 (512 * (j + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
        .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * j)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
        .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
        .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
        .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
        .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16), .v128 (dup8x16 62209#16),
        .v128 0x01000100050405040302030207060706#128,
        .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 (row + 1)),
        .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
        .int .w64 (ab 0 + 26448#64), .int .w64 62209#64, .int .w64 3329#64,
        .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ]
      []
      [ .init (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) .full (poly16ToBytes uPoly),
        .init (ab 0 + 14560#64) .full (poly16ToBytes prodPoly) ]
      arm64BufRawSem := by
  let uRowPtr := ab 0 + BitVec.ofNat 64 (30576 + 512 * row)
  let bases : Nat → BitVec 64 | 0 => uRowPtr | _ => ab 0 + 14560#64
  let slices : List (Nat × Nat × Nat) := [(14560, 512, 1)]
  have hSlices : ∀ s l i, (s, l, i) ∈ slices → bases i = ab 0 + BitVec.ofNat 64 s := by
    intro s l i hm; simp only [slices, List.mem_singleton, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩; rfl
  let sbufs0 : List SymBuf := [polySymBuf uRowPtr uPoly, polySymBuf (ab 0 + 14560#64) prodPoly]
  have hBases0 : ∀ i sb, sbufs0[i]? = some sb → sb.base = bases i := by
    intro i sb h; rcases i with _ | _ | i <;> simp only [sbufs0, List.getElem?_cons_zero,
      List.getElem?_cons_succ, List.getElem?_nil, Option.some.injEq] at h
    · subst h; rfl
    · subst h; rfl
    · cases h
  have hMatch0 : SymBufsMatch sbufs0
      [.init uRowPtr .full (poly16ToBytes uPoly), .init (ab 0 + 14560#64) .full (poly16ToBytes prodPoly)] :=
    symBufsMatch_cons (polySymBuf_matches uRowPtr uPoly)
      (symBufsMatch_cons (polySymBuf_matches (ab 0 + 14560#64) prodPoly) symBufsMatch_nil)
  let sargs297 : List SymVal :=
    [ .val (.int .w64 20159#64), .val (.int .w64 (BitVec.ofNat 64 (512 * (j + 1)))),
      .val (.int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row))),
      .val (.int .w64 (BitVec.ofNat 64 (2048 * (row + 1)))),
      .val (.int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * j))),
      .val (.int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row))),
      .val (.int .w64 (ab 0 + 12480#64)), .val (.int .w64 (ab 0 + 30576#64)),
      .val (.int .w64 31498#64), .val (.int .w64 x29Val), .val (.v128 0#128),
      .val (.int .w64 64778#64), .val (.int .w64 1441#64), .val (.int .w64 55457#64),
      .val (.int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row))),
      .val (.v128 (dup8x16 1024#16)), .val (.v128 (dup8x16 3329#16)), .val (.v128 (dup8x16 62209#16)),
      .val (.v128 0x01000100050405040302030207060706#128),
      .val (.v128 (dup8x16 62207#16)), .val (.int .w64 (BitVec.ofNat 64 (row + 1))),
      .val (.int .w64 (BitVec.ofNat 64 (16 + 512 * row))),
      .val (.int .w64 (ab 0 + 26448#64)), .val (.int .w64 62209#64), .val (.int .w64 3329#64),
      .val (.int .w64 (ab 0 + 14560#64)), .val (.int .w64 (zetasPtr + 134#64)),
      .ptr 0 0 ]
  have hBlk297 : mlkemV5KyberDec_l1.blocks[297]? = some ((mlkemV5KyberDec_l1.blocks[297]?).getD default) := rfl
  have hTerm297 : ((mlkemV5KyberDec_l1.blocks[297]?).getD default).term =
      .br 298 [198, 197, 196, 195, 154, 193, 192, 191, 190, 189, 188, 0, 187, 186, 185, 184, 1, 183, 182, 105, 181, 180, 179, 148, 136, 102, 162, 178, 177, 176, 175, 174, 173, 172, 171] := rfl
  have hAAdd : ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * j) + 512#64 =
      ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * (j + 1)) := by
    rw [bv64_add_ofNat_assoc, show 4288 + 2048 * row + 512 * j + 512 = 4288 + 2048 * row + 512 * (j + 1) by omega]
  have hFlag : (BitVec.ofNat 64 (512 * (j + 1)) - 2048#64 == 0#64) = decide (j = 3) := by
    have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj4 with rfl | rfl | rfl | rfl <;> rfl
  change BufReaches _ _ _ _ _ 297 (sargs297.map (SymVal.eval bases)) [] _ _
  refine bufReaches_br_of_stepFlatOps (symMap := fun _ => none) (allocaMap := fun _ => none)
    hBlk297 hTerm297 hSlices hBases0
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
    (rfl : stepFlatOps slices (fun _ => none) (fun _ => none)
      ((mlkemV5KyberDec_l1.blocks[297]?).getD default).ops sargs297.reverse sbufs0 = some (_, _))
    hMatch0 fun m298 hMatch298 => ?_
  rcases symBufsMatch_cons_elim hMatch298 with ⟨c0, m1, rfl, hM0, hMatch1⟩
  rcases symBufsMatch_cons_elim hMatch1 with ⟨c1, m2, rfl, hM1, hMatch2⟩
  rw [symBufsMatch_nil_elim hMatch2]
  rcases hM0 with ⟨bs0, rfl, hL0, _, _, hC16_0, _, hCh16_0⟩
  rcases hM1 with ⟨bs1, rfl, hL1, _, _, _, _, hCh16_1⟩
  have hBs1 : bs1 = poly16ToBytes prodPoly := by
    refine eq_poly16ToBytes_of_chunk16 hL1 fun k hk => ?_
    simpa [polySymBuf, hk] using hCh16_1 _ k rfl rfl (by dsimp [polySymBuf]; omega)
  have hLo : ∀ (k : Nat) (hk : k < 18), (bs0.drop (16 * k)).take 16 =
      Val.encodeLE .w128 (.v128 (PolyVec128 (polyAdd16 uPoly prodPoly) ⟨k, by omega⟩)) :=
    fun k hk => slice16_polyAdd_of_range (start := 0) (n := 18) (by decide) hC16_0 rfl k (Nat.zero_le k) hk
  have hHi : ∀ (k : Nat) (hk : 18 ≤ k ∧ k < 32), (bs0.drop (16 * k)).take 16 =
      Val.encodeLE .w128 (.v128 (PolyVec128 uPoly ⟨k, hk.2⟩)) := fun k hk => by
    simpa [polySymBuf, hk.2] using hCh16_0 _ k rfl
      (lookupNat_none_of_all_lt (bound := 288) rfl (by omega))
      (by dsimp [polySymBuf]; omega)
  rw [hBs1]
  rw [show List.map (symEnvGet _)
      [198, 197, 196, 195, 154, 193, 192, 191, 190, 189, 188, 0, 187, 186, 185, 184, 1, 183, 182, 105, 181, 180, 179, 148, 136, 102, 162, 178, 177, 176, 175, 174, 173, 172, 171] =
      [ .val (.int .w64 20159#64), .val (.int .w64 (BitVec.ofNat 64 (512 * (j + 1)))),
        .val (.int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row))),
        .val (.int .w64 (BitVec.ofNat 64 (2048 * (row + 1)))),
        .val (.int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * j) + 512#64)),
        .val (.int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row))),
        .val (.int .w64 (ab 0 + 12480#64)), .val (.int .w64 (ab 0 + 30576#64)),
        .val (.int .w64 31498#64), .val (.int .w64 x29Val), .val (.v128 0#128),
        .val (.v128 (simdAdd8h (PolyVec128 prodPoly ⟨19, by decide⟩) (PolyVec128 uPoly ⟨19, by decide⟩))),
        .val (.int .w64 64778#64), .val (.int .w64 1441#64), .val (.int .w64 55457#64),
        .val (.int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row))),
        .val (.v128 (simdAdd8h (PolyVec128 prodPoly ⟨18, by decide⟩) (PolyVec128 uPoly ⟨18, by decide⟩))),
        .val (.v128 (dup8x16 1024#16)), .val (.v128 (dup8x16 3329#16)),
        .val (.v128 (PolyVec128 uPoly ⟨28, by decide⟩)),
        .val (.v128 (dup8x16 62209#16)),
        .val (.v128 0x01000100050405040302030207060706#128),
        .val (.v128 (dup8x16 62207#16)),
        .val (.v128 (PolyVec128 prodPoly ⟨28, by decide⟩)),
        .val (.v128 (PolyVec128 prodPoly ⟨29, by decide⟩)),
        .val (.v128 (PolyVec128 uPoly ⟨29, by decide⟩)),
        .val (.bool ((BitVec.ofNat 64 (512 * (j + 1)) - 2048#64) == 0#64)),
        .val (.int .w64 (BitVec.ofNat 64 (row + 1))),
        .val (.int .w64 (BitVec.ofNat 64 (16 + 512 * row))),
        .val (.int .w64 (ab 0 + 26448#64)), .val (.int .w64 62209#64), .val (.int .w64 3329#64),
        .val (.int .w64 (ab 0 + 14560#64)), .val (.int .w64 (zetasPtr + 134#64)),
        .ptr 0 0 ] from rfl]
  dsimp only [List.map, SymVal.eval]
  rw [hAAdd, hFlag, polyVec128_polyAdd16_comm, polyVec128_polyAdd16_comm]
  exact hCont bs0 hL0 hLo hHi

private theorem b298_bufReaches {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop}
    (zetasPtr x29Val : BitVec 64) (row j : Nat) (hj : j < 4) (uPoly prodPoly : Poly16)
    (uBsMid : List (BitVec 8)) (hMidLen : uBsMid.length = 512)
    (hMidLo : ∀ (k : Nat) (hk : k < 18), (uBsMid.drop (16 * k)).take 16 =
      Val.encodeLE .w128 (.v128 (PolyVec128 (polyAdd16 uPoly prodPoly) ⟨k, by omega⟩)))
    (hMidHi : ∀ (k : Nat) (hk : 18 ≤ k ∧ k < 32), (uBsMid.drop (16 * k)).take 16 =
      Val.encodeLE .w128 (.v128 (PolyVec128 uPoly ⟨k, hk.2⟩)))
    (hContLoop : j < 3 →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        291
        [ .int .w64 20159#64, .int .w64 (BitVec.ofNat 64 (512 * (j + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
          .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * (j + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
          .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
          .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
          .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
          .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
          .v128 (dup8x16 1024#16), .v128 0x01000100050405040302030207060706#128,
          .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 (row + 1)),
          .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
          .int .w64 (ab 0 + 26448#64), .int .w64 62209#64, .int .w64 3329#64,
          .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ]
        []
        [ .init (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) .full (poly16ToBytes (polyAdd16 uPoly prodPoly)),
          .init (ab 0 + 14560#64) .full (poly16ToBytes prodPoly) ]
        arm64BufRawSem)
    (hContExit : j = 3 →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        299
        [ .int .w64 20159#64, .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
          .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
          .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
          .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
          .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
          .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
          .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16), .v128 (dup8x16 62209#16),
          .v128 0x01000100050405040302030207060706#128,
          .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 (row + 1)),
          .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
          .int .w64 (ab 0 + 26448#64), .int .w64 62209#64, .int .w64 3329#64,
          .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ]
        []
        [ .init (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) .full (poly16ToBytes (polyAdd16 uPoly prodPoly)),
          .init (ab 0 + 14560#64) .full (poly16ToBytes prodPoly) ]
        arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      298
      [ .int .w64 20159#64, .int .w64 (BitVec.ofNat 64 (512 * (j + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
        .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * (j + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
        .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
        .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
        .v128 (PolyVec128 (polyAdd16 uPoly prodPoly) ⟨19, by decide⟩),
        .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
        .v128 (PolyVec128 (polyAdd16 uPoly prodPoly) ⟨18, by decide⟩),
        .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16),
        .v128 (PolyVec128 uPoly ⟨28, by decide⟩),
        .v128 (dup8x16 62209#16),
        .v128 0x01000100050405040302030207060706#128,
        .v128 (dup8x16 62207#16),
        .v128 (PolyVec128 prodPoly ⟨28, by decide⟩),
        .v128 (PolyVec128 prodPoly ⟨29, by decide⟩),
        .v128 (PolyVec128 uPoly ⟨29, by decide⟩),
        .bool (decide (j = 3)),
        .int .w64 (BitVec.ofNat 64 (row + 1)),
        .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
        .int .w64 (ab 0 + 26448#64), .int .w64 62209#64, .int .w64 3329#64,
        .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ]
      []
      [ .init (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) .full uBsMid,
        .init (ab 0 + 14560#64) .full (poly16ToBytes prodPoly) ]
      arm64BufRawSem := by
  let uRowPtr := ab 0 + BitVec.ofNat 64 (30576 + 512 * row)
  let bases : Nat → BitVec 64 | 0 => uRowPtr | _ => ab 0 + 14560#64
  let slices : List (Nat × Nat × Nat) := [(14560, 512, 1)]
  have hSlices : ∀ s l i, (s, l, i) ∈ slices → bases i = ab 0 + BitVec.ofNat 64 s := by
    intro s l i hm; simp only [slices, List.mem_singleton, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩; rfl
  let sbufs0 : List SymBuf := [halfAddSymBuf uRowPtr uPoly prodPoly, polySymBuf (ab 0 + 14560#64) prodPoly]
  have hBases0 : ∀ i sb, sbufs0[i]? = some sb → sb.base = bases i := by
    intro i sb h; rcases i with _ | _ | i <;> simp only [sbufs0, List.getElem?_cons_zero,
      List.getElem?_cons_succ, List.getElem?_nil, Option.some.injEq] at h
    · subst h; rfl
    · subst h; rfl
    · cases h
  have hMatch0 : SymBufsMatch sbufs0
      [.init uRowPtr .full uBsMid, .init (ab 0 + 14560#64) .full (poly16ToBytes prodPoly)] :=
    symBufsMatch_cons (halfAddSymBuf_matches uRowPtr uPoly prodPoly uBsMid hMidLen hMidLo hMidHi)
      (symBufsMatch_cons (polySymBuf_matches (ab 0 + 14560#64) prodPoly) symBufsMatch_nil)
  let sargs298 : List SymVal :=
    [ .val (.int .w64 20159#64), .val (.int .w64 (BitVec.ofNat 64 (512 * (j + 1)))),
      .val (.int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row))),
      .val (.int .w64 (BitVec.ofNat 64 (2048 * (row + 1)))),
      .val (.int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * (j + 1)))),
      .val (.int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row))),
      .val (.int .w64 (ab 0 + 12480#64)), .val (.int .w64 (ab 0 + 30576#64)),
      .val (.int .w64 31498#64), .val (.int .w64 x29Val), .val (.v128 0#128),
      .val (.v128 (PolyVec128 (polyAdd16 uPoly prodPoly) ⟨19, by decide⟩)),
      .val (.int .w64 64778#64), .val (.int .w64 1441#64), .val (.int .w64 55457#64),
      .val (.int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row))),
      .val (.v128 (PolyVec128 (polyAdd16 uPoly prodPoly) ⟨18, by decide⟩)),
      .val (.v128 (dup8x16 1024#16)), .val (.v128 (dup8x16 3329#16)),
      .val (.v128 (PolyVec128 uPoly ⟨28, by decide⟩)),
      .val (.v128 (dup8x16 62209#16)),
      .val (.v128 0x01000100050405040302030207060706#128),
      .val (.v128 (dup8x16 62207#16)),
      .val (.v128 (PolyVec128 prodPoly ⟨28, by decide⟩)),
      .val (.v128 (PolyVec128 prodPoly ⟨29, by decide⟩)),
      .val (.v128 (PolyVec128 uPoly ⟨29, by decide⟩)),
      .val (.bool (decide (j = 3))),
      .val (.int .w64 (BitVec.ofNat 64 (row + 1))),
      .val (.int .w64 (BitVec.ofNat 64 (16 + 512 * row))),
      .val (.int .w64 (ab 0 + 26448#64)), .val (.int .w64 62209#64), .val (.int .w64 3329#64),
      .val (.int .w64 (ab 0 + 14560#64)), .val (.int .w64 (zetasPtr + 134#64)),
      .ptr 0 0 ]
  have hBlk298 : mlkemV5KyberDec_l1.blocks[298]? = some ((mlkemV5KyberDec_l1.blocks[298]?).getD default) := rfl
  have hTerm298 : ((mlkemV5KyberDec_l1.blocks[298]?).getD default).term =
      .condBr 0 291 [125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 113, 112, 111, 110, 108, 104, 103, 98, 97, 96, 95, 94, 93, 92, 91]
        299 [125, 123, 122, 120, 119, 118, 117, 116, 115, 113, 112, 111, 110, 108, 107, 105, 104, 103, 98, 97, 96, 95, 94, 93, 92, 91] := rfl
  change BufReaches _ _ _ _ _ 298 (sargs298.map (SymVal.eval bases)) [] _ _
  refine bufReaches_condBr_of_stepFlatOps (symMap := fun _ => none) (allocaMap := fun _ => none)
    hBlk298 hTerm298 hSlices hBases0
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
    (rfl : stepFlatOps slices (fun _ => none) (fun _ => none)
      ((mlkemV5KyberDec_l1.blocks[298]?).getD default).ops sargs298.reverse sbufs0 = some (_, _))
    hMatch0 (cond := !(decide (j = 3)))
    (by dsimp only [symEnvGet, sargs298, List.reverse, List.reverseAux, List.append, List.map]
        simp only [List.getD_cons_zero, SymVal.eval, evalCorePureOp, argAt])
    ?_ ?_
  all_goals
    intro hCond mEnd hMEnd
    rcases symBufsMatch_cons_elim hMEnd with ⟨c0, m1, rfl, hM0, hMEnd1⟩
    rcases symBufsMatch_cons_elim hMEnd1 with ⟨c1, m2, rfl, hM1, hMEnd2⟩
    rw [symBufsMatch_nil_elim hMEnd2]
    rcases hM0 with ⟨bs0, rfl, hL0, _, _, hC16_0, _, hCh16_0⟩
    rcases hM1 with ⟨bs1, rfl, hL1, _, _, _, _, hCh16_1⟩
    have hBs0 : bs0 = poly16ToBytes (polyAdd16 uPoly prodPoly) := by
      refine eq_poly16ToBytes_of_chunk16 hL0 fun k hk => ?_
      by_cases h18 : k < 18
      · simpa [halfAddSymBuf, h18] using hCh16_0 _ k rfl
          (lookupNat_none_of_all_ge (bound := 288) rfl (by omega))
          (by dsimp [halfAddSymBuf]; omega)
      · by_cases h18e : k = 18
        · subst h18e; exact (hC16_0 _ _ rfl).2.2
        · by_cases h19e : k = 19
          · subst h19e; exact (hC16_0 _ _ rfl).2.2
          · exact slice16_polyAdd_of_range (start := 20) (n := 12) (by decide) hC16_0 rfl k (by omega) hk
    have hBs1 : bs1 = poly16ToBytes prodPoly := by
      refine eq_poly16ToBytes_of_chunk16 hL1 fun k hk => ?_
      simpa [polySymBuf, hk] using hCh16_1 _ k rfl rfl (by dsimp [polySymBuf]; omega)
    rw [hBs0, hBs1]
  · rw [show List.map (symEnvGet _)
        [125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 113, 112, 111, 110, 108, 104, 103, 98, 97, 96, 95, 94, 93, 92, 91] =
        [ .val (.int .w64 20159#64), .val (.int .w64 (BitVec.ofNat 64 (512 * (j + 1)))),
          .val (.int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row))),
          .val (.int .w64 (BitVec.ofNat 64 (2048 * (row + 1)))),
          .val (.int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * (j + 1)))),
          .val (.int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row))),
          .val (.int .w64 (ab 0 + 12480#64)), .val (.int .w64 (ab 0 + 30576#64)),
          .val (.int .w64 31498#64), .val (.int .w64 x29Val), .val (.v128 0#128),
          .val (.int .w64 64778#64), .val (.int .w64 1441#64), .val (.int .w64 55457#64),
          .val (.int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row))),
          .val (.v128 (dup8x16 1024#16)), .val (.v128 0x01000100050405040302030207060706#128),
          .val (.v128 (dup8x16 62207#16)), .val (.int .w64 (BitVec.ofNat 64 (row + 1))),
          .val (.int .w64 (BitVec.ofNat 64 (16 + 512 * row))),
          .val (.int .w64 (ab 0 + 26448#64)), .val (.int .w64 62209#64), .val (.int .w64 3329#64),
          .val (.int .w64 (ab 0 + 14560#64)), .val (.int .w64 (zetasPtr + 134#64)),
          .ptr 0 0 ] from rfl]
    dsimp only [List.map, SymVal.eval]
    exact hContLoop (by simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hCond; omega)
  · rw [show List.map (symEnvGet _)
        [125, 123, 122, 120, 119, 118, 117, 116, 115, 113, 112, 111, 110, 108, 107, 105, 104, 103, 98, 97, 96, 95, 94, 93, 92, 91] =
        [ .val (.int .w64 20159#64),
          .val (.int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row))),
          .val (.int .w64 (BitVec.ofNat 64 (2048 * (row + 1)))),
          .val (.int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row))),
          .val (.int .w64 (ab 0 + 12480#64)), .val (.int .w64 (ab 0 + 30576#64)),
          .val (.int .w64 31498#64), .val (.int .w64 x29Val), .val (.v128 0#128),
          .val (.int .w64 64778#64), .val (.int .w64 1441#64), .val (.int .w64 55457#64),
          .val (.int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row))),
          .val (.v128 (dup8x16 1024#16)), .val (.v128 (dup8x16 3329#16)), .val (.v128 (dup8x16 62209#16)),
          .val (.v128 0x01000100050405040302030207060706#128),
          .val (.v128 (dup8x16 62207#16)), .val (.int .w64 (BitVec.ofNat 64 (row + 1))),
          .val (.int .w64 (BitVec.ofNat 64 (16 + 512 * row))),
          .val (.int .w64 (ab 0 + 26448#64)), .val (.int .w64 62209#64), .val (.int .w64 3329#64),
          .val (.int .w64 (ab 0 + 14560#64)), .val (.int .w64 (zetasPtr + 134#64)),
          .ptr 0 0 ] from rfl]
    dsimp only [List.map, SymVal.eval]
    exact hContExit (by simp only [Bool.not_eq_false', decide_eq_true_eq] at hCond; exact hCond)

private theorem b297_b298_bufReaches {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop}
    (zetasPtr x29Val : BitVec 64) (row j : Nat) (hj : j < 4) (uPoly prodPoly : Poly16)
    (hContLoop : j < 3 →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        291
        [ .int .w64 20159#64, .int .w64 (BitVec.ofNat 64 (512 * (j + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
          .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * (j + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
          .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
          .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
          .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
          .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
          .v128 (dup8x16 1024#16), .v128 0x01000100050405040302030207060706#128,
          .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 (row + 1)),
          .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
          .int .w64 (ab 0 + 26448#64), .int .w64 62209#64, .int .w64 3329#64,
          .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ]
        []
        [ .init (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) .full (poly16ToBytes (polyAdd16 uPoly prodPoly)),
          .init (ab 0 + 14560#64) .full (poly16ToBytes prodPoly) ]
        arm64BufRawSem)
    (hContExit : j = 3 →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        299
        [ .int .w64 20159#64, .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
          .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
          .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
          .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
          .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
          .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
          .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16), .v128 (dup8x16 62209#16),
          .v128 0x01000100050405040302030207060706#128,
          .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 (row + 1)),
          .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
          .int .w64 (ab 0 + 26448#64), .int .w64 62209#64, .int .w64 3329#64,
          .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ]
        []
        [ .init (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) .full (poly16ToBytes (polyAdd16 uPoly prodPoly)),
          .init (ab 0 + 14560#64) .full (poly16ToBytes prodPoly) ]
        arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      297
      [ .int .w64 20159#64, .int .w64 (BitVec.ofNat 64 (512 * (j + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
        .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * j)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
        .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
        .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
        .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
        .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16), .v128 (dup8x16 62209#16),
        .v128 0x01000100050405040302030207060706#128,
        .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 (row + 1)),
        .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
        .int .w64 (ab 0 + 26448#64), .int .w64 62209#64, .int .w64 3329#64,
        .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ]
      []
      [ .init (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) .full (poly16ToBytes uPoly),
        .init (ab 0 + 14560#64) .full (poly16ToBytes prodPoly) ]
      arm64BufRawSem :=
  b297_to_b298_bufReaches zetasPtr x29Val row j hj uPoly prodPoly fun uBsMid hL hLo hHi =>
    b298_bufReaches zetasPtr x29Val row j hj uPoly prodPoly uBsMid hL hLo hHi hContLoop hContExit

/-! ### Section 4C: Part A InvNTT Loops (`b299..b302`), Post-InvNTT (`b325`), & Row Loop (`b326`) -/

private theorem bv64_add_sub16 (base : BitVec 64) (off stride : Nat) (hGe : 16 ≤ off) :
    base + BitVec.ofNat 64 (off + stride) + 18446744073709551600#64 =
      base + BitVec.ofNat 64 (off - 16) + BitVec.ofNat 64 stride := by
  have hM : (18446744073709551600#64 : BitVec 64) = -(16#64) := by decide
  rw [BitVec.add_assoc base, BitVec.add_assoc base, hM, ← BitVec.ofNat_add]
  refine congrArg (base + ·) ?_
  rw [show BitVec.ofNat 64 (off + stride) = BitVec.ofNat 64 (off - 16 + stride) + 16#64 by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
    congr 1; omega]
  bv_solve

private theorem bv64_sub_ofNat {a b : Nat} (hle : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have h1 : BitVec.ofNat 64 a = BitVec.ofNat 64 (a - b) + BitVec.ofNat 64 b := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [h1, BitVec.add_sub_cancel]

private theorem b300_done_flag {c : Nat} (hc : c < 16) :
    (BitVec.ofNat 64 (248 - 8 * (c + 1)) - 120#64 == 0#64) = decide (c + 1 = 16) := by
  have h16 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨
      c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 := by omega
  rcases h16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem b302_done_flag {c : Nat} (hc : c < 16) :
    (BitVec.ofNat 64 (124 - 4 * (c + 1)) - 60#64 == 0#64) = decide (c + 1 = 16) := by
  have h16 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨
      c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 := by omega
  rcases h16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem b325_done_flag {c : Nat} (hc : c < 16) :
    (BitVec.ofNat 64 (16 - (c + 1)) == 0#64) = decide (c + 1 = 16) := by
  have h16 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨
      c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 := by omega
  rcases h16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem insertLane128_64_orr_eq_zip1_2d (a b : BitVec 128) :
    ProofLib.V4.bvInsertBits 64 64 (a ||| a) b =
      LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base.simdZip1_2d a b := by
  rw [BitVec.or_self]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [ProofLib.V4.bvInsertBits_getLsbD 64 64 a b hi]
  unfold LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base.simdZip1_2d
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64
  dsimp only
  by_cases h64 : i < 64
  · simp only [show ¬(64 ≤ i ∧ i < 128) by omega, ↓reduceIte, BitVec.getLsbD_append, h64,
      Fin.val_zero, Nat.mul_zero, BitVec.getLsbD_extractLsb', Nat.zero_add, decide_true, Bool.true_and]
  · simp only [show 64 ≤ i ∧ i < 128 by omega, ↓reduceIte, BitVec.getLsbD_append, h64,
      Fin.val_one, Fin.val_zero, Nat.one_ne_zero, Nat.mul_zero, BitVec.getLsbD_extractLsb',
      Nat.zero_add, show i - 64 < 64 by omega, decide_true, Bool.true_and, and_self]

private theorem ntt768_simdZip1_eq (a b : BitVec 128) :
    LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdZip1_2d a b =
      LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base.simdZip1_2d a b := rfl

private theorem ntt768_simdZip2_eq (a b : BitVec 128) :
    LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdZip2_2d a b =
      LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base.simdZip2_2d a b := rfl

private theorem b299_to_b300_bufReaches {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop}
    (zetasPtr x29Val : BitVec 64) (row : Nat) (m : BufMem)
    (hSym6 : symAddr 6 = zetasPtr)
    (hCont : BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      300
      [ .int .w64 20159#64, .int .w64 zetasPtr,
        .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
        .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
        .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
        .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
        .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
        .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16), .v128 (dup8x16 62209#16),
        .v128 0x01000100050405040302030207060706#128,
        .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 (row + 1)),
        .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
        .int .w64 (ab 0 + 26448#64), .int .w64 248#64,
        .int .w64 62209#64, .int .w64 3329#64,
        .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ]
      [] m arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      299
      [ .int .w64 20159#64, .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
        .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
        .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
        .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
        .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
        .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16), .v128 (dup8x16 62209#16),
        .v128 0x01000100050405040302030207060706#128,
        .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 (row + 1)),
        .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
        .int .w64 (ab 0 + 26448#64), .int .w64 62209#64, .int .w64 3329#64,
        .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ]
      [] m arm64BufRawSem := by
  have hBlk299 : mlkemV5KyberDec_l1.blocks[299]? = some ((mlkemV5KyberDec_l1.blocks[299]?).getD default) := rfl
  have hOps299 : (promoteBlock Mem2RegPlan.empty 299 ((mlkemV5KyberDec_l1.blocks[299]?).getD default)).ops =
      (((mlkemV5KyberDec_l1.blocks[299]?).getD default).ops.map .orig ++ []) := rfl
  have hTerm299 : ((mlkemV5KyberDec_l1.blocks[299]?).getD default).term =
      .br 300 [30, 0, 29, 28, 3, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 1, 9, 8, 7, 6, 5] := rfl
  refine BufReaches.step_blk_eq hBlk299 hOps299 ?_
  rw [← list_map_symVal_eval (fun _ => 0#64) ([.int .w64 20159#64, .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
      .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
      .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
      .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
      .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
      .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
      .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
      .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16), .v128 (dup8x16 62209#16),
      .v128 0x01000100050405040302030207060706#128,
      .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 (row + 1)),
      .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
      .int .w64 (ab 0 + 26448#64), .int .w64 62209#64, .int .w64 3329#64,
      .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64),
      .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row))].reverse)]
  refine bufFuncMReaches_of_stepPureOps
    (symMap := fun s => if s == 6 then some (.val (.int .w64 zetasPtr)) else none)
    (allocaMap := fun _ => none)
    (fun s sv h => by
      by_cases hs : s = 6
      · subst hs; simp at h; subst h; simp [SymVal.eval, hSym6]
      · simp [hs] at h)
    (fun _ _ h => nomatch h) _
    (rfl : stepMlKemOpsFast _ _ _ _ [] = some (_, [])) ?_
  simp only [evalPromotedOps, hTerm299, evalPromotedTerm, envGetList_map_symVal]
  dsimp only [symEnvGet, List.reverse, List.reverseAux, List.append, List.map]
  simp only [List.getD_cons_zero, List.getD_cons_succ,
    SymVal.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt, ↓reduceDIte, BitVec.zero_or,
    show BitVec.zeroExtend 64 248#32 = 248#64 from rfl,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact BufFuncMReaches.ret hCont

private theorem b300_body_step_eq
    (ab : AllocaId → BitVec 64) (zetasPtr x29Val : BitVec 64) (row c : Nat) (hc : c < 16)
    (vLo vHi : BitVec 128) :
    let zWord := word64OfBytesLE zetaAtom.bytes (248 - 8 * c)
    let a300 : List Val :=
      [ .int .w64 20159#64, .int .w64 zetasPtr,
        .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
        .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row + 32 * c)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
        .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
        .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
        .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
        .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16), .v128 (dup8x16 62209#16),
        .v128 0x01000100050405040302030207060706#128,
        .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 (row + 1)),
        .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
        .int .w64 (ab 0 + 26448#64), .int .w64 (BitVec.ofNat 64 (248 - 8 * c)),
        .int .w64 62209#64, .int .w64 3329#64,
        .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ]
    let sPre : List SymVal :=
      [ .val (.v128 vHi),
        .val (.int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row) + BitVec.ofNat 64 (32 * c) + 16#64)),
        .val (.int .w64 16#64),
        .val (.v128 vLo),
        .val (.int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row) + BitVec.ofNat 64 (32 * c))),
        .val (.int .w64 18446744073709551600#64),
        .val (.v128 (zWord.zeroExtend 128)),
        .val (.int .w64 zWord),
        .val (.int .w64 (zetasPtr + BitVec.ofNat 64 (248 - 8 * c))) ] ++
      a300.reverse.map SymVal.val
    let opsBody := (((mlkemV5KyberDec_l1.blocks[300]?).getD default).ops.drop 9).take 30
    let res := invNttLayer2VecPair vLo vHi (127 - 4 * c)
    ∃ senv1,
      stepMlKemOpsFast (fun _ => none) (fun _ => none) opsBody sPre [] = some (senv1, []) ∧
      (symEnvGet senv1 0).eval (fun _ => 0#64) =
        .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row) + BitVec.ofNat 64 (32 * c)) ∧
      (symEnvGet senv1 3).eval (fun _ => 0#64) = .v128 res.1 ∧
      (symEnvGet senv1 2).eval (fun _ => 0#64) = .v128 res.2 ∧
      (symEnvGet senv1 21).eval (fun _ => 0#64) = .bool (decide (c + 1 = 16)) ∧
      (symEnvGet senv1 63).eval (fun _ => 0#64) =
        .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row + 32 * c)) ∧
      ([67, 66, 65, 64, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 27, 43, 42, 41, 40, 39].map
        (symEnvGet senv1)).map (SymVal.eval (fun _ => 0#64)) =
        [ .int .w64 20159#64, .int .w64 zetasPtr,
          .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
          .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
          .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
          .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
          .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
          .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
          .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16), .v128 (dup8x16 62209#16),
          .v128 0x01000100050405040302030207060706#128,
          .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 (row + 1)),
          .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
          .int .w64 (ab 0 + 26448#64), .int .w64 (BitVec.ofNat 64 (248 - 8 * (c + 1))),
          .int .w64 62209#64, .int .w64 3329#64,
          .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ] ∧
      ([67, 66, 65, 64, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 29, 50, 47, 46, 45, 43, 42, 41, 40, 39].map
        (symEnvGet senv1)).map (SymVal.eval (fun _ => 0#64)) =
        [ .int .w64 20159#64, .int .w64 zetasPtr,
          .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
          .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
          .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
          .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
          .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
          .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
          .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16),
          .v128 (dup8x16 20159#16), .v128 (dup8x16 62209#16),
          .int .w64 (BitVec.ofNat 64 (row + 1)),
          .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
          .int .w64 (ab 0 + 26448#64), .int .w64 62209#64, .int .w64 3329#64,
          .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ] := by
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [symEnvGet, List.reverse, List.reverseAux, List.append, List.map,
      List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
    simp only [evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte]
    rw [bv64_add_sub16 (ab 0) (30592 + 512 * row) (32 * c) (by omega),
        show 30592 + 512 * row - 16 = 30576 + 512 * row by omega]
  · dsimp only [symEnvGet, List.reverse, List.reverseAux, List.append, List.map,
      List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
    refine congrArg Val.v128 ?_
    rw [tbl_zetaAtom_layer2 hc, show (20159#64 : BitVec 64).truncate 16 = 20159#16 from rfl,
        show (62207#16 : BitVec 16) = 0xf2ff#16 from rfl]
    exact congrArg Prod.fst (invNttLayer2VecPair_eq_asm vLo vHi (127 - 4 * c))
  · dsimp only [symEnvGet, List.reverse, List.reverseAux, List.append, List.map,
      List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
    refine congrArg Val.v128 ?_
    rw [tbl_zetaAtom_layer2 hc, show (20159#64 : BitVec 64).truncate 16 = 20159#16 from rfl,
        show (62207#16 : BitVec 16) = 0xf2ff#16 from rfl]
    exact congrArg Prod.snd (invNttLayer2VecPair_eq_asm vLo vHi (127 - 4 * c))
  · dsimp only [symEnvGet, List.reverse, List.reverseAux, List.append, List.map,
      List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
    simp only [evalCorePureOp, evalBinOp, evalCmpPred, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte]
    have hSub : BitVec.ofNat 64 (248 - 8 * c) - 8#64 = BitVec.ofNat 64 (248 - 8 * (c + 1)) := by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_sub_ofNat (by omega),
          show 248 - 8 * c - 8 = 248 - 8 * (c + 1) by omega]
    rw [hSub, b300_done_flag hc]
  · dsimp only [symEnvGet, List.reverse, List.reverseAux, List.append, List.map,
      List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
  · dsimp only [symEnvGet, List.reverse, List.reverseAux, List.append, List.map,
      List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
    simp only [evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte]
    have hSub : BitVec.ofNat 64 (248 - 8 * c) - 8#64 = BitVec.ofNat 64 (248 - 8 * (c + 1)) := by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_sub_ofNat (by omega),
          show 248 - 8 * c - 8 = 248 - 8 * (c + 1) by omega]
    rw [hSub]
  · dsimp only [symEnvGet, List.reverse, List.reverseAux, List.append, List.map,
      List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
    rfl

private theorem b300_loop_bufReaches {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop}
    (zetasPtr x29Val : BitVec 64) (row : Nat) (dotPoly : Poly16) (hDotSz : dotPoly.size = 256)
    (hCont : BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      301
      [ .int .w64 20159#64, .int .w64 zetasPtr,
        .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
        .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
        .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
        .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
        .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
        .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16),
        .v128 (dup8x16 20159#16), .v128 (dup8x16 62209#16),
        .int .w64 (BitVec.ofNat 64 (row + 1)),
        .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
        .int .w64 (ab 0 + 26448#64), .int .w64 62209#64, .int .w64 3329#64,
        .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ]
      []
      [ .init zetasPtr .discarded zetaAtom.bytes,
        .init (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) .full
          (poly16ToBytes (CryptoGames.MLKEM.neonInvNttStage16 2 127 true dotPoly).1) ]
      arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      300
      [ .int .w64 20159#64, .int .w64 zetasPtr,
        .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
        .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
        .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
        .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
        .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
        .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16), .v128 (dup8x16 62209#16),
        .v128 0x01000100050405040302030207060706#128,
        .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 (row + 1)),
        .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
        .int .w64 (ab 0 + 26448#64), .int .w64 248#64,
        .int .w64 62209#64, .int .w64 3329#64,
        .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ]
      []
      [ .init zetasPtr .discarded zetaAtom.bytes,
        .init (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) .full (poly16ToBytes dotPoly) ]
      arm64BufRawSem := by
  let p1 := (CryptoGames.MLKEM.neonInvNttStage16 2 127 true dotPoly).1
  let uPtr := ab 0 + BitVec.ofNat 64 (30576 + 512 * row)
  let Inv : Nat → List Val → RegEnv → BufMem → Prop := fun rem vs rs m =>
    rem ≤ 16 ∧ rem > 0 ∧
    let c := 16 - rem
    rs = [] ∧
    vs = [ .int .w64 20159#64, .int .w64 zetasPtr,
      .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
      .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
      .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row + 32 * c)),
      .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
      .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
      .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
      .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
      .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
      .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16), .v128 (dup8x16 62209#16),
      .v128 0x01000100050405040302030207060706#128,
      .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 (row + 1)),
      .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
      .int .w64 (ab 0 + 26448#64), .int .w64 (BitVec.ofNat 64 (248 - 8 * c)),
      .int .w64 62209#64, .int .w64 3329#64,
      .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64),
      .int .w64 uPtr ] ∧
    ∃ uBs, m = [.init zetasPtr .discarded zetaAtom.bytes, .init uPtr .full uBs] ∧
      uBs.length = 512 ∧
      (∀ (k : Nat) (hk : k < 32), k < 2 * c →
        (uBs.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 p1 ⟨k, hk⟩))) ∧
      (∀ (k : Nat) (hk : k < 32), 2 * c ≤ k →
        (uBs.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 dotPoly ⟨k, hk⟩)))
  refine BufReaches.loop_nat 300 Inv Stop (fun rem vs rs m ih hInv => by
    rcases hInv with ⟨hRemLe, hRemPos, rfl, rfl, uBs, rfl, hUL, hUDone, hUTodo⟩
    set c := 16 - rem
    have hc : c < 16 := by omega
    have hBlk300 : mlkemV5KyberDec_l1.blocks[300]? = some ((mlkemV5KyberDec_l1.blocks[300]?).getD default) := rfl
    let ops300 := ((mlkemV5KyberDec_l1.blocks[300]?).getD default).ops
    have hOps300 : (promoteBlock Mem2RegPlan.empty 300 ((mlkemV5KyberDec_l1.blocks[300]?).getD default)).ops =
        (ops300.take 1).map .orig ++
        (.orig (.load .w64 0) ::
          (((ops300.drop 2).take 3).map .orig ++
          (.orig (.load .w128 0) ::
            (((ops300.drop 6).take 2).map .orig ++
            (.orig (.load .w128 0) ::
              (((ops300.drop 9).take 30).map .orig ++
              (.orig (.store .w128 0 3) ::
                .orig (.pure (.const .w64 16#64) []) ::
                .orig (.pure (.bin .add .w64) [1, 0]) ::
                .orig (.store .w128 0 4) ::
                .orig (.pure (.const .w64 32#64) []) ::
                .orig (.pure (.bin .add .w64) [66, 0]) ::
                .orig (.pure .boolNot [25]) :: []))))))) := rfl
    have hTerm300 : ((mlkemV5KyberDec_l1.blocks[300]?).getD default).term =
        .condBr 0 300 [72, 71, 70, 69, 1, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 32, 48, 47, 46, 45, 44]
          301 [72, 71, 70, 69, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 34, 55, 52, 51, 50, 48, 47, 46, 45, 44] := rfl
    refine BufReaches.step_blk_eq hBlk300 hOps300 ?_
    let vLo := PolyVec128 dotPoly ⟨2 * c, by omega⟩
    let vHi := PolyVec128 dotPoly ⟨2 * c + 1, by omega⟩
    let zWord := word64OfBytesLE zetaAtom.bytes (248 - 8 * c)
    have hAddrLo : ab 0 + BitVec.ofNat 64 (30592 + 512 * row + 32 * c) + 18446744073709551600#64 =
        uPtr + BitVec.ofNat 64 (32 * c) := by
      rw [bv64_add_sub16 (ab 0) (30592 + 512 * row) (32 * c) (by omega),
          show 30592 + 512 * row - 16 = 30576 + 512 * row by omega]
    have hRLo : BufCell.read (.init uPtr .full uBs) (uPtr + BitVec.ofNat 64 (32 * c)) .w128 = some (.v128 vLo) :=
      bufCell_read_w128_off (by omega) (by omega)
        (by rw [show 32 * c = 16 * (2 * c) by omega]; exact hUTodo (2 * c) (by omega) (by omega))
    have hRHi : BufCell.read (.init uPtr .full uBs) (uPtr + BitVec.ofNat 64 (32 * c) + 16#64) .w128 = some (.v128 vHi) := by
      rw [bv64_add_ofNat_assoc]
      exact bufCell_read_w128_off (by omega) (by omega)
        (by rw [show 32 * c + 16 = 16 * (2 * c + 1) by omega]; exact hUTodo (2 * c + 1) (by omega) (by omega))
    rw [← list_map_symVal_eval (fun _ => 0#64) ([ .int .w64 20159#64, .int .w64 zetasPtr,
      .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
      .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
      .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row + 32 * c)),
      .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
      .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
      .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
      .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
      .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
      .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16), .v128 (dup8x16 62209#16),
      .v128 0x01000100050405040302030207060706#128,
      .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 (row + 1)),
      .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
      .int .w64 (ab 0 + 26448#64), .int .w64 (BitVec.ofNat 64 (248 - 8 * c)),
      .int .w64 62209#64, .int .w64 3329#64,
      .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64),
      .int .w64 uPtr ].reverse)]
    refine bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) _ (rfl : stepMlKemOpsFast _ _ _ _ [] = some (_, [])) ?_
    refine buf_step_load_cell (idx := 0) (hGet := rfl)
      (hRead := bufCell_read_w64_zeta (off := 248 - 8 * c) (by omega))
      (by dsimp only [List.reverse, List.reverseAux, List.map, envGet]
          simp only [List.getD_cons_zero, List.getD_cons_succ, SymVal.eval, evalCorePureOp, evalBinOp,
            argAt, Val.asInt, ↓reduceDIte]) ?_
    rw [show (.int .w64 zWord :: _) = ((.val (.int .w64 zWord) :: _).map (SymVal.eval (fun _ => 0#64))) from rfl]
    refine bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) _ (rfl : stepMlKemOpsFast _ _ _ _ [] = some (_, [])) ?_
    refine buf_step_load_cell (idx := 1) (hGet := rfl) (hRead := hRLo)
      (by dsimp only [List.reverse, List.reverseAux, List.map, envGet]
          simp only [List.getD_cons_zero, List.getD_cons_succ, SymVal.eval, evalCorePureOp, evalBinOp,
            argAt, Val.asInt, ↓reduceDIte, hAddrLo]) ?_
    rw [show (.v128 vLo :: _) = ((.val (.v128 vLo) :: _).map (SymVal.eval (fun _ => 0#64))) from rfl]
    refine bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) _ (rfl : stepMlKemOpsFast _ _ _ _ [] = some (_, [])) ?_
    refine buf_step_load_cell (idx := 1) (hGet := rfl) (hRead := hRHi)
      (by dsimp only [List.reverse, List.reverseAux, List.map, envGet]
          simp only [List.getD_cons_zero, List.getD_cons_succ, SymVal.eval, evalCorePureOp, evalBinOp,
            argAt, Val.asInt, ↓reduceDIte, hAddrLo]) ?_
    rcases b300_body_step_eq ab zetasPtr x29Val row c hc vLo vHi with
      ⟨senv1, hStBody, hPtr0, hOut0, hOut1, hDoneFlag, hX9, hArgsLoop, hArgsExit⟩
    refine Eq.ndrec (motive := fun e => BufFuncMReaches _
      (evalPromotedOps symAddr ab tls _ e [] _) _ _)
      (bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
        (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) _ hStBody ?_) ?_
    swap
    · dsimp only [List.reverse, List.reverseAux, List.map]
      simp only [List.cons_append, List.nil_append, SymVal.eval, evalCorePureOp, evalBinOp,
        argAt, Val.asInt, List.getD_cons_zero, List.getD_cons_succ, ↓reduceDIte, hAddrLo]
      rfl
    let res := invNttLayer2VecPair vLo vHi (127 - 4 * c)
    have hResEq : res = (PolyVec128 p1 ⟨2 * c, by omega⟩, PolyVec128 p1 ⟨2 * c + 1, by omega⟩) :=
      invNttLayer2VecPair_eq_polyVec128 hDotSz hc
    have hW0 : BufCell.write (.init uPtr .full uBs) (uPtr + BitVec.ofNat 64 (32 * c)) .w128 (.v128 res.1) =
        some [.init uPtr .full (updateBytes uBs (32 * c) (Val.encodeLE .w128 (.v128 res.1)))] :=
      bufCell_write_w128_off res.1 (by omega) (by omega)
    refine buf_step_store_cell (idx := 1) (hGet := rfl) (hWrite := hW0)
      (by rw [envGet_map_symVal]; exact hPtr0)
      (by rw [envGet_map_symVal]; exact hOut0) ?_
    refine buf_step_pure_val (v := .int .w64 16#64) rfl ?_
    refine buf_step_pure_val (v := .int .w64 (uPtr + BitVec.ofNat 64 (32 * c + 16)))
      (by change evalCorePureOp symAddr ab tls (.bin .add .w64)
            [envGet (List.map (SymVal.eval fun _ => 0#64) senv1) 0, .int .w64 16#64] = _
          rw [envGet_map_symVal, hPtr0]
          simp only [evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ,
            Val.asInt, ↓reduceDIte]
          rw [bv64_add_ofNat_assoc]) ?_
    let uBs1 := updateBytes uBs (32 * c) (Val.encodeLE .w128 (.v128 res.1))
    have hU1L : uBs1.length = 512 := (updateBytes_length_eq (by rw [encodeLE_w128_length, hUL]; omega)).trans hUL
    have hW1 : BufCell.write (.init uPtr .full uBs1) (uPtr + BitVec.ofNat 64 (32 * c + 16)) .w128 (.v128 res.2) =
        some [.init uPtr .full (updateBytes uBs1 (32 * c + 16) (Val.encodeLE .w128 (.v128 res.2)))] :=
      bufCell_write_w128_off res.2 (by omega) (by omega)
    refine buf_step_store_cell (idx := 1) (hGet := rfl) (hWrite := hW1) rfl
      (by change envGet (List.map (SymVal.eval fun _ => 0#64) senv1) 2 = _; rw [envGet_map_symVal]; exact hOut1) ?_
    refine buf_step_pure_val (v := .int .w64 32#64) rfl ?_
    refine buf_step_pure_val (v := .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row + 32 * (c + 1))))
      (by change evalCorePureOp symAddr ab tls (.bin .add .w64)
            [envGet (List.map (SymVal.eval fun _ => 0#64) senv1) 63, .int .w64 32#64] = _
          rw [envGet_map_symVal, hX9]
          simp only [evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ,
            Val.asInt, ↓reduceDIte]
          rw [bv64_add_ofNat_assoc, show 30592 + 512 * row + 32 * c + 32 = 30592 + 512 * row + 32 * (c + 1) by omega]) ?_
    refine buf_step_pure_val (v := .bool (!(decide (c + 1 = 16))))
      (by change evalCorePureOp symAddr ab tls .boolNot
            [envGet (List.map (SymVal.eval fun _ => 0#64) senv1) 21] = _
          rw [envGet_map_symVal, hDoneFlag]; rfl) ?_
    simp only [evalPromotedOps, hTerm300, evalPromotedTerm]
    dsimp only [envGet, List.getD_cons_zero]
    let uBs2 := updateBytes uBs1 (32 * c + 16) (Val.encodeLE .w128 (.v128 res.2))
    have hU2L : uBs2.length = 512 := (updateBytes_length_eq (by rw [encodeLE_w128_length, hU1L]; omega)).trans hU1L
    have hU2Done : ∀ (k : Nat) (hk : k < 32), k < 2 * (c + 1) →
        (uBs2.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 p1 ⟨k, hk⟩)) := by
      intro k hk hlt
      by_cases hk1 : k = 2 * c + 1
      · subst hk1
        have hEq := updateBytes_chunk16_eq (bs := uBs1) (k := 2 * c + 1) (v := res.2) (by omega)
        rw [show 16 * (2 * c + 1) = 32 * c + 16 by omega] at hEq ⊢
        simpa [uBs2, hResEq] using hEq
      · have hNe1 := updateBytes_chunk16_ne (bs := uBs1) (k := 2 * c + 1) (j := k) (v := res.2) hk1 (by omega) (by omega)
        rw [show 16 * (2 * c + 1) = 32 * c + 16 by omega] at hNe1
        rw [show (uBs2.drop (16 * k)).take 16 = (uBs1.drop (16 * k)).take 16 from hNe1]
        by_cases hk0 : k = 2 * c
        · subst hk0
          have hEq := updateBytes_chunk16_eq (bs := uBs) (k := 2 * c) (v := res.1) (by omega)
          rw [show 16 * (2 * c) = 32 * c by omega] at hEq ⊢
          simpa [uBs1, hResEq] using hEq
        · have hNe0 := updateBytes_chunk16_ne (bs := uBs) (k := 2 * c) (j := k) (v := res.1) hk0 (by omega) (by omega)
          rw [show 16 * (2 * c) = 32 * c by omega] at hNe0
          rw [show (uBs1.drop (16 * k)).take 16 = (uBs.drop (16 * k)).take 16 from hNe0]
          exact hUDone k hk (by omega)
    have hU2Todo : ∀ (k : Nat) (hk : k < 32), 2 * (c + 1) ≤ k →
        (uBs2.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 dotPoly ⟨k, hk⟩)) := by
      intro k hk hge
      have hNe1 := updateBytes_chunk16_ne (bs := uBs1) (k := 2 * c + 1) (j := k) (v := res.2) (by omega) (by omega) (by omega)
      rw [show 16 * (2 * c + 1) = 32 * c + 16 by omega] at hNe1
      rw [show (uBs2.drop (16 * k)).take 16 = (uBs1.drop (16 * k)).take 16 from hNe1]
      have hNe0 := updateBytes_chunk16_ne (bs := uBs) (k := 2 * c) (j := k) (v := res.1) (by omega) (by omega) (by omega)
      rw [show 16 * (2 * c) = 32 * c by omega] at hNe0
      rw [show (uBs1.drop (16 * k)).take 16 = (uBs.drop (16 * k)).take 16 from hNe0]
      exact hUTodo k hk (by omega)
    by_cases hLast : c + 1 = 16
    · simp only [hLast, decide_true, Bool.not_true, Val.asBool]
      refine BufFuncMReaches.ret ?_
      dsimp only []
      rw [show envGetList (.bool false ::
          .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row + 32 * 16)) ::
          .int .w64 32#64 ::
          .int .w64 (uPtr + BitVec.ofNat 64 (32 * c + 16)) ::
          .int .w64 16#64 :: List.map (SymVal.eval fun _ => 0#64) senv1)
          [72, 71, 70, 69, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 34, 55, 52, 51, 50, 48, 47, 46, 45, 44] =
          envGetList (List.map (SymVal.eval fun _ => 0#64) senv1)
          [67, 66, 65, 64, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 29, 50, 47, 46, 45, 43, 42, 41, 40, 39] from rfl,
        envGetList_map_symVal, hArgsExit]
      have hFull : uBs2 = poly16ToBytes p1 := eq_poly16ToBytes_of_chunk16 hU2L fun k hk => hU2Done k hk (by omega)
      simpa [BufMem.replaceAt, uBs2, hFull] using hCont
    · simp only [hLast, decide_false, Bool.not_false, Val.asBool]
      refine BufFuncMReaches.ret ?_
      dsimp only []
      have hLoopEq : envGetList (.bool true ::
          .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row + 32 * (c + 1))) ::
          .int .w64 32#64 ::
          .int .w64 (uPtr + BitVec.ofNat 64 (32 * c + 16)) ::
          .int .w64 16#64 :: List.map (SymVal.eval fun _ => 0#64) senv1)
          [72, 71, 70, 69, 1, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 32, 48, 47, 46, 45, 44] =
          (envGetList (List.map (SymVal.eval fun _ => 0#64) senv1) [67, 66, 65, 64] ++
           [.int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row + 32 * (c + 1)))] ++
           envGetList (List.map (SymVal.eval fun _ => 0#64) senv1)
             [62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 27, 43, 42, 41, 40, 39]) := rfl
      rw [hLoopEq]
      have hSplitArgs : envGetList (List.map (SymVal.eval fun _ => 0#64) senv1) [67, 66, 65, 64] ++
          [.int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row + 32 * (c + 1)))] ++
          envGetList (List.map (SymVal.eval fun _ => 0#64) senv1)
            [62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 27, 43, 42, 41, 40, 39] =
          [ .int .w64 20159#64, .int .w64 zetasPtr,
            .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
            .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
            .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row + 32 * (c + 1))),
            .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
            .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
            .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
            .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
            .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
            .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16), .v128 (dup8x16 62209#16),
            .v128 0x01000100050405040302030207060706#128,
            .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 (row + 1)),
            .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
            .int .w64 (ab 0 + 26448#64), .int .w64 (BitVec.ofNat 64 (248 - 8 * (c + 1))),
            .int .w64 62209#64, .int .w64 3329#64,
            .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64),
            .int .w64 uPtr ] := by
        rw [show envGetList (List.map (SymVal.eval fun _ => 0#64) senv1) [67, 66, 65, 64] =
              (envGetList (List.map (SymVal.eval fun _ => 0#64) senv1)
                [67, 66, 65, 64, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 27, 43, 42, 41, 40, 39]).take 4 from rfl,
            show envGetList (List.map (SymVal.eval fun _ => 0#64) senv1)
                [62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 27, 43, 42, 41, 40, 39] =
              (envGetList (List.map (SymVal.eval fun _ => 0#64) senv1)
                [67, 66, 65, 64, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 27, 43, 42, 41, 40, 39]).drop 4 from rfl,
            envGetList_map_symVal, hArgsLoop]
        rfl
      rw [hSplitArgs]
      refine ih (rem - 1) (by omega) _ [] _ ⟨by omega, by omega, rfl, ?_, uBs2, rfl, hU2L, ?_, ?_⟩
      · rw [show 16 - (rem - 1) = c + 1 by omega]
      · intro k hk hlt; exact hU2Done k hk (by omega)
      · intro k hk hge; exact hU2Todo k hk (by omega))
    16 _ [] _ ⟨by omega, by omega, rfl, rfl, poly16ToBytes dotPoly, rfl, poly16ToBytes_length dotPoly,
      fun k _ hk => by omega, fun k hk _ => chunk16_of_poly16ToBytes dotPoly hk⟩

private theorem b301_to_b302_bufReaches {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop}
    (zetasPtr x29Val : BitVec 64) (row : Nat)
    (hCont : BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      302
      [ .int .w64 20159#64, .int .w64 zetasPtr,
        .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
        .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
        .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
        .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
        .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
        .v128 0x01000100010001000302030203020302#128,
        .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16),
        .v128 (dup8x16 20159#16), .v128 (dup8x16 62209#16),
        .int .w64 (BitVec.ofNat 64 (row + 1)),
        .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
        .int .w64 (ab 0 + 26448#64), .int .w64 124#64,
        .int .w64 62209#64, .int .w64 3329#64,
        .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ]
      [] [.init (ab 0 + 144#64) .full cst16_off2150Atom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      301
      [ .int .w64 20159#64, .int .w64 zetasPtr,
        .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
        .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
        .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
        .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
        .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
        .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16),
        .v128 (dup8x16 20159#16), .v128 (dup8x16 62209#16),
        .int .w64 (BitVec.ofNat 64 (row + 1)),
        .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
        .int .w64 (ab 0 + 26448#64), .int .w64 62209#64, .int .w64 3329#64,
        .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ]
      [] [.init (ab 0 + 144#64) .full cst16_off2150Atom.bytes] arm64BufRawSem := by
  let roBuf : SymBuf := {
    base := ab 0 + 144#64, len := 16, dq := .full, constBytes := none,
    chunk16 := some (fun _ => 0x01000100010001000302030203020302#128),
    cache16 := [], cache8 := []
  }
  have hM : SymBufsMatch [roBuf] [.init (ab 0 + 144#64) .full cst16_off2150Atom.bytes] := by
    refine symBufsMatch_cons ?_ symBufsMatch_nil
    refine ⟨cst16_off2150Atom.bytes, rfl, by dsimp [roBuf]; decide, by dsimp [roBuf]; decide,
      (fun _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), ?_⟩
    intro f k hF _ hLt
    simp only [roBuf, Option.some.injEq] at hF hLt; subst hF
    have hk0 : k = 0 := by omega
    subst hk0; decide
  have hBlk301 : mlkemV5KyberDec_l1.blocks[301]? = some ((mlkemV5KyberDec_l1.blocks[301]?).getD default) := rfl
  have hTerm301 : ((mlkemV5KyberDec_l1.blocks[301]?).getD default).term =
      .br 302 [31, 30, 29, 28, 2, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 4, 17, 16, 15, 14, 13, 12, 11, 0, 10, 9, 8, 7, 6] := rfl
  let sargs := ([ .int .w64 20159#64, .int .w64 zetasPtr,
      .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
      .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
      .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
      .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
      .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
      .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
      .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
      .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16),
      .v128 (dup8x16 20159#16), .v128 (dup8x16 62209#16),
      .int .w64 (BitVec.ofNat 64 (row + 1)),
      .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
      .int .w64 (ab 0 + 26448#64), .int .w64 62209#64, .int .w64 3329#64,
      .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64),
      .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ] : List Val).map SymVal.val
  change BufReaches _ _ _ _ _ 301 (sargs.map (SymVal.eval (symBases [roBuf]))) [] _ _
  refine bufReaches_br_of_stepFlatOps (slices := [(144, 16, 0)])
    (symMap := fun _ => none) (allocaMap := fun _ => none)
    hBlk301 hTerm301
    (by intro s l i hm; simp at hm; rcases hm with ⟨rfl, rfl, rfl⟩; rfl)
    (symBases_agree [roBuf]) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
    (rfl : stepFlatOps [(144, 16, 0)] (fun _ => none) (fun _ => none)
      ((mlkemV5KyberDec_l1.blocks[301]?).getD default).ops sargs.reverse [roBuf] = some (_, _))
    hM fun m' hM' => ?_
  rcases symBufsMatch_cons_elim hM' with ⟨c0, m1, rfl, hMc0, hM1⟩
  rw [symBufsMatch_nil_elim hM1]
  rcases hMc0 with ⟨bs0, rfl, hL0, _, _, _, _, hCh0⟩
  have hBs0 : bs0 = cst16_off2150Atom.bytes := by
    have hEq := hCh0 _ 0 rfl rfl (by dsimp [roBuf]; decide)
    have hL0' : bs0.length = 16 := hL0
    have hSl : (bs0.drop 0).take 16 = bs0 := by simp [List.take_of_length_le (Nat.le_of_eq hL0')]
    rw [hSl] at hEq
    simpa [roBuf, show Val.encodeLE .w128 (.v128 0x01000100010001000302030203020302#128) =
      cst16_off2150Atom.bytes from by decide] using hEq
  subst hBs0
  dsimp only [symEnvGet, sargs, List.reverse, List.reverseAux, List.append, List.map]
  simp only [List.getD_cons_zero, List.getD_cons_succ,
    SymVal.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt, ↓reduceDIte, BitVec.zero_or]
  exact hCont

private theorem b302_body_step_eq
    (ab : AllocaId → BitVec 64) (zetasPtr x29Val : BitVec 64) (row c : Nat) (hc : c < 16)
    (vLo vHi : BitVec 128) :
    let zWord := word32OfBytesLE zetaAtom.bytes (124 - 4 * c)
    let a302 : List Val :=
      [ .int .w64 20159#64, .int .w64 zetasPtr,
        .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
        .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row + 32 * c)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
        .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
        .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
        .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
        .v128 0x01000100010001000302030203020302#128,
        .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16),
        .v128 (dup8x16 20159#16), .v128 (dup8x16 62209#16),
        .int .w64 (BitVec.ofNat 64 (row + 1)),
        .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
        .int .w64 (ab 0 + 26448#64), .int .w64 (BitVec.ofNat 64 (124 - 4 * c)),
        .int .w64 62209#64, .int .w64 3329#64,
        .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ]
    let sPre : List SymVal :=
      [ .val (.v128 vHi),
        .val (.int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row) + BitVec.ofNat 64 (32 * c) + 16#64)),
        .val (.int .w64 16#64),
        .val (.v128 vLo),
        .val (.int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row) + BitVec.ofNat 64 (32 * c))),
        .val (.int .w64 18446744073709551600#64),
        .val (.v128 (zWord.zeroExtend 128)),
        .val (.int .w32 zWord),
        .val (.int .w64 (zetasPtr + BitVec.ofNat 64 (124 - 4 * c))) ] ++
      a302.reverse.map SymVal.val
    let opsBody := (((mlkemV5KyberDec_l1.blocks[302]?).getD default).ops.drop 9).take 26
    let res := invNttLayer4VecPair vLo vHi (63 - 2 * c)
    ∃ senv1,
      stepMlKemOpsFast (fun _ => none) (fun _ => none) opsBody sPre [] = some (senv1, []) ∧
      (symEnvGet senv1 0).eval (fun _ => 0#64) =
        .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row) + BitVec.ofNat 64 (32 * c)) ∧
      (symEnvGet senv1 3).eval (fun _ => 0#64) = .v128 res.1 ∧
      (symEnvGet senv1 2).eval (fun _ => 0#64) = .v128 res.2 ∧
      (symEnvGet senv1 18).eval (fun _ => 0#64) = .bool (decide (c + 1 = 16)) ∧
      (symEnvGet senv1 59).eval (fun _ => 0#64) =
        .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row + 32 * c)) ∧
      ([63, 62, 61, 60, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 24, 39, 38, 37, 36, 35].map
        (symEnvGet senv1)).map (SymVal.eval (fun _ => 0#64)) =
        [ .int .w64 20159#64, .int .w64 zetasPtr,
          .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
          .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
          .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
          .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
          .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
          .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
          .v128 0x01000100010001000302030203020302#128,
          .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16),
          .v128 (dup8x16 20159#16), .v128 (dup8x16 62209#16),
          .int .w64 (BitVec.ofNat 64 (row + 1)),
          .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
          .int .w64 (ab 0 + 26448#64), .int .w64 (BitVec.ofNat 64 (124 - 4 * (c + 1))),
          .int .w64 62209#64, .int .w64 3329#64,
          .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ] ∧
      ([63, 61, 60, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 47, 46, 45, 43, 42, 41, 39, 38, 37, 36, 35].map
        (symEnvGet senv1)).map (SymVal.eval (fun _ => 0#64)) =
        [ .int .w64 20159#64,
          .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
          .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
          .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
          .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
          .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
          .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
          .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16), .v128 (dup8x16 20159#16),
          .int .w64 (BitVec.ofNat 64 (row + 1)),
          .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
          .int .w64 (ab 0 + 26448#64), .int .w64 62209#64, .int .w64 3329#64,
          .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ] := by
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [symEnvGet, List.reverse, List.reverseAux, List.append, List.map,
      List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
    simp only [evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte]
    rw [bv64_add_sub16 (ab 0) (30592 + 512 * row) (32 * c) (by omega),
        show 30592 + 512 * row - 16 = 30576 + 512 * row by omega]
  · dsimp only [symEnvGet, List.reverse, List.reverseAux, List.append, List.map,
      List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
    simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.as128]
    refine congrArg Val.v128 ?_
    rw [insertLane128_64_orr_eq_zip1_2d, ntt768_simdZip1_eq, ntt768_simdZip2_eq, tbl_zetaAtom_layer4 hc]
    exact congrArg Prod.fst (invNttLayer4VecPair_eq_asm vLo vHi (63 - 2 * c))
  · dsimp only [symEnvGet, List.reverse, List.reverseAux, List.append, List.map,
      List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
    refine congrArg Val.v128 ?_
    rw [ntt768_simdZip2_eq, ntt768_simdZip1_eq, ntt768_simdZip2_eq, tbl_zetaAtom_layer4 hc]
    exact congrArg Prod.snd (invNttLayer4VecPair_eq_asm vLo vHi (63 - 2 * c))
  · dsimp only [symEnvGet, List.reverse, List.reverseAux, List.append, List.map,
      List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
    simp only [evalCorePureOp, evalBinOp, evalCmpPred, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte]
    have hSub : BitVec.ofNat 64 (124 - 4 * c) - 4#64 = BitVec.ofNat 64 (124 - 4 * (c + 1)) := by
      rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_sub_ofNat (by omega),
          show 124 - 4 * c - 4 = 124 - 4 * (c + 1) by omega]
    rw [hSub, b302_done_flag hc]
  · dsimp only [symEnvGet, List.reverse, List.reverseAux, List.append, List.map,
      List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
  · dsimp only [symEnvGet, List.reverse, List.reverseAux, List.append, List.map,
      List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
    simp only [evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte]
    have hSub : BitVec.ofNat 64 (124 - 4 * c) - 4#64 = BitVec.ofNat 64 (124 - 4 * (c + 1)) := by
      rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_sub_ofNat (by omega),
          show 124 - 4 * c - 4 = 124 - 4 * (c + 1) by omega]
    rw [hSub]
  · dsimp only [symEnvGet, List.reverse, List.reverseAux, List.append, List.map,
      List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]

private theorem b302_loop_bufReaches {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop}
    (zetasPtr x29Val : BitVec 64) (row : Nat) (p1 : Poly16) (hP1Sz : p1.size = 256)
    (hCont : BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      303
      [ .int .w64 20159#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
        .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
        .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
        .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
        .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
        .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16), .v128 (dup8x16 20159#16),
        .int .w64 (BitVec.ofNat 64 (row + 1)),
        .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
        .int .w64 (ab 0 + 26448#64), .int .w64 62209#64, .int .w64 3329#64,
        .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ]
      []
      [ .init zetasPtr .discarded zetaAtom.bytes,
        .init (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) .full
          (poly16ToBytes (CryptoGames.MLKEM.neonInvNttStage16 4 63 false p1).1) ]
      arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      302
      [ .int .w64 20159#64, .int .w64 zetasPtr,
        .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
        .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
        .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
        .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
        .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
        .v128 0x01000100010001000302030203020302#128,
        .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16),
        .v128 (dup8x16 20159#16), .v128 (dup8x16 62209#16),
        .int .w64 (BitVec.ofNat 64 (row + 1)),
        .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
        .int .w64 (ab 0 + 26448#64), .int .w64 124#64,
        .int .w64 62209#64, .int .w64 3329#64,
        .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ]
      []
      [ .init zetasPtr .discarded zetaAtom.bytes,
        .init (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) .full (poly16ToBytes p1) ]
      arm64BufRawSem := by
  let p2 := (CryptoGames.MLKEM.neonInvNttStage16 4 63 false p1).1
  let uPtr := ab 0 + BitVec.ofNat 64 (30576 + 512 * row)
  let Inv : Nat → List Val → RegEnv → BufMem → Prop := fun rem vs rs m =>
    rem ≤ 16 ∧ rem > 0 ∧
    let c := 16 - rem
    rs = [] ∧
    vs = [ .int .w64 20159#64, .int .w64 zetasPtr,
      .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
      .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
      .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row + 32 * c)),
      .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
      .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
      .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
      .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
      .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
      .v128 0x01000100010001000302030203020302#128,
      .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16),
      .v128 (dup8x16 20159#16), .v128 (dup8x16 62209#16),
      .int .w64 (BitVec.ofNat 64 (row + 1)),
      .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
      .int .w64 (ab 0 + 26448#64), .int .w64 (BitVec.ofNat 64 (124 - 4 * c)),
      .int .w64 62209#64, .int .w64 3329#64,
      .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64),
      .int .w64 uPtr ] ∧
    ∃ uBs, m = [.init zetasPtr .discarded zetaAtom.bytes, .init uPtr .full uBs] ∧
      uBs.length = 512 ∧
      (∀ (k : Nat) (hk : k < 32), k < 2 * c →
        (uBs.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 p2 ⟨k, hk⟩))) ∧
      (∀ (k : Nat) (hk : k < 32), 2 * c ≤ k →
        (uBs.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 p1 ⟨k, hk⟩)))
  refine BufReaches.loop_nat 302 Inv Stop (fun rem vs rs m ih hInv => by
    rcases hInv with ⟨hRemLe, hRemPos, rfl, rfl, uBs, rfl, hUL, hUDone, hUTodo⟩
    set c := 16 - rem
    have hc : c < 16 := by omega
    have hBlk302 : mlkemV5KyberDec_l1.blocks[302]? = some ((mlkemV5KyberDec_l1.blocks[302]?).getD default) := rfl
    let ops302 := ((mlkemV5KyberDec_l1.blocks[302]?).getD default).ops
    have hOps302 : (promoteBlock Mem2RegPlan.empty 302 ((mlkemV5KyberDec_l1.blocks[302]?).getD default)).ops =
        (ops302.take 1).map .orig ++
        (.orig (.load .w32 0) ::
          (((ops302.drop 2).take 3).map .orig ++
          (.orig (.load .w128 0) ::
            (((ops302.drop 6).take 2).map .orig ++
            (.orig (.load .w128 0) ::
              (((ops302.drop 9).take 26).map .orig ++
              (.orig (.store .w128 0 3) ::
                .orig (.pure (.const .w64 16#64) []) ::
                .orig (.pure (.bin .add .w64) [1, 0]) ::
                .orig (.store .w128 0 4) ::
                .orig (.pure (.const .w64 32#64) []) ::
                .orig (.pure (.bin .add .w64) [62, 0]) ::
                .orig (.pure .boolNot [22]) :: []))))))) := rfl
    have hTerm302 : ((mlkemV5KyberDec_l1.blocks[302]?).getD default).term =
        .condBr 0 302 [68, 67, 66, 65, 1, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 29, 44, 43, 42, 41, 40]
          303 [68, 66, 65, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 52, 51, 50, 48, 47, 46, 44, 43, 42, 41, 40] := rfl
    refine BufReaches.step_blk_eq hBlk302 hOps302 ?_
    let vLo := PolyVec128 p1 ⟨2 * c, by omega⟩
    let vHi := PolyVec128 p1 ⟨2 * c + 1, by omega⟩
    let zWord := word32OfBytesLE zetaAtom.bytes (124 - 4 * c)
    have hAddrLo : ab 0 + BitVec.ofNat 64 (30592 + 512 * row + 32 * c) + 18446744073709551600#64 =
        uPtr + BitVec.ofNat 64 (32 * c) := by
      rw [bv64_add_sub16 (ab 0) (30592 + 512 * row) (32 * c) (by omega),
          show 30592 + 512 * row - 16 = 30576 + 512 * row by omega]
    have hRLo : BufCell.read (.init uPtr .full uBs) (uPtr + BitVec.ofNat 64 (32 * c)) .w128 = some (.v128 vLo) :=
      bufCell_read_w128_off (by omega) (by omega)
        (by rw [show 32 * c = 16 * (2 * c) by omega]; exact hUTodo (2 * c) (by omega) (by omega))
    have hRHi : BufCell.read (.init uPtr .full uBs) (uPtr + BitVec.ofNat 64 (32 * c) + 16#64) .w128 = some (.v128 vHi) := by
      rw [bv64_add_ofNat_assoc]
      exact bufCell_read_w128_off (by omega) (by omega)
        (by rw [show 32 * c + 16 = 16 * (2 * c + 1) by omega]; exact hUTodo (2 * c + 1) (by omega) (by omega))
    rw [← list_map_symVal_eval (fun _ => 0#64) ([ .int .w64 20159#64, .int .w64 zetasPtr,
      .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
      .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
      .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row + 32 * c)),
      .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
      .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
      .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
      .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
      .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
      .v128 0x01000100010001000302030203020302#128,
      .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16),
      .v128 (dup8x16 20159#16), .v128 (dup8x16 62209#16),
      .int .w64 (BitVec.ofNat 64 (row + 1)),
      .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
      .int .w64 (ab 0 + 26448#64), .int .w64 (BitVec.ofNat 64 (124 - 4 * c)),
      .int .w64 62209#64, .int .w64 3329#64,
      .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64),
      .int .w64 uPtr ].reverse)]
    refine bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) _ (rfl : stepMlKemOpsFast _ _ _ _ [] = some (_, [])) ?_
    refine buf_step_load_cell (idx := 0) (hGet := rfl)
      (hRead := bufCell_read_w32_zeta (off := 124 - 4 * c) (by omega))
      (by dsimp only [List.reverse, List.reverseAux, List.map, envGet]
          simp only [List.getD_cons_zero, List.getD_cons_succ, SymVal.eval, evalCorePureOp, evalBinOp,
            argAt, Val.asInt, ↓reduceDIte]) ?_
    rw [show (.int .w32 zWord :: _) = ((.val (.int .w32 zWord) :: _).map (SymVal.eval (fun _ => 0#64))) from rfl]
    refine bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) _ (rfl : stepMlKemOpsFast _ _ _ _ [] = some (_, [])) ?_
    refine buf_step_load_cell (idx := 1) (hGet := rfl) (hRead := hRLo)
      (by dsimp only [List.reverse, List.reverseAux, List.map, envGet]
          simp only [List.getD_cons_zero, List.getD_cons_succ, SymVal.eval, evalCorePureOp, evalBinOp,
            argAt, Val.asInt, ↓reduceDIte, hAddrLo]) ?_
    rw [show (.v128 vLo :: _) = ((.val (.v128 vLo) :: _).map (SymVal.eval (fun _ => 0#64))) from rfl]
    refine bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) _ (rfl : stepMlKemOpsFast _ _ _ _ [] = some (_, [])) ?_
    refine buf_step_load_cell (idx := 1) (hGet := rfl) (hRead := hRHi)
      (by dsimp only [List.reverse, List.reverseAux, List.map, envGet]
          simp only [List.getD_cons_zero, List.getD_cons_succ, SymVal.eval, evalCorePureOp, evalBinOp,
            argAt, Val.asInt, ↓reduceDIte, hAddrLo]) ?_
    rcases b302_body_step_eq ab zetasPtr x29Val row c hc vLo vHi with
      ⟨senv1, hStBody, hPtr0, hOut0, hOut1, hDoneFlag, hX9, hArgsLoop, hArgsExit⟩
    refine Eq.ndrec (motive := fun e => BufFuncMReaches _
      (evalPromotedOps symAddr ab tls _ e [] _) _ _)
      (bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
        (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) _ hStBody ?_) ?_
    swap
    · dsimp only [List.reverse, List.reverseAux, List.map]
      simp only [List.cons_append, List.nil_append, SymVal.eval, evalCorePureOp, evalBinOp,
        argAt, Val.asInt, List.getD_cons_zero, List.getD_cons_succ, ↓reduceDIte, hAddrLo]
      rfl
    let res := invNttLayer4VecPair vLo vHi (63 - 2 * c)
    have hResEq : res = (PolyVec128 p2 ⟨2 * c, by omega⟩, PolyVec128 p2 ⟨2 * c + 1, by omega⟩) :=
      invNttLayer4VecPair_eq_polyVec128 hP1Sz hc
    have hW0 : BufCell.write (.init uPtr .full uBs) (uPtr + BitVec.ofNat 64 (32 * c)) .w128 (.v128 res.1) =
        some [.init uPtr .full (updateBytes uBs (32 * c) (Val.encodeLE .w128 (.v128 res.1)))] :=
      bufCell_write_w128_off res.1 (by omega) (by omega)
    refine buf_step_store_cell (idx := 1) (hGet := rfl) (hWrite := hW0)
      (by rw [envGet_map_symVal]; exact hPtr0)
      (by rw [envGet_map_symVal]; exact hOut0) ?_
    refine buf_step_pure_val (v := .int .w64 16#64) rfl ?_
    refine buf_step_pure_val (v := .int .w64 (uPtr + BitVec.ofNat 64 (32 * c + 16)))
      (by change evalCorePureOp symAddr ab tls (.bin .add .w64)
            [envGet (List.map (SymVal.eval fun _ => 0#64) senv1) 0, .int .w64 16#64] = _
          rw [envGet_map_symVal, hPtr0]
          simp only [evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ,
            Val.asInt, ↓reduceDIte]
          rw [bv64_add_ofNat_assoc]) ?_
    let uBs1 := updateBytes uBs (32 * c) (Val.encodeLE .w128 (.v128 res.1))
    have hU1L : uBs1.length = 512 := (updateBytes_length_eq (by rw [encodeLE_w128_length, hUL]; omega)).trans hUL
    have hW1 : BufCell.write (.init uPtr .full uBs1) (uPtr + BitVec.ofNat 64 (32 * c + 16)) .w128 (.v128 res.2) =
        some [.init uPtr .full (updateBytes uBs1 (32 * c + 16) (Val.encodeLE .w128 (.v128 res.2)))] :=
      bufCell_write_w128_off res.2 (by omega) (by omega)
    refine buf_step_store_cell (idx := 1) (hGet := rfl) (hWrite := hW1) rfl
      (by change envGet (List.map (SymVal.eval fun _ => 0#64) senv1) 2 = _; rw [envGet_map_symVal]; exact hOut1) ?_
    refine buf_step_pure_val (v := .int .w64 32#64) rfl ?_
    refine buf_step_pure_val (v := .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row + 32 * (c + 1))))
      (by change evalCorePureOp symAddr ab tls (.bin .add .w64)
            [envGet (List.map (SymVal.eval fun _ => 0#64) senv1) 59, .int .w64 32#64] = _
          rw [envGet_map_symVal, hX9]
          simp only [evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ,
            Val.asInt, ↓reduceDIte]
          rw [bv64_add_ofNat_assoc, show 30592 + 512 * row + 32 * c + 32 = 30592 + 512 * row + 32 * (c + 1) by omega]) ?_
    refine buf_step_pure_val (v := .bool (!(decide (c + 1 = 16))))
      (by change evalCorePureOp symAddr ab tls .boolNot
            [envGet (List.map (SymVal.eval fun _ => 0#64) senv1) 18] = _
          rw [envGet_map_symVal, hDoneFlag]; rfl) ?_
    simp only [evalPromotedOps, hTerm302, evalPromotedTerm]
    dsimp only [envGet, List.getD_cons_zero]
    let uBs2 := updateBytes uBs1 (32 * c + 16) (Val.encodeLE .w128 (.v128 res.2))
    have hU2L : uBs2.length = 512 := (updateBytes_length_eq (by rw [encodeLE_w128_length, hU1L]; omega)).trans hU1L
    have hU2Done : ∀ (k : Nat) (hk : k < 32), k < 2 * (c + 1) →
        (uBs2.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 p2 ⟨k, hk⟩)) := by
      intro k hk hlt
      by_cases hk1 : k = 2 * c + 1
      · subst hk1
        have hEq := updateBytes_chunk16_eq (bs := uBs1) (k := 2 * c + 1) (v := res.2) (by omega)
        rw [show 16 * (2 * c + 1) = 32 * c + 16 by omega] at hEq ⊢
        simpa [uBs2, hResEq] using hEq
      · have hNe1 := updateBytes_chunk16_ne (bs := uBs1) (k := 2 * c + 1) (j := k) (v := res.2) hk1 (by omega) (by omega)
        rw [show 16 * (2 * c + 1) = 32 * c + 16 by omega] at hNe1
        rw [show (uBs2.drop (16 * k)).take 16 = (uBs1.drop (16 * k)).take 16 from hNe1]
        by_cases hk0 : k = 2 * c
        · subst hk0
          have hEq := updateBytes_chunk16_eq (bs := uBs) (k := 2 * c) (v := res.1) (by omega)
          rw [show 16 * (2 * c) = 32 * c by omega] at hEq ⊢
          simpa [uBs1, hResEq] using hEq
        · have hNe0 := updateBytes_chunk16_ne (bs := uBs) (k := 2 * c) (j := k) (v := res.1) hk0 (by omega) (by omega)
          rw [show 16 * (2 * c) = 32 * c by omega] at hNe0
          rw [show (uBs1.drop (16 * k)).take 16 = (uBs.drop (16 * k)).take 16 from hNe0]
          exact hUDone k hk (by omega)
    have hU2Todo : ∀ (k : Nat) (hk : k < 32), 2 * (c + 1) ≤ k →
        (uBs2.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 p1 ⟨k, hk⟩)) := by
      intro k hk hge
      have hNe1 := updateBytes_chunk16_ne (bs := uBs1) (k := 2 * c + 1) (j := k) (v := res.2) (by omega) (by omega) (by omega)
      rw [show 16 * (2 * c + 1) = 32 * c + 16 by omega] at hNe1
      rw [show (uBs2.drop (16 * k)).take 16 = (uBs1.drop (16 * k)).take 16 from hNe1]
      have hNe0 := updateBytes_chunk16_ne (bs := uBs) (k := 2 * c) (j := k) (v := res.1) (by omega) (by omega) (by omega)
      rw [show 16 * (2 * c) = 32 * c by omega] at hNe0
      rw [show (uBs1.drop (16 * k)).take 16 = (uBs.drop (16 * k)).take 16 from hNe0]
      exact hUTodo k hk (by omega)
    by_cases hLast : c + 1 = 16
    · simp only [hLast, decide_true, Bool.not_true, Val.asBool]
      refine BufFuncMReaches.ret ?_
      dsimp only []
      rw [show envGetList (.bool false ::
          .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row + 32 * 16)) ::
          .int .w64 32#64 ::
          .int .w64 (uPtr + BitVec.ofNat 64 (32 * c + 16)) ::
          .int .w64 16#64 :: List.map (SymVal.eval fun _ => 0#64) senv1)
          [68, 66, 65, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 52, 51, 50, 48, 47, 46, 44, 43, 42, 41, 40] =
          envGetList (List.map (SymVal.eval fun _ => 0#64) senv1)
          [63, 61, 60, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 47, 46, 45, 43, 42, 41, 39, 38, 37, 36, 35] from rfl,
        envGetList_map_symVal, hArgsExit]
      have hFull : uBs2 = poly16ToBytes p2 := eq_poly16ToBytes_of_chunk16 hU2L fun k hk => hU2Done k hk (by omega)
      simpa [BufMem.replaceAt, uBs2, hFull] using hCont
    · simp only [hLast, decide_false, Bool.not_false, Val.asBool]
      refine BufFuncMReaches.ret ?_
      dsimp only []
      have hLoopEq : envGetList (.bool true ::
          .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row + 32 * (c + 1))) ::
          .int .w64 32#64 ::
          .int .w64 (uPtr + BitVec.ofNat 64 (32 * c + 16)) ::
          .int .w64 16#64 :: List.map (SymVal.eval fun _ => 0#64) senv1)
          [68, 67, 66, 65, 1, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 29, 44, 43, 42, 41, 40] =
          (envGetList (List.map (SymVal.eval fun _ => 0#64) senv1) [63, 62, 61, 60] ++
           [.int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row + 32 * (c + 1)))] ++
           envGetList (List.map (SymVal.eval fun _ => 0#64) senv1)
             [58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 24, 39, 38, 37, 36, 35]) := rfl
      rw [hLoopEq]
      have hSplitArgs : envGetList (List.map (SymVal.eval fun _ => 0#64) senv1) [63, 62, 61, 60] ++
          [.int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row + 32 * (c + 1)))] ++
          envGetList (List.map (SymVal.eval fun _ => 0#64) senv1)
            [58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 24, 39, 38, 37, 36, 35] =
          [ .int .w64 20159#64, .int .w64 zetasPtr,
            .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
            .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
            .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row + 32 * (c + 1))),
            .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
            .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
            .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
            .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
            .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
            .v128 0x01000100010001000302030203020302#128,
            .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16),
            .v128 (dup8x16 20159#16), .v128 (dup8x16 62209#16),
            .int .w64 (BitVec.ofNat 64 (row + 1)),
            .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
            .int .w64 (ab 0 + 26448#64), .int .w64 (BitVec.ofNat 64 (124 - 4 * (c + 1))),
            .int .w64 62209#64, .int .w64 3329#64,
            .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64),
            .int .w64 uPtr ] := by
        rw [show envGetList (List.map (SymVal.eval fun _ => 0#64) senv1) [63, 62, 61, 60] =
              (envGetList (List.map (SymVal.eval fun _ => 0#64) senv1)
                [63, 62, 61, 60, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 24, 39, 38, 37, 36, 35]).take 4 from rfl,
            show envGetList (List.map (SymVal.eval fun _ => 0#64) senv1)
                [58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 24, 39, 38, 37, 36, 35] =
              (envGetList (List.map (SymVal.eval fun _ => 0#64) senv1)
                [63, 62, 61, 60, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 24, 39, 38, 37, 36, 35]).drop 4 from rfl,
            envGetList_map_symVal, hArgsLoop]
        rfl
      rw [hSplitArgs]
      refine ih (rem - 1) (by omega) _ [] _ ⟨by omega, by omega, rfl, ?_, uBs2, rfl, hU2L, ?_, ?_⟩
      · rw [show 16 - (rem - 1) = c + 1 by omega]
      · intro k hk hlt; exact hU2Done k hk (by omega)
      · intro k hk hge; exact hU2Todo k hk (by omega))
    16 _ [] _ ⟨by omega, by omega, rfl, rfl, poly16ToBytes p1, rfl, poly16ToBytes_length p1,
      fun k _ hk => by omega, fun k hk _ => chunk16_of_poly16ToBytes p1 hk⟩

private theorem b325_mid_step_eq (ab : AllocaId → BitVec 64) (zetasPtr x29Val : BitVec 64)
    (row c : Nat) (hc : c < 16) (uLo uHi : BitVec 128) :
    let uPtr := ab 0 + BitVec.ofNat 64 (30576 + 512 * row)
    let e1Ptr := ab 0 + BitVec.ofNat 64 (28496 + 512 * row)
    let sargs : List SymVal :=
      [ .val (.int .w64 20159#64), .val (.int .w64 (BitVec.ofNat 64 (16 - c))),
        .val (.int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row))),
        .val (.int .w64 (BitVec.ofNat 64 (2048 * (row + 1)))),
        .val (.int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row + 32 * c))),
        .val (.int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row))),
        .val (.int .w64 (ab 0 + 12480#64)), .val (.int .w64 (ab 0 + 30576#64)),
        .val (.int .w64 31498#64), .val (.int .w64 x29Val), .val (.v128 0#128),
        .val (.int .w64 64778#64), .val (.int .w64 1441#64), .val (.int .w64 55457#64),
        .val (.int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row))),
        .val (.v128 (dup8x16 1024#16)), .val (.v128 (dup8x16 3329#16)),
        .val (.v128 (dup8x16 20159#16)), .val (.v128 (dup8x16 62207#16)),
        .val (.int .w64 (BitVec.ofNat 64 (row + 1))),
        .val (.int .w64 (BitVec.ofNat 64 (16 + 512 * row))),
        .val (.int .w64 (ab 0 + 26448#64)),
        .val (.int .w64 (BitVec.ofNat 64 (16 + 512 * row + 32 * c))),
        .val (.int .w64 62209#64), .val (.int .w64 3329#64),
        .val (.int .w64 (ab 0 + 14560#64)), .val (.int .w64 (zetasPtr + 134#64)) ]
    let senv0 : List SymVal :=
      .val (.v128 uHi) ::
      .val (.int .w64 (uPtr + BitVec.ofNat 64 (32 * c + 16))) ::
      .val (.int .w64 16#64) ::
      .val (.v128 uLo) ::
      .val (.int .w64 (uPtr + BitVec.ofNat 64 (32 * c))) ::
      .val (.int .w64 18446744073709551600#64) ::
      .val (.v128 (dup8x16 1441#16)) ::
      .val (.v128 (dup8x16 55457#16)) ::
      .val (.int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row + 32 * c))) ::
      sargs.reverse
    let opsMid := (((mlkemV5KyberDec_l1.blocks[325]?).getD default).ops.drop 9).take 23
    ∃ senv1,
      stepMlKemOpsFast (fun _ => none) (fun _ => none) opsMid senv0 [] = some (senv1, []) ∧
      (symEnvGet senv1 0).eval (fun _ => 0#64) = .int .w64 (e1Ptr + BitVec.ofNat 64 (32 * c)) ∧
      (symEnvGet senv1 2).eval (fun _ => 0#64) = .v128 (simdMontMul8h uHi (dup8x16 1441#16)) ∧
      (symEnvGet senv1 3).eval (fun _ => 0#64) = .v128 (simdMontMul8h uLo (dup8x16 1441#16)) ∧
      (symEnvGet senv1 14).eval (fun _ => 0#64) = .int .w64 (BitVec.ofNat 64 (16 + 512 * row + 32 * (c + 1))) ∧
      (symEnvGet senv1 18).eval (fun _ => 0#64) = .bool (decide (c + 1 = 16)) ∧
      (symEnvGet senv1 21).eval (fun _ => 0#64) = .int .w64 (BitVec.ofNat 64 (16 - (c + 1))) ∧
      senv1.drop 23 = senv0 := by
  have hSub1 : BitVec.ofNat 64 (16 - c) - 1#64 = BitVec.ofNat 64 (16 - (c + 1)) := by
    rw [show 16 - c = (16 - (c + 1)) + 1 by omega]
    exact bv64_sub_ofNat (by omega)
  have hDone : (BitVec.ofNat 64 (16 - (c + 1)) == 0#64) = decide (c + 1 = 16) := b325_done_flag hc
  have hX15 : BitVec.ofNat 64 (16 + 512 * row + 32 * c) + 32#64 =
      BitVec.ofNat 64 (16 + 512 * row + 32 * (c + 1)) := by
    rw [show 16 + 512 * row + 32 * (c + 1) = (16 + 512 * row + 32 * c) + 32 by omega]
    exact bv64_ofNat_add _ 32
  have hE1 : ab 0 + BitVec.ofNat 64 (28512 + 512 * row + 32 * c) + 18446744073709551600#64 =
      ab 0 + BitVec.ofNat 64 (28496 + 512 * row) + BitVec.ofNat 64 (32 * c) := by
    have h1 := bv64_add_sub16 (ab 0) (28512 + 512 * row) (32 * c) (by omega)
    rw [show 28512 + 512 * row - 16 = 28496 + 512 * row by omega] at h1
    exact h1
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · simp only [symEnvGet, List.getD_cons_zero, List.getD_cons_succ, SymVal.eval,
      evalCorePureOp, evalBinOp, argAt, Val.asInt, ↓reduceDIte, hE1]
  · simp only [symEnvGet, List.getD_cons_zero, List.getD_cons_succ, SymVal.eval]
    refine congrArg Val.v128 ?_
    exact LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase.simdMontMul8h_1441_precomp uHi
  · simp only [symEnvGet, List.getD_cons_succ, SymVal.eval]
    refine congrArg Val.v128 ?_
    exact LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase.simdMontMul8h_1441_precomp uLo
  · dsimp only [symEnvGet, List.map, List.append]
    simp only [List.getD_cons_zero, List.getD_cons_succ, SymVal.eval,
      evalCorePureOp, evalBinOp, argAt, Val.asInt, ↓reduceDIte, hX15]
  · dsimp only [symEnvGet, List.map, List.append]
    simp only [List.getD_cons_zero, List.getD_cons_succ, SymVal.eval,
      evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, ↓reduceDIte, hSub1, hDone]
  · dsimp only [symEnvGet, List.map, List.append]
    simp only [List.getD_cons_zero, List.getD_cons_succ, SymVal.eval,
      evalCorePureOp, evalBinOp, argAt, Val.asInt, ↓reduceDIte, hSub1]

private theorem b325_post_step_eq (ab : AllocaId → BitVec 64) (zetasPtr x29Val : BitVec 64)
    (row c : Nat) (mLo mHi eLo eHi : BitVec 128)
    (v0 v1 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22
      v23 v24 v25 v26 v27 v28 v29 v30 : SymVal)
    (hRem1 : SymVal.eval (fun _ => 0#64) v21 = .int .w64 (BitVec.ofNat 64 (16 - (c + 1))))
    (hDone : SymVal.eval (fun _ => 0#64) v18 = .bool (decide (c + 1 = 16)))
    (hX15 : SymVal.eval (fun _ => 0#64) v14 = .int .w64 (BitVec.ofNat 64 (16 + 512 * row + 32 * (c + 1)))) :
    let uPtr := ab 0 + BitVec.ofNat 64 (30576 + 512 * row)
    let e1Ptr := ab 0 + BitVec.ofNat 64 (28496 + 512 * row)
    let sargs : List SymVal :=
      [ .val (.int .w64 20159#64), .val (.int .w64 (BitVec.ofNat 64 (16 - c))),
        .val (.int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row))),
        .val (.int .w64 (BitVec.ofNat 64 (2048 * (row + 1)))),
        .val (.int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row + 32 * c))),
        .val (.int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row))),
        .val (.int .w64 (ab 0 + 12480#64)), .val (.int .w64 (ab 0 + 30576#64)),
        .val (.int .w64 31498#64), .val (.int .w64 x29Val), .val (.v128 0#128),
        .val (.int .w64 64778#64), .val (.int .w64 1441#64), .val (.int .w64 55457#64),
        .val (.int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row))),
        .val (.v128 (dup8x16 1024#16)), .val (.v128 (dup8x16 3329#16)),
        .val (.v128 (dup8x16 20159#16)), .val (.v128 (dup8x16 62207#16)),
        .val (.int .w64 (BitVec.ofNat 64 (row + 1))),
        .val (.int .w64 (BitVec.ofNat 64 (16 + 512 * row))),
        .val (.int .w64 (ab 0 + 26448#64)),
        .val (.int .w64 (BitVec.ofNat 64 (16 + 512 * row + 32 * c))),
        .val (.int .w64 62209#64), .val (.int .w64 3329#64),
        .val (.int .w64 (ab 0 + 14560#64)), .val (.int .w64 (zetasPtr + 134#64)) ]
    let senvPre : List SymVal :=
      .val (.v128 eHi) ::
      .val (.int .w64 (e1Ptr + BitVec.ofNat 64 (32 * c + 16))) ::
      .val (.int .w64 16#64) ::
      .val (.v128 eLo) ::
      v0 :: v1 :: .val (.v128 mHi) :: .val (.v128 mLo) ::
      v4 :: v5 :: v6 :: v7 :: v8 :: v9 :: v10 :: v11 :: v12 :: v13 :: v14 ::
      v15 :: v16 :: v17 :: v18 :: v19 :: v20 :: v21 :: v22 ::
      v23 :: v24 :: v25 :: v26 :: v27 :: v28 :: v29 :: v30 ::
      .val (.int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row + 32 * c))) ::
      sargs.reverse
    let opsPost := (((mlkemV5KyberDec_l1.blocks[325]?).getD default).ops.drop 36).take 14
    ∃ senv2,
      stepMlKemOpsFast (fun _ => none) (fun _ => none) opsPost senvPre [] = some (senv2, []) ∧
      (symEnvGet senv2 0).eval (fun _ => 0#64) = .int .w64 (uPtr + BitVec.ofNat 64 (32 * c)) ∧
      (symEnvGet senv2 2).eval (fun _ => 0#64) = .v128 (simdBarrett8h (simdAdd8h eHi mHi)) ∧
      (symEnvGet senv2 3).eval (fun _ => 0#64) = .v128 (simdBarrett8h (simdAdd8h eLo mLo)) ∧
      (symEnvGet senv2 36).eval (fun _ => 0#64) = .bool (decide (c + 1 = 16)) ∧
      (([76, 39, 74, 73, 12, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 32, 53, 52, 51, 50].map
        (symEnvGet senv2)).map (SymVal.eval (fun _ => 0#64))) =
        [ .int .w64 20159#64, .int .w64 (BitVec.ofNat 64 (16 - (c + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
          .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row + 32 * (c + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
          .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
          .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
          .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
          .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
          .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16),
          .v128 (dup8x16 20159#16), .v128 (dup8x16 62207#16),
          .int .w64 (BitVec.ofNat 64 (row + 1)),
          .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
          .int .w64 (ab 0 + 26448#64),
          .int .w64 (BitVec.ofNat 64 (16 + 512 * row + 32 * (c + 1))),
          .int .w64 62209#64, .int .w64 3329#64,
          .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64) ] ∧
      (([76, 74, 73, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 58, 57, 56, 55, 53, 52, 51, 50].map
        (symEnvGet senv2)).map (SymVal.eval (fun _ => 0#64))) =
        [ .int .w64 20159#64,
          .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
          .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
          .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
          .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
          .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
          .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
          .v128 (dup8x16 1024#16), .v128 (dup8x16 62207#16),
          .int .w64 (BitVec.ofNat 64 (row + 1)),
          .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
          .int .w64 (ab 0 + 26448#64), .int .w64 62209#64, .int .w64 3329#64,
          .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64) ] := by
  intro uPtr e1Ptr sargs senvPre opsPost
  have hSubU : ab 0 + BitVec.ofNat 64 (30592 + 512 * row + 32 * c) + 18446744073709551600#64 =
      ab 0 + BitVec.ofNat 64 (30576 + 512 * row) + BitVec.ofNat 64 (32 * c) := by
    have h1 := bv64_add_sub16 (ab 0) (30592 + 512 * row) (32 * c) (by omega)
    rw [show 30592 + 512 * row - 16 = 30576 + 512 * row by omega] at h1
    exact h1
  have hX9 : ab 0 + BitVec.ofNat 64 (28512 + 512 * row + 32 * c) + 32#64 =
      ab 0 + BitVec.ofNat 64 (28512 + 512 * row + 32 * (c + 1)) := by
    rw [show 28512 + 512 * row + 32 * (c + 1) = (28512 + 512 * row + 32 * c) + 32 by omega]
    exact bv64_add_ofNat_assoc (ab 0) _ 32
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [uPtr, symEnvGet, List.map, List.append]
    simp only [List.getD_cons_zero, List.getD_cons_succ, SymVal.eval,
      evalCorePureOp, evalBinOp, argAt, Val.asInt, ↓reduceDIte, hSubU]
  · dsimp only [symEnvGet, List.map, List.append]
    simp only [List.getD_cons_zero, List.getD_cons_succ, SymVal.eval]
    refine congrArg Val.v128 ?_
    exact simdBarrett8h_eq_mla (simdAdd8h eHi mHi)
  · dsimp only [symEnvGet, List.map, List.append]
    simp only [List.getD_cons_zero, List.getD_cons_succ, SymVal.eval]
    refine congrArg Val.v128 ?_
    exact simdBarrett8h_eq_mla (simdAdd8h eLo mLo)
  · dsimp only [symEnvGet, senvPre, List.map, List.append]
    simp only [List.getD_cons_zero, List.getD_cons_succ, hDone]
  · refine Eq.trans (congrArg (List.map (SymVal.eval fun _ => 0#64))
      (rfl : List.map (symEnvGet _)
        [76, 39, 74, 73, 12, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 32, 53, 52, 51, 50] =
        [ .val (.int .w64 20159#64), v21,
          .val (.int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row))),
          .val (.int .w64 (BitVec.ofNat 64 (2048 * (row + 1)))),
          .val (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.bin .add .w64)
            [.int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row + 32 * c)),
             evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.const .w64 32#64) []]),
          .val (.int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row))),
          .val (.int .w64 (ab 0 + 12480#64)), .val (.int .w64 (ab 0 + 30576#64)),
          .val (.int .w64 31498#64), .val (.int .w64 x29Val), .val (.v128 0#128),
          .val (.int .w64 64778#64), .val (.int .w64 1441#64), .val (.int .w64 55457#64),
          .val (.int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row))),
          .val (.v128 (dup8x16 1024#16)), .val (.v128 (dup8x16 3329#16)),
          .val (.v128 (dup8x16 20159#16)), .val (.v128 (dup8x16 62207#16)),
          .val (.int .w64 (BitVec.ofNat 64 (row + 1))),
          .val (.int .w64 (BitVec.ofNat 64 (16 + 512 * row))),
          .val (.int .w64 (ab 0 + 26448#64)), v14,
          .val (.int .w64 62209#64), .val (.int .w64 3329#64),
          .val (.int .w64 (ab 0 + 14560#64)), .val (.int .w64 (zetasPtr + 134#64)) ])) ?_
    dsimp only [List.map]
    rw [hRem1, hX15]
    simp only [SymVal.eval, evalCorePureOp, evalBinOp, argAt,
      List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte, hX9]
  · exact congrArg (List.map (SymVal.eval fun _ => 0#64))
      (rfl : List.map (symEnvGet _)
        [76, 74, 73, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 58, 57, 56, 55, 53, 52, 51, 50] =
        [ .val (.int .w64 20159#64),
          .val (.int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row))),
          .val (.int .w64 (BitVec.ofNat 64 (2048 * (row + 1)))),
          .val (.int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row))),
          .val (.int .w64 (ab 0 + 12480#64)), .val (.int .w64 (ab 0 + 30576#64)),
          .val (.int .w64 31498#64), .val (.int .w64 x29Val), .val (.v128 0#128),
          .val (.int .w64 64778#64), .val (.int .w64 1441#64), .val (.int .w64 55457#64),
          .val (.int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row))),
          .val (.v128 (dup8x16 1024#16)), .val (.v128 (dup8x16 62207#16)),
          .val (.int .w64 (BitVec.ofNat 64 (row + 1))),
          .val (.int .w64 (BitVec.ofNat 64 (16 + 512 * row))),
          .val (.int .w64 (ab 0 + 26448#64)), .val (.int .w64 62209#64), .val (.int .w64 3329#64),
          .val (.int .w64 (ab 0 + 14560#64)), .val (.int .w64 (zetasPtr + 134#64)) ])

private theorem b325_loop_bufReaches {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop}
    (zetasPtr x29Val : BitVec 64) (row : Nat) (dotPoly e1Poly : Poly16)
    (hDotSz : dotPoly.size = 256)
    (hCont : BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      326
      [ .int .w64 20159#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
        .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
        .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
        .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
        .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
        .v128 (dup8x16 1024#16), .v128 (dup8x16 62207#16),
        .int .w64 (BitVec.ofNat 64 (row + 1)),
        .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
        .int .w64 (ab 0 + 26448#64), .int .w64 62209#64, .int .w64 3329#64,
        .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64) ]
      []
      [ .init (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) .full
          (poly16ToBytes ((polyAdd16 (neonPolyInvNttFromMontInv16 dotPoly) e1Poly).map neonBarrettReduce16)),
        .init (ab 0 + BitVec.ofNat 64 (28496 + 512 * row)) .full (poly16ToBytes e1Poly) ]
      arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      325
      [ .int .w64 20159#64, .int .w64 16#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
        .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
        .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
        .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
        .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
        .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16),
        .v128 (dup8x16 20159#16), .v128 (dup8x16 62207#16),
        .int .w64 (BitVec.ofNat 64 (row + 1)),
        .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
        .int .w64 (ab 0 + 26448#64),
        .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
        .int .w64 62209#64, .int .w64 3329#64,
        .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64) ]
      []
      [ .init (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) .full
          (poly16ToBytes (neonInvNttMontgomery16 dotPoly)),
        .init (ab 0 + BitVec.ofNat 64 (28496 + 512 * row)) .full (poly16ToBytes e1Poly) ]
      arm64BufRawSem := by
  let invPoly := neonInvNttMontgomery16 dotPoly
  let outPoly := (polyAdd16 (neonPolyInvNttFromMontInv16 dotPoly) e1Poly).map neonBarrettReduce16
  let uPtr := ab 0 + BitVec.ofNat 64 (30576 + 512 * row)
  let e1Ptr := ab 0 + BitVec.ofNat 64 (28496 + 512 * row)
  let Inv : Nat → List Val → RegEnv → BufMem → Prop := fun rem vs rs m =>
    rem ≤ 16 ∧ rem > 0 ∧
    let c := 16 - rem
    rs = [] ∧
    vs = [ .int .w64 20159#64, .int .w64 (BitVec.ofNat 64 (16 - c)),
           .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
           .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
           .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row + 32 * c)),
           .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
           .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
           .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
           .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
           .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
           .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16),
           .v128 (dup8x16 20159#16), .v128 (dup8x16 62207#16),
           .int .w64 (BitVec.ofNat 64 (row + 1)),
           .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
           .int .w64 (ab 0 + 26448#64),
           .int .w64 (BitVec.ofNat 64 (16 + 512 * row + 32 * c)),
           .int .w64 62209#64, .int .w64 3329#64,
           .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64) ] ∧
    ∃ uBs, m = [.init uPtr .full uBs, .init e1Ptr .full (poly16ToBytes e1Poly)] ∧
      uBs.length = 512 ∧
      (∀ (k : Nat) (hk : k < 32), k < 2 * c →
        (uBs.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 outPoly ⟨k, hk⟩))) ∧
      (∀ (k : Nat) (hk : k < 32), 2 * c ≤ k →
        (uBs.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 invPoly ⟨k, hk⟩)))
  refine BufReaches.loop_nat 325 Inv Stop (fun rem vs rs m ih hInv => by
    rcases hInv with ⟨hRemLe, hRemPos, rfl, rfl, uBs, rfl, hUL, hUDone, hUTodo⟩
    set c := 16 - rem
    have hc : c < 16 := by omega
    have hBlk325 : mlkemV5KyberDec_l1.blocks[325]? = some ((mlkemV5KyberDec_l1.blocks[325]?).getD default) := rfl
    let ops325 := ((mlkemV5KyberDec_l1.blocks[325]?).getD default).ops
    have hOps325 : (promoteBlock Mem2RegPlan.empty 325 ((mlkemV5KyberDec_l1.blocks[325]?).getD default)).ops =
        (ops325.take 5).map .orig ++
        (.orig (.load .w128 0) ::
         (((ops325.drop 6).take 2).map .orig ++
          (.orig (.load .w128 0) ::
           (((ops325.drop 9).take 23).map .orig ++
            (.orig (.load .w128 0) ::
             .orig (.pure (.const .w64 16#64) []) ::
             .orig (.pure (.bin .add .w64) [2, 0]) ::
             .orig (.load .w128 0) ::
             (((ops325.drop 36).take 14).map .orig ++
              [.orig (.store .w128 0 3),
               .orig (.pure (.const .w64 16#64) []),
               .orig (.pure (.bin .add .w64) [1, 0]),
               .orig (.store .w128 0 4),
               .orig (.pure .boolNot [38])])))))) := rfl
    have hTerm325 : ((mlkemV5KyberDec_l1.blocks[325]?).getD default).term =
        .condBr 0
          325 [79, 42, 77, 76, 15, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 35, 56, 55, 54, 53]
          326 [79, 77, 76, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 61, 60, 59, 58, 56, 55, 54, 53] := rfl
    refine BufReaches.step_blk_eq hBlk325 hOps325 ?_
    have hAdd0 : ab 0 + 30576#64 + BitVec.ofNat 64 (16 + 512 * row + 32 * c) =
        ab 0 + BitVec.ofNat 64 (30592 + 512 * row + 32 * c) := by
      rw [show 30592 + 512 * row + 32 * c = 30576 + (16 + 512 * row + 32 * c) by omega]
      exact bv64_add_ofNat_assoc (ab 0) 30576 _
    have hSubU : ab 0 + BitVec.ofNat 64 (30592 + 512 * row + 32 * c) + 18446744073709551600#64 =
        uPtr + BitVec.ofNat 64 (32 * c) := by
      have h1 := bv64_add_sub16 (ab 0) (30592 + 512 * row) (32 * c) (by omega)
      rw [show 30592 + 512 * row - 16 = 30576 + 512 * row by omega] at h1
      exact h1
    have hUPlus16 : uPtr + BitVec.ofNat 64 (32 * c) + 16#64 = uPtr + BitVec.ofNat 64 (32 * c + 16) :=
      bv64_add_ofNat_assoc uPtr (32 * c) 16
    have hE1Plus16 : e1Ptr + BitVec.ofNat 64 (32 * c) + 16#64 = e1Ptr + BitVec.ofNat 64 (32 * c + 16) :=
      bv64_add_ofNat_assoc e1Ptr (32 * c) 16
    let uLo := PolyVec128 invPoly ⟨2 * c, by omega⟩
    let uHi := PolyVec128 invPoly ⟨2 * c + 1, by omega⟩
    let eLo := PolyVec128 e1Poly ⟨2 * c, by omega⟩
    let eHi := PolyVec128 e1Poly ⟨2 * c + 1, by omega⟩
    have hRULo : BufCell.read (.init uPtr .full uBs) (uPtr + BitVec.ofNat 64 (32 * c)) .w128 = some (.v128 uLo) :=
      bufCell_read_w128_off (by omega) (by omega)
        (by rw [show 32 * c = 16 * (2 * c) by omega]; exact hUTodo (2 * c) (by omega) (by omega))
    have hRUHi : BufCell.read (.init uPtr .full uBs) (uPtr + BitVec.ofNat 64 (32 * c + 16)) .w128 = some (.v128 uHi) :=
      bufCell_read_w128_off (by omega) (by omega)
        (by rw [show 32 * c + 16 = 16 * (2 * c + 1) by omega]; exact hUTodo (2 * c + 1) (by omega) (by omega))
    have hRELo : BufCell.read (.init e1Ptr .full (poly16ToBytes e1Poly)) (e1Ptr + BitVec.ofNat 64 (32 * c)) .w128 =
        some (.v128 eLo) :=
      bufCell_read_w128_off (by rw [poly16ToBytes_length]; omega) (by rw [poly16ToBytes_length]; omega)
        (by rw [show 32 * c = 16 * (2 * c) by omega]; exact chunk16_of_poly16ToBytes e1Poly (by omega))
    have hREHi : BufCell.read (.init e1Ptr .full (poly16ToBytes e1Poly)) (e1Ptr + BitVec.ofNat 64 (32 * c + 16)) .w128 =
        some (.v128 eHi) :=
      bufCell_read_w128_off (by rw [poly16ToBytes_length]; omega) (by rw [poly16ToBytes_length]; omega)
        (by rw [show 32 * c + 16 = 16 * (2 * c + 1) by omega]; exact chunk16_of_poly16ToBytes e1Poly (by omega))
    -- Ops 0..4 (5 pure/SIMD ops)
    rw [← list_map_symVal_eval (fun _ => 0#64) ([ .int .w64 20159#64, .int .w64 (BitVec.ofNat 64 (16 - c)),
      .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
      .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
      .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row + 32 * c)),
      .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
      .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
      .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
      .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
      .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
      .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16),
      .v128 (dup8x16 20159#16), .v128 (dup8x16 62207#16),
      .int .w64 (BitVec.ofNat 64 (row + 1)),
      .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
      .int .w64 (ab 0 + 26448#64),
      .int .w64 (BitVec.ofNat 64 (16 + 512 * row + 32 * c)),
      .int .w64 62209#64, .int .w64 3329#64,
      .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64) ].reverse)]
    refine bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) _ (rfl : stepMlKemOpsFast _ _ _ _ [] = some (_, [])) ?_
    -- Op 5: load uLo
    refine buf_step_load_cell (idx := 0) (hGet := rfl) (hRead := hRULo)
      (by dsimp only [List.reverse, List.reverseAux, List.map, envGet]
          simp only [List.getD_cons_zero, List.getD_cons_succ, SymVal.eval, evalCorePureOp, evalBinOp,
            argAt, Val.asInt, ↓reduceDIte, hAdd0, hSubU]) ?_
    -- Ops 6..7
    rw [show (.v128 uLo :: _) = ((.val (.v128 uLo) :: _).map (SymVal.eval (fun _ => 0#64))) from rfl]
    refine bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) _ (rfl : stepMlKemOpsFast _ _ _ _ [] = some (_, [])) ?_
    -- Op 8: load uHi
    refine buf_step_load_cell (idx := 0) (hGet := rfl) (hRead := hRUHi)
      (by dsimp only [List.reverse, List.reverseAux, List.map, envGet]
          simp only [List.getD_cons_zero, List.getD_cons_succ, SymVal.eval, evalCorePureOp, evalBinOp,
            argAt, Val.asInt, ↓reduceDIte, hAdd0, hSubU, hUPlus16]) ?_
    -- Ops 9..31 (23 pure/SIMD ops)
    rcases b325_mid_step_eq ab zetasPtr x29Val row c hc uLo uHi with
      ⟨senv1, hStepMid, hS1_0, hS1_2, hS1_3, hS1_14, hS1_18, hS1_21, hS1Drop⟩
    refine Eq.ndrec (motive := fun e => BufFuncMReaches _
      (evalPromotedOps symAddr ab tls _ e [] _) _ _)
      (bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
        (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) _ hStepMid ?_) ?_
    swap
    · dsimp only [List.reverse, List.reverseAux, List.map]
      simp only [SymVal.eval, evalCorePureOp, evalBinOp,
        argAt, Val.asInt, List.getD_cons_zero, List.getD_cons_succ, ↓reduceDIte,
        hAdd0, hSubU, hUPlus16]
      rfl
    -- Op 32: load eLo
    refine buf_step_load_cell (idx := 1) (hGet := rfl) (hRead := hRELo)
      (by rw [envGet_map_symVal]; exact hS1_0) ?_
    -- Ops 33..34
    refine buf_step_pure_val (v := .int .w64 16#64) rfl ?_
    refine buf_step_pure_val (v := .int .w64 (e1Ptr + BitVec.ofNat 64 (32 * c + 16)))
      (by dsimp only [evalCorePureOp, evalBinOp, argAt, envGetList, List.map,
            List.getD_cons_zero, List.getD_cons_succ]
          change Val.int .w64 ((match envGet (List.map (SymVal.eval fun _ => 0#64) senv1) 0 with
            | Val.int w' v => if h : w' = W.w64 then h ▸ v else 0#64
            | Val.v128 v => BitVec.truncate 64 v | _ => 0#64) + 16#64) = _
          rw [envGet_map_symVal, hS1_0]
          simp only [↓reduceDIte]
          dsimp only [e1Ptr]; rw [bv64_add_ofNat_assoc]) ?_
    -- Op 35: load eHi
    refine buf_step_load_cell (idx := 1) (hGet := rfl) (hRead := hREHi) rfl ?_
    -- Expose 23 heads of senv1 so b325_post_step_eq applies!
    have hS1Len : 23 ≤ senv1.length := by
      have := congrArg List.length hS1Drop; simp at this; omega
    rcases list_eq_23_cons senv1 hS1Len with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
      v16, v17, v18, v19, v20, v21, v22, hS1Eq⟩
    rw [hS1Eq, hS1Drop] at hS1_0 hS1_2 hS1_3 hS1_14 hS1_18 hS1_21 ⊢
    dsimp only [symEnvGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hS1_0 hS1_2 hS1_3 hS1_14 hS1_18 hS1_21
    -- Ops 36..49 (14 pure/SIMD ops)
    let mLo := simdMontMul8h uLo (dup8x16 1441#16)
    let mHi := simdMontMul8h uHi (dup8x16 1441#16)
    rcases b325_post_step_eq ab zetasPtr x29Val row c mLo mHi eLo eHi
        v0 v1 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22
        (.val (.v128 uHi))
        (.val (.int .w64 (uPtr + BitVec.ofNat 64 (32 * c + 16))))
        (.val (.int .w64 16#64))
        (.val (.v128 uLo))
        (.val (.int .w64 (uPtr + BitVec.ofNat 64 (32 * c))))
        (.val (.int .w64 18446744073709551600#64))
        (.val (.v128 (dup8x16 1441#16)))
        (.val (.v128 (dup8x16 55457#16)))
        hS1_21 hS1_18 hS1_14 with
      ⟨senv2, hStepPost, hP0, hP2, hP3, hP36, hArgsLoop, hArgsExit⟩
    refine Eq.ndrec (motive := fun e => BufFuncMReaches _
      (evalPromotedOps symAddr ab tls _ e [] _) _ _)
      (bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
        (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) _ hStepPost ?_) ?_
    swap
    · dsimp only [List.map]
      rw [hS1_2, hS1_3]
      rfl
    have hOutLo : simdBarrett8h (simdAdd8h eLo mLo) = PolyVec128 outPoly ⟨2 * c, by omega⟩ :=
      LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase.postInvNtt_vec_eq hDotSz ⟨2 * c, by omega⟩
    have hOutHi : simdBarrett8h (simdAdd8h eHi mHi) = PolyVec128 outPoly ⟨2 * c + 1, by omega⟩ :=
      LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase.postInvNtt_vec_eq hDotSz ⟨2 * c + 1, by omega⟩
    -- Op 50: store outLo at uPtr + 32*c
    let uBs1 := updateBytes uBs (32 * c) (Val.encodeLE .w128 (.v128 (PolyVec128 outPoly ⟨2 * c, by omega⟩)))
    have hU1L : uBs1.length = 512 := by
      simp [uBs1, updateBytes, Val.encodeLE_length, MemW.bytes]; omega
    have hW0 : BufCell.write (.init uPtr .full uBs) (uPtr + BitVec.ofNat 64 (32 * c)) .w128
        (.v128 (PolyVec128 outPoly ⟨2 * c, by omega⟩)) = some [.init uPtr .full uBs1] :=
      bufCell_write_w128_off (PolyVec128 outPoly ⟨2 * c, by omega⟩) (by omega) (by omega)
    refine buf_step_store_cell (idx := 0) (hGet := rfl) (hWrite := hW0)
      (by rw [envGet_map_symVal]; exact hP0)
      (by rw [envGet_map_symVal, hP3, hOutLo]) ?_
    -- Ops 51..52
    refine buf_step_pure_val (v := .int .w64 16#64) rfl ?_
    refine buf_step_pure_val (v := .int .w64 (uPtr + BitVec.ofNat 64 (32 * c + 16)))
      (by dsimp only [evalCorePureOp, evalBinOp, argAt, envGetList, List.map,
            List.getD_cons_zero, List.getD_cons_succ]
          change Val.int .w64 ((match envGet (List.map (SymVal.eval fun _ => 0#64) senv2) 0 with
            | Val.int w' v => if h : w' = W.w64 then h ▸ v else 0#64
            | Val.v128 v => BitVec.truncate 64 v | _ => 0#64) + 16#64) = _
          rw [envGet_map_symVal, hP0]
          simp only [↓reduceDIte]
          dsimp only [uPtr]; rw [bv64_add_ofNat_assoc]) ?_
    -- Op 53: store outHi at uPtr + 32*c + 16
    let uBs2 := updateBytes uBs1 (32 * c + 16) (Val.encodeLE .w128 (.v128 (PolyVec128 outPoly ⟨2 * c + 1, by omega⟩)))
    have hU2L : uBs2.length = 512 := by
      simp [uBs2, updateBytes, Val.encodeLE_length, MemW.bytes]; omega
    have hW1 : BufCell.write (.init uPtr .full uBs1) (uPtr + BitVec.ofNat 64 (32 * c + 16)) .w128
        (.v128 (PolyVec128 outPoly ⟨2 * c + 1, by omega⟩)) = some [.init uPtr .full uBs2] :=
      bufCell_write_w128_off (PolyVec128 outPoly ⟨2 * c + 1, by omega⟩) (by omega) (by omega)
    refine buf_step_store_cell (idx := 0) (hGet := rfl) (hWrite := hW1)
      rfl
      (by change envGet (List.map (SymVal.eval fun _ => 0#64) senv2) 2 = _
          rw [envGet_map_symVal, hP2, hOutHi]) ?_
    -- Op 54: boolNot [38]
    refine buf_step_pure_val (v := .bool (!(decide (c + 1 = 16))))
      (by dsimp only [evalCorePureOp, argAt, envGetList, List.map, List.getD_cons_zero]
          rw [show envGet (.int .w64 (uPtr + BitVec.ofNat 64 (32 * c + 16)) :: .int .w64 16#64 ::
                List.map (SymVal.eval fun _ => 0#64) senv2) 38 =
              envGet (List.map (SymVal.eval fun _ => 0#64) senv2) 36 from rfl,
              envGet_map_symVal, hP36]; rfl) ?_
    -- Term: condBr 0
    simp only [evalPromotedOps, hTerm325, evalPromotedTerm, List.getD_cons_zero]
    have hU2Done : ∀ (k : Nat) (hk : k < 32), k < 2 * (c + 1) →
        (uBs2.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 outPoly ⟨k, hk⟩)) := by
      intro k hk hlt
      by_cases hHi : k = 2 * c + 1
      · subst hHi
        have hEq := updateBytes_chunk16_eq (bs := uBs1) (k := 2 * c + 1)
          (v := PolyVec128 outPoly ⟨2 * c + 1, hk⟩) (by omega)
        simpa [uBs2, show 16 * (2 * c + 1) = 32 * c + 16 by omega] using hEq
      · have hNe1 := updateBytes_chunk16_ne (bs := uBs1) (k := 2 * c + 1) (j := k)
          (v := PolyVec128 outPoly ⟨2 * c + 1, by omega⟩) (by omega) (by omega) (by omega)
        rw [show 16 * (2 * c + 1) = 32 * c + 16 by omega] at hNe1
        rw [show (uBs2.drop (16 * k)).take 16 = (uBs1.drop (16 * k)).take 16 from hNe1]
        by_cases hLo : k = 2 * c
        · subst hLo
          have hEq := updateBytes_chunk16_eq (bs := uBs) (k := 2 * c)
            (v := PolyVec128 outPoly ⟨2 * c, hk⟩) (by omega)
          simpa [uBs1, show 16 * (2 * c) = 32 * c by omega] using hEq
        · have hNe0 := updateBytes_chunk16_ne (bs := uBs) (k := 2 * c) (j := k)
            (v := PolyVec128 outPoly ⟨2 * c, by omega⟩) (by omega) (by omega) (by omega)
          rw [show 16 * (2 * c) = 32 * c by omega] at hNe0
          rw [show (uBs1.drop (16 * k)).take 16 = (uBs.drop (16 * k)).take 16 from hNe0]
          exact hUDone k hk (by omega)
    have hU2Todo : ∀ (k : Nat) (hk : k < 32), 2 * (c + 1) ≤ k →
        (uBs2.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 invPoly ⟨k, hk⟩)) := by
      intro k hk hge
      have hNe1 := updateBytes_chunk16_ne (bs := uBs1) (k := 2 * c + 1) (j := k)
        (v := PolyVec128 outPoly ⟨2 * c + 1, by omega⟩) (by omega) (by omega) (by omega)
      rw [show 16 * (2 * c + 1) = 32 * c + 16 by omega] at hNe1
      rw [show (uBs2.drop (16 * k)).take 16 = (uBs1.drop (16 * k)).take 16 from hNe1]
      have hNe0 := updateBytes_chunk16_ne (bs := uBs) (k := 2 * c) (j := k)
        (v := PolyVec128 outPoly ⟨2 * c, by omega⟩) (by omega) (by omega) (by omega)
      rw [show 16 * (2 * c) = 32 * c by omega] at hNe0
      rw [show (uBs1.drop (16 * k)).take 16 = (uBs.drop (16 * k)).take 16 from hNe0]
      exact hUTodo k hk (by omega)
    by_cases hLast : c + 1 = 16
    · simp only [hLast, decide_true, Bool.not_true, Val.asBool]
      refine BufFuncMReaches.ret ?_
      dsimp only []
      rw [show envGetList (.bool false ::
          .int .w64 (uPtr + BitVec.ofNat 64 (32 * c + 16)) ::
          .int .w64 16#64 :: List.map (SymVal.eval fun _ => 0#64) senv2)
          [79, 77, 76, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 61, 60, 59, 58, 56, 55, 54, 53] =
          envGetList (List.map (SymVal.eval fun _ => 0#64) senv2)
          [76, 74, 73, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 58, 57, 56, 55, 53, 52, 51, 50] from rfl,
        envGetList_map_symVal, hArgsExit]
      have hFull : uBs2 = poly16ToBytes outPoly := eq_poly16ToBytes_of_chunk16 hU2L fun k hk => hU2Done k hk (by omega)
      simpa [BufMem.replaceAt, uBs2, hFull] using hCont
    · simp only [hLast, decide_false, Bool.not_false, Val.asBool]
      refine BufFuncMReaches.ret ?_
      dsimp only []
      rw [show envGetList (.bool true ::
          .int .w64 (uPtr + BitVec.ofNat 64 (32 * c + 16)) ::
          .int .w64 16#64 :: List.map (SymVal.eval fun _ => 0#64) senv2)
          [79, 42, 77, 76, 15, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 35, 56, 55, 54, 53] =
          envGetList (List.map (SymVal.eval fun _ => 0#64) senv2)
          [76, 39, 74, 73, 12, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 32, 53, 52, 51, 50] from rfl,
        envGetList_map_symVal, hArgsLoop]
      refine ih (rem - 1) (by omega) _ [] _ ⟨by omega, by omega, rfl, ?_, uBs2, rfl, hU2L, ?_, ?_⟩
      · rw [show 16 - (rem - 1) = c + 1 by omega]
      · intro k hk hlt; exact hU2Done k hk (by omega)
      · intro k hk hge; exact hU2Todo k hk (by omega))
    16 _ [] _ ⟨by omega, by omega, rfl, rfl, poly16ToBytes invPoly, rfl, poly16ToBytes_length invPoly,
      fun k _ hk => by omega, fun k hk _ => chunk16_of_poly16ToBytes invPoly hk⟩

private theorem b326_done_flag (row : Nat) (hRow : row < 4) :
    (BitVec.ofNat 64 (2048 * (row + 1)) - 8192#64 == 0#64) = decide (row = 3) := by
  rcases (show row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

private theorem b326_bufReaches {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop}
    (zetasPtr x29Val : BitVec 64) (row : Nat) (hRow : row < 4)
    (hContLoop : row < 3 →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        290
        [ .int .w64 20159#64,
          .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * (row + 1))),
          .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * (row + 1))),
          .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
          .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
          .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
          .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * (row + 1))),
          .v128 (dup8x16 1024#16),
          .v128 0x01000100050405040302030207060706#128,
          .v128 (dup8x16 62207#16),
          .int .w64 (BitVec.ofNat 64 (row + 1)),
          .int .w64 (BitVec.ofNat 64 (16 + 512 * (row + 1))),
          .int .w64 (ab 0 + 26448#64), .int .w64 62209#64, .int .w64 3329#64,
          .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64) ]
        []
        [.init (ab 0 + 160#64) .full cst16_off2140Atom.bytes]
        arm64BufRawSem)
    (hContExit : row = 3 →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        327
        [.int .w64 (ab 0 + 12480#64), .int .w64 x29Val]
        []
        [.init (ab 0 + 160#64) .full cst16_off2140Atom.bytes]
        arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      326
      [ .int .w64 20159#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
        .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
        .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
        .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
        .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
        .v128 (dup8x16 1024#16), .v128 (dup8x16 62207#16),
        .int .w64 (BitVec.ofNat 64 (row + 1)),
        .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
        .int .w64 (ab 0 + 26448#64), .int .w64 62209#64, .int .w64 3329#64,
        .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64) ]
      []
      [.init (ab 0 + 160#64) .full cst16_off2140Atom.bytes]
      arm64BufRawSem := by
  have hDone := b326_done_flag row hRow
  have hA2048 : ab 0 + BitVec.ofNat 64 (4288 + 2048 * row) + 2048#64 =
      ab 0 + BitVec.ofNat 64 (4288 + 2048 * (row + 1)) := by
    rw [show 4288 + 2048 * (row + 1) = (4288 + 2048 * row) + 2048 by omega]
    exact bv64_add_ofNat_assoc (ab 0) _ 2048
  have hU512 : ab 0 + BitVec.ofNat 64 (30592 + 512 * row) + 512#64 =
      ab 0 + BitVec.ofNat 64 (30592 + 512 * (row + 1)) := by
    rw [show 30592 + 512 * (row + 1) = (30592 + 512 * row) + 512 by omega]
    exact bv64_add_ofNat_assoc (ab 0) _ 512
  have hE1_512 : ab 0 + BitVec.ofNat 64 (28512 + 512 * row) + 512#64 =
      ab 0 + BitVec.ofNat 64 (28512 + 512 * (row + 1)) := by
    rw [show 28512 + 512 * (row + 1) = (28512 + 512 * row) + 512 by omega]
    exact bv64_add_ofNat_assoc (ab 0) _ 512
  have hX13_512 : BitVec.ofNat 64 (16 + 512 * row) + 512#64 =
      BitVec.ofNat 64 (16 + 512 * (row + 1)) := by
    rw [show 16 + 512 * (row + 1) = (16 + 512 * row) + 512 by omega]
    exact bv64_ofNat_add _ 512
  let ro2140Buf : SymBuf := {
    base := ab 0 + 160#64, len := 16, dq := .full, constBytes := none,
    chunk16 := some (fun _ => 0x01000100050405040302030207060706#128),
    cache16 := [], cache8 := []
  }
  have hMRo : SymBufsMatch [ro2140Buf] [.init (ab 0 + 160#64) .full cst16_off2140Atom.bytes] := by
    refine symBufsMatch_cons ?_ symBufsMatch_nil
    refine ⟨cst16_off2140Atom.bytes, rfl, by dsimp [ro2140Buf]; decide, by dsimp [ro2140Buf]; decide,
      (fun _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), ?_⟩
    intro f k hF _ hLt
    simp only [ro2140Buf, Option.some.injEq] at hF hLt; subst hF
    have hk0 : k = 0 := by omega
    subst hk0; decide
  have hStep : ∃ senv',
      stepFlatOps [(160, 16, 0)] (fun _ => none) (fun _ => none)
        ((mlkemV5KyberDec_l1.blocks[326]?).getD default).ops
        ([ .val (.int .w64 20159#64),
           .val (.int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row))),
           .val (.int .w64 (BitVec.ofNat 64 (2048 * (row + 1)))),
           .val (.int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row))),
           .val (.int .w64 (ab 0 + 12480#64)), .val (.int .w64 (ab 0 + 30576#64)),
           .val (.int .w64 31498#64), .val (.int .w64 x29Val), .val (.v128 0#128),
           .val (.int .w64 64778#64), .val (.int .w64 1441#64), .val (.int .w64 55457#64),
           .val (.int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row))),
           .val (.v128 (dup8x16 1024#16)), .val (.v128 (dup8x16 62207#16)),
           .val (.int .w64 (BitVec.ofNat 64 (row + 1))),
           .val (.int .w64 (BitVec.ofNat 64 (16 + 512 * row))),
           .val (.int .w64 (ab 0 + 26448#64)), .val (.int .w64 62209#64), .val (.int .w64 3329#64),
           .val (.int .w64 (ab 0 + 14560#64)), .val (.int .w64 (zetasPtr + 134#64)) ]).reverse
        [ro2140Buf] = some (senv', [ro2140Buf]) ∧
      (symEnvGet senv' 0).eval (symBases [ro2140Buf]) = .bool (!(decide (row = 3))) ∧
      (List.map (symEnvGet senv') [39, 14, 37, 5, 35, 34, 33, 32, 31, 30, 29, 28, 1, 26, 16, 25, 24, 3, 22, 21, 20, 19, 18]).map
        (SymVal.eval (symBases [ro2140Buf])) =
        [ .int .w64 20159#64,
          .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * (row + 1))),
          .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * (row + 1))),
          .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
          .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
          .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
          .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * (row + 1))),
          .v128 (dup8x16 1024#16),
          .v128 0x01000100050405040302030207060706#128,
          .v128 (dup8x16 62207#16),
          .int .w64 (BitVec.ofNat 64 (row + 1)),
          .int .w64 (BitVec.ofNat 64 (16 + 512 * (row + 1))),
          .int .w64 (ab 0 + 26448#64), .int .w64 62209#64, .int .w64 3329#64,
          .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64) ] ∧
      (List.map (symEnvGet senv') [35, 32]).map (SymVal.eval (symBases [ro2140Buf])) =
        [.int .w64 (ab 0 + 12480#64), .int .w64 x29Val] := by
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · simp only [symEnvGet, List.getD_cons_zero, List.getD_cons_succ, SymVal.eval,
        evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, Val.asBool, ↓reduceDIte, hDone]
    · dsimp only [List.reverse, List.reverseAux, List.map, symEnvGet]
      simp only [List.getD_cons_zero, List.getD_cons_succ, SymVal.eval,
        evalCorePureOp, evalBinOp, argAt, Val.asInt, ↓reduceDIte,
        hA2048, hU512, hE1_512, hX13_512]
    · dsimp only [List.reverse, List.reverseAux, List.map, symEnvGet]
      simp only [List.getD_cons_zero, List.getD_cons_succ, SymVal.eval]
  rcases hStep with ⟨senv', hSt, hCond, hLoopArgs, hExitArgs⟩
  refine bufReaches_condBr_of_stepFlatOps
    (slices := [(160, 16, 0)]) (bases := symBases [ro2140Buf])
    (symMap := fun _ => none) (allocaMap := fun _ => none)
    (b := 326) (blk := (mlkemV5KyberDec_l1.blocks[326]?).getD default)
    rfl rfl
    (by intro s l i hm; simp at hm; rcases hm with ⟨rfl, rfl, rfl⟩; rfl)
    (symBases_agree [ro2140Buf]) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    hSt hMRo hCond ?_ ?_
  · intro hT m' hM'
    rcases symBufsMatch_cons_elim hM' with ⟨cRo, mNil, rfl, hMcRo, hMNil⟩
    have hNil := symBufsMatch_nil_elim hMNil; subst hNil
    rcases hMcRo with ⟨bsRo, rfl, hLenRo, _, _, _, _, hChRo⟩
    have hBsRo : bsRo = cst16_off2140Atom.bytes := by
      have hCh := hChRo _ 0 rfl rfl (by dsimp [ro2140Buf]; omega)
      dsimp only [ro2140Buf] at hLenRo
      have hEq16 : bsRo = Val.encodeLE .w128 (.v128 0x01000100050405040302030207060706#128) := by
        simpa [List.drop_zero, List.take_of_length_le (Nat.le_of_eq hLenRo)] using hCh
      rw [hEq16]; decide
    subst hBsRo
    have hRowLt : row < 3 := by
      by_cases h3 : row = 3
      · subst h3; simp at hT
      · omega
    rw [hLoopArgs]
    exact hContLoop hRowLt
  · intro hF m' hM'
    rcases symBufsMatch_cons_elim hM' with ⟨cRo, mNil, rfl, hMcRo, hMNil⟩
    have hNil := symBufsMatch_nil_elim hMNil; subst hNil
    rcases hMcRo with ⟨bsRo, rfl, hLenRo, _, _, _, _, hChRo⟩
    have hBsRo : bsRo = cst16_off2140Atom.bytes := by
      have hCh := hChRo _ 0 rfl rfl (by dsimp [ro2140Buf]; omega)
      dsimp only [ro2140Buf] at hLenRo
      have hEq16 : bsRo = Val.encodeLE .w128 (.v128 0x01000100050405040302030207060706#128) := by
        simpa [List.drop_zero, List.take_of_length_le (Nat.le_of_eq hLenRo)] using hCh
      rw [hEq16]; decide
    subst hBsRo
    have hRow3 : row = 3 := by
      by_contra hNe
      simp [hNe] at hF
    rw [hExitArgs]
    exact hContExit hRow3

/-! ### Section 4D: Part A Lift & 4-Row Assembly (`b288..b326` → `b327`) -/

private theorem kdec_wp_of_buf {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp} {F : SepProp}
    {b0 b1 : BlockId} {vs0 vs1 : List Val} {m0 m1 : BufMem}
    (hReach : BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty)
      envCtx.symAddr ab cfg.tlsBase
      (fun o m' => o = .jump b1 vs1 [] ∧ m' = m1)
      b0 vs0 [] m0 arm64BufRawSem)
    (hNext : interpBufMem arm64V4Arch.logic m1 ∗ F ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit
        mlkemV5KyberDec_l1 kyberDecPlan post tailPost b1 vs1 []) :
    interpBufMem arm64V4Arch.logic m0 ∗ F ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit
        mlkemV5KyberDec_l1 kyberDecPlan post tailPost b0 vs0 [] := by
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_kyberDec
    (bufReaches_keptAllocaPlan hReach) ?_ (fun _ _ _ h => by rcases h with ⟨hEq, _⟩; cases hEq)
  intro nb nvs nrs m' ⟨hOut, hm'⟩
  cases hOut; subst hm'
  exact hNext

private theorem b290_bufReaches {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop}
    (zetasPtr x29Val : BitVec 64) (row : Nat) (hRow : row < 4)
    (hCont : BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      291
      [ .int .w64 20159#64, .int .w64 0#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
        .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
        .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
        .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
        .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
        .v128 (dup8x16 1024#16), .v128 0x01000100050405040302030207060706#128,
        .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 (row + 1)),
        .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
        .int .w64 (ab 0 + 26448#64), .int .w64 62209#64,
        .int .w64 3329#64, .int .w64 (ab 0 + 14560#64),
        .int .w64 (zetasPtr + 134#64),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ]
      [] [] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      290
      [ .int .w64 20159#64, .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
        .int .w64 (BitVec.ofNat 64 (2048 * row)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
        .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
        .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
        .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
        .v128 (dup8x16 1024#16), .v128 0x01000100050405040302030207060706#128,
        .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 row),
        .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
        .int .w64 (ab 0 + 26448#64), .int .w64 62209#64,
        .int .w64 3329#64, .int .w64 (ab 0 + 14560#64),
        .int .w64 (zetasPtr + 134#64) ]
      [] [] arm64BufRawSem := by
  rcases b290_step_eq ab zetasPtr x29Val row hRow with ⟨senv1, hStep, hArgs⟩
  have hBlk290 : mlkemV5KyberDec_l1.blocks[290]? = some ((mlkemV5KyberDec_l1.blocks[290]?).getD default) := rfl
  have hTerm290 : ((mlkemV5KyberDec_l1.blocks[290]?).getD default).term =
      .br 291 [34, 6, 33, 4, 0, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 2, 17, 16, 15, 14, 13, 12, 9] := rfl
  have hOps290 : (promoteBlock Mem2RegPlan.empty 290 ((mlkemV5KyberDec_l1.blocks[290]?).getD default)).ops =
      ((mlkemV5KyberDec_l1.blocks[290]?).getD default).ops.map .orig ++ [] := by
    simp [promoteBlock, promoteOps_empty]
  refine BufReaches.step_blk_eq hBlk290 hOps290 ?_
  rw [← list_map_symVal_eval (fun _ => 0#64)
    ([ .int .w64 20159#64, .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
       .int .w64 (BitVec.ofNat 64 (2048 * row)),
       .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
       .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
       .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
       .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
       .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
       .v128 (dup8x16 1024#16), .v128 0x01000100050405040302030207060706#128,
       .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 row),
       .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
       .int .w64 (ab 0 + 26448#64), .int .w64 62209#64,
       .int .w64 3329#64, .int .w64 (ab 0 + 14560#64),
       .int .w64 (zetasPtr + 134#64) ].reverse)]
  refine bufFuncMReaches_of_stepPureOps (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    ((mlkemV5KyberDec_l1.blocks[290]?).getD default).ops hStep ?_
  simp only [evalPromotedOps, hTerm290, evalPromotedTerm, envGetList_map_symVal]
  rw [show (fun _ => (0#64 : BitVec 64)) = symBases [] from rfl, hArgs]
  exact BufFuncMReaches.ret hCont

private theorem b291_bufReaches {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop}
    (zetasPtr x29Val : BitVec 64) (row j : Nat)
    (accBytes0 : List (BitVec 8)) (hAccLen : accBytes0.length = 512)
    (hCont : ∀ accBytes1 : List (BitVec 8), accBytes1.length = 512 →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        292
        [ .int .w64 20159#64, .int .w64 (BitVec.ofNat 64 (512 * (j + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
          .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * j)),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
          .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
          .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
          .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
          .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
          .v128 (dup8x16 1024#16), .v128 0x01000100050405040302030207060706#128,
          .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 (row + 1)),
          .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
          .int .w64 (ab 0 + 26448#64), .int .w64 (zetasPtr + 134#64),
          .int .w64 62209#64, .int .w64 3329#64, .int .w64 (ab 0 + 14560#64),
          .int .w64 0#64, .int .w64 (ab 0 + BitVec.ofNat 64 (26448 + 512 * j)),
          .int .w64 (zetasPtr + 134#64),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ]
        [] [.init (ab 0 + 14560#64) .full accBytes1] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      291
      [ .int .w64 20159#64, .int .w64 (BitVec.ofNat 64 (512 * j)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
        .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * j)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
        .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
        .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
        .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
        .v128 (dup8x16 1024#16), .v128 0x01000100050405040302030207060706#128,
        .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 (row + 1)),
        .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
        .int .w64 (ab 0 + 26448#64), .int .w64 62209#64,
        .int .w64 3329#64, .int .w64 (ab 0 + 14560#64),
        .int .w64 (zetasPtr + 134#64),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ]
      [] [.init (ab 0 + 14560#64) .full accBytes0] arm64BufRawSem := by
  let accBuf0 : SymBuf := {
    base := ab 0 + 14560#64, len := 512, dq := .full, constBytes := none,
    chunk16 := none, cache16 := [], cache8 := []
  }
  have hM0 : SymBufsMatch [accBuf0] [.init (ab 0 + 14560#64) .full accBytes0] :=
    symBufsMatch_cons
      ⟨accBytes0, rfl, hAccLen, by dsimp [accBuf0]; decide, (fun _ h => nomatch h),
        (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
      symBufsMatch_nil
  rcases b291_step_eq ab zetasPtr x29Val row j with ⟨senv1, sb1, hSt, hArgs, hB, hL, hD⟩
  refine bufReaches_br_of_stepSliceOpsFast
    (slices := [(14560, 512, 0)]) (bases := symBases [accBuf0])
    (symMap := fun _ => none) (allocaMap := fun _ => none)
    (b := 291) (blk := (mlkemV5KyberDec_l1.blocks[291]?).getD default)
    rfl rfl
    (by intro s l i hm; simp at hm; rcases hm with ⟨rfl, rfl, rfl⟩; rfl)
    (symBases_agree [accBuf0]) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    hSt hM0 fun m' hM' => ?_
  rcases symBufsMatch_cons_elim hM' with ⟨c0, mNil, rfl, hMc0, hMNil⟩
  have hNil := symBufsMatch_nil_elim hMNil; subst hNil
  rcases hMc0 with ⟨accBytes1, rfl, hLen1, _, _, _, _, _⟩
  rw [hB, hD]
  rw [hL] at hLen1
  rw [hArgs]
  exact hCont accBytes1 hLen1

private theorem polyAdd16_size (a b : Poly16) : (polyAdd16 a b).size = 256 := by
  simp [polyAdd16]

private theorem neonPolyNttMul16_size (a b : Poly16) : (neonPolyNttMul16 a b).size = 256 := by
  simp [neonPolyNttMul16]

private theorem vec32Get_ofPoly (p : Poly16) (k : Nat) (hk : k < 32) :
    vec32Get (Vec32.ofPoly p) k = PolyVec128 p ⟨k, hk⟩ :=
  (show ∀ j : Fin 32, vec32Get (Vec32.ofPoly p) j.val = PolyVec128 p j from by
    intro j; fin_cases j <;> rfl) ⟨k, hk⟩

private theorem col_b291_to_b298_wp {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp} {F : SepProp}
    (zetasPtr x29Val : BitVec 64) (row j : Nat) (hj : j < 4)
    (aPoly rPoly uPoly : Poly16) (accBytes0 : List (BitVec 8))
    (hAccLen : accBytes0.length = 512)
    (hContLoop : j < 3 →
      (ptsTo zetasPtr .discarded zetaAtom.bytes ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * j)) .full (poly16ToBytes aPoly) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (26448 + 512 * j)) .full (poly16ToBytes rPoly) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) .full
         (poly16ToBytes (polyAdd16 uPoly (neonPolyNttMul16 aPoly rPoly))) ∗
       ptsTo (ab 0 + 14560#64) .full (poly16ToBytes (neonPolyNttMul16 aPoly rPoly)) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit
        mlkemV5KyberDec_l1 kyberDecPlan post tailPost 291
        [ .int .w64 20159#64, .int .w64 (BitVec.ofNat 64 (512 * (j + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
          .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * (j + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
          .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
          .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
          .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
          .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
          .v128 (dup8x16 1024#16), .v128 0x01000100050405040302030207060706#128,
          .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 (row + 1)),
          .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
          .int .w64 (ab 0 + 26448#64), .int .w64 62209#64, .int .w64 3329#64,
          .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ] [])
    (hContExit : j = 3 →
      (ptsTo zetasPtr .discarded zetaAtom.bytes ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * j)) .full (poly16ToBytes aPoly) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (26448 + 512 * j)) .full (poly16ToBytes rPoly) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) .full
         (poly16ToBytes (polyAdd16 uPoly (neonPolyNttMul16 aPoly rPoly))) ∗
       ptsTo (ab 0 + 14560#64) .full (poly16ToBytes (neonPolyNttMul16 aPoly rPoly)) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit
        mlkemV5KyberDec_l1 kyberDecPlan post tailPost 299
        [ .int .w64 20159#64, .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
          .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
          .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
          .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
          .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
          .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
          .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16), .v128 (dup8x16 62209#16),
          .v128 0x01000100050405040302030207060706#128,
          .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 (row + 1)),
          .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
          .int .w64 (ab 0 + 26448#64), .int .w64 62209#64, .int .w64 3329#64,
          .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64),
          .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ] []) :
    (ptsTo zetasPtr .discarded zetaAtom.bytes ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * j)) .full (poly16ToBytes aPoly) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (26448 + 512 * j)) .full (poly16ToBytes rPoly) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) .full (poly16ToBytes uPoly) ∗
     ptsTo (ab 0 + 14560#64) .full accBytes0 ∗ F) ⊢
    arm64WpPromotedBlock envCtx cfg ab onExit
      mlkemV5KyberDec_l1 kyberDecPlan post tailPost 291
      [ .int .w64 20159#64, .int .w64 (BitVec.ofNat 64 (512 * j)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
        .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
        .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * j)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
        .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
        .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
        .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
        .v128 (dup8x16 1024#16), .v128 0x01000100050405040302030207060706#128,
        .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 (row + 1)),
        .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
        .int .w64 (ab 0 + 26448#64), .int .w64 62209#64, .int .w64 3329#64,
        .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ] [] := by
  -- Step 1: b291 -> b292
  have hR291 : BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty)
      envCtx.symAddr ab cfg.tlsBase
      (fun o m' => ∃ acc1, acc1.length = 512 ∧
        o = .jump 292
          [ .int .w64 20159#64, .int .w64 (BitVec.ofNat 64 (512 * (j + 1))),
            .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
            .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
            .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * j)),
            .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
            .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
            .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
            .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
            .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
            .v128 (dup8x16 1024#16), .v128 0x01000100050405040302030207060706#128,
            .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 (row + 1)),
            .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
            .int .w64 (ab 0 + 26448#64), .int .w64 (zetasPtr + 134#64),
            .int .w64 62209#64, .int .w64 3329#64, .int .w64 (ab 0 + 14560#64),
            .int .w64 0#64, .int .w64 (ab 0 + BitVec.ofNat 64 (26448 + 512 * j)),
            .int .w64 (zetasPtr + 134#64),
            .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) ] [] ∧
        m' = [.init (ab 0 + 14560#64) .full acc1])
      291 _ [] [.init (ab 0 + 14560#64) .full accBytes0] arm64BufRawSem :=
    b291_bufReaches zetasPtr x29Val row j accBytes0 hAccLen fun acc1 hL1 =>
      BufReaches.done 292 _ _ _ ⟨acc1, hL1, rfl, rfl⟩
  refine Entails.trans (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
    (arm64WpPromotedBlock_of_bufReaches checkMem2Reg_kyberDec
      (bufReaches_keptAllocaPlan hR291) ?_
      (fun _ _ _ h => by rcases h with ⟨_, _, hEq, _⟩; cases hEq))
  intro nb nvs nrs m' ⟨acc1, hL1, hOut, hm'⟩
  cases hOut; subst hm'
  -- Step 2: b292..b296 -> b297
  refine Entails.trans (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
    (kdec_wp_of_buf
      (b292_to_b297_bufReaches (aPoly := aPoly) (rPoly := rPoly) hL1
        (BufReaches.done 297 _ _ _ ⟨rfl, rfl⟩)) ?_)
  -- Step 3: b297..b298 -> b291 or b299
  by_cases hj3 : j = 3
  · refine Entails.trans (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
      (kdec_wp_of_buf
        (b297_b298_bufReaches zetasPtr x29Val row j hj uPoly (neonPolyNttMul16 aPoly rPoly)
          (fun hLt => by omega) (fun _ => BufReaches.done 299 _ _ _ ⟨rfl, rfl⟩)) ?_)
    refine Entails.trans ?_ (hContExit hj3)
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm
  · refine Entails.trans (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
      (kdec_wp_of_buf
        (b297_b298_bufReaches zetasPtr x29Val row j hj uPoly (neonPolyNttMul16 aPoly rPoly)
          (fun _ => BufReaches.done 291 _ _ _ ⟨rfl, rfl⟩) (fun h3 => by omega)) ?_)
    refine Entails.trans ?_ (hContLoop (by omega))
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm

private def poly4Sep (base : BitVec 64) (ps : Fin 4 → Poly16) : SepProp :=
  ptsTo (base + 0#64) .full (poly16ToBytes (ps 0)) ∗
  ptsTo (base + 512#64) .full (poly16ToBytes (ps 1)) ∗
  ptsTo (base + 1024#64) .full (poly16ToBytes (ps 2)) ∗
  ptsTo (base + 1536#64) .full (poly16ToBytes (ps 3))

private theorem row_b290_to_b326_wp {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp} {F : SepProp}
    (zetasPtr x29Val : BitVec 64) (row : Nat) (hRow : row < 4)
    (hSym6 : envCtx.symAddr 6 = zetasPtr)
    (aRow r : Fin 4 → Poly16) (e1Row : Poly16)
    (accBs0 spBs0 : List (BitVec 8))
    (hAcc0 : accBs0.length = 512) (hSp0 : spBs0.length = 400)
    (hContLoop : row < 3 →
      ∀ accBs1 spBs1 : List (BitVec 8), accBs1.length = 512 → spBs1.length = 400 →
        (ptsTo zetasPtr .discarded zetaAtom.bytes ∗
         ptsTo (ab 0 + 144#64) .full cst16_off2150Atom.bytes ∗
         ptsTo (ab 0 + 160#64) .full cst16_off2140Atom.bytes ∗
         ptsTo (ab 0 + 2160#64) .full spBs1 ∗
         poly4Sep (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)) aRow ∗
         ptsTo (ab 0 + 14560#64) .full accBs1 ∗
         poly4Sep (ab 0 + 26448#64) r ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (28496 + 512 * row)) .full (poly16ToBytes e1Row) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) .full
           (poly16ToBytes (kyberDecUPoly (aRow 0) (aRow 1) (aRow 2) (aRow 3) (r 0) (r 1) (r 2) (r 3) e1Row)) ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit
          mlkemV5KyberDec_l1 kyberDecPlan post tailPost 290
          [ .int .w64 20159#64,
            .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * (row + 1))),
            .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
            .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * (row + 1))),
            .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
            .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
            .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
            .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * (row + 1))),
            .v128 (dup8x16 1024#16),
            .v128 0x01000100050405040302030207060706#128,
            .v128 (dup8x16 62207#16),
            .int .w64 (BitVec.ofNat 64 (row + 1)),
            .int .w64 (BitVec.ofNat 64 (16 + 512 * (row + 1))),
            .int .w64 (ab 0 + 26448#64), .int .w64 62209#64, .int .w64 3329#64,
            .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64) ] [])
    (hContExit : row = 3 →
      ∀ accBs1 spBs1 : List (BitVec 8), accBs1.length = 512 → spBs1.length = 400 →
        (ptsTo zetasPtr .discarded zetaAtom.bytes ∗
         ptsTo (ab 0 + 144#64) .full cst16_off2150Atom.bytes ∗
         ptsTo (ab 0 + 160#64) .full cst16_off2140Atom.bytes ∗
         ptsTo (ab 0 + 2160#64) .full spBs1 ∗
         poly4Sep (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)) aRow ∗
         ptsTo (ab 0 + 14560#64) .full accBs1 ∗
         poly4Sep (ab 0 + 26448#64) r ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (28496 + 512 * row)) .full (poly16ToBytes e1Row) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) .full
           (poly16ToBytes (kyberDecUPoly (aRow 0) (aRow 1) (aRow 2) (aRow 3) (r 0) (r 1) (r 2) (r 3) e1Row)) ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit
          mlkemV5KyberDec_l1 kyberDecPlan post tailPost 327
          [.int .w64 (ab 0 + 12480#64), .int .w64 x29Val] []) :
    (ptsTo zetasPtr .discarded zetaAtom.bytes ∗
     ptsTo (ab 0 + 144#64) .full cst16_off2150Atom.bytes ∗
     ptsTo (ab 0 + 160#64) .full cst16_off2140Atom.bytes ∗
     ptsTo (ab 0 + 2160#64) .full spBs0 ∗
     poly4Sep (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)) aRow ∗
     ptsTo (ab 0 + 14560#64) .full accBs0 ∗
     poly4Sep (ab 0 + 26448#64) r ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (28496 + 512 * row)) .full (poly16ToBytes e1Row) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) .full (poly16ToBytes (Array.replicate 256 0#16)) ∗ F) ⊢
    arm64WpPromotedBlock envCtx cfg ab onExit
      mlkemV5KyberDec_l1 kyberDecPlan post tailPost 290
      [ .int .w64 20159#64, .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
        .int .w64 (BitVec.ofNat 64 (2048 * row)),
        .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
        .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
        .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
        .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
        .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
        .v128 (dup8x16 1024#16), .v128 0x01000100050405040302030207060706#128,
        .v128 (dup8x16 62207#16), .int .w64 (BitVec.ofNat 64 row),
        .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
        .int .w64 (ab 0 + 26448#64), .int .w64 62209#64,
        .int .w64 3329#64, .int .w64 (ab 0 + 14560#64),
        .int .w64 (zetasPtr + 134#64) ] [] := by
  have hA0 : ab 0 + BitVec.ofNat 64 (4288 + 2048 * row) + 0#64 = ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * 0) := by
    simp [BitVec.add_zero]
  have hA1 : ab 0 + BitVec.ofNat 64 (4288 + 2048 * row) + 512#64 = ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * 1) :=
    bv64_add_ofNat_assoc (ab 0) _ 512
  have hA2 : ab 0 + BitVec.ofNat 64 (4288 + 2048 * row) + 1024#64 = ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * 2) :=
    bv64_add_ofNat_assoc (ab 0) _ 1024
  have hA3 : ab 0 + BitVec.ofNat 64 (4288 + 2048 * row) + 1536#64 = ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * 3) :=
    bv64_add_ofNat_assoc (ab 0) _ 1536
  have hR0 : ab 0 + 26448#64 + 0#64 = ab 0 + BitVec.ofNat 64 (26448 + 512 * 0) := by simp [BitVec.add_zero]
  have hR1 : ab 0 + 26448#64 + 512#64 = ab 0 + BitVec.ofNat 64 (26448 + 512 * 1) := bv64_add_ofNat_assoc (ab 0) 26448 512
  have hR2 : ab 0 + 26448#64 + 1024#64 = ab 0 + BitVec.ofNat 64 (26448 + 512 * 2) := bv64_add_ofNat_assoc (ab 0) 26448 1024
  have hR3 : ab 0 + 26448#64 + 1536#64 = ab 0 + BitVec.ofNat 64 (26448 + 512 * 3) := bv64_add_ofNat_assoc (ab 0) 26448 1536
  -- Step 1: b290 -> b291 (j = 0)
  rw [← emp_sepConj (ptsTo zetasPtr .discarded zetaAtom.bytes ∗
     ptsTo (ab 0 + 144#64) .full cst16_off2150Atom.bytes ∗
     ptsTo (ab 0 + 160#64) .full cst16_off2140Atom.bytes ∗
     ptsTo (ab 0 + 2160#64) .full spBs0 ∗
     poly4Sep (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)) aRow ∗
     ptsTo (ab 0 + 14560#64) .full accBs0 ∗
     poly4Sep (ab 0 + 26448#64) r ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (28496 + 512 * row)) .full (poly16ToBytes e1Row) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) .full (poly16ToBytes (Array.replicate 256 0#16)) ∗ F),
     ← interpBufMem_arm64_nil]
  refine kdec_wp_of_buf (b290_bufReaches zetasPtr x29Val row hRow (BufReaches.done 291 _ _ _ ⟨rfl, rfl⟩)) ?_
  rw [interpBufMem_arm64_nil, emp_sepConj]
  dsimp only [poly4Sep]
  rw [hA0, hA1, hA2, hA3, hR0, hR1, hR2, hR3]
  -- Step 2: 4 column iterations j = 0, 1, 2, 3
  let Frest : SepProp :=
    ptsTo (ab 0 + 144#64) .full cst16_off2150Atom.bytes ∗
    ptsTo (ab 0 + 160#64) .full cst16_off2140Atom.bytes ∗
    ptsTo (ab 0 + 2160#64) .full spBs0 ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (28496 + 512 * row)) .full (poly16ToBytes e1Row) ∗ F
  refine Entails.trans (by dsimp only [Frest]; sep_perm)
    (col_b291_to_b298_wp (F :=
      ptsTo (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * 1)) .full (poly16ToBytes (aRow 1)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * 2)) .full (poly16ToBytes (aRow 2)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * 3)) .full (poly16ToBytes (aRow 3)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (26448 + 512 * 1)) .full (poly16ToBytes (r 1)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (26448 + 512 * 2)) .full (poly16ToBytes (r 2)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (26448 + 512 * 3)) .full (poly16ToBytes (r 3)) ∗ Frest)
      zetasPtr x29Val row 0 (by omega) (aRow 0) (r 0) (Array.replicate 256 0#16) accBs0 hAcc0
      (fun _ => ?_) (fun h => by omega))
  rw [polyAdd16_zero_left (neonPolyNttMul16_size _ _)]
  refine Entails.trans (by sep_perm)
    (col_b291_to_b298_wp (F :=
      ptsTo (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * 0)) .full (poly16ToBytes (aRow 0)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * 2)) .full (poly16ToBytes (aRow 2)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * 3)) .full (poly16ToBytes (aRow 3)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (26448 + 512 * 0)) .full (poly16ToBytes (r 0)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (26448 + 512 * 2)) .full (poly16ToBytes (r 2)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (26448 + 512 * 3)) .full (poly16ToBytes (r 3)) ∗ Frest)
      zetasPtr x29Val row 1 (by omega) (aRow 1) (r 1)
      (neonPolyNttMul16 (aRow 0) (r 0)) (poly16ToBytes (neonPolyNttMul16 (aRow 0) (r 0))) (poly16ToBytes_length _)
      (fun _ => ?_) (fun h => by omega))
  refine Entails.trans (by sep_perm)
    (col_b291_to_b298_wp (F :=
      ptsTo (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * 0)) .full (poly16ToBytes (aRow 0)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * 1)) .full (poly16ToBytes (aRow 1)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * 3)) .full (poly16ToBytes (aRow 3)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (26448 + 512 * 0)) .full (poly16ToBytes (r 0)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (26448 + 512 * 1)) .full (poly16ToBytes (r 1)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (26448 + 512 * 3)) .full (poly16ToBytes (r 3)) ∗ Frest)
      zetasPtr x29Val row 2 (by omega) (aRow 2) (r 2)
      (polyAdd16 (neonPolyNttMul16 (aRow 0) (r 0)) (neonPolyNttMul16 (aRow 1) (r 1)))
      (poly16ToBytes (neonPolyNttMul16 (aRow 1) (r 1))) (poly16ToBytes_length _)
      (fun _ => ?_) (fun h => by omega))
  refine Entails.trans (by sep_perm)
    (col_b291_to_b298_wp (F :=
      ptsTo (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * 0)) .full (poly16ToBytes (aRow 0)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * 1)) .full (poly16ToBytes (aRow 1)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row + 512 * 2)) .full (poly16ToBytes (aRow 2)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (26448 + 512 * 0)) .full (poly16ToBytes (r 0)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (26448 + 512 * 1)) .full (poly16ToBytes (r 1)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (26448 + 512 * 2)) .full (poly16ToBytes (r 2)) ∗ Frest)
      zetasPtr x29Val row 3 (by omega) (aRow 3) (r 3)
      (polyAdd16 (polyAdd16 (neonPolyNttMul16 (aRow 0) (r 0)) (neonPolyNttMul16 (aRow 1) (r 1)))
        (neonPolyNttMul16 (aRow 2) (r 2)))
      (poly16ToBytes (neonPolyNttMul16 (aRow 2) (r 2))) (poly16ToBytes_length _)
      (fun h => by omega) (fun _ => ?_))
  dsimp only [Frest]
  -- Now at b299 with u[row] = kyberDecDot4Poly ...
  let dotPoly := kyberDecDot4Poly (aRow 0) (aRow 1) (aRow 2) (aRow 3) (r 0) (r 1) (r 2) (r 3)
  have hDotSz : dotPoly.size = 256 := polyAdd16_size _ _
  let p1 := (CryptoGames.MLKEM.neonInvNttStage16 2 127 true dotPoly).1
  have hP1Sz : p1.size = 256 :=
    LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase.neonInvNttStage16_size hDotSz (by omega) (by decide)
  let p2 := (CryptoGames.MLKEM.neonInvNttStage16 4 63 false p1).1
  -- Step 3a: b299..b300 -> b301
  refine Entails.trans (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
    (kdec_wp_of_buf
      (b299_to_b300_bufReaches zetasPtr x29Val row _ hSym6
        (b300_loop_bufReaches zetasPtr x29Val row dotPoly hDotSz
          (BufReaches.done 301 _ _ _ ⟨rfl, rfl⟩))) ?_)
  -- Step 3b: b301 -> b302
  refine Entails.trans (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
    (kdec_wp_of_buf
      (b301_to_b302_bufReaches zetasPtr x29Val row
        (BufReaches.done 302 _ _ _ ⟨rfl, rfl⟩)) ?_)
  -- Step 3c: b302 -> b303
  refine Entails.trans (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
    (kdec_wp_of_buf
      (b302_loop_bufReaches zetasPtr x29Val row p1 hP1Sz
        (BufReaches.done 303 _ _ _ ⟨rfl, rfl⟩)) ?_)
  -- Step 4: b303..b324 -> b325 (certified reflective InvNTT chain)
  have hR303 : BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty)
      envCtx.symAddr ab cfg.tlsBase
      (fun o m' => ∃ spBs1, spBs1.length = 400 ∧
        o = .jump 325
          [ .int .w64 20159#64, .int .w64 16#64,
            .int .w64 (ab 0 + BitVec.ofNat 64 (4288 + 2048 * row)),
            .int .w64 (BitVec.ofNat 64 (2048 * (row + 1))),
            .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
            .int .w64 (ab 0 + BitVec.ofNat 64 (30592 + 512 * row)),
            .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
            .int .w64 31498#64, .int .w64 x29Val, .v128 0#128,
            .int .w64 64778#64, .int .w64 1441#64, .int .w64 55457#64,
            .int .w64 (ab 0 + BitVec.ofNat 64 (28512 + 512 * row)),
            .v128 (dup8x16 1024#16), .v128 (dup8x16 3329#16),
            .v128 (dup8x16 20159#16), .v128 (dup8x16 62207#16),
            .int .w64 (BitVec.ofNat 64 (row + 1)),
            .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
            .int .w64 (ab 0 + 26448#64),
            .int .w64 (BitVec.ofNat 64 (16 + 512 * row)),
            .int .w64 62209#64, .int .w64 3329#64,
            .int .w64 (ab 0 + 14560#64), .int .w64 (zetasPtr + 134#64) ] [] ∧
        m' = [.init (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) .full
                (poly16ToBytes (neonInvNttMontgomery16 dotPoly)),
              .init (ab 0 + 2160#64) .full spBs1])
      303 _ [] [.init (ab 0 + BitVec.ofNat 64 (30576 + 512 * row)) .full (poly16ToBytes p2),
                .init (ab 0 + 2160#64) .full spBs0] arm64BufRawSem :=
    b303_to_b325_bufReaches (s0 := Vec32.ofPoly p2) rfl (poly16ToBytes_length p2) hSp0
      (fun k hk => by rw [vec32Get_ofPoly p2 k hk]; exact chunk16_of_poly16ToBytes p2 hk)
      fun uBs' spBs1 hUL' hSp1 hU' => by
        have hInvEq : invUnrolledVec32 (Vec32.ofPoly p2) = Vec32.ofPoly (neonInvNttMontgomery16 dotPoly) :=
          LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvUnrolledSpec.invUnrolledVec32_ofPoly_eq hDotSz
        have hUEq : uBs' = poly16ToBytes (neonInvNttMontgomery16 dotPoly) :=
          eq_poly16ToBytes_of_chunk16 hUL' fun k hk => by
            simpa [hInvEq, vec32Get_ofPoly _ k hk] using hU' k hk
        subst hUEq
        exact BufReaches.done 325 _ _ _ ⟨spBs1, hSp1, rfl, rfl⟩
  refine Entails.trans (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
    (arm64WpPromotedBlock_of_bufReaches checkMem2Reg_kyberDec
      (bufReaches_keptAllocaPlan hR303) ?_
      (fun _ _ _ h => by rcases h with ⟨_, _, hEq, _⟩; cases hEq))
  intro nb nvs nrs m' ⟨spBs1, hSp1, hOut, hm'⟩
  cases hOut; subst hm'
  -- Step 5: b325 loop -> b326
  refine Entails.trans (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
    (kdec_wp_of_buf
      (b325_loop_bufReaches zetasPtr x29Val row dotPoly e1Row hDotSz
        (BufReaches.done 326 _ _ _ ⟨rfl, rfl⟩)) ?_)
  -- Step 6: b326 -> b290 (row + 1) or b327
  by_cases hRow3 : row = 3
  · refine Entails.trans (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
      (kdec_wp_of_buf
        (b326_bufReaches zetasPtr x29Val row hRow (fun h => by omega)
          (fun _ => BufReaches.done 327 _ _ _ ⟨rfl, rfl⟩)) ?_)
    refine Entails.trans ?_ (hContExit hRow3 (poly16ToBytes (neonPolyNttMul16 (aRow 3) (r 3))) spBs1
      (poly16ToBytes_length _) hSp1)
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, poly4Sep]
    rw [hA0, hA1, hA2, hA3, hR0, hR1, hR2, hR3]
    sep_perm
  · refine Entails.trans (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
      (kdec_wp_of_buf
        (b326_bufReaches zetasPtr x29Val row hRow
          (fun _ => BufReaches.done 290 _ _ _ ⟨rfl, rfl⟩) (fun h => by omega)) ?_)
    refine Entails.trans ?_ (hContLoop (by omega) (poly16ToBytes (neonPolyNttMul16 (aRow 3) (r 3))) spBs1
      (poly16ToBytes_length _) hSp1)
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, poly4Sep]
    rw [hA0, hA1, hA2, hA3, hR0, hR1, hR2, hR3]
    sep_perm

private theorem ptsTo_replicate_zero2048_split (base : BitVec 64) :
    ptsTo base .full (List.replicate 2048 (0#8 : BitVec 8)) =
      (ptsTo (base + 0#64) .full (poly16ToBytes (Array.replicate 256 0#16)) ∗
       ptsTo (base + 512#64) .full (poly16ToBytes (Array.replicate 256 0#16)) ∗
       ptsTo (base + 1024#64) .full (poly16ToBytes (Array.replicate 256 0#16)) ∗
       ptsTo (base + 1536#64) .full (poly16ToBytes (Array.replicate 256 0#16))) := by
  have h1 := ptsTo_split_at (base := base) (dq := .full) (bs := List.replicate 2048 (0#8 : BitVec 8))
    (k := 512) (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega)
  have h2 := ptsTo_split_at (base := base + 512#64) (dq := .full) (bs := List.replicate 1536 (0#8 : BitVec 8))
    (k := 512) (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega)
  have h3 := ptsTo_split_at (base := base + 1024#64) (dq := .full) (bs := List.replicate 1024 (0#8 : BitVec 8))
    (k := 512) (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega)
  simp only [List.take_replicate, List.drop_replicate, show min 512 2048 = 512 by decide,
    show 2048 - 512 = 1536 by decide, show min 512 1536 = 512 by decide,
    show 1536 - 512 = 1024 by decide, show min 512 1024 = 512 by decide,
    show 1024 - 512 = 512 by decide] at h1 h2 h3
  rw [h1, h2, show base + 512#64 + 512#64 = base + 1024#64 by bv_solve, h3,
      show base + 1024#64 + 512#64 = base + 1536#64 by bv_solve,
      show base + 0#64 = base by bv_solve, replicate_zero512_eq_poly16ToBytes]

private theorem partA_b288_to_b327_wp {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp} {F : SepProp}
    (zetasPtr x29Val : BitVec 64)
    (hCalls : KyberDecReencUCallsOk envCtx)
    (hSym6 : envCtx.symAddr 6 = zetasPtr)
    (hSym8 : envCtx.symAddr 8 = zetasPtr + 134#64)
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (a : Fin 4 → Fin 4 → Poly16) (r e1 : Fin 4 → Poly16)
    (e2Bytes e2Dst0 e2Dst1 e2Dst2 spBs0 uBuf0 : List (BitVec 8))
    (hE2Len : e2Bytes.length = 512)
    (hD0Len : e2Dst0.length = 480) (hD1Len : e2Dst1.length = 16) (hD2Len : e2Dst2.length = 16)
    (hSp0Len : spBs0.length = 400) (hULen : uBuf0.length = 2048)
    (hCont : ∀ accBs1 spBs1 : List (BitVec 8), accBs1.length = 512 → spBs1.length = 400 →
      (ptsTo zetasPtr .discarded zetaAtom.bytes ∗
       ptsTo (ab 0 + 144#64) .full cst16_off2150Atom.bytes ∗
       ptsTo (ab 0 + 160#64) .full cst16_off2140Atom.bytes ∗
       ptsTo (ab 0 + 1600#64) .full (e2Bytes.take 480) ∗
       ptsTo (ab 0 + 2096#64) .full ((e2Bytes.drop 480).take 16) ∗
       ptsTo (ab 0 + 2128#64) .full ((e2Bytes.drop 496).take 16) ∗
       ptsTo (ab 0 + 2160#64) .full spBs1 ∗
       poly4Sep (ab 0 + 4288#64) (a 0) ∗
       poly4Sep (ab 0 + 6336#64) (a 1) ∗
       poly4Sep (ab 0 + 8384#64) (a 2) ∗
       poly4Sep (ab 0 + 10432#64) (a 3) ∗
       ptsTo (ab 0 + 14560#64) .full accBs1 ∗
       poly4Sep (ab 0 + 26448#64) r ∗
       poly4Sep (ab 0 + 28496#64) e1 ∗
       poly4Sep (ab 0 + 30576#64) (fun i =>
         kyberDecUPoly (a i 0) (a i 1) (a i 2) (a i 3) (r 0) (r 1) (r 2) (r 3) (e1 i)) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit
        mlkemV5KyberDec_l1 kyberDecPlan post tailPost 327
        [.int .w64 (ab 0 + 12480#64), .int .w64 x29Val] []) :
    (ptsTo zetasPtr .discarded zetaAtom.bytes ∗
     ptsTo (ab 0 + 144#64) .full cst16_off2150Atom.bytes ∗
     ptsTo (ab 0 + 160#64) .full cst16_off2140Atom.bytes ∗
     ptsTo (ab 0 + 1600#64) .full e2Dst0 ∗
     ptsTo (ab 0 + 2096#64) .full e2Dst1 ∗
     ptsTo (ab 0 + 2128#64) .full e2Dst2 ∗
     ptsTo (ab 0 + 2160#64) .full spBs0 ∗
     poly4Sep (ab 0 + 4288#64) (a 0) ∗
     poly4Sep (ab 0 + 6336#64) (a 1) ∗
     poly4Sep (ab 0 + 8384#64) (a 2) ∗
     poly4Sep (ab 0 + 10432#64) (a 3) ∗
     ptsTo (ab 0 + 14560#64) .full e2Bytes ∗
     poly4Sep (ab 0 + 26448#64) r ∗
     poly4Sep (ab 0 + 28496#64) e1 ∗
     ptsTo (ab 0 + 30576#64) .full uBuf0 ∗ F) ⊢
    arm64WpPromotedBlock envCtx cfg ab onExit
      mlkemV5KyberDec_l1 kyberDecPlan post tailPost 288 [.int .w64 x29Val] [] := by
  refine Entails.trans (by sep_perm)
    (b288_to_b290_wp (zetasPtr := zetasPtr) (x29Val := x29Val)
      hCalls hAb hSym8 hE2Len hD0Len hD1Len hD2Len hULen ?_)
  rw [ptsTo_replicate_zero2048_split]
  have hE1_0 : ab 0 + 28496#64 + 0#64 = ab 0 + BitVec.ofNat 64 (28496 + 512 * 0) := by simp [BitVec.add_zero]
  have hE1_1 : ab 0 + 28496#64 + 512#64 = ab 0 + BitVec.ofNat 64 (28496 + 512 * 1) := bv64_add_ofNat_assoc (ab 0) 28496 512
  have hE1_2 : ab 0 + 28496#64 + 1024#64 = ab 0 + BitVec.ofNat 64 (28496 + 512 * 2) := bv64_add_ofNat_assoc (ab 0) 28496 1024
  have hE1_3 : ab 0 + 28496#64 + 1536#64 = ab 0 + BitVec.ofNat 64 (28496 + 512 * 3) := bv64_add_ofNat_assoc (ab 0) 28496 1536
  have hU_0 : ab 0 + 30576#64 + 0#64 = ab 0 + BitVec.ofNat 64 (30576 + 512 * 0) := by simp [BitVec.add_zero]
  have hU_1 : ab 0 + 30576#64 + 512#64 = ab 0 + BitVec.ofNat 64 (30576 + 512 * 1) := bv64_add_ofNat_assoc (ab 0) 30576 512
  have hU_2 : ab 0 + 30576#64 + 1024#64 = ab 0 + BitVec.ofNat 64 (30576 + 512 * 2) := bv64_add_ofNat_assoc (ab 0) 30576 1024
  have hU_3 : ab 0 + 30576#64 + 1536#64 = ab 0 + BitVec.ofNat 64 (30576 + 512 * 3) := bv64_add_ofNat_assoc (ab 0) 30576 1536
  rw [hU_0, hU_1, hU_2, hU_3]
  rw [show poly4Sep (ab 0 + 28496#64) e1 =
      (ptsTo (ab 0 + BitVec.ofNat 64 (28496 + 512 * 0)) .full (poly16ToBytes (e1 0)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (28496 + 512 * 1)) .full (poly16ToBytes (e1 1)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (28496 + 512 * 2)) .full (poly16ToBytes (e1 2)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (28496 + 512 * 3)) .full (poly16ToBytes (e1 3))) by
    dsimp only [poly4Sep]; rw [hE1_0, hE1_1, hE1_2, hE1_3]]
  -- Row 0
  refine Entails.trans (by sep_perm)
    (row_b290_to_b326_wp zetasPtr x29Val 0 (by omega) hSym6 (a 0) r (e1 0) e2Bytes spBs0 hE2Len hSp0Len
      (fun _ acc1 sp1 hA1 hS1 => ?_) (fun h => by omega))
  -- Row 1
  refine Entails.trans (by sep_perm)
    (row_b290_to_b326_wp zetasPtr x29Val 1 (by omega) hSym6 (a 1) r (e1 1) acc1 sp1 hA1 hS1
      (fun _ acc2 sp2 hA2 hS2 => ?_) (fun h => by omega))
  -- Row 2
  refine Entails.trans (by sep_perm)
    (row_b290_to_b326_wp zetasPtr x29Val 2 (by omega) hSym6 (a 2) r (e1 2) acc2 sp2 hA2 hS2
      (fun _ acc3 sp3 hA3 hS3 => ?_) (fun h => by omega))
  -- Row 3
  refine Entails.trans (by sep_perm)
    (row_b290_to_b326_wp zetasPtr x29Val 3 (by omega) hSym6 (a 3) r (e1 3) acc3 sp3 hA3 hS3
      (fun h => by omega) (fun _ acc4 sp4 hA4 hS4 => ?_))
  refine Entails.trans ?_ (hCont acc4 sp4 hA4 hS4)
  rw [show poly4Sep (ab 0 + 28496#64) e1 =
      (ptsTo (ab 0 + BitVec.ofNat 64 (28496 + 512 * 0)) .full (poly16ToBytes (e1 0)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (28496 + 512 * 1)) .full (poly16ToBytes (e1 1)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (28496 + 512 * 2)) .full (poly16ToBytes (e1 2)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (28496 + 512 * 3)) .full (poly16ToBytes (e1 3))) by
    dsimp only [poly4Sep]; rw [hE1_0, hE1_1, hE1_2, hE1_3]]
  rw [show poly4Sep (ab 0 + 30576#64) (fun i =>
        kyberDecUPoly (a i 0) (a i 1) (a i 2) (a i 3) (r 0) (r 1) (r 2) (r 3) (e1 i)) =
      (ptsTo (ab 0 + BitVec.ofNat 64 (30576 + 512 * 0)) .full
         (poly16ToBytes (kyberDecUPoly (a 0 0) (a 0 1) (a 0 2) (a 0 3) (r 0) (r 1) (r 2) (r 3) (e1 0))) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (30576 + 512 * 1)) .full
         (poly16ToBytes (kyberDecUPoly (a 1 0) (a 1 1) (a 1 2) (a 1 3) (r 0) (r 1) (r 2) (r 3) (e1 1))) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (30576 + 512 * 2)) .full
         (poly16ToBytes (kyberDecUPoly (a 2 0) (a 2 1) (a 2 2) (a 2 3) (r 0) (r 1) (r 2) (r 3) (e1 2))) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (30576 + 512 * 3)) .full
         (poly16ToBytes (kyberDecUPoly (a 3 0) (a 3 1) (a 3 2) (a 3 3) (r 0) (r 1) (r 2) (r 3) (e1 3)))) by
    dsimp only [poly4Sep]; rw [hU_0, hU_1, hU_2, hU_3]]
  sep_perm

/-! ## 5. Part B: Compress11 & Serialize11 (`b327..b332` → `b333`) -/

private def ser11ConstsOk (v8 v9 v10 v11 v12 : BitVec 128) : Prop :=
  v8.truncate 64 = 0xffff000000000000#64 ∧
  v9.truncate 64 = 0x0000ffff0000ffff#64 ∧
  v10.truncate 64 = 0xfffffff9fffffff6#64 ∧
  v11.truncate 64 = 0xfffffffe00000000#64 ∧
  v12.truncate 64 = 0x0007040100060300#64

private def ser11StackConstsBytes : List (BitVec 8) :=
  Val.encodeLE .w128 (.v128 (dup4x32 10321340#32)) ++
  Val.encodeLE .w128 (.v128 (dup4x32 1664#32)) ++
  Val.encodeLE .w128 (.v128 (dup4x32 134215680#32)) ++
  Val.encodeLE .w128 (.v128 (dup8x16 3329#16))

private theorem ser11StackConstsBytes_length : ser11StackConstsBytes.length = 64 := by
  decide

private theorem arm64WpFuncM_of_stepFlatOps {α : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {F : SepProp} {bases : Nat → BitVec 64} {slices : List (Nat × Nat × Nat)}
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {ops : List Op} {rest : List PromotedOp} {senv senv' : List SymVal}
    {sbufs sbufs' : List SymBuf} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    {m : BufMem}
    (hSlices : ∀ s l i, (s, l, i) ∈ slices → bases i = ab 0 + BitVec.ofNat 64 s)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepFlatOps slices symMap allocaMap ops senv sbufs = some (senv', sbufs'))
    (hMatch : SymBufsMatch sbufs m)
    (hCont : ∀ m', SymBufsMatch sbufs' m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (senv'.map (SymVal.eval bases)) regs k)) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest)
          (senv.map (SymVal.eval bases)) regs k) := by
  rw [evalPromotedOps_append_bind]
  have hBuf : BufFuncMReaches m
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ [])
        (senv.map (SymVal.eval bases)) regs (fun e r => .ret (e, r)))
      (fun p m' => p = (senv'.map (SymVal.eval bases), regs) ∧ SymBufsMatch sbufs' m')
      arm64BufRawSem :=
    bufFuncMReaches_of_stepFlatOps hSlices hSym hAlloca ops hBases hStep hMatch fun m' hM' =>
      BufFuncMReaches.ret ⟨rfl, hM'⟩
  rw [List.append_nil] at hBuf
  unfold arm64WpFuncM
  rw [wpFuncM_bind arm64V4Arch envCtx cfg]
  refine wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o) hBuf ?_
  intro p m' ⟨hp, hM'⟩
  subst hp
  exact hCont m' hM'

private theorem arm64WpFuncM_preserveLow64_5 {α : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {a0 a1 a2 a3 a4 : List VarId} {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α} {P : SepProp}
    {v8 v9 v10 v11 v12 : BitVec 128}
    (hC : ser11ConstsOk v8 v9 v10 v11 v12)
    (h0 : envGetList env a0 = [.v128 v8])
    (h1 : ∀ x0, envGetList (.v128 x0 :: env) a1 = [.v128 v9])
    (h2 : ∀ x0 x1, envGetList (.v128 x1 :: .v128 x0 :: env) a2 = [.v128 v10])
    (h3 : ∀ x0 x1 x2, envGetList (.v128 x2 :: .v128 x1 :: .v128 x0 :: env) a3 = [.v128 v11])
    (h4 : ∀ x0 x1 x2 x3, envGetList (.v128 x3 :: .v128 x2 :: .v128 x1 :: .v128 x0 :: env) a4 = [.v128 v12])
    (hCont : ∀ v8' v9' v10' v11' v12' : BitVec 128, ser11ConstsOk v8' v9' v10' v11' v12' →
      P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest
          (.v128 v12' :: .v128 v11' :: .v128 v10' :: .v128 v9' :: .v128 v8' :: env) regs k)) :
    P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase
        (.orig (.isaRaw 280 a0) :: .orig (.isaRaw 280 a1) :: .orig (.isaRaw 280 a2) ::
         .orig (.isaRaw 280 a3) :: .orig (.isaRaw 280 a4) :: rest) env regs k) := by
  refine arm64WpFuncM_preserveLow64 h0 fun v8' h8 =>
    arm64WpFuncM_preserveLow64 (h1 v8') fun v9' h9 =>
    arm64WpFuncM_preserveLow64 (h2 v8' v9') fun v10' h10 =>
    arm64WpFuncM_preserveLow64 (h3 v8' v9' v10') fun v11' h11 =>
    arm64WpFuncM_preserveLow64 (h4 v8' v9' v10' v11') fun v12' h12 =>
    hCont v8' v9' v10' v11' v12' ⟨h8.trans hC.1, h9.trans hC.2.1, h10.trans hC.2.2.1,
      h11.trans hC.2.2.2.1, h12.trans hC.2.2.2.2⟩

private theorem b327_pre_step_eq (ab : AllocaId → BitVec 64) (x29Val : BitVec 64) :
    let sargs : List SymVal := [.val (.int .w64 (ab 0 + 12480#64)), .val (.int .w64 x29Val)]
    let opsPre := ((mlkemV5KyberDec_l1.blocks[327]?).getD default).ops.take 15
    ∃ senvPre,
      stepFlatOps [] (fun _ => none)
        (fun s => if s == 0 then some (.val (.int .w64 (ab 0))) else none)
        opsPre sargs.reverse [] = some (senvPre, []) ∧
      ([0, 7, 11].map (symEnvGet senvPre)).map (SymVal.eval (symBases [])) =
        [.int .w64 (ab 0 + 14576#64), .int .w64 (ab 0 + 30576#64), .int .w64 2048#64] ∧
      (symEnvGet senvPre 2).eval (symBases []) = .int .w64 (ab 0 + 30576#64) ∧
      (symEnvGet senvPre 4).eval (symBases []) = .int .w64 (ab 0 + 14576#64) ∧
      (symEnvGet senvPre 15).eval (symBases []) = .int .w64 x29Val ∧
      (symEnvGet senvPre 16).eval (symBases []) = .int .w64 (ab 0 + 12480#64) ∧
      senvPre.length = 17 := by
  intro sargs opsPre
  have h14576 : ab 0 + BitVec.ofInt 64 12288 + 2272#64 + 16#64 = ab 0 + 14576#64 := by bv_solve
  have h30576 : ab 0 + BitVec.ofInt 64 28672 + 1904#64 = ab 0 + 30576#64 := by bv_solve
  have h2048 : BitVec.zeroExtend W.w64.bits 2048#32 = 2048#64 := by decide
  refine ⟨_, rfl, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · dsimp only [sargs, opsPre, List.reverse, List.reverseAux, List.map, symEnvGet]
    simp only [List.getD_cons_zero, List.getD_cons_succ, SymVal.eval,
      evalCorePureOp, evalBinOp, argAt, Val.asInt, ↓reduceDIte, BitVec.zero_or, h14576, h30576, h2048]
  · dsimp only [sargs, opsPre, List.reverse, List.reverseAux, symEnvGet]
    simp only [List.getD_cons_zero, List.getD_cons_succ, SymVal.eval,
      evalCorePureOp, evalBinOp, argAt, Val.asInt, ↓reduceDIte, h30576]
  · dsimp only [sargs, opsPre, List.reverse, List.reverseAux, symEnvGet]
    simp only [List.getD_cons_zero, List.getD_cons_succ, SymVal.eval,
      evalCorePureOp, evalBinOp, argAt, Val.asInt, ↓reduceDIte, h14576]

private theorem b327_post_step_eq (ab : AllocaId → BitVec 64) (symAddr : SymId → BitVec 64)
    (x29Val : BitVec 64) (vRet v0 v1 v3 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 : Val) :
    let slices : List (Nat × Nat × Nat) := [(2496, 64, 0), (14568, 8, 1), (16624, 8, 2)]
    let sbufs0 : List SymBuf := [
      { base := ab 0 + 2496#64, len := 64, dq := .full, constBytes := none, chunk16 := none, cache16 := [], cache8 := [] },
      { base := ab 0 + 14568#64, len := 8, dq := .full, constBytes := none, chunk16 := none, cache16 := [], cache8 := [] },
      { base := ab 0 + 16624#64, len := 8, dq := .full, constBytes := none, chunk16 := none, cache16 := [], cache8 := [] },
      { base := symAddr 45, len := 8, dq := .discarded, constBytes := some cst8_off128Atom.bytes, chunk16 := none, cache16 := [], cache8 := [] },
      { base := symAddr 46, len := 8, dq := .discarded, constBytes := some cst8_off120Atom.bytes, chunk16 := none, cache16 := [], cache8 := [] },
      { base := symAddr 47, len := 8, dq := .discarded, constBytes := some cst8_off118Atom.bytes, chunk16 := none, cache16 := [], cache8 := [] }
    ]
    let symMap : SymId → Option SymVal := fun s =>
      if s == 45 then some (.ptr 3 0)
      else if s == 46 then some (.ptr 4 0)
      else if s == 47 then some (.ptr 5 0)
      else none
    let senv0 : List SymVal :=
      [ .val vRet, .val v0, .val v1, .val (.int .w64 (ab 0 + 30576#64)), .val v3,
        .val (.int .w64 (ab 0 + 14576#64)), .val v5, .val v6, .val v7, .val v8, .val v9,
        .val v10, .val v11, .val v12, .val v13, .val v14,
        .val (.int .w64 x29Val), .val (.int .w64 (ab 0 + 12480#64)) ]
    let opsPost := ((mlkemV5KyberDec_l1.blocks[327]?).getD default).ops.drop 16
    ∃ senv1 sb0 sb1 sb2 sb3 sb4 sb5,
      stepFlatOps slices symMap
        (fun s => if s == 0 then some (.val (.int .w64 (ab 0))) else none)
        opsPost senv0 sbufs0 = some (senv1, [sb0, sb1, sb2, sb3, sb4, sb5]) ∧
      sb0 = { base := ab 0 + 2496#64, len := 64, dq := .full, constBytes := none, chunk16 := none,
              cache16 := [(0, dup4x32 10321340#32), (16, dup4x32 1664#32),
                          (32, dup4x32 134215680#32), (48, dup8x16 3329#16)], cache8 := [] } ∧
      sb1.base = ab 0 + 14568#64 ∧ sb1.len = 8 ∧ sb1.dq = .full ∧
      sb2.base = ab 0 + 16624#64 ∧ sb2.len = 8 ∧ sb2.dq = .full ∧
      sb3 = { base := symAddr 45, len := 8, dq := .discarded, constBytes := some cst8_off128Atom.bytes, chunk16 := none, cache16 := [], cache8 := [] } ∧
      sb4 = { base := symAddr 46, len := 8, dq := .discarded, constBytes := some cst8_off120Atom.bytes, chunk16 := none, cache16 := [], cache8 := [] } ∧
      sb5 = { base := symAddr 47, len := 8, dq := .discarded, constBytes := some cst8_off118Atom.bytes, chunk16 := none, cache16 := [], cache8 := [] } ∧
      ([87, 73, 41, 27, 86, 75, 39, 29, 25, 65, 1, 12, 46, 61].map (symEnvGet senv1)).map
        (SymVal.eval (symBases sbufs0)) =
        [ .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64), .int .w64 0#64,
          .int .w64 (ab 0 + 34016#64), .int .w64 x29Val, .int .w64 (ab 0 + 14576#64),
          .int .w64 (ab 0 + 33136#64), .int .w64 352#64, .int .w64 (ab 0 + 24832#64),
          .v128 18446462598732840960#128,
          .v128 ((0xfffffff9fffffff6#64 : BitVec 64).zeroExtend 128),
          .v128 ((0xfffffffe00000000#64 : BitVec 64).zeroExtend 128),
          .v128 ((0x0007040100060300#64 : BitVec 64).zeroExtend 128),
          .v128 281470681808895#128 ] := by
  intro slices sbufs0 symMap senv0 opsPost
  have h34016 : ab 0 + BitVec.ofInt 64 32768 + 1248#64 = ab 0 + 34016#64 := by bv_solve
  have h33136 : ab 0 + BitVec.ofInt 64 32768 + 368#64 = ab 0 + 33136#64 := by bv_solve
  have h24832 : ab 0 + BitVec.ofInt 64 24576 + 256#64 = ab 0 + 24832#64 := by bv_solve
  have h352 : BitVec.zeroExtend W.w64.bits 352#32 = 352#64 := by decide
  have hR118 : BitVec.zeroExtend 128 (word64OfBytesLE (List.take MemW.w64.bytes (List.drop (0 + 0) cst8_off118Atom.bytes)) 0) =
      (0xfffffff9fffffff6#64 : BitVec 64).zeroExtend 128 := by decide
  have hR120 : BitVec.zeroExtend 128 (word64OfBytesLE (List.take MemW.w64.bytes (List.drop (0 + 0) cst8_off120Atom.bytes)) 0) =
      (0xfffffffe00000000#64 : BitVec 64).zeroExtend 128 := by decide
  have hR128 : BitVec.zeroExtend 128 (word64OfBytesLE (List.take MemW.w64.bytes (List.drop (0 + 0) cst8_off128Atom.bytes)) 0) =
      (0x0007040100060300#64 : BitVec 64).zeroExtend 128 := by decide
  refine ⟨_, _, _, _, _, _, _, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · simp only [evalCorePureOp, evalBinOp, argAt, Val.asInt, W.bits]
    rfl
  · dsimp only [senv0, List.map, symEnvGet, List.append]
    simp only [List.getD_cons_zero, List.getD_cons_succ, SymVal.eval,
      evalCorePureOp, evalBinOp, argAt, Val.asInt, ↓reduceDIte,
      h34016, h33136, h24832, h352, hR118, hR120, hR128, BitVec.zero_or]

private theorem ser11StackConsts_of_cache {bs : List (BitVec 8)} (hLen : bs.length = 64)
    (h0 : (bs.drop 0).take 16 = Val.encodeLE .w128 (.v128 (dup4x32 10321340#32)))
    (h1 : (bs.drop 16).take 16 = Val.encodeLE .w128 (.v128 (dup4x32 1664#32)))
    (h2 : (bs.drop 32).take 16 = Val.encodeLE .w128 (.v128 (dup4x32 134215680#32)))
    (h3 : (bs.drop 48).take 16 = Val.encodeLE .w128 (.v128 (dup8x16 3329#16))) :
    bs = ser11StackConstsBytes := by
  refine eq_of_chunk16 (n := 4) hLen ser11StackConstsBytes_length fun k hk => ?_
  have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl
  · rw [show 16 * 0 = 0 by decide, h0]; decide
  · rw [show 16 * 1 = 16 by decide, h1]; decide
  · rw [show 16 * 2 = 32 by decide, h2]; decide
  · rw [show 16 * 3 = 48 by decide, h3]; decide

private theorem constBytes8_matches (base : BitVec 64) (bs : List (BitVec 8)) (hL : bs.length = 8) :
    SymBuf.Matches
      ({ base := base, len := 8, dq := .discarded, constBytes := some bs,
         chunk16 := none, cache16 := [], cache8 := [] } : SymBuf)
      (.init base .discarded bs) :=
  ⟨bs, rfl, hL, by dsimp; omega, fun _ h => by cases h; rfl,
    fun _ _ h => by simp [lookupNat] at h,
    fun _ _ h => by simp [lookupNat] at h,
    fun _ _ h _ _ => by cases h⟩

private theorem b327_to_b328_wp {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp} {F : SepProp}
    (x29Val : BitVec 64)
    (hCalls : KyberDecReencUCallsOk envCtx)
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (uBytes c64Bs w14568 w14576 w16624 : List (BitVec 8))
    (hULen : uBytes.length = 2048) (hC64 : c64Bs.length = 64)
    (hW1 : w14568.length = 8) (hW2 : w14576.length = 2048) (hW3 : w16624.length = 8)
    (hCont : ∀ w14568' w16624' : List (BitVec 8), w14568'.length = 8 → w16624'.length = 8 →
      ∀ v8 v9 v10 v11 v12 : BitVec 128, ser11ConstsOk v8 v9 v10 v11 v12 →
        (ptsTo (ab 0 + 2496#64) .full ser11StackConstsBytes ∗
         ptsTo (ab 0 + 14568#64) .full w14568' ∗
         ptsTo (ab 0 + 14576#64) .full uBytes ∗
         ptsTo (ab 0 + 16624#64) .full w16624' ∗
         ptsTo (ab 0 + 30576#64) .full uBytes ∗
         ptsTo (envCtx.symAddr 45) .discarded cst8_off128Atom.bytes ∗
         ptsTo (envCtx.symAddr 46) .discarded cst8_off120Atom.bytes ∗
         ptsTo (envCtx.symAddr 47) .discarded cst8_off118Atom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit
          mlkemV5KyberDec_l1 kyberDecPlan post tailPost 328
          [ .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64), .int .w64 0#64,
            .int .w64 (ab 0 + 34016#64), .int .w64 x29Val, .int .w64 (ab 0 + 14576#64),
            .int .w64 (ab 0 + 33136#64), .int .w64 352#64, .int .w64 (ab 0 + 24832#64),
            .v128 v8, .v128 v10, .v128 v11, .v128 v12, .v128 v9 ] []) :
    (ptsTo (ab 0 + 2496#64) .full c64Bs ∗
     ptsTo (ab 0 + 14568#64) .full w14568 ∗
     ptsTo (ab 0 + 14576#64) .full w14576 ∗
     ptsTo (ab 0 + 16624#64) .full w16624 ∗
     ptsTo (ab 0 + 30576#64) .full uBytes ∗
     ptsTo (envCtx.symAddr 45) .discarded cst8_off128Atom.bytes ∗
     ptsTo (envCtx.symAddr 46) .discarded cst8_off120Atom.bytes ∗
     ptsTo (envCtx.symAddr 47) .discarded cst8_off118Atom.bytes ∗ F) ⊢
    arm64WpPromotedBlock envCtx cfg ab onExit
      mlkemV5KyberDec_l1 kyberDecPlan post tailPost 327
      [.int .w64 (ab 0 + 12480#64), .int .w64 x29Val] [] := by
  have hBlk327 : mlkemV5KyberDec_l1.blocks[327]? = some ((mlkemV5KyberDec_l1.blocks[327]?).getD default) := rfl
  have hOps327 : (promoteBlock kyberDecPlan 327 ((mlkemV5KyberDec_l1.blocks[327]?).getD default)).ops =
      (((mlkemV5KyberDec_l1.blocks[327]?).getD default).ops.take 15).map .orig ++
      (.orig (.call 2 1 [0, 7, 11]) ::
       ((((mlkemV5KyberDec_l1.blocks[327]?).getD default).ops.drop 16).map .orig ++ [])) := rfl
  have hTerm327 : ((mlkemV5KyberDec_l1.blocks[327]?).getD default).term =
      .br 328 [87, 73, 41, 27, 86, 75, 39, 29, 25, 65, 1, 12, 46, 61] := rfl
  refine Entails.trans ?_
    (wpPromotedBlock_step_blk_eq arm64V4Arch envCtx cfg ab (fun o _ => onExit o)
      (arm64WpSyscall_frame_l .erased cfg _) mlkemV5KyberDec_l1 kyberDecPlan checkMem2Reg_kyberDec
      post tailPost 327 hBlk327 hOps327 _ [])
  -- Step 1: ops 0..14
  rcases b327_pre_step_eq ab x29Val with ⟨senvPre, hStPre, hCallArgs, hE2, hE4, hE15, hE16, hPreLen⟩
  rw [show ([.int .w64 (ab 0 + 12480#64), .int .w64 x29Val] : List Val).reverse =
      ([.val (.int .w64 (ab 0 + 12480#64)), .val (.int .w64 x29Val)].reverse.map (SymVal.eval (symBases []))) from rfl]
  refine Entails.trans (by rw [interpBufMem_arm64_nil, emp_sepConj]; exact Entails.refl _)
    (arm64WpFuncM_of_stepFlatOps (slices := []) (bases := symBases [])
      (symMap := fun _ => none)
      (allocaMap := fun s => if s == 0 then some (.val (.int .w64 (ab 0))) else none)
      (fun _ _ _ h => nomatch h) (symBases_agree []) (fun _ _ h => nomatch h)
      (fun slot sv h => by cases slot with | zero => simp at h; subst h; rfl | succ _ => simp at h)
      hStPre symBufsMatch_nil fun mPre hMPre => ?_)
  have hmPre := symBufsMatch_nil_elim hMPre; subst hmPre
  rw [interpBufMem_arm64_nil, emp_sepConj]
  -- Step 2: op 15 call memcpy(14576, 30576, 2048)
  rw [evalPromotedOps_call, envGetList_map_symVal, hCallArgs]
  let envPre := senvPre.map (SymVal.eval (symBases []))
  have hNW1 : (ab 0 + 14576#64).toNat + 2048 ≤ 2 ^ 64 := ab_slice_noWrap hAb (by omega)
  have hNW2 : (ab 0 + 30576#64).toNat + 2048 ≤ 2 ^ 64 := ab_slice_noWrap hAb (by omega)
  refine arm64WpFuncM_call (memcpyFullV4Spec 1 .full w14576 uBytes)
    (F := ptsTo (ab 0 + 2496#64) .full c64Bs ∗
          ptsTo (ab 0 + 14568#64) .full w14568 ∗
          ptsTo (ab 0 + 16624#64) .full w16624 ∗
          ptsTo (envCtx.symAddr 45) .discarded cst8_off128Atom.bytes ∗
          ptsTo (envCtx.symAddr 46) .discarded cst8_off120Atom.bytes ∗
          ptsTo (envCtx.symAddr 47) .discarded cst8_off118Atom.bytes ∗ F)
    (hCalls.memcpy_ok w14576 uBytes) ?_ (fun rets => ?_)
  · simp only [memcpyFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64,
      show (2048#64 : BitVec 64).toNat = 2048 by decide]
    refine Entails.trans (by sep_perm)
      (sepConj_mono (pure_sepConj_intro_left ⟨hW2, hULen, hNW1, hNW2⟩ (Entails.refl _)) (Entails.refl _))
  · simp only [memcpyFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
    refine Entails.trans (by sep_perm :
      _ ⊢ (⌜rets = [.int .w64 (ab 0 + 14576#64)]⌝ ∗
        (ptsTo (ab 0 + 2496#64) .full c64Bs ∗
         ptsTo (ab 0 + 14568#64) .full w14568 ∗
         ptsTo (ab 0 + 14576#64) .full uBytes ∗
         ptsTo (ab 0 + 16624#64) .full w16624 ∗
         ptsTo (ab 0 + 30576#64) .full uBytes ∗
         ptsTo (envCtx.symAddr 45) .discarded cst8_off128Atom.bytes ∗
         ptsTo (envCtx.symAddr 46) .discarded cst8_off120Atom.bytes ∗
         ptsTo (envCtx.symAddr 47) .discarded cst8_off118Atom.bytes ∗ F)))
      (pure_sepConj_elim_left fun hRet => ?_)
    subst hRet
    -- Decompose 17-element envPre
    have hDecomp : ∃ v0 v1 v3 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 : Val,
        envPre = [v0, v1, .int .w64 (ab 0 + 30576#64), v3, .int .w64 (ab 0 + 14576#64),
          v5, v6, v7, v8, v9, v10, v11, v12, v13, v14,
          .int .w64 x29Val, .int .w64 (ab 0 + 12480#64)] := by
      rcases list_eq_17 senvPre hPreLen with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, hSeq⟩
      dsimp only [envPre]; rw [hSeq] at hE2 hE4 hE15 hE16 ⊢
      dsimp only [symEnvGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hE2 hE4 hE15 hE16
      exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _,
        by dsimp only [List.map]; rw [hE2, hE4, hE15, hE16]⟩
    rcases hDecomp with ⟨v0, v1, v3, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, hEnvEq⟩
    -- Step 3: ops 16..91 via b327_post_step_eq
    rcases b327_post_step_eq ab envCtx.symAddr x29Val (.int .w64 (ab 0 + 14576#64))
        v0 v1 v3 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 with
      ⟨senv1, sb0, sb1, sb2, sb3, sb4, sb5, hStPost, hSb0, hSb1B, hSb1L, hSb1D,
       hSb2B, hSb2L, hSb2D, hSb3, hSb4, hSb5, hArgsPost⟩
    let sbufsPost0 : List SymBuf := [
      { base := ab 0 + 2496#64, len := 64, dq := .full, constBytes := none, chunk16 := none, cache16 := [], cache8 := [] },
      { base := ab 0 + 14568#64, len := 8, dq := .full, constBytes := none, chunk16 := none, cache16 := [], cache8 := [] },
      { base := ab 0 + 16624#64, len := 8, dq := .full, constBytes := none, chunk16 := none, cache16 := [], cache8 := [] },
      { base := envCtx.symAddr 45, len := 8, dq := .discarded, constBytes := some cst8_off128Atom.bytes, chunk16 := none, cache16 := [], cache8 := [] },
      { base := envCtx.symAddr 46, len := 8, dq := .discarded, constBytes := some cst8_off120Atom.bytes, chunk16 := none, cache16 := [], cache8 := [] },
      { base := envCtx.symAddr 47, len := 8, dq := .discarded, constBytes := some cst8_off118Atom.bytes, chunk16 := none, cache16 := [], cache8 := [] }
    ]
    have hMPost0 : SymBufsMatch sbufsPost0
        [ .init (ab 0 + 2496#64) .full c64Bs,
          .init (ab 0 + 14568#64) .full w14568,
          .init (ab 0 + 16624#64) .full w16624,
          .init (envCtx.symAddr 45) .discarded cst8_off128Atom.bytes,
          .init (envCtx.symAddr 46) .discarded cst8_off120Atom.bytes,
          .init (envCtx.symAddr 47) .discarded cst8_off118Atom.bytes ] :=
      symBufsMatch_cons (scratchSymBuf_matches hC64 (by decide))
        (symBufsMatch_cons (scratchSymBuf_matches hW1 (by decide))
          (symBufsMatch_cons (scratchSymBuf_matches hW3 (by decide))
            (symBufsMatch_cons (constBytes8_matches _ _ (by decide))
              (symBufsMatch_cons (constBytes8_matches _ _ (by decide))
                (symBufsMatch_cons (constBytes8_matches _ _ (by decide)) symBufsMatch_nil)))))
    have hEnvPostEq : ([.int .w64 (ab 0 + 14576#64)].reverse ++ envPre) =
        ([ .val (.int .w64 (ab 0 + 14576#64)), .val v0, .val v1, .val (.int .w64 (ab 0 + 30576#64)), .val v3,
           .val (.int .w64 (ab 0 + 14576#64)), .val v5, .val v6, .val v7, .val v8, .val v9,
           .val v10, .val v11, .val v12, .val v13, .val v14,
           .val (.int .w64 x29Val), .val (.int .w64 (ab 0 + 12480#64)) ].map (SymVal.eval (symBases sbufsPost0))) := by
      rw [hEnvEq]; rfl
    refine Eq.ndrec (motive := fun e => _ ⊢ arm64WpFuncM _ _ _ _ _ (evalPromotedOps _ _ _ _ e _ _))
      (Entails.trans (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
        (arm64WpFuncM_of_stepFlatOps
          (slices := [(2496, 64, 0), (14568, 8, 1), (16624, 8, 2)])
          (bases := symBases sbufsPost0)
          (symMap := fun s =>
            if s == 45 then some (.ptr 3 0)
            else if s == 46 then some (.ptr 4 0)
            else if s == 47 then some (.ptr 5 0)
            else none)
          (allocaMap := fun s => if s == 0 then some (.val (.int .w64 (ab 0))) else none)
          (by intro s l i hm; simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
              rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rfl)
          (symBases_agree sbufsPost0)
          (fun s sv h => by
            by_cases h45 : s = 45
            · subst h45; simp at h; subst h; rfl
            · by_cases h46 : s = 46
              · subst h46; simp [] at h; subst h; rfl
              · by_cases h47 : s = 47
                · subst h47; simp at h; subst h; rfl
                · simp [h45, h46, h47] at h)
          (fun slot sv h => by cases slot with | zero => simp at h; subst h; rfl | succ _ => simp at h)
          hStPost hMPost0 fun mPost hMPost => ?_)) hEnvPostEq.symm
    rcases symBufsMatch_cons_elim hMPost with ⟨c0, m1, rfl, hMc0, hMt1⟩
    rcases symBufsMatch_cons_elim hMt1 with ⟨c1, m2, rfl, hMc1, hMt2⟩
    rcases symBufsMatch_cons_elim hMt2 with ⟨c2, m3, rfl, hMc2, hMt3⟩
    rcases symBufsMatch_cons_elim hMt3 with ⟨c3, m4, rfl, hMc3, hMt4⟩
    rcases symBufsMatch_cons_elim hMt4 with ⟨c4, m5, rfl, hMc4, hMt5⟩
    rcases symBufsMatch_cons_elim hMt5 with ⟨c5, m6, rfl, hMc5, hMt6⟩
    have hm6 := symBufsMatch_nil_elim hMt6; subst hm6
    rw [hSb0] at hMc0
    rcases hMc0 with ⟨bs0, rfl, hL0, _, _, hC16_0, _, _⟩
    have hBs0 : bs0 = ser11StackConstsBytes :=
      ser11StackConsts_of_cache hL0
        (hC16_0 0 _ rfl).2.2 (hC16_0 16 _ rfl).2.2 (hC16_0 32 _ rfl).2.2 (hC16_0 48 _ rfl).2.2
    subst hBs0
    rcases hMc1 with ⟨bs1, rfl, hL1, _, _, _, _, _⟩
    rw [hSb1B, hSb1D]; rw [hSb1L] at hL1
    rcases hMc2 with ⟨bs2, rfl, hL2, _, _, _, _, _⟩
    rw [hSb2B, hSb2D]; rw [hSb2L] at hL2
    rw [hSb3] at hMc3; rcases hMc3 with ⟨bs3, rfl, _, _, hConst3, _, _, _⟩
    have hBs3 : bs3 = cst8_off128Atom.bytes := hConst3 _ rfl; subst hBs3
    rw [hSb4] at hMc4; rcases hMc4 with ⟨bs4, rfl, _, _, hConst4, _, _, _⟩
    have hBs4 : bs4 = cst8_off120Atom.bytes := hConst4 _ rfl; subst hBs4
    rw [hSb5] at hMc5; rcases hMc5 with ⟨bs5, rfl, _, _, hConst5, _, _, _⟩
    have hBs5 : bs5 = cst8_off118Atom.bytes := hConst5 _ rfl; subst hBs5
    simp only [evalPromotedOps, hTerm327, evalPromotedTerm, envGetList_map_symVal, arm64WpFuncM_ret]
    rw [hArgsPost]
    refine Entails.trans ?_
      (hCont bs1 bs2 hL1 hL2
        18446462598732840960#128 281470681808895#128
        ((0xfffffff9fffffff6#64 : BitVec 64).zeroExtend 128)
        ((0xfffffffe00000000#64 : BitVec 64).zeroExtend 128)
        ((0x0007040100060300#64 : BitVec 64).zeroExtend 128)
        ⟨by decide, by decide, by decide, by decide, by decide⟩)
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]
    sep_perm

private theorem b328_to_b329_wp {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp} {F : SepProp}
    (x29Val : BitVec 64) (i : Nat) (hi : i < 4)
    (hCalls : KyberDecReencUCallsOk envCtx)
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (v8 v9 v10 v11 v12 : BitVec 128) (hC : ser11ConstsOk v8 v9 v10 v11 v12)
    (uPoly : Poly16) (tmp30576 tmp33136 : List (BitVec 8))
    (hT30 : tmp30576.length = 520) (hT33 : tmp33136.length = 520)
    (hCont : ∀ tail8 : List (BitVec 8), tail8.length = 8 →
      ∀ tmp33136' : List (BitVec 8), tmp33136'.length = 520 →
      ∀ v8' v9' v10' v11' v12' : BitVec 128, ser11ConstsOk v8' v9' v10' v11' v12' →
        (ptsTo (ab 0 + BitVec.ofNat 64 (14576 + 512 * i)) .full (poly16ToBytes uPoly) ∗
         ptsTo (ab 0 + 30576#64) .full (poly16ToBytes uPoly) ∗
         ptsTo (ab 0 + 31088#64) .full tail8 ∗
         ptsTo (ab 0 + 33136#64) .full tmp33136' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit
          mlkemV5KyberDec_l1 kyberDecPlan post tailPost 329
          [ .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
            .int .w64 (BitVec.ofNat 64 (352 * i)), .int .w64 (BitVec.ofNat 64 (i + 1)),
            .int .w64 (ab 0 + 34016#64), .int .w64 x29Val, .int .w64 (ab 0 + 14576#64),
            .int .w64 (ab 0 + 33136#64), .int .w64 352#64, .int .w64 (ab 0 + 24832#64),
            .v128 v8', .v128 v10', .v128 v11', .v128 v12', .v128 v9' ] []) :
    (ptsTo (ab 0 + BitVec.ofNat 64 (14576 + 512 * i)) .full (poly16ToBytes uPoly) ∗
     ptsTo (ab 0 + 30576#64) .full tmp30576 ∗
     ptsTo (ab 0 + 33136#64) .full tmp33136 ∗ F) ⊢
    arm64WpPromotedBlock envCtx cfg ab onExit
      mlkemV5KyberDec_l1 kyberDecPlan post tailPost 328
      [ .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64), .int .w64 (BitVec.ofNat 64 i),
        .int .w64 (ab 0 + 34016#64), .int .w64 x29Val, .int .w64 (ab 0 + 14576#64),
        .int .w64 (ab 0 + 33136#64), .int .w64 352#64, .int .w64 (ab 0 + 24832#64),
        .v128 v8, .v128 v10, .v128 v11, .v128 v12, .v128 v9 ] [] := by
  have hBlk328 : mlkemV5KyberDec_l1.blocks[328]? = some ((mlkemV5KyberDec_l1.blocks[328]?).getD default) := rfl
  let ops328 := ((mlkemV5KyberDec_l1.blocks[328]?).getD default).ops
  have hOps328 : (promoteBlock kyberDecPlan 328 ((mlkemV5KyberDec_l1.blocks[328]?).getD default)).ops =
      (ops328.take 11).map .orig ++
      (.orig (.call 2 1 [6, 8, 4]) ::
       .orig (.isaRaw 280 [16]) :: .orig (.isaRaw 280 [13]) :: .orig (.isaRaw 280 [17]) ::
       .orig (.isaRaw 280 [17]) :: .orig (.isaRaw 280 [17]) ::
       (((ops328.drop 17).take 8).map .orig ++
        (.orig (.call 2 1 [2, 0, 4]) ::
         .orig (.isaRaw 280 [13]) :: .orig (.isaRaw 280 [13]) :: .orig (.isaRaw 280 [13]) ::
         .orig (.isaRaw 280 [13]) :: .orig (.isaRaw 280 [13]) ::
         (((ops328.drop 31).take 7).map .orig ++
          (.orig (.call 2 1 [0, 4, 2]) ::
           .orig (.isaRaw 280 [12]) :: .orig (.isaRaw 280 [12]) :: .orig (.isaRaw 280 [12]) ::
           .orig (.isaRaw 280 [12]) :: .orig (.isaRaw 280 [12]) ::
           ((ops328.drop 44).map .orig ++ [])))))) := rfl
  have hTerm328 : ((mlkemV5KyberDec_l1.blocks[328]?).getD default).term =
      .condBr 2 386 [] 329 [67, 66, 7, 43, 64, 63, 62, 61, 60, 59, 14, 12, 11, 10, 13] := rfl
  have hShl : ab 0 + 14576#64 + (BitVec.ofNat 64 i <<< 9) = ab 0 + BitVec.ofNat 64 (14576 + 512 * i) := by
    have h1 : BitVec.ofNat 64 i <<< 9 = BitVec.ofNat 64 (512 * i) := by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
    rw [h1]; exact bv64_add_ofNat_assoc (ab 0) 14576 (512 * i)
  have h30584 : ab 0 + 30576#64 + 8#64 = ab 0 + 30584#64 := bv64_add_ofNat_assoc (ab 0) 30576 8
  have h33136 : ab 0 + BitVec.ofInt 64 32768 + 368#64 = ab 0 + 33136#64 := bv64_add_ofNat_assoc (ab 0) 32768 368
  have h33144 : ab 0 + BitVec.ofInt 64 32768 + 368#64 + 8#64 = ab 0 + 33144#64 := by
    rw [h33136]; exact bv64_add_ofNat_assoc (ab 0) 33136 8
  have h33144' : ab 0 + 33136#64 + 8#64 = ab 0 + 33144#64 := bv64_add_ofNat_assoc (ab 0) 33136 8
  have h30576 : ab 0 + BitVec.ofInt 64 28672 + 1904#64 = ab 0 + 30576#64 := bv64_add_ofNat_assoc (ab 0) 28672 1904
  have h512 : BitVec.zeroExtend W.w64.bits 512#32 = 512#64 := by decide
  have h520 : BitVec.zeroExtend W.w64.bits 520#32 = 520#64 := by decide
  have hI1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := bv64_ofNat_add i 1
  have hMul352 : 0#64 + (0#64 ||| BitVec.ofNat 64 i) * 352#64 = BitVec.ofNat 64 (352 * i) := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hNot4 : ((0#64 ||| BitVec.ofNat 64 i) - 4#64 == 0#64) = false := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  refine Entails.trans ?_
    (wpPromotedBlock_step_blk_eq arm64V4Arch envCtx cfg ab (fun o _ => onExit o)
      (arm64WpSyscall_frame_l .erased cfg _) mlkemV5KyberDec_l1 kyberDecPlan checkMem2Reg_kyberDec
      post tailPost 328 hBlk328 hOps328 _ [])
  -- Segment 1: ops 0..10
  let sargs0 : List SymVal :=
    [ .val (.int .w64 (ab 0 + 12480#64)), .val (.int .w64 (ab 0 + 30576#64)), .val (.int .w64 (BitVec.ofNat 64 i)),
      .val (.int .w64 (ab 0 + 34016#64)), .val (.int .w64 x29Val), .val (.int .w64 (ab 0 + 14576#64)),
      .val (.int .w64 (ab 0 + 33136#64)), .val (.int .w64 352#64), .val (.int .w64 (ab 0 + 24832#64)),
      .val (.v128 v8), .val (.v128 v10), .val (.v128 v11), .val (.v128 v12), .val (.v128 v9) ]
  rw [show ([ .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64), .int .w64 (BitVec.ofNat 64 i),
        .int .w64 (ab 0 + 34016#64), .int .w64 x29Val, .int .w64 (ab 0 + 14576#64),
        .int .w64 (ab 0 + 33136#64), .int .w64 352#64, .int .w64 (ab 0 + 24832#64),
        .v128 v8, .v128 v10, .v128 v11, .v128 v12, .v128 v9 ] : List Val).reverse =
      sargs0.reverse.map (SymVal.eval (symBases [])) from rfl]
  refine Entails.trans (by rw [interpBufMem_arm64_nil, emp_sepConj]; exact Entails.refl _)
    (arm64WpFuncM_of_stepFlatOps (slices := []) (bases := symBases [])
      (symMap := fun _ => none) (allocaMap := fun _ => none)
      (fun _ _ _ h => nomatch h) (symBases_agree []) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
      (rfl : stepFlatOps [] (fun _ => none) (fun _ => none) (ops328.take 11) sargs0.reverse [] = some (_, []))
      symBufsMatch_nil fun m1 hM1 => ?_)
  have hm1 := symBufsMatch_nil_elim hM1; subst hm1
  rw [interpBufMem_arm64_nil, emp_sepConj]
  -- Call 1: memcpy(30584, 14576 + 512*i, 512)
  rw [evalPromotedOps_call, envGetList_map_symVal]
  rw [show List.map (SymVal.eval (symBases [])) (List.map (symEnvGet _) [6, 8, 4]) =
      [.int .w64 (ab 0 + 30584#64), .int .w64 (ab 0 + BitVec.ofNat 64 (14576 + 512 * i)), .int .w64 512#64] by
    dsimp only [ops328, sargs0, List.reverse, List.reverseAux, List.map, symEnvGet,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
    simp only [evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ,
      Val.asInt, ↓reduceDIte, show (9#64 : BitVec 64).toNat % W.w64.bits = 9 by decide, hShl, h30584, h512]]
  rw [ptsTo_split_at (base := ab 0 + 30576#64) (bs := tmp30576) (k := 8) (by omega) (by omega), h30584]
  have hNW_30584 : (ab 0 + 30584#64).toNat + 512 ≤ 2 ^ 64 := ab_slice_noWrap hAb (by omega)
  have hNW_src : (ab 0 + BitVec.ofNat 64 (14576 + 512 * i)).toNat + 512 ≤ 2 ^ 64 := ab_slice_noWrap hAb (by omega)
  refine arm64WpFuncM_call (memcpyFullV4Spec 1 .full (tmp30576.drop 8) (poly16ToBytes uPoly))
    (F := ptsTo (ab 0 + 30576#64) .full (tmp30576.take 8) ∗
          ptsTo (ab 0 + 33136#64) .full tmp33136 ∗ F)
    (hCalls.memcpy_ok (tmp30576.drop 8) (poly16ToBytes uPoly)) ?_ (fun rets1 => ?_)
  · simp only [memcpyFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64,
      show (512#64 : BitVec 64).toNat = 512 by decide]
    refine Entails.trans (by sep_perm)
      (sepConj_mono (pure_sepConj_intro_left ⟨by simp [hT30], poly16ToBytes_length uPoly, hNW_30584, hNW_src⟩ (Entails.refl _)) (Entails.refl _))
  · simp only [memcpyFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
    refine Entails.trans (by sep_perm :
      _ ⊢ (⌜rets1 = [.int .w64 (ab 0 + 30584#64)]⌝ ∗
        (ptsTo (ab 0 + 30576#64) .full (tmp30576.take 8) ∗
         ptsTo (ab 0 + 30584#64) .full (poly16ToBytes uPoly) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (14576 + 512 * i)) .full (poly16ToBytes uPoly) ∗
         ptsTo (ab 0 + 33136#64) .full tmp33136 ∗ F)))
      (pure_sepConj_elim_left fun hR1 => ?_)
    subst hR1
    -- 5x preserveLow64
    refine arm64WpFuncM_preserveLow64_5 hC rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
      fun v8_1 v9_1 v10_1 v11_1 v12_1 hC1 => ?_
    -- Segment 2: ops 17..24
    refine Entails.trans (by rw [interpBufMem_arm64_nil, emp_sepConj]; exact Entails.refl _)
      (arm64WpFuncM_of_stepFlatOps (slices := []) (bases := symBases [])
        (symMap := fun _ => none)
        (allocaMap := fun s => if s == 0 then some (.val (.int .w64 (ab 0))) else none)
        (fun _ _ _ h => nomatch h) (symBases_agree []) (fun _ _ h => nomatch h)
        (fun slot sv h => by cases slot with | zero => simp at h; subst h; rfl | succ _ => simp at h)
        (rfl : stepFlatOps [] (fun _ => none) (fun s => if s == 0 then some (.val (.int .w64 (ab 0))) else none)
          ((ops328.drop 17).take 8)
          (.val (.v128 v12_1) :: .val (.v128 v11_1) :: .val (.v128 v10_1) :: .val (.v128 v9_1) :: .val (.v128 v8_1) ::
           .val (.int .w64 (ab 0 + 30584#64)) :: _) [] = some (_, []))
        symBufsMatch_nil fun m2 hM2 => ?_)
    have hm2 := symBufsMatch_nil_elim hM2; subst hm2
    rw [interpBufMem_arm64_nil, emp_sepConj]
    -- Call 2: memcpy(33136, 30576, 520)
    rw [evalPromotedOps_call, envGetList_map_symVal]
    rw [show List.map (SymVal.eval (symBases [])) (List.map (symEnvGet _) [2, 0, 4]) =
        [.int .w64 (ab 0 + 33136#64), .int .w64 (ab 0 + 30576#64), .int .w64 520#64] by
      dsimp only [ops328, sargs0, List.reverse, List.reverseAux, List.map, symEnvGet,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
      simp only [evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ,
        Val.asInt, ↓reduceDIte, h33136, h30576, h520]]
    let bs520 := tmp30576.take 8 ++ poly16ToBytes uPoly
    have hBs520Len : bs520.length = 520 := by simp [bs520, hT30, poly16ToBytes_length]
    have hJoin30 : (ptsTo (ab 0 + 30576#64) .full (tmp30576.take 8) ∗
        ptsTo (ab 0 + 30584#64) .full (poly16ToBytes uPoly)) = ptsTo (ab 0 + 30576#64) .full bs520 := by
      have hS := ptsTo_split_at (base := ab 0 + 30576#64) (dq := .full) (bs := bs520) (k := 8) (by omega) (by omega)
      have hT : bs520.take 8 = tmp30576.take 8 := by simp [bs520, hT30]
      have hD : bs520.drop 8 = poly16ToBytes uPoly := by simp [bs520, hT30]
      rw [hT, hD, h30584] at hS
      exact hS.symm
    have hNW_33136 : (ab 0 + 33136#64).toNat + 520 ≤ 2 ^ 64 := ab_slice_noWrap hAb (by omega)
    have hNW_30576 : (ab 0 + 30576#64).toNat + 520 ≤ 2 ^ 64 := ab_slice_noWrap hAb (by omega)
    refine arm64WpFuncM_call (memcpyFullV4Spec 1 .full tmp33136 bs520)
      (F := ptsTo (ab 0 + BitVec.ofNat 64 (14576 + 512 * i)) .full (poly16ToBytes uPoly) ∗ F)
      (hCalls.memcpy_ok tmp33136 bs520) ?_ (fun rets2 => ?_)
    · simp only [memcpyFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64,
        show (520#64 : BitVec 64).toNat = 520 by decide]
      refine Entails.trans (by rw [← sepConj_assoc, hJoin30]; sep_perm)
        (sepConj_mono (pure_sepConj_intro_left ⟨hT33, hBs520Len, hNW_33136, hNW_30576⟩ (Entails.refl _)) (Entails.refl _))
    · simp only [memcpyFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
      refine Entails.trans (by sep_perm :
        _ ⊢ (⌜rets2 = [.int .w64 (ab 0 + 33136#64)]⌝ ∗
          (ptsTo (ab 0 + 33136#64) .full bs520 ∗
           ptsTo (ab 0 + 30576#64) .full bs520 ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (14576 + 512 * i)) .full (poly16ToBytes uPoly) ∗ F)))
        (pure_sepConj_elim_left fun hR2 => ?_)
      subst hR2
      -- 5x preserveLow64
      refine arm64WpFuncM_preserveLow64_5 hC1 rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
        fun v8_2 v9_2 v10_2 v11_2 v12_2 hC2 => ?_
      -- Segment 3: ops 31..37
      refine Entails.trans (by rw [interpBufMem_arm64_nil, emp_sepConj]; exact Entails.refl _)
        (arm64WpFuncM_of_stepFlatOps (slices := []) (bases := symBases [])
          (symMap := fun _ => none)
          (allocaMap := fun s => if s == 0 then some (.val (.int .w64 (ab 0))) else none)
          (fun _ _ _ h => nomatch h) (symBases_agree []) (fun _ _ h => nomatch h)
          (fun slot sv h => by cases slot with | zero => simp at h; subst h; rfl | succ _ => simp at h)
          (rfl : stepFlatOps [] (fun _ => none) (fun s => if s == 0 then some (.val (.int .w64 (ab 0))) else none)
            ((ops328.drop 31).take 7)
            (.val (.v128 v12_2) :: .val (.v128 v11_2) :: .val (.v128 v10_2) :: .val (.v128 v9_2) :: .val (.v128 v8_2) ::
             .val (.int .w64 (ab 0 + 33136#64)) :: _) [] = some (_, []))
          symBufsMatch_nil fun m3 hM3 => ?_)
      have hm3 := symBufsMatch_nil_elim hM3; subst hm3
      rw [interpBufMem_arm64_nil, emp_sepConj]
      -- Call 3: memcpy(30576, 33144, 512)
      rw [evalPromotedOps_call, envGetList_map_symVal]
      rw [show List.map (SymVal.eval (symBases [])) (List.map (symEnvGet _) [0, 4, 2]) =
          [.int .w64 (ab 0 + 30576#64), .int .w64 (ab 0 + 33144#64), .int .w64 512#64] by
        dsimp only [ops328, sargs0, List.reverse, List.reverseAux, List.map, symEnvGet,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
        simp only [evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ,
          Val.asInt, ↓reduceDIte, h33144', h30576, h512]]
      have hSplit33 : ptsTo (ab 0 + 33136#64) .full bs520 =
          (ptsTo (ab 0 + 33136#64) .full (tmp30576.take 8) ∗ ptsTo (ab 0 + 33144#64) .full (poly16ToBytes uPoly)) := by
        have hS := ptsTo_split_at (base := ab 0 + 33136#64) (dq := .full) (bs := bs520) (k := 8) (by omega) (by omega)
        have hT : bs520.take 8 = tmp30576.take 8 := by simp [bs520, hT30]
        have hD : bs520.drop 8 = poly16ToBytes uPoly := by simp [bs520, hT30]
        rwa [hT, hD, h33144'] at hS
      have hSplit30 : ptsTo (ab 0 + 30576#64) .full bs520 =
          (ptsTo (ab 0 + 30576#64) .full (bs520.take 512) ∗ ptsTo (ab 0 + 31088#64) .full (bs520.drop 512)) := by
        have hS := ptsTo_split_at (base := ab 0 + 30576#64) (dq := .full) (bs := bs520) (k := 512) (by omega) (by omega)
        rwa [show ab 0 + 30576#64 + 512#64 = ab 0 + 31088#64 from bv64_add_ofNat_assoc (ab 0) 30576 512] at hS
      rw [hSplit33, hSplit30]
      have hNW_30576_512 : (ab 0 + 30576#64).toNat + 512 ≤ 2 ^ 64 := ab_slice_noWrap hAb (by omega)
      have hNW_33144_512 : (ab 0 + 33144#64).toNat + 512 ≤ 2 ^ 64 := ab_slice_noWrap hAb (by omega)
      refine arm64WpFuncM_call (memcpyFullV4Spec 1 .full (bs520.take 512) (poly16ToBytes uPoly))
        (F := ptsTo (ab 0 + BitVec.ofNat 64 (14576 + 512 * i)) .full (poly16ToBytes uPoly) ∗
              ptsTo (ab 0 + 31088#64) .full (bs520.drop 512) ∗
              ptsTo (ab 0 + 33136#64) .full (tmp30576.take 8) ∗ F)
        (hCalls.memcpy_ok (bs520.take 512) (poly16ToBytes uPoly)) ?_ (fun rets3 => ?_)
      · simp only [memcpyFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64,
          show (512#64 : BitVec 64).toNat = 512 by decide]
        refine Entails.trans (by sep_perm)
          (sepConj_mono (pure_sepConj_intro_left ⟨by simp [hBs520Len], poly16ToBytes_length uPoly,
            hNW_30576_512, hNW_33144_512⟩ (Entails.refl _)) (Entails.refl _))
      · simp only [memcpyFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
        refine Entails.trans (by sep_perm :
          _ ⊢ (⌜rets3 = [.int .w64 (ab 0 + 30576#64)]⌝ ∗
            (ptsTo (ab 0 + BitVec.ofNat 64 (14576 + 512 * i)) .full (poly16ToBytes uPoly) ∗
             ptsTo (ab 0 + 30576#64) .full (poly16ToBytes uPoly) ∗
             ptsTo (ab 0 + 31088#64) .full (bs520.drop 512) ∗
             ptsTo (ab 0 + 33136#64) .full (tmp30576.take 8) ∗
             ptsTo (ab 0 + 33144#64) .full (poly16ToBytes uPoly) ∗ F)))
          (pure_sepConj_elim_left fun hR3 => ?_)
        subst hR3
        -- 5x preserveLow64
        refine arm64WpFuncM_preserveLow64_5 hC2 rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
          fun v8_3 v9_3 v10_3 v11_3 v12_3 hC3 => ?_
        -- Segment 4: ops 44..53 -> condBr 2 386 [] 329 [...]
        refine Entails.trans (by rw [interpBufMem_arm64_nil, emp_sepConj]; exact Entails.refl _)
          (arm64WpFuncM_of_stepFlatOps (slices := []) (bases := symBases [])
            (symMap := fun _ => none) (allocaMap := fun _ => none)
            (fun _ _ _ h => nomatch h) (symBases_agree []) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
            (rfl : stepFlatOps [] (fun _ => none) (fun _ => none) (ops328.drop 44)
              (.val (.v128 v12_3) :: .val (.v128 v11_3) :: .val (.v128 v10_3) :: .val (.v128 v9_3) :: .val (.v128 v8_3) ::
               .val (.int .w64 (ab 0 + 30576#64)) :: _) [] = some (_, []))
            symBufsMatch_nil fun m4 hM4 => ?_)
        have hm4 := symBufsMatch_nil_elim hM4; subst hm4
        rw [interpBufMem_arm64_nil, emp_sepConj]
        simp only [evalPromotedOps, hTerm328, evalPromotedTerm, envGet_map_symVal, envGetList_map_symVal]
        rw [show (symEnvGet _ 2).eval (symBases []) = .bool false by
          dsimp only [sargs0, List.reverse, List.reverseAux, symEnvGet,
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
          simp only [evalCorePureOp, evalBinOp,
            evalCmpPred, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte, hNot4]]
        simp only [Val.asBool, Bool.false_eq_true, ↓reduceIte, arm64WpFuncM_ret]
        rw [show List.map (SymVal.eval (symBases []))
            (List.map (symEnvGet _) [67, 66, 7, 43, 64, 63, 62, 61, 60, 59, 14, 12, 11, 10, 13]) =
            [ .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
              .int .w64 (BitVec.ofNat 64 (352 * i)), .int .w64 (BitVec.ofNat 64 (i + 1)),
              .int .w64 (ab 0 + 34016#64), .int .w64 x29Val, .int .w64 (ab 0 + 14576#64),
              .int .w64 (ab 0 + 33136#64), .int .w64 352#64, .int .w64 (ab 0 + 24832#64),
              .v128 v8_3, .v128 v10_3, .v128 v11_3, .v128 v12_3, .v128 v9_3 ] by
          dsimp only [sargs0, List.reverse, List.reverseAux, List.map, symEnvGet,
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
          simp only [evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ,
            Val.asInt, ↓reduceDIte, hMul352, hI1]]
        refine Entails.trans ?_
          (hCont (bs520.drop 512) (by simp [hBs520Len]) bs520 hBs520Len v8_3 v9_3 v10_3 v11_3 v12_3 hC3)
        rw [hSplit33]; sep_perm

private theorem b329_loads_step_eq (ab : AllocaId → BitVec 64) (x29Val : BitVec 64) (i : Nat)
    (v8 v9 v10 v11 v12 c0 c1 c2 c3 : BitVec 128) :
    let cBuf : SymBuf := {
      base := ab 0 + 2496#64, len := 64, dq := .full, constBytes := none,
      chunk16 := some (fun k =>
        if k = 0 then c0 else if k = 1 then c1 else if k = 2 then c2 else c3),
      cache16 := [], cache8 := []
    }
    let outBuf : SymBuf := {
      base := ab 0 + 34016#64, len := 352, dq := .full, constBytes := none,
      chunk16 := none, cache16 := [], cache8 := []
    }
    let opsPre := ((mlkemV5KyberDec_l1.blocks[329]?).getD default).ops.take 14
    ∃ senvPre,
      stepFlatOps [(2496, 64, 0), (34016, 352, 1)] (fun _ => none) (fun _ => none)
        opsPre
        ([ .val (.int .w64 (ab 0 + 12480#64)), .val (.int .w64 (ab 0 + 30576#64)),
           .val (.int .w64 (BitVec.ofNat 64 (352 * i))), .val (.int .w64 (BitVec.ofNat 64 (i + 1))),
           .val (.int .w64 (ab 0 + 34016#64)), .val (.int .w64 x29Val), .val (.int .w64 (ab 0 + 14576#64)),
           .val (.int .w64 (ab 0 + 33136#64)), .val (.int .w64 352#64), .val (.int .w64 (ab 0 + 24832#64)),
           .val (.v128 v8), .val (.v128 v10), .val (.v128 v11), .val (.v128 v12), .val (.v128 v9) ]).reverse
        [cBuf, outBuf] = some (senvPre, [cBuf, outBuf]) ∧
      senvPre.length = 29 ∧
      (symEnvGet senvPre 13).eval (symBases [cBuf, outBuf]) = .v128 0#128 ∧
      ([2, 0, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 7, 5, 11, 9, 14].map
        (symEnvGet senvPre)).map (SymVal.eval (symBases [cBuf, outBuf])) =
        [ .int .w64 0#64, .int .w64 (ab 0 + 30592#64),
          .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
          .int .w64 (BitVec.ofNat 64 (352 * i)), .int .w64 (BitVec.ofNat 64 (i + 1)),
          .int .w64 (ab 0 + 34016#64), .int .w64 x29Val, .int .w64 (ab 0 + 14576#64),
          .int .w64 (ab 0 + 33136#64), .int .w64 352#64, .int .w64 (ab 0 + 24832#64),
          .v128 v8, .v128 v10, .v128 v11, .v128 v12,
          .v128 c1, .v128 c0, .v128 c3, .v128 c2,
          .v128 v9 ] := by
  intro cBuf outBuf opsPre
  have h30592 : ab 0 + 30576#64 + 16#64 = ab 0 + 30592#64 := by bv_solve
  refine ⟨_, rfl, rfl, rfl, ?_⟩
  dsimp only [opsPre, List.reverse, List.reverseAux, List.map, symEnvGet]
  simp only [List.getD_cons_zero, List.getD_cons_succ, SymVal.eval,
    evalCorePureOp, evalBinOp, argAt, Val.asInt, ↓reduceDIte, BitVec.zero_or, h30592,
    show (2496 - 2496) / 16 = 0 by decide, show (2512 - 2496) / 16 = 1 by decide,
    show (2528 - 2496) / 16 = 2 by decide, show (2544 - 2496) / 16 = 3 by decide, ↓reduceIte]
  rfl

private theorem b329_zeros_step_eq (ab : AllocaId → BitVec 64)
    (cBuf : SymBuf) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : SymVal) (rest : List SymVal) :
    let outBuf : SymBuf := {
      base := ab 0 + 34016#64, len := 352, dq := .full, constBytes := none,
      chunk16 := none, cache16 := [], cache8 := []
    }
    let senvPre : List SymVal :=
      v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: v8 :: v9 :: v10 :: v11 :: v12 ::
      .val (.v128 0#128) :: rest
    let opsZ := ((mlkemV5KyberDec_l1.blocks[329]?).getD default).ops.drop 14
    ∃ senv1 sbOut1,
      stepFlatOps [(2496, 64, 0), (34016, 352, 1)] (fun _ => none) (fun _ => none)
        opsZ senvPre [cBuf, outBuf] = some (senv1, [cBuf, sbOut1]) ∧
      sbOut1.base = ab 0 + 34016#64 ∧ sbOut1.len = 352 ∧ sbOut1.dq = .full ∧
      senv1.drop 22 = senvPre := by
  intro outBuf senvPre opsZ
  exact ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩

private theorem b329_to_b330_bufReaches {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop}
    (x29Val : BitVec 64) (i : Nat) (v8 v9 v10 v11 v12 : BitVec 128)
    (outBs0 : List (BitVec 8)) (hOutLen : outBs0.length = 352)
    (hCont : ∀ outBs1 : List (BitVec 8), outBs1.length = 352 →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        330
        [ .int .w64 0#64, .int .w64 (ab 0 + 30592#64),
          .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
          .int .w64 (BitVec.ofNat 64 (352 * i)), .int .w64 (BitVec.ofNat 64 (i + 1)),
          .int .w64 (ab 0 + 34016#64), .int .w64 x29Val, .int .w64 (ab 0 + 14576#64),
          .int .w64 (ab 0 + 33136#64), .int .w64 352#64, .int .w64 (ab 0 + 24832#64),
          .v128 v8, .v128 v10, .v128 v11, .v128 v12,
          .v128 (dup4x32 1664#32), .v128 (dup4x32 10321340#32),
          .v128 (dup8x16 3329#16), .v128 (dup4x32 134215680#32),
          .v128 v9 ]
        []
        [.init (ab 0 + 2496#64) .full ser11StackConstsBytes,
         .init (ab 0 + 34016#64) .full outBs1]
        arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      329
      [ .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
        .int .w64 (BitVec.ofNat 64 (352 * i)), .int .w64 (BitVec.ofNat 64 (i + 1)),
        .int .w64 (ab 0 + 34016#64), .int .w64 x29Val, .int .w64 (ab 0 + 14576#64),
        .int .w64 (ab 0 + 33136#64), .int .w64 352#64, .int .w64 (ab 0 + 24832#64),
        .v128 v8, .v128 v10, .v128 v11, .v128 v12, .v128 v9 ]
      []
      [.init (ab 0 + 2496#64) .full ser11StackConstsBytes,
       .init (ab 0 + 34016#64) .full outBs0]
      arm64BufRawSem := by
  let cBuf : SymBuf := {
    base := ab 0 + 2496#64, len := 64, dq := .full, constBytes := none,
    chunk16 := some (fun k =>
      if k = 0 then dup4x32 10321340#32
      else if k = 1 then dup4x32 1664#32
      else if k = 2 then dup4x32 134215680#32
      else dup8x16 3329#16),
    cache16 := [], cache8 := []
  }
  let outBuf : SymBuf := {
    base := ab 0 + 34016#64, len := 352, dq := .full, constBytes := none,
    chunk16 := none, cache16 := [], cache8 := []
  }
  have hMC : cBuf.Matches (.init (ab 0 + 2496#64) .full ser11StackConstsBytes) := by
    refine ⟨ser11StackConstsBytes, rfl, ser11StackConstsBytes_length, by dsimp [cBuf]; decide,
      (fun _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), ?_⟩
    intro f k hF _ hLt
    simp only [cBuf, Option.some.injEq] at hF hLt; subst hF
    have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases h4 with rfl | rfl | rfl | rfl <;> decide
  have hM0 : SymBufsMatch [cBuf, outBuf]
      [.init (ab 0 + 2496#64) .full ser11StackConstsBytes, .init (ab 0 + 34016#64) .full outBs0] :=
    symBufsMatch_cons hMC (symBufsMatch_cons (scratchSymBuf_matches hOutLen (by decide)) symBufsMatch_nil)
  have hBlk329 : mlkemV5KyberDec_l1.blocks[329]? = some ((mlkemV5KyberDec_l1.blocks[329]?).getD default) := rfl
  have hOps329 : (promoteBlock Mem2RegPlan.empty 329 ((mlkemV5KyberDec_l1.blocks[329]?).getD default)).ops =
      (((mlkemV5KyberDec_l1.blocks[329]?).getD default).ops.take 14).map .orig ++
      ((((mlkemV5KyberDec_l1.blocks[329]?).getD default).ops.drop 14).map .orig ++ []) := rfl
  have hTerm329 : ((mlkemV5KyberDec_l1.blocks[329]?).getD default).term =
      .br 330 [24, 22, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 29, 27, 33, 31, 36] := rfl
  refine BufReaches.step_blk_eq hBlk329 hOps329 ?_
  rcases b329_loads_step_eq ab x29Val i v8 v9 v10 v11 v12
      (dup4x32 10321340#32) (dup4x32 1664#32) (dup4x32 134215680#32) (dup8x16 3329#16) with
    ⟨senvPre, hStPre, hPreLen, hPre13, hArgsPre⟩
  have hSlices : ∀ s l idx, (s, l, idx) ∈ ([(2496, 64, 0), (34016, 352, 1)] : List (Nat × Nat × Nat)) →
      symBases [cBuf, outBuf] idx = ab 0 + BitVec.ofNat 64 s := by
    intro s l idx hm; simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rfl
  refine bufFuncMReaches_of_stepFlatOps hSlices (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    _ (symBases_agree [cBuf, outBuf]) hStPre hM0 fun mMid hMMid => ?_
  rcases list_eq_14_cons senvPre (by omega) with
    ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8', v9', v10', v11', v12', v13, rest, hPreEq⟩
  have hV13 : v13.eval (symBases [cBuf, outBuf]) = .v128 0#128 := by
    rw [hPreEq] at hPre13; simpa [symEnvGet] using hPre13
  let senvPre' : List SymVal :=
    v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: v8' :: v9' :: v10' :: v11' :: v12' ::
    .val (.v128 0#128) :: rest
  have hMapEq : senvPre.map (SymVal.eval (symBases [cBuf, outBuf])) =
      senvPre'.map (SymVal.eval (symBases [cBuf, outBuf])) := by
    rw [hPreEq]; dsimp only [senvPre', List.map]; rw [hV13]; rfl
  rw [hMapEq]
  rcases b329_zeros_step_eq ab cBuf v0 v1 v2 v3 v4 v5 v6 v7 v8' v9' v10' v11' v12' rest with
    ⟨senv1, sbOut1, hStZ, hOB, hOL, hOD, hDrop22⟩
  refine bufFuncMReaches_of_stepFlatOps hSlices (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    _ (symBases_agree [cBuf, outBuf]) hStZ hMMid fun m' hM' => ?_
  rcases symBufsMatch_cons_elim hM' with ⟨cc, m1, rfl, hMcC, hMt1⟩
  rcases symBufsMatch_cons_elim hMt1 with ⟨co, m2, rfl, hMcO, hMt2⟩
  have hm2 := symBufsMatch_nil_elim hMt2; subst hm2
  rcases hMcC with ⟨bsC, rfl, hLC, _, _, _, _, hChC⟩
  have hBsC : bsC = ser11StackConstsBytes := by
    dsimp only [cBuf] at hLC
    exact ser11StackConsts_of_cache hLC
      (by have h := hChC _ 0 rfl rfl (by dsimp [cBuf]; omega); simpa [cBuf] using h)
      (by have h := hChC _ 1 rfl rfl (by dsimp [cBuf]; omega); simpa [cBuf] using h)
      (by have h := hChC _ 2 rfl rfl (by dsimp [cBuf]; omega); simpa [cBuf] using h)
      (by have h := hChC _ 3 rfl rfl (by dsimp [cBuf]; omega); simpa [cBuf] using h)
  subst hBsC
  rcases hMcO with ⟨bsO, rfl, hLO, _, _, _, _, _⟩
  rw [hOB, hOD]; rw [hOL] at hLO
  simp only [evalPromotedOps, hTerm329, evalPromotedTerm, envGetList_map_symVal]
  have hShift : ∀ k, (symEnvGet senv1 (k + 22)).eval (symBases [cBuf, outBuf]) =
      (symEnvGet senvPre k).eval (symBases [cBuf, outBuf]) := by
    intro k
    have h1 : symEnvGet senv1 (k + 22) = symEnvGet (senv1.drop 22) k := by
      simp only [symEnvGet, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm]
    rw [h1, hDrop22, ← envGet_map_symVal, ← hMapEq, envGet_map_symVal]
  have hArgs1 : ([24, 22, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 29, 27, 33, 31, 36].map
      (symEnvGet senv1)).map (SymVal.eval (symBases [cBuf, outBuf])) =
      ([2, 0, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 7, 5, 11, 9, 14].map
        (symEnvGet senvPre)).map (SymVal.eval (symBases [cBuf, outBuf])) := by
    simp only [List.map, hShift 2, hShift 0, hShift 28, hShift 27, hShift 26, hShift 25, hShift 24,
      hShift 23, hShift 22, hShift 21, hShift 20, hShift 19, hShift 18, hShift 17, hShift 16,
      hShift 15, hShift 7, hShift 5, hShift 11, hShift 9, hShift 14]
  rw [hArgs1, hArgsPre]
  exact BufFuncMReaches.ret (hCont bsO hLO)

private theorem b332_wp {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp} {F : SepProp}
    (x29Val : BitVec 64) (i : Nat) (hi : i < 4)
    (hCalls : KyberDecReencUCallsOk envCtx)
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (v8 v9 v10 v11 v12 : BitVec 128) (hC : ser11ConstsOk v8 v9 v10 v11 v12)
    (ctBytes tmp33664 dst352 : List (BitVec 8))
    (hCtLen : ctBytes.length = 352) (hT33 : tmp33664.length = 352) (hDstLen : dst352.length = 352)
    (hContLoop : i < 3 →
      ∀ v8' v9' v10' v11' v12' : BitVec 128, ser11ConstsOk v8' v9' v10' v11' v12' →
        (ptsTo (ab 0 + 33664#64) .full ctBytes ∗
         ptsTo (ab 0 + 34016#64) .full ctBytes ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (24832 + 352 * i)) .full ctBytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit
          mlkemV5KyberDec_l1 kyberDecPlan post tailPost 328
          [ .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64), .int .w64 (BitVec.ofNat 64 (i + 1)),
            .int .w64 (ab 0 + 34016#64), .int .w64 x29Val, .int .w64 (ab 0 + 14576#64),
            .int .w64 (ab 0 + 33136#64), .int .w64 352#64, .int .w64 (ab 0 + 24832#64),
            .v128 v8', .v128 v10', .v128 v11', .v128 v12', .v128 v9' ] [])
    (hContExit : i = 3 →
      (ptsTo (ab 0 + 33664#64) .full ctBytes ∗
       ptsTo (ab 0 + 34016#64) .full ctBytes ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (24832 + 352 * i)) .full ctBytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit
        mlkemV5KyberDec_l1 kyberDecPlan post tailPost 333
        [.int .w64 (ab 0 + 12480#64), .int .w64 x29Val] []) :
    (ptsTo (ab 0 + 33664#64) .full tmp33664 ∗
     ptsTo (ab 0 + 34016#64) .full ctBytes ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (24832 + 352 * i)) .full dst352 ∗ F) ⊢
    arm64WpPromotedBlock envCtx cfg ab onExit
      mlkemV5KyberDec_l1 kyberDecPlan post tailPost 332
      [ .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
        .int .w64 (BitVec.ofNat 64 (352 * i)), .int .w64 (BitVec.ofNat 64 (i + 1)),
        .int .w64 (ab 0 + 34016#64), .int .w64 x29Val, .int .w64 (ab 0 + 14576#64),
        .int .w64 (ab 0 + 33136#64), .int .w64 352#64, .int .w64 (ab 0 + 24832#64),
        .v128 v8, .v128 v10, .v128 v11, .v128 v12, .v128 v9 ] [] := by
  have hBlk332 : mlkemV5KyberDec_l1.blocks[332]? = some ((mlkemV5KyberDec_l1.blocks[332]?).getD default) := rfl
  let ops332 := ((mlkemV5KyberDec_l1.blocks[332]?).getD default).ops
  have hOps332 : (promoteBlock kyberDecPlan 332 ((mlkemV5KyberDec_l1.blocks[332]?).getD default)).ops =
      (ops332.take 8).map .orig ++
      (.orig (.call 2 1 [2, 0, 4]) ::
       .orig (.isaRaw 280 [13]) :: .orig (.isaRaw 280 [10]) :: .orig (.isaRaw 280 [14]) ::
       .orig (.isaRaw 280 [14]) :: .orig (.isaRaw 280 [14]) ::
       (((ops332.drop 14).take 6).map .orig ++
        (.orig (.call 2 1 [4, 0, 2]) ::
         .orig (.isaRaw 280 [11]) :: .orig (.isaRaw 280 [11]) :: .orig (.isaRaw 280 [11]) ::
         .orig (.isaRaw 280 [11]) :: .orig (.isaRaw 280 [11]) ::
         ((ops332.drop 26).map .orig ++ [])))) := rfl
  have hTerm332 : ((mlkemV5KyberDec_l1.blocks[332]?).getD default).term =
      .condBr 0 328 [48, 47, 45, 44, 43, 42, 41, 40, 39, 12, 10, 9, 8, 11] 333 [48, 43] := rfl
  have h33664 : ab 0 + BitVec.ofInt 64 32768 + 896#64 = ab 0 + 33664#64 := by bv_solve
  have h34016 : ab 0 + BitVec.ofInt 64 32768 + 1248#64 = ab 0 + 34016#64 := by bv_solve
  have h352 : BitVec.zeroExtend W.w64.bits 352#32 = 352#64 := by decide
  have hCtDst : ab 0 + 24832#64 + BitVec.ofNat 64 (352 * i) = ab 0 + BitVec.ofNat 64 (24832 + 352 * i) :=
    bv64_add_ofNat_assoc (ab 0) 24832 (352 * i)
  have hDone : (BitVec.ofNat 64 (i + 1) - 4#64 == 0#64) = decide (i = 3) := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  refine Entails.trans ?_
    (wpPromotedBlock_step_blk_eq arm64V4Arch envCtx cfg ab (fun o _ => onExit o)
      (arm64WpSyscall_frame_l .erased cfg _) mlkemV5KyberDec_l1 kyberDecPlan checkMem2Reg_kyberDec
      post tailPost 332 hBlk332 hOps332 _ [])
  let sargs0 : List SymVal :=
    [ .val (.int .w64 (ab 0 + 12480#64)), .val (.int .w64 (ab 0 + 30576#64)),
      .val (.int .w64 (BitVec.ofNat 64 (352 * i))), .val (.int .w64 (BitVec.ofNat 64 (i + 1))),
      .val (.int .w64 (ab 0 + 34016#64)), .val (.int .w64 x29Val), .val (.int .w64 (ab 0 + 14576#64)),
      .val (.int .w64 (ab 0 + 33136#64)), .val (.int .w64 352#64), .val (.int .w64 (ab 0 + 24832#64)),
      .val (.v128 v8), .val (.v128 v10), .val (.v128 v11), .val (.v128 v12), .val (.v128 v9) ]
  rw [show ([ .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
        .int .w64 (BitVec.ofNat 64 (352 * i)), .int .w64 (BitVec.ofNat 64 (i + 1)),
        .int .w64 (ab 0 + 34016#64), .int .w64 x29Val, .int .w64 (ab 0 + 14576#64),
        .int .w64 (ab 0 + 33136#64), .int .w64 352#64, .int .w64 (ab 0 + 24832#64),
        .v128 v8, .v128 v10, .v128 v11, .v128 v12, .v128 v9 ] : List Val).reverse =
      sargs0.reverse.map (SymVal.eval (symBases [])) from rfl]
  -- Segment 1: ops 0..7
  refine Entails.trans (by rw [interpBufMem_arm64_nil, emp_sepConj]; exact Entails.refl _)
    (arm64WpFuncM_of_stepFlatOps (slices := []) (bases := symBases [])
      (symMap := fun _ => none)
      (allocaMap := fun s => if s == 0 then some (.val (.int .w64 (ab 0))) else none)
      (fun _ _ _ h => nomatch h) (symBases_agree []) (fun _ _ h => nomatch h)
      (fun slot sv h => by cases slot with | zero => simp at h; subst h; rfl | succ _ => simp at h)
      (rfl : stepFlatOps [] (fun _ => none) (fun s => if s == 0 then some (.val (.int .w64 (ab 0))) else none)
        (ops332.take 8) sargs0.reverse [] = some (_, []))
      symBufsMatch_nil fun m1 hM1 => ?_)
  have hm1 := symBufsMatch_nil_elim hM1; subst hm1
  rw [interpBufMem_arm64_nil, emp_sepConj]
  -- Call 1: memcpy(33664, 34016, 352)
  rw [evalPromotedOps_call, envGetList_map_symVal]
  rw [show List.map (SymVal.eval (symBases [])) (List.map (symEnvGet _) [2, 0, 4]) =
      [.int .w64 (ab 0 + 33664#64), .int .w64 (ab 0 + 34016#64), .int .w64 352#64] by
    dsimp only [ops332, sargs0, List.reverse, List.reverseAux, List.map, symEnvGet]
    simp only [List.getD_cons_zero, List.getD_cons_succ, SymVal.eval, evalCorePureOp, evalBinOp, argAt,
      Val.asInt, ↓reduceDIte, h33664, h34016, h352]]
  have hNW_33664 : (ab 0 + 33664#64).toNat + 352 ≤ 2 ^ 64 := ab_slice_noWrap hAb (by omega)
  have hNW_34016 : (ab 0 + 34016#64).toNat + 352 ≤ 2 ^ 64 := ab_slice_noWrap hAb (by omega)
  refine arm64WpFuncM_call (memcpyFullV4Spec 1 .full tmp33664 ctBytes)
    (F := ptsTo (ab 0 + BitVec.ofNat 64 (24832 + 352 * i)) .full dst352 ∗ F)
    (hCalls.memcpy_ok tmp33664 ctBytes) ?_ (fun rets1 => ?_)
  · simp only [memcpyFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64,
      show (352#64 : BitVec 64).toNat = 352 by decide]
    refine Entails.trans (by sep_perm)
      (sepConj_mono (pure_sepConj_intro_left ⟨hT33, hCtLen, hNW_33664, hNW_34016⟩ (Entails.refl _)) (Entails.refl _))
  · simp only [memcpyFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
    refine Entails.trans (by sep_perm :
      _ ⊢ (⌜rets1 = [.int .w64 (ab 0 + 33664#64)]⌝ ∗
        (ptsTo (ab 0 + 33664#64) .full ctBytes ∗
         ptsTo (ab 0 + 34016#64) .full ctBytes ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (24832 + 352 * i)) .full dst352 ∗ F)))
      (pure_sepConj_elim_left fun hR1 => ?_)
    subst hR1
    refine arm64WpFuncM_preserveLow64_5 hC rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
      fun v8_1 v9_1 v10_1 v11_1 v12_1 hC1 => ?_
    -- Segment 2: ops 14..19
    refine Entails.trans (by rw [interpBufMem_arm64_nil, emp_sepConj]; exact Entails.refl _)
      (arm64WpFuncM_of_stepFlatOps (slices := []) (bases := symBases [])
        (symMap := fun _ => none)
        (allocaMap := fun s => if s == 0 then some (.val (.int .w64 (ab 0))) else none)
        (fun _ _ _ h => nomatch h) (symBases_agree []) (fun _ _ h => nomatch h)
        (fun slot sv h => by cases slot with | zero => simp at h; subst h; rfl | succ _ => simp at h)
        (rfl : stepFlatOps [] (fun _ => none) (fun s => if s == 0 then some (.val (.int .w64 (ab 0))) else none)
          ((ops332.drop 14).take 6)
          (.val (.v128 v12_1) :: .val (.v128 v11_1) :: .val (.v128 v10_1) :: .val (.v128 v9_1) :: .val (.v128 v8_1) ::
           .val (.int .w64 (ab 0 + 33664#64)) :: _) [] = some (_, []))
        symBufsMatch_nil fun m2 hM2 => ?_)
    have hm2 := symBufsMatch_nil_elim hM2; subst hm2
    rw [interpBufMem_arm64_nil, emp_sepConj]
    -- Call 2: memcpy(24832 + 352*i, 33664, 352)
    rw [evalPromotedOps_call, envGetList_map_symVal]
    rw [show List.map (SymVal.eval (symBases [])) (List.map (symEnvGet _) [4, 0, 2]) =
        [.int .w64 (ab 0 + BitVec.ofNat 64 (24832 + 352 * i)), .int .w64 (ab 0 + 33664#64), .int .w64 352#64] by
      dsimp only [ops332, sargs0, List.reverse, List.reverseAux, List.map, symEnvGet]
      simp only [List.getD_cons_zero, List.getD_cons_succ, SymVal.eval, evalCorePureOp, evalBinOp, argAt,
        Val.asInt, ↓reduceDIte, hCtDst, h33664, h352]]
    have hNW_ct : (ab 0 + BitVec.ofNat 64 (24832 + 352 * i)).toNat + 352 ≤ 2 ^ 64 := ab_slice_noWrap hAb (by omega)
    refine arm64WpFuncM_call (memcpyFullV4Spec 1 .full dst352 ctBytes)
      (F := ptsTo (ab 0 + 34016#64) .full ctBytes ∗ F)
      (hCalls.memcpy_ok dst352 ctBytes) ?_ (fun rets2 => ?_)
    · simp only [memcpyFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64,
        show (352#64 : BitVec 64).toNat = 352 by decide]
      refine Entails.trans (by sep_perm)
        (sepConj_mono (pure_sepConj_intro_left ⟨hDstLen, hCtLen, hNW_ct, hNW_33664⟩ (Entails.refl _)) (Entails.refl _))
    · simp only [memcpyFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
      refine Entails.trans (by sep_perm :
        _ ⊢ (⌜rets2 = [.int .w64 (ab 0 + BitVec.ofNat 64 (24832 + 352 * i))]⌝ ∗
          (ptsTo (ab 0 + 33664#64) .full ctBytes ∗
           ptsTo (ab 0 + 34016#64) .full ctBytes ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (24832 + 352 * i)) .full ctBytes ∗ F)))
        (pure_sepConj_elim_left fun hR2 => ?_)
      subst hR2
      refine arm64WpFuncM_preserveLow64_5 hC1 rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
        fun v8_2 v9_2 v10_2 v11_2 v12_2 hC2 => ?_
      -- Segment 3: ops 26..33
      refine Entails.trans (by rw [interpBufMem_arm64_nil, emp_sepConj]; exact Entails.refl _)
        (arm64WpFuncM_of_stepFlatOps (slices := []) (bases := symBases [])
          (symMap := fun _ => none) (allocaMap := fun _ => none)
          (fun _ _ _ h => nomatch h) (symBases_agree []) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
          (rfl : stepFlatOps [] (fun _ => none) (fun _ => none) (ops332.drop 26)
            (.val (.v128 v12_2) :: .val (.v128 v11_2) :: .val (.v128 v10_2) :: .val (.v128 v9_2) :: .val (.v128 v8_2) ::
             .val (.int .w64 (ab 0 + BitVec.ofNat 64 (24832 + 352 * i))) :: _) [] = some (_, []))
          symBufsMatch_nil fun m3 hM3 => ?_)
      have hm3 := symBufsMatch_nil_elim hM3; subst hm3
      rw [interpBufMem_arm64_nil, emp_sepConj]
      simp only [evalPromotedOps, hTerm332, evalPromotedTerm, envGet_map_symVal, envGetList_map_symVal]
      rw [show (symEnvGet _ 0).eval (symBases []) = .bool (!(decide (i = 3))) by
        dsimp only [sargs0, List.reverse, List.reverseAux, symEnvGet]
        simp only [List.getD_cons_zero, List.getD_cons_succ, SymVal.eval, evalCorePureOp, evalBinOp,
          evalCmpPred, argAt, Val.asInt, Val.asBool, ↓reduceDIte, hDone]]
      by_cases hi3 : i = 3
      · simp only [hi3, decide_true, Bool.not_true, Val.asBool, Bool.false_eq_true, ↓reduceIte, arm64WpFuncM_ret]
        rw [show List.map (SymVal.eval (symBases [])) (List.map (symEnvGet _) [48, 43]) =
            [.int .w64 (ab 0 + 12480#64), .int .w64 x29Val] by
          dsimp only [sargs0, List.reverse, List.reverseAux, List.map, symEnvGet]
          simp only [List.getD_cons_zero, List.getD_cons_succ, SymVal.eval]]
        have hEx := hContExit hi3
        subst hi3
        exact hEx
      · simp only [hi3, decide_false, Bool.not_false, Val.asBool, ↓reduceIte, arm64WpFuncM_ret]
        rw [show List.map (SymVal.eval (symBases []))
            (List.map (symEnvGet _) [48, 47, 45, 44, 43, 42, 41, 40, 39, 12, 10, 9, 8, 11]) =
            [ .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64), .int .w64 (BitVec.ofNat 64 (i + 1)),
              .int .w64 (ab 0 + 34016#64), .int .w64 x29Val, .int .w64 (ab 0 + 14576#64),
              .int .w64 (ab 0 + 33136#64), .int .w64 352#64, .int .w64 (ab 0 + 24832#64),
              .v128 v8_2, .v128 v10_2, .v128 v11_2, .v128 v12_2, .v128 v9_2 ] by
          dsimp only [sargs0, List.reverse, List.reverseAux, List.map, symEnvGet]
          simp only [List.getD_cons_zero, List.getD_cons_succ, SymVal.eval]]
        exact hContLoop (by omega) v8_2 v9_2 v10_2 v11_2 v12_2 hC2

private def ser11B330Args (ab : AllocaId → BitVec 64) (x29Val : BitVec 64) (i c : Nat)
    (v8 v9 v10 v11 v12 : BitVec 128) : List Val :=
  [ .int .w64 (BitVec.ofNat 64 (22 * c)),
    .int .w64 (ab 0 + 30576#64 + BitVec.ofNat 64 (32 * c + 16)),
    .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
    .int .w64 (BitVec.ofNat 64 (352 * i)), .int .w64 (BitVec.ofNat 64 (i + 1)),
    .int .w64 (ab 0 + 34016#64), .int .w64 x29Val, .int .w64 (ab 0 + 14576#64),
    .int .w64 (ab 0 + 33136#64), .int .w64 352#64, .int .w64 (ab 0 + 24832#64),
    .v128 v8, .v128 v10, .v128 v11, .v128 v12,
    .v128 (dup4x32 1664#32), .v128 (dup4x32 10321340#32),
    .v128 (dup8x16 3329#16), .v128 (dup4x32 134215680#32),
    .v128 v9 ]

private theorem b330_compress_step_eq (ab : AllocaId → BitVec 64) (x29Val : BitVec 64)
    (i c : Nat) (hc : c < 16) (v8 v9 v10 v11 v12 v0 v1 : BitVec 128) :
    let ops330 := ((mlkemV5KyberDec_l1.blocks[330]?).getD default).ops
    let senvPre : List SymVal :=
      .val (.v128 v1) :: .val (.int .w64 (ab 0 + 30576#64 + BitVec.ofNat 64 (32 * c + 16))) ::
      .val (.int .w64 16#64) :: .val (.v128 v0) ::
      .val (.int .w64 (ab 0 + 30576#64 + BitVec.ofNat 64 (32 * c))) ::
      .val (.int .w64 0xfffffffffffffff0#64) ::
      (ser11B330Args ab x29Val i c v8 v9 v10 v11 v12).reverse.map SymVal.val
    ∃ senv1,
      stepMlKemOpsFast (fun _ => none) (fun _ => none)
        ((ops330.drop 6).take 44) senvPre [] = some (senv1, []) ∧
      (symEnvGet senv1 1).eval (fun _ => 0#64) = .v128 (neonCompress8h 11 v0) ∧
      (symEnvGet senv1 0).eval (fun _ => 0#64) = .v128 (neonCompress8h 11 v1) ∧
      (symEnvGet senv1 30).eval (fun _ => 0#64) = .int .w64 (ab 0 + 30576#64 + BitVec.ofNat 64 (32 * (c + 1) + 16)) ∧
      (symEnvGet senv1 34).eval (fun _ => 0#64) = .bool (decide (c = 15)) ∧
      (symEnvGet senv1 39).eval (fun _ => 0#64) = .int .w64 (BitVec.ofNat 64 (22 * (c + 1))) ∧
      (symEnvGet senv1 41).eval (fun _ => 0#64) = .int .w64 (ab 0 + 34016#64 + BitVec.ofNat 64 (22 * c)) ∧
      senv1.length = 71 ∧
      ([42, 43, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68].map
        (symEnvGet senv1)).map (SymVal.eval (fun _ => 0#64)) =
        [ .v128 0#128, .v128 0#128,
          .v128 v9, .v128 (dup4x32 134215680#32), .v128 (dup8x16 3329#16),
          .v128 (dup4x32 10321340#32), .v128 (dup4x32 1664#32),
          .v128 v12, .v128 v11, .v128 v10, .v128 v8,
          .int .w64 (ab 0 + 24832#64), .int .w64 352#64, .int .w64 (ab 0 + 33136#64),
          .int .w64 (ab 0 + 14576#64), .int .w64 x29Val, .int .w64 (ab 0 + 34016#64),
          .int .w64 (BitVec.ofNat 64 (i + 1)), .int .w64 (BitVec.ofNat 64 (352 * i)),
          .int .w64 (ab 0 + 30576#64), .int .w64 (ab 0 + 12480#64) ] := by
  intro ops330 senvPre
  have hInNext : ab 0 + 30576#64 + BitVec.ofNat 64 (32 * c + 16) + 32#64 =
      ab 0 + 30576#64 + BitVec.ofNat 64 (32 * (c + 1) + 16) := by
    rw [BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, bv64_ofNat_add]
    exact congrArg (fun n => ab 0 + 30576#64 + BitVec.ofNat 64 n) (by omega)
  have hOffNext : BitVec.ofNat 64 (22 * c) + 22#64 = BitVec.ofNat 64 (22 * (c + 1)) := by
    rw [show (22#64 : BitVec 64) = BitVec.ofNat 64 22 from rfl, bv64_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hDone : (BitVec.ofNat 64 (22 * (c + 1)) - 352#64 == 0#64) = decide (c = 15) :=
    (by decide : ∀ j : Fin 16, (BitVec.ofNat 64 (22 * (j.val + 1)) - 352#64 == 0#64) = decide (j.val = 15)) ⟨c, hc⟩
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · dsimp only [ops330, senvPre, ser11B330Args, List.reverse, List.reverseAux, List.map, symEnvGet,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
    exact congrArg Val.v128 (Ntt1024Ser11Aux.ser11_compress_eq v0)
  · dsimp only [ops330, senvPre, ser11B330Args, List.reverse, List.reverseAux, List.map, symEnvGet,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
    exact congrArg Val.v128 (Ntt1024Ser11Aux.ser11_compress_eq v1)
  · dsimp only [ops330, senvPre, ser11B330Args, List.reverse, List.reverseAux, List.map, List.append, symEnvGet,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
    simp only [evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte, hInNext]
  · dsimp only [ops330, senvPre, ser11B330Args, List.reverse, List.reverseAux, List.map, List.append, symEnvGet,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
    simp only [evalCorePureOp, evalBinOp, evalCmpPred, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte, hOffNext, hDone]
  · dsimp only [ops330, senvPre, ser11B330Args, List.reverse, List.reverseAux, List.map, List.append, symEnvGet,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
    simp only [evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte, hOffNext]
  · dsimp only [ops330, senvPre, ser11B330Args, List.reverse, List.reverseAux, List.map, List.append, symEnvGet,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
    simp only [evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte]
  · dsimp only [ops330, senvPre, ser11B330Args, List.reverse, List.reverseAux, List.map, List.append, symEnvGet,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
    rfl

private def lookupSymOv : List (Nat × SymVal) → Nat → Option SymVal
  | [], _ => none
  | (k, v) :: t, i => if k == i then some v else lookupSymOv t i

private def symEnvOfOvs (n : Nat) (ovs : List (Nat × SymVal)) (d : Nat → Val) : List SymVal :=
  List.ofFn (n := n) fun i => (lookupSymOv ovs i.val).getD (.val (d i.val))

private theorem symEnvOfOvs_eval_eq {n : Nat} {ovs : List (Nat × SymVal)} {e : List Val}
    (hLen : e.length = n)
    (hOvs : (ovs.map fun p => envGet e p.1) = ovs.map fun p => p.2.eval (fun _ => 0#64)) :
    (symEnvOfOvs n ovs (envGet e)).map (SymVal.eval (fun _ => 0#64)) = e := by
  have hLook : ∀ l : List (Nat × SymVal),
      (l.map fun p => envGet e p.1) = (l.map fun p => p.2.eval (fun _ => 0#64)) →
      ∀ i, ((lookupSymOv l i).getD (.val (envGet e i))).eval (fun _ => 0#64) = envGet e i := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons hd tl ih =>
        intro hl i
        simp only [List.map_cons, List.cons.injEq] at hl
        simp only [lookupSymOv]
        split
        · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; exact hl.1.symm
        · exact ih hl.2 i
  apply List.ext_getElem
  · simp [symEnvOfOvs, hLen]
  · intro i hi1 hi2
    simp only [symEnvOfOvs, List.getElem_map, List.getElem_ofFn, hLook ovs hOvs i]
    simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]

private def b330MidOvs (c0 c1 : BitVec 128) (dst offNext inNext : BitVec 64) (doneFlag : Bool)
    (ab : AllocaId → BitVec 64) (x29Val : BitVec 64) (i : Nat)
    (v8 v9 v10 v11 v12 : BitVec 128) : List (Nat × SymVal) :=
  [ (0, .val (.v128 c1)), (1, .val (.v128 c0)), (30, .val (.int .w64 inNext)),
    (34, .val (.bool doneFlag)), (39, .val (.int .w64 offNext)), (41, .val (.int .w64 dst)),
    (42, .val (.v128 0#128)), (43, .val (.v128 0#128)),
    (50, .val (.v128 v9)), (51, .val (.v128 (dup4x32 134215680#32))),
    (52, .val (.v128 (dup8x16 3329#16))), (53, .val (.v128 (dup4x32 10321340#32))),
    (54, .val (.v128 (dup4x32 1664#32))), (55, .val (.v128 v12)),
    (56, .val (.v128 v11)), (57, .val (.v128 v10)), (58, .val (.v128 v8)),
    (59, .val (.int .w64 (ab 0 + 24832#64))), (60, .val (.int .w64 352#64)),
    (61, .val (.int .w64 (ab 0 + 33136#64))), (62, .val (.int .w64 (ab 0 + 14576#64))),
    (63, .val (.int .w64 x29Val)), (64, .val (.int .w64 (ab 0 + 34016#64))),
    (65, .val (.int .w64 (BitVec.ofNat 64 (i + 1)))),
    (66, .val (.int .w64 (BitVec.ofNat 64 (352 * i)))),
    (67, .val (.int .w64 (ab 0 + 30576#64))), (68, .val (.int .w64 (ab 0 + 12480#64))) ]

private def b330MidSymEnv (c0 c1 : BitVec 128) (dst offNext inNext : BitVec 64) (doneFlag : Bool)
    (ab : AllocaId → BitVec 64) (x29Val : BitVec 64) (i : Nat)
    (v8 v9 v10 v11 v12 : BitVec 128) (d : Nat → Val) : List SymVal :=
  [ .val (.v128 c1), .val (.v128 c0),
    .val (d 2), .val (d 3), .val (d 4), .val (d 5), .val (d 6), .val (d 7), .val (d 8), .val (d 9),
    .val (d 10), .val (d 11), .val (d 12), .val (d 13), .val (d 14), .val (d 15), .val (d 16), .val (d 17),
    .val (d 18), .val (d 19), .val (d 20), .val (d 21), .val (d 22), .val (d 23), .val (d 24), .val (d 25),
    .val (d 26), .val (d 27), .val (d 28), .val (d 29),
    .val (.int .w64 inNext), .val (d 31), .val (d 32), .val (d 33),
    .val (.bool doneFlag), .val (d 35), .val (d 36), .val (d 37), .val (d 38),
    .val (.int .w64 offNext), .val (d 40), .val (.int .w64 dst),
    .val (.v128 0#128), .val (.v128 0#128),
    .val (d 44), .val (d 45), .val (d 46), .val (d 47), .val (d 48), .val (d 49),
    .val (.v128 v9), .val (.v128 (dup4x32 134215680#32)), .val (.v128 (dup8x16 3329#16)),
    .val (.v128 (dup4x32 10321340#32)), .val (.v128 (dup4x32 1664#32)),
    .val (.v128 v12), .val (.v128 v11), .val (.v128 v10), .val (.v128 v8),
    .val (.int .w64 (ab 0 + 24832#64)), .val (.int .w64 352#64), .val (.int .w64 (ab 0 + 33136#64)),
    .val (.int .w64 (ab 0 + 14576#64)), .val (.int .w64 x29Val), .val (.int .w64 (ab 0 + 34016#64)),
    .val (.int .w64 (BitVec.ofNat 64 (i + 1))), .val (.int .w64 (BitVec.ofNat 64 (352 * i))),
    .val (.int .w64 (ab 0 + 30576#64)), .val (.int .w64 (ab 0 + 12480#64)),
    .val (d 69), .val (d 70) ]

private theorem b330MidSymEnv_eq_ofFn (c0 c1 : BitVec 128) (dst offNext inNext : BitVec 64) (doneFlag : Bool)
    (ab : AllocaId → BitVec 64) (x29Val : BitVec 64) (i : Nat)
    (v8 v9 v10 v11 v12 : BitVec 128) (d : Nat → Val) :
    b330MidSymEnv c0 c1 dst offNext inNext doneFlag ab x29Val i v8 v9 v10 v11 v12 d =
    symEnvOfOvs 71 (b330MidOvs c0 c1 dst offNext inNext doneFlag ab x29Val i v8 v9 v10 v11 v12) d := rfl

private theorem trunc64_and_of_trunc64 {a v : BitVec 128} {k : BitVec 64}
    (h : v.truncate 64 = k) : (a &&& v).truncate 64 = a.truncate 64 &&& k := by
  subst h
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hj, decide_true, Bool.true_and]

private theorem simdUshl4h_of_trunc64 {a v : BitVec 128} {k : BitVec 64}
    (h : v.truncate 64 = k) :
    Ntt768SimdBase.simdUshl4h a v = Ntt768SimdBase.simdUshl4h a (k.zeroExtend 128) := by
  rw [← pack8x16_lane16 (Ntt768SimdBase.simdUshl4h a v),
      ← pack8x16_lane16 (Ntt768SimdBase.simdUshl4h a (k.zeroExtend 128))]
  apply congrArg HookDischarge.CryptoMlKem.Poly.Lane16.pack8x16
  funext i
  simp only [Ntt768SimdBase.lane16_simdUshl4h]
  split
  · rename_i hi
    have hL : lane16 v i = lane16 (k.zeroExtend 128) i := by
      subst h
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [lane16, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hj,
        show 16 * i.val + j < 64 by omega, show 16 * i.val + j < 128 by omega,
        decide_true, Bool.true_and]
    rw [hL]
  · rfl

private theorem simdUshl2s_of_trunc64 {a v : BitVec 128} {k : BitVec 64}
    (h : v.truncate 64 = k) :
    MlKemV5SimdBridgesWave4.simdUshl2s a v = MlKemV5SimdBridgesWave4.simdUshl2s a (k.zeroExtend 128) := by
  rw [← HookDischarge.CryptoMlKem.Poly.Lane16.pack4x32_lane32 (MlKemV5SimdBridgesWave4.simdUshl2s a v),
      ← HookDischarge.CryptoMlKem.Poly.Lane16.pack4x32_lane32 (MlKemV5SimdBridgesWave4.simdUshl2s a (k.zeroExtend 128))]
  apply congrArg HookDischarge.CryptoMlKem.Poly.Lane16.pack4x32
  funext i
  simp only [MlKemV5SimdBridgesWave4.lane32_simdUshl2s]
  split
  · rename_i hi
    have hL : HookDischarge.CryptoMlKem.Poly.Lane16.lane32 v i =
        HookDischarge.CryptoMlKem.Poly.Lane16.lane32 (k.zeroExtend 128) i := by
      subst h
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [HookDischarge.CryptoMlKem.Poly.Lane16.lane32, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_setWidth, hj, show 32 * i.val + j < 64 by omega,
        show 32 * i.val + j < 128 by omega, decide_true, Bool.true_and]
    rw [hL]
  · rfl

private theorem eq_of_lane8 {a b : BitVec 128}
    (h : ∀ i : Fin 16, HookDischarge.CryptoMlKem.Poly.Lane16.lane8 a i =
      HookDischarge.CryptoMlKem.Poly.Lane16.lane8 b i) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro idx hidx
  have hi := congrArg (fun x => x.getLsbD (idx % 8)) (h ⟨idx / 8, by omega⟩)
  simp only [HookDischarge.CryptoMlKem.Poly.Lane16.lane8, BitVec.getLsbD_extractLsb',
    show idx % 8 < 8 by omega, decide_true, Bool.true_and] at hi
  simpa [show 8 * (idx / 8) + idx % 8 = idx by omega] using hi

private theorem simdUshl8b_of_trunc64 {a v : BitVec 128} {k : BitVec 64}
    (h : v.truncate 64 = k) :
    MlKemV5SimdBridgesWave4.simdUshl8b a v = MlKemV5SimdBridgesWave4.simdUshl8b a (k.zeroExtend 128) := by
  apply eq_of_lane8
  intro i
  simp only [MlKemV5SimdBridgesWave4.lane8_simdUshl8b]
  split
  · rename_i hi
    have hL : HookDischarge.CryptoMlKem.Poly.Lane16.lane8 v i =
        HookDischarge.CryptoMlKem.Poly.Lane16.lane8 (k.zeroExtend 128) i := by
      subst h
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [HookDischarge.CryptoMlKem.Poly.Lane16.lane8, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_setWidth, hj, show 8 * i.val + j < 64 by omega,
        show 8 * i.val + j < 128 by omega, decide_true, Bool.true_and]
    rw [hL]
  · rfl

private theorem trunc64_zext128_trunc64 (x : BitVec 128) :
    ((x.truncate 64).zeroExtend 128).truncate 64 = x.truncate 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_setWidth, hj, show j < 128 by omega, decide_true, Bool.true_and]

private inductive BitSrc where
  | zero
  | one
  | in0 (i : Nat)
  | in1 (i : Nat)
  | ambig
  deriving DecidableEq

private def BitSrc.eval (c0 c1 : BitVec 128) : BitSrc → Bool
  | .zero => false
  | .one => true
  | .in0 i => c0.getLsbD i
  | .in1 i => c1.getLsbD i
  | .ambig => false

private def BitSrc.ok (s : BitSrc) (c0 c1 : BitVec 128) (b : Bool) : Prop :=
  s = .ambig ∨ b = s.eval c0 c1

private def BitSrc.not : BitSrc → BitSrc
  | .zero => .one
  | .one => .zero
  | _ => .ambig

private def BitSrc.and : BitSrc → BitSrc → BitSrc
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, b => b
  | a, .one => a
  | a, b => if a == b then a else .ambig

private def BitSrc.or : BitSrc → BitSrc → BitSrc
  | .zero, b => b
  | a, .zero => a
  | .one, _ => .one
  | _, .one => .one
  | a, b => if a == b then a else .ambig

private theorem BitSrc.not_ok {s : BitSrc} {c0 c1 : BitVec 128} {b : Bool}
    (h : s.ok c0 c1 b) : s.not.ok c0 c1 (!b) := by
  rcases h with rfl | h
  · left; rfl
  · cases s with
    | zero | one => right; simp [BitSrc.not, BitSrc.eval] at h ⊢; simp [h]
    | in0 _ | in1 _ | ambig => left; rfl

private theorem BitSrc.and_ok {s1 s2 : BitSrc} {c0 c1 : BitVec 128} {b1 b2 : Bool}
    (h1 : s1.ok c0 c1 b1) (h2 : s2.ok c0 c1 b2) : (s1.and s2).ok c0 c1 (b1 && b2) := by
  rcases h1 with rfl | h1
  · cases s2 with
    | zero =>
      rcases h2 with h2 | h2
      · cases h2
      · exact Or.inr (by simp [BitSrc.and, BitSrc.eval] at h2 ⊢; simp [h2])
    | one | in0 _ | in1 _ | ambig => exact Or.inl rfl
  · rcases h2 with rfl | h2
    · cases s1 with
      | zero => exact Or.inr (by simp [BitSrc.and, BitSrc.eval] at h1 ⊢; simp [h1])
      | one | in0 _ | in1 _ | ambig => exact Or.inl rfl
    · subst h1; subst h2
      cases s1 <;> cases s2 <;> simp only [BitSrc.and, BitSrc.ok]
      all_goals
        first
        | exact Or.inl rfl
        | (split
           · rename_i heq; simp only [beq_iff_eq] at heq; cases heq
             exact Or.inr (by simp [BitSrc.eval])
           · exact Or.inl rfl)
        | exact Or.inr (by simp [BitSrc.eval])

private theorem BitSrc.or_ok {s1 s2 : BitSrc} {c0 c1 : BitVec 128} {b1 b2 : Bool}
    (h1 : s1.ok c0 c1 b1) (h2 : s2.ok c0 c1 b2) : (s1.or s2).ok c0 c1 (b1 || b2) := by
  rcases h1 with rfl | h1
  · cases s2 with
    | one =>
      rcases h2 with h2 | h2
      · cases h2
      · exact Or.inr (by simp [BitSrc.or, BitSrc.eval] at h2 ⊢; simp [h2])
    | zero | in0 _ | in1 _ | ambig => exact Or.inl rfl
  · rcases h2 with rfl | h2
    · cases s1 with
      | one => exact Or.inr (by simp [BitSrc.or, BitSrc.eval] at h1 ⊢; simp [h1])
      | zero | in0 _ | in1 _ | ambig => exact Or.inl rfl
    · subst h1; subst h2
      cases s1 <;> cases s2 <;> simp only [BitSrc.or, BitSrc.ok]
      all_goals
        first
        | exact Or.inl rfl
        | (split
           · rename_i heq; simp only [beq_iff_eq] at heq; cases heq
             exact Or.inr (by simp [BitSrc.eval])
           · exact Or.inl rfl)
        | exact Or.inr (by simp [BitSrc.eval])

private inductive BvE : Nat → Type where
  | var0 : BvE 128
  | var1 : BvE 128
  | const (w n : Nat) : BvE w
  | not {w} : BvE w → BvE w
  | and {w} : BvE w → BvE w → BvE w
  | or {w} : BvE w → BvE w → BvE w
  | shl {w} : BvE w → Nat → BvE w
  | shr {w} : BvE w → Nat → BvE w
  | setW {w} (w' : Nat) : BvE w → BvE w'
  | ext {w} (s w' : Nat) : BvE w → BvE w'
  | append {w1 w2} : BvE w1 → BvE w2 → BvE (w1 + w2)

private def BvE.eval (c0 c1 : BitVec 128) : {w : Nat} → BvE w → BitVec w
  | _, .var0 => c0
  | _, .var1 => c1
  | _, .const w n => BitVec.ofNat w n
  | _, .not a => ~~~(a.eval c0 c1)
  | _, .and a b => a.eval c0 c1 &&& b.eval c0 c1
  | _, .or a b => a.eval c0 c1 ||| b.eval c0 c1
  | _, .shl a n => a.eval c0 c1 <<< n
  | _, .shr a n => a.eval c0 c1 >>> n
  | _, .setW w' a => BitVec.setWidth w' (a.eval c0 c1)
  | _, .ext s w' a => BitVec.extractLsb' s w' (a.eval c0 c1)
  | _, .append a b => a.eval c0 c1 ++ b.eval c0 c1

private def BvE.evalBit : {w : Nat} → BvE w → Nat → BitSrc
  | _, .var0, k => if k < 128 then .in0 k else .zero
  | _, .var1, k => if k < 128 then .in1 k else .zero
  | _, .const w n, k => if k < w then if (n / 2 ^ k) % 2 == 1 then .one else .zero else .zero
  | w, .not a, k => if k < w then (a.evalBit k).not else .zero
  | _, .and a b, k =>
      match b.evalBit k with
      | .zero => .zero
      | sb =>
        match a.evalBit k with
        | .zero => .zero
        | sa => sa.and sb
  | _, .or a b, k => (a.evalBit k).or (b.evalBit k)
  | w, .shl a n, k => if k < w && n ≤ k then a.evalBit (k - n) else .zero
  | w, .shr a n, k => if k + n < w then a.evalBit (n + k) else .zero
  | _, .setW w' a, k => if k < w' then a.evalBit k else .zero
  | _, .ext s w' a, k => if k < w' then a.evalBit (s + k) else .zero
  | _, .append (w2 := w2) a b, k => if k < w2 then b.evalBit k else a.evalBit (k - w2)

private theorem BvE.evalBit_ok (c0 c1 : BitVec 128) :
    ∀ {w : Nat} (e : BvE w) (k : Nat), (e.evalBit k).ok c0 c1 ((e.eval c0 c1).getLsbD k)
  | _, .var0, k => by
    dsimp only [BvE.evalBit, BvE.eval]
    by_cases hk : k < 128
    · right; simp [hk, BitSrc.eval]
    · right; simp [hk, BitSrc.eval, BitVec.getLsbD_of_ge c0 k (by omega)]
  | _, .var1, k => by
    dsimp only [BvE.evalBit, BvE.eval]
    by_cases hk : k < 128
    · right; simp [hk, BitSrc.eval]
    · right; simp [hk, BitSrc.eval, BitVec.getLsbD_of_ge c1 k (by omega)]
  | _, .const w n, k => by
    dsimp only [BvE.evalBit, BvE.eval]
    rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
    by_cases hk : k < w
    · by_cases hb : (n / 2 ^ k) % 2 = 1
      · right; simp [hk, hb, BitSrc.eval]
      · right; simp [hk, hb, BitSrc.eval]
    · right; simp [hk, BitSrc.eval]
  | w, .not a, k => by
    dsimp only [BvE.evalBit, BvE.eval]
    rw [BitVec.getLsbD_not]
    by_cases hk : k < w
    · simp only [hk, ↓reduceIte, decide_true, Bool.true_and]
      exact BitSrc.not_ok (BvE.evalBit_ok c0 c1 a k)
    · right; simp [hk, BitSrc.eval]
  | _, .and a b, k => by
    dsimp only [BvE.evalBit, BvE.eval]
    rw [BitVec.getLsbD_and]
    have hcomb := BitSrc.and_ok (BvE.evalBit_ok c0 c1 a k) (BvE.evalBit_ok c0 c1 b k)
    cases hsb : b.evalBit k <;> cases hsa : a.evalBit k <;>
      rw [hsb, hsa] at hcomb <;> exact hcomb
  | _, .or a b, k => by
    dsimp only [BvE.evalBit, BvE.eval]
    rw [BitVec.getLsbD_or]
    exact BitSrc.or_ok (BvE.evalBit_ok c0 c1 a k) (BvE.evalBit_ok c0 c1 b k)
  | w, .shl a n, k => by
    dsimp only [BvE.evalBit, BvE.eval]
    rw [BitVec.getLsbD_shiftLeft]
    by_cases h1 : k < w
    · by_cases h2 : n ≤ k
      · simp only [h1, h2, decide_true, Bool.and_self, ↓reduceIte, Bool.true_and,
          show ¬(k < n) by omega, decide_false, Bool.not_false]
        exact BvE.evalBit_ok c0 c1 a (k - n)
      · right; simp [h1, h2, show k < n by omega, BitSrc.eval]
    · right; simp [h1, BitSrc.eval]
  | w, .shr a n, k => by
    dsimp only [BvE.evalBit, BvE.eval]
    rw [BitVec.getLsbD_ushiftRight]
    by_cases h1 : k + n < w
    · simp only [h1, ↓reduceIte]
      exact BvE.evalBit_ok c0 c1 a (n + k)
    · right
      simp only [h1, ↓reduceIte, BitSrc.eval]
      exact BitVec.getLsbD_of_ge (a.eval c0 c1) (n + k) (by omega)
  | _, .setW w' a, k => by
    dsimp only [BvE.evalBit, BvE.eval]
    rw [BitVec.getLsbD_setWidth]
    by_cases hk : k < w'
    · simp only [hk, ↓reduceIte, decide_true, Bool.true_and]
      exact BvE.evalBit_ok c0 c1 a k
    · right; simp [hk, BitSrc.eval]
  | _, .ext s w' a, k => by
    dsimp only [BvE.evalBit, BvE.eval]
    rw [BitVec.getLsbD_extractLsb']
    by_cases hk : k < w'
    · simp only [hk, ↓reduceIte, decide_true, Bool.true_and]
      exact BvE.evalBit_ok c0 c1 a (s + k)
    · right; simp [hk, BitSrc.eval]
  | _, .append (w2 := w2) a b, k => by
    dsimp only [BvE.evalBit, BvE.eval]
    rw [BitVec.getLsbD_append]
    by_cases hk : k < w2
    · simp only [hk, ↓reduceIte]; exact BvE.evalBit_ok c0 c1 b k
    · simp only [hk, ↓reduceIte]; exact BvE.evalBit_ok c0 c1 a (k - w2)

private def BvE.eqCheck {w : Nat} (e1 e2 : BvE w) : Bool :=
  (List.range w).all fun k =>
    let s1 := e1.evalBit k
    let s2 := e2.evalBit k
    s1 != .ambig && s1 == s2

private theorem BvE.eq_of_eqCheck {w : Nat} (e1 e2 : BvE w) (h : BvE.eqCheck e1 e2 = true)
    (c0 c1 : BitVec 128) : e1.eval c0 c1 = e2.eval c0 c1 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BvE.eqCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    bne_iff_ne, beq_iff_eq] at h
  obtain ⟨hne, heq⟩ := h k hk
  have h1 := BvE.evalBit_ok c0 c1 e1 k
  have h2 := BvE.evalBit_ok c0 c1 e2 k
  rcases h1 with h1 | h1
  · exact (hne h1).elim
  · rcases h2 with h2 | h2
    · exact (hne (heq.trans h2)).elim
    · rw [h1, h2, heq]

section ReifyBvE
open Lean Meta Elab Tactic

private meta partial def getNatLit? (e : Expr) : Option Nat :=
  match e.cleanupAnnotations with
  | .lit (.natVal n) => some n
  | e =>
    if e.isConstOf ``Nat.zero then some 0
    else if e.isAppOfArity ``Nat.succ 1 then (getNatLit? e.appArg!).map (· + 1)
    else if e.isAppOfArity ``OfNat.ofNat 3 then getNatLit? (e.getArg! 1)
    else none

private meta def getNatLitWhnf? (e : Expr) : MetaM (Option Nat) := do
  if let some n := getNatLit? e then return some n
  return getNatLit? (← whnf e)

private meta def evalClosedBv? (e : Expr) : MetaM (Option (Nat × Expr)) := do
  let ty ← whnf (← inferType e)
  if !ty.isAppOfArity ``BitVec 1 then return none
  let some w ← getNatLitWhnf? (ty.getArg! 0) | return none
  let v ← whnf e
  if v.isAppOfArity ``BitVec.ofFin 2 then
    let finE ← whnf (v.getArg! 1)
    if finE.isAppOfArity ``Fin.mk 3 then
      if let some n ← getNatLitWhnf? (finE.getArg! 1) then
        return some (w, mkApp2 (mkConst ``BvE.const) (mkNatLit w) (mkNatLit n))
  if v.isAppOfArity ``BitVec.ofNat 2 then
    if let some n ← getNatLitWhnf? (v.getArg! 1) then
      return some (w, mkApp2 (mkConst ``BvE.const) (mkNatLit w) (mkNatLit n))
  return none

private meta partial def reifyBvE (c0 c1 : Expr) (e : Expr) :
    StateT (Std.HashMap Expr (Nat × Expr)) MetaM (Nat × Expr) := do
  let e := e.cleanupAnnotations
  if let some hit := (← get).get? e then return hit
  let save (w : Nat) (ast : Expr) : StateT (Std.HashMap Expr (Nat × Expr)) MetaM (Nat × Expr) := do
    modify (·.insert e (w, ast))
    return (w, ast)
  if e == c0 then return ← save 128 (mkConst ``BvE.var0)
  if e == c1 then return ← save 128 (mkConst ``BvE.var1)
  if !e.hasFVar then
    if let some (w, ast) ← evalClosedBv? e then
      return ← save w ast
  if e.isLet then
    let (w, ast) ← reifyBvE c0 c1 (e.letBody!.instantiate1 e.letValue!)
    return ← save w ast
  if e.isAppOfArity ``BitVec.ofNat 2 then
    if let (some w, some n) := (← getNatLitWhnf? (e.getArg! 0), ← getNatLitWhnf? (e.getArg! 1)) then
      return ← save w (mkApp2 (mkConst ``BvE.const) (mkNatLit w) (mkNatLit n))
  if e.isAppOfArity ``OfNat.ofNat 3 then
    let ty := (e.getArg! 0).cleanupAnnotations
    if ty.isAppOfArity ``BitVec 1 then
      if let (some w, some n) := (← getNatLitWhnf? (ty.getArg! 0), ← getNatLitWhnf? (e.getArg! 1)) then
        return ← save w (mkApp2 (mkConst ``BvE.const) (mkNatLit w) (mkNatLit n))
  if e.isAppOfArity ``Complement.complement 3 || e.isAppOfArity ``BitVec.not 2 then
    let arg := if e.isAppOfArity ``Complement.complement 3 then e.getArg! 2 else e.getArg! 1
    let (w, a) ← reifyBvE c0 c1 arg
    return ← save w (mkApp2 (mkConst ``BvE.not) (mkNatLit w) a)
  if e.isAppOfArity ``HAnd.hAnd 6 || e.isAppOfArity ``BitVec.and 3 then
    let (aE, bE) := if e.isAppOfArity ``HAnd.hAnd 6 then (e.getArg! 4, e.getArg! 5) else (e.getArg! 1, e.getArg! 2)
    let (w, a) ← reifyBvE c0 c1 aE
    let (_, b) ← reifyBvE c0 c1 bE
    return ← save w (mkApp3 (mkConst ``BvE.and) (mkNatLit w) a b)
  if e.isAppOfArity ``HOr.hOr 6 || e.isAppOfArity ``BitVec.or 3 then
    let (aE, bE) := if e.isAppOfArity ``HOr.hOr 6 then (e.getArg! 4, e.getArg! 5) else (e.getArg! 1, e.getArg! 2)
    let (w, a) ← reifyBvE c0 c1 aE
    let (_, b) ← reifyBvE c0 c1 bE
    return ← save w (mkApp3 (mkConst ``BvE.or) (mkNatLit w) a b)
  if e.isAppOfArity ``HShiftLeft.hShiftLeft 6 || e.isAppOfArity ``BitVec.shiftLeft 3 then
    let (aE, nE) := if e.isAppOfArity ``HShiftLeft.hShiftLeft 6 then (e.getArg! 4, e.getArg! 5) else (e.getArg! 1, e.getArg! 2)
    let (w, a) ← reifyBvE c0 c1 aE
    let some n ← getNatLitWhnf? nE | throwError "reifyBvE: non-nat shl {nE}"
    return ← save w (mkApp3 (mkConst ``BvE.shl) (mkNatLit w) a (mkNatLit n))
  if e.isAppOfArity ``HShiftRight.hShiftRight 6 || e.isAppOfArity ``BitVec.ushiftRight 3 then
    let (aE, nE) := if e.isAppOfArity ``HShiftRight.hShiftRight 6 then (e.getArg! 4, e.getArg! 5) else (e.getArg! 1, e.getArg! 2)
    let (w, a) ← reifyBvE c0 c1 aE
    let some n ← getNatLitWhnf? nE | throwError "reifyBvE: non-nat shr {nE}"
    return ← save w (mkApp3 (mkConst ``BvE.shr) (mkNatLit w) a (mkNatLit n))
  if e.isAppOfArity ``HAppend.hAppend 6 || e.isAppOfArity ``BitVec.append 4 then
    let (aE, bE) := if e.isAppOfArity ``HAppend.hAppend 6 then (e.getArg! 4, e.getArg! 5) else (e.getArg! 2, e.getArg! 3)
    let (w1, a) ← reifyBvE c0 c1 aE
    let (w2, b) ← reifyBvE c0 c1 bE
    return ← save (w1 + w2) (mkApp4 (mkConst ``BvE.append) (mkNatLit w1) (mkNatLit w2) a b)
  if e.isAppOfArity ``BitVec.setWidth 3 || e.isAppOfArity ``BitVec.truncate 3 ||
     e.isAppOfArity ``BitVec.zeroExtend 3 then
    let some w' ← getNatLitWhnf? (e.getArg! 1) | throwError "reifyBvE: non-nat setW {e.getArg! 1}"
    let (w, a) ← reifyBvE c0 c1 (e.getArg! 2)
    return ← save w' (mkApp3 (mkConst ``BvE.setW) (mkNatLit w) (mkNatLit w') a)
  if e.isAppOfArity ``BitVec.extractLsb' 4 then
    let some s ← getNatLitWhnf? (e.getArg! 1) | throwError "reifyBvE: non-nat ext s {e.getArg! 1}"
    let some w' ← getNatLitWhnf? (e.getArg! 2) | throwError "reifyBvE: non-nat ext w' {e.getArg! 2}"
    let (w, a) ← reifyBvE c0 c1 (e.getArg! 3)
    return ← save w' (mkApp4 (mkConst ``BvE.ext) (mkNatLit w) (mkNatLit s) (mkNatLit w') a)
  if e.isAppOfArity ``ite 5 then
    let dec ← whnf (e.getArg! 2)
    if dec.isAppOfArity ``Decidable.isTrue 2 then
      let (w, ast) ← reifyBvE c0 c1 (e.getArg! 3); return ← save w ast
    if dec.isAppOfArity ``Decidable.isFalse 2 then
      let (w, ast) ← reifyBvE c0 c1 (e.getArg! 4); return ← save w ast
  if e.isAppOfArity ``dite 5 then
    let dec ← whnf (e.getArg! 2)
    if dec.isAppOfArity ``Decidable.isTrue 2 then
      let (w, ast) ← reifyBvE c0 c1 (Expr.app (e.getArg! 3) (dec.getArg! 1)); return ← save w ast
    if dec.isAppOfArity ``Decidable.isFalse 2 then
      let (w, ast) ← reifyBvE c0 c1 (Expr.app (e.getArg! 4) (dec.getArg! 1)); return ← save w ast
  let e1 ← whnfCore e
  if e1 != e then
    let (w, ast) ← reifyBvE c0 c1 e1; return ← save w ast
  if let some e2 ← unfoldDefinition? e then
    if e2 != e then
      let (w, ast) ← reifyBvE c0 c1 e2; return ← save w ast
  throwError "reifyBvE: unsupported expr {e}"

end ReifyBvE

local syntax (name := bvRouteTac) "bv_route " ident ident : tactic

open Lean Meta Elab Tactic in
@[local tactic bvRouteTac]
private meta def evalBvRoute : Tactic
  | `(tactic| bv_route $c0Id:ident $c1Id:ident) => withMainContext do
    let c0 ← getFVarFromUserName c0Id.getId
    let c1 ← getFVarFromUserName c1Id.getId
    let g ← getMainGoal
    let gTy ← instantiateMVars (← g.getType)
    let some (eqTy, lhs, rhs) := gTy.eq? | throwError "bv_route: expected equality"
    let eqTyW ← whnf eqTy
    if !eqTyW.isAppOfArity ``BitVec 1 then throwError "bv_route: expected BitVec equality, got {eqTyW}"
    let some w ← getNatLitWhnf? (eqTyW.getArg! 0) | throwError "bv_route: non-literal width"
    let ((lhsAst, rhsAst), _) ← (do
      let (_, l) ← reifyBvE c0 c1 lhs
      let (_, r) ← reifyBvE c0 c1 rhs
      return (l, r)).run {}
    let checkE := mkApp3 (mkConst ``BvE.eqCheck) (mkNatLit w) lhsAst rhsAst
    let hCheck ← mkFreshExprSyntheticOpaqueMVar
      (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) checkE (mkConst ``Bool.true))
    let pf := mkApp6 (mkConst ``BvE.eq_of_eqCheck) (mkNatLit w) lhsAst rhsAst hCheck c0 c1
    g.assign pf
    setGoals [hCheck.mvarId!]
  | _ => throwUnsupportedSyntax

private theorem ser11_w64_helper (c : BitVec 128) (other : BitVec 128)
    (hc : c &&& dup8x16 0x07ff#16 = c) :
    (MlKemV5SimdBridgesWave4.simdUshl8b
      (HookDischarge.CryptoMlKem.Poly.Lane16.pack4x32 fun i =>
        if ↑i = 0 then
          HookDischarge.CryptoMlKem.Poly.Lane16.lane32
            (BitVec.zeroExtend 128
              (BitVec.truncate 64
                (HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip1_8h
                  (Ntt768SimdBase.simdIns8 (0#128) 1 (BitVec.truncate 8 (BitVec.zeroExtend 64 (lane16 c 1))))
                  (Ntt768SimdBase.simdIns8
                    (MlKemV5SimdBridgesWave4.simdUshl2s
                      (BitVec.zeroExtend 128
                        (BitVec.truncate 64
                            (HookDischarge.CryptoMlKem.Poly.Lane16.pack4x32 fun i =>
                              if ↑i < 2 then BitVec.truncate 32 (BitVec.zeroExtend 64 (lane16 c 2))
                              else 0#32) &&& 0x0000ffff0000ffff#64))
                      ((0xfffffffe00000000#64 : BitVec 64).zeroExtend 128))
                    1
                    (HookDischarge.CryptoMlKem.Poly.Lane16.lane8
                      (MlKemV5SimdBridgesWave4.simdUshl2s
                        (BitVec.zeroExtend 128
                          (BitVec.truncate 64
                              (HookDischarge.CryptoMlKem.Poly.Lane16.pack4x32 fun i =>
                                if ↑i < 2 then BitVec.truncate 32 (BitVec.zeroExtend 64 (lane16 c 2))
                                else 0#32) &&& 0x0000ffff0000ffff#64))
                        ((0xfffffffe00000000#64 : BitVec 64).zeroExtend 128))
                      4)))))
            0
        else if ↑i = 1 then
          HookDischarge.CryptoMlKem.Poly.Lane16.lane32
            (HookDischarge.CryptoMlKem.Poly.Lane16.pack16x8 fun i =>
              if h : ↑i < 4 then
                HookDischarge.CryptoMlKem.Poly.Lane16.lane8
                  (Ntt768SimdBase.simdUshl4h
                    (Ntt768SimdBase.simdIns16
                      (BitVec.zeroExtend 128
                        (BitVec.truncate 64
                          (HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip1_8h
                            (HookDischarge.CryptoMlKem.Poly.SimdOps.simdExt16b c c 8)
                            (HookDischarge.CryptoMlKem.Poly.SimdOps.simdExt16b c c 8))))
                      0 (lane16 c 3))
                    ((0xffff000000000000#64 : BitVec 64).zeroExtend 128))
                  ⟨2 * ↑i, by omega⟩
              else if h2 : ↑i < 8 then
                HookDischarge.CryptoMlKem.Poly.Lane16.lane8 other ⟨2 * (↑i - 4), by omega⟩
              else 0#8)
            0
        else 0#32)
      ((0x0007040100060300#64 : BitVec 64).zeroExtend 128) |||
    Ntt768SimdBase.simdIns8
      (bvInsertBits 32 16
        (Ntt768SimdBase.simdIns8
          (bvInsertBits 0 16 0#128 c)
          2
          (BitVec.truncate 8
            (BitVec.zeroExtend 64
              ((BitVec.truncate 32 (BitVec.zeroExtend 64 (lane16 c 1)) >>> 5) &&& 63#32))))
        (Ntt768SimdBase.simdIns8
          (MlKemV5SimdBridgesWave4.simdUshl2s
            (BitVec.zeroExtend 128
              ((Ntt768SimdBase.simdIns16
                  (HookDischarge.CryptoMlKem.Poly.Lane16.pack4x32 fun i =>
                    if ↑i < 2 then BitVec.truncate 32 (BitVec.zeroExtend 64 (lane16 c 2)) else 0#32)
                  2 (lane16 c 3)).truncate 64 &&& 0x0000ffff0000ffff#64))
            ((0xfffffff9fffffff6#64 : BitVec 64).zeroExtend 128))
          1
          (HookDischarge.CryptoMlKem.Poly.Lane16.lane8
            (MlKemV5SimdBridgesWave4.simdUshl2s
              (BitVec.zeroExtend 128
                ((Ntt768SimdBase.simdIns16
                    (HookDischarge.CryptoMlKem.Poly.Lane16.pack4x32 fun i =>
                      if ↑i < 2 then BitVec.truncate 32 (BitVec.zeroExtend 64 (lane16 c 2)) else 0#32)
                    2 (lane16 c 3)).truncate 64 &&& 0x0000ffff0000ffff#64))
              ((0xfffffff9fffffff6#64 : BitVec 64).zeroExtend 128))
            4)))
      6
      (BitVec.truncate 8
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (lane16 c 4)) >>> 4)))).truncate 64 =
    word64OfBytesLE (HookDischarge.CryptoMlKem.Poly.Serialize.EncodeMid.neonSerialize11Half c) 0 := by
  rw [← hc]
  bv_route c other; decide +kernel

private theorem b330_b331_pack_step_eq (c0 c1 : BitVec 128) (dst offNext inNext : BitVec 64) (doneFlag : Bool)
    (ab : AllocaId → BitVec 64) (x29Val : BitVec 64) (i : Nat)
    (v8 v9 v10 v11 v12 : BitVec 128) (d : Nat → Val)
    (hC : ser11ConstsOk v8 v9 v10 v11 v12)
    (hc0 : c0 &&& dup8x16 0x07ff#16 = c0) (hc1 : c1 &&& dup8x16 0x07ff#16 = c1) :
    let ops330 := ((mlkemV5KyberDec_l1.blocks[330]?).getD default).ops
    let ops331 := ((mlkemV5KyberDec_l1.blocks[331]?).getD default).ops
    let senv0 := b330MidSymEnv c0 c1 dst offNext inNext doneFlag ab x29Val i v8 v9 v10 v11 v12 d
    ∃ sA s1 s2 s3 s4 s5 s6 s7 s8 s9,
      stepMlKemOpsFast (fun _ => none) (fun _ => none) (ops330.drop 50) senv0 [] = some (sA, []) ∧
      let a331 := ([11, 7, 78, 69, 27, 107, 106, 105, 104, 103, 102, 39, 40, 3, 101, 100, 99, 98, 97,
        23, 4, 2, 1, 24, 6, 96, 95, 94, 81, 0, 5, 93, 92, 91, 90, 89, 73, 36, 32, 31, 19, 30, 29, 80, 15].map
        (symEnvGet sA)).reverse
      stepMlKemOpsFast (fun _ => none) (fun _ => none) (ops331.take 48) a331 [] = some (s1, []) ∧
      stepMlKemOpsFast (fun _ => none) (fun _ => none) ((ops331.drop 49).take 5) s1 [] = some (s2, []) ∧
      stepMlKemOpsFast (fun _ => none) (fun _ => none) ((ops331.drop 55).take 16) s2 [] = some (s3, []) ∧
      stepMlKemOpsFast (fun _ => none) (fun _ => none) ((ops331.drop 72).take 15) s3 [] = some (s4, []) ∧
      stepMlKemOpsFast (fun _ => none) (fun _ => none) ((ops331.drop 88).take 9) s4 [] = some (s5, []) ∧
      stepMlKemOpsFast (fun _ => none) (fun _ => none) ((ops331.drop 98).take 11) s5 [] = some (s6, []) ∧
      stepMlKemOpsFast (fun _ => none) (fun _ => none) ((ops331.drop 110).take 5) s6 [] = some (s7, []) ∧
      stepMlKemOpsFast (fun _ => none) (fun _ => none) ((ops331.drop 116).take 1) s7 [] = some (s8, []) ∧
      stepMlKemOpsFast (fun _ => none) (fun _ => none) (ops331.drop 118) s8 [] = some (s9, []) ∧
      -- 8 store addresses
      (symEnvGet s1 1).eval (fun _ => 0#64) = .int .w64 (dst + 8#64) ∧
      (symEnvGet s2 1).eval (fun _ => 0#64) = .int .w64 (dst + 19#64) ∧
      (symEnvGet s3 1).eval (fun _ => 0#64) = .int .w64 (dst + 10#64) ∧
      (symEnvGet s4 1).eval (fun _ => 0#64) = .int .w64 (dst + 20#64) ∧
      (symEnvGet s5 1).eval (fun _ => 0#64) = .int .w64 (dst + 21#64) ∧
      (symEnvGet s6 1).eval (fun _ => 0#64) = .int .w64 (dst + 9#64) ∧
      (symEnvGet s7 1).eval (fun _ => 0#64) = .int .w64 (dst + 11#64) ∧
      (symEnvGet s8 111).eval (fun _ => 0#64) = .int .w64 dst ∧
      -- branch condition & args
      (symEnvGet s9 0).eval (fun _ => 0#64) = .bool (!doneFlag) ∧
      ([153, 152, 150, 149, 148, 147, 146, 145, 141, 140, 139, 138, 137, 130, 129, 128, 124, 123, 122, 121, 120].map
        (symEnvGet s9)).map (SymVal.eval (fun _ => 0#64)) =
        [ .int .w64 offNext, .int .w64 inNext,
          .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
          .int .w64 (BitVec.ofNat 64 (352 * i)), .int .w64 (BitVec.ofNat 64 (i + 1)),
          .int .w64 (ab 0 + 34016#64), .int .w64 x29Val, .int .w64 (ab 0 + 14576#64),
          .int .w64 (ab 0 + 33136#64), .int .w64 352#64, .int .w64 (ab 0 + 24832#64),
          .v128 v8, .v128 v10, .v128 v11, .v128 v12,
          .v128 (dup4x32 1664#32), .v128 (dup4x32 10321340#32),
          .v128 (dup8x16 3329#16), .v128 (dup4x32 134215680#32),
          .v128 v9 ] ∧
      ([150, 149, 148, 147, 146, 145, 141, 140, 139, 138, 137, 130, 129, 128, 120].map
        (symEnvGet s9)).map (SymVal.eval (fun _ => 0#64)) =
        [ .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
          .int .w64 (BitVec.ofNat 64 (352 * i)), .int .w64 (BitVec.ofNat 64 (i + 1)),
          .int .w64 (ab 0 + 34016#64), .int .w64 x29Val, .int .w64 (ab 0 + 14576#64),
          .int .w64 (ab 0 + 33136#64), .int .w64 352#64, .int .w64 (ab 0 + 24832#64),
          .v128 v8, .v128 v10, .v128 v11, .v128 v12, .v128 v9 ] ∧
      -- 8 stored values
      (symEnvGet s1 0).eval (fun _ => 0#64) = .int .w8 ((HookDischarge.CryptoMlKem.Poly.Serialize.EncodeMid.neonSerialize11Half c0).getD 8 0#8) ∧
      (symEnvGet s2 0).eval (fun _ => 0#64) = .int .w8 ((HookDischarge.CryptoMlKem.Poly.Serialize.EncodeMid.neonSerialize11Half c1).getD 8 0#8) ∧
      (symEnvGet s3 0).eval (fun _ => 0#64) = .int .w8 ((HookDischarge.CryptoMlKem.Poly.Serialize.EncodeMid.neonSerialize11Half c0).getD 10 0#8) ∧
      (symEnvGet s4 0).eval (fun _ => 0#64) = .int .w8 ((HookDischarge.CryptoMlKem.Poly.Serialize.EncodeMid.neonSerialize11Half c1).getD 9 0#8) ∧
      (symEnvGet s5 0).eval (fun _ => 0#64) = .int .w8 ((HookDischarge.CryptoMlKem.Poly.Serialize.EncodeMid.neonSerialize11Half c1).getD 10 0#8) ∧
      (symEnvGet s6 0).eval (fun _ => 0#64) = .int .w8 ((HookDischarge.CryptoMlKem.Poly.Serialize.EncodeMid.neonSerialize11Half c0).getD 9 0#8) ∧
      (symEnvGet s7 0).eval (fun _ => 0#64) = .int .w64 (word64OfBytesLE (HookDischarge.CryptoMlKem.Poly.Serialize.EncodeMid.neonSerialize11Half c1) 0) ∧
      (symEnvGet s8 0).eval (fun _ => 0#64) = .int .w64 (word64OfBytesLE (HookDischarge.CryptoMlKem.Poly.Serialize.EncodeMid.neonSerialize11Half c0) 0) := by
  intro ops330 ops331 senv0
  rcases hC with ⟨hv8, hv9, hv10, hv11, hv12⟩
  refine ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- b8 (c0)
    dsimp only [ops330, ops331, senv0, b330MidSymEnv, List.reverse, List.reverseAux, List.map, symEnvGet,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
    simp only [evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte]
    apply congrArg (Val.int .w8)
    rw [← hc0]; bv_route c0 c0; decide +kernel
  · -- b19 (c1)
    dsimp only [ops330, ops331, senv0, b330MidSymEnv, List.reverse, List.reverseAux, List.map, symEnvGet,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
    simp only [evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte]
    apply congrArg (Val.int .w8)
    rw [← hc1]; bv_route c1 c1; decide +kernel
  · -- b10 (c0)
    dsimp only [ops330, ops331, senv0, b330MidSymEnv, List.reverse, List.reverseAux, List.map, symEnvGet,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
    simp only [evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte]
    apply congrArg (Val.int .w8)
    rw [← hc0]; bv_route c0 c0; decide +kernel
  · -- b20 (c1)
    dsimp only [ops330, ops331, senv0, b330MidSymEnv, List.reverse, List.reverseAux, List.map, symEnvGet,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
    simp only [evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte,
      show W.w32.bits = 32 from rfl,
      show (5#32 : BitVec 32).toNat % 32 = 5 by decide,
      show (6#32 : BitVec 32).toNat % 32 = 6 by decide]
    apply congrArg (Val.int .w8)
    rw [← hc1]; bv_route c1 c1; decide +kernel
  · -- b21 (c1)
    dsimp only [ops330, ops331, senv0, b330MidSymEnv, List.reverse, List.reverseAux, List.map, symEnvGet,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
    simp only [evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte]
    apply congrArg (Val.int .w8)
    rw [← hc1]; bv_route c1 c1; decide +kernel
  · -- b9 (c0)
    dsimp only [ops330, ops331, senv0, b330MidSymEnv, List.reverse, List.reverseAux, List.map, symEnvGet,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
    simp only [evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte,
      show W.w32.bits = 32 from rfl,
      show (5#32 : BitVec 32).toNat % 32 = 5 by decide,
      show (6#32 : BitVec 32).toNat % 32 = 6 by decide]
    apply congrArg (Val.int .w8)
    rw [← hc0]; bv_route c0 c0; decide +kernel
  · -- w64_hi (c1)
    dsimp only [ops330, ops331, senv0, b330MidSymEnv, List.reverse, List.reverseAux, List.map, symEnvGet,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
    simp only [evalCorePureOp, evalBinOp,
      argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, Val.as128, W.bits, ↓reduceDIte, trunc64_zext128_trunc64,
      show (5#32 : BitVec 32).toNat % 32 = 5 by decide,
      show (4#32 : BitVec 32).toNat % 32 = 4 by decide,
      trunc64_and_of_trunc64 hv9, simdUshl4h_of_trunc64 hv8, simdUshl2s_of_trunc64 hv10,
      simdUshl2s_of_trunc64 hv11, simdUshl8b_of_trunc64 hv12]
    exact congrArg (Val.int .w64) (ser11_w64_helper c1 c1 hc1)
  · -- w64_lo (c0)
    dsimp only [ops330, ops331, senv0, b330MidSymEnv, List.reverse, List.reverseAux, List.map, symEnvGet,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
    simp only [evalCorePureOp, evalBinOp,
      argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, Val.as128, W.bits, ↓reduceDIte, trunc64_zext128_trunc64, BitVec.or_self,
      show (5#32 : BitVec 32).toNat % 32 = 5 by decide,
      show (4#32 : BitVec 32).toNat % 32 = 4 by decide,
      trunc64_and_of_trunc64 hv9, simdUshl4h_of_trunc64 hv8, simdUshl2s_of_trunc64 hv10,
      simdUshl2s_of_trunc64 hv11, simdUshl8b_of_trunc64 hv12]
    exact congrArg (Val.int .w64) (ser11_w64_helper c0 c1 hc0)

private theorem getElem?_updateBytes {bs patch : List (BitVec 8)} {off i : Nat}
    (hRange : off + patch.length ≤ bs.length) :
    (updateBytes bs off patch)[i]? =
      if off ≤ i ∧ i < off + patch.length then patch[i - off]? else bs[i]? := by
  simp only [updateBytes]
  by_cases h1 : i < off
  · have hF : ¬ (off ≤ i ∧ i < off + patch.length) := by omega
    simp only [hF, ↓reduceIte]
    rw [List.getElem?_append_left (by simp; omega),
      List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt h1]
  · by_cases h2 : i < off + patch.length
    · have hT : off ≤ i ∧ i < off + patch.length := by omega
      simp only [ite_eq_left_iff.mpr (fun h => absurd hT h)]
      rw [List.getElem?_append_left (by simp; omega),
        List.getElem?_append_right (by simp; omega)]
      rw [show (bs.take off).length = off by simp; omega]
    · have hF : ¬ (off ≤ i ∧ i < off + patch.length) := by omega
      simp only [hF, ↓reduceIte]
      rw [List.getElem?_append_right (by simp; omega),
        List.length_append, show (bs.take off).length = off by simp; omega,
        List.getElem?_drop]
      exact congrArg (bs[·]?) (by omega)

private theorem val_encodeLE_w64_word64OfBytesLE {h : List (BitVec 8)} (hh : 8 ≤ h.length) :
    Val.encodeLE .w64 (.int .w64 (word64OfBytesLE h 0)) = h.take 8 := by
  have hEnc : ∀ w : BitVec 64, Val.encodeLE .w64 (.int .w64 w) = AsmCore.leBytes64 w := fun w => by
    simp only [Val.encodeLE, Val.as64, AsmCore.leBytes64]
  rw [hEnc]
  simpa [List.drop_zero] using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := h) (off := 0) hh

private theorem ser11_write22_eq {outBs h0 h1 : List (BitVec 8)} {c : Nat}
    (hLen : outBs.length = 352) (hc : c < 16) (hh0 : h0.length = 11) (hh1 : h1.length = 11) :
    let b1 := outBs.set (22 * c + 8) (h0.getD 8 0#8)
    let b2 := b1.set (22 * c + 19) (h1.getD 8 0#8)
    let b3 := b2.set (22 * c + 10) (h0.getD 10 0#8)
    let b4 := b3.set (22 * c + 20) (h1.getD 9 0#8)
    let b5 := b4.set (22 * c + 21) (h1.getD 10 0#8)
    let b6 := b5.set (22 * c + 9) (h0.getD 9 0#8)
    let b7 := updateBytes b6 (22 * c + 11) (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE h1 0)))
    let b8 := updateBytes b7 (22 * c) (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE h0 0)))
    b8.length = 352 ∧
    b8.take (22 * (c + 1)) = outBs.take (22 * c) ++ (h0 ++ h1) := by
  intro b1 b2 b3 b4 b5 b6 b7 b8
  have hE0 : Val.encodeLE .w64 (.int .w64 (word64OfBytesLE h0 0)) = h0.take 8 :=
    val_encodeLE_w64_word64OfBytesLE (by omega)
  have hE1 : Val.encodeLE .w64 (.int .w64 (word64OfBytesLE h1 0)) = h1.take 8 :=
    val_encodeLE_w64_word64OfBytesLE (by omega)
  have hL6 : b6.length = 352 := by simp [b6, b5, b4, b3, b2, b1, hLen]
  have hL7 : b7.length = 352 := by
    rw [show b7 = updateBytes b6 (22 * c + 11) (h1.take 8) by simp [b7, hE1]]
    rw [updateBytes_length_eq (by simp [hL6, hh1]; omega), hL6]
  have hL8 : b8.length = 352 := by
    rw [show b8 = updateBytes b7 (22 * c) (h0.take 8) by simp [b8, hE0]]
    rw [updateBytes_length_eq (by simp [hL7, hh0]; omega), hL7]
  refine ⟨hL8, ?_⟩
  apply List.ext_getElem?
  intro k
  by_cases hk : k < 22 * (c + 1)
  · rw [List.getElem?_take_of_lt hk]
    rw [show b8 = updateBytes b7 (22 * c) (h0.take 8) by simp [b8, hE0]]
    rw [getElem?_updateBytes (by simp [hL7, hh0]; omega)]
    rw [show b7 = updateBytes b6 (22 * c + 11) (h1.take 8) by simp [b7, hE1]]
    rw [getElem?_updateBytes (by simp [hL6, hh1]; omega)]
    by_cases hPre : k < 22 * c
    · have hF0 : ¬ (22 * c ≤ k ∧ k < 22 * c + (h0.take 8).length) := by omega
      have hF1 : ¬ (22 * c + 11 ≤ k ∧ k < 22 * c + 11 + (h1.take 8).length) := by omega
      simp only [hF0, hF1, ↓reduceIte]
      rw [List.getElem?_append_left (by simp [hLen]; omega), List.getElem?_take_of_lt hPre]
      dsimp only [b6, b5, b4, b3, b2, b1]
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    · rw [List.getElem?_append_right (by simp [hLen]; omega)]
      rw [show (outBs.take (22 * c)).length = 22 * c by simp [hLen]; omega]
      by_cases hA : k - 22 * c < 8
      · have hT0 : 22 * c ≤ k ∧ k < 22 * c + (h0.take 8).length := by simp [hh0]; omega
        rw [ite_eq_left_iff.mpr (fun h => absurd hT0 h), List.getElem?_take_of_lt hA,
          List.getElem?_append_left (by omega)]
      · have hF0 : ¬ (22 * c ≤ k ∧ k < 22 * c + (h0.take 8).length) := by simp [hh0]; omega
        simp only [hF0, ↓reduceIte]
        by_cases hB : k - 22 * c < 11
        · have hF1 : ¬ (22 * c + 11 ≤ k ∧ k < 22 * c + 11 + (h1.take 8).length) := by omega
          simp only [hF1, ↓reduceIte]
          rw [List.getElem?_append_left (by omega)]
          have hCase : k = 22 * c + 8 ∨ k = 22 * c + 9 ∨ k = 22 * c + 10 := by omega
          rcases hCase with rfl | rfl | rfl
          · dsimp only [b6, b5, b4, b3, b2, b1]
            rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
            simp [List.getD_eq_getElem?_getD,
              show h0[8]? = some (h0[8]'(by omega)) from List.getElem?_eq_getElem (by omega)]
          · dsimp only [b6, b5, b4, b3, b2, b1]
            rw [List.getElem?_set_self (by simp [hLen]; omega)]
            simp [List.getD_eq_getElem?_getD,
              show h0[9]? = some (h0[9]'(by omega)) from List.getElem?_eq_getElem (by omega)]
          · dsimp only [b6, b5, b4, b3, b2, b1]
            rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp [hLen]; omega)]
            simp [List.getD_eq_getElem?_getD,
              show h0[10]? = some (h0[10]'(by omega)) from List.getElem?_eq_getElem (by omega)]
        · rw [List.getElem?_append_right (by omega), hh0]
          by_cases hC : k - 22 * c < 19
          · have hT1 : 22 * c + 11 ≤ k ∧ k < 22 * c + 11 + (h1.take 8).length := by simp [hh1]; omega
            rw [ite_eq_left_iff.mpr (fun h => absurd hT1 h), List.getElem?_take_of_lt (by omega)]
            exact congrArg (h1[·]?) (by omega)
          · have hF1 : ¬ (22 * c + 11 ≤ k ∧ k < 22 * c + 11 + (h1.take 8).length) := by simp [hh1]; omega
            simp only [hF1, ↓reduceIte]
            have hCase : k = 22 * c + 19 ∨ k = 22 * c + 20 ∨ k = 22 * c + 21 := by omega
            rcases hCase with rfl | rfl | rfl
            · dsimp only [b6, b5, b4, b3, b2, b1]
              rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                List.getElem?_set_self (by simp [hLen]; omega)]
              simp [List.getD_eq_getElem?_getD,
                show h1[8]? = some (h1[8]'(by omega)) from List.getElem?_eq_getElem (by omega)]
            · dsimp only [b6, b5, b4, b3, b2, b1]
              rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                List.getElem?_set_self (by simp [hLen]; omega)]
              simp [List.getD_eq_getElem?_getD,
                show h1[9]? = some (h1[9]'(by omega)) from List.getElem?_eq_getElem (by omega)]
            · dsimp only [b6, b5, b4, b3, b2, b1]
              rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp [hLen]; omega)]
              simp [List.getD_eq_getElem?_getD,
                show h1[10]? = some (h1[10]'(by omega)) from List.getElem?_eq_getElem (by omega)]
  · rw [List.getElem?_eq_none (by simp [hL8]; omega),
      List.getElem?_eq_none (by simp [hLen, hh0, hh1]; omega)]

private theorem bufMem_replaceAt_1 (c0 c1 c1' : BufCell) :
    BufMem.replaceAt [c0, c1] 1 [c1'] = [c0, c1'] := rfl

private theorem b330_b331_iter_bufReaches {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop}
    (x29Val : BitVec 64) (i c : Nat) (hc : c < 16)
    (v8 v9 v10 v11 v12 : BitVec 128) (hC : ser11ConstsOk v8 v9 v10 v11 v12)
    (uPoly : Poly16) (outBs : List (BitVec 8))
    (hOutLen : outBs.length = 352)
    (hOutPre : outBs.take (22 * c) =
      chunkPrefixBytes
        (fun k =>
          byteEncodeChunkVec 11
            (neonCompress8h 11 (PolyVec128 uPoly ⟨2 * (k % 16), by omega⟩))
            (neonCompress8h 11 (PolyVec128 uPoly ⟨2 * (k % 16) + 1, by omega⟩))) c)
    (hContLoop : c < 15 →
      ∀ outBs' : List (BitVec 8), outBs'.length = 352 →
        outBs'.take (22 * (c + 1)) =
          chunkPrefixBytes
            (fun k =>
              byteEncodeChunkVec 11
                (neonCompress8h 11 (PolyVec128 uPoly ⟨2 * (k % 16), by omega⟩))
                (neonCompress8h 11 (PolyVec128 uPoly ⟨2 * (k % 16) + 1, by omega⟩))) (c + 1) →
        BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
          330 (ser11B330Args ab x29Val i (c + 1) v8 v9 v10 v11 v12) []
          [.init (ab 0 + 30576#64) .full (poly16ToBytes uPoly),
           .init (ab 0 + 34016#64) .full outBs']
          arm64BufRawSem)
    (hContExit : c = 15 →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        332
        [ .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
          .int .w64 (BitVec.ofNat 64 (352 * i)), .int .w64 (BitVec.ofNat 64 (i + 1)),
          .int .w64 (ab 0 + 34016#64), .int .w64 x29Val, .int .w64 (ab 0 + 14576#64),
          .int .w64 (ab 0 + 33136#64), .int .w64 352#64, .int .w64 (ab 0 + 24832#64),
          .v128 v8, .v128 v10, .v128 v11, .v128 v12, .v128 v9 ]
        []
        [.init (ab 0 + 30576#64) .full (poly16ToBytes uPoly),
         .init (ab 0 + 34016#64) .full (kyberDecSer11PolyBytes uPoly)]
        arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      330 (ser11B330Args ab x29Val i c v8 v9 v10 v11 v12) []
      [.init (ab 0 + 30576#64) .full (poly16ToBytes uPoly),
       .init (ab 0 + 34016#64) .full outBs]
      arm64BufRawSem := by
  let ops330 := ((mlkemV5KyberDec_l1.blocks[330]?).getD default).ops
  let ops331 := ((mlkemV5KyberDec_l1.blocks[331]?).getD default).ops
  have hBlk330 : mlkemV5KyberDec_l1.blocks[330]? = some ((mlkemV5KyberDec_l1.blocks[330]?).getD default) := rfl
  have hOps330 : (promoteBlock Mem2RegPlan.empty 330 ((mlkemV5KyberDec_l1.blocks[330]?).getD default)).ops =
      (ops330.take 2).map .orig ++
      (.orig (.load .w128 0) ::
        (((ops330.drop 3).take 2).map .orig ++
          (.orig (.load .w128 0) ::
            (((ops330.drop 6).take 44).map .orig ++
              ((ops330.drop 50).map .orig ++ []))))) := rfl
  have hTerm330 : ((mlkemV5KyberDec_l1.blocks[330]?).getD default).term =
      .br 331 [11, 7, 78, 69, 27, 107, 106, 105, 104, 103, 102, 39, 40, 3, 101, 100, 99, 98, 97,
        23, 4, 2, 1, 24, 6, 96, 95, 94, 81, 0, 5, 93, 92, 91, 90, 89, 73, 36, 32, 31, 19, 30, 29, 80, 15] := rfl
  have hBlk331 : mlkemV5KyberDec_l1.blocks[331]? = some ((mlkemV5KyberDec_l1.blocks[331]?).getD default) := rfl
  have hOps331 : (promoteBlock Mem2RegPlan.empty 331 ((mlkemV5KyberDec_l1.blocks[331]?).getD default)).ops =
      (ops331.take 48).map .orig ++
      (.orig (.store .w8 1 0) ::
        (((ops331.drop 49).take 5).map .orig ++
          (.orig (.store .w8 1 0) ::
            (((ops331.drop 55).take 16).map .orig ++
              (.orig (.store .w8 1 0) ::
                (((ops331.drop 72).take 15).map .orig ++
                  (.orig (.store .w8 1 0) ::
                    (((ops331.drop 88).take 9).map .orig ++
                      (.orig (.store .w8 1 0) ::
                        (((ops331.drop 98).take 11).map .orig ++
                          (.orig (.store .w8 1 0) ::
                            (((ops331.drop 110).take 5).map .orig ++
                              (.orig (.store .w64 1 0) ::
                                (((ops331.drop 116).take 1).map .orig ++
                                  (.orig (.store .w64 111 0) ::
                                    ((ops331.drop 118).map .orig ++ [])))))))))))))))) := rfl
  have hTerm331 : ((mlkemV5KyberDec_l1.blocks[331]?).getD default).term =
      .condBr 0
        330 [153, 152, 150, 149, 148, 147, 146, 145, 141, 140, 139, 138, 137, 130, 129, 128, 124, 123, 122, 121, 120]
        332 [150, 149, 148, 147, 146, 145, 141, 140, 139, 138, 137, 130, 129, 128, 120] := rfl
  -- Address identities
  have hIn0 : ab 0 + 30576#64 + BitVec.ofNat 64 (32 * c + 16) + 0xfffffffffffffff0#64 =
      ab 0 + 30576#64 + BitVec.ofNat 64 (32 * c) := by
    rw [BitVec.add_assoc]; apply congrArg ((ab 0 + 30576#64) + ·)
    have h1 : BitVec.ofNat 64 (32 * c + 16) = BitVec.ofNat 64 (32 * c) + 16#64 :=
      (bv64_ofNat_add (32 * c) 16).symm
    rw [h1, BitVec.add_assoc]; exact BitVec.add_zero _
  have hIn1 : ab 0 + 30576#64 + BitVec.ofNat 64 (32 * c) + 16#64 =
      ab 0 + 30576#64 + BitVec.ofNat 64 (32 * c + 16) := by
    rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, bv64_ofNat_add]
  let v0 := PolyVec128 uPoly ⟨2 * c, by omega⟩
  let v1 := PolyVec128 uPoly ⟨2 * c + 1, by omega⟩
  let c0 := neonCompress8h 11 v0
  let c1 := neonCompress8h 11 v1
  have hRead0 : (BufCell.init (ab 0 + 30576#64) .full (poly16ToBytes uPoly)).read
      (ab 0 + 30576#64 + BitVec.ofNat 64 (32 * c)) .w128 = some (.v128 v0) := by
    rw [BufCell.read_init_w128 (ab 0 + 30576#64) .full (poly16ToBytes uPoly) (32 * c)
      (by rw [poly16ToBytes_length]; decide) (by rw [poly16ToBytes_length]; omega)]
    rw [show 32 * c = 16 * (⟨2 * c, by omega⟩ : Fin 32).val by dsimp; omega]
    rw [word128_eq_polyVec128, polyVec128_bytesToPoly16_poly16ToBytes]
  have hRead1 : (BufCell.init (ab 0 + 30576#64) .full (poly16ToBytes uPoly)).read
      (ab 0 + 30576#64 + BitVec.ofNat 64 (32 * c + 16)) .w128 = some (.v128 v1) := by
    rw [BufCell.read_init_w128 (ab 0 + 30576#64) .full (poly16ToBytes uPoly) (32 * c + 16)
      (by rw [poly16ToBytes_length]; decide) (by rw [poly16ToBytes_length]; omega)]
    rw [show 32 * c + 16 = 16 * (⟨2 * c + 1, by omega⟩ : Fin 32).val by dsimp; omega]
    rw [word128_eq_polyVec128, polyVec128_bytesToPoly16_poly16ToBytes]
  -- Step b330
  refine BufReaches.step_blk_eq hBlk330 hOps330 ?_
  let sargs0 := (ser11B330Args ab x29Val i c v8 v9 v10 v11 v12).reverse.map SymVal.val
  rw [show (ser11B330Args ab x29Val i c v8 v9 v10 v11 v12).reverse =
      sargs0.map (SymVal.eval (fun _ => 0#64)) from (list_map_symVal_eval _ _).symm]
  -- ops 0..1
  refine bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (ops330.take 2)
    (rfl : stepMlKemOpsFast _ _ _ _ [] = some (_, [])) ?_
  -- op 2: load v0
  refine buf_step_load_cell (idx := 0) (c := .init (ab 0 + 30576#64) .full (poly16ToBytes uPoly))
    (a := ab 0 + 30576#64 + BitVec.ofNat 64 (32 * c)) (v := .v128 v0)
    (by dsimp only [ops330, sargs0, ser11B330Args, List.reverse, List.reverseAux, List.map, envGet,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
        simp only [evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte, hIn0])
    rfl hRead0 ?_
  -- ops 3..4
  rw [show (.v128 v0 :: _) =
      ((.val (.v128 v0) :: .val (.int .w64 (ab 0 + 30576#64 + BitVec.ofNat 64 (32 * c))) ::
        .val (.int .w64 0xfffffffffffffff0#64) :: sargs0).map (SymVal.eval (fun _ => 0#64))) by
    dsimp only [ops330, sargs0, ser11B330Args, List.reverse, List.reverseAux, List.map,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
    simp only [evalCorePureOp, evalBinOp,
      argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte, hIn0]]
  refine bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) ((ops330.drop 3).take 2)
    (rfl : stepMlKemOpsFast _ _ _ _ [] = some (_, [])) ?_
  -- op 5: load v1
  refine buf_step_load_cell (idx := 0) (c := .init (ab 0 + 30576#64) .full (poly16ToBytes uPoly))
    (a := ab 0 + 30576#64 + BitVec.ofNat 64 (32 * c + 16)) (v := .v128 v1)
    (by dsimp only [ops330, sargs0, ser11B330Args, List.reverse, List.reverseAux, List.map, envGet,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
        simp only [evalCorePureOp, evalBinOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte, hIn1])
    rfl hRead1 ?_
  -- ops 6..49: Compress11
  let senvPre : List SymVal :=
    .val (.v128 v1) :: .val (.int .w64 (ab 0 + 30576#64 + BitVec.ofNat 64 (32 * c + 16))) ::
    .val (.int .w64 16#64) :: .val (.v128 v0) ::
    .val (.int .w64 (ab 0 + 30576#64 + BitVec.ofNat 64 (32 * c))) ::
    .val (.int .w64 0xfffffffffffffff0#64) :: sargs0
  rw [show (.v128 v1 :: _) = senvPre.map (SymVal.eval (fun _ => 0#64)) by
    dsimp only [ops330, senvPre, sargs0, ser11B330Args, List.reverse, List.reverseAux, List.map,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, SymVal.eval]
    simp only [evalCorePureOp, evalBinOp,
      argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte, hIn1]]
  rcases b330_compress_step_eq ab x29Val i c hc v8 v9 v10 v11 v12 v0 v1 with
    ⟨senvComp, hStComp, hComp0, hComp1, hComp30, hComp34, hComp39, hComp41, hCompLen, hCompFixed⟩
  refine bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) ((ops330.drop 6).take 44) hStComp ?_
  -- Rewrite senvComp into b330MidSymEnv
  let dst : BitVec 64 := ab 0 + 34016#64 + BitVec.ofNat 64 (22 * c)
  let offNext : BitVec 64 := BitVec.ofNat 64 (22 * (c + 1))
  let inNext : BitVec 64 := ab 0 + 30576#64 + BitVec.ofNat 64 (32 * (c + 1) + 16)
  let doneFlag : Bool := decide (c = 15)
  let compVals := senvComp.map (SymVal.eval (fun _ => 0#64))
  let dFn : Nat → Val := fun k => envGet compVals k
  have hMidEq : compVals =
      (b330MidSymEnv c0 c1 dst offNext inNext doneFlag ab x29Val i v8 v9 v10 v11 v12 dFn).map
        (SymVal.eval (fun _ => 0#64)) := by
    rw [b330MidSymEnv_eq_ofFn]
    refine (symEnvOfOvs_eval_eq (by simp [compVals, hCompLen]) ?_).symm
    dsimp only [b330MidOvs, compVals, c0, c1, dst, offNext, inNext, doneFlag, List.map, SymVal.eval]
    simp only [envGet_map_symVal, hComp1, hComp0, hComp30, hComp34, hComp39, hComp41,
      List.cons.injEq, true_and]
    dsimp only [List.map] at hCompFixed
    simpa only [List.cons.injEq, and_true] using hCompFixed
  change BufFuncMReaches _ (evalPromotedOps _ _ _ _ compVals _ _) _ _
  rw [hMidEq]
  -- ops 50..88 of b330 + all of b331
  rcases b330_b331_pack_step_eq c0 c1 dst offNext inNext doneFlag ab x29Val i v8 v9 v10 v11 v12 dFn
      hC (Ntt1024Ser11Aux.neonCompress8h_11_mask v0) (Ntt1024Ser11Aux.neonCompress8h_11_mask v1) with
    ⟨sA, s1, s2, s3, s4, s5, s6, s7, s8, s9,
      hStA, hSt1, hSt2, hSt3, hSt4, hSt5, hSt6, hSt7, hSt8, hSt9,
      hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hCond, hLoopArgs, hExitArgs,
      hV1, hV2, hV3, hV4, hV5, hV6, hV7, hV8⟩
  refine bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (ops330.drop 50) hStA ?_
  simp only [evalPromotedOps, hTerm330, evalPromotedTerm, envGetList_map_symVal]
  refine BufFuncMReaches.ret ?_
  -- Step b331
  refine BufReaches.step_blk_eq hBlk331 hOps331 ?_
  rw [← List.map_reverse]
  -- Segment 1 + Store 1 (w8 at dst + 8)
  refine bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (ops331.take 48) hSt1 ?_
  let h0 := HookDischarge.CryptoMlKem.Poly.Serialize.EncodeMid.neonSerialize11Half c0
  let h1 := HookDischarge.CryptoMlKem.Poly.Serialize.EncodeMid.neonSerialize11Half c1
  have hDstOff : ∀ k : Nat, dst + BitVec.ofNat 64 k = ab 0 + 34016#64 + BitVec.ofNat 64 (22 * c + k) := fun k => by
    dsimp only [dst]; rw [BitVec.add_assoc, ← bv64_ofNat_add]
  have hW1 : (BufCell.init (ab 0 + 34016#64) .full outBs).write (dst + 8#64) .w8 (.int .w8 (h0.getD 8 0#8)) =
      some [.init (ab 0 + 34016#64) .full (outBs.set (22 * c + 8) (h0.getD 8 0#8))] := by
    rw [hDstOff 8]; exact BufCell.write_init_w8 _ _ _ _ (by omega) (by omega)
  refine buf_step_store_cell (idx := 1) (a := dst + 8#64) (v := .int .w8 (h0.getD 8 0#8))
    (by rw [envGet_map_symVal]; exact hA1) (by rw [envGet_map_symVal]; exact hV1) rfl hW1 ?_
  rw [bufMem_replaceAt_1]
  -- Segment 2 + Store 2 (w8 at dst + 19)
  refine bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) ((ops331.drop 49).take 5) hSt2 ?_
  let b1 := outBs.set (22 * c + 8) (h0.getD 8 0#8)
  have hL1 : b1.length = 352 := by simp [b1, hOutLen]
  have hW2 : (BufCell.init (ab 0 + 34016#64) .full b1).write (dst + 19#64) .w8 (.int .w8 (h1.getD 8 0#8)) =
      some [.init (ab 0 + 34016#64) .full (b1.set (22 * c + 19) (h1.getD 8 0#8))] := by
    rw [hDstOff 19]; exact BufCell.write_init_w8 _ _ _ _ (by omega) (by omega)
  refine buf_step_store_cell (idx := 1) (a := dst + 19#64) (v := .int .w8 (h1.getD 8 0#8))
    (by rw [envGet_map_symVal]; exact hA2) (by rw [envGet_map_symVal]; exact hV2) rfl hW2 ?_
  rw [bufMem_replaceAt_1]
  -- Segment 3 + Store 3 (w8 at dst + 10)
  refine bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) ((ops331.drop 55).take 16) hSt3 ?_
  let b2 := b1.set (22 * c + 19) (h1.getD 8 0#8)
  have hL2 : b2.length = 352 := by simp [b2, hL1]
  have hW3 : (BufCell.init (ab 0 + 34016#64) .full b2).write (dst + 10#64) .w8 (.int .w8 (h0.getD 10 0#8)) =
      some [.init (ab 0 + 34016#64) .full (b2.set (22 * c + 10) (h0.getD 10 0#8))] := by
    rw [hDstOff 10]; exact BufCell.write_init_w8 _ _ _ _ (by omega) (by omega)
  refine buf_step_store_cell (idx := 1) (a := dst + 10#64) (v := .int .w8 (h0.getD 10 0#8))
    (by rw [envGet_map_symVal]; exact hA3) (by rw [envGet_map_symVal]; exact hV3) rfl hW3 ?_
  rw [bufMem_replaceAt_1]
  -- Segment 4 + Store 4 (w8 at dst + 20)
  refine bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) ((ops331.drop 72).take 15) hSt4 ?_
  let b3 := b2.set (22 * c + 10) (h0.getD 10 0#8)
  have hL3 : b3.length = 352 := by simp [b3, hL2]
  have hW4 : (BufCell.init (ab 0 + 34016#64) .full b3).write (dst + 20#64) .w8 (.int .w8 (h1.getD 9 0#8)) =
      some [.init (ab 0 + 34016#64) .full (b3.set (22 * c + 20) (h1.getD 9 0#8))] := by
    rw [hDstOff 20]; exact BufCell.write_init_w8 _ _ _ _ (by omega) (by omega)
  refine buf_step_store_cell (idx := 1) (a := dst + 20#64) (v := .int .w8 (h1.getD 9 0#8))
    (by rw [envGet_map_symVal]; exact hA4) (by rw [envGet_map_symVal]; exact hV4) rfl hW4 ?_
  rw [bufMem_replaceAt_1]
  -- Segment 5 + Store 5 (w8 at dst + 21)
  refine bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) ((ops331.drop 88).take 9) hSt5 ?_
  let b4 := b3.set (22 * c + 20) (h1.getD 9 0#8)
  have hL4 : b4.length = 352 := by simp [b4, hL3]
  have hW5 : (BufCell.init (ab 0 + 34016#64) .full b4).write (dst + 21#64) .w8 (.int .w8 (h1.getD 10 0#8)) =
      some [.init (ab 0 + 34016#64) .full (b4.set (22 * c + 21) (h1.getD 10 0#8))] := by
    rw [hDstOff 21]; exact BufCell.write_init_w8 _ _ _ _ (by omega) (by omega)
  refine buf_step_store_cell (idx := 1) (a := dst + 21#64) (v := .int .w8 (h1.getD 10 0#8))
    (by rw [envGet_map_symVal]; exact hA5) (by rw [envGet_map_symVal]; exact hV5) rfl hW5 ?_
  rw [bufMem_replaceAt_1]
  -- Segment 6 + Store 6 (w8 at dst + 9)
  refine bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) ((ops331.drop 98).take 11) hSt6 ?_
  let b5 := b4.set (22 * c + 21) (h1.getD 10 0#8)
  have hL5 : b5.length = 352 := by simp [b5, hL4]
  have hW6 : (BufCell.init (ab 0 + 34016#64) .full b5).write (dst + 9#64) .w8 (.int .w8 (h0.getD 9 0#8)) =
      some [.init (ab 0 + 34016#64) .full (b5.set (22 * c + 9) (h0.getD 9 0#8))] := by
    rw [hDstOff 9]; exact BufCell.write_init_w8 _ _ _ _ (by omega) (by omega)
  refine buf_step_store_cell (idx := 1) (a := dst + 9#64) (v := .int .w8 (h0.getD 9 0#8))
    (by rw [envGet_map_symVal]; exact hA6) (by rw [envGet_map_symVal]; exact hV6) rfl hW6 ?_
  rw [bufMem_replaceAt_1]
  -- Segment 7 + Store 7 (w64 at dst + 11)
  refine bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) ((ops331.drop 110).take 5) hSt7 ?_
  let b6 := b5.set (22 * c + 9) (h0.getD 9 0#8)
  have hL6 : b6.length = 352 := by simp [b6, hL5]
  have hW7 : (BufCell.init (ab 0 + 34016#64) .full b6).write (dst + 11#64) .w64 (.int .w64 (word64OfBytesLE h1 0)) =
      some [.init (ab 0 + 34016#64) .full (updateBytes b6 (22 * c + 11) (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE h1 0))))] := by
    rw [hDstOff 11]; exact BufCell.write_init_at _ _ _ .w64 _ (by omega) (by dsimp [MemW.bytes]; omega)
  refine buf_step_store_cell (idx := 1) (a := dst + 11#64) (v := .int .w64 (word64OfBytesLE h1 0))
    (by rw [envGet_map_symVal]; exact hA7) (by rw [envGet_map_symVal]; exact hV7) rfl hW7 ?_
  rw [bufMem_replaceAt_1]
  -- Segment 8 + Store 8 (w64 at dst)
  refine bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) ((ops331.drop 116).take 1) hSt8 ?_
  let b7 := updateBytes b6 (22 * c + 11) (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE h1 0)))
  have hL7 : b7.length = 352 := by
    rw [show b7 = updateBytes b6 (22 * c + 11) (h1.take 8) by
      simp [b7, val_encodeLE_w64_word64OfBytesLE (show 8 ≤ h1.length by dsimp [h1, HookDischarge.CryptoMlKem.Poly.Serialize.EncodeMid.neonSerialize11Half]; decide)]]
    rw [updateBytes_length_eq (by dsimp [h1, HookDischarge.CryptoMlKem.Poly.Serialize.EncodeMid.neonSerialize11Half]; simp [hL6]; omega), hL6]
  have hW8 : (BufCell.init (ab 0 + 34016#64) .full b7).write dst .w64 (.int .w64 (word64OfBytesLE h0 0)) =
      some [.init (ab 0 + 34016#64) .full (updateBytes b7 (22 * c) (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE h0 0))))] := by
    exact BufCell.write_init_at _ _ _ .w64 _ (by omega) (by dsimp [MemW.bytes]; omega)
  refine buf_step_store_cell (idx := 1) (a := dst) (v := .int .w64 (word64OfBytesLE h0 0))
    (by rw [envGet_map_symVal]; exact hA8) (by rw [envGet_map_symVal]; exact hV8) rfl hW8 ?_
  rw [bufMem_replaceAt_1]
  -- Segment 9: op 118 + condBr
  refine bufFuncMReaches_of_stepPureOps (symMap := fun _ => none) (allocaMap := fun _ => none)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (ops331.drop 118) hSt9 ?_
  let b8 := updateBytes b7 (22 * c) (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE h0 0)))
  have hHH0 : h0.length = 11 := by dsimp [h0, HookDischarge.CryptoMlKem.Poly.Serialize.EncodeMid.neonSerialize11Half]
  have hHH1 : h1.length = 11 := by dsimp [h1, HookDischarge.CryptoMlKem.Poly.Serialize.EncodeMid.neonSerialize11Half]
  rcases ser11_write22_eq hOutLen hc hHH0 hHH1 with ⟨hL8, hTake8⟩
  have hChunkEq : h0 ++ h1 = byteEncodeChunkVec 11 c0 c1 := by
    exact HookDischarge.CryptoMlKem.Poly.Serialize.EncodeMid.neonSerialize11Bytes_eq c0 c1
  have hTake8' : b8.take (22 * (c + 1)) =
      chunkPrefixBytes
        (fun k =>
          byteEncodeChunkVec 11
            (neonCompress8h 11 (PolyVec128 uPoly ⟨2 * (k % 16), by omega⟩))
            (neonCompress8h 11 (PolyVec128 uPoly ⟨2 * (k % 16) + 1, by omega⟩))) (c + 1) := by
    rw [hTake8, hOutPre, hChunkEq, Ntt1024SerBase.chunkPrefixBytes_succ]
    simp [c0, c1, v0, v1, Nat.mod_eq_of_lt hc]
  simp only [evalPromotedOps, hTerm331, evalPromotedTerm, envGet_map_symVal, envGetList_map_symVal, hCond]
  by_cases hc15 : c = 15
  · have hFull : b8 = kyberDecSer11PolyBytes uPoly := by
      have hLenB8 : b8.length = 352 := hL8
      have hTake352 : b8.take 352 = kyberDecSer11PolyBytes uPoly := by
        simpa [hc15, kyberDecSer11PolyBytes] using hTake8'
      rw [← List.take_of_length_le (Nat.le_of_eq hLenB8), hTake352]
    have hDoneT : (!doneFlag) = false := by simp [doneFlag, hc15]
    rw [hDoneT]; dsimp only [Val.asBool]; rw [ite_eq_right_iff.mpr (fun h => by cases h), hExitArgs]
    change BufFuncMReaches
      [.init (ab 0 + 30576#64) .full (poly16ToBytes uPoly), .init (ab 0 + 34016#64) .full b8] _ _ _
    rw [hFull]
    exact BufFuncMReaches.ret (hContExit hc15)
  · have hDoneF : (!doneFlag) = true := by simp [doneFlag, hc15]
    rw [hDoneF]; dsimp only [Val.asBool]; rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), hLoopArgs]
    exact BufFuncMReaches.ret (hContLoop (by omega) b8 hL8 hTake8')

private theorem b330_loop_bufReaches {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop}
    (x29Val : BitVec 64) (i : Nat)
    (v8 v9 v10 v11 v12 : BitVec 128) (hC : ser11ConstsOk v8 v9 v10 v11 v12)
    (uPoly : Poly16)
    (hContExit :
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        332
        [ .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
          .int .w64 (BitVec.ofNat 64 (352 * i)), .int .w64 (BitVec.ofNat 64 (i + 1)),
          .int .w64 (ab 0 + 34016#64), .int .w64 x29Val, .int .w64 (ab 0 + 14576#64),
          .int .w64 (ab 0 + 33136#64), .int .w64 352#64, .int .w64 (ab 0 + 24832#64),
          .v128 v8, .v128 v10, .v128 v11, .v128 v12, .v128 v9 ]
        []
        [.init (ab 0 + 30576#64) .full (poly16ToBytes uPoly),
         .init (ab 0 + 34016#64) .full (kyberDecSer11PolyBytes uPoly)]
        arm64BufRawSem) :
    ∀ (rem : Nat) (_hRem : rem ≤ 16) (outBs : List (BitVec 8)),
      outBs.length = 352 →
      outBs.take (22 * (16 - rem)) =
        chunkPrefixBytes
          (fun k =>
            byteEncodeChunkVec 11
              (neonCompress8h 11 (PolyVec128 uPoly ⟨2 * (k % 16), by omega⟩))
              (neonCompress8h 11 (PolyVec128 uPoly ⟨2 * (k % 16) + 1, by omega⟩))) (16 - rem) →
      rem > 0 →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        330 (ser11B330Args ab x29Val i (16 - rem) v8 v9 v10 v11 v12) []
        [.init (ab 0 + 30576#64) .full (poly16ToBytes uPoly),
         .init (ab 0 + 34016#64) .full outBs]
        arm64BufRawSem
  | 0, _, _, _, _, hPos => absurd hPos (by omega)
  | 1, _, outBs, hLen, hPre, _ =>
      b330_b331_iter_bufReaches x29Val i 15 (by omega) v8 v9 v10 v11 v12 hC uPoly outBs hLen hPre
        (fun h => absurd h (by omega)) (fun _ => hContExit)
  | r + 2, hRem, outBs, hLen, hPre, _ =>
      b330_b331_iter_bufReaches x29Val i (16 - (r + 2)) (by omega) v8 v9 v10 v11 v12 hC uPoly outBs hLen hPre
        (fun _ outBs' hLen' hPre' => by
          have hIdx : 16 - (r + 2) + 1 = 16 - (r + 1) := by omega
          rw [hIdx] at hPre' ⊢
          exact b330_loop_bufReaches x29Val i v8 v9 v10 v11 v12 hC uPoly hContExit
            (r + 1) (by omega) outBs' hLen' hPre' (by omega))
        (fun h => absurd h (by omega))

private theorem poly4Sep_eq_ptsTo_concat (base : BitVec 64) (p : Fin 4 → Poly16) :
    poly4Sep base p =
      ptsTo base .full (poly16ToBytes (p 0) ++ poly16ToBytes (p 1) ++
        poly16ToBytes (p 2) ++ poly16ToBytes (p 3)) := by
  have hL : ∀ k : Fin 4, (poly16ToBytes (p k)).length = 512 := fun k => poly16ToBytes_length (p k)
  unfold poly4Sep
  rw [ptsTo_append (addr := base) (dq := .full) (by simp [hL]),
      ptsTo_append (addr := base) (dq := .full) (by simp [hL]),
      ptsTo_append (addr := base) (dq := .full) (by simp [hL])]
  simp only [List.length_append, hL, sepConj_assoc]
  rw [show base + 0#64 = base by bv_solve]

private theorem partB_poly_iter_wp {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp} {F : SepProp}
    (x29Val : BitVec 64) (i : Nat) (hi : i < 4)
    (hCalls : KyberDecReencUCallsOk envCtx)
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (v8 v9 v10 v11 v12 : BitVec 128) (hC : ser11ConstsOk v8 v9 v10 v11 v12)
    (uPoly : Poly16) (tmp30576 tmp33136 tmp33664 out34016 dst352 : List (BitVec 8))
    (hT30 : tmp30576.length = 520) (hT33 : tmp33136.length = 520)
    (hT336 : tmp33664.length = 352) (hOut : out34016.length = 352) (hDst : dst352.length = 352)
    (hContLoop : i < 3 →
      ∀ tmp30576' tmp33136' : List (BitVec 8), tmp30576'.length = 520 → tmp33136'.length = 520 →
      ∀ v8' v9' v10' v11' v12' : BitVec 128, ser11ConstsOk v8' v9' v10' v11' v12' →
        (ptsTo (ab 0 + 2496#64) .full ser11StackConstsBytes ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (14576 + 512 * i)) .full (poly16ToBytes uPoly) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (24832 + 352 * i)) .full (kyberDecSer11PolyBytes uPoly) ∗
         ptsTo (ab 0 + 30576#64) .full tmp30576' ∗
         ptsTo (ab 0 + 33136#64) .full tmp33136' ∗
         ptsTo (ab 0 + 33664#64) .full (kyberDecSer11PolyBytes uPoly) ∗
         ptsTo (ab 0 + 34016#64) .full (kyberDecSer11PolyBytes uPoly) ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit
          mlkemV5KyberDec_l1 kyberDecPlan post tailPost 328
          [ .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64), .int .w64 (BitVec.ofNat 64 (i + 1)),
            .int .w64 (ab 0 + 34016#64), .int .w64 x29Val, .int .w64 (ab 0 + 14576#64),
            .int .w64 (ab 0 + 33136#64), .int .w64 352#64, .int .w64 (ab 0 + 24832#64),
            .v128 v8', .v128 v10', .v128 v11', .v128 v12', .v128 v9' ] [])
    (hContExit : i = 3 →
      ∀ tmp30576' tmp33136' : List (BitVec 8), tmp30576'.length = 520 → tmp33136'.length = 520 →
        (ptsTo (ab 0 + 2496#64) .full ser11StackConstsBytes ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (14576 + 512 * i)) .full (poly16ToBytes uPoly) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (24832 + 352 * i)) .full (kyberDecSer11PolyBytes uPoly) ∗
         ptsTo (ab 0 + 30576#64) .full tmp30576' ∗
         ptsTo (ab 0 + 33136#64) .full tmp33136' ∗
         ptsTo (ab 0 + 33664#64) .full (kyberDecSer11PolyBytes uPoly) ∗
         ptsTo (ab 0 + 34016#64) .full (kyberDecSer11PolyBytes uPoly) ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit
          mlkemV5KyberDec_l1 kyberDecPlan post tailPost 333
          [.int .w64 (ab 0 + 12480#64), .int .w64 x29Val] []) :
    (ptsTo (ab 0 + 2496#64) .full ser11StackConstsBytes ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (14576 + 512 * i)) .full (poly16ToBytes uPoly) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (24832 + 352 * i)) .full dst352 ∗
     ptsTo (ab 0 + 30576#64) .full tmp30576 ∗
     ptsTo (ab 0 + 33136#64) .full tmp33136 ∗
     ptsTo (ab 0 + 33664#64) .full tmp33664 ∗
     ptsTo (ab 0 + 34016#64) .full out34016 ∗ F) ⊢
    arm64WpPromotedBlock envCtx cfg ab onExit
      mlkemV5KyberDec_l1 kyberDecPlan post tailPost 328
      [ .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64), .int .w64 (BitVec.ofNat 64 i),
        .int .w64 (ab 0 + 34016#64), .int .w64 x29Val, .int .w64 (ab 0 + 14576#64),
        .int .w64 (ab 0 + 33136#64), .int .w64 352#64, .int .w64 (ab 0 + 24832#64),
        .v128 v8, .v128 v10, .v128 v11, .v128 v12, .v128 v9 ] [] := by
  refine Entails.trans (by sep_perm)
    (b328_to_b329_wp x29Val i hi hCalls hAb v8 v9 v10 v11 v12 hC uPoly tmp30576 tmp33136 hT30 hT33
      fun tail8 hTail8 tmp33136' hT33' v8_1 v9_1 v10_1 v11_1 v12_1 hC1 => ?_)
  -- Step b329 → b330
  have hB329Reach :
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
        (fun o m' =>
          ∃ outBs1 : List (BitVec 8), outBs1.length = 352 ∧
            o = .jump 330 (ser11B330Args ab x29Val i 0 v8_1 v9_1 v10_1 v11_1 v12_1) [] ∧
            m' = [.init (ab 0 + 2496#64) .full ser11StackConstsBytes,
                  .init (ab 0 + 34016#64) .full outBs1])
        329
        [ .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
          .int .w64 (BitVec.ofNat 64 (352 * i)), .int .w64 (BitVec.ofNat 64 (i + 1)),
          .int .w64 (ab 0 + 34016#64), .int .w64 x29Val, .int .w64 (ab 0 + 14576#64),
          .int .w64 (ab 0 + 33136#64), .int .w64 352#64, .int .w64 (ab 0 + 24832#64),
          .v128 v8_1, .v128 v10_1, .v128 v11_1, .v128 v12_1, .v128 v9_1 ]
        []
        [.init (ab 0 + 2496#64) .full ser11StackConstsBytes,
         .init (ab 0 + 34016#64) .full out34016]
        arm64BufRawSem :=
    b329_to_b330_bufReaches x29Val i v8_1 v9_1 v10_1 v11_1 v12_1 out34016 hOut
      fun outBs1 hOut1 => BufReaches.done 330 _ _ _ ⟨outBs1, hOut1, by
        simp only [ser11B330Args, Nat.mul_zero, Nat.zero_add]
        rw [show ab 0 + 30576#64 + 16#64 = ab 0 + 30592#64 by bv_solve], rfl⟩
  refine Entails.trans (by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]
    sep_perm)
    (arm64WpPromotedBlock_of_bufReaches checkMem2Reg_kyberDec (bufReaches_keptAllocaPlan hB329Reach)
      ?_ (fun _ _ _ h => by rcases h with ⟨_, _, hEq, _⟩; cases hEq))
  intro nb nvs nrs m' ⟨outBs1, hOut1, hJump, hm'⟩
  cases hJump; subst hm'
  -- Step b330..b331 loop → b332
  have hLoopReach :
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
        (fun o m'' =>
          o = .jump 332
            [ .int .w64 (ab 0 + 12480#64), .int .w64 (ab 0 + 30576#64),
              .int .w64 (BitVec.ofNat 64 (352 * i)), .int .w64 (BitVec.ofNat 64 (i + 1)),
              .int .w64 (ab 0 + 34016#64), .int .w64 x29Val, .int .w64 (ab 0 + 14576#64),
              .int .w64 (ab 0 + 33136#64), .int .w64 352#64, .int .w64 (ab 0 + 24832#64),
              .v128 v8_1, .v128 v10_1, .v128 v11_1, .v128 v12_1, .v128 v9_1 ] [] ∧
          m'' = [.init (ab 0 + 30576#64) .full (poly16ToBytes uPoly),
                 .init (ab 0 + 34016#64) .full (kyberDecSer11PolyBytes uPoly)])
        330 (ser11B330Args ab x29Val i 0 v8_1 v9_1 v10_1 v11_1 v12_1) []
        [.init (ab 0 + 30576#64) .full (poly16ToBytes uPoly),
         .init (ab 0 + 34016#64) .full outBs1]
        arm64BufRawSem :=
    b330_loop_bufReaches x29Val i v8_1 v9_1 v10_1 v11_1 v12_1 hC1 uPoly
      (BufReaches.done 332 _ _ _ ⟨rfl, rfl⟩) 16 (by omega) outBs1 hOut1 (by simp) (by omega)
  refine Entails.trans (by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]
    sep_perm)
    (kdec_wp_of_buf hLoopReach ?_)
  -- Re-merge [30576..31088) + [31088..31096) into [30576..31096) (520 B)
  have hMerge30 : (ptsTo (ab 0 + 30576#64) .full (poly16ToBytes uPoly) ∗
      ptsTo (ab 0 + 31088#64) .full tail8) =
      ptsTo (ab 0 + 30576#64) .full (poly16ToBytes uPoly ++ tail8) := by
    rw [ptsTo_append (addr := ab 0 + 30576#64) (dq := .full) (by rw [poly16ToBytes_length, hTail8]; omega),
        poly16ToBytes_length,
        show ab 0 + 30576#64 + BitVec.ofNat 64 512 = ab 0 + 31088#64 by bv_solve]
  have hLen30' : (poly16ToBytes uPoly ++ tail8).length = 520 := by
    rw [List.length_append, poly16ToBytes_length, hTail8]
  -- Step b332 → b328 (i+1) or b333
  refine Entails.trans (by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]
    sep_perm)
    (b332_wp x29Val i hi hCalls hAb v8_1 v9_1 v10_1 v11_1 v12_1 hC1
      (kyberDecSer11PolyBytes uPoly) tmp33664 dst352
      (kyberDecSer11PolyBytes_length uPoly) hT336 hDst
      (fun hi3 v8_2 v9_2 v10_2 v11_2 v12_2 hC2 =>
        Entails.trans (by rw [← hMerge30]; sep_perm)
          (hContLoop hi3 (poly16ToBytes uPoly ++ tail8) tmp33136' hLen30' hT33'
            v8_2 v9_2 v10_2 v11_2 v12_2 hC2))
      (fun hi3 =>
        Entails.trans (by rw [← hMerge30]; sep_perm)
          (hContExit hi3 (poly16ToBytes uPoly ++ tail8) tmp33136' hLen30' hT33')))

private theorem partB_b327_to_b333_wp {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp} {F : SepProp}
    (x29Val : BitVec 64)
    (hCalls : KyberDecReencUCallsOk envCtx)
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (u : Fin 4 → Poly16)
    (c64Bs w14568 w14576 w16624 ct1Dst tmp33136 tmp33664 out34016 : List (BitVec 8))
    (hC64 : c64Bs.length = 64) (hW1 : w14568.length = 8)
    (hW2 : w14576.length = 2048) (hW3 : w16624.length = 8)
    (hCtDst : ct1Dst.length = 1408) (hT33 : tmp33136.length = 520)
    (hT336 : tmp33664.length = 352) (hOut : out34016.length = 352)
    (hCont : ∀ w14568' w16624' uClob tmp33136' : List (BitVec 8),
      w14568'.length = 8 → w16624'.length = 8 → uClob.length = 2048 → tmp33136'.length = 520 →
      (ptsTo (ab 0 + 2496#64) .full ser11StackConstsBytes ∗
       ptsTo (ab 0 + 14568#64) .full w14568' ∗
       ptsTo (ab 0 + 14576#64) .full (poly16ToBytes (u 0) ++ poly16ToBytes (u 1) ++
         poly16ToBytes (u 2) ++ poly16ToBytes (u 3)) ∗
       ptsTo (ab 0 + 16624#64) .full w16624' ∗
       ptsTo (ab 0 + 24832#64) .full (kyberDecSer11PolyBytes (u 0) ++ kyberDecSer11PolyBytes (u 1) ++
         kyberDecSer11PolyBytes (u 2) ++ kyberDecSer11PolyBytes (u 3)) ∗
       ptsTo (ab 0 + 30576#64) .full uClob ∗
       ptsTo (ab 0 + 33136#64) .full tmp33136' ∗
       ptsTo (ab 0 + 33664#64) .full (kyberDecSer11PolyBytes (u 3)) ∗
       ptsTo (ab 0 + 34016#64) .full (kyberDecSer11PolyBytes (u 3)) ∗
       ptsTo (envCtx.symAddr 45) .discarded cst8_off128Atom.bytes ∗
       ptsTo (envCtx.symAddr 46) .discarded cst8_off120Atom.bytes ∗
       ptsTo (envCtx.symAddr 47) .discarded cst8_off118Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit
        mlkemV5KyberDec_l1 kyberDecPlan post tailPost 333
        [.int .w64 (ab 0 + 12480#64), .int .w64 x29Val] []) :
    (ptsTo (ab 0 + 2496#64) .full c64Bs ∗
     ptsTo (ab 0 + 14568#64) .full w14568 ∗
     ptsTo (ab 0 + 14576#64) .full w14576 ∗
     ptsTo (ab 0 + 16624#64) .full w16624 ∗
     ptsTo (ab 0 + 24832#64) .full ct1Dst ∗
     poly4Sep (ab 0 + 30576#64) u ∗
     ptsTo (ab 0 + 33136#64) .full tmp33136 ∗
     ptsTo (ab 0 + 33664#64) .full tmp33664 ∗
     ptsTo (ab 0 + 34016#64) .full out34016 ∗
     ptsTo (envCtx.symAddr 45) .discarded cst8_off128Atom.bytes ∗
     ptsTo (envCtx.symAddr 46) .discarded cst8_off120Atom.bytes ∗
     ptsTo (envCtx.symAddr 47) .discarded cst8_off118Atom.bytes ∗ F) ⊢
    arm64WpPromotedBlock envCtx cfg ab onExit
      mlkemV5KyberDec_l1 kyberDecPlan post tailPost 327
      [.int .w64 (ab 0 + 12480#64), .int .w64 x29Val] [] := by
  let uBytes := poly16ToBytes (u 0) ++ poly16ToBytes (u 1) ++
    poly16ToBytes (u 2) ++ poly16ToBytes (u 3)
  have hULen : uBytes.length = 2048 := by simp [uBytes, poly16ToBytes_length]
  rw [poly4Sep_eq_ptsTo_concat]
  refine Entails.trans (by sep_perm)
    (b327_to_b328_wp
      (F := ptsTo (ab 0 + 24832#64) .full ct1Dst ∗ ptsTo (ab 0 + 33136#64) .full tmp33136 ∗
            ptsTo (ab 0 + 33664#64) .full tmp33664 ∗ ptsTo (ab 0 + 34016#64) .full out34016 ∗ F)
      x29Val hCalls hAb uBytes c64Bs w14568 w14576 w16624 hULen hC64 hW1 hW2 hW3
      fun w14568' w16624' hW1' hW3' v8_0 v9_0 v10_0 v11_0 v12_0 hC0 => ?_)
  -- Split uBytes at 14576 into 4 polys, uBytes at 30576 into 520 + 1528, ct1Dst at 24832 into 4 × 352
  have hSplit14576 : ptsTo (ab 0 + 14576#64) .full uBytes =
      (ptsTo (ab 0 + BitVec.ofNat 64 (14576 + 512 * 0)) .full (poly16ToBytes (u 0)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (14576 + 512 * 1)) .full (poly16ToBytes (u 1)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (14576 + 512 * 2)) .full (poly16ToBytes (u 2)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (14576 + 512 * 3)) .full (poly16ToBytes (u 3))) := by
    rw [← poly4Sep_eq_ptsTo_concat]; unfold poly4Sep
    rw [show ab 0 + 14576#64 + 0#64 = ab 0 + BitVec.ofNat 64 (14576 + 512 * 0) by bv_solve,
        show ab 0 + 14576#64 + 512#64 = ab 0 + BitVec.ofNat 64 (14576 + 512 * 1) by bv_solve,
        show ab 0 + 14576#64 + 1024#64 = ab 0 + BitVec.ofNat 64 (14576 + 512 * 2) by bv_solve,
        show ab 0 + 14576#64 + 1536#64 = ab 0 + BitVec.ofNat 64 (14576 + 512 * 3) by bv_solve]
  have hSplit30576 := ptsTo_split_at (base := ab 0 + 30576#64) (dq := .full) (bs := uBytes)
    (k := 520) (by omega) (by omega)
  have hL30a : (uBytes.take 520).length = 520 := by simp [hULen]
  have hL30b : (uBytes.drop 520).length = 1528 := by simp [hULen]
  have hSplitCt1 := ptsTo_split_at (base := ab 0 + 24832#64) (dq := .full) (bs := ct1Dst)
    (k := 352) (by omega) (by omega)
  have hSplitCt2 := ptsTo_split_at (base := ab 0 + 24832#64 + 352#64) (dq := .full)
    (bs := ct1Dst.drop 352) (k := 352) (by simp [hCtDst]) (by simp [hCtDst])
  have hSplitCt3 := ptsTo_split_at (base := ab 0 + 24832#64 + 352#64 + 352#64) (dq := .full)
    (bs := (ct1Dst.drop 352).drop 352) (k := 352) (by simp [hCtDst]) (by simp [hCtDst])
  have hCtAddr0 : ab 0 + 24832#64 = ab 0 + BitVec.ofNat 64 (24832 + 352 * 0) := rfl
  have hCtAddr1 : ab 0 + 24832#64 + 352#64 = ab 0 + BitVec.ofNat 64 (24832 + 352 * 1) := by bv_solve
  have hCtAddr2 : ab 0 + 24832#64 + 352#64 + 352#64 = ab 0 + BitVec.ofNat 64 (24832 + 352 * 2) := by bv_solve
  have hCtAddr3 : ab 0 + 24832#64 + 352#64 + 352#64 + 352#64 = ab 0 + BitVec.ofNat 64 (24832 + 352 * 3) := by bv_solve
  rw [hSplit14576, hSplit30576, hSplitCt1, hSplitCt2, hSplitCt3,
      hCtAddr3, hCtAddr2, hCtAddr1, hCtAddr0]
  -- Iteration i = 0
  refine Entails.trans (by sep_perm)
    (partB_poly_iter_wp x29Val 0 (by omega) hCalls hAb v8_0 v9_0 v10_0 v11_0 v12_0 hC0
      (u 0) (uBytes.take 520) tmp33136 tmp33664 out34016 (ct1Dst.take 352)
      hL30a hT33 hT336 hOut (by simp [hCtDst])
      (fun _ t30_1 t33_1 hT30_1 hT33_1 v8_1 v9_1 v10_1 v11_1 v12_1 hC1 => ?_)
      (fun h => absurd h (by omega)))
  -- Iteration i = 1
  refine Entails.trans (by sep_perm)
    (partB_poly_iter_wp x29Val 1 (by omega) hCalls hAb v8_1 v9_1 v10_1 v11_1 v12_1 hC1
      (u 1) t30_1 t33_1 (kyberDecSer11PolyBytes (u 0)) (kyberDecSer11PolyBytes (u 0))
      ((ct1Dst.drop 352).take 352)
      hT30_1 hT33_1 (kyberDecSer11PolyBytes_length _) (kyberDecSer11PolyBytes_length _)
      (by simp [hCtDst])
      (fun _ t30_2 t33_2 hT30_2 hT33_2 v8_2 v9_2 v10_2 v11_2 v12_2 hC2 => ?_)
      (fun h => absurd h (by omega)))
  -- Iteration i = 2
  refine Entails.trans (by sep_perm)
    (partB_poly_iter_wp x29Val 2 (by omega) hCalls hAb v8_2 v9_2 v10_2 v11_2 v12_2 hC2
      (u 2) t30_2 t33_2 (kyberDecSer11PolyBytes (u 1)) (kyberDecSer11PolyBytes (u 1))
      (((ct1Dst.drop 352).drop 352).take 352)
      hT30_2 hT33_2 (kyberDecSer11PolyBytes_length _) (kyberDecSer11PolyBytes_length _)
      (by simp [hCtDst])
      (fun _ t30_3 t33_3 hT30_3 hT33_3 v8_3 v9_3 v10_3 v11_3 v12_3 hC3 => ?_)
      (fun h => absurd h (by omega)))
  -- Iteration i = 3
  refine Entails.trans (by sep_perm)
    (partB_poly_iter_wp x29Val 3 (by omega) hCalls hAb v8_3 v9_3 v10_3 v11_3 v12_3 hC3
      (u 3) t30_3 t33_3 (kyberDecSer11PolyBytes (u 2)) (kyberDecSer11PolyBytes (u 2))
      (((ct1Dst.drop 352).drop 352).drop 352)
      hT30_3 hT33_3 (kyberDecSer11PolyBytes_length _) (kyberDecSer11PolyBytes_length _)
      (by simp [hCtDst])
      (fun h => absurd h (by omega))
      (fun _ t30_4 t33_4 hT30_4 hT33_4 => ?_))
  -- Re-merge uBytes at 14576, ct1' at 24832, and uClob at 30576
  have hMerge30576 : (ptsTo (ab 0 + 30576#64) .full t30_4 ∗
      ptsTo (ab 0 + 30576#64 + 520#64) .full (uBytes.drop 520)) =
      ptsTo (ab 0 + 30576#64) .full (t30_4 ++ uBytes.drop 520) := by
    rw [ptsTo_append (addr := ab 0 + 30576#64) (dq := .full) (by omega), hT30_4]
  have hMergeCt :
      (ptsTo (ab 0 + BitVec.ofNat 64 (24832 + 352 * 0)) .full (kyberDecSer11PolyBytes (u 0)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (24832 + 352 * 1)) .full (kyberDecSer11PolyBytes (u 1)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (24832 + 352 * 2)) .full (kyberDecSer11PolyBytes (u 2)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (24832 + 352 * 3)) .full (kyberDecSer11PolyBytes (u 3))) =
      ptsTo (ab 0 + 24832#64) .full (kyberDecSer11PolyBytes (u 0) ++ kyberDecSer11PolyBytes (u 1) ++
        kyberDecSer11PolyBytes (u 2) ++ kyberDecSer11PolyBytes (u 3)) := by
    rw [ptsTo_append (addr := ab 0 + 24832#64) (dq := .full) (by simp [kyberDecSer11PolyBytes_length]),
        ptsTo_append (addr := ab 0 + 24832#64) (dq := .full) (by simp [kyberDecSer11PolyBytes_length]),
        ptsTo_append (addr := ab 0 + 24832#64) (dq := .full) (by simp [kyberDecSer11PolyBytes_length])]
    simp only [List.length_append, kyberDecSer11PolyBytes_length, sepConj_assoc]
    rw [show ab 0 + 24832#64 + BitVec.ofNat 64 352 = ab 0 + BitVec.ofNat 64 (24832 + 352 * 1) by bv_solve,
        show ab 0 + 24832#64 + BitVec.ofNat 64 (352 + 352) = ab 0 + BitVec.ofNat 64 (24832 + 352 * 2) by bv_solve,
        show ab 0 + 24832#64 + BitVec.ofNat 64 (352 + 352 + 352) = ab 0 + BitVec.ofNat 64 (24832 + 352 * 3) by bv_solve]
  refine Entails.trans ?_
    (hCont w14568' w16624' (t30_4 ++ uBytes.drop 520) t33_4 hW1' hW3'
      (by rw [List.length_append, hT30_4, hL30b]) hT33_4)
  rw [show (poly16ToBytes (u 0) ++ poly16ToBytes (u 1) ++ poly16ToBytes (u 2) ++ poly16ToBytes (u 3)) = uBytes from rfl,
      hSplit14576, ← hMergeCt, ← hMerge30576]
  sep_perm

/-! ## 6. Full-Stack Assembly (`b288..b332` → `b333`) -/

private theorem ptsTo_split_off {base : BitVec 64} {off k : Nat} {bs : List (BitVec 8)}
    (hk : k ≤ bs.length) (hLen : bs.length ≤ 2 ^ 64) :
    ptsTo (base + BitVec.ofNat 64 off) .full bs =
      (ptsTo (base + BitVec.ofNat 64 off) .full (bs.take k) ∗
       ptsTo (base + BitVec.ofNat 64 (off + k)) .full (bs.drop k)) := by
  have h1 := ptsTo_split_at (base := base + BitVec.ofNat 64 off) (dq := .full) (bs := bs) (k := k) hk hLen
  rw [h1, bv64_add_ofNat_assoc]

private theorem slice_eq_concat4 {s b0 b1 b2 b3 : List (BitVec 8)} {n : Nat}
    (hs : s.length = 4 * n)
    (h0 : s.take n = b0)
    (h1 : (s.drop n).take n = b1)
    (h2 : (s.drop (2 * n)).take n = b2)
    (h3 : (s.drop (3 * n)).take n = b3) :
    s = b0 ++ b1 ++ b2 ++ b3 := by
  have hD3 : s.drop (3 * n) = (s.drop (3 * n)).take n := by
    rw [List.take_of_length_le (by simp [hs]; omega)]
  have hD2 : s.drop (2 * n) = (s.drop (2 * n)).take n ++ s.drop (3 * n) := by
    have h := (List.take_append_drop n (s.drop (2 * n))).symm
    rw [List.drop_drop, show 2 * n + n = 3 * n by omega] at h
    exact h
  have hD1 : s.drop n = (s.drop n).take n ++ s.drop (2 * n) := by
    have h := (List.take_append_drop n (s.drop n)).symm
    rw [List.drop_drop, show n + n = 2 * n by omega] at h
    exact h
  calc s = s.take n ++ s.drop n := (List.take_append_drop n s).symm
    _ = s.take n ++ ((s.drop n).take n ++ s.drop (2 * n)) := congrArg (s.take n ++ ·) hD1
    _ = s.take n ++ ((s.drop n).take n ++ ((s.drop (2 * n)).take n ++ s.drop (3 * n))) :=
      congrArg (fun t => s.take n ++ ((s.drop n).take n ++ t)) hD2
    _ = s.take n ++ ((s.drop n).take n ++ ((s.drop (2 * n)).take n ++ (s.drop (3 * n)).take n)) :=
      congrArg (fun t => s.take n ++ ((s.drop n).take n ++ ((s.drop (2 * n)).take n ++ t))) hD3
    _ = b0 ++ b1 ++ b2 ++ b3 := by rw [h0, h1, h2, h3]; simp only [List.append_assoc]

private theorem slice_eq_poly4Bytes {stack : List (BitVec 8)} {off : Nat} {p : Fin 4 → Poly16}
    (hLen : off + 2048 ≤ stack.length)
    (hP : ∀ j : Fin 4, (stack.drop (off + 512 * j.val)).take 512 = poly16ToBytes (p j)) :
    (stack.drop off).take 2048 =
      poly16ToBytes (p 0) ++ poly16ToBytes (p 1) ++ poly16ToBytes (p 2) ++ poly16ToBytes (p 3) := by
  have hS : ((stack.drop off).take 2048).length = 4 * 512 := by simp; omega
  have hSub : ∀ k < 4, (((stack.drop off).take 2048).drop (512 * k)).take 512 =
      (stack.drop (off + 512 * k)).take 512 := by
    intro k hk
    rw [List.drop_take, List.take_take, show min 512 (2048 - 512 * k) = 512 by omega, List.drop_drop]
  exact slice_eq_concat4 hS
    (by simpa [List.drop_zero] using (hSub 0 (by omega)).trans (hP 0))
    ((hSub 1 (by omega)).trans (hP 1))
    ((hSub 2 (by omega)).trans (hP 2))
    ((hSub 3 (by omega)).trans (hP 3))

private theorem ptsTo_merge_off {base : BitVec 64} {off : Nat} {a b : List (BitVec 8)}
    (hLen : a.length + b.length ≤ 2 ^ 64) :
    (ptsTo (base + BitVec.ofNat 64 off) .full a ∗
     ptsTo (base + BitVec.ofNat 64 (off + a.length)) .full b) =
      ptsTo (base + BitVec.ofNat 64 off) .full (a ++ b) := by
  rw [ptsTo_append (addr := base + BitVec.ofNat 64 off) (dq := .full) hLen, bv64_add_ofNat_assoc]

private def ptsToList (base : BitVec 64) : Nat → List (List (BitVec 8)) → SepProp
  | _, [] => emp
  | off, [x] => ptsTo (base + BitVec.ofNat 64 off) .full x
  | off, x :: xs => ptsTo (base + BitVec.ofNat 64 off) .full x ∗ ptsToList base (off + x.length) xs

private theorem ptsTo_flatten_eq (base : BitVec 64) :
    ∀ (off : Nat) (xs : List (List (BitVec 8))),
      xs.flatten.length ≤ 2 ^ 64 →
      ptsTo (base + BitVec.ofNat 64 off) .full xs.flatten = ptsToList base off xs
  | _, [], _ => by simp [ptsToList, AtomSep.ptsTo_nil]
  | _, [x], _ => by simp [ptsToList]
  | off, x :: y :: rest, h => by
      simp only [List.flatten_cons, ptsToList]
      rw [ptsTo_append (addr := base + BitVec.ofNat 64 off) (dq := .full) (by simpa using h),
          bv64_add_ofNat_assoc]
      congr 1
      exact ptsTo_flatten_eq base (off + x.length) (y :: rest)
        (by simp only [List.flatten_cons, List.length_append] at h ⊢; omega)

private def sliceByLens (stack : List (BitVec 8)) : Nat → List Nat → List (List (BitVec 8))
  | _, [] => []
  | off, l :: ls => ((stack.drop off).take l) :: sliceByLens stack (off + l) ls

private theorem sliceByLens_flatten (stack : List (BitVec 8)) :
    ∀ (off : Nat) (lens : List Nat),
      off + lens.sum = stack.length →
      (sliceByLens stack off lens).flatten = stack.drop off
  | off, [], h => by
      simp only [sliceByLens, List.flatten_nil, List.sum_nil, Nat.add_zero] at h ⊢
      exact (List.drop_eq_nil_of_le (Nat.le_of_eq h.symm)).symm
  | off, l :: ls, h => by
      simp only [sliceByLens, List.flatten_cons]
      rw [sliceByLens_flatten stack (off + l) ls (by simp at h; omega)]
      rw [← List.drop_drop, List.take_append_drop]

private theorem drop_take_flatten_at :
    ∀ (xs : List (List (BitVec 8))) (k : Nat) (x : List (BitVec 8)),
      xs[k]? = some x →
      (xs.flatten.drop (xs.take k).flatten.length).take x.length = x
  | [], _, _, h => by simp at h
  | a :: rest, 0, x, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
      simp
  | a :: rest, k + 1, x, h => by
      simp only [List.getElem?_cons_succ] at h
      simp only [List.take, List.flatten_cons, List.length_append]
      rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append,
          Nat.add_sub_cancel_left]
      exact drop_take_flatten_at rest k x h

private inductive ChunksPres (P : Nat → Prop) : Nat → List (List (BitVec 8)) → List (List (BitVec 8)) → Prop
  | nil (off : Nat) : ChunksPres P off [] []
  | same {off off' : Nat} (a : List (BitVec 8)) {xs ys : List (List (BitVec 8))}
      (hOff : off' = off + a.length)
      (hRest : ChunksPres P off' xs ys) :
      ChunksPres P off (a :: xs) (a :: ys)
  | written {off off' : Nat} (a b : List (BitVec 8)) {xs ys : List (List (BitVec 8))}
      (hLen : a.length = b.length)
      (hOff : off' = off + a.length)
      (hW : ∀ j, off ≤ j → j < off' → P j)
      (hRest : ChunksPres P off' xs ys) :
      ChunksPres P off (a :: xs) (b :: ys)

private theorem ChunksPres.getElem?_eq {P : Nat → Prop} {off : Nat} {xs ys : List (List (BitVec 8))}
    (h : ChunksPres P off xs ys) :
    ∀ idx : Nat, ¬ P (off + idx) → xs.flatten[idx]? = ys.flatten[idx]? := by
  induction h with
  | nil _ => intro _ _; rfl
  | same a hOff hRest ih =>
      intro idx hNP
      simp only [List.flatten_cons]
      by_cases hLt : idx < a.length
      · rw [List.getElem?_append_left hLt, List.getElem?_append_left hLt]
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        exact ih (idx - a.length) (by rwa [hOff, Nat.add_assoc, Nat.add_sub_of_le (by omega)])
  | @written off0 off' a b _ _ hLen hOff hW hRest ih =>
      intro idx hNP
      simp only [List.flatten_cons]
      by_cases hLt : idx < a.length
      · exact absurd (hW (off0 + idx) (by omega) (by omega)) hNP
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hLen]
        exact ih (idx - b.length) (by rwa [hOff, ← hLen, Nat.add_assoc, Nat.add_sub_of_le (by omega)])

private theorem reencU_stack_props {stack w1600 w2096 w2128 w2160 w14560 w24832 w30576 w33136 w33664 w34016 : List (BitVec 8)}
    (hStack : stack.length = 34800)
    (hOff2150 : (stack.drop 144).take 16 = cst16_off2150Atom.bytes)
    (hOff2140 : (stack.drop 160).take 16 = cst16_off2140Atom.bytes)
    (hw1600 : w1600.length = 480) (hw2096 : w2096.length = 16) (hw2128 : w2128.length = 16)
    (hw2160 : w2160.length = 400) (hw14560 : w14560.length = 2072) (hw24832 : w24832.length = 1408)
    (hw30576 : w30576.length = 2048) (hw33136 : w33136.length = 520)
    (hw33664 : w33664.length = 352) (hw34016 : w34016.length = 352) :
    let sl (o l : Nat) := (stack.drop o).take l
    let chunks' : List (List (BitVec 8)) :=
      [ sl 0 144, sl 144 16, sl 160 16, sl 176 1424,
        w1600, sl 2080 16, w2096, sl 2112 16,
        w2128, sl 2144 16, w2160, sl 2560 1728,
        sl 4288 2048, sl 6336 2048, sl 8384 2048, sl 10432 2048,
        sl 12480 2080, w14560, sl 16632 8200, w24832,
        sl 26240 208, sl 26448 2048, sl 28496 2048, sl 30544 32,
        w30576, sl 32624 512, w33136, sl 33656 8,
        w33664, w34016, sl 34368 432 ]
    let stack' := chunks'.flatten
    stack'.length = 34800 ∧
    (stack'.drop 144).take 16 = cst16_off2150Atom.bytes ∧
    (stack'.drop 160).take 16 = cst16_off2140Atom.bytes ∧
    (stack'.drop 1600).take 480 = w1600 ∧
    (stack'.drop 2096).take 16 = w2096 ∧
    (stack'.drop 2128).take 16 = w2128 ∧
    (stack'.drop 24832).take 1408 = w24832 ∧
    (∀ idx < 34800, ¬ kyberDecReencUWritten idx → stack'[idx]? = stack[idx]?) := by
  intro sl chunks' stack'
  have hSl : ∀ o l, o + l ≤ 34800 → (sl o l).length = l := fun o l h => by simp [sl, hStack]; omega
  have hL : stack'.length = 34800 := by
    simp only [stack', chunks', List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append,
      hSl 0 144 (by omega), hSl 144 16 (by omega), hSl 160 16 (by omega), hSl 176 1424 (by omega),
      hw1600, hSl 2080 16 (by omega), hw2096, hSl 2112 16 (by omega), hw2128, hSl 2144 16 (by omega),
      hw2160, hSl 2560 1728 (by omega), hSl 4288 2048 (by omega), hSl 6336 2048 (by omega),
      hSl 8384 2048 (by omega), hSl 10432 2048 (by omega), hSl 12480 2080 (by omega), hw14560,
      hSl 16632 8200 (by omega), hw24832, hSl 26240 208 (by omega), hSl 26448 2048 (by omega),
      hSl 28496 2048 (by omega), hSl 30544 32 (by omega), hw30576, hSl 32624 512 (by omega),
      hw33136, hSl 33656 8 (by omega), hw33664, hw34016, hSl 34368 432 (by omega)]
  have hEx144 : (stack'.drop 144).take 16 = cst16_off2150Atom.bytes := by
    have h := drop_take_flatten_at chunks' 1 (sl 144 16) rfl
    have hO : (chunks'.take 1).flatten.length = 144 := by
      simp only [chunks', List.take, List.flatten_cons, List.flatten_nil, List.append_nil,
        hSl 0 144 (by omega)]
    rw [hO, hSl 144 16 (by omega)] at h
    exact h.trans hOff2150
  have hEx160 : (stack'.drop 160).take 16 = cst16_off2140Atom.bytes := by
    have h := drop_take_flatten_at chunks' 2 (sl 160 16) rfl
    have hO : (chunks'.take 2).flatten.length = 160 := by
      simp only [chunks', List.take, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.length_append, hSl 0 144 (by omega), hSl 144 16 (by omega)]
    rw [hO, hSl 160 16 (by omega)] at h
    exact h.trans hOff2140
  have hEx1600 : (stack'.drop 1600).take 480 = w1600 := by
    have h := drop_take_flatten_at chunks' 4 w1600 rfl
    have hO : (chunks'.take 4).flatten.length = 1600 := by
      simp only [chunks', List.take, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.length_append, hSl 0 144 (by omega), hSl 144 16 (by omega), hSl 160 16 (by omega),
        hSl 176 1424 (by omega)]
    rw [hO, hw1600] at h
    exact h
  have hEx2096 : (stack'.drop 2096).take 16 = w2096 := by
    have h := drop_take_flatten_at chunks' 6 w2096 rfl
    have hO : (chunks'.take 6).flatten.length = 2096 := by
      simp only [chunks', List.take, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.length_append, hSl 0 144 (by omega), hSl 144 16 (by omega), hSl 160 16 (by omega),
        hSl 176 1424 (by omega), hw1600, hSl 2080 16 (by omega)]
    rw [hO, hw2096] at h
    exact h
  have hEx2128 : (stack'.drop 2128).take 16 = w2128 := by
    have h := drop_take_flatten_at chunks' 8 w2128 rfl
    have hO : (chunks'.take 8).flatten.length = 2128 := by
      simp only [chunks', List.take, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.length_append, hSl 0 144 (by omega), hSl 144 16 (by omega), hSl 160 16 (by omega),
        hSl 176 1424 (by omega), hw1600, hSl 2080 16 (by omega), hw2096, hSl 2112 16 (by omega)]
    rw [hO, hw2128] at h
    exact h
  have hEx24832 : (stack'.drop 24832).take 1408 = w24832 := by
    have h := drop_take_flatten_at chunks' 19 w24832 rfl
    have hO : (chunks'.take 19).flatten.length = 24832 := by
      simp only [chunks', List.take, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.length_append, hSl 0 144 (by omega), hSl 144 16 (by omega), hSl 160 16 (by omega),
        hSl 176 1424 (by omega), hw1600, hSl 2080 16 (by omega), hw2096, hSl 2112 16 (by omega),
        hw2128, hSl 2144 16 (by omega), hw2160, hSl 2560 1728 (by omega), hSl 4288 2048 (by omega),
        hSl 6336 2048 (by omega), hSl 8384 2048 (by omega), hSl 10432 2048 (by omega),
        hSl 12480 2080 (by omega), hw14560, hSl 16632 8200 (by omega)]
    rw [hO, hw24832] at h
    exact h
  have hStackFlat : stack = (sliceByLens stack 0
      [144, 16, 16, 1424, 480, 16, 16, 16, 16, 16, 400, 1728,
       2048, 2048, 2048, 2048, 2080, 2072, 8200, 1408, 208,
       2048, 2048, 32, 2048, 512, 520, 8, 352, 352, 432]).flatten := by
    have h := sliceByLens_flatten stack 0
      [144, 16, 16, 1424, 480, 16, 16, 16, 16, 16, 400, 1728,
       2048, 2048, 2048, 2048, 2080, 2072, 8200, 1408, 208,
       2048, 2048, 32, 2048, 512, 520, 8, 352, 352, 432] (by simp [hStack])
    simpa [List.drop_zero] using h.symm
  have hCP : ChunksPres kyberDecReencUWritten 0 chunks'
      (sliceByLens stack 0
        [144, 16, 16, 1424, 480, 16, 16, 16, 16, 16, 400, 1728,
         2048, 2048, 2048, 2048, 2080, 2072, 8200, 1408, 208,
         2048, 2048, 32, 2048, 512, 520, 8, 352, 352, 432]) := by
    dsimp only [chunks', sliceByLens, sl]
    refine ChunksPres.same _ (by rw [hSl 0 144 (by omega)]) <|
      ChunksPres.same _ (by rw [hSl 144 16 (by omega)]) <|
      ChunksPres.same _ (by rw [hSl 160 16 (by omega)]) <|
      ChunksPres.same _ (by rw [hSl 176 1424 (by omega)]) <|
      ChunksPres.written _ _ (by rw [hw1600, hSl 1600 480 (by omega)]) (by rw [hw1600])
        (fun j h1 h2 => by simp [kyberDecReencUWritten]; omega) <|
      ChunksPres.same _ (by rw [hSl 2080 16 (by omega)]) <|
      ChunksPres.written _ _ (by rw [hw2096, hSl 2096 16 (by omega)]) (by rw [hw2096])
        (fun j h1 h2 => by simp [kyberDecReencUWritten]; omega) <|
      ChunksPres.same _ (by rw [hSl 2112 16 (by omega)]) <|
      ChunksPres.written _ _ (by rw [hw2128, hSl 2128 16 (by omega)]) (by rw [hw2128])
        (fun j h1 h2 => by simp [kyberDecReencUWritten]; omega) <|
      ChunksPres.same _ (by rw [hSl 2144 16 (by omega)]) <|
      ChunksPres.written _ _ (by rw [hw2160, hSl 2160 400 (by omega)]) (by rw [hw2160])
        (fun j h1 h2 => by simp [kyberDecReencUWritten]; omega) <|
      ChunksPres.same _ (by rw [hSl 2560 1728 (by omega)]) <|
      ChunksPres.same _ (by rw [hSl 4288 2048 (by omega)]) <|
      ChunksPres.same _ (by rw [hSl 6336 2048 (by omega)]) <|
      ChunksPres.same _ (by rw [hSl 8384 2048 (by omega)]) <|
      ChunksPres.same _ (by rw [hSl 10432 2048 (by omega)]) <|
      ChunksPres.same _ (by rw [hSl 12480 2080 (by omega)]) <|
      ChunksPres.written _ _ (by rw [hw14560, hSl 14560 2072 (by omega)]) (by rw [hw14560])
        (fun j h1 h2 => by simp [kyberDecReencUWritten]; omega) <|
      ChunksPres.same _ (by rw [hSl 16632 8200 (by omega)]) <|
      ChunksPres.written _ _ (by rw [hw24832, hSl 24832 1408 (by omega)]) (by rw [hw24832])
        (fun j h1 h2 => by simp [kyberDecReencUWritten]; omega) <|
      ChunksPres.same _ (by rw [hSl 26240 208 (by omega)]) <|
      ChunksPres.same _ (by rw [hSl 26448 2048 (by omega)]) <|
      ChunksPres.same _ (by rw [hSl 28496 2048 (by omega)]) <|
      ChunksPres.same _ (by rw [hSl 30544 32 (by omega)]) <|
      ChunksPres.written _ _ (by rw [hw30576, hSl 30576 2048 (by omega)]) (by rw [hw30576])
        (fun j h1 h2 => by simp [kyberDecReencUWritten]; omega) <|
      ChunksPres.same _ (by rw [hSl 32624 512 (by omega)]) <|
      ChunksPres.written _ _ (by rw [hw33136, hSl 33136 520 (by omega)]) (by rw [hw33136])
        (fun j h1 h2 => by simp [kyberDecReencUWritten]; omega) <|
      ChunksPres.same _ (by rw [hSl 33656 8 (by omega)]) <|
      ChunksPres.written _ _ (by rw [hw33664, hSl 33664 352 (by omega)]) (by rw [hw33664])
        (fun j h1 h2 => by simp [kyberDecReencUWritten]; omega) <|
      ChunksPres.written _ _ (by rw [hw34016, hSl 34016 352 (by omega)]) (by rw [hw34016])
        (fun j h1 h2 => by simp [kyberDecReencUWritten]; omega) <|
      ChunksPres.same _ (by rw [hSl 34368 432 (by omega)]) <|
      ChunksPres.nil 34800
  refine ⟨hL, hEx144, hEx160, hEx1600, hEx2096, hEx2128, hEx24832, ?_⟩
  intro idx _ hNW
  rw [hStackFlat]
  exact hCP.getElem?_eq idx (by simpa using hNW)

/-- Top-level Phase 7 theorem (`b288..b332` → `b333`) for `mlkemV5KyberDec_l1` under
    `kyberDecPlan` (= `keptAllocaPlan 34800`): computes `u'[0..3]` and `ct1'` (`1408` B at
    `[24832..26240)`), copies `e2` into the 3 split slots expected by `KyberDecV5ReencV`
    (`[1600..2080)`, `[2096..2112)`, `[2128..2144)`), preserves the spilled `.rodata` slots
    `cst16_off2150Atom.bytes` (`[144..160)`) and `cst16_off2140Atom.bytes` (`[160..176)`), and
    preserves every stack byte outside `kyberDecReencUWritten`. -/
theorem kyberDecV5_reencU_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp}
    {zetasPtr x29Val : BitVec 64} {F : SepProp}
    {stack e2Bytes : List (BitVec 8)}
    {a : Fin 4 → Fin 4 → Poly16} {r e1 : Fin 4 → Poly16}
    (hCalls : KyberDecReencUCallsOk envCtx)
    (hSym6 : envCtx.symAddr 6 = zetasPtr)
    (hSym8 : envCtx.symAddr 8 = zetasPtr + 134#64)
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hStackLen : stack.length = 34800)
    (hE2Len : e2Bytes.length = 512)
    (hOff2150 : (stack.drop 144).take 16 = cst16_off2150Atom.bytes)
    (hOff2140 : (stack.drop 160).take 16 = cst16_off2140Atom.bytes)
    (hA : ∀ i j : Fin 4, (stack.drop (4288 + 2048 * i.val + 512 * j.val)).take 512 = poly16ToBytes (a i j))
    (hR : ∀ i : Fin 4, (stack.drop (26448 + 512 * i.val)).take 512 = poly16ToBytes (r i))
    (hE1 : ∀ i : Fin 4, (stack.drop (28496 + 512 * i.val)).take 512 = poly16ToBytes (e1 i))
    (hE2 : (stack.drop 14560).take 512 = e2Bytes)
    (hCont : ∀ stack' : List (BitVec 8),
      let u : Fin 4 → Poly16 := fun i =>
        kyberDecUPoly (a i 0) (a i 1) (a i 2) (a i 3) (r 0) (r 1) (r 2) (r 3) (e1 i)
      stack'.length = 34800 →
      (stack'.drop 144).take 16 = cst16_off2150Atom.bytes →
      (stack'.drop 160).take 16 = cst16_off2140Atom.bytes →
      (stack'.drop 1600).take 480 = e2Bytes.take 480 →
      (stack'.drop 2096).take 16 = (e2Bytes.drop 480).take 16 →
      (stack'.drop 2128).take 16 = (e2Bytes.drop 496).take 16 →
      (stack'.drop 24832).take 1408 =
        kyberDecSer11PolyBytes (u 0) ++ kyberDecSer11PolyBytes (u 1) ++
        kyberDecSer11PolyBytes (u 2) ++ kyberDecSer11PolyBytes (u 3) →
      (∀ i : Fin 4, (stack'.drop (24832 + 352 * i.val)).take 352 = kyberDecSer11PolyBytes (u i)) →
      (∀ idx < 34800, ¬ kyberDecReencUWritten idx → stack'[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack' ∗ kyberDecReencURoSep envCtx zetasPtr .discarded ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit
        mlkemV5KyberDec_l1 kyberDecPlan post tailPost 333
        [.int .w64 (ab 0 + 12480#64), .int .w64 x29Val] []) :
    (ptsTo (ab 0) .full stack ∗ kyberDecReencURoSep envCtx zetasPtr .discarded ∗ F) ⊢
    arm64WpPromotedBlock envCtx cfg ab onExit
      mlkemV5KyberDec_l1 kyberDecPlan post tailPost 288 [.int .w64 x29Val] [] := by
  let sl (o l : Nat) : List (BitVec 8) := (stack.drop o).take l
  have hSlLen : ∀ o l, o + l ≤ 34800 → (sl o l).length = l := fun o l h => by
    simp [sl, hStackLen]; omega
  -- Split stack into two halves (0..12480 and 12480..34800) via sliceByLens_flatten + ptsTo_flatten_eq
  have hA0 : sl 4288 2048 = poly16ToBytes (a 0 0) ++ poly16ToBytes (a 0 1) ++ poly16ToBytes (a 0 2) ++ poly16ToBytes (a 0 3) :=
    slice_eq_poly4Bytes (by omega) (fun j => hA 0 j)
  have hA1 : sl 6336 2048 = poly16ToBytes (a 1 0) ++ poly16ToBytes (a 1 1) ++ poly16ToBytes (a 1 2) ++ poly16ToBytes (a 1 3) :=
    slice_eq_poly4Bytes (by omega) (fun j => hA 1 j)
  have hA2 : sl 8384 2048 = poly16ToBytes (a 2 0) ++ poly16ToBytes (a 2 1) ++ poly16ToBytes (a 2 2) ++ poly16ToBytes (a 2 3) :=
    slice_eq_poly4Bytes (by omega) (fun j => hA 2 j)
  have hA3 : sl 10432 2048 = poly16ToBytes (a 3 0) ++ poly16ToBytes (a 3 1) ++ poly16ToBytes (a 3 2) ++ poly16ToBytes (a 3 3) :=
    slice_eq_poly4Bytes (by omega) (fun j => hA 3 j)
  have hR' : sl 26448 2048 = poly16ToBytes (r 0) ++ poly16ToBytes (r 1) ++ poly16ToBytes (r 2) ++ poly16ToBytes (r 3) :=
    slice_eq_poly4Bytes (by omega) hR
  have hE1' : sl 28496 2048 = poly16ToBytes (e1 0) ++ poly16ToBytes (e1 1) ++ poly16ToBytes (e1 2) ++ poly16ToBytes (e1 3) :=
    slice_eq_poly4Bytes (by omega) hE1
  have hDrop34368 : sl 34368 432 = stack.drop 34368 := by
    simp [sl, List.take_of_length_le (by simp [hStackLen] : (stack.drop 34368).length ≤ 432)]
  let inLo : List (List (BitVec 8)) :=
    sliceByLens stack 0 [144, 16, 16, 1424, 480, 16, 16, 16, 16, 16, 400, 1728, 2048, 2048, 2048, 2048]
  let inHi : List (List (BitVec 8)) :=
    sliceByLens stack 12480 [2080, 512, 1560, 8200, 1408, 208, 2048, 2048, 32, 2048, 512, 520, 8, 352, 352, 432]
  have hInLoFlat : inLo.flatten = stack.take 12480 := by
    have h1 := sliceByLens_flatten (stack.take 12480) 0
      [144, 16, 16, 1424, 480, 16, 16, 16, 16, 16, 400, 1728, 2048, 2048, 2048, 2048]
      (by simp [hStackLen])
    have hEq : inLo = sliceByLens (stack.take 12480) 0
        [144, 16, 16, 1424, 480, 16, 16, 16, 16, 16, 400, 1728, 2048, 2048, 2048, 2048] := by
      have hSub : ∀ o l, o + l ≤ 12480 → ((stack.take 12480).drop o).take l = (stack.drop o).take l := fun o l h => by
        rw [List.drop_take, List.take_take, show min l (12480 - o) = l by omega]
      dsimp only [inLo, sliceByLens]
      simp only [hSub 0 144 (by omega), hSub 144 16 (by omega), hSub 160 16 (by omega),
        hSub 176 1424 (by omega), hSub 1600 480 (by omega), hSub 2080 16 (by omega),
        hSub 2096 16 (by omega), hSub 2112 16 (by omega), hSub 2128 16 (by omega),
        hSub 2144 16 (by omega), hSub 2160 400 (by omega), hSub 2560 1728 (by omega),
        hSub 4288 2048 (by omega), hSub 6336 2048 (by omega), hSub 8384 2048 (by omega),
        hSub 10432 2048 (by omega)]
    rw [hEq, h1, List.drop_zero]
  have hInHiFlat : inHi.flatten = stack.drop 12480 :=
    sliceByLens_flatten stack 12480
      [2080, 512, 1560, 8200, 1408, 208, 2048, 2048, 32, 2048, 512, 520, 8, 352, 352, 432]
      (by simp [hStackLen])
  let FPresLo : SepProp :=
    ptsTo (ab 0 + BitVec.ofNat 64 0) .full (sl 0 144) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 176) .full (sl 176 1424) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 2080) .full (sl 2080 16) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 2112) .full (sl 2112 16) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 2144) .full (sl 2144 16) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 2560) .full (sl 2560 1728)
  let FPresHi : SepProp :=
    ptsTo (ab 0 + BitVec.ofNat 64 12480) .full (sl 12480 2080) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 16632) .full (sl 16632 8200) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 26240) .full (sl 26240 208) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 30544) .full (sl 30544 32) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 32624) .full (sl 32624 512) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 33656) .full (sl 33656 8) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 34368) .full (stack.drop 34368)
  let FPres : SepProp := FPresLo ∗ FPresHi ∗ F
  let FPartA : SepProp :=
    ptsTo (ab 0 + BitVec.ofNat 64 15072) .full (sl 15072 1560) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 24832) .full (sl 24832 1408) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 33136) .full (sl 33136 520) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 33664) .full (sl 33664 352) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 34016) .full (sl 34016 352) ∗
    ptsTo (envCtx.symAddr 45) .discarded cst8_off128Atom.bytes ∗
    ptsTo (envCtx.symAddr 46) .discarded cst8_off120Atom.bytes ∗
    ptsTo (envCtx.symAddr 47) .discarded cst8_off118Atom.bytes ∗ FPres
  have hInSplitLo : ptsTo (ab 0) .full (stack.take 12480) ⊢
      (ptsTo (ab 0 + 144#64) .full cst16_off2150Atom.bytes ∗
       ptsTo (ab 0 + 160#64) .full cst16_off2140Atom.bytes ∗
       ptsTo (ab 0 + 1600#64) .full (sl 1600 480) ∗
       ptsTo (ab 0 + 2096#64) .full (sl 2096 16) ∗
       ptsTo (ab 0 + 2128#64) .full (sl 2128 16) ∗
       ptsTo (ab 0 + 2160#64) .full (sl 2160 400) ∗
       poly4Sep (ab 0 + 4288#64) (a 0) ∗
       poly4Sep (ab 0 + 6336#64) (a 1) ∗
       poly4Sep (ab 0 + 8384#64) (a 2) ∗
       poly4Sep (ab 0 + 10432#64) (a 3) ∗ FPresLo) := by
    rw [← hInLoFlat, show ptsTo (ab 0) .full inLo.flatten = ptsTo (ab 0 + BitVec.ofNat 64 0) .full inLo.flatten by
      simp [BitVec.add_zero], ptsTo_flatten_eq (ab 0) 0 inLo (by rw [hInLoFlat]; simp [hStackLen])]
    dsimp only [inLo, sliceByLens, ptsToList, FPresLo]
    simp only [hSlLen 0 144 (by omega), hSlLen 144 16 (by omega), hSlLen 160 16 (by omega),
      hSlLen 176 1424 (by omega), hSlLen 1600 480 (by omega), hSlLen 2080 16 (by omega),
      hSlLen 2096 16 (by omega), hSlLen 2112 16 (by omega), hSlLen 2128 16 (by omega),
      hSlLen 2144 16 (by omega), hSlLen 2160 400 (by omega), hSlLen 2560 1728 (by omega),
      hSlLen 4288 2048 (by omega), hSlLen 6336 2048 (by omega), hSlLen 8384 2048 (by omega),
      Nat.reduceAdd, sl]
    rw [hOff2150, hOff2140, show (stack.drop 4288).take 2048 = _ from hA0,
        show (stack.drop 6336).take 2048 = _ from hA1, show (stack.drop 8384).take 2048 = _ from hA2,
        show (stack.drop 10432).take 2048 = _ from hA3,
        ← poly4Sep_eq_ptsTo_concat, ← poly4Sep_eq_ptsTo_concat,
        ← poly4Sep_eq_ptsTo_concat, ← poly4Sep_eq_ptsTo_concat]
    sep_perm
  have hInSplitHi : ptsTo (ab 0 + BitVec.ofNat 64 12480) .full (stack.drop 12480) ⊢
      (ptsTo (ab 0 + 14560#64) .full e2Bytes ∗
       ptsTo (ab 0 + BitVec.ofNat 64 15072) .full (sl 15072 1560) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 24832) .full (sl 24832 1408) ∗
       poly4Sep (ab 0 + 26448#64) r ∗
       poly4Sep (ab 0 + 28496#64) e1 ∗
       ptsTo (ab 0 + 30576#64) .full (sl 30576 2048) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 33136) .full (sl 33136 520) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 33664) .full (sl 33664 352) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 34016) .full (sl 34016 352) ∗ FPresHi) := by
    rw [← hInHiFlat, ptsTo_flatten_eq (ab 0) 12480 inHi (by rw [hInHiFlat]; simp [hStackLen])]
    dsimp only [inHi, sliceByLens, ptsToList, FPresHi]
    simp only [hSlLen 12480 2080 (by omega), hSlLen 14560 512 (by omega), hSlLen 15072 1560 (by omega),
      hSlLen 16632 8200 (by omega), hSlLen 24832 1408 (by omega), hSlLen 26240 208 (by omega),
      hSlLen 26448 2048 (by omega), hSlLen 28496 2048 (by omega), hSlLen 30544 32 (by omega),
      hSlLen 30576 2048 (by omega), hSlLen 32624 512 (by omega), hSlLen 33136 520 (by omega),
      hSlLen 33656 8 (by omega), hSlLen 33664 352 (by omega), hSlLen 34016 352 (by omega),
      Nat.reduceAdd, sl]
    rw [hE2, show (stack.drop 26448).take 2048 = _ from hR',
        show (stack.drop 28496).take 2048 = _ from hE1',
        show (stack.drop 34368).take 432 = stack.drop 34368 from hDrop34368,
        ← poly4Sep_eq_ptsTo_concat, ← poly4Sep_eq_ptsTo_concat]
    sep_perm
  have hInSplit : ptsTo (ab 0) .full stack =
      (ptsTo (ab 0) .full (stack.take 12480) ∗ ptsTo (ab 0 + BitVec.ofNat 64 12480) .full (stack.drop 12480)) :=
    ptsTo_split_at (base := ab 0) (dq := .full) (bs := stack) (k := 12480) (by omega) (by omega)
  -- Run Part A: b288..b326 → b327
  refine Entails.trans (by
    rw [hInSplit]; unfold kyberDecReencURoSep
    refine Entails.trans (sepConj_mono (sepConj_mono hInSplitLo hInSplitHi) (Entails.refl _)) ?_
    dsimp only [FPartA, FPres]; sep_perm)
    (partA_b288_to_b327_wp (F := FPartA) zetasPtr x29Val hCalls hSym6 hSym8 hAb a r e1
      e2Bytes (sl 1600 480) (sl 2096 16) (sl 2128 16) (sl 2160 400) (sl 30576 2048)
      hE2Len (hSlLen 1600 480 (by omega)) (hSlLen 2096 16 (by omega)) (hSlLen 2128 16 (by omega))
      (hSlLen 2160 400 (by omega)) (hSlLen 30576 2048 (by omega))
      fun accBs1 spBs1 hAcc1 hSp1 => ?_)
  -- Prepare slices for Part B:
  -- 1) spBs1 [2160..2560) -> [2160..2496) (336 B) + [2496..2560) (64 B)
  have hSplitSp := ptsTo_split_off (base := ab 0) (off := 2160) (k := 336) (bs := spBs1)
    (by omega) (by omega)
  -- 2) accBs1 [14560..15072) (512 B) + sl 15072 1560 [15072..16632) -> mid14560 (2072 B)
  --    split into [14560..14568) (8) + [14568..14576) (8) + [14576..16624) (2048) + [16624..16632) (8)
  let mid14560 := accBs1 ++ sl 15072 1560
  have hMidLen : mid14560.length = 2072 := by rw [List.length_append, hAcc1, hSlLen 15072 1560 (by omega)]
  have hMergeMid : (ptsTo (ab 0 + 14560#64) .full accBs1 ∗
      ptsTo (ab 0 + BitVec.ofNat 64 15072) .full (sl 15072 1560)) =
      ptsTo (ab 0 + BitVec.ofNat 64 14560) .full mid14560 := by
    have h := ptsTo_merge_off (base := ab 0) (off := 14560) (a := accBs1) (b := sl 15072 1560)
      (by rw [hAcc1, hSlLen 15072 1560 (by omega)]; omega)
    simpa [hAcc1, mid14560] using h
  have hSplitM1 := ptsTo_split_off (base := ab 0) (off := 14560) (k := 8) (bs := mid14560) (by omega) (by omega)
  have hSplitM2 := ptsTo_split_off (base := ab 0) (off := 14568) (k := 8) (bs := mid14560.drop 8) (by simp [hMidLen]) (by simp [hMidLen])
  have hSplitM3 := ptsTo_split_off (base := ab 0) (off := 14576) (k := 2048) (bs := mid14560.drop 16) (by simp [hMidLen]) (by simp [hMidLen])
  simp only [List.drop_drop] at hSplitM2 hSplitM3
  let u : Fin 4 → Poly16 := fun i =>
    kyberDecUPoly (a i 0) (a i 1) (a i 2) (a i 3) (r 0) (r 1) (r 2) (r 3) (e1 i)
  let FPartB : SepProp :=
    ptsTo zetasPtr .discarded zetaAtom.bytes ∗
    ptsTo (ab 0 + 144#64) .full cst16_off2150Atom.bytes ∗
    ptsTo (ab 0 + 160#64) .full cst16_off2140Atom.bytes ∗
    ptsTo (ab 0 + 1600#64) .full (e2Bytes.take 480) ∗
    ptsTo (ab 0 + 2096#64) .full ((e2Bytes.drop 480).take 16) ∗
    ptsTo (ab 0 + 2128#64) .full ((e2Bytes.drop 496).take 16) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 2160) .full (spBs1.take 336) ∗
    poly4Sep (ab 0 + 4288#64) (a 0) ∗
    poly4Sep (ab 0 + 6336#64) (a 1) ∗
    poly4Sep (ab 0 + 8384#64) (a 2) ∗
    poly4Sep (ab 0 + 10432#64) (a 3) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 14560) .full (mid14560.take 8) ∗
    poly4Sep (ab 0 + 26448#64) r ∗
    poly4Sep (ab 0 + 28496#64) e1 ∗ FPres
  -- Run Part B: b327..b332 → b333
  refine Entails.trans (by
    dsimp only [FPartA, FPartB]
    have hPre :
        (ptsTo (ab 0 + 2160#64) .full spBs1 ∗
         ptsTo (ab 0 + 14560#64) .full accBs1 ∗
         ptsTo (ab 0 + BitVec.ofNat 64 15072) .full (sl 15072 1560)) =
        (ptsTo (ab 0 + BitVec.ofNat 64 2160) .full (spBs1.take 336) ∗
         ptsTo (ab 0 + 2496#64) .full (spBs1.drop 336) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 14560) .full (mid14560.take 8) ∗
         ptsTo (ab 0 + 14568#64) .full ((mid14560.drop 8).take 8) ∗
         ptsTo (ab 0 + 14576#64) .full ((mid14560.drop 16).take 2048) ∗
         ptsTo (ab 0 + 16624#64) .full (mid14560.drop 2064)) := by
      rw [hMergeMid, hSplitM1, hSplitM2, hSplitM3]
      rw [show ab 0 + 2160#64 = ab 0 + BitVec.ofNat 64 2160 from rfl, hSplitSp]
      sep_perm
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono (Entails.of_eq hPre) (Entails.refl _)) (by sep_perm)))
    (partB_b327_to_b333_wp (F := FPartB) x29Val hCalls hAb u
      (spBs1.drop 336) ((mid14560.drop 8).take 8) ((mid14560.drop 16).take 2048) (mid14560.drop 2064)
      (sl 24832 1408) (sl 33136 520) (sl 33664 352) (sl 34016 352)
      (by simp [hSp1]) (by simp [hMidLen]) (by simp [hMidLen]) (by simp [hMidLen])
      (hSlLen 24832 1408 (by omega)) (hSlLen 33136 520 (by omega))
      (hSlLen 33664 352 (by omega)) (hSlLen 34016 352 (by omega))
      fun w14568' w16624' uClob tmp33136' hW1' hW3' hUClob hT33' => ?_)
  -- Reassemble stack' from all 31 slices
  let ct1' := kyberDecSer11PolyBytes (u 0) ++ kyberDecSer11PolyBytes (u 1) ++
    kyberDecSer11PolyBytes (u 2) ++ kyberDecSer11PolyBytes (u 3)
  let s2160' := spBs1.take 336 ++ ser11StackConstsBytes
  let s14560' := mid14560.take 8 ++ w14568' ++
    (poly16ToBytes (u 0) ++ poly16ToBytes (u 1) ++ poly16ToBytes (u 2) ++ poly16ToBytes (u 3)) ++ w16624'
  have hL_e2_0 : (e2Bytes.take 480).length = 480 := by simp [hE2Len]
  have hL_e2_1 : ((e2Bytes.drop 480).take 16).length = 16 := by simp [hE2Len]
  have hL_e2_2 : ((e2Bytes.drop 496).take 16).length = 16 := by simp [hE2Len]
  have hL_s2160' : s2160'.length = 400 := by
    simp [s2160', hSp1, ser11StackConstsBytes_length]
  have hL_s14560' : s14560'.length = 2072 := by
    simp [s14560', hMidLen, hW1', hW3', poly16ToBytes_length]
  have hL_ct1' : ct1'.length = 1408 := by simp [ct1', kyberDecSer11PolyBytes_length]
  rcases reencU_stack_props hStackLen hOff2150 hOff2140 hL_e2_0 hL_e2_1 hL_e2_2 hL_s2160'
      hL_s14560' hL_ct1' hUClob hT33' (kyberDecSer11PolyBytes_length _) (kyberDecSer11PolyBytes_length _) with
    ⟨hStack'Len, hOut144, hOut160, hOutE2_0, hOutE2_30, hOutE2_31, hOutCt1, hPres⟩
  let stack' : List (BitVec 8) :=
    ([ sl 0 144, sl 144 16, sl 160 16, sl 176 1424,
       e2Bytes.take 480, sl 2080 16, (e2Bytes.drop 480).take 16, sl 2112 16,
       (e2Bytes.drop 496).take 16, sl 2144 16, s2160', sl 2560 1728,
       sl 4288 2048, sl 6336 2048, sl 8384 2048, sl 10432 2048,
       sl 12480 2080, s14560', sl 16632 8200, ct1',
       sl 26240 208, sl 26448 2048, sl 28496 2048, sl 30544 32,
       uClob, sl 32624 512, tmp33136', sl 33656 8,
       kyberDecSer11PolyBytes (u 3), kyberDecSer11PolyBytes (u 3), sl 34368 432 ] : List (List (BitVec 8))).flatten
  have hOutCtPoly : ∀ i : Fin 4, (stack'.drop (24832 + 352 * i.val)).take 352 = kyberDecSer11PolyBytes (u i) := by
    intro i
    have h1 : (stack'.drop (24832 + 352 * i.val)).take 352 = (((stack'.drop 24832).take 1408).drop (352 * i.val)).take 352 := by
      rw [List.drop_take, List.take_take, show min 352 (1408 - 352 * i.val) = 352 by omega, List.drop_drop]
    rw [h1, hOutCt1]
    have hCtList : ct1' = ([kyberDecSer11PolyBytes (u 0), kyberDecSer11PolyBytes (u 1),
        kyberDecSer11PolyBytes (u 2), kyberDecSer11PolyBytes (u 3)] : List (List (BitVec 8))).flatten := by
      simp [ct1', List.append_assoc]
    rw [hCtList]
    fin_cases i
    · simp [kyberDecSer11PolyBytes_length]
    · simp [kyberDecSer11PolyBytes_length]
    · simpa [kyberDecSer11PolyBytes_length] using
        drop_take_flatten_at [kyberDecSer11PolyBytes (u 0), kyberDecSer11PolyBytes (u 1),
          kyberDecSer11PolyBytes (u 2), kyberDecSer11PolyBytes (u 3)] 2 (kyberDecSer11PolyBytes (u 2)) rfl
    · simpa [kyberDecSer11PolyBytes_length] using
        drop_take_flatten_at [kyberDecSer11PolyBytes (u 0), kyberDecSer11PolyBytes (u 1),
          kyberDecSer11PolyBytes (u 2), kyberDecSer11PolyBytes (u 3)] 3 (kyberDecSer11PolyBytes (u 3)) rfl
  -- Merge all 35 ptsTo pieces back into ptsTo (ab 0) .full stack' via ptsTo_flatten_eq
  let chunksLo : List (List (BitVec 8)) :=
    [ sl 0 144, sl 144 16, sl 160 16, sl 176 1424,
      e2Bytes.take 480, sl 2080 16, (e2Bytes.drop 480).take 16, sl 2112 16,
      (e2Bytes.drop 496).take 16, sl 2144 16, spBs1.take 336, ser11StackConstsBytes,
      sl 2560 1728, sl 4288 2048, sl 6336 2048, sl 8384 2048, sl 10432 2048 ]
  let chunksHi : List (List (BitVec 8)) :=
    [ sl 12480 2080, mid14560.take 8, w14568',
      poly16ToBytes (u 0) ++ poly16ToBytes (u 1) ++ poly16ToBytes (u 2) ++ poly16ToBytes (u 3),
      w16624', sl 16632 8200, ct1', sl 26240 208,
      sl 26448 2048, sl 28496 2048, sl 30544 32, uClob,
      sl 32624 512, tmp33136', sl 33656 8,
      kyberDecSer11PolyBytes (u 3), kyberDecSer11PolyBytes (u 3), stack.drop 34368 ]
  have hStack'Flat : stack' = chunksLo.flatten ++ chunksHi.flatten := by
    simp only [stack', chunksLo, chunksHi, s2160', s14560', hDrop34368, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc]
  have hLoFlatLen : chunksLo.flatten.length = 12480 := by
    simp only [chunksLo, List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append,
      hSlLen 0 144 (by omega), hSlLen 144 16 (by omega), hSlLen 160 16 (by omega),
      hSlLen 176 1424 (by omega), hL_e2_0, hSlLen 2080 16 (by omega), hL_e2_1,
      hSlLen 2112 16 (by omega), hL_e2_2, hSlLen 2144 16 (by omega),
      show (spBs1.take 336).length = 336 by simp [hSp1], ser11StackConstsBytes_length,
      hSlLen 2560 1728 (by omega), hSlLen 4288 2048 (by omega), hSlLen 6336 2048 (by omega),
      hSlLen 8384 2048 (by omega), hSlLen 10432 2048 (by omega)]
  have hHiFlatLen : chunksHi.flatten.length = 22320 := by
    have hS' : stack'.length = 34800 := hStack'Len
    have h1 : stack'.length = chunksLo.flatten.length + chunksHi.flatten.length := by
      rw [hStack'Flat, List.length_append]
    omega
  have hPtsLo : ptsTo (ab 0) .full chunksLo.flatten =
      (ptsTo (ab 0 + BitVec.ofNat 64 0) .full (sl 0 144) ∗
       ptsTo (ab 0 + 144#64) .full cst16_off2150Atom.bytes ∗
       ptsTo (ab 0 + 160#64) .full cst16_off2140Atom.bytes ∗
       ptsTo (ab 0 + BitVec.ofNat 64 176) .full (sl 176 1424) ∗
       ptsTo (ab 0 + 1600#64) .full (e2Bytes.take 480) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 2080) .full (sl 2080 16) ∗
       ptsTo (ab 0 + 2096#64) .full ((e2Bytes.drop 480).take 16) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 2112) .full (sl 2112 16) ∗
       ptsTo (ab 0 + 2128#64) .full ((e2Bytes.drop 496).take 16) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 2144) .full (sl 2144 16) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 2160) .full (spBs1.take 336) ∗
       ptsTo (ab 0 + 2496#64) .full ser11StackConstsBytes ∗
       ptsTo (ab 0 + BitVec.ofNat 64 2560) .full (sl 2560 1728) ∗
       poly4Sep (ab 0 + 4288#64) (a 0) ∗
       poly4Sep (ab 0 + 6336#64) (a 1) ∗
       poly4Sep (ab 0 + 8384#64) (a 2) ∗
       poly4Sep (ab 0 + 10432#64) (a 3)) := by
    have hF := ptsTo_flatten_eq (ab 0) 0 chunksLo (by omega)
    rw [show ab 0 + BitVec.ofNat 64 0 = ab 0 by simp [BitVec.add_zero]] at hF
    rw [hF]
    dsimp only [chunksLo, ptsToList]
    simp only [hSlLen 0 144 (by omega), hSlLen 144 16 (by omega), hSlLen 160 16 (by omega),
      hSlLen 176 1424 (by omega), hL_e2_0, hSlLen 2080 16 (by omega), hL_e2_1,
      hSlLen 2112 16 (by omega), hL_e2_2, hSlLen 2144 16 (by omega),
      show (spBs1.take 336).length = 336 by simp [hSp1], ser11StackConstsBytes_length,
      hSlLen 2560 1728 (by omega), hSlLen 4288 2048 (by omega), hSlLen 6336 2048 (by omega),
      hSlLen 8384 2048 (by omega), Nat.reduceAdd]
    rw [poly4Sep_eq_ptsTo_concat, poly4Sep_eq_ptsTo_concat, poly4Sep_eq_ptsTo_concat,
        poly4Sep_eq_ptsTo_concat, ← hA0, ← hA1, ← hA2, ← hA3, ← hOff2150, ← hOff2140]
  have hPtsHi : ptsTo (ab 0 + BitVec.ofNat 64 12480) .full chunksHi.flatten =
      (ptsTo (ab 0 + BitVec.ofNat 64 12480) .full (sl 12480 2080) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 14560) .full (mid14560.take 8) ∗
       ptsTo (ab 0 + 14568#64) .full w14568' ∗
       ptsTo (ab 0 + 14576#64) .full (poly16ToBytes (u 0) ++ poly16ToBytes (u 1) ++
         poly16ToBytes (u 2) ++ poly16ToBytes (u 3)) ∗
       ptsTo (ab 0 + 16624#64) .full w16624' ∗
       ptsTo (ab 0 + BitVec.ofNat 64 16632) .full (sl 16632 8200) ∗
       ptsTo (ab 0 + 24832#64) .full ct1' ∗
       ptsTo (ab 0 + BitVec.ofNat 64 26240) .full (sl 26240 208) ∗
       poly4Sep (ab 0 + 26448#64) r ∗
       poly4Sep (ab 0 + 28496#64) e1 ∗
       ptsTo (ab 0 + BitVec.ofNat 64 30544) .full (sl 30544 32) ∗
       ptsTo (ab 0 + 30576#64) .full uClob ∗
       ptsTo (ab 0 + BitVec.ofNat 64 32624) .full (sl 32624 512) ∗
       ptsTo (ab 0 + 33136#64) .full tmp33136' ∗
       ptsTo (ab 0 + BitVec.ofNat 64 33656) .full (sl 33656 8) ∗
       ptsTo (ab 0 + 33664#64) .full (kyberDecSer11PolyBytes (u 3)) ∗
       ptsTo (ab 0 + 34016#64) .full (kyberDecSer11PolyBytes (u 3)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 34368) .full (stack.drop 34368)) := by
    have hF := ptsTo_flatten_eq (ab 0) 12480 chunksHi (by omega)
    rw [hF]
    dsimp only [chunksHi, ptsToList]
    simp only [hSlLen 12480 2080 (by omega), show (mid14560.take 8).length = 8 by simp [hMidLen],
      hW1', show (poly16ToBytes (u 0) ++ poly16ToBytes (u 1) ++ poly16ToBytes (u 2) ++ poly16ToBytes (u 3)).length = 2048 by
        simp [poly16ToBytes_length],
      hW3', hSlLen 16632 8200 (by omega), hL_ct1', hSlLen 26240 208 (by omega),
      hSlLen 26448 2048 (by omega), hSlLen 28496 2048 (by omega), hSlLen 30544 32 (by omega),
      hUClob, hSlLen 32624 512 (by omega), hT33', hSlLen 33656 8 (by omega),
      kyberDecSer11PolyBytes_length, Nat.reduceAdd]
    rw [poly4Sep_eq_ptsTo_concat, poly4Sep_eq_ptsTo_concat, ← hR', ← hE1']
  have hStack'Pts : ptsTo (ab 0) .full stack' =
      (ptsTo (ab 0) .full chunksLo.flatten ∗ ptsTo (ab 0 + BitVec.ofNat 64 12480) .full chunksHi.flatten) := by
    rw [hStack'Flat, ptsTo_append (addr := ab 0) (dq := .full) (by omega), hLoFlatLen]
  refine Entails.trans ?_
    (hCont stack' hStack'Len hOut144 hOut160 hOutE2_0 hOutE2_30 hOutE2_31 hOutCt1 hOutCtPoly hPres)
  -- Split into 3 small sep_perm steps (each ≤ 18 atoms)
  let PLoOut : SepProp :=
    ptsTo (ab 0 + 144#64) .full cst16_off2150Atom.bytes ∗
    ptsTo (ab 0 + 160#64) .full cst16_off2140Atom.bytes ∗
    ptsTo (ab 0 + 1600#64) .full (e2Bytes.take 480) ∗
    ptsTo (ab 0 + 2096#64) .full ((e2Bytes.drop 480).take 16) ∗
    ptsTo (ab 0 + 2128#64) .full ((e2Bytes.drop 496).take 16) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 2160) .full (spBs1.take 336) ∗
    ptsTo (ab 0 + 2496#64) .full ser11StackConstsBytes ∗
    poly4Sep (ab 0 + 4288#64) (a 0) ∗
    poly4Sep (ab 0 + 6336#64) (a 1) ∗
    poly4Sep (ab 0 + 8384#64) (a 2) ∗
    poly4Sep (ab 0 + 10432#64) (a 3)
  let PHiOut : SepProp :=
    ptsTo (ab 0 + BitVec.ofNat 64 14560) .full (mid14560.take 8) ∗
    ptsTo (ab 0 + 14568#64) .full w14568' ∗
    ptsTo (ab 0 + 14576#64) .full (poly16ToBytes (u 0) ++ poly16ToBytes (u 1) ++
      poly16ToBytes (u 2) ++ poly16ToBytes (u 3)) ∗
    ptsTo (ab 0 + 16624#64) .full w16624' ∗
    ptsTo (ab 0 + 24832#64) .full ct1' ∗
    poly4Sep (ab 0 + 26448#64) r ∗
    poly4Sep (ab 0 + 28496#64) e1 ∗
    ptsTo (ab 0 + 30576#64) .full uClob ∗
    ptsTo (ab 0 + 33136#64) .full tmp33136' ∗
    ptsTo (ab 0 + 33664#64) .full (kyberDecSer11PolyBytes (u 3)) ∗
    ptsTo (ab 0 + 34016#64) .full (kyberDecSer11PolyBytes (u 3))
  have hStep1 :
      (ptsTo (ab 0 + 2496#64) .full ser11StackConstsBytes ∗
       ptsTo (ab 0 + 14568#64) .full w14568' ∗
       ptsTo (ab 0 + 14576#64) .full (poly16ToBytes (u 0) ++ poly16ToBytes (u 1) ++
         poly16ToBytes (u 2) ++ poly16ToBytes (u 3)) ∗
       ptsTo (ab 0 + 16624#64) .full w16624' ∗
       ptsTo (ab 0 + 24832#64) .full ct1' ∗
       ptsTo (ab 0 + 30576#64) .full uClob ∗
       ptsTo (ab 0 + 33136#64) .full tmp33136' ∗
       ptsTo (ab 0 + 33664#64) .full (kyberDecSer11PolyBytes (u 3)) ∗
       ptsTo (ab 0 + 34016#64) .full (kyberDecSer11PolyBytes (u 3)) ∗
       ptsTo (envCtx.symAddr 45) .discarded cst8_off128Atom.bytes ∗
       ptsTo (envCtx.symAddr 46) .discarded cst8_off120Atom.bytes ∗
       ptsTo (envCtx.symAddr 47) .discarded cst8_off118Atom.bytes ∗ FPartB) ⊢
      (PLoOut ∗ PHiOut ∗ kyberDecReencURoSep envCtx zetasPtr .discarded ∗ FPres) := by
    dsimp only [FPartB, PLoOut, PHiOut, kyberDecReencURoSep]; sep_perm
  have hLoCombine : (PLoOut ∗ FPresLo) ⊢ ptsTo (ab 0) .full chunksLo.flatten := by
    rw [hPtsLo]; dsimp only [PLoOut, FPresLo]; sep_perm
  have hHiCombine : (PHiOut ∗ FPresHi) ⊢ ptsTo (ab 0 + BitVec.ofNat 64 12480) .full chunksHi.flatten := by
    rw [hPtsHi]; dsimp only [PHiOut, FPresHi]; sep_perm
  refine Entails.trans hStep1 ?_
  rw [hStack'Pts]
  refine Entails.trans (by dsimp only [FPres]; sep_perm :
      (PLoOut ∗ PHiOut ∗ kyberDecReencURoSep envCtx zetasPtr .discarded ∗ FPres) ⊢
      (((PLoOut ∗ FPresLo) ∗ (PHiOut ∗ FPresHi)) ∗ kyberDecReencURoSep envCtx zetasPtr .discarded ∗ F)) ?_
  exact sepConj_mono (sepConj_mono hLoCombine hHiCombine) (Entails.refl _)

end

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecV5ReencU
