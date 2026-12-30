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
public import LibsignalBinary.Proofs.Crypto.MlKem.GenKpV5DotSer -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdPure
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt
import ProofLib.Arm64.Sep.Tactics
import LibsignalBinary.Proofs.Common.FastSep

/-!
# ProofLib V5 Phase 3 (`b176..b204 -> b205`) for `generate_keypair_compressed`

Verifies:
- **Part 1 (`b176..b178 -> b179`)**: `memset(base + 0x4410, 0, 1536)`, packing `sigma‖3`,
  `sigma‖4`, `sigma‖5` into `[0x7370..0x73d3)`, `2× keccak2<136, 0x1f>` (`SHAKE-256`, 128 B each),
  and copying the `3 × 128` B PRF outputs contiguously into `[0x6cf0..0x6e70)`.
- **Part 2 (`b179..b204 -> b205`)**: Pure Tier-1 `BufReaches` 3-polynomial loop (`r = 0, 1, 2`):
  CBD2 (`b179..b185`), Forward NTT layers 128..8 (`b186..b198`), layer 4 (`b199..b200`),
  layer 2 (`b201`), and NEON Barrett reduction + store into `eHat[0..2]` at `[0x4410..0x4a10)`,
  exiting to `b205` with `[.int .w64 (base + 30032#64)]` and preserving all slices needed by
  `GenKpV5DotSer.genKpV5_dotSer_ok`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace LibsignalBinary.Proofs.Crypto.MlKem.GenKpV5NoiseE
open scoped LibsignalBinary.Proofs.Common.FastSep

public section

open Arm64 (leBytes16 leBytes32 leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp Entails emp ptsTo ptsToUninit)
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open CryptoGames.MLKEM (Poly Poly16 sampleVecCbd2 samplePolyCbd2 polyNtt zeroPoly)
open CryptoGames.SHA3 (shake256List)
open GeneratedLean.VDec.MlKemV5GenKpDecomp (mlkemV5GenKp_l1)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (
  SymVal SymBuf SymBufsMatch symBases symBases_agree symEnvGet
  lookupNat stepMlKemOpsFast runBrChain keptAllocaPlan
  bufReaches_br_of_stepMlKemOpsFast bufReaches_condBr_of_stepMlKemOpsFast
  bufFuncMReaches_of_stepMlKemOpsFast bufReaches_runBrChain
  bufReaches_keptAllocaPlan evalPromotedOps_append_bind arm64WpFuncM_of_stepMlKemOpsFast
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  zetaAtom poly16VecBytes poly16VecBytes_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTrackSpecs (Vec3Represents)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (keccakSlicePairBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.GenKpV5DotSer (memsetFullV4Spec checkMem2Reg_genKp)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (neonPolyNttBinomial16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (simdBarrett8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  PolyVec128 lane16 dup8x16 vec128ToPoly16 polyVec128_vec128ToPoly16 vec128ToPoly16_polyVec128
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdMla8h simdSqdmulh8h simdSshr8h
)

/-! ## 1. External Callee V4 Contracts (`keccak2<136, 0x1f>`) & Spilled CBD2/NTT Constants -/

/-- V5 `V4CallSpec` for two-buffer `keccak2<136, 0x1f>` (`SHAKE-256`, `outLen ∈ {32, 128}`)
    overwriting two initialized `outLen`-byte output buffers. -/
@[expose] def keccak2_136_1fFullV4Spec (ccId : ProofLib.V4.CallConvId) (outLen : Nat)
    (dqDesc dq0 dq1 : Dfrac) (p0 p1 : BitVec 64) (msg0 msg1 old0 old1 : List (BitVec 8)) :
    V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    let desc := (args.getD 0 (.int .w64 0#64)).as64
    let out0 := (args.getD 1 (.int .w64 0#64)).as64
    let len0 := (args.getD 2 (.int .w64 0#64)).as64
    let out1 := (args.getD 3 (.int .w64 0#64)).as64
    let len1 := (args.getD 4 (.int .w64 0#64)).as64
    ⌜(outLen = 32 ∨ outLen = 128) ∧
      len0 = BitVec.ofNat 64 outLen ∧ len1 = BitVec.ofNat 64 outLen ∧
      msg0.length = msg1.length ∧ msg0.length < 2 ^ 32 ∧
      p0.toNat + msg0.length ≤ 2 ^ 64 ∧ p1.toNat + msg1.length ≤ 2 ^ 64 ∧
      old0.length = outLen ∧ old1.length = outLen⌝ ∗
    ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
    ptsTo p0 dq0 msg0 ∗
    ptsTo p1 dq1 msg1 ∗
    ptsTo out0 .full old0 ∗
    ptsTo out1 .full old1
  post := fun args rets =>
    let desc := (args.getD 0 (.int .w64 0#64)).as64
    let out0 := (args.getD 1 (.int .w64 0#64)).as64
    let out1 := (args.getD 3 (.int .w64 0#64)).as64
    ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
    ptsTo p0 dq0 msg0 ∗
    ptsTo p1 dq1 msg1 ∗
    ptsTo out0 .full (shake256List outLen msg0) ∗
    ptsTo out1 .full (shake256List outLen msg1) ∗
    ⌜rets.length = 1⌝

/-- V5 `V4CallSpec` for single-source (`p0 = p1`) `keccak2<136, 0x1f>` (`SHAKE-256`)
    overwriting two initialized `outLen`-byte output buffers. -/
@[expose] def keccak2_136_1fSingleFullV4Spec (ccId : ProofLib.V4.CallConvId) (outLen : Nat)
    (dqDesc dq : Dfrac) (p : BitVec 64) (msg old0 old1 : List (BitVec 8)) :
    V4CallSpec SepProp where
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

/-- Abstract external-callee contract bundle required by `b176..b177`. -/
structure GenKpNoiseECallsOk (envCtx : Arm64EnvCtx) : Prop where
  memset_ok : ∀ (dstBs : List (BitVec 8)),
    envCtx.calls 0 1 (memsetFullV4Spec 1 dstBs)
  keccak1f_ok : ∀ (outLen : Nat) (p0 p1 : BitVec 64) (msg0 msg1 old0 old1 : List (BitVec 8)),
    envCtx.calls 8 2 (keccak2_136_1fFullV4Spec 2 outLen .full .full .full p0 p1 msg0 msg1 old0 old1)
  keccak1fSingle_ok : ∀ (outLen : Nat) (p : BitVec 64) (msg old0 old1 : List (BitVec 8)),
    envCtx.calls 8 2 (keccak2_136_1fSingleFullV4Spec 2 outLen .full .full p msg old0 old1)

/-- The 24 `.rodata` CBD2/NTT shuffle constants spilled by Phase 2 into `[0x5e0..0x600)` and
    `[0x770..0x8d0)` of `alloca 0` (`FromSeedDefs.cbd2CstSlots`), reused by `b179..b204`. -/
@[expose] def cbd2CstEntries : List (Nat × BitVec 128) := [
  (0x5e0, 0x07060706030203020504050401000100#128),
  (0x5f0, 0x03020302030203020100010001000100#128),
  (0x770, 0xfffefffe1f1e0f0efffefffefffefffe#128),
  (0x780, 0xfffefffefffefffefffefffe1f1e0f0e#128),
  (0x790, 0xfffefffefffefffe1f1e0f0efffefffe#128),
  (0x7a0, 0xfffefffefffefffefffefffe1d1c0d0c#128),
  (0x7b0, 0xfffefffefffefffe1d1c0d0cfffefffe#128),
  (0x7c0, 0x1b1a0b0afffefffefffefffefffefffe#128),
  (0x7d0, 0xfffefffefffefffefffefffe1b1a0b0a#128),
  (0x7e0, 0x19180908fffefffefffefffefffefffe#128),
  (0x7f0, 0xfffefffefffefffe19180908fffefffe#128),
  (0x800, 0xfffefffe17160706fffefffefffefffe#128),
  (0x810, 0xfffefffefffefffefffefffe17160706#128),
  (0x820, 0x15140504fffefffefffefffefffefffe#128),
  (0x830, 0xfffefffefffefffefffefffe15140504#128),
  (0x840, 0x13120302fffefffefffefffefffefffe#128),
  (0x850, 0xfffefffefffefffe11100100fffefffe#128),
  (0x860, 0xffffff03ffffff02ffffff01ffffff00#128),
  (0x870, 0xffffff07ffffff06ffffff05ffffff04#128),
  (0x880, 0xffffff0bffffff0affffff09ffffff08#128),
  (0x890, 0xffffff0fffffff0effffff0dffffff0c#128),
  (0x8a0, 0xfffefffe13120302fffefffefffefffe#128),
  (0x8b0, 0xfffefffe11100100fffefffefffefffe#128),
  (0x8c0, 0x11100100fffefffefffefffefffefffe#128)
]

/-- Stack-byte invariant asserting all 24 spilled CBD2/NTT shuffle constants are present. -/
@[expose] def StackHasCbd2Csts (stack : List (BitVec 8)) : Prop :=
  ∀ p ∈ cbd2CstEntries, (stack.drop p.1).take 16 = leBytes128 p.2

/-- Exact set of `alloca 0` byte offsets modified during Phase 3 (`b176..b204`):
    every offset outside `noiseEWritten` is preserved byte-for-byte from `b176` to `b205`. -/
@[expose] def noiseEWritten (off : Nat) : Prop :=
  (0x0600 ≤ off ∧ off < 0x0770) ∨
  (0x2730 ≤ off ∧ off < 0x2930) ∨
  (0x4410 ≤ off ∧ off < 0x4a10) ∨
  (0x6cf0 ≤ off ∧ off < 0x6e70) ∨
  (0x7190 ≤ off ∧ off < 0x7210) ∨
  (0x7370 ≤ off ∧ off < 0x74e0) ∨
  (0x7500 ≤ off ∧ off < 0x7510)

/-! ## 2. Pure Byte-Slice, `SymBuf`, & Tail-`w64` Store Helpers -/

private theorem encodeLE_w128 (v : BitVec 128) : Val.encodeLE .w128 (.v128 v) = leBytes128 v := by
  rfl

private theorem encodeLE_w64 (v : BitVec 64) : Val.encodeLE .w64 (.int .w64 v) = leBytes64 v := by
  rfl

private theorem encodeLE_w8 (v : BitVec 8) : Val.encodeLE .w8 (.int .w8 v) = [v] := by
  rfl

private def genKpAllocaMap : AllocaId → Option SymVal
  | 0 => some (.ptr 0 0)
  | _ => none

private def genKpSymMap : SymId → Option SymVal := fun _ => none

private theorem genKpAllocaMap_ok {base : BitVec 64} {ab : AllocaId → BitVec 64}
    {bases : Nat → BitVec 64} (hAb0 : ab 0 = base) (hB0 : bases 0 = base) :
    ∀ slot sv, genKpAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
  intro slot sv h
  cases slot with
  | zero => cases h; simp [SymVal.eval, hAb0, hB0]
  | succ _ => cases h

private theorem genKpSymMap_ok {symAddr : SymId → BitVec 64} {bases : Nat → BitVec 64} :
    ∀ s sv, genKpSymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h

private theorem list_drop_take_eq_of_chunks16 {bs1 bs2 : List (BitVec 8)} {off len16 : Nat}
    (h1 : off + 16 * len16 ≤ bs1.length) (h2 : off + 16 * len16 ≤ bs2.length)
    (hCh : ∀ j < len16, (bs1.drop (off + 16 * j)).take 16 = (bs2.drop (off + 16 * j)).take 16) :
    (bs1.drop off).take (16 * len16) = (bs2.drop off).take (16 * len16) := by
  induction len16 generalizing off with
  | zero => simp
  | succ n ih =>
      have hHead := hCh 0 (by omega)
      simp only [Nat.mul_zero, Nat.add_zero] at hHead
      have hTail := ih (off := off + 16) (by omega) (by omega) (fun j hj => by
        have h := hCh (j + 1) (by omega)
        rw [show off + 16 + 16 * j = off + 16 * (j + 1) by omega]
        exact h)
      have hSplit : ∀ (l : List (BitVec 8)), off + 16 * (n + 1) ≤ l.length →
          (l.drop off).take (16 * (n + 1)) =
            (l.drop off).take 16 ++ (l.drop (off + 16)).take (16 * n) := by
        intro l hl
        rw [show 16 * (n + 1) = 16 + 16 * n by omega, List.take_add, List.drop_drop]
      rw [hSplit bs1 h1, hSplit bs2 h2, hHead, hTail]

/-- Fold `cache16` writes back into a clean `chunk16` function `f'` (dropping `cache16`, `cache8`,
    and `constBytes`) so loop and stage boundaries never accumulate `cache16` entries. -/
private theorem symBuf_rechunk16 {sb : SymBuf} {cell : BufCell} {f f' : Nat → BitVec 128}
    (hCh : sb.chunk16 = some f)
    (hM : sb.Matches cell)
    (hEq : ∀ k, 16 * k + 16 ≤ sb.len →
      f' k = match lookupNat sb.cache16 (16 * k) with | some v => v | none => f k) :
    SymBuf.Matches { base := sb.base, len := sb.len, dq := sb.dq, chunk16 := some f' } cell := by
  rcases hM with ⟨bs, hCell, hLen, hBnd, _, hC16, _, hChunk⟩
  refine ⟨bs, hCell, hLen, hBnd, (fun _ h => nomatch h), (fun _ _ h => nomatch h),
    (fun _ _ h => nomatch h), ?_⟩
  intro g k hg _ hLt
  cases hg
  rw [hEq k hLt]
  cases hLk : lookupNat sb.cache16 (16 * k) with
  | some v => exact (hC16 (16 * k) v hLk).2.2
  | none => exact hChunk f k hCh hLk hLt

/-! ## 3. Tier-1 `BufReaches` for Layer 4 (`b199`), Layer 2 (`b201`), & Barrett (`b202..b204`) -/

private def sbPoly512 (ePtr : BitVec 64) (f : Nat → BitVec 128) : SymBuf :=
  { base := ePtr, len := 512, dq := .full, chunk16 := some f }

private def sbZeta (zetaBase : BitVec 64) : SymBuf :=
  { base := zetaBase, len := zetaAtom.bytes.length, dq := .discarded, constBytes := some zetaAtom.bytes }

private def sbufsPolyZeta (ePtr zetaBase : BitVec 64) (f : Nat → BitVec 128) : List SymBuf :=
  [sbPoly512 ePtr f, sbZeta zetaBase]

private def bases2 (b0 b1 : BitVec 64) : Nat → BitVec 64
  | 0 => b0
  | 1 => b1
  | _ => 0#64

private theorem bases2_polyZeta (ePtr zetaBase : BitVec 64) (f : Nat → BitVec 128) :
    ∀ i sb, (sbufsPolyZeta ePtr zetaBase f)[i]? = some sb → sb.base = bases2 ePtr zetaBase i := by
  intro i sb h
  rcases i with _ | _ | _ <;> simp [sbufsPolyZeta, sbPoly512, sbZeta] at h <;> subst h <;> rfl

private theorem bases1_poly (ePtr : BitVec 64) (f : Nat → BitVec 128) :
    ∀ i sb, ([sbPoly512 ePtr f])[i]? = some sb → sb.base = bases2 ePtr 0#64 i := by
  intro i sb h
  rcases i with _ | _
  · simp [sbPoly512] at h; subst h; rfl
  · simp at h

/-- Symbolic arguments at `b199` (Layer 4 loop, iteration `c`, independent of `r` via 512-B `ePtr`). -/
private def b199PolySArgs (rNext prfPtr ePtr16 workPtr x29 ePtr : BitVec 64) (c : Nat) : List SymVal :=
  [ .val (.int .w64 rNext), .val (.int .w64 prfPtr), .val (.int .w64 ePtr16),
    .val (.int .w64 18426#64), .val (.int .w64 workPtr), .val (.int .w64 1017#64),
    .val (.int .w64 732#64), .val (.int .w64 608#64), .val (.int .w64 x29),
    .val (.int .w64 37463#64), .ptr 1 0, .val (.int .w64 24313#64),
    .val (.int .w64 55004#64), .val (.int .w64 8800#64), .val (.v128 (dup8x16 3329#16)),
    .ptr 0 (16 + 32 * c),
    .val (.v128 0x03020302030203020100010001000100#128),
    .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
    .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
    .val (.int .w64 ePtr), .val (.int .w64 20159#64),
    .val (.int .w64 (BitVec.ofNat 64 (4 * c))),
    .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
    .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64) ]

/-- Symbolic arguments at `b200` (exit of Layer 4 loop). -/
private def b200PolySArgs (rNext prfPtr ePtr16 workPtr x29 ePtr : BitVec 64) : List SymVal :=
  [ .val (.int .w64 rNext), .val (.int .w64 prfPtr), .val (.int .w64 ePtr16),
    .val (.int .w64 18426#64), .val (.int .w64 workPtr), .val (.int .w64 1017#64),
    .val (.int .w64 732#64), .val (.int .w64 608#64), .val (.int .w64 x29),
    .val (.v128 (dup8x16 ((62209#64).truncate 16))), .val (.int .w64 37463#64), .ptr 1 0,
    .val (.int .w64 24313#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64),
    .val (.v128 (dup8x16 3329#16)),
    .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
    .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
    .val (.int .w64 ePtr), .val (.int .w64 20159#64),
    .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
    .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64) ]

/-- Symbolic arguments at `b201` (Layer 2 loop, iteration `c`, independent of `r` via 512-B `ePtr`). -/
private def b201PolySArgs (rNext prfPtr ePtr16 workPtr x29 ePtr : BitVec 64) (c : Nat) : List SymVal :=
  [ .val (.int .w64 rNext), .val (.int .w64 prfPtr), .val (.int .w64 ePtr16),
    .val (.int .w64 18426#64), .val (.int .w64 workPtr), .val (.int .w64 1017#64),
    .val (.int .w64 732#64), .val (.int .w64 608#64), .val (.int .w64 x29),
    .val (.v128 (dup8x16 0xf301#16)), .val (.int .w64 37463#64), .ptr 1 0,
    .val (.int .w64 24313#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64),
    .val (.v128 (dup8x16 3329#16)), .val (.int .w64 (BitVec.ofNat 64 (8 * c))),
    .val (.v128 0x07060706030203020504050401000100#128),
    .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
    .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
    .val (.int .w64 ePtr), .val (.int .w64 20159#64), .ptr 0 (16 + 32 * c),
    .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
    .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64) ]

/-- Symbolic arguments at `b202` (exit of `b201`, with `zetaBase` as `.ptr 1 0` and `ePtr` as `.val`). -/
private def b202ExitSArgs (rNext prfPtr ePtr16 workPtr x29 ePtr : BitVec 64) : List SymVal :=
  [ .val (.int .w64 rNext), .val (.int .w64 prfPtr), .val (.int .w64 ePtr16),
    .val (.int .w64 18426#64), .val (.int .w64 workPtr), .val (.int .w64 1017#64),
    .val (.int .w64 732#64), .val (.int .w64 608#64), .val (.int .w64 x29),
    .val (.int .w64 37463#64), .ptr 1 0, .val (.int .w64 24313#64),
    .val (.int .w64 55004#64), .val (.int .w64 8800#64), .val (.int .w64 411#64),
    .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
    .val (.int .w64 49373#64), .val (.int .w64 62209#64), .val (.int .w64 ePtr),
    .val (.int .w64 20159#64), .val (.int .w64 64434#64), .val (.int .w64 63934#64),
    .val (.int .w64 21438#64), .val (.int .w64 39294#64), .val (.int .w64 64855#64),
    .val (.int .w64 63994#64) ]

/-- Symbolic arguments at `b202` (Barrett + store `eHat[r]`, with `ePtr` as `.ptr 0 0`). -/
private def b202PolySArgs (rNext prfPtr ePtr16 workPtr x29 zetaBase : BitVec 64) : List SymVal :=
  [ .val (.int .w64 rNext), .val (.int .w64 prfPtr), .val (.int .w64 ePtr16),
    .val (.int .w64 18426#64), .val (.int .w64 workPtr), .val (.int .w64 1017#64),
    .val (.int .w64 732#64), .val (.int .w64 608#64), .val (.int .w64 x29),
    .val (.int .w64 37463#64), .val (.int .w64 zetaBase), .val (.int .w64 24313#64),
    .val (.int .w64 55004#64), .val (.int .w64 8800#64), .val (.int .w64 411#64),
    .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
    .val (.int .w64 49373#64), .val (.int .w64 62209#64), .ptr 0 0,
    .val (.int .w64 20159#64), .val (.int .w64 64434#64), .val (.int .w64 63934#64),
    .val (.int .w64 21438#64), .val (.int .w64 39294#64), .val (.int .w64 64855#64),
    .val (.int .w64 63994#64) ]

private def blk199 : V4Block := (mlkemV5GenKp_l1.blocks[199]?).getD default
private def blk200 : V4Block := (mlkemV5GenKp_l1.blocks[200]?).getD default
private def blk201 : V4Block := (mlkemV5GenKp_l1.blocks[201]?).getD default
private def blk202 : V4Block := (mlkemV5GenKp_l1.blocks[202]?).getD default
private def blk203 : V4Block := (mlkemV5GenKp_l1.blocks[203]?).getD default
private def blk204 : V4Block := (mlkemV5GenKp_l1.blocks[204]?).getD default

private theorem blk199_eq : mlkemV5GenKp_l1.blocks[199]? = some blk199 := rfl
private theorem blk200_eq : mlkemV5GenKp_l1.blocks[200]? = some blk200 := rfl
private theorem blk201_eq : mlkemV5GenKp_l1.blocks[201]? = some blk201 := rfl
private theorem blk202_eq : mlkemV5GenKp_l1.blocks[202]? = some blk202 := rfl
private theorem blk203_eq : mlkemV5GenKp_l1.blocks[203]? = some blk203 := rfl
private theorem blk204_eq : mlkemV5GenKp_l1.blocks[204]? = some blk204 := rfl

private theorem blk199_term : blk199.term = .condBr 0 199 [74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 1, 58, 57, 56, 55, 54, 53, 52, 51, 50, 29, 48, 47, 46, 45, 44, 43] 200 [74, 73, 72, 71, 70, 69, 68, 67, 66, 35, 65, 64, 63, 62, 61, 60, 57, 56, 55, 54, 53, 52, 51, 50, 48, 47, 46, 45, 44, 43] := rfl
private theorem blk201_term : blk201.term = .condBr 0 201 [73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 28, 56, 55, 54, 53, 52, 51, 50, 49, 48, 1, 46, 45, 44, 43, 42, 41] 202 [73, 72, 71, 70, 69, 68, 67, 66, 65, 63, 62, 61, 60, 59, 55, 54, 53, 52, 51, 50, 49, 48, 46, 45, 44, 43, 42, 41] := rfl
private theorem blk204_term : blk204.term = .condBr 0 179 [101, 100, 99, 98, 97, 96, 95, 94, 92, 91, 90, 89, 88, 69, 68, 67, 66, 65, 64, 1, 62, 61, 60, 59, 58, 57, 56] 205 [94] := rfl

/-- Compact wrapper around `bufReaches_condBr_of_stepMlKemOpsFast` that projects out only the
    branch condition, taken/else target args, and post-buffers so `senv'` never leaks into goals. -/
private theorem bufReaches_condBr_proj {fn : V4Fn} {Stop : StepOutcome → BufMem → Prop}
    {b tb eb : BlockId} {blk : V4Block} {condVar : VarId} {tArgs eArgs : List VarId}
    {cond : Bool} {sargs nextSArgs : List SymVal} {sbufs sbufs' : List SymBuf}
    {rs : RegEnv} {m : BufMem} {bases : Nat → BitVec 64}
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    (hBlk : fn.blocks[b]? = some blk) (hTerm : blk.term = .condBr condVar tb tArgs eb eArgs)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hProj : (stepMlKemOpsFast symMap allocaMap blk.ops sargs.reverse sbufs).map
      (fun (senv', sbufs') =>
        (symEnvGet senv' condVar, (if cond then tArgs else eArgs).map (symEnvGet senv'), sbufs')) =
      some (.val (.bool cond), nextSArgs, sbufs'))
    (hMatch : SymBufsMatch sbufs m)
    (hNext : ∀ m', SymBufsMatch sbufs' m' →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop
        (if cond then tb else eb) (nextSArgs.map (SymVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b
      (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem := by
  cases hSt : stepMlKemOpsFast symMap allocaMap blk.ops sargs.reverse sbufs with
  | none => rw [hSt] at hProj; cases hProj
  | some p =>
      rcases p with ⟨senv', sb'⟩
      rw [hSt] at hProj
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hProj
      obtain ⟨hCondVal, hNextArgs, hSbEq⟩ := hProj
      subst hSbEq
      refine bufReaches_condBr_of_stepMlKemOpsFast hBlk hTerm hBases hSym hAlloca hSt
        (by rw [hCondVal]; rfl) hMatch fun m' hM' => ?_
      cases cond with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hNextArgs ⊢
          rw [hNextArgs]; exact hNext m' hM'
      | true =>
          simp only [↓reduceIte] at hNextArgs ⊢
          rw [hNextArgs]; exact hNext m' hM'

/-- Exact syntactic Layer 4 zeta table loaded by `b199`. -/
private def b199RawZeta (c : Nat) : BitVec 128 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTbl16b
    ((AsmCore.word32OfBytesLE ((zetaAtom.bytes.drop (64 + 4 * c)).take 4) 0).zeroExtend 128)
    0x03020302030203020100010001000100#128

private theorem b199RawZeta_eq (c : Nat) :
    b199RawZeta c = Decaps768ReencNoiseNttPure.hwZetaTblFwd4 c := by
  unfold b199RawZeta Decaps768ReencNoiseNttPure.hwZetaTblFwd4
  have hCst : 0x03020302030203020100010001000100#128 =
      word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3d0Atom.bytes 0 := by
    decide
  rw [← hCst]; rfl

/-- Exact syntactic Layer 4 pair emitted by `b199` via `evalMlKemRaw`. -/
private def b199RawPair (vLo vHi zVec : BitVec 128) : BitVec 128 × BitVec 128 :=
  let a := Ntt768SimdBase.simdZip1_2d vLo vHi
  let b := Ntt768SimdBase.simdZip2_2d vLo vHi
  let t := simdSub8h
    (simdSshr8h (simdSqdmulh8h b zVec) 1)
    (simdSshr8h
      (simdSqdmulh8h (simdMul8h (simdMul8h b (dup8x16 ((62209#64).truncate 16))) zVec)
        (dup8x16 3329#16))
      1)
  let a' := simdAdd8h t a
  let b' := simdSub8h a t
  (bvInsertBits 64 64 (a' ||| a') b', Ntt768SimdBase.simdZip2_2d a' b')

private theorem bvInsertBits_64_64_or_self (a b : BitVec 128) :
    bvInsertBits 64 64 (a ||| a) b =
      Ntt768SimdBase.simdIns64 a 1 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 b 0) := by
  unfold bvInsertBits Ntt768SimdBase.simdIns64
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64
  dsimp only
  bv_solve

private theorem b199RawPair_eq (vLo vHi zVec : BitVec 128) :
    b199RawPair vLo vHi zVec = Decaps768ReencNoiseNttPure.hwFwdLayer4Pair vLo vHi zVec := by
  unfold b199RawPair Decaps768ReencNoiseNttPure.hwFwdLayer4Pair
    Decaps768ReencNoiseNttPure.hwMontMulFwd8h
  have hQinv : ((62209#64).truncate 16) = 0xf301#16 := rfl
  have hQ : (3329#16 : BitVec 16) = 0x0d01#16 := rfl
  dsimp only
  rw [hQinv, hQ, bvInsertBits_64_64_or_self]

/-- Exact syntactic Layer 2 zeta table loaded by `b201`. -/
private def b201RawZeta (c : Nat) : BitVec 128 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTbl16b
    ((AsmCore.word64OfBytesLE ((zetaAtom.bytes.drop (128 + 8 * c)).take 8) 0).zeroExtend 128)
    0x07060706030203020504050401000100#128

private theorem b201RawZeta_eq (c : Nat) :
    b201RawZeta c = Decaps768ReencNoiseNttPure.hwZetaTblFwd2 c := by
  unfold b201RawZeta Decaps768ReencNoiseNttPure.hwZetaTblFwd2
  have hCst : 0x07060706030203020504050401000100#128 =
      word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3e0Atom.bytes 0 := by
    decide
  rw [← hCst]; rfl

/-- Exact syntactic Layer 2 pair emitted by `b201` via `evalMlKemRaw`. -/
private def b201RawPair (vLo vHi zVec : BitVec 128) : BitVec 128 × BitVec 128 :=
  let a := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn1_4s vLo vHi
  let b := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn2_4s vLo vHi
  let t := simdSub8h
    (simdSshr8h (simdSqdmulh8h b zVec) 1)
    (simdSshr8h
      (simdSqdmulh8h (simdMul8h (simdMul8h b (dup8x16 0xf301#16)) zVec) (dup8x16 3329#16)) 1)
  let b' := simdSub8h a t
  let a' := simdAdd8h t a
  (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn1_4s a' b',
   LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn2_4s a' b')

private theorem b201RawPair_eq (vLo vHi zVec : BitVec 128) :
    b201RawPair vLo vHi zVec = Decaps768ReencNoiseNttPure.hwFwdLayer2Pair vLo vHi zVec := by
  rfl

/-- Update a 32-vector `f : Nat → BitVec 128` at pair `(2*c, 2*c+1)`. -/
private def setPair (f : Nat → BitVec 128) (c : Nat) (p : BitVec 128 × BitVec 128) (k : Nat) : BitVec 128 :=
  if k = 2 * c + 1 then p.2 else if k = 2 * c then p.1 else f k

private theorem rechunk16_pair {ePtr : BitVec 64} {c0 : BufCell} {f : Nat → BitVec 128}
    {c : Nat} {p p' : BitVec 128 × BitVec 128}
    (hM0 : SymBuf.Matches { sbPoly512 ePtr f with cache16 := [(32 * c + 16, p.2), (32 * c, p.1)] } c0)
    (hPair : p = p') :
    SymBuf.Matches (sbPoly512 ePtr (setPair f c p')) c0 := by
  subst hPair
  refine symBuf_rechunk16 (f := f) (f' := setPair f c p) rfl hM0 (fun k _ => ?_)
  dsimp only [setPair, lookupNat]
  by_cases h1 : k = 2 * c + 1
  · subst h1
    have hb : Nat.beq (32 * c + 16) (16 * (2 * c + 1)) = true := Nat.beq_eq.mpr (by omega)
    simp [hb]
  · by_cases h0 : k = 2 * c
    · subst h0
      have hb1 : Nat.beq (32 * c + 16) (16 * (2 * c)) = false := by
        cases h : Nat.beq (32 * c + 16) (16 * (2 * c)) with
        | false => rfl | true => exfalso; have := Nat.beq_eq.mp h; omega
      have hb0 : Nat.beq (32 * c) (16 * (2 * c)) = true := Nat.beq_eq.mpr (by omega)
      simp [hb1, hb0]
    · have hb1 : Nat.beq (32 * c + 16) (16 * k) = false := by
        cases h : Nat.beq (32 * c + 16) (16 * k) with
        | false => rfl | true => exfalso; have := Nat.beq_eq.mp h; omega
      have hb0 : Nat.beq (32 * c) (16 * k) = false := by
        cases h : Nat.beq (32 * c) (16 * k) with
        | false => rfl | true => exfalso; have := Nat.beq_eq.mp h; omega
      simp [h1, h0, hb1, hb0]

private theorem b199_iter_aux {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {rNext prfPtr ePtr16 workPtr x29 ePtr zetaBase : BitVec 64}
    {f : Nat → BitVec 128} {m : BufMem} (c : Nat)
    (hProj : (stepMlKemOpsFast genKpSymMap (fun _ => none) blk199.ops
      (b199PolySArgs rNext prfPtr ePtr16 workPtr x29 ePtr c).reverse
      (sbufsPolyZeta ePtr zetaBase f)).map
      (fun (senv', sbufs') =>
        (symEnvGet senv' 0,
         (if decide (c + 1 < 16) then
           [74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 1, 58, 57, 56, 55, 54, 53, 52, 51, 50, 29, 48, 47, 46, 45, 44, 43]
          else
           [74, 73, 72, 71, 70, 69, 68, 67, 66, 35, 65, 64, 63, 62, 61, 60, 57, 56, 55, 54, 53, 52, 51, 50, 48, 47, 46, 45, 44, 43]).map (symEnvGet senv'),
         sbufs')) =
      some (.val (.bool (decide (c + 1 < 16))),
        (if c + 1 < 16 then b199PolySArgs rNext prfPtr ePtr16 workPtr x29 ePtr (c + 1)
         else b200PolySArgs rNext prfPtr ePtr16 workPtr x29 ePtr),
        [{ sbPoly512 ePtr f with
          cache16 := [(32 * c + 16, (b199RawPair (f (2 * c)) (f (2 * c + 1)) (b199RawZeta c)).2),
                      (32 * c, (b199RawPair (f (2 * c)) (f (2 * c + 1)) (b199RawZeta c)).1)] },
         sbZeta zetaBase]))
    (hMatch : SymBufsMatch (sbufsPolyZeta ePtr zetaBase f) m)
    (hNext : ∀ m',
      let f' := setPair f c (Decaps768ReencNoiseNttPure.hwFwdLayer4Pair (f (2 * c)) (f (2 * c + 1))
        (Decaps768ReencNoiseNttPure.hwZetaTblFwd4 c))
      SymBufsMatch (sbufsPolyZeta ePtr zetaBase f') m' →
      BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        (if decide (c + 1 < 16) then 199 else 200)
        ((if c + 1 < 16 then b199PolySArgs rNext prfPtr ePtr16 workPtr x29 ePtr (c + 1)
          else b200PolySArgs rNext prfPtr ePtr16 workPtr x29 ePtr).map (SymVal.eval (bases2 ePtr zetaBase)))
        rs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 199
      ((b199PolySArgs rNext prfPtr ePtr16 workPtr x29 ePtr c).map (SymVal.eval (bases2 ePtr zetaBase)))
      rs m arm64BufRawSem := by
  have hNoAlloca : ∀ (slot : AllocaId) (sv : SymVal),
      (fun _ : AllocaId => (none : Option SymVal)) slot = some sv →
      sv.eval (bases2 ePtr zetaBase) = Val.int .w64 (ab slot) := fun _ _ h => nomatch h
  refine bufReaches_condBr_proj blk199_eq blk199_term (bases2_polyZeta ePtr zetaBase f)
    genKpSymMap_ok hNoAlloca hProj hMatch fun m' hM' => ?_
  obtain ⟨c0, m1, rfl, hM0', hM1'⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hM'
  have hRe0 := rechunk16_pair hM0' (by rw [b199RawZeta_eq, b199RawPair_eq])
  exact hNext (c0 :: m1) (MlKemV5BufSim.symBufsMatch_cons hRe0 hM1')

/-- Full 16-iteration Layer 4 loop (`b199` × 16 → `b200`), independent of `r`! -/
private theorem b199_loop_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {rNext prfPtr ePtr16 workPtr x29 ePtr zetaBase : BitVec 64}
    {f0 : Nat → BitVec 128} {m : BufMem}
    (hMatch : SymBufsMatch (sbufsPolyZeta ePtr zetaBase f0) m)
    (hOut : ∀ (f16 : Nat → BitVec 128) m',
      (∀ (c : Nat) (_hc : c < 16),
        (f16 (2 * c), f16 (2 * c + 1)) =
          Decaps768ReencNoiseNttPure.hwFwdLayer4Pair (f0 (2 * c)) (f0 (2 * c + 1))
            (Decaps768ReencNoiseNttPure.hwZetaTblFwd4 c)) →
      SymBufsMatch (sbufsPolyZeta ePtr zetaBase f16) m' →
      BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 200
        ((b200PolySArgs rNext prfPtr ePtr16 workPtr x29 ePtr).map (SymVal.eval (bases2 ePtr zetaBase)))
        rs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 199
      ((b199PolySArgs rNext prfPtr ePtr16 workPtr x29 ePtr 0).map (SymVal.eval (bases2 ePtr zetaBase)))
      rs m arm64BufRawSem := by
  let stepF : Nat → (Nat → BitVec 128) → (Nat → BitVec 128) := fun c f =>
    setPair f c (Decaps768ReencNoiseNttPure.hwFwdLayer4Pair (f (2 * c)) (f (2 * c + 1))
      (Decaps768ReencNoiseNttPure.hwZetaTblFwd4 c))
  refine b199_iter_aux 0 rfl hMatch fun m1 h1 =>
    b199_iter_aux 1 rfl h1 fun m2 h2 =>
    b199_iter_aux 2 rfl h2 fun m3 h3 =>
    b199_iter_aux 3 rfl h3 fun m4 h4 =>
    b199_iter_aux 4 rfl h4 fun m5 h5 =>
    b199_iter_aux 5 rfl h5 fun m6 h6 =>
    b199_iter_aux 6 rfl h6 fun m7 h7 =>
    b199_iter_aux 7 rfl h7 fun m8 h8 =>
    b199_iter_aux 8 rfl h8 fun m9 h9 =>
    b199_iter_aux 9 rfl h9 fun m10 h10 =>
    b199_iter_aux 10 rfl h10 fun m11 h11 =>
    b199_iter_aux 11 rfl h11 fun m12 h12 =>
    b199_iter_aux 12 rfl h12 fun m13 h13 =>
    b199_iter_aux 13 rfl h13 fun m14 h14 =>
    b199_iter_aux 14 rfl h14 fun m15 h15 =>
    b199_iter_aux 15 rfl h15 fun m16 h16 => ?_
  refine hOut _ m16 (fun c hc => ?_) h16
  interval_cases c <;> simp [setPair]

private theorem b201_iter_aux {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {rNext prfPtr ePtr16 workPtr x29 ePtr zetaBase : BitVec 64}
    {f : Nat → BitVec 128} {m : BufMem} (c : Nat)
    (hProj : (stepMlKemOpsFast genKpSymMap (fun _ => none) blk201.ops
      (b201PolySArgs rNext prfPtr ePtr16 workPtr x29 ePtr c).reverse
      (sbufsPolyZeta ePtr zetaBase f)).map
      (fun (senv', sbufs') =>
        (symEnvGet senv' 0,
         (if decide (c + 1 < 16) then
           [73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 28, 56, 55, 54, 53, 52, 51, 50, 49, 48, 1, 46, 45, 44, 43, 42, 41]
          else
           [73, 72, 71, 70, 69, 68, 67, 66, 65, 63, 62, 61, 60, 59, 55, 54, 53, 52, 51, 50, 49, 48, 46, 45, 44, 43, 42, 41]).map (symEnvGet senv'),
         sbufs')) =
      some (.val (.bool (decide (c + 1 < 16))),
        (if c + 1 < 16 then b201PolySArgs rNext prfPtr ePtr16 workPtr x29 ePtr (c + 1)
         else b202ExitSArgs rNext prfPtr ePtr16 workPtr x29 ePtr),
        [{ sbPoly512 ePtr f with
          cache16 := [(32 * c + 16, (b201RawPair (f (2 * c)) (f (2 * c + 1)) (b201RawZeta c)).2),
                      (32 * c, (b201RawPair (f (2 * c)) (f (2 * c + 1)) (b201RawZeta c)).1)] },
         sbZeta zetaBase]))
    (hMatch : SymBufsMatch (sbufsPolyZeta ePtr zetaBase f) m)
    (hNext : ∀ m',
      let f' := setPair f c (Decaps768ReencNoiseNttPure.hwFwdLayer2Pair (f (2 * c)) (f (2 * c + 1))
        (Decaps768ReencNoiseNttPure.hwZetaTblFwd2 c))
      SymBufsMatch (sbufsPolyZeta ePtr zetaBase f') m' →
      BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        (if decide (c + 1 < 16) then 201 else 202)
        ((if c + 1 < 16 then b201PolySArgs rNext prfPtr ePtr16 workPtr x29 ePtr (c + 1)
          else b202ExitSArgs rNext prfPtr ePtr16 workPtr x29 ePtr).map (SymVal.eval (bases2 ePtr zetaBase)))
        rs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 201
      ((b201PolySArgs rNext prfPtr ePtr16 workPtr x29 ePtr c).map (SymVal.eval (bases2 ePtr zetaBase)))
      rs m arm64BufRawSem := by
  have hNoAlloca : ∀ (slot : AllocaId) (sv : SymVal),
      (fun _ : AllocaId => (none : Option SymVal)) slot = some sv →
      sv.eval (bases2 ePtr zetaBase) = Val.int .w64 (ab slot) := fun _ _ h => nomatch h
  refine bufReaches_condBr_proj blk201_eq blk201_term (bases2_polyZeta ePtr zetaBase f)
    genKpSymMap_ok hNoAlloca hProj hMatch fun m' hM' => ?_
  obtain ⟨c0, m1, rfl, hM0', hM1'⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hM'
  have hRe0 := rechunk16_pair hM0' (by rw [b201RawZeta_eq, b201RawPair_eq])
  exact hNext (c0 :: m1) (MlKemV5BufSim.symBufsMatch_cons hRe0 hM1')

/-- Full 16-iteration Layer 2 loop (`b201` × 16 → `b202`), independent of `r`! -/
private theorem b201_loop_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {rNext prfPtr ePtr16 workPtr x29 ePtr zetaBase : BitVec 64}
    {f0 : Nat → BitVec 128} {m : BufMem}
    (hMatch : SymBufsMatch (sbufsPolyZeta ePtr zetaBase f0) m)
    (hOut : ∀ (f16 : Nat → BitVec 128) m',
      (∀ (c : Nat) (_hc : c < 16),
        (f16 (2 * c), f16 (2 * c + 1)) =
          Decaps768ReencNoiseNttPure.hwFwdLayer2Pair (f0 (2 * c)) (f0 (2 * c + 1))
            (Decaps768ReencNoiseNttPure.hwZetaTblFwd2 c)) →
      SymBufsMatch (sbufsPolyZeta ePtr zetaBase f16) m' →
      BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 202
        ((b202ExitSArgs rNext prfPtr ePtr16 workPtr x29 ePtr).map (SymVal.eval (bases2 ePtr zetaBase)))
        rs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 201
      ((b201PolySArgs rNext prfPtr ePtr16 workPtr x29 ePtr 0).map (SymVal.eval (bases2 ePtr zetaBase)))
      rs m arm64BufRawSem := by
  refine b201_iter_aux 0 rfl hMatch fun m1 h1 =>
    b201_iter_aux 1 rfl h1 fun m2 h2 =>
    b201_iter_aux 2 rfl h2 fun m3 h3 =>
    b201_iter_aux 3 rfl h3 fun m4 h4 =>
    b201_iter_aux 4 rfl h4 fun m5 h5 =>
    b201_iter_aux 5 rfl h5 fun m6 h6 =>
    b201_iter_aux 6 rfl h6 fun m7 h7 =>
    b201_iter_aux 7 rfl h7 fun m8 h8 =>
    b201_iter_aux 8 rfl h8 fun m9 h9 =>
    b201_iter_aux 9 rfl h9 fun m10 h10 =>
    b201_iter_aux 10 rfl h10 fun m11 h11 =>
    b201_iter_aux 11 rfl h11 fun m12 h12 =>
    b201_iter_aux 12 rfl h12 fun m13 h13 =>
    b201_iter_aux 13 rfl h13 fun m14 h14 =>
    b201_iter_aux 14 rfl h14 fun m15 h15 =>
    b201_iter_aux 15 rfl h15 fun m16 h16 => ?_
  refine hOut _ m16 (fun c hc => ?_) h16
  interval_cases c <;> simp [setPair]

private theorem blk200_term : blk200.term = .br 201 [36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 2, 5, 20, 19, 18, 17, 16, 15, 14, 13, 0, 12, 11, 10, 9, 8, 7] := rfl

/-- Compact wrapper around `bufReaches_br_of_stepMlKemOpsFast` projecting only target args & buffers. -/
private theorem bufReaches_br_proj {fn : V4Fn} {Stop : StepOutcome → BufMem → Prop}
    {b nextBlk : BlockId} {blk : V4Block} {nextArgs : List VarId}
    {sargs nextSArgs : List SymVal} {sbufs sbufs' : List SymBuf}
    {rs : RegEnv} {m : BufMem} {bases : Nat → BitVec 64}
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    (hBlk : fn.blocks[b]? = some blk) (hTerm : blk.term = .br nextBlk nextArgs)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hProj : (stepMlKemOpsFast symMap allocaMap blk.ops sargs.reverse sbufs).map
      (fun (senv', sbufs') => (nextArgs.map (symEnvGet senv'), sbufs')) =
      some (nextSArgs, sbufs'))
    (hMatch : SymBufsMatch sbufs m)
    (hNext : ∀ m', SymBufsMatch sbufs' m' →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop
        nextBlk (nextSArgs.map (SymVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b
      (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem := by
  cases hSt : stepMlKemOpsFast symMap allocaMap blk.ops sargs.reverse sbufs with
  | none => rw [hSt] at hProj; cases hProj
  | some p =>
      rcases p with ⟨senv', sb'⟩
      rw [hSt] at hProj
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hProj
      obtain ⟨hNextArgs, hSbEq⟩ := hProj
      subst hSbEq
      refine bufReaches_br_of_stepMlKemOpsFast hBlk hTerm hBases hSym hAlloca hSt hMatch fun m' hM' => ?_
      rw [hNextArgs]; exact hNext m' hM'

/-- Exact Barrett expression emitted by `b202..b204` via `evalMlKemRaw`. -/
private def b202RawBarrett (v : BitVec 128) : BitVec 128 :=
  simdMla8h v
    (simdSshr8h
      (simdAdd8h (simdSqdmulh8h v (dup8x16 ((20159#64).truncate 16)))
        0x04000400040004000400040004000400#128)
      11)
    0xf2fff2fff2fff2fff2fff2fff2fff2ff#128

private theorem b202RawBarrett_eq (v : BitVec 128) : b202RawBarrett v = simdBarrett8h v := by
  unfold b202RawBarrett
  have hC : ((20159#64).truncate 16) = 0x4ebf#16 := rfl
  rw [hC, FromSeedNttPure.dup_movi_0400, FromSeedNttPure.dup_movi_f2ff]
  exact FromSeedPolyBase.simdBarrett_mla_eq v

/-- Symbolic arguments at `b179` (with concrete `BitVec 64` pointers for Tier-1 handoff). -/
private def b179ValSArgs (prfPtr ePtr16 workPtr x29 zetaBase : BitVec 64) (r : Nat) : List SymVal :=
  [ .val (.int .w64 prfPtr), .val (.int .w64 ePtr16), .val (.int .w64 18426#64),
    .val (.int .w64 workPtr), .val (.int .w64 1017#64), .val (.int .w64 732#64),
    .val (.int .w64 608#64), .val (.int .w64 x29), .val (.int .w64 37463#64),
    .val (.int .w64 zetaBase), .val (.int .w64 24313#64), .val (.int .w64 55004#64),
    .val (.int .w64 8800#64), .val (.int .w64 411#64), .val (.int .w64 8859#64),
    .val (.int .w64 26675#64), .val (.int .w64 63965#64), .val (.int .w64 49373#64),
    .val (.int .w64 62209#64), .val (.int .w64 (BitVec.ofNat 64 r)), .val (.int .w64 20159#64),
    .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
    .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64) ]

private def b202StoreOrder : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 14, 15,
   18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]

private def b202CacheOut (f : Nat → BitVec 128) : List (Nat × BitVec 128) :=
  b202StoreOrder.reverse.map fun k => (16 * k, b202RawBarrett (f k))

private theorem runBrChain_preserves_bases {fn : V4Fn} {symMap : SymId → Option SymVal}
    {allocaMap : AllocaId → Option SymVal} {bases : Nat → BitVec 64} :
    ∀ (n : Nat) {b bEnd : BlockId} {sargs sargsEnd : List SymVal} {sbufs sbufsEnd : List SymBuf},
      runBrChain fn symMap allocaMap n b sargs sbufs = some (bEnd, sargsEnd, sbufsEnd) →
      (∀ i sb, sbufs[i]? = some sb → sb.base = bases i) →
      ∀ i sb, sbufsEnd[i]? = some sb → sb.base = bases i
  | 0, _, _, _, _, _, _, hRun, hB => by cases hRun; exact hB
  | n + 1, b, _, sargs, _, sbufs, _, hRun, hB => by
      simp only [runBrChain, Option.bind_eq_some_iff] at hRun
      rcases hRun with ⟨⟨b1, sargs1, sbufs1⟩, hStep, hRest⟩
      dsimp only [MlKemV5BufSim.stepBlockBrFast] at hStep
      cases hBlk : fn.blocks[b]? with
      | none => rw [hBlk] at hStep; cases hStep
      | some blk =>
          rw [hBlk] at hStep; dsimp only at hStep
          cases hTerm : blk.term <;> rw [hTerm] at hStep <;> try cases hStep
          simp only [Option.map_eq_some_iff] at hStep
          rcases hStep with ⟨⟨senv', sbufs'⟩, hOps, hEq⟩
          cases hEq
          exact runBrChain_preserves_bases n hRest
            (MlKemV5BufSim.stepMlKemOpsFast_preserves_bases hOps hB)

/-- Run `b202 → b203 → b204` (`32 × simdBarrett8h` in place on the 512-byte `eHat[r]` buffer)
    for symbolic `rNext : BitVec 64`, branching to `b179` (`rNext ≠ 3#64`) or `b205` (`rNext = 3#64`). -/
private theorem b202_to_b204_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {rNext prfPtr ePtr16 workPtr x29 ePtr zetaBase : BitVec 64}
    {f : Nat → BitVec 128} {m : BufMem}
    (hMatch : SymBufsMatch [sbPoly512 ePtr f] m)
    (hNext : ∀ m', SymBufsMatch [sbPoly512 ePtr (fun k => simdBarrett8h (f k))] m' →
      if (!(rNext - 3#64 == 0#64)) then
        BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 179
          ((b179ValSArgs (prfPtr + 128#64) (ePtr16 + 512#64) workPtr x29 zetaBase 0).set 19 (.val (.int .w64 rNext))
            |>.map (SymVal.eval (bases2 ePtr 0#64)))
          rs m' arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 205
          [.int .w64 x29] rs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 202
      ((b202PolySArgs rNext prfPtr ePtr16 workPtr x29 zetaBase).map (SymVal.eval (bases2 ePtr 0#64)))
      rs m arm64BufRawSem := by
  have hNoAlloca : ∀ (slot : AllocaId) (sv : SymVal),
      (fun _ : AllocaId => (none : Option SymVal)) slot = some sv →
      sv.eval (bases2 ePtr 0#64) = Val.int .w64 (ab slot) := fun _ _ h => nomatch h
  have hComb :
      ((runBrChain mlkemV5GenKp_l1 genKpSymMap (fun _ => none) 2 202
          (b202PolySArgs rNext prfPtr ePtr16 workPtr x29 zetaBase)
          [sbPoly512 ePtr f]).bind fun (bMid, argsMid, bufsMid) =>
        if Nat.beq bMid 204 then
          (stepMlKemOpsFast genKpSymMap (fun _ => none) blk204.ops argsMid.reverse bufsMid).map
            fun (senv', sbufs') =>
              (symEnvGet senv' 0,
               [101, 100, 99, 98, 97, 96, 95, 94, 92, 91, 90, 89, 88, 69, 68, 67, 66, 65, 64, 1, 62, 61, 60, 59, 58, 57, 56].map (symEnvGet senv'),
               [94].map (symEnvGet senv'),
               sbufs')
        else none) =
      some (.val (.bool (!(rNext - 3#64 == 0#64))),
        (b179ValSArgs (prfPtr + 128#64) (ePtr16 + 512#64) workPtr x29 zetaBase 0).set 19 (.val (.int .w64 (0#64 ||| rNext))),
        [.val (.int .w64 x29)],
        [{ sbPoly512 ePtr f with cache16 := b202CacheOut f }]) := rfl
  cases hRun : runBrChain mlkemV5GenKp_l1 genKpSymMap (fun _ => none) 2 202
      (b202PolySArgs rNext prfPtr ePtr16 workPtr x29 zetaBase) [sbPoly512 ePtr f] with
  | none => rw [hRun] at hComb; cases hComb
  | some mid =>
      rcases mid with ⟨bMid, argsMid, bufsMid⟩
      rw [hRun] at hComb; simp only [Option.bind_some] at hComb
      cases hEq204 : Nat.beq bMid 204 with
      | false => rw [hEq204] at hComb; cases hComb
      | true =>
          have hbMid : bMid = 204 := Nat.beq_eq.mp hEq204
          subst hbMid
          simp only [hEq204, ↓reduceIte] at hComb
          cases hSt204 : stepMlKemOpsFast genKpSymMap (fun _ => none) blk204.ops argsMid.reverse bufsMid with
          | none => rw [hSt204] at hComb; cases hComb
          | some p204 =>
              rcases p204 with ⟨senv', sbufs'⟩
              rw [hSt204] at hComb
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hComb
              obtain ⟨hCondVal, hTArgs, hEArgs, hSbEq⟩ := hComb
              subst hSbEq
              refine bufReaches_runBrChain 2 (bases1_poly ePtr f) genKpSymMap_ok hNoAlloca hRun hMatch ?_
              intro mMid hMMid
              have hBasesMid := runBrChain_preserves_bases 2 hRun (bases1_poly ePtr f)
              refine bufReaches_condBr_of_stepMlKemOpsFast blk204_eq blk204_term hBasesMid
                genKpSymMap_ok hNoAlloca hSt204 (by rw [hCondVal]; rfl) hMMid fun m' hM' => ?_
              obtain ⟨c0, mNil, rfl, hM0', hNil⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hM'
              have hmNil : mNil = [] := MlKemV5BufSim.symBufsMatch_nil_elim hNil
              subst hmNil
              have hRe0 : SymBuf.Matches (sbPoly512 ePtr (fun k => simdBarrett8h (f k))) c0 := by
                refine symBuf_rechunk16 (f := f) (f' := fun k => simdBarrett8h (f k)) rfl hM0' ?_
                intro k hk
                have hk32 : k < 32 := by dsimp [sbPoly512] at hk; omega
                rw [← b202RawBarrett_eq]
                interval_cases k <;> rfl
              have hK := hNext [c0] (MlKemV5BufSim.symBufsMatch_cons hRe0 MlKemV5BufSim.symBufsMatch_nil)
              rw [hTArgs, hEArgs, BitVec.zero_or]
              exact hK

/-! ## 4. Tier-1 `BufReaches` for CBD2 (`b179` + `b180..b185` × 2 → `b186`) -/

private def blk179 : V4Block := (mlkemV5GenKp_l1.blocks[179]?).getD default
private def blk180 : V4Block := (mlkemV5GenKp_l1.blocks[180]?).getD default
private def blk181 : V4Block := (mlkemV5GenKp_l1.blocks[181]?).getD default
private def blk182 : V4Block := (mlkemV5GenKp_l1.blocks[182]?).getD default
private def blk183 : V4Block := (mlkemV5GenKp_l1.blocks[183]?).getD default
private def blk184 : V4Block := (mlkemV5GenKp_l1.blocks[184]?).getD default
private def blk185 : V4Block := (mlkemV5GenKp_l1.blocks[185]?).getD default

private theorem blk179_eq : mlkemV5GenKp_l1.blocks[179]? = some blk179 := rfl
private theorem blk180_eq : mlkemV5GenKp_l1.blocks[180]? = some blk180 := rfl
private theorem blk181_eq : mlkemV5GenKp_l1.blocks[181]? = some blk181 := rfl
private theorem blk182_eq : mlkemV5GenKp_l1.blocks[182]? = some blk182 := rfl
private theorem blk183_eq : mlkemV5GenKp_l1.blocks[183]? = some blk183 := rfl
private theorem blk184_eq : mlkemV5GenKp_l1.blocks[184]? = some blk184 := rfl
private theorem blk185_eq : mlkemV5GenKp_l1.blocks[185]? = some blk185 := rfl

private theorem blk179_term : blk179.term = .br 180 [34, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 32, 53, 52, 51, 50, 49, 48, 47, 46, 36, 45, 44, 43, 42, 41, 40] := rfl
private theorem blk180_term : blk180.term = .br 181 [113, 112, 67, 56, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 2, 4, 1, 0, 3, 68, 11, 5, 8, 6, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84] := rfl
private theorem blk181_term : blk181.term = .br 182 [105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 0, 95, 94, 93, 92, 91, 36, 7, 8, 11, 2, 16, 61, 5, 18, 26, 6, 12, 3, 20, 23, 85, 21, 37, 17, 10, 58, 25, 4, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66] := rfl
private theorem blk185_term : blk185.term = .condBr 0 180 [77, 76, 17, 74, 73, 72, 71, 70, 69, 67, 66, 65, 64, 63, 55, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] 186 [77, 76, 17, 74, 73, 72, 71, 70, 69, 67, 66, 65, 64, 63, 47, 46, 45, 44, 43, 42, 41, 40, 38, 37, 36, 35, 34, 33] := rfl

/-- The 22 CBD2 constant entries at `0x770..0x8c0` expressed via `libcrux_ml_kem_cst16_off*Atom`,
    matching `Decaps768ReencNoiseCbdPure.{hwCbd2PartA, hwTranspose8x8}` syntactically. -/
private def cbd2CstEntriesAtom : List (Nat × BitVec 128) := [
  (0x770, word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off5b0Atom.bytes 0),
  (0x780, word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off5a0Atom.bytes 0),
  (0x790, word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off590Atom.bytes 0),
  (0x7a0, word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off580Atom.bytes 0),
  (0x7b0, word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off570Atom.bytes 0),
  (0x7c0, word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off560Atom.bytes 0),
  (0x7d0, word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off550Atom.bytes 0),
  (0x7e0, word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off540Atom.bytes 0),
  (0x7f0, word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off530Atom.bytes 0),
  (0x800, word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off520Atom.bytes 0),
  (0x810, word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off510Atom.bytes 0),
  (0x820, word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off500Atom.bytes 0),
  (0x830, word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4f0Atom.bytes 0),
  (0x840, word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4d0Atom.bytes 0),
  (0x850, word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4a0Atom.bytes 0),
  (0x860, word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off490Atom.bytes 0),
  (0x870, word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off480Atom.bytes 0),
  (0x880, word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off470Atom.bytes 0),
  (0x890, word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off460Atom.bytes 0),
  (0x8a0, word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4e0Atom.bytes 0),
  (0x8b0, word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4c0Atom.bytes 0),
  (0x8c0, word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4b0Atom.bytes 0)
]

private theorem cbd2CstEntriesAtom_eq : cbd2CstEntriesAtom = cbd2CstEntries.drop 2 := by
  decide

private theorem simdDeinterleave4_16b_eq_reg_bs (sIdx : Fin 4) (bs : List (BitVec 8)) :
    MlKemV5SimdBridgesWave4.simdDeinterleave4_16b sIdx
      (word128OfBytesLE bs 0) (word128OfBytesLE bs 16)
      (word128OfBytesLE bs 32) (word128OfBytesLE bs 48) =
    Arm64.simdDeinterleaveReg true 0#2 4 sIdx.1
      (word128OfBytesLE bs 0) (word128OfBytesLE bs 16)
      (word128OfBytesLE bs 32) (word128OfBytesLE bs 48) := by
  have hL : ∀ e : Fin 16,
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane8
        (MlKemV5SimdBridgesWave4.simdDeinterleave4_16b sIdx
          (word128OfBytesLE bs 0) (word128OfBytesLE bs 16)
          (word128OfBytesLE bs 32) (word128OfBytesLE bs 48)) e =
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane8
        (Arm64.simdDeinterleaveReg true 0#2 4 sIdx.1
          (word128OfBytesLE bs 0) (word128OfBytesLE bs 16)
          (word128OfBytesLE bs 32) (word128OfBytesLE bs 48)) e := by
    intro e
    have he := e.2; have hs := sIdx.2
    rw [MlKemV5SimdBridgesWave4.lane8_simdDeinterleave4_16b,
      Decaps768ReencNoiseBase.lane8_simdDeinterleaveReg_ld4 bs sIdx.1 sIdx.2 e]
    split
    · rw [Decaps768ReencNoiseBase.lane8_word128OfBytesLE]; dsimp only; congr 1; omega
    · split
      · rw [Decaps768ReencNoiseBase.lane8_word128OfBytesLE]; dsimp only; congr 1; omega
      · split
        · rw [Decaps768ReencNoiseBase.lane8_word128OfBytesLE]; dsimp only; congr 1; omega
        · rw [Decaps768ReencNoiseBase.lane8_word128OfBytesLE]; dsimp only; congr 1; omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) (hL ⟨i / 8, by omega⟩)
  simp only [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane8,
    BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, decide_true, Bool.true_and,
    show 8 * (i / 8) + i % 8 = i by omega] at h
  exact h

/-- Exact Part-A tuple emitted by `b180` + `b181.ops.take 9` on 4 input vectors `c0..c3`. -/
private def cbd2PartARaw (c0 c1 c2 c3 : BitVec 128) :
    BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 :=
  let t1 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 0 c0 c1 c2 c3
  let t2 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 1 c0 c1 c2 c3
  let t3 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 2 c0 c1 c2 c3
  let t4 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 3 c0 c1 c2 c3
  let w0_3 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4
    (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off490Atom.bytes 0)
  let w4_7 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4
    (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off480Atom.bytes 0)
  let w8_11 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4
    (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off470Atom.bytes 0)
  let w12_15 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4
    (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off460Atom.bytes 0)
  let m55 := 0x55555555555555555555555555555555#128
  let e0 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdUshr4s w0_3 1 &&& m55
  let o0 := w0_3 &&& m55
  let e1 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdUshr4s w4_7 1 &&& m55
  let o1 := w4_7 &&& m55
  let e2 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdUshr4s w8_11 1 &&& m55
  let o2 := w8_11 &&& m55
  let e3 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdUshr4s w12_15 1 &&& m55
  let o3 := w12_15 &&& m55
  let s0 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAdd4s e0 o0
  let s1 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAdd4s e1 o1
  let s2 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAdd4s e2 o2
  let s3 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAdd4s e3 o3
  (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUzp1_8h s0 s1,
   LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUzp2_8h s0 s1,
   LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAddhn2_8h
     (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAddhn4h e0 o0) e1 o1,
   LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUzp1_8h s2 s3,
   LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUzp2_8h s2 s3,
   LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAddhn2_8h
     (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAddhn4h e2 o2) e3 o3)

private theorem cbd2PartARaw_eq (bs64 : List (BitVec 8)) :
    cbd2PartARaw (word128OfBytesLE bs64 0) (word128OfBytesLE bs64 16)
      (word128OfBytesLE bs64 32) (word128OfBytesLE bs64 48) =
    Decaps768ReencNoiseCbdPure.hwCbd2PartA bs64 := by
  unfold cbd2PartARaw Decaps768ReencNoiseCbdPure.hwCbd2PartA
  dsimp only
  rw [simdDeinterleave4_16b_eq_reg_bs 0 bs64, simdDeinterleave4_16b_eq_reg_bs 1 bs64,
      simdDeinterleave4_16b_eq_reg_bs 2 bs64, simdDeinterleave4_16b_eq_reg_bs 3 bs64]
  rfl

/-- Exact syntactic row helper emitted by `b181..b182` (`bic8h` emits `dup8x16 0xff03/0xffc3/0xfff3`). -/
private def cbd2RowRaw (lo hi ah : BitVec 128) : Fin 8 → BitVec 128
  | ⟨0, _⟩ => simdSub8h (lo &&& 0x00030003000300030003000300030003#128)
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h lo 2 &&& 0x00030003000300030003000300030003#128)
  | ⟨1, _⟩ => simdSub8h (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h lo 4 &&& 0x00030003000300030003000300030003#128)
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h lo 6 &&& 0x00030003000300030003000300030003#128)
  | ⟨2, _⟩ => simdSub8h (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h lo 8 &&& dup8x16 0xff03#16)
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h lo 10 &&& dup8x16 0xffc3#16)
  | ⟨3, _⟩ => simdSub8h (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h lo 12 &&& dup8x16 0xfff3#16)
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h lo 14)
  | ⟨4, _⟩ => simdSub8h (ah &&& 0x00030003000300030003000300030003#128)
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h hi 2 &&& 0x00030003000300030003000300030003#128)
  | ⟨5, _⟩ => simdSub8h (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h hi 4 &&& 0x00030003000300030003000300030003#128)
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h hi 6 &&& 0x00030003000300030003000300030003#128)
  | ⟨6, _⟩ => simdSub8h (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h hi 8 &&& dup8x16 0xff03#16)
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h hi 10 &&& dup8x16 0xffc3#16)
  | ⟨_ + 7, _⟩ => simdSub8h (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h hi 12 &&& dup8x16 0xfff3#16)
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h hi 14)

private theorem cbd2RowRaw_eq (lo hi ah : BitVec 128) (i : Fin 8) :
    cbd2RowRaw lo hi ah i = Decaps768ReencNoiseCbdPure.hwCbd2Row lo hi ah i := by
  have h1 : dup8x16 0xff03#16 = 0xff03ff03ff03ff03ff03ff03ff03ff03#128 := by decide
  have h2 : dup8x16 0xffc3#16 = 0xffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3#128 := by decide
  have h3 : dup8x16 0xfff3#16 = 0xfff3fff3fff3fff3fff3fff3fff3fff3#128 := by decide
  fin_cases i <;> simp only [cbd2RowRaw, Decaps768ReencNoiseCbdPure.hwCbd2Row, h1, h2, h3]

private def cbd2PartBRaw (lo0 hi0 ah0 lo1 hi1 ah1 : BitVec 128) (m : Fin 16) : BitVec 128 :=
  if h : m.1 < 8 then
    Decaps768ReencNoiseCbdPure.hwTranspose8x8
      (cbd2RowRaw lo0 hi0 ah0 0) (cbd2RowRaw lo0 hi0 ah0 1)
      (cbd2RowRaw lo0 hi0 ah0 2) (cbd2RowRaw lo0 hi0 ah0 3)
      (cbd2RowRaw lo0 hi0 ah0 4) (cbd2RowRaw lo0 hi0 ah0 5)
      (cbd2RowRaw lo0 hi0 ah0 6) (cbd2RowRaw lo0 hi0 ah0 7) ⟨m.1, h⟩
  else
    Decaps768ReencNoiseCbdPure.hwTranspose8x8
      (cbd2RowRaw lo1 hi1 ah1 0) (cbd2RowRaw lo1 hi1 ah1 1)
      (cbd2RowRaw lo1 hi1 ah1 2) (cbd2RowRaw lo1 hi1 ah1 3)
      (cbd2RowRaw lo1 hi1 ah1 4) (cbd2RowRaw lo1 hi1 ah1 5)
      (cbd2RowRaw lo1 hi1 ah1 6) (cbd2RowRaw lo1 hi1 ah1 7) ⟨m.1 - 8, by omega⟩

private theorem cbd2PartBRaw_eq (lo0 hi0 ah0 lo1 hi1 ah1 : BitVec 128) (m : Fin 16) :
    cbd2PartBRaw lo0 hi0 ah0 lo1 hi1 ah1 m =
      Decaps768ReencNoiseCbdPure.hwCbd2PartB lo0 hi0 ah0 lo1 hi1 ah1 m := by
  unfold cbd2PartBRaw Decaps768ReencNoiseCbdPure.hwCbd2PartB
  split <;> simp only [cbd2RowRaw_eq]

private def cbd2PartBStoreOrder : List (Fin 16) :=
  [12, 13, 14, 15, 10, 11, 8, 9, 6, 7, 2, 3, 4, 5, 0, 1]

private def cbd2PartBCacheOut (lo0 hi0 ah0 lo1 hi1 ah1 : BitVec 128) (outOff : Nat) :
    List (Nat × BitVec 128) :=
  cbd2PartBStoreOrder.reverse.map fun m => (outOff + 16 * m.1, cbd2PartBRaw lo0 hi0 ah0 lo1 hi1 ah1 m)

private def bases4 (b0 b1 b2 b3 : BitVec 64) : Nat → BitVec 64
  | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ => 0#64

private def sbufsCbd (base inPtr workPtr : BitVec 64)
    (f0 : Nat → BitVec 128) (c0 c1 c2 c3 : BitVec 128) (fWork : Nat → BitVec 128) : List SymBuf :=
  [ { base := base, len := 2256, dq := .full, chunk16 := some f0, cache16 := cbd2CstEntriesAtom },
    { base := inPtr, len := 64, dq := .full,
      cache16 := [(0, c0), (16, c1), (32, c2), (48, c3)] },
    { base := workPtr, len := 512, dq := .full, chunk16 := some fWork },
    { base := base + 29960#64, len := 8, dq := .full } ]

private theorem bases4_cbd (base inPtr workPtr : BitVec 64)
    (f0 : Nat → BitVec 128) (c0 c1 c2 c3 : BitVec 128) (fWork : Nat → BitVec 128) :
    ∀ i sb, (sbufsCbd base inPtr workPtr f0 c0 c1 c2 c3 fWork)[i]? = some sb →
      sb.base = bases4 base inPtr workPtr (base + 29960#64) i := by
  intro i sb h
  rcases i with _ | _ | _ | _ | _ <;> simp [sbufsCbd] at h <;> subst h <;> rfl

/-- Symbolic arguments at `b180` (CBD2 loop body, 4-buffer framing). -/
private def b180CbdSArgs (rNext prfPtr ePtr16 zetaBase r : BitVec 64) (outOff : Nat) : List SymVal :=
  [ .val (.int .w64 rNext), .val (.int .w64 prfPtr), .val (.int .w64 ePtr16),
    .val (.int .w64 18426#64), .ptr 2 0, .val (.int .w64 1017#64),
    .val (.int .w64 732#64), .val (.int .w64 608#64), .ptr 3 72,
    .val (.int .w64 37463#64), .val (.int .w64 zetaBase), .val (.int .w64 24313#64),
    .val (.int .w64 55004#64), .val (.int .w64 8800#64), .ptr 1 0,
    .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
    .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
    .val (.int .w64 r), .val (.int .w64 20159#64), .val (.int .w64 (BitVec.ofNat 64 outOff)),
    .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
    .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64) ]

/-- Symbolic arguments at `b186` (CBD2 exit, with `workPtr` = `.ptr 2 0`, `x29` = `.ptr 3 72`). -/
private def b186CbdExitSArgs (rNext prfPtr ePtr16 zetaBase r : BitVec 64) : List SymVal :=
  [ .val (.int .w64 rNext), .val (.int .w64 prfPtr), .val (.int .w64 ePtr16),
    .val (.int .w64 18426#64), .ptr 2 0, .val (.int .w64 1017#64),
    .val (.int .w64 732#64), .val (.int .w64 608#64), .ptr 3 72,
    .val (.int .w64 37463#64), .val (.int .w64 zetaBase), .val (.int .w64 24313#64),
    .val (.int .w64 55004#64), .val (.int .w64 8800#64),
    .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
    .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
    .val (.int .w64 r), .val (.int .w64 20159#64),
    .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
    .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64) ]

/-- Mid-block symbolic environment at `b181` op 9 (abstracting the 6 Part-A outputs). -/
private def b181MidSenv (rNext prfPtr zetaBase r : BitVec 64) (outOff : Nat)
    (lo0 hi0 ah0 lo1 hi1 ah1 : BitVec 128)
    (d6 d7 d8 d24 d25 d26 d27 d29 d30 d31 d32 d33 : SymVal) : List SymVal :=
  [ .val (.v128 ah1), .val (.v128 hi1), .val (.v128 lo1),
    .val (.v128 ah0), .val (.v128 hi0), .val (.v128 lo0),
    d6, d7, d8,
    .val (.int .w64 63994#64), .val (.int .w64 64855#64), .val (.int .w64 39294#64),
    .val (.int .w64 21438#64), .val (.int .w64 63934#64), .val (.int .w64 64434#64),
    .val (.int .w64 (BitVec.ofNat 64 outOff)), .val (.int .w64 20159#64), .val (.int .w64 r),
    .val (.int .w64 62209#64), .val (.int .w64 49373#64), .val (.int .w64 63965#64),
    .val (.int .w64 26675#64), .val (.int .w64 8859#64), .val (.int .w64 411#64),
    d24, d25, d26, d27, .ptr 1 64, d29, d30, d31, d32, d33,
    .val (.int .w64 8800#64), .val (.int .w64 55004#64), .val (.int .w64 24313#64),
    .val (.int .w64 zetaBase), .val (.int .w64 37463#64), .ptr 3 72,
    .val (.int .w64 608#64), .val (.int .w64 732#64), .val (.int .w64 1017#64),
    .ptr 2 0, .val (.int .w64 18426#64), .ptr 0 1824, .ptr 0 1824,
    .val (.int .w64 prfPtr), .val (.int .w64 rNext) ]

private def sbufsCbdMid (base inPtr workPtr ePtr16 : BitVec 64)
    (f0 : Nat → BitVec 128) (c0 c1 c2 c3 : BitVec 128) (fWork : Nat → BitVec 128) : List SymBuf :=
  [ { base := base, len := 2256, dq := .full, chunk16 := some f0, cache16 := cbd2CstEntriesAtom },
    { base := inPtr, len := 64, dq := .full,
      cache16 := [(0, c0), (16, c1), (32, c2), (48, c3)] },
    { base := workPtr, len := 512, dq := .full, chunk16 := some fWork },
    { base := base + 29960#64, len := 8, dq := .full, cache8 := [(0, ePtr16)] } ]

/-- Verify CBD2 Part A (`b180` + `b181.ops.take 9`) produces `b181MidSenv` with `cbd2PartARaw`! -/
private theorem cbd2_partA_step (base inPtr workPtr rNext prfPtr ePtr16 zetaBase r : BitVec 64)
    (outOff : Nat) (f0 : Nat → BitVec 128) (c0 c1 c2 c3 : BitVec 128) (fWork : Nat → BitVec 128) :
    ∃ d6 d7 d8 d24 d25 d26 d27 d29 d30 d31 d32 d33,
      ((stepMlKemOpsFast genKpSymMap genKpAllocaMap blk180.ops
          (b180CbdSArgs rNext prfPtr ePtr16 zetaBase r outOff).reverse
          (sbufsCbd base inPtr workPtr f0 c0 c1 c2 c3 fWork)).bind fun (senv180, sbufs180) =>
        let args181 := [113, 112, 67, 56, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 2, 4, 1, 0, 3, 68, 11, 5, 8, 6, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84].map (symEnvGet senv180)
        stepMlKemOpsFast genKpSymMap genKpAllocaMap (blk181.ops.take 9) args181.reverse sbufs180) =
      let p := cbd2PartARaw c0 c1 c2 c3
      some (b181MidSenv rNext prfPtr zetaBase r outOff p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
              d6 d7 d8 d24 d25 d26 d27 d29 d30 d31 d32 d33,
            sbufsCbdMid base inPtr workPtr ePtr16 f0 c0 c1 c2 c3 fWork) :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

private def cbd2PartBOut (base inPtr workPtr rNext prfPtr ePtr16 zetaBase r : BitVec 64)
    (outOff : Nat) (f0 : Nat → BitVec 128) (c0 c1 c2 c3 lo0 hi0 ah0 lo1 hi1 ah1 : BitVec 128)
    (fWork : Nat → BitVec 128)
    (d6 d7 d8 d24 d25 d26 d27 d29 d30 d31 d32 d33 : SymVal) :=
  (stepMlKemOpsFast genKpSymMap genKpAllocaMap (blk181.ops.drop 9)
      (b181MidSenv rNext prfPtr zetaBase r outOff lo0 hi0 ah0 lo1 hi1 ah1
        d6 d7 d8 d24 d25 d26 d27 d29 d30 d31 d32 d33)
      (sbufsCbdMid base inPtr workPtr ePtr16 f0 c0 c1 c2 c3 fWork)).bind fun (senv181, sbufs181) =>
    let args182 := [105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 0, 95, 94, 93, 92, 91, 36, 7, 8, 11, 2, 16, 61, 5, 18, 26, 6, 12, 3, 20, 23, 85, 21, 37, 17, 10, 58, 25, 4, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66].map (symEnvGet senv181)
    (runBrChain mlkemV5GenKp_l1 genKpSymMap genKpAllocaMap 3 182 args182 sbufs181).bind fun (bEnd, args185, sbufs185) =>
      if Nat.beq bEnd 185 then
        (stepMlKemOpsFast genKpSymMap genKpAllocaMap blk185.ops args185.reverse sbufs185).map fun (senv185, sbufsOut) =>
          (symEnvGet senv185 0,
           (if outOff = 0 then
              [77, 76, 17, 74, 73, 72, 71, 70, 69, 67, 66, 65, 64, 63, 55, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33]
            else
              [77, 76, 17, 74, 73, 72, 71, 70, 69, 67, 66, 65, 64, 63, 47, 46, 45, 44, 43, 42, 41, 40, 38, 37, 36, 35, 34, 33]).map (symEnvGet senv185),
           sbufsOut)
      else none

private theorem lookupNat_cons_ne {α : Type} {a k : Nat} {v : α} {tl : List (Nat × α)}
    (h : a ≠ k) : lookupNat ((a, v) :: tl) k = lookupNat tl k := by
  have hb : Nat.beq a k = false := by
    cases hEq : Nat.beq a k with
    | false => rfl
    | true => exact absurd (Nat.beq_eq.mp hEq) h
  simp only [lookupNat, hb, Bool.false_eq_true, ↓reduceIte]

private theorem cbd2_partB_step_0 (base inPtr workPtr rNext prfPtr ePtr16 zetaBase r : BitVec 64)
    (f0 : Nat → BitVec 128) (c0 c1 c2 c3 lo0 hi0 ah0 lo1 hi1 ah1 : BitVec 128)
    (fWork : Nat → BitVec 128)
    (d6 d7 d8 d24 d25 d26 d27 d29 d30 d31 d32 d33 : SymVal) :
    ∃ sb0Cache : List (Nat × BitVec 128),
      (∀ k, k < 0x600 ∨ 0x770 ≤ k → lookupNat sb0Cache k = lookupNat cbd2CstEntriesAtom k) ∧
      cbd2PartBOut base inPtr workPtr rNext prfPtr ePtr16 zetaBase r 0 f0 c0 c1 c2 c3 lo0 hi0 ah0 lo1 hi1 ah1 fWork
        d6 d7 d8 d24 d25 d26 d27 d29 d30 d31 d32 d33 =
      some (.val (.bool true),
        (b180CbdSArgs rNext prfPtr ePtr16 zetaBase r 256).set 14 (.ptr 1 64),
        [ { base := base, len := 2256, dq := .full, chunk16 := some f0, cache16 := sb0Cache },
          { base := inPtr, len := 64, dq := .full, cache16 := [(0, c0), (16, c1), (32, c2), (48, c3)] },
          { base := workPtr, len := 512, dq := .full, chunk16 := some fWork,
            cache16 := cbd2PartBCacheOut lo0 hi0 ah0 lo1 hi1 ah1 0 },
          { base := base + 29960#64, len := 8, dq := .full, cache8 := [(0, ePtr16)] } ]) := by
  refine ⟨_, ?_, rfl⟩
  intro k hk
  simp only [BitVec.toNat_ofNat]
  repeat rw [lookupNat_cons_ne (by omega)]
  rfl

private theorem cbd2_partB_step_256 (base inPtr workPtr rNext prfPtr ePtr16 zetaBase r : BitVec 64)
    (f0 : Nat → BitVec 128) (c0 c1 c2 c3 lo0 hi0 ah0 lo1 hi1 ah1 : BitVec 128)
    (fWork : Nat → BitVec 128)
    (d6 d7 d8 d24 d25 d26 d27 d29 d30 d31 d32 d33 : SymVal) :
    ∃ sb0Cache : List (Nat × BitVec 128),
      (∀ k, k < 0x600 ∨ 0x770 ≤ k → lookupNat sb0Cache k = lookupNat cbd2CstEntriesAtom k) ∧
      cbd2PartBOut base inPtr workPtr rNext prfPtr ePtr16 zetaBase r 256 f0 c0 c1 c2 c3 lo0 hi0 ah0 lo1 hi1 ah1 fWork
        d6 d7 d8 d24 d25 d26 d27 d29 d30 d31 d32 d33 =
      some (.val (.bool false),
        b186CbdExitSArgs rNext prfPtr ePtr16 zetaBase r,
        [ { base := base, len := 2256, dq := .full, chunk16 := some f0, cache16 := sb0Cache },
          { base := inPtr, len := 64, dq := .full, cache16 := [(0, c0), (16, c1), (32, c2), (48, c3)] },
          { base := workPtr, len := 512, dq := .full, chunk16 := some fWork,
            cache16 := cbd2PartBCacheOut lo0 hi0 ah0 lo1 hi1 ah1 256 },
          { base := base + 29960#64, len := 8, dq := .full, cache8 := [(0, ePtr16)] } ]) := by
  refine ⟨_, ?_, rfl⟩
  intro k hk
  simp only [BitVec.toNat_ofNat]
  repeat rw [lookupNat_cons_ne (by omega)]
  rfl

/-- Full single-iteration CBD2 (`b180..b185`) Tier-1 `BufReaches` theorem (independent of `r`!):
    reads 64 bytes `bs64` at `inPtr`, writes `16 × 16` B (`hwCbd2OutVec bs64 0..15`) at
    `workPtr + outOff`, preserves `[0..0x600)` and `cbd2CstEntries` in `buf0`, and branches to
    `b180` (`outOff = 0`, with `inPtr + 64`, `outOff = 256`) or `b186` (`outOff = 256`). -/
private theorem cbd2_iter_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base inPtr workPtr rNext prfPtr ePtr16 zetaBase r : BitVec 64}
    {outOff : Nat} (hOff : outOff = 0 ∨ outOff = 256)
    {bs64 : List (BitVec 8)} {f0 fWork : Nat → BitVec 128} {m : BufMem}
    (hAb0 : ab 0 = base)
    (hMatch : SymBufsMatch
      (sbufsCbd base inPtr workPtr f0
        (word128OfBytesLE bs64 0) (word128OfBytesLE bs64 16)
        (word128OfBytesLE bs64 32) (word128OfBytesLE bs64 48) fWork) m)
    (hNext : ∀ (f0' : Nat → BitVec 128) m',
      (∀ k, k < 96 ∨ 119 ≤ k → f0' k = f0 k) →
      let fWork' : Nat → BitVec 128 := fun k =>
        if h : outOff / 16 ≤ k ∧ k < outOff / 16 + 16 then
          Decaps768ReencNoiseCbdPure.hwCbd2OutVec bs64 ⟨k - outOff / 16, by omega⟩
        else fWork k
      SymBufsMatch
        [ { base := base, len := 2256, dq := .full, chunk16 := some f0', cache16 := cbd2CstEntriesAtom },
          { base := inPtr, len := 64, dq := .full,
            cache16 := [(0, word128OfBytesLE bs64 0), (16, word128OfBytesLE bs64 16),
                        (32, word128OfBytesLE bs64 32), (48, word128OfBytesLE bs64 48)] },
          { base := workPtr, len := 512, dq := .full, chunk16 := some fWork' },
          { base := base + 29960#64, len := 8, dq := .full, cache8 := [(0, ePtr16)] } ] m' →
      if outOff = 0 then
        BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 180
          (((b180CbdSArgs rNext prfPtr ePtr16 zetaBase r 256).set 14 (.ptr 1 64)).map
            (SymVal.eval (bases4 base inPtr workPtr (base + 29960#64))))
          rs m' arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 186
          ((b186CbdExitSArgs rNext prfPtr ePtr16 zetaBase r).map
            (SymVal.eval (bases4 base inPtr workPtr (base + 29960#64))))
          rs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 180
      ((b180CbdSArgs rNext prfPtr ePtr16 zetaBase r outOff).map
        (SymVal.eval (bases4 base inPtr workPtr (base + 29960#64))))
      rs m arm64BufRawSem := by
  let c0 := word128OfBytesLE bs64 0
  let c1 := word128OfBytesLE bs64 16
  let c2 := word128OfBytesLE bs64 32
  let c3 := word128OfBytesLE bs64 48
  let b4 := bases4 base inPtr workPtr (base + 29960#64)
  have hAl : ∀ slot sv, genKpAllocaMap slot = some sv → sv.eval b4 = .int .w64 (ab slot) :=
    genKpAllocaMap_ok hAb0 rfl
  obtain ⟨d6, d7, d8, d24, d25, d26, d27, d29, d30, d31, d32, d33, hPartA⟩ :=
    cbd2_partA_step base inPtr workPtr rNext prfPtr ePtr16 zetaBase r outOff f0 c0 c1 c2 c3 fWork
  cases hSt180 : stepMlKemOpsFast genKpSymMap genKpAllocaMap blk180.ops
      (b180CbdSArgs rNext prfPtr ePtr16 zetaBase r outOff).reverse
      (sbufsCbd base inPtr workPtr f0 c0 c1 c2 c3 fWork) with
  | none => rw [hSt180] at hPartA; cases hPartA
  | some p180 =>
      rcases p180 with ⟨senv180, sbufs180⟩
      rw [hSt180] at hPartA; simp only [Option.bind_some] at hPartA
      refine bufReaches_br_of_stepMlKemOpsFast blk180_eq blk180_term
        (bases4_cbd base inPtr workPtr f0 c0 c1 c2 c3 fWork) genKpSymMap_ok hAl hSt180 hMatch ?_
      intro m181 hM181
      have hBases181 := MlKemV5BufSim.stepMlKemOpsFast_preserves_bases hSt180
        (bases4_cbd base inPtr workPtr f0 c0 c1 c2 c3 fWork)
      -- Split `blk181.ops` at op 9!
      let pA := cbd2PartARaw c0 c1 c2 c3
      have hPAEq : pA = Decaps768ReencNoiseCbdPure.hwCbd2PartA bs64 := cbd2PartARaw_eq bs64
      have hPartB_run :
          ∃ sb0Cache : List (Nat × BitVec 128),
            (∀ k, k < 0x600 ∨ 0x770 ≤ k → lookupNat sb0Cache k = lookupNat cbd2CstEntriesAtom k) ∧
            cbd2PartBOut base inPtr workPtr rNext prfPtr ePtr16 zetaBase r outOff f0 c0 c1 c2 c3
              pA.1 pA.2.1 pA.2.2.1 pA.2.2.2.1 pA.2.2.2.2.1 pA.2.2.2.2.2 fWork
              d6 d7 d8 d24 d25 d26 d27 d29 d30 d31 d32 d33 =
            some (.val (.bool (decide (outOff = 0))),
              (if outOff = 0 then (b180CbdSArgs rNext prfPtr ePtr16 zetaBase r 256).set 14 (.ptr 1 64)
               else b186CbdExitSArgs rNext prfPtr ePtr16 zetaBase r),
              [ { base := base, len := 2256, dq := .full, chunk16 := some f0, cache16 := sb0Cache },
                { base := inPtr, len := 64, dq := .full, cache16 := [(0, c0), (16, c1), (32, c2), (48, c3)] },
                { base := workPtr, len := 512, dq := .full, chunk16 := some fWork,
                  cache16 := cbd2PartBCacheOut pA.1 pA.2.1 pA.2.2.1 pA.2.2.2.1 pA.2.2.2.2.1 pA.2.2.2.2.2 outOff },
                { base := base + 29960#64, len := 8, dq := .full, cache8 := [(0, ePtr16)] } ]) := by
        rcases hOff with rfl | rfl
        · exact cbd2_partB_step_0 ..
        · exact cbd2_partB_step_256 ..
      obtain ⟨sb0Cache, hSb0Keys, hPartB⟩ := hPartB_run
      unfold cbd2PartBOut at hPartB
      cases hSt181b : stepMlKemOpsFast genKpSymMap genKpAllocaMap (blk181.ops.drop 9)
          (b181MidSenv rNext prfPtr zetaBase r outOff pA.1 pA.2.1 pA.2.2.1 pA.2.2.2.1 pA.2.2.2.2.1 pA.2.2.2.2.2
            d6 d7 d8 d24 d25 d26 d27 d29 d30 d31 d32 d33)
          (sbufsCbdMid base inPtr workPtr ePtr16 f0 c0 c1 c2 c3 fWork) with
      | none => rw [hSt181b] at hPartB; cases hPartB
      | some p181b =>
          rcases p181b with ⟨senv181, sbufs181⟩
          rw [hSt181b] at hPartB; simp only [Option.bind_some] at hPartB
          have hSt181Full : stepMlKemOpsFast genKpSymMap genKpAllocaMap blk181.ops
              (([113, 112, 67, 56, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 2, 4, 1, 0, 3, 68, 11, 5, 8, 6, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84].map (symEnvGet senv180)).reverse)
              sbufs180 = some (senv181, sbufs181) := by
            rw [← List.take_append_drop 9 blk181.ops, MlKemV5BufSim.stepMlKemOpsFast_append]
            have hA : stepMlKemOpsFast genKpSymMap genKpAllocaMap (blk181.ops.take 9)
                (([113, 112, 67, 56, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 2, 4, 1, 0, 3, 68, 11, 5, 8, 6, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84].map (symEnvGet senv180)).reverse)
                sbufs180 =
                some (b181MidSenv rNext prfPtr zetaBase r outOff pA.1 pA.2.1 pA.2.2.1 pA.2.2.2.1
                  pA.2.2.2.2.1 pA.2.2.2.2.2 d6 d7 d8 d24 d25 d26 d27 d29 d30 d31 d32 d33,
                  sbufsCbdMid base inPtr workPtr ePtr16 f0 c0 c1 c2 c3 fWork) := hPartA
            rw [hA, Option.bind_some]
            exact hSt181b
          refine bufReaches_br_of_stepMlKemOpsFast blk181_eq blk181_term hBases181 genKpSymMap_ok hAl
            hSt181Full hM181 fun m182 hM182 => ?_
          have hBases182 := MlKemV5BufSim.stepMlKemOpsFast_preserves_bases hSt181Full hBases181
          cases hRun : runBrChain mlkemV5GenKp_l1 genKpSymMap genKpAllocaMap 3 182
              ([105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 0, 95, 94, 93, 92, 91, 36, 7, 8, 11, 2, 16, 61, 5, 18, 26, 6, 12, 3, 20, 23, 85, 21, 37, 17, 10, 58, 25, 4, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66].map (symEnvGet senv181))
              sbufs181 with
          | none => rw [hRun] at hPartB; cases hPartB
          | some mid =>
              rcases mid with ⟨bEnd, args185, sbufs185⟩
              rw [hRun] at hPartB; simp only [Option.bind_some] at hPartB
              cases hEq185 : Nat.beq bEnd 185 with
              | false => rw [hEq185] at hPartB; cases hPartB
              | true =>
                  have hbEnd : bEnd = 185 := Nat.beq_eq.mp hEq185
                  subst hbEnd; simp only [hEq185, ↓reduceIte] at hPartB
                  refine bufReaches_runBrChain 3 hBases182 genKpSymMap_ok hAl hRun hM182 fun m185 hM185 => ?_
                  have hBases185 := runBrChain_preserves_bases 3 hRun hBases182
                  refine bufReaches_condBr_proj blk185_eq blk185_term hBases185 genKpSymMap_ok hAl
                    (cond := decide (outOff = 0))
                    (by simpa [Bool.decide_eq_true] using hPartB) hM185 fun mOut hMOut => ?_
                  -- Unpack the 4 buffers, fold `buf0` scratch into `f0'`, fold `buf2` writes into `fWork'`!
                  obtain ⟨cell0, mT1, rfl, hM0, hMT1⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hMOut
                  obtain ⟨cell1, mT2, rfl, hM1, hMT2⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hMT1
                  obtain ⟨cell2, mT3, rfl, hM2, hMT3⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hMT2
                  let f0' : Nat → BitVec 128 := fun k =>
                    if k < 96 ∨ 119 ≤ k then f0 k
                    else match lookupNat sb0Cache (16 * k) with | some v => v | none => f0 k
                  have hM0' : SymBuf.Matches
                      { base := base, len := 2256, dq := .full, chunk16 := some f0',
                        cache16 := cbd2CstEntriesAtom } cell0 := by
                    rcases hM0 with ⟨bs0, hC0, hL0, hB0, _, hC16_0, _, hCh0⟩
                    refine ⟨bs0, hC0, hL0, hB0, (fun _ h => nomatch h), ?_, (fun _ _ h => nomatch h), ?_⟩
                    · intro off v hLk
                      have hOffGe : off < 0x600 ∨ 0x770 ≤ off := by
                        have hMem : ∀ l : List (Nat × BitVec 128), lookupNat l off = some v →
                            (∀ p ∈ l, 0x770 ≤ p.1) → 0x770 ≤ off := by
                          intro l hl hall
                          induction l with
                          | nil => cases hl
                          | cons p tl ih =>
                              simp only [lookupNat] at hl
                              split at hl
                              · rename_i heq; have := Nat.beq_eq.mp heq
                                subst this; exact hall p (List.mem_cons_self ..)
                              · exact ih hl (fun q hq => hall q (List.mem_cons_of_mem p hq))
                        exact Or.inr (hMem cbd2CstEntriesAtom hLk (by
                          intro p hp
                          simp only [cbd2CstEntriesAtom, List.mem_cons, List.not_mem_nil, or_false] at hp
                          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
                      rw [← hSb0Keys off hOffGe] at hLk
                      exact hC16_0 off v hLk
                    · intro g k hg hMiss hLt
                      cases hg
                      dsimp only [f0']
                      by_cases hOut : k < 96 ∨ 119 ≤ k
                      · simp only [hOut, ↓reduceIte]
                        have hMissSb0 : lookupNat sb0Cache (16 * k) = none := by
                          rw [hSb0Keys (16 * k) (by omega)]; exact hMiss
                        exact hCh0 f0 k rfl hMissSb0 hLt
                      · simp only [hOut, ↓reduceIte]
                        cases hLk : lookupNat sb0Cache (16 * k) with
                        | some v => exact (hC16_0 (16 * k) v hLk).2.2
                        | none => exact hCh0 f0 k rfl hLk hLt
                  have hM2' : SymBuf.Matches
                      { base := workPtr, len := 512, dq := .full,
                        chunk16 := some fun k =>
                          if h : outOff / 16 ≤ k ∧ k < outOff / 16 + 16 then
                            Decaps768ReencNoiseCbdPure.hwCbd2OutVec bs64 ⟨k - outOff / 16, by omega⟩
                          else fWork k } cell2 := by
                    refine symBuf_rechunk16 (f := fWork) rfl hM2 fun k hk => ?_
                    have hk32 : k < 32 := by dsimp at hk; omega
                    rcases hOff with rfl | rfl
                    · interval_cases k <;>
                        simp only [cbd2PartBCacheOut, cbd2PartBStoreOrder, List.reverse,
                          Decaps768ReencNoiseCbdPure.hwCbd2OutVec, ← hPAEq,
                          cbd2PartBRaw_eq] <;>
                        rfl
                    · interval_cases k <;>
                        simp only [cbd2PartBCacheOut, cbd2PartBStoreOrder, List.reverse,
                          Decaps768ReencNoiseCbdPure.hwCbd2OutVec, ← hPAEq,
                          cbd2PartBRaw_eq] <;>
                        rfl
                  have hRes := hNext f0' (cell0 :: cell1 :: cell2 :: mT3)
                    (fun k hk => by simp only [f0', hk, ↓reduceIte])
                    (MlKemV5BufSim.symBufsMatch_cons hM0'
                      (MlKemV5BufSim.symBufsMatch_cons hM1
                        (MlKemV5BufSim.symBufsMatch_cons hM2' hMT3)))
                  rcases hOff with rfl | rfl
                  · simpa using hRes
                  · simpa using hRes

/-! ## 4b. Single-Block Bridges `b179` (zero `workPtr`) & `b200` (load `0x5e0`) -/

/-- `b179 → b180`: zeroes `workPtr` (`[10032..10544)`) in `stack[0..10544)`, preserving `[0..10032)`. -/
private theorem b179_step_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base prfPtr ePtr16 zetaBase r : BitVec 64}
    {fStack : Nat → BitVec 128} {m : BufMem}
    (hAb0 : ab 0 = base)
    (hMatch : SymBufsMatch [{ base := base, len := 10544, dq := .full, chunk16 := some fStack }] m)
    (hNext : ∀ m',
      SymBufsMatch
        [{ base := base, len := 10544, dq := .full,
           chunk16 := some (fun k => if 627 ≤ k ∧ k < 659 then 0#128 else fStack k) }] m' →
      BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 180
        ((b180CbdSArgs (r + 1#64) prfPtr ePtr16 zetaBase r 0).map
          (SymVal.eval (bases4 base prfPtr (base + 10032#64) (base + 29960#64))))
        rs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 179
      (((b179ValSArgs prfPtr ePtr16 (base + 10032#64) (base + 30032#64) zetaBase 0).set 19 (.val (.int .w64 r))).map
        (SymVal.eval (bases2 base 0#64)))
      rs m arm64BufRawSem := by
  let b1 := bases2 base 0#64
  have hBases : ∀ i sb, ([({ base := base, len := 10544, dq := .full, chunk16 := some fStack } : SymBuf)])[i]? = some sb → sb.base = b1 i := by
    intro i sb h; rcases i with _ | _ <;> simp at h; subst h; rfl
  have hStep :
      (stepMlKemOpsFast genKpSymMap genKpAllocaMap blk179.ops
          ((b179ValSArgs prfPtr ePtr16 (base + 10032#64) (base + 30032#64) zetaBase 0).set 19 (.val (.int .w64 r))).reverse
          [{ base := base, len := 10544, dq := .full, chunk16 := some fStack }]).map
        (fun (senv', sbufs') =>
          ([34, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 32, 53, 52, 51, 50, 49, 48, 47, 46, 36, 45, 44, 43, 42, 41, 40].map (symEnvGet senv'),
           sbufs')) =
      some (
        [ .val (.int .w64 (r + 1#64)), .val (.int .w64 prfPtr), .val (.int .w64 ePtr16),
          .val (.int .w64 18426#64), .val (.int .w64 (base + 10032#64)), .val (.int .w64 1017#64),
          .val (.int .w64 732#64), .val (.int .w64 608#64), .val (.int .w64 (base + 30032#64)),
          .val (.int .w64 37463#64), .val (.int .w64 zetaBase), .val (.int .w64 24313#64),
          .val (.int .w64 55004#64), .val (.int .w64 8800#64), .val (.int .w64 (0#64 ||| prfPtr)),
          .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
          .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
          .val (.int .w64 r), .val (.int .w64 20159#64), .val (.int .w64 0#64),
          .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
          .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64) ],
        [{ base := base, len := 10544, dq := .full, chunk16 := some fStack,
           cache16 := (List.range 32).map fun i => (10032 + 16 * i, 0#128) }]) := rfl
  refine bufReaches_br_proj blk179_eq blk179_term hBases genKpSymMap_ok (genKpAllocaMap_ok hAb0 rfl) hStep hMatch ?_
  intro m' hM'
  obtain ⟨c0, mNil, rfl, hM0', hNil⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hM'
  have hmNil : mNil = [] := MlKemV5BufSim.symBufsMatch_nil_elim hNil
  subst hmNil
  have hRe : SymBuf.Matches
      { base := base, len := 10544, dq := .full,
        chunk16 := some (fun k => if 627 ≤ k ∧ k < 659 then 0#128 else fStack k) } c0 := by
    refine symBuf_rechunk16 (f := fStack) rfl hM0' fun k hk => ?_
    have hkLe : k < 659 := by dsimp at hk; omega
    by_cases hIn : 627 ≤ k
    · have hOff : k - 627 < 32 := by omega
      have hK : k = 627 + (k - 627) := by omega
      simp only [hIn, hkLe, and_self, ↓reduceIte]
      generalize k - 627 = j at hOff hK
      subst hK
      interval_cases j <;> rfl
    · simp only [hIn, false_and, ↓reduceIte]
      have hMiss : ∀ (l : List (Nat × BitVec 128)),
          (∀ p ∈ l, p.1 ≠ 16 * k) → lookupNat l (16 * k) = none := by
        intro l hl
        induction l with
        | nil => rfl
        | cons p tl ih =>
            rw [lookupNat_cons_ne (hl p List.mem_cons_self)]
            exact ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
      rw [hMiss _ (fun p hp => by
        simp only [List.mem_map, List.mem_range] at hp
        rcases hp with ⟨i, hi, rfl⟩; omega)]
  have hArgsEq :
      ([ .val (.int .w64 (r + 1#64)), .val (.int .w64 prfPtr), .val (.int .w64 ePtr16),
          .val (.int .w64 18426#64), .val (.int .w64 (base + 10032#64)), .val (.int .w64 1017#64),
          .val (.int .w64 732#64), .val (.int .w64 608#64), .val (.int .w64 (base + 30032#64)),
          .val (.int .w64 37463#64), .val (.int .w64 zetaBase), .val (.int .w64 24313#64),
          .val (.int .w64 55004#64), .val (.int .w64 8800#64), .val (.int .w64 (0#64 ||| prfPtr)),
          .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
          .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
          .val (.int .w64 r), .val (.int .w64 20159#64), .val (.int .w64 0#64),
          .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
          .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64) ].map (SymVal.eval b1)) =
      ((b180CbdSArgs (r + 1#64) prfPtr ePtr16 zetaBase r 0).map
        (SymVal.eval (bases4 base prfPtr (base + 10032#64) (base + 29960#64)))) := by
    have hX29 : base + 29960#64 + 72#64 = base + 30032#64 := by bv_solve
    simp only [b180CbdSArgs, List.map, SymVal.eval, bases4, BitVec.zero_or, hX29]
  rw [hArgsEq]
  exact hNext [c0] (MlKemV5BufSim.symBufsMatch_cons hRe MlKemV5BufSim.symBufsMatch_nil)

/-- `b200 → b201`: loads `0x5e0` (`cst3e0`) from read-only `stack[0..2256)` (`bs0` unchanged!) and enters Layer 2 loop. -/
private theorem b200_step_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base rNext prfPtr ePtr16 workPtr x29 ePtr zetaBase : BitVec 64}
    {dq0 : Dfrac} {bs0 : List (BitVec 8)}
    (hAb0 : ab 0 = base) (hE16 : ePtr + 16#64 = ePtr16)
    (hLen0 : bs0.length = 2256)
    (hCst : (bs0.drop 1504).take 16 = leBytes128 0x07060706030203020504050401000100#128)
    (hNext :
      BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 201
        ((b201PolySArgs rNext prfPtr ePtr16 workPtr x29 ePtr 0).map (SymVal.eval (bases2 ePtr zetaBase)))
        rs [.init base dq0 bs0] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 200
      ((b200PolySArgs rNext prfPtr ePtr16 workPtr x29 ePtr).map (SymVal.eval (bases2 ePtr zetaBase)))
      rs [.init base dq0 bs0] arm64BufRawSem := by
  let sb0 : SymBuf :=
    { base := base, len := 2256, dq := dq0, constBytes := some bs0,
      cache16 := [(1504, 0x07060706030203020504050401000100#128)] }
  let b2 := bases2 base zetaBase
  have hBases : ∀ i sb, ([sb0])[i]? = some sb → sb.base = b2 i := by
    intro i sb h; rcases i with _ | _ <;> simp at h; subst h; rfl
  have hM0 : SymBuf.Matches sb0 (.init base dq0 bs0) := by
    refine ⟨bs0, rfl, hLen0, by dsimp [sb0]; decide, (fun _ h => by cases h; rfl), ?_, (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
    intro off v hLk
    simp only [sb0, lookupNat] at hLk
    split at hLk
    · rename_i hEq
      have hO : off = 1504 := (Nat.beq_eq.mp hEq).symm
      cases hLk; subst hO
      exact ⟨by decide, by dsimp [sb0]; omega, hCst.trans (encodeLE_w128 _).symm⟩
    · cases hLk
  have hInEq :
      ((b200PolySArgs rNext prfPtr ePtr16 workPtr x29 ePtr).map (SymVal.eval (bases2 ePtr zetaBase))) =
      ((b200PolySArgs rNext prfPtr ePtr16 workPtr x29 ePtr).map (SymVal.eval b2)) := by
    simp [b200PolySArgs, b2, bases2, SymVal.eval]
  rw [hInEq]
  have hStep :
      (stepMlKemOpsFast genKpSymMap genKpAllocaMap blk200.ops
          (b200PolySArgs rNext prfPtr ePtr16 workPtr x29 ePtr).reverse [sb0]).map
        (fun (senv', sbufs') =>
          ([36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 2, 5, 20, 19, 18, 17, 16, 15, 14, 13, 0, 12, 11, 10, 9, 8, 7].map (symEnvGet senv'),
           sbufs')) =
      some ((b201PolySArgs rNext prfPtr ePtr16 workPtr x29 ePtr 0).set 26 (.val (.int .w64 (0#64 ||| ePtr16))),
        [sb0]) := rfl
  have hBlk200Term : blk200.term = .br 201 [36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 2, 5, 20, 19, 18, 17, 16, 15, 14, 13, 0, 12, 11, 10, 9, 8, 7] := rfl
  refine bufReaches_br_proj blk200_eq hBlk200Term hBases genKpSymMap_ok (genKpAllocaMap_ok hAb0 rfl)
    hStep (MlKemV5BufSim.symBufsMatch_cons hM0 MlKemV5BufSim.symBufsMatch_nil) ?_
  intro m' hM'
  obtain ⟨c0, mNil, rfl, hM0', hNil⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hM'
  have hmNil : mNil = [] := MlKemV5BufSim.symBufsMatch_nil_elim hNil
  subst hmNil
  rcases hM0' with ⟨bs', hC0, _, _, hConst, _, _, _⟩
  have hBsEq : bs' = bs0 := hConst bs0 rfl
  subst hBsEq; subst hC0
  have hOutEq :
      (((b201PolySArgs rNext prfPtr ePtr16 workPtr x29 ePtr 0).set 26 (.val (.int .w64 (0#64 ||| ePtr16)))).map
        (SymVal.eval b2)) =
      ((b201PolySArgs rNext prfPtr ePtr16 workPtr x29 ePtr 0).map (SymVal.eval (bases2 ePtr zetaBase))) := by
    simp only [b201PolySArgs, List.set, List.map, SymVal.eval, b2, bases2, BitVec.zero_or,
      Nat.mul_zero, Nat.add_zero]
    rw [hE16]
  rw [hOutEq]
  exact hNext

/-! ## 5. Tier-1 `BufReaches` for Forward NTT Stages 1–5 (`b186..b198 → b199`) -/

private abbrev Vec32 := Decaps768InvNttPure.Vec32
private abbrev hwMontMulTwisted8h := Decaps768InvNttPure.hwMontMulTwisted8h
private abbrev hwFwdStage1 := Decaps768ReencNoiseNttPure.hwFwdStage1
private abbrev hwFwdStage2 := Decaps768ReencNoiseNttPure.hwFwdStage2
private abbrev hwFwdStage3 := Decaps768ReencNoiseNttPure.hwFwdStage3
private abbrev hwFwdStage4 := Decaps768ReencNoiseNttPure.hwFwdStage4
private abbrev hwFwdStage5 := Decaps768ReencNoiseNttPure.hwFwdStage5

private def b186ValSArgs (rNext prfPtr ePtr16 workPtr x29 zetaBase r : BitVec 64) : List SymVal :=
  [ .val (.int .w64 rNext), .val (.int .w64 prfPtr), .val (.int .w64 ePtr16),
    .val (.int .w64 18426#64), .val (.int .w64 workPtr), .val (.int .w64 1017#64),
    .val (.int .w64 732#64), .val (.int .w64 608#64), .val (.int .w64 x29),
    .val (.int .w64 37463#64), .val (.int .w64 zetaBase), .val (.int .w64 24313#64),
    .val (.int .w64 55004#64), .val (.int .w64 8800#64),
    .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
    .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
    .val (.int .w64 r), .val (.int .w64 20159#64),
    .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
    .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64) ]

private def b188SArgs (rNext prfPtr ePtr16 workPtr x29 zetaBase r : BitVec 64) (s1 : Vec32) : List SymVal :=
  let s2 := hwFwdStage2 s1
  [ .val (.int .w64 rNext), .val (.int .w64 prfPtr), .val (.int .w64 ePtr16),
    .val (.int .w64 18426#64), .val (.int .w64 workPtr), .val (.int .w64 1017#64),
    .val (.int .w64 732#64), .val (.int .w64 608#64), .val (.int .w64 x29),
    .val (.v128 (simdSshr8h (simdSqdmulh8h s1.v11 (dup8x16 65177#16)) 1)),
    .val (.int .w64 37463#64), .val (.int .w64 zetaBase), .val (.int .w64 24313#64),
    .val (.int .w64 55004#64), .val (.int .w64 8800#64),
    .val (.v128 (simdSqdmulh8h s1.v13 (dup8x16 65177#16))),
    .val (.v128 (simdSqdmulh8h s1.v12 (dup8x16 65177#16))),
    .val (.v128 s1.v27), .val (.v128 s1.v31), .val (.v128 s1.v30),
    .val (.v128 s1.v28), .val (.v128 s1.v4), .val (.v128 s2.v0),
    .val (.v128 s1.v24), .val (.v128 s1.v5), .val (.v128 (dup8x16 3329#16)),
    .val (.v128 s1.v25), .val (.v128 (hwMontMulTwisted8h s1.v9 2)),
    .val (.v128 s1.v26), .val (.v128 s1.v1), .val (.v128 (dup8x16 65177#16)),
    .val (.v128 s1.v2), .val (.v128 s2.v8), .val (.v128 s1.v3), .val (.v128 s1.v29),
    .val (.int .w64 787#64), .val (.v128 (dup8x16 14745#16)),
    .val (.v128 (simdSshr8h (simdSqdmulh8h s1.v10 (dup8x16 65177#16)) 1)),
    .val (.v128 s1.v15),
    .val (.v128 (simdSshr8h (simdSqdmulh8h (simdMul8h s1.v11 (dup8x16 14745#16)) (dup8x16 3329#16)) 1)),
    .val (.v128 (simdMul8h s1.v13 (dup8x16 14745#16))),
    .val (.v128 (simdMul8h s1.v12 (dup8x16 14745#16))),
    .val (.v128 (simdSshr8h (simdSqdmulh8h (simdMul8h s1.v10 (dup8x16 14745#16)) (dup8x16 3329#16)) 1)),
    .val (.v128 s1.v14),
    .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
    .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
    .val (.int .w64 r), .val (.int .w64 20159#64), .val (.int .w64 0#64),
    .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
    .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64) ]

private def b191SArgs (rNext prfPtr ePtr16 workPtr x29 zetaBase r : BitVec 64) (s2 : Vec32) : List SymVal :=
  let s3 := hwFwdStage3 s2
  [ .val (.int .w64 rNext), .val (.int .w64 prfPtr), .val (.int .w64 ePtr16),
    .val (.int .w64 18426#64), .val (.int .w64 workPtr), .val (.int .w64 1017#64),
    .val (.int .w64 732#64), .val (.int .w64 608#64), .val (.int .w64 x29),
    .val (.v128 (simdMul8h s2.v21 (dup8x16 28191#16))),
    .val (.int .w64 37463#64), .val (.int .w64 zetaBase), .val (.int .w64 24313#64),
    .val (.int .w64 55004#64), .val (.int .w64 8800#64),
    .val (.v128 (dup8x16 287#16)), .val (.v128 s2.v17), .val (.v128 s3.v4),
    .val (.v128 s2.v29), .val (.v128 s2.v19), .val (.v128 s3.v5),
    .val (.v128 s2.v16), .val (.v128 s2.v28), .val (.v128 (dup8x16 3329#16)),
    .val (.v128 s3.v0), .val (.v128 s3.v2), .val (.v128 s2.v23),
    .val (.v128 s3.v6), .val (.v128 s3.v7), .val (.v128 (dup8x16 28191#16)),
    .val (.v128 s3.v3), .val (.v128 s2.v21),
    .val (.v128 (simdSqdmulh8h (simdMul8h s2.v14 (dup8x16 53134#16)) (dup8x16 3329#16))),
    .val (.v128 (simdSshr8h (simdSqdmulh8h (simdMul8h s2.v13 (dup8x16 53134#16)) (dup8x16 3329#16)) 1)),
    .val (.v128 (simdSqdmulh8h s2.v20 (dup8x16 287#16))),
    .val (.v128 s3.v1), .val (.int .w64 44629#64),
    .val (.v128 (simdSqdmulh8h (simdMul8h s2.v15 (dup8x16 53134#16)) (dup8x16 3329#16))),
    .val (.v128 (hwMontMulTwisted8h s2.v12 5)),
    .val (.v128 (simdMul8h s2.v20 (dup8x16 28191#16))),
    .val (.v128 s2.v8),
    .val (.v128 (simdSqdmulh8h s2.v14 (dup8x16 1422#16))),
    .val (.v128 (simdSshr8h (simdSqdmulh8h s2.v13 (dup8x16 1422#16)) 1)),
    .val (.v128 (simdSqdmulh8h s2.v15 (dup8x16 1422#16))),
    .val (.v128 s2.v22),
    .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
    .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
    .val (.int .w64 r), .val (.int .w64 20159#64), .val (.int .w64 0#64),
    .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
    .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64) ]

private def b192SArgs (rNext prfPtr ePtr16 workPtr x29 zetaBase : BitVec 64)
    (ePtrSym : SymVal) (s2 s3 : Vec32) : List SymVal :=
  [ .val (.int .w64 rNext), .val (.int .w64 prfPtr), .val (.int .w64 ePtr16),
    .val (.int .w64 18426#64), .val (.int .w64 workPtr), .val (.int .w64 1017#64),
    .val (.int .w64 732#64), .val (.int .w64 608#64), .val (.int .w64 x29),
    .val (.int .w64 37463#64), .val (.int .w64 zetaBase), .val (.int .w64 24313#64),
    .val (.int .w64 55004#64), .val (.int .w64 8800#64),
    .val (.v128 s3.v11), .val (.v128 s3.v14), .val (.v128 s3.v4),
    .val (.v128 s2.v29), .val (.v128 s2.v19), .val (.v128 s3.v5),
    .val (.v128 s3.v17), .val (.v128 s2.v28), .val (.v128 (dup8x16 3329#16)),
    .val (.v128 s3.v0), .val (.v128 (simdSqdmulh8h s3.v2 (dup8x16 65365#16))),
    .val (.v128 s3.v6), .val (.v128 s3.v7),
    .val (.v128 (simdSqdmulh8h s3.v3 (dup8x16 65365#16))),
    .val (.v128 (simdSqdmulh8h (simdMul8h s3.v3 (dup8x16 44629#16)) (dup8x16 3329#16))),
    .val (.v128 s3.v9), .val (.v128 s3.v8), .val (.v128 s3.v10), .val (.v128 s3.v1),
    .val (.int .w64 48842#64), .val (.v128 s2.v18),
    .val (.v128 (simdSqdmulh8h (simdMul8h s3.v2 (dup8x16 44629#16)) (dup8x16 3329#16))),
    .val (.v128 (hwMontMulTwisted8h s2.v23 6)), .val (.v128 (hwMontMulTwisted8h s2.v22 6)),
    .val (.v128 s2.v31), .val (.v128 s3.v15), .val (.v128 (dup8x16 27758#16)),
    .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
    .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
    ePtrSym, .val (.int .w64 20159#64), .val (.int .w64 0#64),
    .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
    .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64) ]

private def b194SArgs (rNext prfPtr ePtr16 workPtr x29 zetaBase : BitVec 64)
    (s2 s3 : Vec32) : List SymVal :=
  [ .val (.int .w64 rNext), .val (.int .w64 prfPtr), .val (.int .w64 ePtr16),
    .val (.int .w64 18426#64), .val (.int .w64 workPtr), .val (.int .w64 1017#64),
    .val (.int .w64 732#64), .val (.int .w64 608#64), .val (.int .w64 x29),
    .val (.v128 (simdSshr8h (simdSqdmulh8h s3.v18 (dup8x16 962#16)) 1)),
    .val (.int .w64 37463#64), .val (.int .w64 zetaBase), .val (.int .w64 24313#64),
    .val (.int .w64 55004#64), .val (.int .w64 8800#64),
    .val (.v128 (hwMontMulTwisted8h s2.v31 7)), .val (.v128 (dup8x16 64334#16)),
    .val (.v128 s2.v27), .val (.v128 s3.v17), .val (.v128 (dup8x16 3329#16)),
    .val (.v128 (simdMul8h s3.v22 (dup8x16 1358#16))), .val (.v128 s3.v22),
    .val (.v128 (simdMul8h s3.v23 (dup8x16 1358#16))),
    .val (.v128 (hwMontMulTwisted8h s2.v29 7)), .val (.v128 (hwMontMulTwisted8h s2.v28 7)),
    .val (.v128 s3.v12),
    .val (.v128 (simdSshr8h (simdSqdmulh8h (simdMul8h s3.v18 (dup8x16 10690#16)) (dup8x16 3329#16)) 1)),
    .val (.int .w64 54334#64), .val (.v128 s3.v26), .val (.v128 s3.v30),
    .val (.v128 (hwMontMulTwisted8h s3.v19 12)),
    .val (.v128 (hwMontMulTwisted8h s3.v14 11)), .val (.v128 (hwMontMulTwisted8h s3.v15 11)),
    .val (.v128 s3.v13), .val (.v128 s3.v23),
    .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
    .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
    .ptr 1 0, .val (.int .w64 20159#64), .val (.int .w64 0#64),
    .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
    .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64) ]

private def b196SArgs (rNext prfPtr ePtr16 workPtr x29 zetaBase : BitVec 64)
    (s4 : Vec32) : List SymVal :=
  let s5 := hwFwdStage5 s4
  [ .val (.int .w64 rNext), .val (.int .w64 prfPtr), .val (.int .w64 ePtr16),
    .val (.int .w64 18426#64), .val (.int .w64 workPtr), .val (.int .w64 1017#64),
    .val (.int .w64 732#64), .val (.int .w64 608#64), .val (.int .w64 x29),
    .val (.v128 s5.v1), .val (.int .w64 37463#64), .val (.int .w64 zetaBase),
    .val (.int .w64 24313#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64),
    .val (.v128 s4.v7), .val (.v128 (dup8x16 3329#16)),
    .val (.v128 (simdSshr8h (simdSqdmulh8h s4.v5 (dup8x16 264#16)) 1)),
    .val (.v128 s4.v6), .val (.v128 s5.v0), .val (.v128 (dup8x16 383#16)),
    .val (.v128 s4.v4), .val (.v128 (dup8x16 65331#16)), .val (.int .w64 64707#64),
    .val (.v128 (simdSshr8h (simdSqdmulh8h (simdMul8h s4.v5 (dup8x16 39176#16)) (dup8x16 3329#16)) 1)),
    .val (.v128 (dup8x16 5571#16)), .val (.v128 (simdMul8h s4.v7 (dup8x16 36479#16))),
    .val (.v128 s4.v2),
    .val (.v128 (simdSshr8h (simdSqdmulh8h s4.v3 (dup8x16 64211#16)) 1)),
    .val (.v128 s4.v17),
    .val (.v128 (simdSshr8h (simdSqdmulh8h (simdMul8h s4.v3 (dup8x16 17363#16)) (dup8x16 3329#16)) 1)),
    .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
    .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
    .ptr 1 0, .val (.int .w64 20159#64), .val (.int .w64 0#64),
    .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
    .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64) ]

private def c1ScratchCache (s1 : Vec32) : List (Nat × BitVec 128) :=
  [ (1664, s1.v7), (1776, s1.v21), (1792, s1.v23), (1872, s1.v6), (1760, s1.v22),
    (1728, s1.v20), (1856, s1.v17), (1696, s1.v19), (1888, s1.v16), (1824, s1.v18) ]

private def c2ScratchCache (d1776 d1792 d1760 : BitVec 128) (s2 : Vec32) : List (Nat × BitVec 128) :=
  [ (1696, s2.v31), (1728, s2.v30), (1824, s2.v27), (1664, s2.v18), (1856, s2.v26),
    (1888, s2.v25), (1872, s2.v24), (1744, s2.v11), (1648, s2.v2), (1712, s2.v9),
    (1808, s2.v10), (1680, s2.v8), (1776, d1776), (1792, d1792), (1760, d1760) ]

private def c3CacheOut (rNat : Nat) (s2 s3 : Vec32) : List (Nat × BitVec 128) :=
  [ (1792, s3.v21), (17424 + 512 * rNat + 272, s3.v17), (17424 + 512 * rNat + 256, s3.v16),
    (1808, s3.v20), (1760, s3.v13), (1776, s3.v12),
    (1696, s2.v31), (1728, s2.v30), (1824, s2.v27), (1664, s2.v18), (1856, s2.v26),
    (1888, s2.v25), (1872, s2.v24), (1744, s2.v11), (1648, s2.v2), (1712, s2.v9),
    (1680, s2.v8) ]

private def c4Buf0Cache (s2 s3 : Vec32) (cst3d0 : BitVec 128) : List (Nat × BitVec 128) :=
  [ (1520, cst3d0), (1728, s2.v30), (1760, s3.v13), (1776, s3.v12), (1792, s3.v21),
    (1808, s3.v20), (1824, s2.v27), (1856, s2.v26), (1872, s2.v24), (1888, s2.v25) ]

private def c4EptrCache (s3 s4 : Vec32) : List (Nat × BitVec 128) :=
  [ (176, s4.v11), (160, s4.v10), (144, s4.v9), (128, s4.v8), (112, s4.v7), (96, s4.v6),
    (80, s4.v5), (64, s4.v4), (48, s4.v3), (32, s4.v2), (16, s4.v1), (0, s4.v0),
    (256, s3.v16), (272, s3.v17) ]

private def c5EptrCache (s4 : Vec32) : List (Nat × BitVec 128) :=
  [ (496, s4.v31), (480, s4.v30), (464, s4.v29), (448, s4.v28), (432, s4.v27), (416, s4.v26),
    (400, s4.v25), (384, s4.v24), (368, s4.v23), (352, s4.v22), (336, s4.v21), (320, s4.v20),
    (304, s4.v19), (288, s4.v18), (256, s4.v16), (240, s4.v15), (224, s4.v14), (272, s4.v17),
    (208, s4.v13), (192, s4.v12),
    (176, s4.v11), (160, s4.v10), (144, s4.v9), (128, s4.v8), (112, s4.v7), (96, s4.v6),
    (80, s4.v5), (64, s4.v4), (48, s4.v3), (32, s4.v2), (16, s4.v1), (0, s4.v0) ]

private def c6EptrCache (s5 : Vec32) : List (Nat × BitVec 128) :=
  [ (496, s5.v31), (480, s5.v30), (464, s5.v29), (448, s5.v28), (432, s5.v27), (416, s5.v26),
    (400, s5.v25), (384, s5.v24), (368, s5.v23), (352, s5.v22), (336, s5.v21), (320, s5.v20),
    (304, s5.v19), (288, s5.v18), (272, s5.v17), (256, s5.v16), (240, s5.v15), (224, s5.v14),
    (208, s5.v13), (192, s5.v12), (176, s5.v11), (160, s5.v10), (144, s5.v9), (128, s5.v8),
    (112, s5.v7), (96, s5.v6), (80, s5.v5), (64, s5.v4), (48, s5.v3), (32, s5.v2),
    (16, s5.v1), (0, s5.v0) ]

private def s3MixC4 (s2 s3 : Vec32) : Vec32 :=
  let m := hwFwdStage3 s2
  { s3 with v18 := m.v18, v19 := m.v19, v22 := m.v22, v23 := m.v23, v26 := m.v26, v30 := m.v30 }

private def s3MixC5 (s2 s3 : Vec32) : Vec32 :=
  let m := hwFwdStage3 s2
  { s3 with v24 := m.v24, v25 := m.v25, v27 := m.v27, v28 := m.v28, v29 := m.v29, v31 := m.v31 }

private theorem ntt_c1_run (base rNext prfPtr ePtr16 workPtr x29 zetaBase r : BitVec 64)
    (fStack : Nat → BitVec 128) :
    runBrChain mlkemV5GenKp_l1 genKpSymMap genKpAllocaMap 2 186
      (b186ValSArgs rNext prfPtr ePtr16 workPtr x29 zetaBase r)
      [{ base := base, len := 18960, dq := .full, chunk16 := some fStack }] =
    let s1 := hwFwdStage1 (Decaps768InvNttPure.Vec32.ofFn fun i => fStack (627 + i.1))
    some (188, b188SArgs rNext prfPtr ePtr16 workPtr x29 zetaBase r s1,
      [{ base := base, len := 18960, dq := .full, chunk16 := some fStack,
         cache16 := c1ScratchCache s1 }]) := by rfl

private theorem ntt_c2_run (base rNext prfPtr ePtr16 workPtr x29 zetaBase r : BitVec 64)
    (fStack : Nat → BitVec 128) (s1 : Vec32) :
    runBrChain mlkemV5GenKp_l1 genKpSymMap genKpAllocaMap 3 188
      (b188SArgs rNext prfPtr ePtr16 workPtr x29 zetaBase r s1)
      [{ base := base, len := 18960, dq := .full, chunk16 := some fStack,
         cache16 := c1ScratchCache s1 }] =
    let s2 := hwFwdStage2 s1
    some (191, b191SArgs rNext prfPtr ePtr16 workPtr x29 zetaBase r s2,
      [{ base := base, len := 18960, dq := .full, chunk16 := some fStack,
         cache16 := c2ScratchCache s1.v21 s1.v23 s1.v22 s2 }]) := by rfl

private theorem ntt_c3_run (base rNext prfPtr ePtr16 workPtr x29 zetaBase : BitVec 64)
    (rNat : Nat) (hr : rNat = 0 ∨ rNat = 1 ∨ rNat = 2)
    (fStack : Nat → BitVec 128) (d1776 d1792 d1760 : BitVec 128) (s2 : Vec32) :
    runBrChain mlkemV5GenKp_l1 genKpSymMap genKpAllocaMap 1 191
      (b191SArgs rNext prfPtr ePtr16 workPtr x29 zetaBase (BitVec.ofNat 64 rNat) s2)
      [{ base := base, len := 18960, dq := .full, chunk16 := some fStack,
         cache16 := c2ScratchCache d1776 d1792 d1760 s2 }] =
    let s3 := hwFwdStage3 s2
    some (192, b192SArgs rNext prfPtr ePtr16 workPtr x29 zetaBase (.ptr 0 (17424 + 512 * rNat)) s2 s3,
      [{ base := base, len := 18960, dq := .full, chunk16 := some fStack,
         cache16 := c3CacheOut rNat s2 s3 }]) := by
  rcases hr with rfl | rfl | rfl <;> rfl

private theorem ntt_c4_run (base ePtr rNext prfPtr ePtr16 workPtr x29 zetaBase : BitVec 64)
    (dq0 : Dfrac) (bs0 : List (BitVec 8)) (fE : Nat → BitVec 128) (s2 s3 : Vec32) (cst3d0 : BitVec 128) :
    runBrChain mlkemV5GenKp_l1 genKpSymMap genKpAllocaMap 2 192
      (b192SArgs rNext prfPtr ePtr16 workPtr x29 zetaBase (.ptr 1 0) s2 s3)
      [ { base := base, len := 2256, dq := dq0, constBytes := some bs0, cache16 := c4Buf0Cache s2 s3 cst3d0 },
        { base := ePtr, len := 512, dq := .full, chunk16 := some fE,
          cache16 := [(256, s3.v16), (272, s3.v17)] } ] =
    some (194, b194SArgs rNext prfPtr ePtr16 workPtr x29 zetaBase s2 (s3MixC4 s2 s3),
      [ { base := base, len := 2256, dq := dq0, constBytes := some bs0, cache16 := c4Buf0Cache s2 s3 cst3d0 },
        { base := ePtr, len := 512, dq := .full, chunk16 := some fE,
          cache16 := c4EptrCache s3 (hwFwdStage4 s3) } ]) := by rfl

private theorem ntt_c5_run (base ePtr rNext prfPtr ePtr16 workPtr x29 zetaBase : BitVec 64)
    (dq0 : Dfrac) (bs0 : List (BitVec 8)) (fE : Nat → BitVec 128) (s2 s3 : Vec32) (cst3d0 : BitVec 128) :
    runBrChain mlkemV5GenKp_l1 genKpSymMap genKpAllocaMap 2 194
      (b194SArgs rNext prfPtr ePtr16 workPtr x29 zetaBase s2 s3)
      [ { base := base, len := 2256, dq := dq0, constBytes := some bs0, cache16 := c4Buf0Cache s2 s3 cst3d0 },
        { base := ePtr, len := 512, dq := .full, chunk16 := some fE,
          cache16 := c4EptrCache s3 (hwFwdStage4 s3) } ] =
    let s4 := hwFwdStage4 (s3MixC5 s2 s3)
    some (196, b196SArgs rNext prfPtr ePtr16 workPtr x29 zetaBase s4,
      [ { base := base, len := 2256, dq := dq0, constBytes := some bs0, cache16 := c4Buf0Cache s2 s3 cst3d0 },
        { base := ePtr, len := 512, dq := .full, chunk16 := some fE,
          cache16 := c5EptrCache s4 } ]) := by rfl

private theorem ntt_c6_run (base ePtr rNext prfPtr ePtr16 workPtr x29 zetaBase : BitVec 64)
    (dq0 : Dfrac) (bs0 : List (BitVec 8)) (fE : Nat → BitVec 128) (s4 : Vec32) (cst3d0 : BitVec 128) :
    runBrChain mlkemV5GenKp_l1 genKpSymMap genKpAllocaMap 3 196
      (b196SArgs rNext prfPtr ePtr16 workPtr x29 zetaBase s4)
      [ { base := base, len := 2256, dq := dq0, constBytes := some bs0, cache16 := [(1520, cst3d0)] },
        sbPoly512 ePtr (fun k => if h : k < 32 then s4.get ⟨k, h⟩ else fE k) ] =
    let s5 := hwFwdStage5 s4
    some (199,
      [ .val (.int .w64 rNext), .val (.int .w64 prfPtr), .val (.int .w64 ePtr16),
        .val (.int .w64 18426#64), .val (.int .w64 workPtr), .val (.int .w64 1017#64),
        .val (.int .w64 732#64), .val (.int .w64 608#64), .val (.int .w64 x29),
        .val (.int .w64 37463#64), .val (.int .w64 zetaBase), .val (.int .w64 24313#64),
        .val (.int .w64 55004#64), .val (.int .w64 8800#64), .val (.v128 (dup8x16 3329#16)),
        .val (.int .w64 (0#64 ||| ePtr16)), .val (.v128 cst3d0),
        .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
        .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
        .ptr 1 0, .val (.int .w64 20159#64), .val (.int .w64 0#64),
        .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
        .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64) ],
      [ { base := base, len := 2256, dq := dq0, constBytes := some bs0, cache16 := [(1520, cst3d0)] },
        { sbPoly512 ePtr (fun k => if h : k < 32 then s4.get ⟨k, h⟩ else fE k) with
          cache16 := c6EptrCache s5 } ]) := by rfl

private theorem lookupNat_mem {α : Type} {l : List (Nat × α)} {k : Nat} {v : α}
    (h : lookupNat l k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => cases h
  | cons p tl ih =>
      simp only [lookupNat] at h
      split at h
      · rename_i hEq
        have hk : p.1 = k := Nat.beq_eq.mp hEq
        cases h; cases p; dsimp at hk; subst hk; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

private theorem s3MixC4_self (s2 : Vec32) : s3MixC4 s2 (hwFwdStage3 s2) = hwFwdStage3 s2 := rfl
private theorem s3MixC5_self (s2 : Vec32) : s3MixC5 s2 (hwFwdStage3 s2) = hwFwdStage3 s2 := rfl

/-- Tier-1 `BufReaches` for Forward NTT Stages 1–3a (`b186..b191 → b192`):
    reads `s0` from `[10032..10544)`, writes scratch `[1648..1904)` and 2 `ePtr` slots (`+256, +272`),
    preserving every chunk outside `[1648..1904)` and `[17424 + 512*rNat .. +512)`! -/
private theorem ntt_b186_to_b192_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base rNext prfPtr ePtr16 workPtr x29 zetaBase : BitVec 64}
    {rNat : Nat} (hr : rNat = 0 ∨ rNat = 1 ∨ rNat = 2)
    {fStack : Nat → BitVec 128} {m : BufMem}
    (hAb0 : ab 0 = base)
    (hMatch : SymBufsMatch [{ base := base, len := 18960, dq := .full, chunk16 := some fStack }] m)
    (hNext :
      let s0 := Decaps768InvNttPure.Vec32.ofFn fun i => fStack (627 + i.1)
      let s1 := hwFwdStage1 s0
      let s2 := hwFwdStage2 s1
      let s3 := hwFwdStage3 s2
      ∀ (fStack' : Nat → BitVec 128) m',
        (∀ k, k < 103 ∨ (119 ≤ k ∧ k < 1089) ∨
              (1089 ≤ k ∧ k < 1185 ∧ ¬ (1089 + 32 * rNat ≤ k ∧ k < 1089 + 32 * rNat + 32)) →
          fStack' k = fStack k) →
        (fStack' 108 = s2.v30 ∧ fStack' 110 = s3.v13 ∧ fStack' 111 = s3.v12 ∧
         fStack' 112 = s3.v21 ∧ fStack' 113 = s3.v20 ∧ fStack' 114 = s2.v27 ∧
         fStack' 116 = s2.v26 ∧ fStack' 117 = s2.v24 ∧ fStack' 118 = s2.v25) →
        (fStack' (1089 + 32 * rNat + 16) = s3.v16 ∧ fStack' (1089 + 32 * rNat + 17) = s3.v17) →
        SymBufsMatch [{ base := base, len := 18960, dq := .full, chunk16 := some fStack' }] m' →
        BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 192
          ((b192SArgs rNext prfPtr ePtr16 workPtr x29 zetaBase (.ptr 1 0) s2 s3).map
            (SymVal.eval (bases2 base (base + BitVec.ofNat 64 (17424 + 512 * rNat)))))
          rs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 186
      ((b186ValSArgs rNext prfPtr ePtr16 workPtr x29 zetaBase (BitVec.ofNat 64 rNat)).map
        (SymVal.eval (bases2 base 0#64)))
      rs m arm64BufRawSem := by
  let b1 := bases2 base 0#64
  have hB1 : ∀ i sb, ([({ base := base, len := 18960, dq := .full, chunk16 := some fStack } : SymBuf)])[i]? = some sb → sb.base = b1 i := by
    intro i sb h; rcases i with _ | _ <;> simp at h; subst h; rfl
  have hAl : ∀ slot sv, genKpAllocaMap slot = some sv → sv.eval b1 = .int .w64 (ab slot) :=
    genKpAllocaMap_ok hAb0 rfl
  let s0 := Decaps768InvNttPure.Vec32.ofFn fun i => fStack (627 + i.1)
  let s1 := hwFwdStage1 s0
  let s2 := hwFwdStage2 s1
  let s3 := hwFwdStage3 s2
  have hC1 := ntt_c1_run base rNext prfPtr ePtr16 workPtr x29 zetaBase (BitVec.ofNat 64 rNat) fStack
  refine bufReaches_runBrChain 2 hB1 genKpSymMap_ok hAl hC1 hMatch ?_
  intro m188 hM188
  have hB188 := runBrChain_preserves_bases 2 hC1 hB1
  have hC2 := ntt_c2_run base rNext prfPtr ePtr16 workPtr x29 zetaBase (BitVec.ofNat 64 rNat) fStack s1
  refine bufReaches_runBrChain 3 hB188 genKpSymMap_ok hAl hC2 hM188 ?_
  intro m191 hM191
  have hB191 := runBrChain_preserves_bases 3 hC2 hB188
  have hC3 := ntt_c3_run base rNext prfPtr ePtr16 workPtr x29 zetaBase rNat hr fStack s1.v21 s1.v23 s1.v22 s2
  refine bufReaches_runBrChain 1 hB191 genKpSymMap_ok hAl hC3 hM191 ?_
  intro m192 hM192
  obtain ⟨c0, mNil, rfl, hM0, hNil⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hM192
  have hmNil : mNil = [] := MlKemV5BufSim.symBufsMatch_nil_elim hNil
  subst hmNil
  let fStack' : Nat → BitVec 128 := fun k =>
    match lookupNat (c3CacheOut rNat s2 s3) (16 * k) with
    | some v => v
    | none => fStack k
  have hRe : SymBuf.Matches { base := base, len := 18960, dq := .full, chunk16 := some fStack' } c0 :=
    symBuf_rechunk16 (f := fStack) rfl hM0 fun _ _ => rfl
  have hPres : ∀ k, k < 103 ∨ (119 ≤ k ∧ k < 1089) ∨
        (1089 ≤ k ∧ k < 1185 ∧ ¬ (1089 + 32 * rNat ≤ k ∧ k < 1089 + 32 * rNat + 32)) →
      fStack' k = fStack k := by
    intro k hk
    have hMiss : lookupNat (c3CacheOut rNat s2 s3) (16 * k) = none := by
      unfold c3CacheOut
      repeat rw [lookupNat_cons_ne (by omega)]
      rfl
    simp only [fStack', hMiss]
  have hScr : fStack' 108 = s2.v30 ∧ fStack' 110 = s3.v13 ∧ fStack' 111 = s3.v12 ∧
      fStack' 112 = s3.v21 ∧ fStack' 113 = s3.v20 ∧ fStack' 114 = s2.v27 ∧
      fStack' 116 = s2.v26 ∧ fStack' 117 = s2.v24 ∧ fStack' 118 = s2.v25 := by
    rcases hr with rfl | rfl | rfl <;> refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hE2 : fStack' (1089 + 32 * rNat + 16) = s3.v16 ∧ fStack' (1089 + 32 * rNat + 17) = s3.v17 := by
    rcases hr with rfl | rfl | rfl <;> refine ⟨rfl, rfl⟩
  have hArgsEq :
      ((b192SArgs rNext prfPtr ePtr16 workPtr x29 zetaBase (.ptr 0 (17424 + 512 * rNat)) s2 s3).map (SymVal.eval b1)) =
      ((b192SArgs rNext prfPtr ePtr16 workPtr x29 zetaBase (.ptr 1 0) s2 s3).map
        (SymVal.eval (bases2 base (base + BitVec.ofNat 64 (17424 + 512 * rNat))))) := by
    simp [b192SArgs, b1, bases2, SymVal.eval]
  rw [hArgsEq]
  exact hNext fStack' [c0] hPres hScr hE2
    (MlKemV5BufSim.symBufsMatch_cons hRe MlKemV5BufSim.symBufsMatch_nil)

/-- Tier-1 `BufReaches` for Forward NTT Stages 3b–5 (`b192..b198 → b199`), 100% independent of `r`!
    Leaves `buf0` (`bs0`) completely unchanged and writes `hwFwdStage5 (hwFwdStage4 s3)` into `ePtr[0..512)`. -/
private theorem ntt_b192_to_b199_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base ePtr rNext prfPtr ePtr16 workPtr x29 zetaBase : BitVec 64}
    {dq0 : Dfrac} {bs0 : List (BitVec 8)} {fE : Nat → BitVec 128}
    {s2 : Vec32} {m : BufMem}
    (hAb0 : ab 0 = base) (hE16 : ePtr + 16#64 = ePtr16)
    (hLen0 : bs0.length = 2256)
    (hBuf0 :
      let s3 := hwFwdStage3 s2
      (bs0.drop 1520).take 16 = leBytes128 0x03020302030203020100010001000100#128 ∧
      (bs0.drop 1728).take 16 = leBytes128 s2.v30 ∧ (bs0.drop 1760).take 16 = leBytes128 s3.v13 ∧
      (bs0.drop 1776).take 16 = leBytes128 s3.v12 ∧ (bs0.drop 1792).take 16 = leBytes128 s3.v21 ∧
      (bs0.drop 1808).take 16 = leBytes128 s3.v20 ∧ (bs0.drop 1824).take 16 = leBytes128 s2.v27 ∧
      (bs0.drop 1856).take 16 = leBytes128 s2.v26 ∧ (bs0.drop 1872).take 16 = leBytes128 s2.v24 ∧
      (bs0.drop 1888).take 16 = leBytes128 s2.v25)
    (hE2 : fE 16 = (hwFwdStage3 s2).v16 ∧ fE 17 = (hwFwdStage3 s2).v17)
    (hMatch : SymBufsMatch [{ base := base, len := 2256, dq := dq0, constBytes := some bs0 }, sbPoly512 ePtr fE] m)
    (hNext :
      let s5 := hwFwdStage5 (hwFwdStage4 (hwFwdStage3 s2))
      ∀ cE, SymBuf.Matches (sbPoly512 ePtr fun k => if h : k < 32 then s5.get ⟨k, h⟩ else fE k) cE →
      BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 199
        ((b199PolySArgs rNext prfPtr ePtr16 workPtr x29 ePtr 0).map (SymVal.eval (bases2 ePtr zetaBase)))
        rs [.init base dq0 bs0, cE] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 192
      ((b192SArgs rNext prfPtr ePtr16 workPtr x29 zetaBase (.ptr 1 0) s2 (hwFwdStage3 s2)).map
        (SymVal.eval (bases2 base ePtr)))
      rs m arm64BufRawSem := by
  let cst3d0 : BitVec 128 := 0x03020302030203020100010001000100#128
  let s3 := hwFwdStage3 s2
  let s4 := hwFwdStage4 s3
  let s5 := hwFwdStage5 s4
  let b2 := bases2 base ePtr
  let sb0 : SymBuf :=
    { base := base, len := 2256, dq := dq0, constBytes := some bs0,
      cache16 := c4Buf0Cache s2 s3 cst3d0 }
  let sb1 : SymBuf :=
    { base := ePtr, len := 512, dq := .full, chunk16 := some fE,
      cache16 := [(256, s3.v16), (272, s3.v17)] }
  have hB2 : ∀ i sb, ([sb0, sb1])[i]? = some sb → sb.base = b2 i := by
    intro i sb h; rcases i with _ | _ | _ <;> simp at h <;> subst h <;> rfl
  have hAl : ∀ slot sv, genKpAllocaMap slot = some sv → sv.eval b2 = .int .w64 (ab slot) :=
    genKpAllocaMap_ok hAb0 rfl
  obtain ⟨c0, mT1, rfl, hM0Init, hMT1⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hMatch
  obtain ⟨c1, mNil, rfl, hM1Init, hNil⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hMT1
  have hmNil : mNil = [] := MlKemV5BufSim.symBufsMatch_nil_elim hNil
  subst hmNil
  have hc0Eq : c0 = .init base dq0 bs0 := by
    rcases hM0Init with ⟨bs', hC, _, _, hConst, _, _, _⟩
    have := hConst bs0 rfl; subst this; exact hC
  subst hc0Eq
  have hM0 : sb0.Matches (.init base dq0 bs0) := by
    obtain ⟨hC0, hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9⟩ := hBuf0
    refine ⟨bs0, rfl, hLen0, by dsimp [sb0]; decide, (fun _ h => by cases h; rfl), ?_, (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
    intro off v hLk
    have hMem := lookupNat_mem hLk
    simp only [sb0, c4Buf0Cache, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
    rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by decide, by dsimp [sb0]; omega, hC0.trans (encodeLE_w128 _).symm⟩
    · exact ⟨by decide, by dsimp [sb0]; omega, hC1.trans (encodeLE_w128 _).symm⟩
    · exact ⟨by decide, by dsimp [sb0]; omega, hC2.trans (encodeLE_w128 _).symm⟩
    · exact ⟨by decide, by dsimp [sb0]; omega, hC3.trans (encodeLE_w128 _).symm⟩
    · exact ⟨by decide, by dsimp [sb0]; omega, hC4.trans (encodeLE_w128 _).symm⟩
    · exact ⟨by decide, by dsimp [sb0]; omega, hC5.trans (encodeLE_w128 _).symm⟩
    · exact ⟨by decide, by dsimp [sb0]; omega, hC6.trans (encodeLE_w128 _).symm⟩
    · exact ⟨by decide, by dsimp [sb0]; omega, hC7.trans (encodeLE_w128 _).symm⟩
    · exact ⟨by decide, by dsimp [sb0]; omega, hC8.trans (encodeLE_w128 _).symm⟩
    · exact ⟨by decide, by dsimp [sb0]; omega, hC9.trans (encodeLE_w128 _).symm⟩
  have hM1 : sb1.Matches c1 := by
    rcases hM1Init with ⟨bsE, hC, hL, hB, _, _, _, hCh⟩
    refine ⟨bsE, hC, hL, hB, (fun _ h => nomatch h), ?_, (fun _ _ h => nomatch h), ?_⟩
    · intro off v hLk
      have hMem := lookupNat_mem hLk
      simp only [sb1, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
      rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨by decide, by dsimp [sb1]; omega, (hCh fE 16 rfl rfl (by dsimp [sbPoly512]; omega)).trans (by rw [hE2.1])⟩
      · exact ⟨by decide, by dsimp [sb1]; omega, (hCh fE 17 rfl rfl (by dsimp [sbPoly512]; omega)).trans (by rw [hE2.2])⟩
    · intro f k hF _ hLt; cases hF; exact hCh fE k rfl rfl hLt
  have hC4 := ntt_c4_run base ePtr rNext prfPtr ePtr16 workPtr x29 zetaBase dq0 bs0 fE s2 s3 cst3d0
  rw [s3MixC4_self s2] at hC4
  refine bufReaches_runBrChain 2 hB2 genKpSymMap_ok hAl hC4
    (MlKemV5BufSim.symBufsMatch_cons hM0 (MlKemV5BufSim.symBufsMatch_cons hM1 MlKemV5BufSim.symBufsMatch_nil)) ?_
  intro m194 hM194
  have hB194 := runBrChain_preserves_bases 2 hC4 hB2
  have hC5 := ntt_c5_run base ePtr rNext prfPtr ePtr16 workPtr x29 zetaBase dq0 bs0 fE s2 s3 cst3d0
  rw [s3MixC5_self s2] at hC5
  refine bufReaches_runBrChain 2 hB194 genKpSymMap_ok hAl hC5 hM194 ?_
  intro m196 hM196
  obtain ⟨c0', mT2, rfl, hM0', hMT2⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hM196
  obtain ⟨c1', mNil2, rfl, hM1', hNil2⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hMT2
  have hmNil2 : mNil2 = [] := MlKemV5BufSim.symBufsMatch_nil_elim hNil2
  subst hmNil2
  have hc0'Eq : c0' = .init base dq0 bs0 := by
    rcases hM0' with ⟨bs', hC, _, _, hConst, _, _, _⟩
    have := hConst bs0 rfl; subst this; exact hC
  subst hc0'Eq
  let sb0_c6 : SymBuf := { base := base, len := 2256, dq := dq0, constBytes := some bs0, cache16 := [(1520, cst3d0)] }
  have hM0_c6 : sb0_c6.Matches (.init base dq0 bs0) := by
    refine ⟨bs0, rfl, hLen0, by dsimp [sb0_c6]; decide, (fun _ h => by cases h; rfl), ?_, (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
    intro off v hLk
    have hMem := lookupNat_mem hLk
    simp only [sb0_c6, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
    rcases hMem with ⟨rfl, rfl⟩
    exact ⟨by decide, by dsimp [sb0_c6]; omega, hBuf0.1.trans (encodeLE_w128 _).symm⟩
  have hM1_c6 : SymBuf.Matches (sbPoly512 ePtr fun k => if h : k < 32 then s4.get ⟨k, h⟩ else fE k) c1' := by
    refine symBuf_rechunk16 (f := fE) rfl hM1' fun k hk => ?_
    have hk32 : k < 32 := by dsimp at hk; omega
    interval_cases k <;> rfl
  have hB196 : ∀ i sb, ([sb0_c6, sbPoly512 ePtr fun k => if h : k < 32 then s4.get ⟨k, h⟩ else fE k])[i]? = some sb → sb.base = b2 i := by
    intro i sb h; rcases i with _ | _ | _ <;> simp at h <;> subst h <;> rfl
  have hC6 := ntt_c6_run base ePtr rNext prfPtr ePtr16 workPtr x29 zetaBase dq0 bs0 fE s4 cst3d0
  refine bufReaches_runBrChain 3 hB196 genKpSymMap_ok hAl hC6
    (MlKemV5BufSim.symBufsMatch_cons hM0_c6 (MlKemV5BufSim.symBufsMatch_cons hM1_c6 MlKemV5BufSim.symBufsMatch_nil)) ?_
  intro m199 hM199
  obtain ⟨c0'', mT3, rfl, hM0'', hMT3⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hM199
  obtain ⟨c1'', mNil3, rfl, hM1'', hNil3⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hMT3
  have hmNil3 : mNil3 = [] := MlKemV5BufSim.symBufsMatch_nil_elim hNil3
  subst hmNil3
  have hc0''Eq : c0'' = .init base dq0 bs0 := by
    rcases hM0'' with ⟨bs', hC, _, _, hConst, _, _, _⟩
    have := hConst bs0 rfl; subst this; exact hC
  subst hc0''Eq
  have hM1_out : SymBuf.Matches (sbPoly512 ePtr fun k => if h : k < 32 then s5.get ⟨k, h⟩ else fE k) c1'' := by
    refine symBuf_rechunk16 (f := fun k => if h : k < 32 then s4.get ⟨k, h⟩ else fE k) rfl hM1'' fun k hk => ?_
    have hk32 : k < 32 := by dsimp [sbPoly512] at hk; omega
    interval_cases k <;> rfl
  have hOutEq :
      ([ .val (.int .w64 rNext), .val (.int .w64 prfPtr), .val (.int .w64 ePtr16),
          .val (.int .w64 18426#64), .val (.int .w64 workPtr), .val (.int .w64 1017#64),
          .val (.int .w64 732#64), .val (.int .w64 608#64), .val (.int .w64 x29),
          .val (.int .w64 37463#64), .val (.int .w64 zetaBase), .val (.int .w64 24313#64),
          .val (.int .w64 55004#64), .val (.int .w64 8800#64), .val (.v128 (dup8x16 3329#16)),
          .val (.int .w64 (0#64 ||| ePtr16)), .val (.v128 cst3d0),
          .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
          .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
          .ptr 1 0, .val (.int .w64 20159#64), .val (.int .w64 0#64),
          .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
          .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64) ].map (SymVal.eval b2)) =
      ((b199PolySArgs rNext prfPtr ePtr16 workPtr x29 ePtr 0).map (SymVal.eval (bases2 ePtr zetaBase))) := by
    simp [b199PolySArgs, b2, bases2, SymVal.eval, cst3d0, hE16]
  rw [hOutEq]
  exact hNext c1'' hM1_out

/-! ## 6. Separation-Logic Helpers & Outer 3-Polynomial Loop (`b179..b204 → b205`) -/

private def chunks16 (bs : List (BitVec 8)) : Nat → BitVec 128 :=
  fun k => word128OfBytesLE bs (16 * k)

private theorem symBuf_matches_chunks16 (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hBnd : bs.length ≤ 2 ^ 64) :
    SymBuf.Matches { base := base, len := bs.length, dq := dq, chunk16 := some (chunks16 bs) }
      (.init base dq bs) := by
  refine ⟨bs, rfl, rfl, hBnd, (fun _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), ?_⟩
  intro f k hCh _ hLt
  cases hCh
  exact (AtomSep.Pure.leBytes128_word128OfBytesLE hLt).symm.trans (encodeLE_w128 _).symm

private theorem symBuf_matches_chunks16_elim {base : BitVec 64} {n : Nat} {dq : Dfrac}
    {f : Nat → BitVec 128} {c : BufCell}
    (hM : SymBuf.Matches { base := base, len := n, dq := dq, chunk16 := some f } c) :
    ∃ bs : List (BitVec 8), c = .init base dq bs ∧ bs.length = n ∧
      ∀ k, 16 * k + 16 ≤ n → (bs.drop (16 * k)).take 16 = leBytes128 (f k) := by
  rcases hM with ⟨bs, hC, hLen, _, _, _, _, hCh⟩
  refine ⟨bs, hC, hLen, fun k hk => ?_⟩
  exact (hCh f k rfl rfl hk).trans (encodeLE_w128 _)

private theorem getElem?_eq_of_drop_take_eq {bs1 bs2 : List (BitVec 8)} {off n i : Nat}
    (hEq : (bs1.drop off).take n = (bs2.drop off).take n) (hLo : off ≤ i) (hHi : i < off + n) :
    bs1[i]? = bs2[i]? := by
  have h := congrArg (fun l => l[i - off]?) hEq
  simp only [List.getElem?_take, List.getElem?_drop, show i - off < n by omega, ↓reduceIte,
    show off + (i - off) = i by omega] at h
  exact h

private theorem drop_take_eq_of_forall_getElem? {bs1 bs2 : List (BitVec 8)} {off n : Nat}
    (_h1 : off + n ≤ bs1.length) (_h2 : off + n ≤ bs2.length)
    (hEq : ∀ i, off ≤ i → i < off + n → bs1[i]? = bs2[i]?) :
    (bs1.drop off).take n = (bs2.drop off).take n := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < n
  · simp only [List.getElem?_take, List.getElem?_drop, hj, ↓reduceIte]
    exact hEq (off + j) (by omega) (by omega)
  · simp only [List.getElem?_take, hj, ↓reduceIte]

private theorem poly16VecBytes_eq_of_chunks16 {bs : List (BitVec 8)} {p : Poly16}
    (hLen : bs.length = 512)
    (hCh : ∀ k : Fin 32, (bs.drop (16 * k.1)).take 16 = leBytes128 (PolyVec128 p k)) :
    bs = poly16VecBytes p := by
  rw [← FromSeedSubBase.poly32Bytes_eq_poly16VecBytes]
  have hLen2 : (FromSeedSubBase.poly32Bytes (PolyVec128 p)).length = 512 := by
    rw [FromSeedSubBase.poly32Bytes_eq_poly16VecBytes, poly16VecBytes_length]
  apply List.ext_getElem (by omega)
  intro i hi1 hi2
  have hGetD : ∀ (l : List (BitVec 8)) (j : Nat) (hj : j < l.length), l[j] = l.getD j 0#8 := by
    intro l j hj; simp [List.getD_eq_getElem?_getD, hj]
  rw [hGetD _ i hi1, hGetD _ i hi2, FromSeedSubBase.getD_poly32Bytes (PolyVec128 p) (by omega)]
  have hSlice := hCh ⟨i / 16, by omega⟩
  have hAt := congrArg (fun l => l.getD (i % 16) 0#8) hSlice
  rw [← hAt]
  have hLt16 : i % 16 < 16 := by omega
  have hLtDrop : i % 16 < ((bs.drop (16 * (i / 16))).take 16).length := by
    rw [List.length_take, List.length_drop]; omega
  rw [← hGetD _ (i % 16) hLtDrop]
  simp [List.getElem_take, List.getElem_drop, show 16 * (i / 16) + i % 16 = i by omega, hGetD _ i hi1]

private theorem cbd2CstEntries_mem_bounds {p : Nat × BitVec 128} (hp : p ∈ cbd2CstEntries) :
    p.1 % 16 = 0 ∧ (p.1 + 16 ≤ 0x600 ∨ (0x770 ≤ p.1 ∧ p.1 + 16 ≤ 2256)) := by
  have hAll : cbd2CstEntries.all
      (fun q => (q.1 % 16 == 0) && (decide (q.1 + 16 ≤ 0x600) || (decide (0x770 ≤ q.1) && decide (q.1 + 16 ≤ 2256)))) = true := by
    decide
  have h := (List.all_eq_true.mp hAll) p hp
  simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] using h

private theorem mem_cbd2CstEntries_drop2_of_idx (k : Nat) (hLo : 119 ≤ k) (hHi : k < 141) :
    ∃ v, (16 * k, v) ∈ cbd2CstEntries.drop 2 := by
  have hDec : (cbd2CstEntries.drop 2).any (fun p => p.1 == 16 * k) = true := by
    interval_cases k <;> decide
  have hEx : ∃ p ∈ cbd2CstEntries.drop 2, p.1 = 16 * k := by
    simpa [List.any_eq_true, beq_iff_eq] using hDec
  obtain ⟨⟨_, v⟩, hMem, hEq⟩ := hEx
  exact ⟨v, hEq ▸ hMem⟩

private theorem interpBufCell_arm64_init (a : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    interpBufCell arm64V4Arch.logic (.init a dq bs) = ptsTo a dq bs := rfl

private theorem interpBufMem_arm64_cons (c : BufCell) (rest : BufMem) :
    interpBufMem arm64V4Arch.logic (c :: rest) =
      (interpBufCell arm64V4Arch.logic c ∗ interpBufMem arm64V4Arch.logic rest) := rfl

private theorem vec32_get_congr_stages1To5 {v1 v2 : Fin 32 → BitVec 128} (h : ∀ i, v1 i = v2 i) (k : Fin 32) :
    (hwFwdStage5 (hwFwdStage4 (hwFwdStage3 (hwFwdStage2 (hwFwdStage1 (Decaps768InvNttPure.Vec32.ofFn v1)))))).get k =
    Decaps768ReencNoiseNttPure.hwFwdStages1To5Vecs v2 k := by
  have : v1 = v2 := funext h
  subst this; rfl

private theorem symBuf_matches_chunks16_cbd_elim {base : BitVec 64} {f : Nat → BitVec 128} {c : BufCell}
    (hM : SymBuf.Matches { base := base, len := 2256, dq := .full, chunk16 := some f,
                           cache16 := cbd2CstEntriesAtom } c) :
    ∃ bs : List (BitVec 8), c = .init base .full bs ∧ bs.length = 2256 ∧
      (∀ k, k < 96 → (bs.drop (16 * k)).take 16 = leBytes128 (f k)) ∧
      (∀ p ∈ cbd2CstEntries.drop 2, (bs.drop p.1).take 16 = leBytes128 p.2) := by
  rcases hM with ⟨bs, hC, hLen, _, _, hC16, _, hCh⟩
  refine ⟨bs, hC, hLen, ?_, ?_⟩
  · intro k hk
    have hMiss : lookupNat cbd2CstEntriesAtom (16 * k) = none := by
      unfold cbd2CstEntriesAtom
      repeat rw [lookupNat_cons_ne (by omega)]
      rfl
    exact (hCh f k rfl hMiss (by dsimp only; omega)).trans (encodeLE_w128 _)
  · intro p hp
    rw [← cbd2CstEntriesAtom_eq] at hp
    have hLk : lookupNat cbd2CstEntriesAtom p.1 = some p.2 := by
      simp only [cbd2CstEntriesAtom, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    exact (hC16 p.1 p.2 hLk).2.2.trans (encodeLE_w128 _)

/-- First half of one outer-loop iteration (`b179..b185 → b186`): zeroes `workPtr` and runs 2× CBD2,
    writing `PolyVec128 (neonCbd2Poly16 prfBytes)` into `stack'[10032..10544)`. -/
private theorem genKpV5_iter_cbd_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {base zetaBase : BitVec 64} {rs : RegEnv} {F : SepProp}
    {rNat : Nat} (hr : rNat = 0 ∨ rNat = 1 ∨ rNat = 2)
    {stack prfBytes : List (BitVec 8)}
    (hAb0 : ab 0 = base) (hLen : stack.length = 29968) (hCsts : StackHasCbd2Csts stack)
    (hPrfLen : prfBytes.length = 128)
    (hPrf : (stack.drop (27888 + 128 * rNat)).take 128 = prfBytes)
    (hCont : ∀ (stack2 : List (BitVec 8)),
      stack2.length = 29968 →
      (∀ i, i < 29968 →
        ¬ (0x600 ≤ i ∧ i < 0x770) → ¬ (0x2730 ≤ i ∧ i < 0x2930) → ¬ (0x7508 ≤ i ∧ i < 0x7510) →
        stack2[i]? = stack[i]?) →
      (∀ k : Fin 32, (stack2.drop (10032 + 16 * k.1)).take 16 =
        leBytes128 (PolyVec128 (neonCbd2Poly16 prfBytes) k)) →
      (ptsTo base .full stack2 ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost 186
          ((b186ValSArgs (BitVec.ofNat 64 rNat + 1#64)
              (base + BitVec.ofNat 64 (27888 + 128 * rNat))
              (base + BitVec.ofNat 64 (17440 + 512 * rNat))
              (base + 10032#64) (base + 30032#64) zetaBase (BitVec.ofNat 64 rNat)).map
            (SymVal.eval (bases2 base 0#64)))
          rs) :
    (ptsTo base .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost 179
        (((b179ValSArgs (base + BitVec.ofNat 64 (27888 + 128 * rNat))
            (base + BitVec.ofNat 64 (17440 + 512 * rNat))
            (base + 10032#64) (base + 30032#64) zetaBase 0).set 19
          (.val (.int .w64 (BitVec.ofNat 64 rNat)))).map (SymVal.eval (bases2 base 0#64)))
        rs := by
  let prfOff := 27888 + 128 * rNat
  let prfPtr := base + BitVec.ofNat 64 prfOff
  let ePtr16 := base + BitVec.ofNat 64 (17440 + 512 * rNat)
  have hSplit1 : ptsTo base .full stack =
      (ptsTo base .full (stack.take 10544) ∗ ptsTo (base + 10544#64) .full (stack.drop 10544)) :=
    AtomSep.ptsTo_split_at (by omega) (by omega)
  let stack_10544 := stack.take 10544
  have hLen10544 : stack_10544.length = 10544 := by simp [stack_10544, hLen]
  have hReach179 :
      BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
        (fun out m' =>
          out = .jump 180
            ((b180CbdSArgs (BitVec.ofNat 64 rNat + 1#64) prfPtr ePtr16 zetaBase (BitVec.ofNat 64 rNat) 0).map
              (SymVal.eval (bases4 base prfPtr (base + 10032#64) (base + 29960#64)))) rs ∧
          SymBufsMatch
            [{ base := base, len := 10544, dq := .full,
               chunk16 := some (fun k => if 627 ≤ k ∧ k < 659 then 0#128 else chunks16 stack_10544 k) }] m')
        179
        (((b179ValSArgs prfPtr ePtr16 (base + 10032#64) (base + 30032#64) zetaBase 0).set 19
          (.val (.int .w64 (BitVec.ofNat 64 rNat)))).map (SymVal.eval (bases2 base 0#64)))
        rs [.init base .full stack_10544] arm64BufRawSem := by
    refine b179_step_ok hAb0
      (MlKemV5BufSim.symBufsMatch_cons
        (by simpa [hLen10544] using symBuf_matches_chunks16 base .full stack_10544 (by omega))
        MlKemV5BufSim.symBufsMatch_nil) ?_
    intro m' hM'
    exact BufReachesAux.done _ _ _ _ ⟨rfl, hM'⟩
  refine Entails.trans ?_
    (arm64WpPromotedBlock_of_bufReaches checkMem2Reg_genKp
      (F := ptsTo (base + 10544#64) .full (stack.drop 10544) ∗ F)
      (bufReaches_keptAllocaPlan hReach179) ?_ (fun _ _ _ h => nomatch h.1))
  · rw [hSplit1]; simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm
  · intro nb nvs nrs m1 ⟨hOut, hM1⟩
    cases hOut
    obtain ⟨c1, mNil1, rfl, hM1_0, hNil1⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hM1
    have := MlKemV5BufSim.symBufsMatch_nil_elim hNil1; subst this
    obtain ⟨bs1, rfl, hLenBs1, hChBs1⟩ := symBuf_matches_chunks16_elim hM1_0
    let stack1 := bs1 ++ stack.drop 10544
    have hLen1 : stack1.length = 29968 := by simp [stack1, hLenBs1, hLen]
    have hPres1 : ∀ i, i < 29968 → ¬ (0x2730 ≤ i ∧ i < 0x2930) → stack1[i]? = stack[i]? := by
      intro i hi hNot
      by_cases hLt : i < 10544
      · have hK : 16 * (i / 16) + 16 ≤ 10544 := by omega
        have hEq16 : (bs1.drop (16 * (i / 16))).take 16 = (stack_10544.drop (16 * (i / 16))).take 16 := by
          have h := hChBs1 (i / 16) hK
          have hNotIn : ¬ (627 ≤ i / 16 ∧ i / 16 < 659) := by omega
          simp only [hNotIn, ↓reduceIte, chunks16] at h
          rw [h, AtomSep.Pure.leBytes128_word128OfBytesLE (by rw [hLen10544]; omega)]
        have hBi := getElem?_eq_of_drop_take_eq (i := i) hEq16 (by omega) (by omega)
        simp only [stack1, List.getElem?_append_left (by omega : i < bs1.length), hBi,
          stack_10544, List.getElem?_take, hLt, ↓reduceIte]
      · simp only [stack1, List.getElem?_append_right (by omega : bs1.length ≤ i),
          hLenBs1, List.getElem?_drop, show 10544 + (i - 10544) = i by omega]
    have hJoin1 :
        (interpBufMem arm64V4Arch.logic [.init base .full bs1] ∗
         ptsTo (base + 10544#64) .full (stack.drop 10544) ∗ F) ⊢
        (ptsTo base .full stack1 ∗ F) := by
      have hApp : ptsTo base .full stack1 =
          (ptsTo base .full bs1 ∗ ptsTo (base + 10544#64) .full (stack.drop 10544)) := by
        simpa [stack1, hLenBs1] using
          AtomSep.ptsTo_append (addr := base) (dq := .full) (bs1 := bs1) (bs2 := stack.drop 10544)
            (by rw [hLenBs1, List.length_drop, hLen]; omega)
      rw [hApp]; simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm
    refine Entails.trans hJoin1 ?_
    have hPrf1 : (stack1.drop prfOff).take 128 = prfBytes := by
      rw [← hPrf]
      exact drop_take_eq_of_forall_getElem? (by omega) (by omega) fun i hi1 hi2 =>
        hPres1 i (by omega) (by omega)
    have hCsts1 : StackHasCbd2Csts stack1 := by
      intro p hp
      have hpBnd := cbd2CstEntries_mem_bounds hp
      rw [← hCsts p hp]
      exact drop_take_eq_of_forall_getElem? (by omega) (by omega) fun i hi1 hi2 =>
        hPres1 i (by omega) (by omega)
    let p0 := stack1.take 2256
    let g1 := (stack1.drop 2256).take 7776
    let w0 := (stack1.drop 10032).take 512
    let g2 := (stack1.drop 10544).take (prfOff - 10544)
    let prfLo := prfBytes.take 64
    let prfHi := prfBytes.drop 64
    let g3 := (stack1.drop (prfOff + 128)).take (29960 - (prfOff + 128))
    let sp0 := stack1.drop 29960
    have hLenP0 : p0.length = 2256 := by simp [p0, hLen1]
    have hLenG1 : g1.length = 7776 := by simp [g1, hLen1]
    have hLenW0 : w0.length = 512 := by simp [w0, hLen1]
    have hLenG2 : g2.length = prfOff - 10544 := by simp [g2, hLen1]; omega
    have hLenPLo : prfLo.length = 64 := by simp [prfLo, hPrfLen]
    have hLenPHi : prfHi.length = 64 := by simp [prfHi, hPrfLen]
    have hLenG3 : g3.length = 29960 - (prfOff + 128) := by simp [g3, hLen1]; omega
    have hLenSp0 : sp0.length = 8 := by simp [sp0, hLen1]
    have hStack1Split : stack1 = p0 ++ g1 ++ w0 ++ g2 ++ prfLo ++ prfHi ++ g3 ++ sp0 := by
      have hPrfEq : (stack1.drop prfOff).take 128 = prfLo ++ prfHi := by
        rw [hPrf1, List.take_append_drop]
      have hTakeDrop : ∀ (l : List (BitVec 8)) (a b : Nat), a ≤ b → b ≤ l.length →
          l.take a ++ (l.drop a).take (b - a) = l.take b := by
        intro l a b hab hb
        rw [← List.take_append_drop a (l.take b), List.take_take, Nat.min_eq_left hab, List.drop_take]
      have hA : p0 ++ g1 = stack1.take 10032 := hTakeDrop stack1 2256 10032 (by omega) (by omega)
      have hB : stack1.take 10032 ++ w0 = stack1.take 10544 := hTakeDrop stack1 10032 10544 (by omega) (by omega)
      have hC : stack1.take 10544 ++ g2 = stack1.take prfOff := hTakeDrop stack1 10544 prfOff (by omega) (by omega)
      have hD : stack1.take prfOff ++ (prfLo ++ prfHi) = stack1.take (prfOff + 128) := by
        rw [← hPrfEq]; simpa using hTakeDrop stack1 prfOff (prfOff + 128) (by omega) (by omega)
      have hE : stack1.take (prfOff + 128) ++ g3 = stack1.take 29960 :=
        hTakeDrop stack1 (prfOff + 128) 29960 (by omega) (by omega)
      calc stack1
          = stack1.take 29960 ++ sp0 := (List.take_append_drop 29960 stack1).symm
        _ = (stack1.take (prfOff + 128) ++ g3) ++ sp0 := by rw [← hE]
        _ = ((stack1.take prfOff ++ (prfLo ++ prfHi)) ++ g3) ++ sp0 := by rw [← hD]
        _ = (((stack1.take 10544 ++ g2) ++ (prfLo ++ prfHi)) ++ g3) ++ sp0 := by rw [← hC]
        _ = ((((stack1.take 10032 ++ w0) ++ g2) ++ (prfLo ++ prfHi)) ++ g3) ++ sp0 := by rw [← hB]
        _ = (((((p0 ++ g1) ++ w0) ++ g2) ++ (prfLo ++ prfHi)) ++ g3) ++ sp0 := by rw [← hA]
        _ = p0 ++ g1 ++ w0 ++ g2 ++ prfLo ++ prfHi ++ g3 ++ sp0 := by simp [List.append_assoc]
    have hPts8 : ∀ (pC wC spC : List (BitVec 8)), pC.length = 2256 → wC.length = 512 → spC.length = 8 →
        ptsTo base .full (pC ++ g1 ++ wC ++ g2 ++ prfLo ++ prfHi ++ g3 ++ spC) =
          (ptsTo base .full pC ∗ ptsTo (base + 2256#64) .full g1 ∗
           ptsTo (base + 10032#64) .full wC ∗ ptsTo (base + 10544#64) .full g2 ∗
           ptsTo prfPtr .full prfLo ∗ ptsTo (prfPtr + 64#64) .full prfHi ∗
           ptsTo (base + BitVec.ofNat 64 (prfOff + 128)) .full g3 ∗
           ptsTo (base + 29960#64) .full spC) := by
      intro pC wC spC hpC hwC hspC
      simp only [List.append_assoc]
      rw [AtomSep.ptsTo_append (by simp [hpC, hLenG1, hwC, hLenG2, hLenPLo, hLenPHi, hLenG3, hspC]; omega),
          AtomSep.ptsTo_append (by simp [hLenG1, hwC, hLenG2, hLenPLo, hLenPHi, hLenG3, hspC]; omega),
          AtomSep.ptsTo_append (by simp [hwC, hLenG2, hLenPLo, hLenPHi, hLenG3, hspC]; omega),
          AtomSep.ptsTo_append (by simp [hLenG2, hLenPLo, hLenPHi, hLenG3, hspC]; omega),
          AtomSep.ptsTo_append (by simp [hLenPLo, hLenPHi, hLenG3, hspC]; omega),
          AtomSep.ptsTo_append (by simp [hLenPHi, hLenG3, hspC]; omega),
          AtomSep.ptsTo_append (by simp [hLenG3, hspC]; omega)]
      simp only [hpC, hLenG1, hwC, hLenG2, hLenPLo, hLenPHi, hLenG3]
      have ha1 : base + BitVec.ofNat 64 2256 + BitVec.ofNat 64 7776 = base + 10032#64 := by
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
      have ha2 : base + 10032#64 + BitVec.ofNat 64 512 = base + 10544#64 := by
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
      have ha3 : base + 10544#64 + BitVec.ofNat 64 (prfOff - 10544) = prfPtr := by
        simp only [prfPtr, BitVec.add_assoc, ← BitVec.ofNat_add, show 10544 + (prfOff - 10544) = prfOff by omega]
      have ha4 : prfPtr + BitVec.ofNat 64 64 + BitVec.ofNat 64 64 = base + BitVec.ofNat 64 (prfOff + 128) := by
        simp only [prfPtr, BitVec.add_assoc, ← BitVec.ofNat_add]
      have ha5 : base + BitVec.ofNat 64 (prfOff + 128) + BitVec.ofNat 64 (29960 - (prfOff + 128)) = base + 29960#64 := by
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, show prfOff + 128 + (29960 - (prfOff + 128)) = 29960 by omega]
      rw [ha1, ha2, ha3, ha4, ha5]
    have mkCbdMatch : ∀ (pCur wCur spCur bs64 : List (BitVec 8)) (inP : BitVec 64) (f0Cur : Nat → BitVec 128),
        pCur.length = 2256 → wCur.length = 512 → spCur.length = 8 → bs64.length = 64 →
        (∀ k, k < 96 → (pCur.drop (16 * k)).take 16 = leBytes128 (f0Cur k)) →
        (∀ k, 16 * k + 16 ≤ 2256 → (pCur.drop (16 * k)).take 16 = leBytes128 (f0Cur k)) →
        (∀ p ∈ cbd2CstEntries.drop 2, (pCur.drop p.1).take 16 = leBytes128 p.2) →
        SymBufsMatch (sbufsCbd base inP (base + 10032#64) f0Cur
          (word128OfBytesLE bs64 0) (word128OfBytesLE bs64 16)
          (word128OfBytesLE bs64 32) (word128OfBytesLE bs64 48) (chunks16 wCur))
          [.init base .full pCur, .init inP .full bs64, .init (base + 10032#64) .full wCur, .init (base + 29960#64) .full spCur] := by
      intro pCur wCur spCur bs64 inP f0Cur hLp hLw hLsp hL64 _ hFp hCp
      refine MlKemV5BufSim.symBufsMatch_cons ?_
        (MlKemV5BufSim.symBufsMatch_cons ?_
          (MlKemV5BufSim.symBufsMatch_cons ?_
            (MlKemV5BufSim.symBufsMatch_cons ?_ MlKemV5BufSim.symBufsMatch_nil)))
      · refine ⟨pCur, rfl, hLp, by dsimp [sbufsCbd]; decide, (fun _ h => nomatch h), ?_, (fun _ _ h => nomatch h), ?_⟩
        · intro off v hLk
          have hMem := lookupNat_mem hLk
          rw [cbd2CstEntriesAtom_eq] at hMem
          have hBnd := cbd2CstEntries_mem_bounds (List.mem_of_mem_drop hMem)
          exact ⟨hBnd.1, by dsimp [sbufsCbd]; omega, (hCp (off, v) hMem).trans (encodeLE_w128 _).symm⟩
        · intro f k hF _ hLt; cases hF; exact (hFp k hLt).trans (encodeLE_w128 _).symm
      · refine ⟨bs64, rfl, hL64, by dsimp [sbufsCbd]; decide, (fun _ h => nomatch h), ?_, (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
        intro off v hLk
        have hMem := lookupNat_mem hLk
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
        rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact ⟨by decide, by dsimp [sbufsCbd]; decide,
            (AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)).symm.trans (encodeLE_w128 _).symm⟩
      · simpa [hLw] using symBuf_matches_chunks16 (base + 10032#64) .full wCur (by omega)
      · exact ⟨spCur, rfl, hLsp, by dsimp [sbufsCbd]; decide, (fun _ h => nomatch h), (fun _ _ h => nomatch h),
          (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
    have hCstsP0 : ∀ p ∈ cbd2CstEntries.drop 2, (p0.drop p.1).take 16 = leBytes128 p.2 := by
      intro p hp
      have hMemFull : p ∈ cbd2CstEntries := List.mem_of_mem_drop hp
      have hBnd := cbd2CstEntries_mem_bounds hMemFull
      rw [← hCsts1 p hMemFull]
      exact drop_take_eq_of_forall_getElem? (by omega) (by omega) fun i hi1 hi2 => by
        simp [p0, show i < 2256 by omega]
    -- CBD2 Iteration 0 (`outOff = 0`)
    have hReachCbd0 :
        BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
          (fun out m' =>
            ∃ (f0' : Nat → BitVec 128),
              (∀ k, k < 96 ∨ 119 ≤ k → f0' k = chunks16 p0 k) ∧
              out = .jump 180
                (((b180CbdSArgs (BitVec.ofNat 64 rNat + 1#64) prfPtr ePtr16 zetaBase (BitVec.ofNat 64 rNat) 256).set 14 (.ptr 1 64)).map
                  (SymVal.eval (bases4 base prfPtr (base + 10032#64) (base + 29960#64)))) rs ∧
              SymBufsMatch
                [ { base := base, len := 2256, dq := .full, chunk16 := some f0', cache16 := cbd2CstEntriesAtom },
                  { base := prfPtr, len := 64, dq := .full,
                    cache16 := [(0, word128OfBytesLE prfLo 0), (16, word128OfBytesLE prfLo 16),
                                (32, word128OfBytesLE prfLo 32), (48, word128OfBytesLE prfLo 48)] },
                  { base := base + 10032#64, len := 512, dq := .full,
                    chunk16 := some fun k =>
                      if h : 0 / 16 ≤ k ∧ k < 0 / 16 + 16 then
                        Decaps768ReencNoiseCbdPure.hwCbd2OutVec prfLo ⟨k - 0 / 16, by omega⟩
                      else chunks16 w0 k },
                  { base := base + 29960#64, len := 8, dq := .full, cache8 := [(0, ePtr16)] } ] m')
          180
          ((b180CbdSArgs (BitVec.ofNat 64 rNat + 1#64) prfPtr ePtr16 zetaBase (BitVec.ofNat 64 rNat) 0).map
            (SymVal.eval (bases4 base prfPtr (base + 10032#64) (base + 29960#64))))
          rs [.init base .full p0, .init prfPtr .full prfLo, .init (base + 10032#64) .full w0, .init (base + 29960#64) .full sp0]
          arm64BufRawSem := by
      refine cbd2_iter_ok (Or.inl rfl) hAb0
        (mkCbdMatch p0 w0 sp0 prfLo prfPtr (chunks16 p0) hLenP0 hLenW0 hLenSp0 hLenPLo
          (fun k hk => (AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)).symm)
          (fun k hk => (AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)).symm) hCstsP0) ?_
      intro f0' m' hF0' fWork' hM'
      simp only [↓reduceIte]
      exact BufReachesAux.done _ _ _ _ ⟨f0', hF0', rfl, hM'⟩
    refine Entails.trans ?_
      (arm64WpPromotedBlock_of_bufReaches checkMem2Reg_genKp
        (F := ptsTo (base + 2256#64) .full g1 ∗ ptsTo (base + 10544#64) .full g2 ∗
              ptsTo (prfPtr + 64#64) .full prfHi ∗ ptsTo (base + BitVec.ofNat 64 (prfOff + 128)) .full g3 ∗ F)
        (bufReaches_keptAllocaPlan hReachCbd0) ?_ (fun _ _ _ ⟨_, _, h, _⟩ => nomatch h))
    · rw [hStack1Split, hPts8 p0 w0 sp0 hLenP0 hLenW0 hLenSp0]
      simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm
    · intro nb nvs nrs mC0 ⟨f0_1, hF0_1, hOut0, hMC0⟩
      cases hOut0
      obtain ⟨cP1, mT1, rfl, hMP1, hMT1⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hMC0
      obtain ⟨cPrfLo', mT2, rfl, hMPrfLo', hMT2⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hMT1
      obtain ⟨cW1, mT3, rfl, hMW1, hMT3⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hMT2
      obtain ⟨cSp1, mNilC0, rfl, hMSp1, hNilC0⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hMT3
      have := MlKemV5BufSim.symBufsMatch_nil_elim hNilC0; subst this
      obtain ⟨p1, rfl, hLenP1, hChP1Lo, hCstsP1⟩ := symBuf_matches_chunks16_cbd_elim hMP1
      obtain ⟨w1, rfl, hLenW1, hChW1⟩ := symBuf_matches_chunks16_elim hMW1
      rcases hMPrfLo' with ⟨prfLo', rfl, hLenPrfLo', _, _, hC16Lo, _, _⟩
      have hPrfLoEq : prfLo' = prfLo := by
        have hCh : ∀ j < 4, (prfLo'.drop (0 + 16 * j)).take 16 = (prfLo.drop (0 + 16 * j)).take 16 := by
          intro j hj
          have h := hC16Lo (16 * j) (word128OfBytesLE prfLo (16 * j)) (by interval_cases j <;> rfl)
          simpa using h.2.2.trans ((encodeLE_w128 _).trans
            (AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)))
        have hAll := list_drop_take_eq_of_chunks16 (bs1 := prfLo') (bs2 := prfLo) (off := 0) (len16 := 4)
          (by dsimp at hLenPrfLo'; omega) (by omega) hCh
        have hL1 : prfLo'.length = 64 := hLenPrfLo'
        simpa [List.drop_zero, List.take_of_length_le (show prfLo'.length ≤ 16 * 4 by omega),
          List.take_of_length_le (show prfLo.length ≤ 16 * 4 by omega)] using hAll
      subst hPrfLoEq
      rcases hMSp1 with ⟨sp1, rfl, hLenSp1, _⟩
      have hLenSp1' : sp1.length = 8 := hLenSp1
      -- CBD2 Iteration 1 (`outOff = 256`)
      have hArgsIter1 :
          (((b180CbdSArgs (BitVec.ofNat 64 rNat + 1#64) prfPtr ePtr16 zetaBase (BitVec.ofNat 64 rNat) 256).set 14 (.ptr 1 64)).map
            (SymVal.eval (bases4 base prfPtr (base + 10032#64) (base + 29960#64)))) =
          ((b180CbdSArgs (BitVec.ofNat 64 rNat + 1#64) prfPtr ePtr16 zetaBase (BitVec.ofNat 64 rNat) 256).map
            (SymVal.eval (bases4 base (prfPtr + 64#64) (base + 10032#64) (base + 29960#64)))) := by
        simp [b180CbdSArgs, bases4, SymVal.eval]
      have hReachCbd1 :
          BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
            (fun out m' =>
              ∃ (f0' : Nat → BitVec 128),
                (∀ k, k < 96 ∨ 119 ≤ k → f0' k = chunks16 p1 k) ∧
                out = .jump 186
                  ((b186CbdExitSArgs (BitVec.ofNat 64 rNat + 1#64) prfPtr ePtr16 zetaBase (BitVec.ofNat 64 rNat)).map
                    (SymVal.eval (bases4 base (prfPtr + 64#64) (base + 10032#64) (base + 29960#64)))) rs ∧
                SymBufsMatch
                  [ { base := base, len := 2256, dq := .full, chunk16 := some f0', cache16 := cbd2CstEntriesAtom },
                    { base := prfPtr + 64#64, len := 64, dq := .full,
                      cache16 := [(0, word128OfBytesLE prfHi 0), (16, word128OfBytesLE prfHi 16),
                                  (32, word128OfBytesLE prfHi 32), (48, word128OfBytesLE prfHi 48)] },
                    { base := base + 10032#64, len := 512, dq := .full,
                      chunk16 := some fun k =>
                        if h : 256 / 16 ≤ k ∧ k < 256 / 16 + 16 then
                          Decaps768ReencNoiseCbdPure.hwCbd2OutVec prfHi ⟨k - 256 / 16, by omega⟩
                        else chunks16 w1 k },
                    { base := base + 29960#64, len := 8, dq := .full, cache8 := [(0, ePtr16)] } ] m')
            180
            (((b180CbdSArgs (BitVec.ofNat 64 rNat + 1#64) prfPtr ePtr16 zetaBase (BitVec.ofNat 64 rNat) 256).set 14 (.ptr 1 64)).map
              (SymVal.eval (bases4 base prfPtr (base + 10032#64) (base + 29960#64))))
            rs [.init base .full p1, .init (prfPtr + 64#64) .full prfHi, .init (base + 10032#64) .full w1, .init (base + 29960#64) .full sp1]
            arm64BufRawSem := by
        rw [hArgsIter1]
        refine cbd2_iter_ok (Or.inr rfl) hAb0
          (mkCbdMatch p1 w1 sp1 prfHi (prfPtr + 64#64) (chunks16 p1) hLenP1 hLenW1 hLenSp1' hLenPHi
            (fun k hk => (AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)).symm)
            (fun k hk => (AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)).symm) hCstsP1) ?_
        intro f0' m' hF0' fWork' hM'
        simp only [show (256 : Nat) ≠ 0 by decide, ↓reduceIte]
        exact BufReachesAux.done _ _ _ _ ⟨f0', hF0', rfl, hM'⟩
      refine Entails.trans ?_
        (arm64WpPromotedBlock_of_bufReaches checkMem2Reg_genKp
          (F := ptsTo (base + 2256#64) .full g1 ∗ ptsTo (base + 10544#64) .full g2 ∗
                ptsTo prfPtr .full prfLo ∗ ptsTo (base + BitVec.ofNat 64 (prfOff + 128)) .full g3 ∗ F)
          (bufReaches_keptAllocaPlan hReachCbd1) ?_ (fun _ _ _ ⟨_, _, h, _⟩ => nomatch h))
      · simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm
      · intro nb2 nvs2 nrs2 mC1 ⟨f0_2, hF0_2, hOut1, hMC1⟩
        cases hOut1
        obtain ⟨cP2, mT1', rfl, hMP2, hMT1'⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hMC1
        obtain ⟨cPrfHi', mT2', rfl, hMPrfHi', hMT2'⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hMT1'
        obtain ⟨cW2, mT3', rfl, hMW2, hMT3'⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hMT2'
        obtain ⟨cSp2, mNilC1, rfl, hMSp2, hNilC1⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hMT3'
        have := MlKemV5BufSim.symBufsMatch_nil_elim hNilC1; subst this
        obtain ⟨p2, rfl, hLenP2, hChP2Lo, hCstsP2⟩ := symBuf_matches_chunks16_cbd_elim hMP2
        obtain ⟨w2, rfl, hLenW2, hChW2⟩ := symBuf_matches_chunks16_elim hMW2
        rcases hMPrfHi' with ⟨prfHi', rfl, hLenPrfHi', _, _, hC16Hi, _, _⟩
        have hPrfHiEq : prfHi' = prfHi := by
          have hCh : ∀ j < 4, (prfHi'.drop (0 + 16 * j)).take 16 = (prfHi.drop (0 + 16 * j)).take 16 := by
            intro j hj
            have h := hC16Hi (16 * j) (word128OfBytesLE prfHi (16 * j)) (by interval_cases j <;> rfl)
            simpa using h.2.2.trans ((encodeLE_w128 _).trans
              (AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)))
          have hAll := list_drop_take_eq_of_chunks16 (bs1 := prfHi') (bs2 := prfHi) (off := 0) (len16 := 4)
            (by dsimp at hLenPrfHi'; omega) (by omega) hCh
          have hL1 : prfHi'.length = 64 := hLenPrfHi'
          simpa [List.drop_zero, List.take_of_length_le (show prfHi'.length ≤ 16 * 4 by omega),
            List.take_of_length_le (show prfHi.length ≤ 16 * 4 by omega)] using hAll
        subst hPrfHiEq
        rcases hMSp2 with ⟨sp2, rfl, hLenSp2, _⟩
        have hLenSp2' : sp2.length = 8 := hLenSp2
        let stack2 := p2 ++ g1 ++ w2 ++ g2 ++ prfLo ++ prfHi ++ g3 ++ sp2
        have hLen2 : stack2.length = 29968 := by
          simp [stack2, hLenP2, hLenG1, hLenW2, hLenG2, hLenPLo, hLenPHi, hLenG3, hLenSp2']; omega
        have hPresP2 : ∀ i, i < 2256 → ¬ (0x600 ≤ i ∧ i < 0x770) → p2[i]? = p0[i]? := by
          intro i hi hNot
          by_cases hLo : i < 0x600
          · have hEq16 : (p2.drop (16 * (i / 16))).take 16 = (p0.drop (16 * (i / 16))).take 16 := by
              rw [hChP2Lo (i / 16) (by omega), hF0_2 (i / 16) (Or.inl (by omega)), chunks16,
                AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
                hChP1Lo (i / 16) (by omega), hF0_1 (i / 16) (Or.inl (by omega)), chunks16,
                AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
            exact getElem?_eq_of_drop_take_eq (i := i) hEq16 (by omega) (by omega)
          · obtain ⟨v, hv⟩ := mem_cbd2CstEntries_drop2_of_idx (i / 16) (by omega) (by omega)
            have hEq16 : (p2.drop (16 * (i / 16))).take 16 = (p0.drop (16 * (i / 16))).take 16 := by
              rw [hCstsP2 _ hv, hCstsP0 _ hv]
            exact getElem?_eq_of_drop_take_eq (i := i) hEq16 (by omega) (by omega)
        have hPres2 : ∀ i, i < 29968 →
            ¬ (0x600 ≤ i ∧ i < 0x770) → ¬ (0x2730 ≤ i ∧ i < 0x2930) → ¬ (0x7508 ≤ i ∧ i < 0x7510) →
            stack2[i]? = stack[i]? := by
          intro i hi h1 h2 h3
          rw [← hPres1 i hi h2]
          have hEqAt : stack2[i]? = (p0 ++ g1 ++ w0 ++ g2 ++ prfLo ++ prfHi ++ g3 ++ sp0)[i]? := by
            simp only [stack2, List.append_assoc]
            by_cases hc1 : i < 2256
            · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
              exact hPresP2 i hc1 h1
            · rw [List.getElem?_append_right (l₁ := p2) (by omega),
                  List.getElem?_append_right (l₁ := p0) (by omega), hLenP2, hLenP0]
              by_cases hc2 : i - 2256 < 7776
              · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
              · rw [List.getElem?_append_right (l₁ := g1) (by omega),
                    List.getElem?_append_right (l₁ := g1) (by omega), hLenG1]
                have hc3 : 512 ≤ i - 2256 - 7776 := by omega
                rw [List.getElem?_append_right (l₁ := w2) (by omega),
                    List.getElem?_append_right (l₁ := w0) (by omega), hLenW2, hLenW0]
                have hc4 : i - 2256 - 7776 - 512 < (g2 ++ prfLo ++ prfHi ++ g3).length := by
                  simp [hLenG2, hLenPLo, hLenPHi, hLenG3]; omega
                simp only [← List.append_assoc]
                rw [List.getElem?_append_left hc4, List.getElem?_append_left hc4]
          rwa [← hStack1Split] at hEqAt
        have hW2Cbd : ∀ k : Fin 32, (stack2.drop (10032 + 16 * k.1)).take 16 =
            leBytes128 (PolyVec128 (neonCbd2Poly16 prfBytes) k) := by
          intro k
          have hW2Pos : (stack2.drop 10032).take 512 = w2 := by
            have hLenPref : (p2 ++ g1).length = 10032 := by simp [hLenP2, hLenG1]
            simp only [stack2, List.append_assoc]
            rw [← List.append_assoc p2 g1, List.drop_left' hLenPref, List.take_left' hLenW2]
          have hSl : (stack2.drop (10032 + 16 * k.1)).take 16 = (w2.drop (16 * k.1)).take 16 := by
            rw [← hW2Pos, List.drop_take, List.drop_drop, List.take_take,
                Nat.min_eq_left (by omega)]
          rw [hSl, ← Decaps768ReencNoiseCbdPure.hwCbd2Full_eq_polyVec128 prfBytes k]
          have h2 := hChW2 k.1 (by omega)
          by_cases hk : k.1 < 16
          · have hNot : ¬ (256 / 16 ≤ k.1 ∧ k.1 < 256 / 16 + 16) := by omega
            simp only [hk, ↓reduceDIte]
            simp only [hNot, ↓reduceDIte] at h2
            rw [h2, chunks16, AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), hChW1 k.1 (by omega)]
            have hIn0 : 0 / 16 ≤ k.1 ∧ k.1 < 0 / 16 + 16 := by omega
            simp only [hIn0]; rfl
          · have hIn : 256 / 16 ≤ k.1 ∧ k.1 < 256 / 16 + 16 := by omega
            simp only [hk, ↓reduceDIte]
            simp only [hIn] at h2
            exact h2
        have hArgs186 :
            ((b186CbdExitSArgs (BitVec.ofNat 64 rNat + 1#64) prfPtr ePtr16 zetaBase (BitVec.ofNat 64 rNat)).map
              (SymVal.eval (bases4 base (prfPtr + 64#64) (base + 10032#64) (base + 29960#64)))) =
            ((b186ValSArgs (BitVec.ofNat 64 rNat + 1#64) prfPtr ePtr16 (base + 10032#64)
                (base + 30032#64) zetaBase (BitVec.ofNat 64 rNat)).map (SymVal.eval (bases2 base 0#64))) := by
          have hX29 : base + 29960#64 + 72#64 = base + 30032#64 := by
            simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
          simp [b186CbdExitSArgs, b186ValSArgs, bases4, SymVal.eval, hX29]
        rw [hArgs186]
        refine Entails.trans ?_ (hCont stack2 hLen2 hPres2 hW2Cbd)
        rw [hPts8 p2 w2 sp2 hLenP2 hLenW2 hLenSp2']
        simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm

/-- Second half of one outer-loop iteration (`b186..b204 → b179 / b205`):
    Forward NTT Stages 1–5 + Layer 4 + Layer 2 + Barrett, writing `eHat[rNat]` at `[17424 + 512*rNat .. +512)`. -/
private theorem genKpV5_iter_ntt_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {base zetaBase : BitVec 64} {rs : RegEnv} {F : SepProp}
    {rNat : Nat} (hr : rNat = 0 ∨ rNat = 1 ∨ rNat = 2)
    {stack2 prfBytes : List (BitVec 8)}
    (hAb0 : ab 0 = base) (hLen2 : stack2.length = 29968)
    (hCst3e0Init : (stack2.drop 1504).take 16 = leBytes128 0x07060706030203020504050401000100#128)
    (hCst3d0Init : (stack2.drop 1520).take 16 = leBytes128 0x03020302030203020100010001000100#128)
    (hW2Cbd : ∀ k : Fin 32, (stack2.drop (10032 + 16 * k.1)).take 16 =
      leBytes128 (PolyVec128 (neonCbd2Poly16 prfBytes) k))
    (hCont : ∀ (stack' : List (BitVec 8)),
      stack'.length = 29968 →
      (∀ i, i < 29968 →
        ¬ (0x600 ≤ i ∧ i < 0x770) →
        ¬ (17424 + 512 * rNat ≤ i ∧ i < 17424 + 512 * rNat + 512) →
        stack'[i]? = stack2[i]?) →
      (stack'.drop (17424 + 512 * rNat)).take 512 =
        poly16VecBytes (neonPolyNttBinomial16 (neonCbd2Poly16 prfBytes)) →
      (ptsTo base .full stack' ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ F) ⊢
        if rNat < 2 then
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost 179
            (((b179ValSArgs (base + BitVec.ofNat 64 (27888 + 128 * (rNat + 1)))
                (base + BitVec.ofNat 64 (17440 + 512 * (rNat + 1)))
                (base + 10032#64) (base + 30032#64) zetaBase 0).set 19
              (.val (.int .w64 (BitVec.ofNat 64 (rNat + 1))))).map (SymVal.eval (bases2 base 0#64)))
            rs
        else
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost 205
            [.int .w64 (base + 30032#64)] rs) :
    (ptsTo base .full stack2 ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost 186
        ((b186ValSArgs (BitVec.ofNat 64 rNat + 1#64)
            (base + BitVec.ofNat 64 (27888 + 128 * rNat))
            (base + BitVec.ofNat 64 (17440 + 512 * rNat))
            (base + 10032#64) (base + 30032#64) zetaBase (BitVec.ofNat 64 rNat)).map
          (SymVal.eval (bases2 base 0#64)))
        rs := by
  let prfOff := 27888 + 128 * rNat
  let eOff := 17424 + 512 * rNat
  let prfPtr := base + BitVec.ofNat 64 prfOff
  let ePtr := base + BitVec.ofNat 64 eOff
  let ePtr16 := base + BitVec.ofNat 64 (17440 + 512 * rNat)
  have hE16 : ePtr + 16#64 = ePtr16 := by
    simp only [ePtr, ePtr16, eOff, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 17424 + 512 * rNat + 16 = 17440 + 512 * rNat by omega]
  have hr2 : rNat ≤ 2 := by rcases hr with rfl | rfl | rfl <;> omega
  have hRNext : BitVec.ofNat 64 rNat + 1#64 = BitVec.ofNat 64 (rNat + 1) := by
    rcases hr with rfl | rfl | rfl <;> rfl
  let stack2_18960 := stack2.take 18960
  have hLen18960 : stack2_18960.length = 18960 := by simp [stack2_18960, hLen2]
  let s0 := Decaps768InvNttPure.Vec32.ofFn fun i => chunks16 stack2_18960 (627 + i.1)
  let s1 := hwFwdStage1 s0
  let s2 := hwFwdStage2 s1
  let s3 := hwFwdStage3 s2
  have hs0Eq : ∀ i : Fin 32, chunks16 stack2_18960 (627 + i.1) = PolyVec128 (neonCbd2Poly16 prfBytes) i := by
    intro i
    have hSlice : (stack2_18960.drop (16 * (627 + i.1))).take 16 = (stack2.drop (10032 + 16 * i.1)).take 16 := by
      have hOffEq : 16 * (627 + i.1) = 10032 + 16 * i.1 := by omega
      rw [hOffEq]
      exact drop_take_eq_of_forall_getElem? (by omega) (by omega) fun j hj1 hj2 => by
        simp [stack2_18960, show j < 18960 by omega]
    have hL : leBytes128 (chunks16 stack2_18960 (627 + i.1)) =
        leBytes128 (PolyVec128 (neonCbd2Poly16 prfBytes) i) := by
      rw [chunks16, AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), hSlice, hW2Cbd i]
    have hW := congrArg (fun bs => word128OfBytesLE bs 0) hL
    simpa [AtomSep.Pure.word128OfBytesLE_leBytes128] using hW
  have hReachNtt1 :
      BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
        (fun out m' =>
          ∃ (fStack' : Nat → BitVec 128),
            (∀ k, k < 103 ∨ (119 ≤ k ∧ k < 1089) ∨
                  (1089 ≤ k ∧ k < 1185 ∧ ¬ (1089 + 32 * rNat ≤ k ∧ k < 1089 + 32 * rNat + 32)) →
              fStack' k = chunks16 stack2_18960 k) ∧
            (fStack' 108 = s2.v30 ∧ fStack' 110 = s3.v13 ∧ fStack' 111 = s3.v12 ∧
             fStack' 112 = s3.v21 ∧ fStack' 113 = s3.v20 ∧ fStack' 114 = s2.v27 ∧
             fStack' 116 = s2.v26 ∧ fStack' 117 = s2.v24 ∧ fStack' 118 = s2.v25) ∧
            (fStack' (1089 + 32 * rNat + 16) = s3.v16 ∧ fStack' (1089 + 32 * rNat + 17) = s3.v17) ∧
            out = .jump 192
              ((b192SArgs (BitVec.ofNat 64 rNat + 1#64) prfPtr ePtr16 (base + 10032#64)
                  (base + 30032#64) zetaBase (.ptr 1 0) s2 s3).map
                (SymVal.eval (bases2 base ePtr))) rs ∧
            SymBufsMatch [{ base := base, len := 18960, dq := .full, chunk16 := some fStack' }] m')
        186
        ((b186ValSArgs (BitVec.ofNat 64 rNat + 1#64) prfPtr ePtr16 (base + 10032#64)
            (base + 30032#64) zetaBase (BitVec.ofNat 64 rNat)).map (SymVal.eval (bases2 base 0#64)))
        rs [.init base .full stack2_18960] arm64BufRawSem := by
    refine ntt_b186_to_b192_ok hr hAb0
      (MlKemV5BufSim.symBufsMatch_cons
        (by simpa [hLen18960] using symBuf_matches_chunks16 base .full stack2_18960 (by omega))
        MlKemV5BufSim.symBufsMatch_nil) ?_
    intro _ _ _ _ fStack' m' hPresF hScrF hE2F hMF
    exact BufReachesAux.done _ _ _ _ ⟨fStack', hPresF, hScrF, hE2F, rfl, hMF⟩
  refine Entails.trans ?_
    (arm64WpPromotedBlock_of_bufReaches checkMem2Reg_genKp
      (F := ptsTo (base + 18960#64) .full (stack2.drop 18960) ∗
            ptsTo zetaBase .discarded zetaAtom.bytes ∗ F)
      (bufReaches_keptAllocaPlan hReachNtt1) ?_ (fun _ _ _ ⟨_, _, _, _, h, _⟩ => nomatch h))
  · rw [AtomSep.ptsTo_split_at (addr := base) (bs := stack2) (n := 18960) (by omega) (by omega)]
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm
  · intro nb3 nvs3 nrs3 m3 ⟨fStack3, hPresF3, hScrF3, hE2F3, hOut3, hM3⟩
    cases hOut3
    obtain ⟨c3, mNil3, rfl, hM3_0, hNil3⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hM3
    have := MlKemV5BufSim.symBufsMatch_nil_elim hNil3; subst this
    obtain ⟨bs3, rfl, hLenBs3, hChBs3⟩ := symBuf_matches_chunks16_elim hM3_0
    let stack3 := bs3 ++ stack2.drop 18960
    have hLen3 : stack3.length = 29968 := by simp [stack3, hLenBs3, hLen2]
    have hPres3 : ∀ i, i < 29968 →
        ¬ (0x600 ≤ i ∧ i < 0x770) → ¬ (eOff ≤ i ∧ i < eOff + 512) → stack3[i]? = stack2[i]? := by
      intro i hi h1 hE
      by_cases hLt : i < 18960
      · have hK : i / 16 < 103 ∨ (119 ≤ i / 16 ∧ i / 16 < 1089) ∨
            (1089 ≤ i / 16 ∧ i / 16 < 1185 ∧ ¬ (1089 + 32 * rNat ≤ i / 16 ∧ i / 16 < 1089 + 32 * rNat + 32)) := by
          omega
        have hEq16 : (bs3.drop (16 * (i / 16))).take 16 = (stack2_18960.drop (16 * (i / 16))).take 16 := by
          rw [hChBs3 (i / 16) (by omega), hPresF3 (i / 16) hK, chunks16,
            AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
        have hBi := getElem?_eq_of_drop_take_eq (i := i) hEq16 (by omega) (by omega)
        simp only [stack3, List.getElem?_append_left (by omega : i < bs3.length), hBi,
          stack2_18960, List.getElem?_take, hLt, ↓reduceIte]
      · simp only [stack3, List.getElem?_append_right (by omega : bs3.length ≤ i),
          hLenBs3, List.getElem?_drop, show 18960 + (i - 18960) = i by omega]
    have hJoin3 :
        (interpBufMem arm64V4Arch.logic [.init base .full bs3] ∗
         ptsTo (base + 18960#64) .full (stack2.drop 18960) ∗
         ptsTo zetaBase .discarded zetaAtom.bytes ∗ F) ⊢
        (ptsTo base .full stack3 ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ F) := by
      have hApp : ptsTo base .full stack3 =
          (ptsTo base .full bs3 ∗ ptsTo (base + 18960#64) .full (stack2.drop 18960)) := by
        simpa [stack3, hLenBs3] using
          AtomSep.ptsTo_append (addr := base) (dq := .full) (bs1 := bs3) (bs2 := stack2.drop 18960)
            (by rw [hLenBs3, List.length_drop, hLen2]; omega)
      rw [hApp]; simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm
    refine Entails.trans hJoin3 ?_
    let bs0 := stack3.take 2256
    let mid := (stack3.drop 2256).take (eOff - 2256)
    let eSlice := (stack3.drop eOff).take 512
    let tail := stack3.drop (eOff + 512)
    have hLenBs0 : bs0.length = 2256 := by simp [bs0, hLen3]
    have hLenMid : mid.length = eOff - 2256 := by simp [mid, hLen3]; omega
    have hLenE : eSlice.length = 512 := by simp [eSlice, hLen3]; omega
    have hLenTail : tail.length = 29968 - (eOff + 512) := by simp [tail, hLen3]
    have hStack3Split : stack3 = bs0 ++ mid ++ eSlice ++ tail := by
      have hTD : ∀ (l : List (BitVec 8)) (a b : Nat), a ≤ b → b ≤ l.length →
          l.take a ++ (l.drop a).take (b - a) = l.take b := by
        intro l a b hab hb
        rw [← List.take_append_drop a (l.take b), List.take_take, Nat.min_eq_left hab, List.drop_take]
      have h1 := hTD stack3 2256 eOff (by omega) (by omega)
      have h2 := hTD stack3 eOff (eOff + 512) (by omega) (by omega)
      calc stack3
          = stack3.take (eOff + 512) ++ tail := (List.take_append_drop _ _).symm
        _ = (stack3.take eOff ++ eSlice) ++ tail := by rw [← h2]; simp [eSlice]
        _ = ((bs0 ++ mid) ++ eSlice) ++ tail := by rw [← h1]
        _ = bs0 ++ mid ++ eSlice ++ tail := by simp [List.append_assoc]
    have hPts4 : ∀ (eCur : List (BitVec 8)), eCur.length = 512 →
        ptsTo base .full (bs0 ++ mid ++ eCur ++ tail) =
          (ptsTo base .full bs0 ∗ ptsTo (base + 2256#64) .full mid ∗
           ptsTo ePtr .full eCur ∗ ptsTo (base + BitVec.ofNat 64 (eOff + 512)) .full tail) := by
      intro eCur heCur
      simp only [List.append_assoc]
      rw [AtomSep.ptsTo_append (by simp [hLenBs0, hLenMid, heCur, hLenTail]; omega),
          AtomSep.ptsTo_append (by simp [hLenMid, heCur, hLenTail]; omega),
          AtomSep.ptsTo_append (by simp [heCur, hLenTail]; omega)]
      simp only [hLenBs0, hLenMid, heCur]
      have ha1 : base + BitVec.ofNat 64 2256 + BitVec.ofNat 64 (eOff - 2256) = ePtr := by
        simp only [ePtr, BitVec.add_assoc, ← BitVec.ofNat_add, show 2256 + (eOff - 2256) = eOff by omega]
      have ha2 : ePtr + BitVec.ofNat 64 512 = base + BitVec.ofNat 64 (eOff + 512) := by
        simp only [ePtr, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [ha1, ha2]
    have hCst3e0 : (bs0.drop 1504).take 16 = leBytes128 0x07060706030203020504050401000100#128 := by
      rw [← hCst3e0Init]
      exact drop_take_eq_of_forall_getElem? (by omega) (by omega) fun i hi1 hi2 => by
        simp only [bs0, List.getElem?_take, show i < 2256 by omega, ↓reduceIte]
        exact hPres3 i (by omega) (by omega) (by omega)
    have hCst3d0 : (bs0.drop 1520).take 16 = leBytes128 0x03020302030203020100010001000100#128 := by
      rw [← hCst3d0Init]
      exact drop_take_eq_of_forall_getElem? (by omega) (by omega) fun i hi1 hi2 => by
        simp only [bs0, List.getElem?_take, show i < 2256 by omega, ↓reduceIte]
        exact hPres3 i (by omega) (by omega) (by omega)
    have hBs0Chunk : ∀ k, k < 141 → (bs0.drop (16 * k)).take 16 = leBytes128 (fStack3 k) := by
      intro k hk
      rw [← hChBs3 k (by omega)]
      exact drop_take_eq_of_forall_getElem? (by omega) (by omega) fun i hi1 hi2 => by
        simp [bs0, stack3, List.getElem?_append_left (by omega : i < bs3.length), show i < 2256 by omega]
    have hBuf0Ntt :
        (bs0.drop 1520).take 16 = leBytes128 0x03020302030203020100010001000100#128 ∧
        (bs0.drop 1728).take 16 = leBytes128 s2.v30 ∧ (bs0.drop 1760).take 16 = leBytes128 s3.v13 ∧
        (bs0.drop 1776).take 16 = leBytes128 s3.v12 ∧ (bs0.drop 1792).take 16 = leBytes128 s3.v21 ∧
        (bs0.drop 1808).take 16 = leBytes128 s3.v20 ∧ (bs0.drop 1824).take 16 = leBytes128 s2.v27 ∧
        (bs0.drop 1856).take 16 = leBytes128 s2.v26 ∧ (bs0.drop 1872).take 16 = leBytes128 s2.v24 ∧
        (bs0.drop 1888).take 16 = leBytes128 s2.v25 := by
      refine ⟨hCst3d0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [hScrF3.1] using hBs0Chunk 108 (by omega)
      · simpa [hScrF3.2.1] using hBs0Chunk 110 (by omega)
      · simpa [hScrF3.2.2.1] using hBs0Chunk 111 (by omega)
      · simpa [hScrF3.2.2.2.1] using hBs0Chunk 112 (by omega)
      · simpa [hScrF3.2.2.2.2.1] using hBs0Chunk 113 (by omega)
      · simpa [hScrF3.2.2.2.2.2.1] using hBs0Chunk 114 (by omega)
      · simpa [hScrF3.2.2.2.2.2.2.1] using hBs0Chunk 116 (by omega)
      · simpa [hScrF3.2.2.2.2.2.2.2.1] using hBs0Chunk 117 (by omega)
      · simpa [hScrF3.2.2.2.2.2.2.2.2] using hBs0Chunk 118 (by omega)
    have hESliceChunk : ∀ j < 32, chunks16 eSlice j = fStack3 (1089 + 32 * rNat + j) := by
      intro j hj
      have hSl : (eSlice.drop (16 * j)).take 16 = (bs3.drop (16 * (1089 + 32 * rNat + j))).take 16 := by
        have hEPos : eSlice = (bs3.drop eOff).take 512 := by
          simp only [eSlice, stack3]
          rw [List.drop_append_of_le_length (by omega),
              List.take_append_of_le_length (by rw [List.length_drop]; omega)]
        rw [hEPos, List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
        congr 2; omega
      have hL : leBytes128 (chunks16 eSlice j) = leBytes128 (fStack3 (1089 + 32 * rNat + j)) := by
        rw [chunks16, AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), hSl,
          hChBs3 (1089 + 32 * rNat + j) (by omega)]
      have hW := congrArg (fun bs => word128OfBytesLE bs 0) hL
      simpa [AtomSep.Pure.word128OfBytesLE_leBytes128] using hW
    -- `b192..b198 → b199`
    let s5 := hwFwdStage5 (hwFwdStage4 s3)
    have hReachNtt2 :
        BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
          (fun out m' =>
            ∃ cE,
              out = .jump 199
                ((b199PolySArgs (BitVec.ofNat 64 rNat + 1#64) prfPtr ePtr16 (base + 10032#64)
                    (base + 30032#64) ePtr 0).map (SymVal.eval (bases2 ePtr zetaBase))) rs ∧
              m' = [.init base .full bs0, cE] ∧
              SymBuf.Matches (sbPoly512 ePtr fun k => if h : k < 32 then s5.get ⟨k, h⟩ else chunks16 eSlice k) cE)
          192
          ((b192SArgs (BitVec.ofNat 64 rNat + 1#64) prfPtr ePtr16 (base + 10032#64)
              (base + 30032#64) zetaBase (.ptr 1 0) s2 s3).map (SymVal.eval (bases2 base ePtr)))
          rs [.init base .full bs0, .init ePtr .full eSlice] arm64BufRawSem := by
      refine ntt_b192_to_b199_ok (fE := chunks16 eSlice) hAb0 hE16 hLenBs0 hBuf0Ntt
        ⟨by rw [hESliceChunk 16 (by omega), hE2F3.1], by rw [hESliceChunk 17 (by omega), hE2F3.2]⟩
        (MlKemV5BufSim.symBufsMatch_cons
          ⟨bs0, rfl, hLenBs0, show (2256 : Nat) ≤ 2 ^ 64 by decide, (fun _ h => by cases h; rfl),
            (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
          (MlKemV5BufSim.symBufsMatch_cons
            (by simpa [sbPoly512, hLenE] using symBuf_matches_chunks16 ePtr .full eSlice (by omega))
            MlKemV5BufSim.symBufsMatch_nil)) ?_
      intro _ cE hME
      exact BufReachesAux.done _ _ _ _ ⟨cE, rfl, rfl, hME⟩
    let F_loop := ptsTo (base + 2256#64) .full mid ∗
        ptsTo (base + BitVec.ofNat 64 (eOff + 512)) .full tail ∗ F
    refine Entails.trans ?_
      (arm64WpPromotedBlock_of_bufReaches checkMem2Reg_genKp
        (F := ptsTo zetaBase .discarded zetaAtom.bytes ∗ F_loop)
        (bufReaches_keptAllocaPlan hReachNtt2) ?_ (fun _ _ _ ⟨_, h, _, _⟩ => nomatch h))
    · rw [hStack3Split, hPts4 eSlice hLenE]
      simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, F_loop]; sep_perm
    · intro nb4 nvs4 nrs4 m4 ⟨cE4, hOut4, hM4Eq, hME4⟩
      cases hOut4; subst hM4Eq
      let f5 : Nat → BitVec 128 := fun k => if h : k < 32 then s5.get ⟨k, h⟩ else chunks16 eSlice k
      have hReach199 :
          BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
            (fun out m' =>
              ∃ (f6 : Nat → BitVec 128),
                (∀ c, c < 16 →
                  (f6 (2 * c), f6 (2 * c + 1)) =
                    Decaps768ReencNoiseNttPure.hwFwdLayer4Pair (f5 (2 * c)) (f5 (2 * c + 1))
                      (Decaps768ReencNoiseNttPure.hwZetaTblFwd4 c)) ∧
                out = .jump 200
                  ((b200PolySArgs (BitVec.ofNat 64 rNat + 1#64) prfPtr ePtr16 (base + 10032#64)
                      (base + 30032#64) ePtr).map (SymVal.eval (bases2 ePtr zetaBase))) rs ∧
                SymBufsMatch (sbufsPolyZeta ePtr zetaBase f6) m')
            199
            ((b199PolySArgs (BitVec.ofNat 64 rNat + 1#64) prfPtr ePtr16 (base + 10032#64)
                (base + 30032#64) ePtr 0).map (SymVal.eval (bases2 ePtr zetaBase)))
            rs [cE4, .init zetaBase .discarded zetaAtom.bytes] arm64BufRawSem := by
        refine b199_loop_ok
          (MlKemV5BufSim.symBufsMatch_cons hME4
            (MlKemV5BufSim.symBufsMatch_cons
              ⟨zetaAtom.bytes, rfl, rfl, by dsimp [sbufsPolyZeta, sbZeta]; decide, (fun _ h => by cases h; rfl),
                (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
              MlKemV5BufSim.symBufsMatch_nil)) ?_
        intro f6 m' hF6 hM'
        exact BufReachesAux.done _ _ _ _ ⟨f6, hF6, rfl, hM'⟩
      refine Entails.trans ?_
        (arm64WpPromotedBlock_of_bufReaches checkMem2Reg_genKp
          (F := ptsTo base .full bs0 ∗ F_loop)
          (bufReaches_keptAllocaPlan hReach199) ?_ (fun _ _ _ ⟨_, _, h, _⟩ => nomatch h))
      · simp only [interpBufMem_arm64_cons, interpBufCell_arm64_init, interpBufMem_arm64_nil]; sep_perm
      · intro nb5 nvs5 nrs5 m5 ⟨f6, hF6, hOut5, hM5⟩
        cases hOut5
        obtain ⟨cE5, mZ5, rfl, hME5, hMZ5⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hM5
        obtain ⟨cZ5, mNil5, rfl, hMCZ5, hNil5⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hMZ5
        have := MlKemV5BufSim.symBufsMatch_nil_elim hNil5; subst this
        have hcZ5 : cZ5 = .init zetaBase .discarded zetaAtom.bytes := by
          rcases hMCZ5 with ⟨bs', hC, _, _, hConst, _, _, _⟩
          have := hConst zetaAtom.bytes rfl; subst this; exact hC
        subst hcZ5
        have hReach200 :
            BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
              (fun out m' =>
                out = .jump 201
                  ((b201PolySArgs (BitVec.ofNat 64 rNat + 1#64) prfPtr ePtr16 (base + 10032#64)
                      (base + 30032#64) ePtr 0).map (SymVal.eval (bases2 ePtr zetaBase))) rs ∧
                m' = [.init base .full bs0])
              200
              ((b200PolySArgs (BitVec.ofNat 64 rNat + 1#64) prfPtr ePtr16 (base + 10032#64)
                  (base + 30032#64) ePtr).map (SymVal.eval (bases2 ePtr zetaBase)))
              rs [.init base .full bs0] arm64BufRawSem :=
          b200_step_ok hAb0 hE16 hLenBs0 hCst3e0 (BufReachesAux.done _ _ _ _ ⟨rfl, rfl⟩)
        refine Entails.trans ?_
          (arm64WpPromotedBlock_of_bufReaches checkMem2Reg_genKp
            (F := interpBufCell arm64V4Arch.logic cE5 ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ F_loop)
            (bufReaches_keptAllocaPlan hReach200) ?_ (fun _ _ _ h => nomatch h.1))
        · simp only [interpBufMem_arm64_cons, interpBufCell_arm64_init, interpBufMem_arm64_nil]; sep_perm
        · intro nb6 nvs6 nrs6 m6 ⟨hOut6, hM6Eq⟩
          cases hOut6; subst hM6Eq
          have hReach201 :
              BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
                (fun out m' =>
                  ∃ (f7 : Nat → BitVec 128),
                    (∀ c, c < 16 →
                      (f7 (2 * c), f7 (2 * c + 1)) =
                        Decaps768ReencNoiseNttPure.hwFwdLayer2Pair (f6 (2 * c)) (f6 (2 * c + 1))
                          (Decaps768ReencNoiseNttPure.hwZetaTblFwd2 c)) ∧
                    out = .jump 202
                      ((b202ExitSArgs (BitVec.ofNat 64 rNat + 1#64) prfPtr ePtr16 (base + 10032#64)
                          (base + 30032#64) ePtr).map (SymVal.eval (bases2 ePtr zetaBase))) rs ∧
                    SymBufsMatch (sbufsPolyZeta ePtr zetaBase f7) m')
                201
                ((b201PolySArgs (BitVec.ofNat 64 rNat + 1#64) prfPtr ePtr16 (base + 10032#64)
                    (base + 30032#64) ePtr 0).map (SymVal.eval (bases2 ePtr zetaBase)))
                rs [cE5, .init zetaBase .discarded zetaAtom.bytes] arm64BufRawSem := by
            refine b201_loop_ok
              (MlKemV5BufSim.symBufsMatch_cons hME5
                (MlKemV5BufSim.symBufsMatch_cons
                  ⟨zetaAtom.bytes, rfl, rfl, by dsimp [sbufsPolyZeta, sbZeta]; decide, (fun _ h => by cases h; rfl),
                    (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
                  MlKemV5BufSim.symBufsMatch_nil)) ?_
            intro f7 m' hF7 hM'
            exact BufReachesAux.done _ _ _ _ ⟨f7, hF7, rfl, hM'⟩
          refine Entails.trans ?_
            (arm64WpPromotedBlock_of_bufReaches checkMem2Reg_genKp
              (F := ptsTo base .full bs0 ∗ F_loop)
              (bufReaches_keptAllocaPlan hReach201) ?_ (fun _ _ _ ⟨_, _, h, _⟩ => nomatch h))
          · simp only [interpBufMem_arm64_cons, interpBufCell_arm64_init, interpBufMem_arm64_nil]; sep_perm
          · intro nb7 nvs7 nrs7 m7 ⟨f7, hF7, hOut7, hM7⟩
            cases hOut7
            obtain ⟨cE7, mZ7, rfl, hME7, hMZ7⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hM7
            obtain ⟨cZ7, mNil7, rfl, hMCZ7, hNil7⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hMZ7
            have := MlKemV5BufSim.symBufsMatch_nil_elim hNil7; subst this
            have hcZ7 : cZ7 = .init zetaBase .discarded zetaAtom.bytes := by
              rcases hMCZ7 with ⟨bs', hC, _, _, hConst, _, _, _⟩
              have := hConst zetaAtom.bytes rfl; subst this; exact hC
            subst hcZ7
            have hArgs202 :
                ((b202ExitSArgs (BitVec.ofNat 64 rNat + 1#64) prfPtr ePtr16 (base + 10032#64)
                    (base + 30032#64) ePtr).map (SymVal.eval (bases2 ePtr zetaBase))) =
                ((b202PolySArgs (BitVec.ofNat 64 rNat + 1#64) prfPtr ePtr16 (base + 10032#64)
                    (base + 30032#64) zetaBase).map (SymVal.eval (bases2 ePtr 0#64))) := by
              simp [b202ExitSArgs, b202PolySArgs, bases2, SymVal.eval]
            rw [hArgs202]
            have hReach202 :
                BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
                  (fun out m' =>
                    SymBufsMatch [sbPoly512 ePtr fun k => simdBarrett8h (f7 k)] m' ∧
                    out =
                      if (!(BitVec.ofNat 64 rNat + 1#64 - 3#64 == 0#64)) then
                        .jump 179
                          (((b179ValSArgs (prfPtr + 128#64) (ePtr16 + 512#64) (base + 10032#64)
                              (base + 30032#64) zetaBase 0).set 19
                            (.val (.int .w64 (BitVec.ofNat 64 rNat + 1#64)))).map
                            (SymVal.eval (bases2 ePtr 0#64))) rs
                      else .jump 205 [.int .w64 (base + 30032#64)] rs)
                  202
                  ((b202PolySArgs (BitVec.ofNat 64 rNat + 1#64) prfPtr ePtr16 (base + 10032#64)
                      (base + 30032#64) zetaBase).map (SymVal.eval (bases2 ePtr 0#64)))
                  rs [cE7] arm64BufRawSem := by
              refine b202_to_b204_ok
                (MlKemV5BufSim.symBufsMatch_cons hME7 MlKemV5BufSim.symBufsMatch_nil) ?_
              intro m' hM'
              split <;> exact BufReachesAux.done _ _ _ _ ⟨hM', by simp_all⟩
            refine Entails.trans ?_
              (arm64WpPromotedBlock_of_bufReaches checkMem2Reg_genKp
                (F := ptsTo base .full bs0 ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ F_loop)
                (bufReaches_keptAllocaPlan hReach202) ?_ (fun _ _ _ ⟨_, h⟩ => by split at h <;> cases h))
            · simp only [interpBufMem_arm64_cons, interpBufCell_arm64_init, interpBufMem_arm64_nil]; sep_perm
            · intro nb8 nvs8 nrs8 m8 ⟨hM8, hOut8⟩
              obtain ⟨cE8, mNil8, rfl, hME8, hNil8⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hM8
              have := MlKemV5BufSim.symBufsMatch_nil_elim hNil8; subst this
              obtain ⟨eOut, rfl, hLenEOut, hChEOut⟩ := symBuf_matches_chunks16_elim hME8
              have hCbdSize : (neonCbd2Poly16 prfBytes).size = 256 := FromSeedCbdPure.neonCbd2Poly16_size prfBytes
              have hf5Eq : ∀ k : Fin 32, f5 k.1 =
                  Decaps768ReencNoiseNttPure.hwFwdStages1To5Vecs (PolyVec128 (neonCbd2Poly16 prfBytes)) k := by
                intro k
                simp only [f5, k.2, ↓reduceDIte]
                exact vec32_get_congr_stages1To5 hs0Eq k
              have hFull := Decaps768ReencNoiseNttPure.hwFwdNttBinomialFull_polyVec128
                hCbdSize (v6 := fun i => f6 i.1) (v7 := fun i => f7 i.1)
                (fun c hc => by
                  simpa [hf5Eq ⟨2 * c, by omega⟩, hf5Eq ⟨2 * c + 1, by omega⟩] using hF6 c hc)
                (fun c hc => hF7 c hc)
              have hEOutEq : eOut = poly16VecBytes (neonPolyNttBinomial16 (neonCbd2Poly16 prfBytes)) := by
                refine poly16VecBytes_eq_of_chunks16 hLenEOut fun k => ?_
                rw [hChEOut k.1 (by omega), ← Decaps768InvNttPure.hwBarrett8h_eq]
                have hBar : Decaps768InvNttPure.hwBarrett8h (f7 k.1) =
                    (Decaps768InvNttPure.hwStage8Barrett (Decaps768InvNttPure.Vec32.ofFn fun i => f7 i.1)).get k := by
                  rcases k with ⟨kn, hkn⟩; interval_cases kn <;> rfl
                rw [hBar, hFull]
              let stack' := bs0 ++ mid ++ eOut ++ tail
              have hLen' : stack'.length = 29968 := by
                simp [stack', hLenBs0, hLenMid, hLenEOut, hLenTail]; omega
              have hESlice' : (stack'.drop eOff).take 512 =
                  poly16VecBytes (neonPolyNttBinomial16 (neonCbd2Poly16 prfBytes)) := by
                have hPref : (bs0 ++ mid).length = eOff := by simp [hLenBs0, hLenMid]; omega
                simp only [stack', List.append_assoc]
                rw [← List.append_assoc bs0 mid, List.drop_left' hPref, List.take_left' hLenEOut, hEOutEq]
              have hPres' : ∀ i, i < 29968 →
                  ¬ (0x600 ≤ i ∧ i < 0x770) → ¬ (eOff ≤ i ∧ i < eOff + 512) → stack'[i]? = stack2[i]? := by
                intro i hi h1 hE
                rw [← hPres3 i hi h1 hE]
                have hPref : (bs0 ++ mid).length = eOff := by simp [hLenBs0, hLenMid]; omega
                conv_rhs => rw [hStack3Split]
                simp only [stack', List.append_assoc]
                rw [← List.append_assoc bs0 mid, ← List.append_assoc bs0 mid]
                by_cases hLt : i < eOff
                · rw [List.getElem?_append_left (l₁ := bs0 ++ mid) (by omega),
                      List.getElem?_append_left (l₁ := bs0 ++ mid) (by omega)]
                · rw [List.getElem?_append_right (l₁ := bs0 ++ mid) (by omega),
                      List.getElem?_append_right (l₁ := bs0 ++ mid) (by omega), hPref]
                  rw [List.getElem?_append_right (l₁ := eOut) (by omega),
                      List.getElem?_append_right (l₁ := eSlice) (by omega), hLenEOut, hLenE]
              refine Entails.trans
                (Q := ptsTo base .full stack' ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ F) ?_ ?_
              · rw [hPts4 eOut hLenEOut]; simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, F_loop]; sep_perm
              · have hDone := hCont stack' hLen' hPres' hESlice'
                rcases hr with rfl | rfl | rfl
                · simp only [show ((!BitVec.ofNat 64 0 + 1#64 - 3#64 == 0#64) = true) by decide, ↓reduceIte] at hOut8
                  cases hOut8
                  simp only [show (0 : Nat) < 2 by decide, ↓reduceIte] at hDone
                  have hArgsNext :
                      (((b179ValSArgs (prfPtr + 128#64) (ePtr16 + 512#64) (base + 10032#64)
                          (base + 30032#64) zetaBase 0).set 19
                        (.val (.int .w64 (BitVec.ofNat 64 0 + 1#64)))).map (SymVal.eval (bases2 ePtr 0#64))) =
                      (((b179ValSArgs (base + BitVec.ofNat 64 (27888 + 128 * 1))
                          (base + BitVec.ofNat 64 (17440 + 512 * 1)) (base + 10032#64)
                          (base + 30032#64) zetaBase 0).set 19
                        (.val (.int .w64 (BitVec.ofNat 64 1)))).map (SymVal.eval (bases2 base 0#64))) := by
                    have hP : prfPtr + 128#64 = base + BitVec.ofNat 64 (27888 + 128 * 1) := by
                      simp only [prfPtr, prfOff, BitVec.add_assoc, ← BitVec.ofNat_add]
                    have hE : ePtr16 + 512#64 = base + BitVec.ofNat 64 (17440 + 512 * 1) := by
                      simp only [ePtr16, BitVec.add_assoc, ← BitVec.ofNat_add]
                    simp only [b179ValSArgs, List.set, List.map, SymVal.eval, hP, hE, hRNext]
                  rw [hArgsNext]; exact hDone
                · simp only [show ((!BitVec.ofNat 64 1 + 1#64 - 3#64 == 0#64) = true) by decide, ↓reduceIte] at hOut8
                  cases hOut8
                  simp only [show (1 : Nat) < 2 by decide, ↓reduceIte] at hDone
                  have hArgsNext :
                      (((b179ValSArgs (prfPtr + 128#64) (ePtr16 + 512#64) (base + 10032#64)
                          (base + 30032#64) zetaBase 0).set 19
                        (.val (.int .w64 (BitVec.ofNat 64 1 + 1#64)))).map (SymVal.eval (bases2 ePtr 0#64))) =
                      (((b179ValSArgs (base + BitVec.ofNat 64 (27888 + 128 * 2))
                          (base + BitVec.ofNat 64 (17440 + 512 * 2)) (base + 10032#64)
                          (base + 30032#64) zetaBase 0).set 19
                        (.val (.int .w64 (BitVec.ofNat 64 2)))).map (SymVal.eval (bases2 base 0#64))) := by
                    have hP : prfPtr + 128#64 = base + BitVec.ofNat 64 (27888 + 128 * 2) := by
                      simp only [prfPtr, prfOff, BitVec.add_assoc, ← BitVec.ofNat_add]
                    have hE : ePtr16 + 512#64 = base + BitVec.ofNat 64 (17440 + 512 * 2) := by
                      simp only [ePtr16, BitVec.add_assoc, ← BitVec.ofNat_add]
                    simp only [b179ValSArgs, List.set, List.map, SymVal.eval, hP, hE, hRNext]
                  rw [hArgsNext]; exact hDone
                · simp only [show ¬ ((!BitVec.ofNat 64 2 + 1#64 - 3#64 == 0#64) = true) by decide] at hOut8
                  cases hOut8
                  simp only [show ¬ ((2 : Nat) < 2) by decide, ↓reduceIte] at hDone
                  exact hDone

/-- Single outer-loop iteration `rNat ∈ {0, 1, 2}` (`b179..b204 → b179 / b205`) in `arm64WpPromotedBlock`. -/
private theorem genKpV5_loopIter_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {base zetaBase : BitVec 64} {rs : RegEnv} {F : SepProp}
    {rNat : Nat} (hr : rNat = 0 ∨ rNat = 1 ∨ rNat = 2)
    {stack prfBytes : List (BitVec 8)}
    (hAb0 : ab 0 = base) (hLen : stack.length = 29968) (hCsts : StackHasCbd2Csts stack)
    (hPrfLen : prfBytes.length = 128)
    (hPrf : (stack.drop (27888 + 128 * rNat)).take 128 = prfBytes)
    (hCont : ∀ (stack' : List (BitVec 8)),
      stack'.length = 29968 →
      (∀ i, i < 29968 →
        ¬ (0x600 ≤ i ∧ i < 0x770) → ¬ (0x2730 ≤ i ∧ i < 0x2930) →
        ¬ (17424 + 512 * rNat ≤ i ∧ i < 17424 + 512 * rNat + 512) →
        ¬ (0x7508 ≤ i ∧ i < 0x7510) → stack'[i]? = stack[i]?) →
      (stack'.drop (17424 + 512 * rNat)).take 512 =
        poly16VecBytes (neonPolyNttBinomial16 (neonCbd2Poly16 prfBytes)) →
      (ptsTo base .full stack' ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ F) ⊢
        if rNat < 2 then
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost 179
            (((b179ValSArgs (base + BitVec.ofNat 64 (27888 + 128 * (rNat + 1)))
                (base + BitVec.ofNat 64 (17440 + 512 * (rNat + 1)))
                (base + 10032#64) (base + 30032#64) zetaBase 0).set 19
              (.val (.int .w64 (BitVec.ofNat 64 (rNat + 1))))).map (SymVal.eval (bases2 base 0#64)))
            rs
        else
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost 205
            [.int .w64 (base + 30032#64)] rs) :
    (ptsTo base .full stack ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost 179
        (((b179ValSArgs (base + BitVec.ofNat 64 (27888 + 128 * rNat))
            (base + BitVec.ofNat 64 (17440 + 512 * rNat))
            (base + 10032#64) (base + 30032#64) zetaBase 0).set 19
          (.val (.int .w64 (BitVec.ofNat 64 rNat)))).map (SymVal.eval (bases2 base 0#64)))
        rs := by
  refine genKpV5_iter_cbd_ok hr hAb0 hLen hCsts hPrfLen hPrf ?_
  intro stack2 hLen2 hPres2 hW2Cbd
  have hC3e0 : (stack2.drop 1504).take 16 = leBytes128 0x07060706030203020504050401000100#128 := by
    rw [← hCsts (1504, _) (by simp [cbd2CstEntries])]
    exact drop_take_eq_of_forall_getElem? (by omega) (by omega) fun i hi1 hi2 =>
      hPres2 i (by omega) (by omega) (by omega) (by omega)
  have hC3d0 : (stack2.drop 1520).take 16 = leBytes128 0x03020302030203020100010001000100#128 := by
    rw [← hCsts (1520, _) (by simp [cbd2CstEntries])]
    exact drop_take_eq_of_forall_getElem? (by omega) (by omega) fun i hi1 hi2 =>
      hPres2 i (by omega) (by omega) (by omega) (by omega)
  refine genKpV5_iter_ntt_ok hr hAb0 hLen2 hC3e0 hC3d0 hW2Cbd ?_
  intro stack' hLen' hPres' hE'
  exact hCont stack' hLen' (fun i hi h1 h2 h3 h4 => (hPres' i hi h1 h3).trans (hPres2 i hi h1 h2 h4)) hE'

/-- Full 3-polynomial loop `b179..b204 → b205` in `arm64WpPromotedBlock`: computes `eHat[0..2]`
    at `[0x4410..0x4a10)` from `prf0 ++ prf1 ++ prf2` at `[0x6cf0..0x6e70)`. -/
private theorem genKpV5_loop3_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {base zetaBase : BitVec 64} {rs : RegEnv} {F : SepProp}
    {stack prf0 prf1 prf2 : List (BitVec 8)}
    (hAb0 : ab 0 = base) (hLen : stack.length = 29968) (hCsts : StackHasCbd2Csts stack)
    (hP0Len : prf0.length = 128) (hP1Len : prf1.length = 128) (hP2Len : prf2.length = 128)
    (hP0 : (stack.drop 27888).take 128 = prf0)
    (hP1 : (stack.drop 28016).take 128 = prf1)
    (hP2 : (stack.drop 28144).take 128 = prf2)
    (hCont : ∀ (stack' : List (BitVec 8)),
      stack'.length = 29968 →
      (∀ i, i < 29968 →
        ¬ (0x600 ≤ i ∧ i < 0x770) →
        ¬ (0x2730 ≤ i ∧ i < 0x2930) →
        ¬ (0x4410 ≤ i ∧ i < 0x4a10) →
        ¬ (0x7508 ≤ i ∧ i < 0x7510) →
        stack'[i]? = stack[i]?) →
      (stack'.drop 0x4410).take 512 = poly16VecBytes (neonPolyNttBinomial16 (neonCbd2Poly16 prf0)) →
      (stack'.drop 0x4610).take 512 = poly16VecBytes (neonPolyNttBinomial16 (neonCbd2Poly16 prf1)) →
      (stack'.drop 0x4810).take 512 = poly16VecBytes (neonPolyNttBinomial16 (neonCbd2Poly16 prf2)) →
      (ptsTo base .full stack' ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost 205
          [.int .w64 (base + 30032#64)] rs) :
    (ptsTo base .full stack ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost 179
        ((b179ValSArgs (base + 27888#64) (base + 17440#64) (base + 10032#64) (base + 30032#64) zetaBase 0).map
          (SymVal.eval (bases2 base 0#64)))
        rs := by
  have hPresCsts : ∀ (s s' : List (BitVec 8)) (rN : Nat),
      s.length = 29968 → s'.length = 29968 → StackHasCbd2Csts s →
      (∀ i, i < 29968 → ¬ (0x600 ≤ i ∧ i < 0x770) → ¬ (0x2730 ≤ i ∧ i < 0x2930) →
        ¬ (17424 + 512 * rN ≤ i ∧ i < 17424 + 512 * rN + 512) → ¬ (0x7508 ≤ i ∧ i < 0x7510) → s'[i]? = s[i]?) →
      StackHasCbd2Csts s' := by
    intro s s' rN hs hs' hC hP p hp
    have hBnd := (cbd2CstEntries_mem_bounds hp).2
    rw [← hC p hp]
    exact drop_take_eq_of_forall_getElem? (by omega) (by omega) fun i hi1 hi2 =>
      hP i (by omega) (by omega) (by omega) (by omega) (by omega)
  have hArgs0 :
      ((b179ValSArgs (base + 27888#64) (base + 17440#64) (base + 10032#64) (base + 30032#64) zetaBase 0).map
        (SymVal.eval (bases2 base 0#64))) =
      (((b179ValSArgs (base + BitVec.ofNat 64 (27888 + 128 * 0))
          (base + BitVec.ofNat 64 (17440 + 512 * 0)) (base + 10032#64) (base + 30032#64) zetaBase 0).set 19
        (.val (.int .w64 (BitVec.ofNat 64 0)))).map (SymVal.eval (bases2 base 0#64))) := rfl
  rw [hArgs0]
  refine genKpV5_loopIter_ok (Or.inl rfl) hAb0 hLen hCsts hP0Len hP0 ?_
  intro s1 hLen1 hPres1 hE0
  simp only [show (0 : Nat) < 2 by decide, ↓reduceIte]
  have hCsts1 := hPresCsts stack s1 0 hLen hLen1 hCsts hPres1
  have hP1' : (s1.drop (27888 + 128 * 1)).take 128 = prf1 := by
    rw [← hP1]; exact drop_take_eq_of_forall_getElem? (by omega) (by omega) fun i hi1 hi2 =>
      hPres1 i (by omega) (by omega) (by omega) (by omega) (by omega)
  refine genKpV5_loopIter_ok (Or.inr (Or.inl rfl)) hAb0 hLen1 hCsts1 hP1Len hP1' ?_
  intro s2 hLen2 hPres2 hE1
  simp only [show (1 : Nat) < 2 by decide, ↓reduceIte]
  have hCsts2 := hPresCsts s1 s2 1 hLen1 hLen2 hCsts1 hPres2
  have hP2' : (s2.drop (27888 + 128 * 2)).take 128 = prf2 := by
    rw [← hP2]
    exact drop_take_eq_of_forall_getElem? (by omega) (by omega) fun i hi1 hi2 =>
      (hPres2 i (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        (hPres1 i (by omega) (by omega) (by omega) (by omega) (by omega))
  refine genKpV5_loopIter_ok (Or.inr (Or.inr rfl)) hAb0 hLen2 hCsts2 hP2Len hP2' ?_
  intro s3 hLen3 hPres3 hE2
  simp only [show ¬ ((2 : Nat) < 2) by decide, ↓reduceIte]
  have hPresAll : ∀ i, i < 29968 →
      ¬ (0x600 ≤ i ∧ i < 0x770) → ¬ (0x2730 ≤ i ∧ i < 0x2930) →
      ¬ (0x4410 ≤ i ∧ i < 0x4a10) → ¬ (0x7508 ≤ i ∧ i < 0x7510) → s3[i]? = stack[i]? := by
    intro i hi h1 h2 h3 h4
    exact (hPres3 i hi h1 h2 (by omega) h4).trans
      ((hPres2 i hi h1 h2 (by omega) h4).trans (hPres1 i hi h1 h2 (by omega) h4))
  have hE0' : (s3.drop 0x4410).take 512 = poly16VecBytes (neonPolyNttBinomial16 (neonCbd2Poly16 prf0)) := by
    rw [← hE0]
    exact drop_take_eq_of_forall_getElem? (by omega) (by omega) fun i hi1 hi2 =>
      (hPres3 i (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        (hPres2 i (by omega) (by omega) (by omega) (by omega) (by omega))
  have hE1' : (s3.drop 0x4610).take 512 = poly16VecBytes (neonPolyNttBinomial16 (neonCbd2Poly16 prf1)) := by
    rw [← hE1]
    exact drop_take_eq_of_forall_getElem? (by omega) (by omega) fun i hi1 hi2 =>
      hPres3 i (by omega) (by omega) (by omega) (by omega) (by omega)
  exact hCont s3 hLen3 hPresAll hE0' hE1' hE2

/-! ## 7. Part 1 (`b176..b178 → b179`): `memset`, `sigma‖3,4,5` Pack, `2× keccak2<136, 0x1f>`, & PRF Copy -/

private def blk176 : V4Block := mlkemV5GenKp_l1.blocks.getD 176 { params := [], ops := [], term := .unreachable }
private def blk177 : V4Block := mlkemV5GenKp_l1.blocks.getD 177 { params := [], ops := [], term := .unreachable }
private def blk178 : V4Block := mlkemV5GenKp_l1.blocks.getD 178 { params := [], ops := [], term := .unreachable }

private theorem blk176_eq : mlkemV5GenKp_l1.blocks[176]? = some blk176 := rfl
private theorem blk177_eq : mlkemV5GenKp_l1.blocks[177]? = some blk177 := rfl
private theorem blk178_eq : mlkemV5GenKp_l1.blocks[178]? = some blk178 := rfl

private theorem blk176_term : blk176.term = .br 177 [0, 76, 45, 96, 109, 39, 108] := rfl
private theorem blk177_term :
    blk177.term = .br 178 [81, 86, 20, 124, 44, 30, 26, 122, 8, 49, 120, 39, 28, 24, 63, 11, 46, 41, 17, 15, 6, 4, 2, 0, 91, 76, 71, 66, 61, 51, 22] := rfl
private theorem blk178_term :
    blk178.term = .br 179 [57, 56, 55, 54, 53, 52, 51, 50, 48, 47, 46, 45, 44, 39, 38, 37, 36, 35, 34, 33, 25, 32, 31, 30, 29, 28, 27] := rfl

private theorem promoteBlock_keptAllocaPlan_ops (n bid : Nat) (blk : V4Block) :
    (promoteBlock (keptAllocaPlan n) bid blk).ops = blk.ops.map .orig :=
  ProofLib.Core.V5.promoteOps_empty _ _

private theorem list_drop_map_split {α β : Type} (f : α → β) (l : List α) {a b : Nat} (hab : a ≤ b) :
    (l.drop a).map f = ((l.drop a).take (b - a)).map f ++ (l.drop b).map f := by
  rw [← List.map_append]; congr 1
  have hDrop : l.drop b = (l.drop a).drop (b - a) := by
    rw [List.drop_drop, show a + (b - a) = b by omega]
  rw [hDrop, List.take_append_drop]

private theorem envGet_map_eval (bases : Nat → BitVec 64) (senv : List SymVal) (i : VarId) :
    envGet (senv.map (SymVal.eval bases)) i = (symEnvGet senv i).eval bases := by
  simp only [envGet, symEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases senv[i]? <;> rfl

private theorem envGetList_map_eval (bases : Nat → BitVec 64) (senv : List SymVal) (vars : List VarId) :
    envGetList (senv.map (SymVal.eval bases)) vars = (vars.map (symEnvGet senv)).map (SymVal.eval bases) := by
  simp only [envGetList, List.map_map]
  congr 1; funext v; exact envGet_map_eval bases senv v

private theorem arm64WpFuncM_step_store_at
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {bases : Nat → BitVec 64} {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List SymVal} {w : MemW} {addrVar valVar : VarId}
    {addr : BitVec 64} {v : Val} {oldBs : List (BitVec 8)} {F : SepProp}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    (hAl : ∀ slot sv, genKpAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepMlKemOpsFast genKpSymMap genKpAllocaMap ops senv [] = some (senv', []))
    (hAddr : (symEnvGet senv' addrVar).eval bases = .int .w64 addr)
    (hVal : (symEnvGet senv' valVar).eval bases = v)
    (hOldLen : oldBs.length = w.bytes)
    (hCont : (F ∗ ptsTo addr .full (Val.encodeLE w v)) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (senv'.map (SymVal.eval bases)) regs k)) :
    (ptsTo addr .full oldBs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase
          (ops.map .orig ++ (.orig (.store w addrVar valVar) :: rest))
          (senv.map (SymVal.eval bases)) regs k) := by
  refine Entails.trans (Q := interpBufMem arm64V4Arch.logic [] ∗ (ptsTo addr .full oldBs ∗ F))
    (by simp only [interpBufMem_arm64_nil]; sep_perm) ?_
  refine arm64WpFuncM_of_stepMlKemOpsFast (fun _ _ h => by simp at h) genKpSymMap_ok hAl hStep
    MlKemV5BufSim.symBufsMatch_nil ?_
  intro m' hM'
  have := MlKemV5BufSim.symBufsMatch_nil_elim hM'; subst this
  refine Entails.trans (Q := ptsTo addr .full oldBs ∗ F)
    (by simp only [interpBufMem_arm64_nil]; sep_perm) ?_
  simp only [evalPromotedOps, envGet_map_eval, hAddr, hVal, Val.as64]
  exact ProofLib.Core.V5.wpFuncM_store_full (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg)
    (onExit := fun o _ => onExit o) hOldLen hCont

private theorem arm64WpFuncM_step_call_at
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {bases : Nat → BitVec 64} {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List SymVal} {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {args : List Val} (spec : V4CallSpec SepProp) {P F : SepProp}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    (hAl : ∀ slot sv, genKpAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepMlKemOpsFast genKpSymMap genKpAllocaMap ops senv [] = some (senv', []))
    (hArgs : (argVars.map (symEnvGet senv')).map (SymVal.eval bases) = args)
    (hCall : envCtx.calls sym cc spec)
    (hPre : P ⊢ spec.pre args ∗ F)
    (hCont : ∀ rets, (F ∗ spec.post args rets) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest
          (rets.reverse ++ senv'.map (SymVal.eval bases)) regs k)) :
    P ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase
          (ops.map .orig ++ (.orig (.call sym cc argVars) :: rest))
          (senv.map (SymVal.eval bases)) regs k) := by
  refine Entails.trans (Q := interpBufMem arm64V4Arch.logic [] ∗ P)
    (by simp only [interpBufMem_arm64_nil]; sep_perm) ?_
  refine arm64WpFuncM_of_stepMlKemOpsFast (fun _ _ h => by simp at h) genKpSymMap_ok hAl hStep
    MlKemV5BufSim.symBufsMatch_nil ?_
  intro m' hM'
  have := MlKemV5BufSim.symBufsMatch_nil_elim hM'; subst this
  refine Entails.trans (Q := P) (by simp only [interpBufMem_arm64_nil]; sep_perm) ?_
  simp only [evalPromotedOps, envGetList_map_eval, hArgs]
  exact arm64WpFuncM_call spec hCall hPre hCont

private def replaceSlice (stack : List (BitVec 8)) (a n : Nat) (rep : List (BitVec 8)) : List (BitVec 8) :=
  stack.take a ++ rep ++ stack.drop (a + n)

private theorem replaceSlice_length {stack rep : List (BitVec 8)} {a n : Nat}
    (hRep : rep.length = n) (hBnd : a + n ≤ stack.length) :
    (replaceSlice stack a n rep).length = stack.length := by
  simp [replaceSlice, hRep]; omega

private theorem replaceSlice_slice {stack rep : List (BitVec 8)} {a n : Nat}
    (hRep : rep.length = n) (hBnd : a + n ≤ stack.length) :
    ((replaceSlice stack a n rep).drop a).take n = rep := by
  have hTake : (stack.take a).length = a := by simp; omega
  simp only [replaceSlice, List.append_assoc]
  rw [List.drop_left' hTake, List.take_left' hRep]

private theorem replaceSlice_getElem?_outside {stack rep : List (BitVec 8)} {a n i : Nat}
    (hRep : rep.length = n) (hBnd : a + n ≤ stack.length) (hOut : ¬ (a ≤ i ∧ i < a + n)) :
    (replaceSlice stack a n rep)[i]? = stack[i]? := by
  have hTake : (stack.take a).length = a := by simp; omega
  simp only [replaceSlice, List.append_assoc]
  by_cases hLt : i < a
  · rw [List.getElem?_append_left (by omega), List.getElem?_take]; simp only [hLt, ↓reduceIte]
  · rw [List.getElem?_append_right (by omega), hTake,
        List.getElem?_append_right (by omega), hRep, List.getElem?_drop]
    congr 1; omega

private theorem ptsTo_split_slice {base : BitVec 64} {stack : List (BitVec 8)} {a n : Nat}
    (hBnd : a + n ≤ stack.length) (h64 : stack.length ≤ 2 ^ 64) :
    ptsTo base .full stack =
      (ptsTo base .full (stack.take a) ∗
       ptsTo (base + BitVec.ofNat 64 a) .full ((stack.drop a).take n) ∗
       ptsTo (base + BitVec.ofNat 64 (a + n)) .full (stack.drop (a + n))) := by
  have hEq : stack = stack.take a ++ ((stack.drop a).take n ++ stack.drop (a + n)) := by
    rw [← List.append_assoc]
    have h1 : stack.take a ++ (stack.drop a).take n = stack.take (a + n) := by
      rw [← List.take_append_drop a (stack.take (a + n)), List.take_take,
          Nat.min_eq_left (by omega), List.drop_take, show a + n - a = n by omega]
    rw [h1, List.take_append_drop]
  conv_lhs => rw [hEq]
  rw [AtomSep.ptsTo_append (by simp; omega), AtomSep.ptsTo_append (by simp; omega)]
  have hTa : (stack.take a).length = a := by simp; omega
  have hTn : ((stack.drop a).take n).length = n := by simp; omega
  rw [hTa, hTn, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem ptsTo_replaceSlice {base : BitVec 64} {stack rep : List (BitVec 8)} {a n : Nat}
    (hRep : rep.length = n) (hBnd : a + n ≤ stack.length) (h64 : stack.length ≤ 2 ^ 64) :
    ptsTo base .full (replaceSlice stack a n rep) =
      (ptsTo base .full (stack.take a) ∗
       ptsTo (base + BitVec.ofNat 64 a) .full rep ∗
       ptsTo (base + BitVec.ofNat 64 (a + n)) .full (stack.drop (a + n))) := by
  simp only [replaceSlice, List.append_assoc]
  rw [AtomSep.ptsTo_append (by simp [hRep]; omega), AtomSep.ptsTo_append (by simp [hRep]; omega)]
  have hTa : (stack.take a).length = a := by simp; omega
  rw [hTa, hRep, BitVec.add_assoc, ← BitVec.ofNat_add]

-- `b176` flat symbolic environments & `rfl` checks (zero nested `stepMlKemOpsFast` calls!)
private def b176Senv12 (zetaBase : BitVec 64) : List SymVal :=
  [.ptr 0 17424, .val (.int .w64 1040#64), .ptr 0 16384, .ptr 0 17424,
   .val (.int .w64 1040#64), .val (.int .w64 1536#64), .val (.int .w32 1536#32),
   .val (.int .w64 0#64), .val (.int .w32 0#32), .val (.int .w32 0#32),
   .val (.int .w32 0#32), .ptr 0 16384, .val (.int .w64 zetaBase), .ptr 0 30032]

private theorem b176_p0_run (zetaBase : BitVec 64) :
    stepMlKemOpsFast genKpSymMap genKpAllocaMap (blk176.ops.take 12)
      [.val (.int .w64 zetaBase), .ptr 0 30032] [] = some (b176Senv12 zetaBase, []) ∧
    [3, 7, 5].map (symEnvGet (b176Senv12 zetaBase)) =
      [.ptr 0 17424, .val (.int .w64 0#64), .val (.int .w64 1536#64)] := ⟨rfl, rfl⟩

private def sbSigmaRead (base : BitVec 64) (bs : List (BitVec 8)) (sLo sHi : BitVec 128) : SymBuf :=
  { base := base, len := 29968, dq := .full, constBytes := some bs, cache16 := [(29488, sLo), (29504, sHi)] }

private def b176Senv26 (zetaBase : BitVec 64) (r0 : Val) (sLo sHi : BitVec 128) : List SymVal :=
  [.val (.int .w8 3#8), .ptr 0 29584, .val (.int .w64 32#64), .ptr 0 8192,
   .val (.v128 sHi), .ptr 0 29504, .ptr 0 29552, .val (.int .w64 880#64),
   .val (.int .w64 3#64), .val (.int .w32 3#32), .val (.v128 sLo),
   .ptr 0 29488, .ptr 0 28672, .val r0] ++ b176Senv12 zetaBase

private theorem b176_p1_run (base zetaBase : BitVec 64) (bs : List (BitVec 8)) (r0 : Val) (sLo sHi : BitVec 128) :
    stepMlKemOpsFast genKpSymMap genKpAllocaMap ((blk176.ops.drop 13).take 13)
      (.val r0 :: b176Senv12 zetaBase) [sbSigmaRead base bs sLo sHi] =
    some (b176Senv26 zetaBase r0 sLo sHi, [sbSigmaRead base bs sLo sHi]) := by rfl

private def b176Senv31 (zetaBase : BitVec 64) (r0 : Val) (sLo sHi : BitVec 128) : List SymVal :=
  [.ptr 0 29552, .ptr 0 28672, .val (.int .w64 4#64), .val (.int .w32 4#32)] ++ b176Senv26 zetaBase r0 sLo sHi
private def b176Senv38 (zetaBase : BitVec 64) (r0 : Val) (sLo sHi : BitVec 128) : List SymVal :=
  [.ptr 0 29585, .val (.int .w64 33#64), .ptr 0 10032, .val (.int .w64 1840#64),
   .val (.int .w64 33#64), .val (.int .w32 33#32)] ++ b176Senv31 zetaBase r0 sLo sHi
private def b176Senv45 (zetaBase : BitVec 64) (r0 : Val) (sLo sHi : BitVec 128) : List SymVal :=
  [.ptr 0 29618, .val (.int .w64 66#64), .ptr 0 29792, .val (.int .w64 240#64),
   .ptr 0 29664, .val (.int .w64 992#64)] ++ b176Senv38 zetaBase r0 sLo sHi
private def b176Senv52 (zetaBase : BitVec 64) (r0 : Val) (sLo sHi : BitVec 128) : List SymVal :=
  [.val (.int .w8 4#8), .ptr 0 29617, .val (.int .w64 65#64), .val (.int .w64 128#64),
   .val (.int .w32 128#32), .val (.v128 0#128)] ++ b176Senv45 zetaBase r0 sLo sHi
private def b176Senv60 (zetaBase : BitVec 64) (r0 : Val) (sLo sHi : BitVec 128) : List SymVal :=
  [.val (.int .w8 5#8), .ptr 0 29650, .val (.int .w64 98#64), .val (.int .w64 128#64),
   .val (.int .w32 128#32), .val (.int .w64 5#64), .val (.int .w32 5#32)] ++ b176Senv52 zetaBase r0 sLo sHi
private def b176Senv67 (zetaBase : BitVec 64) (r0 : Val) (sLo sHi : BitVec 128) : List SymVal :=
  [.ptr 0 29601, .val (.int .w64 49#64), .ptr 0 29552, .val (.int .w64 880#64),
   .ptr 0 8192, .ptr 0 28672] ++ b176Senv60 zetaBase r0 sLo sHi
private def b176Senv72 (zetaBase : BitVec 64) (r0 : Val) (sLo sHi : BitVec 128) : List SymVal :=
  [.ptr 0 29634, .val (.int .w64 82#64), .ptr 0 10032, .val (.int .w64 1840#64)] ++ b176Senv67 zetaBase r0 sLo sHi
private def b176Senv78 (zetaBase : BitVec 64) (r0 : Val) (sLo sHi : BitVec 128) : List SymVal :=
  [.ptr 0 29568, .ptr 0 29618, .val (.int .w64 66#64), .ptr 0 29585,
   .val (.int .w64 33#64)] ++ b176Senv72 zetaBase r0 sLo sHi

private theorem b176_pack_checks (zetaBase : BitVec 64) (r0 : Val) (sLo sHi : BitVec 128) :
    (symEnvGet (b176Senv26 zetaBase r0 sLo sHi) 1 = .ptr 0 29584 ∧
     symEnvGet (b176Senv26 zetaBase r0 sLo sHi) 0 = .val (.int .w8 3#8)) ∧
    (stepMlKemOpsFast genKpSymMap genKpAllocaMap ((blk176.ops.drop 27).take 4) (b176Senv26 zetaBase r0 sLo sHi) [] =
      some (b176Senv31 zetaBase r0 sLo sHi, []) ∧
     symEnvGet (b176Senv31 zetaBase r0 sLo sHi) 0 = .ptr 0 29552 ∧
     symEnvGet (b176Senv31 zetaBase r0 sLo sHi) 14 = .val (.v128 sLo)) ∧
    (stepMlKemOpsFast genKpSymMap genKpAllocaMap ((blk176.ops.drop 32).take 6) (b176Senv31 zetaBase r0 sLo sHi) [] =
      some (b176Senv38 zetaBase r0 sLo sHi, []) ∧
     symEnvGet (b176Senv38 zetaBase r0 sLo sHi) 0 = .ptr 0 29585 ∧
     symEnvGet (b176Senv38 zetaBase r0 sLo sHi) 20 = .val (.v128 sLo)) ∧
    (stepMlKemOpsFast genKpSymMap genKpAllocaMap ((blk176.ops.drop 39).take 6) (b176Senv38 zetaBase r0 sLo sHi) [] =
      some (b176Senv45 zetaBase r0 sLo sHi, []) ∧
     symEnvGet (b176Senv45 zetaBase r0 sLo sHi) 0 = .ptr 0 29618 ∧
     symEnvGet (b176Senv45 zetaBase r0 sLo sHi) 26 = .val (.v128 sLo)) ∧
    (stepMlKemOpsFast genKpSymMap genKpAllocaMap ((blk176.ops.drop 46).take 6) (b176Senv45 zetaBase r0 sLo sHi) [] =
      some (b176Senv52 zetaBase r0 sLo sHi, []) ∧
     symEnvGet (b176Senv52 zetaBase r0 sLo sHi) 1 = .ptr 0 29617 ∧
     symEnvGet (b176Senv52 zetaBase r0 sLo sHi) 0 = .val (.int .w8 4#8)) ∧
    (stepMlKemOpsFast genKpSymMap genKpAllocaMap ((blk176.ops.drop 53).take 7) (b176Senv52 zetaBase r0 sLo sHi) [] =
      some (b176Senv60 zetaBase r0 sLo sHi, []) ∧
     symEnvGet (b176Senv60 zetaBase r0 sLo sHi) 1 = .ptr 0 29650 ∧
     symEnvGet (b176Senv60 zetaBase r0 sLo sHi) 0 = .val (.int .w8 5#8)) ∧
    (stepMlKemOpsFast genKpSymMap genKpAllocaMap ((blk176.ops.drop 61).take 6) (b176Senv60 zetaBase r0 sLo sHi) [] =
      some (b176Senv67 zetaBase r0 sLo sHi, []) ∧
     symEnvGet (b176Senv67 zetaBase r0 sLo sHi) 0 = .ptr 0 29601 ∧
     symEnvGet (b176Senv67 zetaBase r0 sLo sHi) 39 = .val (.v128 sHi)) ∧
    (stepMlKemOpsFast genKpSymMap genKpAllocaMap ((blk176.ops.drop 68).take 4) (b176Senv67 zetaBase r0 sLo sHi) [] =
      some (b176Senv72 zetaBase r0 sLo sHi, []) ∧
     symEnvGet (b176Senv72 zetaBase r0 sLo sHi) 0 = .ptr 0 29634 ∧
     symEnvGet (b176Senv72 zetaBase r0 sLo sHi) 43 = .val (.v128 sHi)) ∧
    (stepMlKemOpsFast genKpSymMap genKpAllocaMap ((blk176.ops.drop 73).take 5) (b176Senv72 zetaBase r0 sLo sHi) [] =
      some (b176Senv78 zetaBase r0 sLo sHi, []) ∧
     symEnvGet (b176Senv78 zetaBase r0 sLo sHi) 0 = .ptr 0 29568 ∧
     symEnvGet (b176Senv78 zetaBase r0 sLo sHi) 48 = .val (.v128 sHi)) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
   ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

private def b176ZeroCache : List (Nat × BitVec 128) :=
  [(29072, 0#128), (29088, 0#128), (29104, 0#128), (29120, 0#128),
   (29136, 0#128), (29152, 0#128), (29168, 0#128), (29184, 0#128),
   (29904, 0#128), (29888, 0#128), (29872, 0#128), (29856, 0#128),
   (29840, 0#128), (29824, 0#128), (29808, 0#128), (29792, 0#128),
   (29664, 0#128), (29680, 0#128), (29696, 0#128), (29712, 0#128),
   (29728, 0#128), (29744, 0#128), (29760, 0#128), (29776, 0#128)]

private def b176Senv135 (zetaBase : BitVec 64) (r0 : Val) (sLo sHi : BitVec 128) : List SymVal :=
  [.ptr 0 29072, .ptr 0 29088, .ptr 0 29104, .ptr 0 29120,
   .ptr 0 29136, .ptr 0 29152, .ptr 0 29168, .ptr 0 29184,
   .ptr 0 29904, .val (.int .w64 16#64), .ptr 0 29888, .val (.int .w64 18446744073709551472#64),
   .ptr 0 29872, .val (.int .w64 16#64), .ptr 0 29856, .val (.int .w64 18446744073709551440#64),
   .ptr 0 29840, .val (.int .w64 16#64), .ptr 0 29824, .val (.int .w64 18446744073709551408#64),
   .ptr 0 29808, .val (.int .w64 16#64), .ptr 0 29792, .val (.int .w64 18446744073709551376#64),
   .ptr 0 29664, .ptr 0 29680, .ptr 0 29696, .ptr 0 29712,
   .ptr 0 29728, .ptr 0 29744, .ptr 0 29760, .ptr 0 29776] ++ b176Senv78 zetaBase r0 sLo sHi

private theorem b176_zero_run (base zetaBase : BitVec 64) (r0 : Val) (sLo sHi : BitVec 128)
    (f : Nat → BitVec 128) :
    stepMlKemOpsFast genKpSymMap genKpAllocaMap ((blk176.ops.drop 79).take 56)
      (b176Senv78 zetaBase r0 sLo sHi)
      [{ base := base, len := 29968, dq := .full, chunk16 := some f }] =
    some (b176Senv135 zetaBase r0 sLo sHi,
      [{ base := base, len := 29968, dq := .full, chunk16 := some f, cache16 := b176ZeroCache }]) := by rfl

private def b176Senv136 (zetaBase : BitVec 64) (r0 : Val) (sLo sHi : BitVec 128) : List SymVal :=
  .ptr 0 10032 :: b176Senv135 zetaBase r0 sLo sHi
private def b176Senv138 (zetaBase : BitVec 64) (r0 : Val) (sLo sHi : BitVec 128) : List SymVal :=
  .ptr 0 10040 :: b176Senv136 zetaBase r0 sLo sHi
private def b176Senv140 (zetaBase : BitVec 64) (r0 : Val) (sLo sHi : BitVec 128) : List SymVal :=
  .ptr 0 10048 :: b176Senv138 zetaBase r0 sLo sHi
private def b176Senv142 (zetaBase : BitVec 64) (r0 : Val) (sLo sHi : BitVec 128) : List SymVal :=
  .ptr 0 10056 :: b176Senv140 zetaBase r0 sLo sHi
private def b176Senv145 (zetaBase : BitVec 64) (r0 r1 : Val) (sLo sHi : BitVec 128) : List SymVal :=
  .ptr 0 24576 :: .val r1 :: b176Senv142 zetaBase r0 sLo sHi

private theorem b176_desc1_checks (zetaBase : BitVec 64) (r0 r1 : Val) (sLo sHi : BitVec 128) :
    (stepMlKemOpsFast genKpSymMap genKpAllocaMap ((blk176.ops.drop 135).take 1) (b176Senv135 zetaBase r0 sLo sHi) [] =
      some (b176Senv136 zetaBase r0 sLo sHi, []) ∧
     symEnvGet (b176Senv136 zetaBase r0 sLo sHi) 0 = .ptr 0 10032 ∧
     symEnvGet (b176Senv136 zetaBase r0 sLo sHi) 44 = .ptr 0 29552) ∧
    (stepMlKemOpsFast genKpSymMap genKpAllocaMap ((blk176.ops.drop 137).take 1) (b176Senv136 zetaBase r0 sLo sHi) [] =
      some (b176Senv138 zetaBase r0 sLo sHi, []) ∧
     symEnvGet (b176Senv138 zetaBase r0 sLo sHi) 0 = .ptr 0 10040 ∧
     symEnvGet (b176Senv138 zetaBase r0 sLo sHi) 72 = .val (.int .w64 33#64)) ∧
    (stepMlKemOpsFast genKpSymMap genKpAllocaMap ((blk176.ops.drop 139).take 1) (b176Senv138 zetaBase r0 sLo sHi) [] =
      some (b176Senv140 zetaBase r0 sLo sHi, []) ∧
     symEnvGet (b176Senv140 zetaBase r0 sLo sHi) 0 = .ptr 0 10048 ∧
     symEnvGet (b176Senv140 zetaBase r0 sLo sHi) 38 = .ptr 0 29585) ∧
    (stepMlKemOpsFast genKpSymMap genKpAllocaMap ((blk176.ops.drop 141).take 1) (b176Senv140 zetaBase r0 sLo sHi) [] =
      some (b176Senv142 zetaBase r0 sLo sHi, []) ∧
     symEnvGet (b176Senv142 zetaBase r0 sLo sHi) 0 = .ptr 0 10056 ∧
     symEnvGet (b176Senv142 zetaBase r0 sLo sHi) 74 = .val (.int .w64 33#64)) ∧
    ([72, 68, 61, 66, 54].map (symEnvGet (b176Senv142 zetaBase r0 sLo sHi)) =
      [.ptr 0 10032, .ptr 0 29664, .val (.int .w64 128#64), .ptr 0 29792, .val (.int .w64 128#64)]) ∧
    (stepMlKemOpsFast genKpSymMap genKpAllocaMap (blk176.ops.drop 144) (.val r1 :: b176Senv142 zetaBase r0 sLo sHi) [] =
      some (b176Senv145 zetaBase r0 r1 sLo sHi, []) ∧
     [0, 76, 45, 96, 109, 39, 108].map (symEnvGet (b176Senv145 zetaBase r0 r1 sLo sHi)) =
      [.ptr 0 24576, .val (.int .w64 33#64), .ptr 0 10032, .ptr 0 17424, .ptr 0 30032, .ptr 0 29618, .val (.int .w64 zetaBase)]) :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl⟩⟩

-- `b177` & `b178` flat symbolic environments & `rfl` checks!
private def b177InitSArgs (zetaBase : BitVec 64) : List SymVal :=
  [.ptr 0 24576, .val (.int .w64 33#64), .ptr 0 10032, .ptr 0 17424, .ptr 0 30032, .ptr 0 29618, .val (.int .w64 zetaBase)]

private def b177Senv13 (zetaBase : BitVec 64) : List SymVal :=
  [.ptr 0 27888, .val (.int .w64 128#64), .val (.int .w32 128#32), .val (.int .w64 128#64),
   .val (.int .w32 128#32), .ptr 0 10032, .val (.int .w64 1840#64), .ptr 0 29072,
   .val (.int .w64 400#64), .ptr 0 27888, .val (.int .w64 3312#64), .ptr 0 8192,
   .ptr 0 28672] ++ (b177InitSArgs zetaBase).reverse
private def b177Senv15 (zetaBase : BitVec 64) : List SymVal := .ptr 0 27896 :: b177Senv13 zetaBase
private def b177Senv17 (zetaBase : BitVec 64) : List SymVal := .ptr 0 27904 :: b177Senv15 zetaBase
private def b177Senv19 (zetaBase : BitVec 64) : List SymVal := .ptr 0 27912 :: b177Senv17 zetaBase

private theorem b177_desc2_checks (zetaBase : BitVec 64) :
    (stepMlKemOpsFast genKpSymMap genKpAllocaMap (blk177.ops.take 13) (b177InitSArgs zetaBase).reverse [] =
      some (b177Senv13 zetaBase, []) ∧
     symEnvGet (b177Senv13 zetaBase) 0 = .ptr 0 27888 ∧
     symEnvGet (b177Senv13 zetaBase) 14 = .ptr 0 29618) ∧
    (stepMlKemOpsFast genKpSymMap genKpAllocaMap ((blk177.ops.drop 14).take 1) (b177Senv13 zetaBase) [] =
      some (b177Senv15 zetaBase, []) ∧
     symEnvGet (b177Senv15 zetaBase) 0 = .ptr 0 27896 ∧
     symEnvGet (b177Senv15 zetaBase) 19 = .val (.int .w64 33#64)) ∧
    (stepMlKemOpsFast genKpSymMap genKpAllocaMap ((blk177.ops.drop 16).take 1) (b177Senv15 zetaBase) [] =
      some (b177Senv17 zetaBase, []) ∧
     symEnvGet (b177Senv17 zetaBase) 0 = .ptr 0 27904 ∧
     symEnvGet (b177Senv17 zetaBase) 16 = .ptr 0 29618) ∧
    (stepMlKemOpsFast genKpSymMap genKpAllocaMap ((blk177.ops.drop 18).take 1) (b177Senv17 zetaBase) [] =
      some (b177Senv19 zetaBase, []) ∧
     symEnvGet (b177Senv19 zetaBase) 0 = .ptr 0 27912 ∧
     symEnvGet (b177Senv19 zetaBase) 21 = .val (.int .w64 33#64)) ∧
    ([12, 10, 6, 8, 4].map (symEnvGet (b177Senv19 zetaBase)) =
      [.ptr 0 27888, .ptr 0 29072, .val (.int .w64 128#64), .ptr 0 10032, .val (.int .w64 128#64)]) :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩

private def b177CopyCache (f : Nat → BitVec 128) : List (Nat × BitVec 128) :=
  [(28128, f 1869), (28112, f 1868), (28096, f 1867), (28080, f 1866),
   (28160, f 1818), (28192, f 1820), (27936, f 1857), (27888, f 1854),
   (27904, f 1855), (27968, f 1859), (27984, f 1860), (28000, f 1861),
   (27952, f 1858)]

private def b178CopyCache (f : Nat → BitVec 128) : List (Nat × BitVec 128) :=
  [(28208, f 1821), (28240, f 1823), (28144, f 1817), (28176, f 1819),
   (28064, f 1865), (28048, f 1864), (28224, f 1822), (28256, f 1824),
   (28032, f 1863), (28016, f 1862), (27920, f 1856)] ++ b177CopyCache f

private def b178InitSArgs (zetaBase : BitVec 64) (f : Nat → BitVec 128) : List SymVal :=
  [.ptr 0 27888, .ptr 0 17440, .val (.int .w64 18426#64), .ptr 0 10032,
   .val (.int .w64 1017#64), .val (.int .w64 732#64), .val (.int .w64 608#64),
   .ptr 0 30032, .val (.v128 (f 1863)), .val (.int .w64 37463#64), .val (.int .w64 zetaBase),
   .val (.int .w64 24313#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64),
   .val (.v128 (f 1856)), .val (.v128 (f 1862)), .val (.v128 (f 1824)), .val (.v128 (f 1822)),
   .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
   .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
   .val (.int .w64 0#64), .val (.int .w64 64434#64), .val (.int .w64 63934#64),
   .val (.int .w64 21438#64), .val (.int .w64 39294#64), .val (.int .w64 64855#64),
   .val (.int .w64 63994#64)]

private def b179ExitSArgsPtr (zetaBase : BitVec 64) : List SymVal :=
  [.ptr 0 27888, .ptr 0 17440, .val (.int .w64 18426#64), .ptr 0 10032,
   .val (.int .w64 1017#64), .val (.int .w64 732#64), .val (.int .w64 608#64),
   .ptr 0 30032, .val (.int .w64 37463#64), .val (.int .w64 zetaBase),
   .val (.int .w64 24313#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64),
   .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
   .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
   .val (.int .w64 0#64), .val (.int .w64 20159#64), .val (.int .w64 64434#64),
   .val (.int .w64 63934#64), .val (.int .w64 21438#64), .val (.int .w64 39294#64),
   .val (.int .w64 64855#64), .val (.int .w64 63994#64)]

private theorem b177_copy_run (base zetaBase : BitVec 64) (r2 : Val) (f : Nat → BitVec 128) :
    (stepMlKemOpsFast genKpSymMap genKpAllocaMap (blk177.ops.drop 21)
      (.val r2 :: b177Senv19 zetaBase)
      [{ base := base, len := 29968, dq := .full, chunk16 := some f }]).map
        (fun p => ([81, 86, 20, 124, 44, 30, 26, 122, 8, 49, 120, 39, 28, 24, 63, 11, 46, 41, 17, 15, 6, 4, 2, 0, 91, 76, 71, 66, 61, 51, 22].map (symEnvGet p.1), p.2)) =
    some (b178InitSArgs zetaBase f,
      [{ base := base, len := 29968, dq := .full, chunk16 := some f, cache16 := b177CopyCache f }]) := by rfl

private theorem b178_copy_run (base zetaBase : BitVec 64) (f : Nat → BitVec 128) :
    (stepMlKemOpsFast genKpSymMap genKpAllocaMap blk178.ops
      (b178InitSArgs zetaBase f).reverse
      [{ base := base, len := 29968, dq := .full, chunk16 := some f, cache16 := b177CopyCache f }]).map
        (fun p => ([57, 56, 55, 54, 53, 52, 51, 50, 48, 47, 46, 45, 44, 39, 38, 37, 36, 35, 34, 33, 25, 32, 31, 30, 29, 28, 27].map (symEnvGet p.1), p.2)) =
    some (b179ExitSArgsPtr zetaBase,
      [{ base := base, len := 29968, dq := .full, chunk16 := some f, cache16 := b178CopyCache f }]) := by rfl

private theorem b179ExitSArgsPtr_eval (base zetaBase : BitVec 64) :
    (b179ExitSArgsPtr zetaBase).map (SymVal.eval (bases2 base 0#64)) =
    (b179ValSArgs (base + 27888#64) (base + 17440#64) (base + 10032#64) (base + 30032#64) zetaBase 0).map
      (SymVal.eval (bases2 base 0#64)) := rfl

private theorem list_drop_map_split_at {α β : Type} (f : α → β) (l : List α) {a b : Nat} {x : α}
    (hab : a ≤ b) (hx : l.drop b = x :: l.drop (b + 1)) :
    (l.drop a).map f = ((l.drop a).take (b - a)).map f ++ (f x :: (l.drop (b + 1)).map f) := by
  rw [list_drop_map_split f l hab, hx, List.map_cons]

private theorem shake256List_len (n : Nat) (msg : List (BitVec 8)) :
    (shake256List n msg).length = n :=
  (CryptoGames.SHA3.shake256 n msg).2

private theorem entails_pure_in_sep {P Q R : SepProp} {φ : Prop} (hφ : φ) (h : P ⊢ Q ∗ R) :
    P ⊢ (⌜φ⌝ ∗ Q) ∗ R :=
  Entails.trans (Entails.trans (by sep_perm : P ⊢ emp ∗ P)
    (AtomSep.sepConj_mono (AtomSep.pure_intro hφ) h)) (by sep_perm)

private theorem entails_elim_pure_r {A F Q : SepProp} {φ : Prop} (h : φ → (A ∗ F ⊢ Q)) :
    (F ∗ (A ∗ ⌜φ⌝)) ⊢ Q :=
  Entails.trans (by sep_perm : (F ∗ (A ∗ ⌜φ⌝)) ⊢ ⌜φ⌝ ∗ (A ∗ F)) (AtomSep.pure_sepConj_elim_left h)

private theorem entails_elim_pure_5 {A B C D F Q : SepProp} {φ : Prop}
    (h : φ → (A ∗ B ∗ C ∗ D ∗ F ⊢ Q)) :
    (F ∗ (A ∗ B ∗ C ∗ D ∗ ⌜φ⌝)) ⊢ Q :=
  Entails.trans (by sep_perm : (F ∗ (A ∗ B ∗ C ∗ D ∗ ⌜φ⌝)) ⊢ ⌜φ⌝ ∗ (A ∗ B ∗ C ∗ D ∗ F))
    (AtomSep.pure_sepConj_elim_left h)

private theorem entails_elim_pure_6 {A B C D E F Q : SepProp} {φ : Prop}
    (h : φ → (A ∗ B ∗ C ∗ D ∗ E ∗ F ⊢ Q)) :
    (F ∗ (A ∗ B ∗ C ∗ D ∗ E ∗ ⌜φ⌝)) ⊢ Q :=
  Entails.trans (by sep_perm : (F ∗ (A ∗ B ∗ C ∗ D ∗ E ∗ ⌜φ⌝)) ⊢ ⌜φ⌝ ∗ (A ∗ B ∗ C ∗ D ∗ E ∗ F))
    (AtomSep.pure_sepConj_elim_left h)

private theorem memsetFullV4Spec_pre (cc : ProofLib.V4.CallConvId) (old : List (BitVec 8))
    (dst c n : BitVec 64) :
    (memsetFullV4Spec cc old).pre [.int .w64 dst, .int .w64 c, .int .w64 n] =
      (⌜old.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsTo dst .full old) := rfl

private theorem memsetFullV4Spec_post (cc : ProofLib.V4.CallConvId) (old : List (BitVec 8))
    (dst c n : BitVec 64) (rets : List Val) :
    (memsetFullV4Spec cc old).post [.int .w64 dst, .int .w64 c, .int .w64 n] rets =
      (ptsTo dst .full (List.replicate n.toNat (c.truncate 8)) ∗ ⌜rets = [.int .w64 dst]⌝) := rfl

private theorem keccak2_136_1fFullV4Spec_pre (cc : ProofLib.V4.CallConvId) (outLen : Nat)
    (dqDesc dq0 dq1 : Dfrac) (p0 p1 desc out0 len0 out1 len1 : BitVec 64)
    (msg0 msg1 old0 old1 : List (BitVec 8)) :
    (keccak2_136_1fFullV4Spec cc outLen dqDesc dq0 dq1 p0 p1 msg0 msg1 old0 old1).pre
      [.int .w64 desc, .int .w64 out0, .int .w64 len0, .int .w64 out1, .int .w64 len1] =
      (⌜(outLen = 32 ∨ outLen = 128) ∧
        len0 = BitVec.ofNat 64 outLen ∧ len1 = BitVec.ofNat 64 outLen ∧
        msg0.length = msg1.length ∧ msg0.length < 2 ^ 32 ∧
        p0.toNat + msg0.length ≤ 2 ^ 64 ∧ p1.toNat + msg1.length ≤ 2 ^ 64 ∧
        old0.length = outLen ∧ old1.length = outLen⌝ ∗
       ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
       ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
       ptsTo out0 .full old0 ∗ ptsTo out1 .full old1) := rfl

private theorem keccak2_136_1fFullV4Spec_post (cc : ProofLib.V4.CallConvId) (outLen : Nat)
    (dqDesc dq0 dq1 : Dfrac) (p0 p1 desc out0 len0 out1 len1 : BitVec 64)
    (msg0 msg1 old0 old1 : List (BitVec 8)) (rets : List Val) :
    (keccak2_136_1fFullV4Spec cc outLen dqDesc dq0 dq1 p0 p1 msg0 msg1 old0 old1).post
      [.int .w64 desc, .int .w64 out0, .int .w64 len0, .int .w64 out1, .int .w64 len1] rets =
      (ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
       ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
       ptsTo out0 .full (shake256List outLen msg0) ∗
       ptsTo out1 .full (shake256List outLen msg1) ∗
       ⌜rets.length = 1⌝) := rfl

private theorem keccak2_136_1fSingleFullV4Spec_pre (cc : ProofLib.V4.CallConvId) (outLen : Nat)
    (dqDesc dq : Dfrac) (p desc out0 len0 out1 len1 : BitVec 64)
    (msg old0 old1 : List (BitVec 8)) :
    (keccak2_136_1fSingleFullV4Spec cc outLen dqDesc dq p msg old0 old1).pre
      [.int .w64 desc, .int .w64 out0, .int .w64 len0, .int .w64 out1, .int .w64 len1] =
      (⌜(outLen = 32 ∨ outLen = 128) ∧
        len0 = BitVec.ofNat 64 outLen ∧ len1 = BitVec.ofNat 64 outLen ∧
        msg.length < 2 ^ 32 ∧ p.toNat + msg.length ≤ 2 ^ 64 ∧
        old0.length = outLen ∧ old1.length = outLen⌝ ∗
       ptsTo desc dqDesc (keccakSlicePairBytes p msg.length p msg.length) ∗
       ptsTo p dq msg ∗ ptsTo out0 .full old0 ∗ ptsTo out1 .full old1) := rfl

private theorem keccak2_136_1fSingleFullV4Spec_post (cc : ProofLib.V4.CallConvId) (outLen : Nat)
    (dqDesc dq : Dfrac) (p desc out0 len0 out1 len1 : BitVec 64)
    (msg old0 old1 : List (BitVec 8)) (rets : List Val) :
    (keccak2_136_1fSingleFullV4Spec cc outLen dqDesc dq p msg old0 old1).post
      [.int .w64 desc, .int .w64 out0, .int .w64 len0, .int .w64 out1, .int .w64 len1] rets =
      (ptsTo desc dqDesc (keccakSlicePairBytes p msg.length p msg.length) ∗
       ptsTo p dq msg ∗
       ptsTo out0 .full (shake256List outLen msg) ∗
       ptsTo out1 .full (shake256List outLen msg) ∗
       ⌜rets.length = 1⌝) := rfl

private theorem keccakSlicePairBytes_length (p0 p1 : BitVec 64) (n0 n1 : Nat) :
    (keccakSlicePairBytes p0 n0 p1 n1).length = 32 := by
  simp [keccakSlicePairBytes, AtomSep.Pure.leBytes64_length]

private theorem ptsTo_keccakSlicePair (p p0 p1 : BitVec 64) (n0 n1 : Nat) :
    ptsTo p .full (keccakSlicePairBytes p0 n0 p1 n1) =
      (ptsTo p .full (leBytes64 p0) ∗
       ptsTo (p + 8#64) .full (leBytes64 (BitVec.ofNat 64 n0)) ∗
       ptsTo (p + 16#64) .full (leBytes64 p1) ∗
       ptsTo (p + 24#64) .full (leBytes64 (BitVec.ofNat 64 n1))) := by
  simp only [keccakSlicePairBytes, List.append_assoc]
  rw [AtomSep.ptsTo_append (by simp), AtomSep.ptsTo_append (by simp), AtomSep.ptsTo_append (by simp)]
  simp only [AtomSep.Pure.leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem ptsTo_split_4x8 {p : BitVec 64} {bs : List (BitVec 8)} (hLen : bs.length = 32) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 8) ∗
       ptsTo (p + 8#64) .full ((bs.drop 8).take 8) ∗
       ptsTo (p + 16#64) .full ((bs.drop 16).take 8) ∗
       ptsTo (p + 24#64) .full (bs.drop 24)) := by
  have hEq : bs = bs.take 8 ++ ((bs.drop 8).take 8 ++ ((bs.drop 16).take 8 ++ bs.drop 24)) := by
    have hTD : ∀ (a b : Nat), a ≤ b → b ≤ bs.length → bs.take a ++ (bs.drop a).take (b - a) = bs.take b := by
      intro a b hab hb
      rw [← List.take_append_drop a (bs.take b), List.take_take, Nat.min_eq_left hab, List.drop_take]
    rw [← List.append_assoc, ← List.append_assoc]
    have h1 := hTD 8 16 (by omega) (by omega)
    have h2 := hTD 16 24 (by omega) (by omega)
    rw [h1, h2, List.take_append_drop]
  conv_lhs => rw [hEq]
  rw [AtomSep.ptsTo_append (by simp [hLen]), AtomSep.ptsTo_append (by simp [hLen]),
      AtomSep.ptsTo_append (by simp [hLen])]
  have h1 : (bs.take 8).length = 8 := by simp [hLen]
  have h2 : ((bs.drop 8).take 8).length = 8 := by simp [hLen]
  have h3 : ((bs.drop 16).take 8).length = 8 := by simp [hLen]
  rw [h1, h2, h3, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem ptsTo_join_9_pack {p : BitVec 64}
    {c0 c1 c2 c3 c4 c5 c6 c7 c8 : List (BitVec 8)}
    (h0 : c0.length = 16) (h1 : c1.length = 16) (h2 : c2.length = 1)
    (h3 : c3.length = 16) (h4 : c4.length = 16) (h5 : c5.length = 1)
    (h6 : c6.length = 16) (h7 : c7.length = 16) (h8 : c8.length = 1) :
    ptsTo p .full (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8) =
      (ptsTo p .full c0 ∗ ptsTo (p + 16#64) .full c1 ∗ ptsTo (p + 32#64) .full c2 ∗
       ptsTo (p + 33#64) .full c3 ∗ ptsTo (p + 49#64) .full c4 ∗ ptsTo (p + 65#64) .full c5 ∗
       ptsTo (p + 66#64) .full c6 ∗ ptsTo (p + 82#64) .full c7 ∗ ptsTo (p + 98#64) .full c8) := by
  simp only [List.append_assoc]
  rw [AtomSep.ptsTo_append (by simp [h0, h1, h2, h3, h4, h5, h6, h7, h8]),
      AtomSep.ptsTo_append (by simp [h1, h2, h3, h4, h5, h6, h7, h8]),
      AtomSep.ptsTo_append (by simp [h2, h3, h4, h5, h6, h7, h8]),
      AtomSep.ptsTo_append (by simp [h3, h4, h5, h6, h7, h8]),
      AtomSep.ptsTo_append (by simp [h4, h5, h6, h7, h8]),
      AtomSep.ptsTo_append (by simp [h5, h6, h7, h8]),
      AtomSep.ptsTo_append (by simp [h6, h7, h8]),
      AtomSep.ptsTo_append (by simp [h7, h8])]
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem list_split_9_pack {bs : List (BitVec 8)} (hLen : bs.length = 99) :
    bs = bs.take 16 ++ (bs.drop 16).take 16 ++ (bs.drop 32).take 1 ++
         (bs.drop 33).take 16 ++ (bs.drop 49).take 16 ++ (bs.drop 65).take 1 ++
         (bs.drop 66).take 16 ++ (bs.drop 82).take 16 ++ bs.drop 98 := by
  have hTD : ∀ (a b : Nat), a ≤ b → b ≤ bs.length → bs.take a ++ (bs.drop a).take (b - a) = bs.take b := by
    intro a b hab hb
    rw [← List.take_append_drop a (bs.take b), List.take_take, Nat.min_eq_left hab, List.drop_take]
  have h1 := hTD 16 32 (by omega) (by omega)
  have h2 := hTD 32 33 (by omega) (by omega)
  have h3 := hTD 33 49 (by omega) (by omega)
  have h4 := hTD 49 65 (by omega) (by omega)
  have h5 := hTD 65 66 (by omega) (by omega)
  have h6 := hTD 66 82 (by omega) (by omega)
  have h7 := hTD 82 98 (by omega) (by omega)
  rw [h1, h2, h3, h4, h5, h6, h7, List.take_append_drop]

private theorem ptsTo_join_k1 {base : BitVec 64}
    {a0 d1 a1 m0 m1 a2 o0 o1 a3 : List (BitVec 8)}
    (h0 : a0.length = 10032) (hd : d1.length = 32) (h1 : a1.length = 19488)
    (hm0 : m0.length = 33) (hm1 : m1.length = 33) (h2 : a2.length = 46)
    (ho0 : o0.length = 128) (ho1 : o1.length = 128) (h3 : a3.length = 48) :
    ptsTo base .full (a0 ++ d1 ++ a1 ++ m0 ++ m1 ++ a2 ++ o0 ++ o1 ++ a3) =
      (ptsTo base .full a0 ∗ ptsTo (base + 10032#64) .full d1 ∗
       ptsTo (base + 10064#64) .full a1 ∗ ptsTo (base + 29552#64) .full m0 ∗
       ptsTo (base + 29585#64) .full m1 ∗ ptsTo (base + 29618#64) .full a2 ∗
       ptsTo (base + 29664#64) .full o0 ∗ ptsTo (base + 29792#64) .full o1 ∗
       ptsTo (base + 29920#64) .full a3) := by
  simp only [List.append_assoc]
  rw [AtomSep.ptsTo_append (by simp [h0, hd, h1, hm0, hm1, h2, ho0, ho1, h3]),
      AtomSep.ptsTo_append (by simp [hd, h1, hm0, hm1, h2, ho0, ho1, h3]),
      AtomSep.ptsTo_append (by simp [h1, hm0, hm1, h2, ho0, ho1, h3]),
      AtomSep.ptsTo_append (by simp [hm0, hm1, h2, ho0, ho1, h3]),
      AtomSep.ptsTo_append (by simp [hm1, h2, ho0, ho1, h3]),
      AtomSep.ptsTo_append (by simp [h2, ho0, ho1, h3]),
      AtomSep.ptsTo_append (by simp [ho0, ho1, h3]),
      AtomSep.ptsTo_append (by simp [ho1, h3])]
  simp only [h0, hd, h1, hm0, hm1, h2, ho0, ho1, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem ptsTo_join_k2 {base : BitVec 64}
    {b0 o1 b1 d2 b2 o0 b3 m2 b4 : List (BitVec 8)}
    (h0 : b0.length = 10032) (ho1 : o1.length = 128) (h1 : b1.length = 17728)
    (hd : d2.length = 32) (h2 : b2.length = 1152) (ho0 : o0.length = 128)
    (h3 : b3.length = 418) (hm2 : m2.length = 33) (h4 : b4.length = 317) :
    ptsTo base .full (b0 ++ o1 ++ b1 ++ d2 ++ b2 ++ o0 ++ b3 ++ m2 ++ b4) =
      (ptsTo base .full b0 ∗ ptsTo (base + 10032#64) .full o1 ∗
       ptsTo (base + 10160#64) .full b1 ∗ ptsTo (base + 27888#64) .full d2 ∗
       ptsTo (base + 27920#64) .full b2 ∗ ptsTo (base + 29072#64) .full o0 ∗
       ptsTo (base + 29200#64) .full b3 ∗ ptsTo (base + 29618#64) .full m2 ∗
       ptsTo (base + 29651#64) .full b4) := by
  simp only [List.append_assoc]
  rw [AtomSep.ptsTo_append (by simp [h0, ho1, h1, hd, h2, ho0, h3, hm2, h4]),
      AtomSep.ptsTo_append (by simp [ho1, h1, hd, h2, ho0, h3, hm2, h4]),
      AtomSep.ptsTo_append (by simp [h1, hd, h2, ho0, h3, hm2, h4]),
      AtomSep.ptsTo_append (by simp [hd, h2, ho0, h3, hm2, h4]),
      AtomSep.ptsTo_append (by simp [h2, ho0, h3, hm2, h4]),
      AtomSep.ptsTo_append (by simp [ho0, h3, hm2, h4]),
      AtomSep.ptsTo_append (by simp [h3, hm2, h4]),
      AtomSep.ptsTo_append (by simp [hm2, h4])]
  simp only [h0, ho1, h1, hd, h2, ho0, h3, hm2, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem b176ZeroCache_miss {k : Nat} (h1 : ¬ (1817 ≤ k ∧ k < 1825)) (h2 : ¬ (1854 ≤ k ∧ k < 1870)) :
    lookupNat b176ZeroCache (16 * k) = none := by
  unfold b176ZeroCache
  repeat rw [lookupNat_cons_ne (by omega)]
  rfl

private theorem b178CopyCache_miss (f : Nat → BitVec 128) {k : Nat} (hOut : ¬ (1743 ≤ k ∧ k < 1767)) :
    lookupNat (b178CopyCache f) (16 * k) = none := by
  unfold b178CopyCache b177CopyCache
  simp only [List.cons_append, List.nil_append]
  repeat rw [lookupNat_cons_ne (by omega)]
  rfl

private theorem b178CopyCache_prf0 (f : Nat → BitVec 128) {j : Nat} (hj : j < 8) :
    lookupNat (b178CopyCache f) (16 * (1743 + j)) = some (f (1854 + j)) := by
  interval_cases j <;> rfl

private theorem b178CopyCache_prf1 (f : Nat → BitVec 128) {j : Nat} (hj : j < 8) :
    lookupNat (b178CopyCache f) (16 * (1751 + j)) = some (f (1862 + j)) := by
  interval_cases j <;> rfl

private theorem b178CopyCache_prf2 (f : Nat → BitVec 128) {j : Nat} (hj : j < 8) :
    lookupNat (b178CopyCache f) (16 * (1759 + j)) = some (f (1817 + j)) := by
  interval_cases j <;> rfl

private theorem leBytes128_sigma_append {sigma : List (BitVec 8)} (hSig : sigma.length = 32) :
    leBytes128 (word128OfBytesLE sigma 0) ++ leBytes128 (word128OfBytesLE sigma 16) = sigma := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero]
  have h2 : (sigma.drop 16).take 16 = sigma.drop 16 :=
    List.take_of_length_le (by rw [List.length_drop, hSig])
  rw [h2, List.take_append_drop]

private theorem bitvec64_add_toNat_le {base : BitVec 64} {off n : Nat}
    (hBase : base.toNat + 29968 ≤ 2 ^ 64) (hOff : off + n ≤ 29968) :
    (base + BitVec.ofNat 64 off).toNat + n ≤ 2 ^ 64 := by
  by_cases hn : n = 0
  · subst hn; exact Nat.le_of_lt (BitVec.isLt _)
  · have hOffMod : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
    have hAdd : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, hOffMod, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Part 1a (`b176` `ops 0..134`): `memset(0, 1536)` + read `sigma` + pack `sigma‖3,4,5` + 24 zeroes. -/
private theorem genKpV5_b176_pack_zero_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {base zetaBase : BitVec 64} {sigma stack0 : List (BitVec 8)}
    {regs : RegEnv} {F : SepProp}
    (hCalls : GenKpNoiseECallsOk envCtx)
    (hAb0 : ab 0 = base)
    (hBase : base.toNat + 29968 ≤ 2 ^ 64)
    (hLen0 : stack0.length = 29968)
    (hSigLen : sigma.length = 32)
    (hSig : (stack0.drop 0x7330).take 32 = sigma)
    (hCont : ∀ (stack3 : List (BitVec 8)),
      stack3.length = 29968 →
      (∀ i, i < 29968 → ¬ (17424 ≤ i ∧ i < 18960) → ¬ (29072 ≤ i ∧ i < 29200) →
        ¬ (29552 ≤ i ∧ i < 29651) → ¬ (29664 ≤ i ∧ i < 29920) → stack3[i]? = stack0[i]?) →
      (stack3.drop 29552).take 99 = (sigma ++ [3#8]) ++ (sigma ++ [4#8]) ++ (sigma ++ [5#8]) →
      (ptsTo base .full stack3 ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit
          (fun out => match out with
            | .jump nb nvs nrs =>
              arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost nb nvs nrs
            | .ret vals _ =>
              |==> (planKeptRes arm64V4Arch.logic mlkemV5GenKp_l1.allocas (keptAllocaPlan 29968) ab ∗ post vals))
          (fun vals =>
            |==> (planKeptRes arm64V4Arch.logic mlkemV5GenKp_l1.allocas (keptAllocaPlan 29968) ab ∗ tailPost vals))
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase
            ((blk176.ops.drop 135).map PromotedOp.orig)
            ((b176Senv135 zetaBase (.int .w64 (base + 17424#64))
                (word128OfBytesLE sigma 0) (word128OfBytesLE sigma 16)).map
              (SymVal.eval (bases2 base 0#64)))
            regs (fun env' regs' => evalPromotedTerm (Term.br 177 [0, 76, 45, 96, 109, 39, 108]) env' regs'))) :
    (ptsTo base .full stack0 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost 176
        [.int .w64 (base + 30032#64), .int .w64 zetaBase] regs := by
  let b0 := bases2 base 0#64
  have hAl0 : ∀ slot sv, genKpAllocaMap slot = some sv → sv.eval b0 = .int .w64 (ab slot) :=
    genKpAllocaMap_ok hAb0 rfl
  -- Enter `b176`
  refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_genKp)
  rw [evalPromotedBlockStep_of_eq _ _ _ _ _ _ blk176_eq, promoteBlock_keptAllocaPlan_ops, blk176_term]
  have hRev176 : [.int .w64 (base + 30032#64), .int .w64 zetaBase].reverse =
      ([.val (.int .w64 zetaBase), .ptr 0 30032]).map (SymVal.eval b0) := rfl
  rw [hRev176]
  -- Step 1: `b176` `ops 0..11` + `op 12` (`memset(base + 17424, 0, 1536)`)
  have hOps176_0 : blk176.ops.map PromotedOp.orig =
      (blk176.ops.take 12).map PromotedOp.orig ++
        (PromotedOp.orig (.call 0 1 [3, 7, 5]) :: (blk176.ops.drop 13).map PromotedOp.orig) := by
    simpa [List.drop_zero] using
      list_drop_map_split_at PromotedOp.orig blk176.ops (a := 0) (b := 12) (by omega) rfl
  rw [hOps176_0]
  let oldE := (stack0.drop 17424).take 1536
  have hOldELen : oldE.length = 1536 := by simp [oldE, hLen0]
  refine arm64WpFuncM_step_call_at (memsetFullV4Spec 1 oldE)
    (args := [.int .w64 (base + 17424#64), .int .w64 0#64, .int .w64 1536#64])
    hAl0 (b176_p0_run zetaBase).1
    (by rw [(b176_p0_run zetaBase).2]; rfl) (hCalls.memset_ok oldE)
    (F := ptsTo base .full (stack0.take 17424) ∗ ptsTo (base + 18960#64) .full (stack0.drop 18960) ∗ F) ?_ ?_
  · rw [ptsTo_split_slice (a := 17424) (n := 1536) (by omega) (by omega), memsetFullV4Spec_pre]
    rw [show (1536#64).toNat = 1536 from rfl]
    have hPreP : oldE.length = 1536 ∧ (base + 17424#64).toNat + 1536 ≤ 2 ^ 64 :=
      ⟨hOldELen, bitvec64_add_toNat_le hBase (by omega)⟩
    exact entails_pure_in_sep hPreP (by sep_perm)
  · intro rets
    rw [memsetFullV4Spec_post, show (1536#64).toNat = 1536 from rfl, show (0#64).truncate 8 = 0#8 from rfl]
    refine entails_elim_pure_r fun hRets => ?_
    subst hRets
    let r0 : Val := .int .w64 (base + 17424#64)
    let stack1 := replaceSlice stack0 17424 1536 (List.replicate 1536 0#8)
    have hLen1 : stack1.length = 29968 := (replaceSlice_length (by simp) (by omega)).trans hLen0
    have hPres1 : ∀ i, i < 29968 → ¬ (17424 ≤ i ∧ i < 18960) → stack1[i]? = stack0[i]? :=
      fun _ _ hOut => replaceSlice_getElem?_outside (by simp) (by omega) hOut
    have hSig1 : (stack1.drop 29488).take 32 = sigma := by
      rw [← hSig]
      exact drop_take_eq_of_forall_getElem? (by omega) (by omega) fun i hi1 hi2 =>
        hPres1 i (by omega) (by omega)
    -- Step 2: `b176` `ops 13..25` (2 loads of `sigma`)
    let sLo := word128OfBytesLE sigma 0
    let sHi := word128OfBytesLE sigma 16
    have hOps176_1 : (blk176.ops.drop 13).map PromotedOp.orig =
        ((blk176.ops.drop 13).take 13).map PromotedOp.orig ++ (blk176.ops.drop 26).map PromotedOp.orig :=
      list_drop_map_split PromotedOp.orig blk176.ops (a := 13) (b := 26) (by omega)
    rw [hOps176_1]
    have hEnv13 : [r0].reverse ++ (b176Senv12 zetaBase).map (SymVal.eval b0) =
        (.val r0 :: b176Senv12 zetaBase).map (SymVal.eval b0) := rfl
    rw [hEnv13]
    have hMSig : SymBufsMatch [sbSigmaRead base stack1 sLo sHi] [.init base .full stack1] := by
      refine MlKemV5BufSim.symBufsMatch_cons ?_ MlKemV5BufSim.symBufsMatch_nil
      refine ⟨stack1, rfl, hLen1, by dsimp [sbSigmaRead]; decide, (fun _ h => by cases h; rfl), ?_,
        (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
      intro off v hLk
      have hMem := lookupNat_mem hLk
      simp only [sbSigmaRead, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
      rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨by decide, by dsimp [sbSigmaRead]; decide, ?_⟩
        rw [encodeLE_w128, AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, ← hSig1,
            List.take_take, Nat.min_eq_left (by omega)]
      · refine ⟨by decide, by dsimp [sbSigmaRead]; decide, ?_⟩
        rw [encodeLE_w128, AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), ← hSig1,
            List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
    have hB0Sig : ∀ i sb, ([sbSigmaRead base stack1 sLo sHi])[i]? = some sb → sb.base = b0 i := by
      intro i sb h; rcases i with _ | _ <;> simp at h; subst h; rfl
    refine Entails.trans (Q := interpBufMem arm64V4Arch.logic [.init base .full stack1] ∗ F) ?_ ?_
    · rw [interpBufMem_arm64_init, interpBufMem_arm64_nil,
          ptsTo_replaceSlice (a := 17424) (n := 1536) (by simp) (by omega) (by omega)]
      sep_perm
    refine arm64WpFuncM_of_stepMlKemOpsFast hB0Sig genKpSymMap_ok hAl0
      (b176_p1_run base zetaBase stack1 r0 sLo sHi) hMSig ?_
    intro m26 hM26
    obtain ⟨c26, mNil26, rfl, hM26_0, hNil26⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hM26
    have := MlKemV5BufSim.symBufsMatch_nil_elim hNil26; subst this
    have hc26Eq : c26 = .init base .full stack1 := by
      rcases hM26_0 with ⟨bs', hC, _, _, hConst, _, _, _⟩
      have := hConst stack1 rfl; subst this; exact hC
    subst hc26Eq
    -- Step 3: `b176` `ops 26..78` (9 stores packing `sigma‖3,4,5` into `[29552..29651)`)
    let old99 := (stack1.drop 29552).take 99
    have hOld99Len : old99.length = 99 := by simp [old99, hLen1]
    have hSplit99 : ptsTo base .full stack1 ⊢
        (ptsTo base .full (stack1.take 29552) ∗
         ptsTo (base + 29552#64) .full (old99.take 16) ∗
         ptsTo (base + 29568#64) .full ((old99.drop 16).take 16) ∗
         ptsTo (base + 29584#64) .full ((old99.drop 32).take 1) ∗
         ptsTo (base + 29585#64) .full ((old99.drop 33).take 16) ∗
         ptsTo (base + 29601#64) .full ((old99.drop 49).take 16) ∗
         ptsTo (base + 29617#64) .full ((old99.drop 65).take 1) ∗
         ptsTo (base + 29618#64) .full ((old99.drop 66).take 16) ∗
         ptsTo (base + 29634#64) .full ((old99.drop 82).take 16) ∗
         ptsTo (base + 29650#64) .full (old99.drop 98) ∗
         ptsTo (base + 29651#64) .full (stack1.drop 29651)) := by
      rw [ptsTo_split_slice (a := 29552) (n := 99) (by omega) (by omega)]
      have h9 := ptsTo_join_9_pack (p := base + 29552#64)
        (c0 := old99.take 16) (c1 := (old99.drop 16).take 16) (c2 := (old99.drop 32).take 1)
        (c3 := (old99.drop 33).take 16) (c4 := (old99.drop 49).take 16) (c5 := (old99.drop 65).take 1)
        (c6 := (old99.drop 66).take 16) (c7 := (old99.drop 82).take 16) (c8 := old99.drop 98)
        (by simp [hOld99Len]) (by simp [hOld99Len]) (by simp [hOld99Len])
        (by simp [hOld99Len]) (by simp [hOld99Len]) (by simp [hOld99Len])
        (by simp [hOld99Len]) (by simp [hOld99Len]) (by simp [hOld99Len])
      rw [← list_split_9_pack hOld99Len] at h9
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at h9
      rw [h9]; sep_perm
    have hPk := b176_pack_checks zetaBase r0 sLo sHi
    -- Helper splits for the 9 store ops at indices 26, 31, 38, 45, 52, 60, 67, 72, 78
    have hs26 : (blk176.ops.drop 26).map PromotedOp.orig = ([] : List Op).map PromotedOp.orig ++ (PromotedOp.orig (.store .w8 1 0) :: (blk176.ops.drop 27).map PromotedOp.orig) := rfl
    have hs31 : (blk176.ops.drop 27).map PromotedOp.orig = ((blk176.ops.drop 27).take 4).map PromotedOp.orig ++ (PromotedOp.orig (.store .w128 0 14) :: (blk176.ops.drop 32).map PromotedOp.orig) :=
      list_drop_map_split_at PromotedOp.orig blk176.ops (a := 27) (b := 31) (by omega) rfl
    have hs38 : (blk176.ops.drop 32).map PromotedOp.orig = ((blk176.ops.drop 32).take 6).map PromotedOp.orig ++ (PromotedOp.orig (.store .w128 0 20) :: (blk176.ops.drop 39).map PromotedOp.orig) :=
      list_drop_map_split_at PromotedOp.orig blk176.ops (a := 32) (b := 38) (by omega) rfl
    have hs45 : (blk176.ops.drop 39).map PromotedOp.orig = ((blk176.ops.drop 39).take 6).map PromotedOp.orig ++ (PromotedOp.orig (.store .w128 0 26) :: (blk176.ops.drop 46).map PromotedOp.orig) :=
      list_drop_map_split_at PromotedOp.orig blk176.ops (a := 39) (b := 45) (by omega) rfl
    have hs52 : (blk176.ops.drop 46).map PromotedOp.orig = ((blk176.ops.drop 46).take 6).map PromotedOp.orig ++ (PromotedOp.orig (.store .w8 1 0) :: (blk176.ops.drop 53).map PromotedOp.orig) :=
      list_drop_map_split_at PromotedOp.orig blk176.ops (a := 46) (b := 52) (by omega) rfl
    have hs60 : (blk176.ops.drop 53).map PromotedOp.orig = ((blk176.ops.drop 53).take 7).map PromotedOp.orig ++ (PromotedOp.orig (.store .w8 1 0) :: (blk176.ops.drop 61).map PromotedOp.orig) :=
      list_drop_map_split_at PromotedOp.orig blk176.ops (a := 53) (b := 60) (by omega) rfl
    have hs67 : (blk176.ops.drop 61).map PromotedOp.orig = ((blk176.ops.drop 61).take 6).map PromotedOp.orig ++ (PromotedOp.orig (.store .w128 0 39) :: (blk176.ops.drop 68).map PromotedOp.orig) :=
      list_drop_map_split_at PromotedOp.orig blk176.ops (a := 61) (b := 67) (by omega) rfl
    have hs72 : (blk176.ops.drop 68).map PromotedOp.orig = ((blk176.ops.drop 68).take 4).map PromotedOp.orig ++ (PromotedOp.orig (.store .w128 0 43) :: (blk176.ops.drop 73).map PromotedOp.orig) :=
      list_drop_map_split_at PromotedOp.orig blk176.ops (a := 68) (b := 72) (by omega) rfl
    have hs78 : (blk176.ops.drop 73).map PromotedOp.orig = ((blk176.ops.drop 73).take 5).map PromotedOp.orig ++ (PromotedOp.orig (.store .w128 0 48) :: (blk176.ops.drop 79).map PromotedOp.orig) :=
      list_drop_map_split_at PromotedOp.orig blk176.ops (a := 73) (b := 78) (by omega) rfl
    let F_pk := ptsTo base .full (stack1.take 29552) ∗ ptsTo (base + 29651#64) .full (stack1.drop 29651) ∗ F
    let o0 := ptsTo (base + 29552#64) .full (old99.take 16)
    let o1 := ptsTo (base + 29568#64) .full ((old99.drop 16).take 16)
    let o3 := ptsTo (base + 29585#64) .full ((old99.drop 33).take 16)
    let o4 := ptsTo (base + 29601#64) .full ((old99.drop 49).take 16)
    let o5 := ptsTo (base + 29617#64) .full ((old99.drop 65).take 1)
    let o6 := ptsTo (base + 29618#64) .full ((old99.drop 66).take 16)
    let o7 := ptsTo (base + 29634#64) .full ((old99.drop 82).take 16)
    let o8 := ptsTo (base + 29650#64) .full (old99.drop 98)
    let n0 := ptsTo (base + 29552#64) .full (Val.encodeLE .w128 (.v128 sLo))
    let n2 := ptsTo (base + 29584#64) .full (Val.encodeLE .w8 (.int .w8 3#8))
    let n3 := ptsTo (base + 29585#64) .full (Val.encodeLE .w128 (.v128 sLo))
    let n4 := ptsTo (base + 29601#64) .full (Val.encodeLE .w128 (.v128 sHi))
    let n5 := ptsTo (base + 29617#64) .full (Val.encodeLE .w8 (.int .w8 4#8))
    let n6 := ptsTo (base + 29618#64) .full (Val.encodeLE .w128 (.v128 sLo))
    let n7 := ptsTo (base + 29634#64) .full (Val.encodeLE .w128 (.v128 sHi))
    let n8 := ptsTo (base + 29650#64) .full (Val.encodeLE .w8 (.int .w8 5#8))
    -- op 26: store .w8 at 29584 (`3#8`)
    rw [hs26]
    refine Entails.trans ?_ (arm64WpFuncM_step_store_at (addr := base + 29584#64) (v := .int .w8 3#8)
      (F := o0 ∗ o1 ∗ o3 ∗ o4 ∗ o5 ∗ o6 ∗ o7 ∗ o8 ∗ F_pk) hAl0 rfl
      (by rw [hPk.1.1]; rfl) (by rw [hPk.1.2]; rfl) (by simp [hOld99Len] : ((old99.drop 32).take 1).length = 1) ?_)
    · rw [interpBufMem_arm64_init, interpBufMem_arm64_nil]
      refine Entails.trans (AtomSep.sepConj_mono (AtomSep.sepConj_mono hSplit99 (Entails.refl _)) (Entails.refl _)) ?_
      simp only [o0, o1, o3, o4, o5, o6, o7, o8, F_pk]; sep_perm
    -- op 31: store .w128 at 29552 (`sLo`)
    rw [hs31]
    refine Entails.trans ?_ (arm64WpFuncM_step_store_at (addr := base + 29552#64) (v := .v128 sLo)
      (F := n2 ∗ o1 ∗ o3 ∗ o4 ∗ o5 ∗ o6 ∗ o7 ∗ o8 ∗ F_pk) hAl0 hPk.2.1.1
      (by rw [hPk.2.1.2.1]; rfl) (by rw [hPk.2.1.2.2]; rfl) (by simp [hOld99Len] : (old99.take 16).length = 16) ?_)
    · simp only [o0, n2]; sep_perm
    -- op 38: store .w128 at 29585 (`sLo`)
    rw [hs38]
    refine Entails.trans ?_ (arm64WpFuncM_step_store_at (addr := base + 29585#64) (v := .v128 sLo)
      (F := n2 ∗ n0 ∗ o1 ∗ o4 ∗ o5 ∗ o6 ∗ o7 ∗ o8 ∗ F_pk) hAl0 hPk.2.2.1.1
      (by rw [hPk.2.2.1.2.1]; rfl) (by rw [hPk.2.2.1.2.2]; rfl) (by simp [hOld99Len] : ((old99.drop 33).take 16).length = 16) ?_)
    · simp only [o3, n0]; sep_perm
    -- op 45: store .w128 at 29618 (`sLo`)
    rw [hs45]
    refine Entails.trans ?_ (arm64WpFuncM_step_store_at (addr := base + 29618#64) (v := .v128 sLo)
      (F := n2 ∗ n0 ∗ n3 ∗ o1 ∗ o4 ∗ o5 ∗ o7 ∗ o8 ∗ F_pk) hAl0 hPk.2.2.2.1.1
      (by rw [hPk.2.2.2.1.2.1]; rfl) (by rw [hPk.2.2.2.1.2.2]; rfl) (by simp [hOld99Len] : ((old99.drop 66).take 16).length = 16) ?_)
    · simp only [o6, n3]; sep_perm
    -- op 52: store .w8 at 29617 (`4#8`)
    rw [hs52]
    refine Entails.trans ?_ (arm64WpFuncM_step_store_at (addr := base + 29617#64) (v := .int .w8 4#8)
      (F := n2 ∗ n0 ∗ n3 ∗ n6 ∗ o1 ∗ o4 ∗ o7 ∗ o8 ∗ F_pk) hAl0 hPk.2.2.2.2.1.1
      (by rw [hPk.2.2.2.2.1.2.1]; rfl) (by rw [hPk.2.2.2.2.1.2.2]; rfl) (by simp [hOld99Len] : ((old99.drop 65).take 1).length = 1) ?_)
    · simp only [o5, n6]; sep_perm
    -- op 60: store .w8 at 29650 (`5#8`)
    rw [hs60]
    refine Entails.trans ?_ (arm64WpFuncM_step_store_at (addr := base + 29650#64) (v := .int .w8 5#8)
      (F := n2 ∗ n0 ∗ n3 ∗ n6 ∗ n5 ∗ o1 ∗ o4 ∗ o7 ∗ F_pk) hAl0 hPk.2.2.2.2.2.1.1
      (by rw [hPk.2.2.2.2.2.1.2.1]; rfl) (by rw [hPk.2.2.2.2.2.1.2.2]; rfl) (by simp [hOld99Len] : (old99.drop 98).length = 1) ?_)
    · simp only [o8, n5]; sep_perm
    -- op 67: store .w128 at 29601 (`sHi`)
    rw [hs67]
    refine Entails.trans ?_ (arm64WpFuncM_step_store_at (addr := base + 29601#64) (v := .v128 sHi)
      (F := n2 ∗ n0 ∗ n3 ∗ n6 ∗ n5 ∗ n8 ∗ o1 ∗ o7 ∗ F_pk) hAl0 hPk.2.2.2.2.2.2.1.1
      (by rw [hPk.2.2.2.2.2.2.1.2.1]; rfl) (by rw [hPk.2.2.2.2.2.2.1.2.2]; rfl) (by simp [hOld99Len] : ((old99.drop 49).take 16).length = 16) ?_)
    · simp only [o4, n8]; sep_perm
    -- op 72: store .w128 at 29634 (`sHi`)
    rw [hs72]
    refine Entails.trans ?_ (arm64WpFuncM_step_store_at (addr := base + 29634#64) (v := .v128 sHi)
      (F := n2 ∗ n0 ∗ n3 ∗ n6 ∗ n5 ∗ n8 ∗ n4 ∗ o1 ∗ F_pk) hAl0 hPk.2.2.2.2.2.2.2.1.1
      (by rw [hPk.2.2.2.2.2.2.2.1.2.1]; rfl) (by rw [hPk.2.2.2.2.2.2.2.1.2.2]; rfl) (by simp [hOld99Len] : ((old99.drop 82).take 16).length = 16) ?_)
    · simp only [o7, n4]; sep_perm
    -- op 78: store .w128 at 29568 (`sHi`)
    rw [hs78]
    refine Entails.trans ?_ (arm64WpFuncM_step_store_at (addr := base + 29568#64) (v := .v128 sHi)
      (F := n2 ∗ n0 ∗ n3 ∗ n6 ∗ n5 ∗ n8 ∗ n4 ∗ n7 ∗ F_pk) hAl0 hPk.2.2.2.2.2.2.2.2.1
      (by rw [hPk.2.2.2.2.2.2.2.2.2.1]; rfl) (by rw [hPk.2.2.2.2.2.2.2.2.2.2]; rfl) (by simp [hOld99Len] : ((old99.drop 16).take 16).length = 16) ?_)
    · simp only [o1, n7]; sep_perm
    -- Rejoin `pack99` into `stack2`
    let pack99 := (sigma ++ [3#8]) ++ (sigma ++ [4#8]) ++ (sigma ++ [5#8])
    have hPackLen : pack99.length = 99 := by simp [pack99, hSigLen]
    have hPackEq : pack99 =
        leBytes128 sLo ++ leBytes128 sHi ++ [3#8] ++
        leBytes128 sLo ++ leBytes128 sHi ++ [4#8] ++
        leBytes128 sLo ++ leBytes128 sHi ++ [5#8] := by
      have hApp := leBytes128_sigma_append hSigLen
      conv_lhs => simp only [pack99]; rw [← hApp]
      simp only [sLo, sHi, List.append_assoc]
    let stack2 := replaceSlice stack1 29552 99 pack99
    have hLen2 : stack2.length = 29968 := (replaceSlice_length hPackLen (by omega)).trans hLen1
    have hPres2 : ∀ i, i < 29968 → ¬ (29552 ≤ i ∧ i < 29651) → stack2[i]? = stack1[i]? :=
      fun _ _ hOut => replaceSlice_getElem?_outside hPackLen (by omega) hOut
    have hPack2 : (stack2.drop 29552).take 99 = pack99 := replaceSlice_slice hPackLen (by omega)
    -- Step 4: `b176` `ops 79..134` (24 aligned `.w128` zeroes on `buf0`)
    have hOps176_2 : (blk176.ops.drop 79).map PromotedOp.orig =
        ((blk176.ops.drop 79).take 56).map PromotedOp.orig ++ (blk176.ops.drop 135).map PromotedOp.orig :=
      list_drop_map_split PromotedOp.orig blk176.ops (a := 79) (b := 135) (by omega)
    rw [hOps176_2]
    let sbZ : SymBuf := { base := base, len := 29968, dq := .full, chunk16 := some (chunks16 stack2) }
    have hB0Z : ∀ i sb, ([sbZ])[i]? = some sb → sb.base = b0 i := by
      intro i sb h; rcases i with _ | _ <;> simp at h; subst h; rfl
    refine Entails.trans (Q := interpBufMem arm64V4Arch.logic [.init base .full stack2] ∗ F) ?_ ?_
    · rw [interpBufMem_arm64_init, interpBufMem_arm64_nil,
          ptsTo_replaceSlice (a := 29552) (n := 99) hPackLen (by omega) (by omega)]
      have hJ9 := ptsTo_join_9_pack (p := base + 29552#64)
        (c0 := leBytes128 sLo) (c1 := leBytes128 sHi) (c2 := [3#8])
        (c3 := leBytes128 sLo) (c4 := leBytes128 sHi) (c5 := [4#8])
        (c6 := leBytes128 sLo) (c7 := leBytes128 sHi) (c8 := [5#8])
        (by simp) (by simp) rfl (by simp) (by simp) rfl (by simp) (by simp) rfl
      rw [← hPackEq] at hJ9
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at hJ9
      rw [hJ9]; simp only [n0, n2, n3, n4, n5, n6, n7, n8, encodeLE_w128, encodeLE_w8, F_pk]; sep_perm
    refine arm64WpFuncM_of_stepMlKemOpsFast hB0Z genKpSymMap_ok hAl0
      (b176_zero_run base zetaBase r0 sLo sHi (chunks16 stack2))
      (MlKemV5BufSim.symBufsMatch_cons
        (by simpa [hLen2] using symBuf_matches_chunks16 base .full stack2 (by omega))
        MlKemV5BufSim.symBufsMatch_nil) ?_
    intro m135 hM135
    obtain ⟨c135, mNil135, rfl, hM135_0, hNil135⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hM135
    have := MlKemV5BufSim.symBufsMatch_nil_elim hNil135; subst this
    let fZ : Nat → BitVec 128 := fun k =>
      match lookupNat b176ZeroCache (16 * k) with | some v => v | none => chunks16 stack2 k
    have hMZRe : SymBuf.Matches { base := base, len := 29968, dq := .full, chunk16 := some fZ } c135 :=
      symBuf_rechunk16 (f := chunks16 stack2) rfl hM135_0 (fun _ _ => rfl)
    obtain ⟨stack3, rfl, hLen3, hCh3⟩ := symBuf_matches_chunks16_elim hMZRe
    have hPres3 : ∀ i, i < 29968 →
        ¬ (29072 ≤ i ∧ i < 29200) → ¬ (29664 ≤ i ∧ i < 29920) → stack3[i]? = stack2[i]? := by
      intro i hi h1 h2
      have hMiss := b176ZeroCache_miss (k := i / 16) (by omega) (by omega)
      have hEq16 : (stack3.drop (16 * (i / 16))).take 16 = (stack2.drop (16 * (i / 16))).take 16 := by
        rw [hCh3 (i / 16) (by omega)]; simp only [fZ, hMiss, chunks16]
        exact AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)
      exact getElem?_eq_of_drop_take_eq (i := i) hEq16 (by omega) (by omega)
    have hPres30 : ∀ i, i < 29968 → ¬ (17424 ≤ i ∧ i < 18960) → ¬ (29072 ≤ i ∧ i < 29200) →
        ¬ (29552 ≤ i ∧ i < 29651) → ¬ (29664 ≤ i ∧ i < 29920) → stack3[i]? = stack0[i]? :=
      fun i hi h1 h2 h3 h4 => (hPres3 i hi h2 h4).trans ((hPres2 i hi h3).trans (hPres1 i hi h1))
    have hPack3 : (stack3.drop 29552).take 99 = pack99 := by
      rw [← hPack2]
      exact drop_take_eq_of_forall_getElem? (by omega) (by omega) fun i hi1 hi2 =>
        hPres3 i (by omega) (by omega) (by omega)
    refine Entails.trans ?_ (hCont stack3 hLen3 hPres30 hPack3)
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm

/-- Part 1b (`b176` `ops 135..144` + `Term.br 177`): 4 desc1 stores + `keccak1f_ok` → `b177`. -/
private theorem genKpV5_b176_k1_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {base zetaBase : BitVec 64} {sigma stack3 : List (BitVec 8)}
    {regs : RegEnv} {F : SepProp}
    (hCalls : GenKpNoiseECallsOk envCtx)
    (hAb0 : ab 0 = base)
    (hBase : base.toNat + 29968 ≤ 2 ^ 64)
    (hLen3 : stack3.length = 29968)
    (hSigLen : sigma.length = 32)
    (hPack3 : (stack3.drop 29552).take 99 = (sigma ++ [3#8]) ++ (sigma ++ [4#8]) ++ (sigma ++ [5#8]))
    (hCont : ∀ (stack5 : List (BitVec 8)),
      stack5.length = 29968 →
      (∀ i, i < 29968 → ¬ (10032 ≤ i ∧ i < 10064) → ¬ (29664 ≤ i ∧ i < 29920) → stack5[i]? = stack3[i]?) →
      (stack5.drop 29664).take 256 = shake256List 128 (sigma ++ [3#8]) ++ shake256List 128 (sigma ++ [4#8]) →
      (stack5.drop 29618).take 33 = sigma ++ [5#8] →
      (ptsTo base .full stack5 ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost 177
          ((b177InitSArgs zetaBase).map (SymVal.eval (bases2 base 0#64))) regs) :
    (ptsTo base .full stack3 ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit
        (fun out => match out with
          | .jump nb nvs nrs =>
            arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost nb nvs nrs
          | .ret vals _ =>
            |==> (planKeptRes arm64V4Arch.logic mlkemV5GenKp_l1.allocas (keptAllocaPlan 29968) ab ∗ post vals))
        (fun vals =>
          |==> (planKeptRes arm64V4Arch.logic mlkemV5GenKp_l1.allocas (keptAllocaPlan 29968) ab ∗ tailPost vals))
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase
          ((blk176.ops.drop 135).map PromotedOp.orig)
          ((b176Senv135 zetaBase (.int .w64 (base + 17424#64))
              (word128OfBytesLE sigma 0) (word128OfBytesLE sigma 16)).map
            (SymVal.eval (bases2 base 0#64)))
          regs (fun env' regs' => evalPromotedTerm (Term.br 177 [0, 76, 45, 96, 109, 39, 108]) env' regs')) := by
  let b0 := bases2 base 0#64
  have hAl0 : ∀ slot sv, genKpAllocaMap slot = some sv → sv.eval b0 = .int .w64 (ab slot) :=
    genKpAllocaMap_ok hAb0 rfl
  let r0 : Val := .int .w64 (base + 17424#64)
  let sLo := word128OfBytesLE sigma 0
  let sHi := word128OfBytesLE sigma 16
  let pack99 := (sigma ++ [3#8]) ++ (sigma ++ [4#8]) ++ (sigma ++ [5#8])
  let oldD1 := (stack3.drop 10032).take 32
  have hOldD1Len : oldD1.length = 32 := by simp [oldD1, hLen3]
  have hs136 : (blk176.ops.drop 135).map PromotedOp.orig = ((blk176.ops.drop 135).take 1).map PromotedOp.orig ++ (PromotedOp.orig (.store .w64 0 44) :: (blk176.ops.drop 137).map PromotedOp.orig) := rfl
  have hs138 : (blk176.ops.drop 137).map PromotedOp.orig = ((blk176.ops.drop 137).take 1).map PromotedOp.orig ++ (PromotedOp.orig (.store .w64 0 72) :: (blk176.ops.drop 139).map PromotedOp.orig) := rfl
  have hs140 : (blk176.ops.drop 139).map PromotedOp.orig = ((blk176.ops.drop 139).take 1).map PromotedOp.orig ++ (PromotedOp.orig (.store .w64 0 38) :: (blk176.ops.drop 141).map PromotedOp.orig) := rfl
  have hs142 : (blk176.ops.drop 141).map PromotedOp.orig = ((blk176.ops.drop 141).take 1).map PromotedOp.orig ++ (PromotedOp.orig (.store .w64 0 74) :: (blk176.ops.drop 143).map PromotedOp.orig) := rfl
  have hD1_0 := b176_desc1_checks zetaBase r0 (.int .w64 0#64) sLo sHi
  let F_d1 := ptsTo base .full (stack3.take 10032) ∗ ptsTo (base + 10064#64) .full (stack3.drop 10064) ∗ F
  let d1o1 := ptsTo (base + 10040#64) .full ((oldD1.drop 8).take 8)
  let d1o2 := ptsTo (base + 10048#64) .full ((oldD1.drop 16).take 8)
  let d1o3 := ptsTo (base + 10056#64) .full (oldD1.drop 24)
  let d1n0 := ptsTo (base + 10032#64) .full (Val.encodeLE .w64 (.int .w64 (base + 29552#64)))
  let d1n1 := ptsTo (base + 10040#64) .full (Val.encodeLE .w64 (.int .w64 33#64))
  let d1n2 := ptsTo (base + 10048#64) .full (Val.encodeLE .w64 (.int .w64 (base + 29585#64)))
  rw [hs136]
  refine Entails.trans ?_ (arm64WpFuncM_step_store_at (addr := base + 10032#64) (v := .int .w64 (base + 29552#64))
    (F := d1o1 ∗ d1o2 ∗ d1o3 ∗ F_d1) hAl0 hD1_0.1.1
    (by rw [hD1_0.1.2.1]; rfl) (by rw [hD1_0.1.2.2]; rfl) (by simp [hOldD1Len] : (oldD1.take 8).length = 8) ?_)
  · rw [ptsTo_split_slice (a := 10032) (n := 32) (by omega) (by omega),
        ptsTo_split_4x8 hOldD1Len]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, d1o1, d1o2, d1o3, F_d1]; sep_perm
  rw [hs138]
  refine Entails.trans ?_ (arm64WpFuncM_step_store_at (addr := base + 10040#64) (v := .int .w64 33#64)
    (F := d1n0 ∗ d1o2 ∗ d1o3 ∗ F_d1) hAl0 hD1_0.2.1.1
    (by rw [hD1_0.2.1.2.1]; rfl) (by rw [hD1_0.2.1.2.2]; rfl) (by simp [hOldD1Len] : ((oldD1.drop 8).take 8).length = 8) ?_)
  · simp only [d1o1, d1n0]; sep_perm
  rw [hs140]
  refine Entails.trans ?_ (arm64WpFuncM_step_store_at (addr := base + 10048#64) (v := .int .w64 (base + 29585#64))
    (F := d1n0 ∗ d1n1 ∗ d1o3 ∗ F_d1) hAl0 hD1_0.2.2.1.1
    (by rw [hD1_0.2.2.1.2.1]; rfl) (by rw [hD1_0.2.2.1.2.2]; rfl) (by simp [hOldD1Len] : ((oldD1.drop 16).take 8).length = 8) ?_)
  · simp only [d1o2, d1n1]; sep_perm
  rw [hs142]
  refine Entails.trans ?_ (arm64WpFuncM_step_store_at (addr := base + 10056#64) (v := .int .w64 33#64)
    (F := d1n0 ∗ d1n1 ∗ d1n2 ∗ F_d1) hAl0 hD1_0.2.2.2.1.1
    (by rw [hD1_0.2.2.2.1.2.1]; rfl) (by rw [hD1_0.2.2.2.1.2.2]; rfl) (by simp [hOldD1Len] : (oldD1.drop 24).length = 8) ?_)
  · simp only [d1o3, d1n2]; sep_perm
  let desc1 := keccakSlicePairBytes (base + 29552#64) 33 (base + 29585#64) 33
  have hD1Len : desc1.length = 32 := keccakSlicePairBytes_length _ _ _ _
  let stack4 := replaceSlice stack3 10032 32 desc1
  have hLen4 : stack4.length = 29968 := (replaceSlice_length hD1Len (by omega)).trans hLen3
  have hPres4 : ∀ i, i < 29968 → ¬ (10032 ≤ i ∧ i < 10064) → stack4[i]? = stack3[i]? :=
    fun _ _ hOut => replaceSlice_getElem?_outside hD1Len (by omega) hOut
  have hS4D1 : (stack4.drop 10032).take 32 = desc1 := replaceSlice_slice hD1Len (by omega)
  have hS4Pack : (stack4.drop 29552).take 99 = pack99 := by
    dsimp only [pack99]
    rw [← hPack3]
    exact drop_take_eq_of_forall_getElem? (by omega) (by omega) fun i hi1 hi2 =>
      hPres4 i (by omega) (by omega)
  have hS4M0 : (stack4.drop 29552).take 33 = sigma ++ [3#8] := by
    have h := congrArg (List.take 33) hS4Pack
    rw [List.take_take, Nat.min_eq_left (by omega)] at h
    rw [h]; dsimp only [pack99]
    rw [List.append_assoc, List.take_left' (by simp [hSigLen])]
  have hS4M1 : (stack4.drop 29585).take 33 = sigma ++ [4#8] := by
    have h := congrArg (fun l => (l.drop 33).take 33) hS4Pack
    rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)] at h
    rw [h]; dsimp only [pack99]
    rw [List.append_assoc, List.drop_left' (by simp [hSigLen]), List.take_left' (by simp [hSigLen])]
  have hS4M2 : (stack4.drop 29618).take 33 = sigma ++ [5#8] := by
    have h := congrArg (fun l => (l.drop 66).take 33) hS4Pack
    rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)] at h
    rw [h]; dsimp only [pack99]
    rw [List.drop_left' (by simp [hSigLen]), List.take_of_length_le (by simp [hSigLen])]
  -- `op 143`: `keccak1f_ok`
  have hs143 : (blk176.ops.drop 143).map PromotedOp.orig = ([] : List Op).map PromotedOp.orig ++ (PromotedOp.orig (.call 8 2 [72, 68, 61, 66, 54]) :: (blk176.ops.drop 144).map PromotedOp.orig) := rfl
  rw [hs143]
  let k1a0 := stack4.take 10032
  let k1a1 := (stack4.drop 10064).take 19488
  let k1a2 := (stack4.drop 29618).take 46
  let k1o0 := (stack4.drop 29664).take 128
  let k1o1 := (stack4.drop 29792).take 128
  let k1a3 := stack4.drop 29920
  have hS4Split : stack4 = k1a0 ++ desc1 ++ k1a1 ++ (sigma ++ [3#8]) ++ (sigma ++ [4#8]) ++ k1a2 ++ k1o0 ++ k1o1 ++ k1a3 := by
    have hTD : ∀ (a b : Nat), a ≤ b → b ≤ stack4.length → stack4.take a ++ (stack4.drop a).take (b - a) = stack4.take b := by
      intro a b hab hb
      rw [← List.take_append_drop a (stack4.take b), List.take_take, Nat.min_eq_left hab, List.drop_take]
    rw [← hS4D1, ← hS4M0, ← hS4M1]
    have h1 := hTD 10032 10064 (by omega) (by omega)
    have h2 := hTD 10064 29552 (by omega) (by omega)
    have h3 := hTD 29552 29585 (by omega) (by omega)
    have h4 := hTD 29585 29618 (by omega) (by omega)
    have h5 := hTD 29618 29664 (by omega) (by omega)
    have h6 := hTD 29664 29792 (by omega) (by omega)
    have h7 := hTD 29792 29920 (by omega) (by omega)
    simp only [k1a0, k1a1, k1a2, k1o0, k1o1, k1a3]
    rw [h1, h2, h3, h4, h5, h6, h7, List.take_append_drop]
  have hK1Spec := hCalls.keccak1f_ok 128 (base + 29552#64) (base + 29585#64) (sigma ++ [3#8]) (sigma ++ [4#8]) k1o0 k1o1
  let F_k1 := ptsTo base .full k1a0 ∗ ptsTo (base + 10064#64) .full k1a1 ∗
              ptsTo (base + 29618#64) .full k1a2 ∗ ptsTo (base + 29920#64) .full k1a3 ∗ F
  refine arm64WpFuncM_step_call_at _
    (args := [.int .w64 (base + 10032#64), .int .w64 (base + 29664#64), .int .w64 128#64, .int .w64 (base + 29792#64), .int .w64 128#64])
    hAl0 rfl (by rw [hD1_0.2.2.2.2.1]; rfl) hK1Spec (F := F_k1) ?_ ?_
  · have hJoinD1 : (F_d1 ∗ ptsTo (base + 10032#64) .full (Val.encodeLE .w64 (.int .w64 (base + 29552#64))) ∗
        ptsTo (base + 10040#64) .full (Val.encodeLE .w64 (.int .w64 33#64)) ∗
        ptsTo (base + 10048#64) .full (Val.encodeLE .w64 (.int .w64 (base + 29585#64))) ∗
        ptsTo (base + 10056#64) .full (Val.encodeLE .w64 (.int .w64 33#64))) ⊢
        (ptsTo base .full stack4 ∗ F) := by
      rw [ptsTo_replaceSlice (a := 10032) (n := 32) hD1Len (by omega) (by omega)]
      have hKP := ptsTo_keccakSlicePair (base + 10032#64) (base + 29552#64) (base + 29585#64) 33 33
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at hKP
      rw [show desc1 = keccakSlicePairBytes (base + 29552#64) 33 (base + 29585#64) 33 from rfl, hKP]
      simp only [encodeLE_w64, F_d1]; sep_perm
    have hK1Split := ptsTo_join_k1 (base := base)
      (a0 := k1a0) (d1 := desc1) (a1 := k1a1) (m0 := sigma ++ [3#8]) (m1 := sigma ++ [4#8])
      (a2 := k1a2) (o0 := k1o0) (o1 := k1o1) (a3 := k1a3)
      (by simp [k1a0, hLen4]) hD1Len (by simp [k1a1, hLen4])
      (by simp [hSigLen]) (by simp [hSigLen]) (by simp [k1a2, hLen4])
      (by simp [k1o0, hLen4]) (by simp [k1o1, hLen4]) (by simp [k1a3, hLen4])
    rw [← hS4Split] at hK1Split
    have hK1Pure :
        (128 = 32 ∨ 128 = 128) ∧ 128#64 = BitVec.ofNat 64 128 ∧ 128#64 = BitVec.ofNat 64 128 ∧
        (sigma ++ [3#8]).length = (sigma ++ [4#8]).length ∧ (sigma ++ [3#8]).length < 2 ^ 32 ∧
        (base + 29552#64).toNat + (sigma ++ [3#8]).length ≤ 2 ^ 64 ∧
        (base + 29585#64).toNat + (sigma ++ [4#8]).length ≤ 2 ^ 64 ∧
        k1o0.length = 128 ∧ k1o1.length = 128 := by
      refine ⟨Or.inr rfl, rfl, rfl, by simp [hSigLen], by simp [hSigLen],
        bitvec64_add_toNat_le hBase (by simp [hSigLen]),
        bitvec64_add_toNat_le hBase (by simp [hSigLen]), by simp [k1o0, hLen4], by simp [k1o1, hLen4]⟩
    refine Entails.trans (Q := ptsTo base .full stack4 ∗ F)
      (Entails.trans (by simp only [d1n0, d1n1, d1n2]; sep_perm) hJoinD1) ?_
    rw [hK1Split, keccak2_136_1fFullV4Spec_pre]
    simp only [show (sigma ++ [3#8]).length = 33 by simp [hSigLen],
      show (sigma ++ [4#8]).length = 33 by simp [hSigLen]] at hK1Pure ⊢
    exact entails_pure_in_sep hK1Pure (by simp only [desc1, F_k1]; sep_perm)
  · intro rets1
    rw [keccak2_136_1fFullV4Spec_post]
    simp only [show (sigma ++ [3#8]).length = 33 by simp [hSigLen],
      show (sigma ++ [4#8]).length = 33 by simp [hSigLen]]
    refine entails_elim_pure_6 fun hRets1Len => ?_
    obtain ⟨r1, rfl⟩ : ∃ r1, rets1 = [r1] := by
      rcases rets1 with _ | ⟨r1, _ | _⟩
      · simp at hRets1Len
      · exact ⟨r1, rfl⟩
      · simp at hRets1Len
    let prf0 := shake256List 128 (sigma ++ [3#8])
    let prf1 := shake256List 128 (sigma ++ [4#8])
    have hPrf0Len : prf0.length = 128 := shake256List_len 128 _
    have hPrf1Len : prf1.length = 128 := shake256List_len 128 _
    let stack5 := k1a0 ++ desc1 ++ k1a1 ++ (sigma ++ [3#8]) ++ (sigma ++ [4#8]) ++ k1a2 ++ prf0 ++ prf1 ++ k1a3
    have hS5Eq : stack5 = replaceSlice stack4 29664 256 (prf0 ++ prf1) := by
      have hPref : (k1a0 ++ desc1 ++ k1a1 ++ (sigma ++ [3#8]) ++ (sigma ++ [4#8]) ++ k1a2).length = 29664 := by
        simp [k1a0, hD1Len, k1a1, k1a2, hLen4, hSigLen]
      have hS4Pref : stack4 = (k1a0 ++ desc1 ++ k1a1 ++ (sigma ++ [3#8]) ++ (sigma ++ [4#8]) ++ k1a2) ++
          (k1o0 ++ k1o1 ++ k1a3) := by
        rw [hS4Split]; simp only [List.append_assoc]
      have hTk : stack4.take 29664 = k1a0 ++ desc1 ++ k1a1 ++ (sigma ++ [3#8]) ++ (sigma ++ [4#8]) ++ k1a2 := by
        rw [hS4Pref, List.take_left' hPref]
      simp only [replaceSlice, hTk, stack5, k1a3, List.append_assoc]
    have hLen5 : stack5.length = 29968 := by rw [hS5Eq]; exact (replaceSlice_length (by simp [hPrf0Len, hPrf1Len]) (by omega)).trans hLen4
    have hPres5 : ∀ i, i < 29968 → ¬ (29664 ≤ i ∧ i < 29920) → stack5[i]? = stack4[i]? := by
      intro i _ hOut; rw [hS5Eq]; exact replaceSlice_getElem?_outside (by simp [hPrf0Len, hPrf1Len]) (by omega) hOut
    have hPres53 : ∀ i, i < 29968 → ¬ (10032 ≤ i ∧ i < 10064) → ¬ (29664 ≤ i ∧ i < 29920) → stack5[i]? = stack3[i]? :=
      fun i hi h1 h2 => (hPres5 i hi h2).trans (hPres4 i hi h1)
    have hS5P01 : (stack5.drop 29664).take 256 = prf0 ++ prf1 := by
      rw [hS5Eq]; exact replaceSlice_slice (by simp [hPrf0Len, hPrf1Len]) (by omega)
    have hS5M2 : (stack5.drop 29618).take 33 = sigma ++ [5#8] := by
      rw [← hS4M2]; exact drop_take_eq_of_forall_getElem? (by omega) (by omega) fun i hi1 hi2 =>
        hPres5 i (by omega) (by omega)
    -- Step `op 144` + `Term.br 177`
    have hEnv144 : [r1].reverse ++ (b176Senv142 zetaBase r0 sLo sHi).map (SymVal.eval b0) =
        (.val r1 :: b176Senv142 zetaBase r0 sLo sHi).map (SymVal.eval b0) := rfl
    rw [hEnv144]
    have hOps144 : (blk176.ops.drop 144).map PromotedOp.orig = (blk176.ops.drop 144).map PromotedOp.orig ++ [] := by simp
    rw [hOps144]
    have hD1_r1 := b176_desc1_checks zetaBase r0 r1 sLo sHi
    refine Entails.trans (Q := interpBufMem arm64V4Arch.logic [] ∗ (ptsTo base .full stack5 ∗ F)) ?_ ?_
    · have hK1Join := ptsTo_join_k1 (base := base)
        (a0 := k1a0) (d1 := desc1) (a1 := k1a1) (m0 := sigma ++ [3#8]) (m1 := sigma ++ [4#8])
        (a2 := k1a2) (o0 := prf0) (o1 := prf1) (a3 := k1a3)
        (by simp [k1a0, hLen4]) hD1Len (by simp [k1a1, hLen4])
        (by simp [hSigLen]) (by simp [hSigLen]) (by simp [k1a2, hLen4])
        hPrf0Len hPrf1Len (by simp [k1a3, hLen4])
      rw [interpBufMem_arm64_nil, hK1Join]; simp only [desc1, F_k1]; sep_perm
    refine arm64WpFuncM_of_stepMlKemOpsFast (fun _ _ h => by simp at h) genKpSymMap_ok hAl0
      hD1_r1.2.2.2.2.2.1 MlKemV5BufSim.symBufsMatch_nil ?_
    intro m145 hM145
    have := MlKemV5BufSim.symBufsMatch_nil_elim hM145; subst this
    simp only [interpBufMem_arm64_nil, evalPromotedOps, evalPromotedTerm, envGetList_map_eval,
      hD1_r1.2.2.2.2.2.2, arm64WpFuncM_ret]
    refine Entails.trans (Q := ptsTo base .full stack5 ∗ F) (by sep_perm)
      (hCont stack5 hLen5 hPres53 hS5P01 hS5M2)

/-- Part 1c (`b177..b178 → b179`): 4 desc2 stores + `keccak1fSingle_ok` + 24 `.w128` copies → `b179`. -/
private theorem genKpV5_b177_b178_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {base zetaBase : BitVec 64} {sigma stack5 : List (BitVec 8)}
    {regs : RegEnv} {F : SepProp}
    (hCalls : GenKpNoiseECallsOk envCtx)
    (hAb0 : ab 0 = base)
    (hBase : base.toNat + 29968 ≤ 2 ^ 64)
    (hLen5 : stack5.length = 29968)
    (hSigLen : sigma.length = 32)
    (hS5P01 : (stack5.drop 29664).take 256 = shake256List 128 (sigma ++ [3#8]) ++ shake256List 128 (sigma ++ [4#8]))
    (hS5M2 : (stack5.drop 29618).take 33 = sigma ++ [5#8])
    (hCont : ∀ (stackP : List (BitVec 8)),
      stackP.length = 29968 →
      (∀ i, i < 29968 → ¬ (10032 ≤ i ∧ i < 10160) → ¬ (27888 ≤ i ∧ i < 28272) →
        ¬ (29072 ≤ i ∧ i < 29200) → stackP[i]? = stack5[i]?) →
      (stackP.drop 27888).take 128 = shake256List 128 (sigma ++ [3#8]) →
      (stackP.drop 28016).take 128 = shake256List 128 (sigma ++ [4#8]) →
      (stackP.drop 28144).take 128 = shake256List 128 (sigma ++ [5#8]) →
      (ptsTo base .full stackP ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost 179
          ((b179ValSArgs (base + 27888#64) (base + 17440#64) (base + 10032#64) (base + 30032#64) zetaBase 0).map
            (SymVal.eval (bases2 base 0#64)))
          regs) :
    (ptsTo base .full stack5 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost 177
        ((b177InitSArgs zetaBase).map (SymVal.eval (bases2 base 0#64))) regs := by
  let b0 := bases2 base 0#64
  have hAl0 : ∀ slot sv, genKpAllocaMap slot = some sv → sv.eval b0 = .int .w64 (ab slot) :=
    genKpAllocaMap_ok hAb0 rfl
  let prf0 := shake256List 128 (sigma ++ [3#8])
  let prf1 := shake256List 128 (sigma ++ [4#8])
  have hPrf0Len : prf0.length = 128 := shake256List_len 128 _
  have hPrf1Len : prf1.length = 128 := shake256List_len 128 _
  refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_genKp)
  rw [evalPromotedBlockStep_of_eq _ _ _ _ _ _ blk177_eq, promoteBlock_keptAllocaPlan_ops, blk177_term]
  rw [← List.map_reverse]
  -- Step 6: `b177` `ops 0..19` (4 `.w64` desc2 stores at `27888..27920`) + `op 20` (`keccak1fSingle_ok`)
  let oldD2 := (stack5.drop 27888).take 32
  have hOldD2Len : oldD2.length = 32 := by simp [oldD2, hLen5]
  have hD2 := b177_desc2_checks zetaBase
  have ht13 : blk177.ops.map PromotedOp.orig = (blk177.ops.take 13).map PromotedOp.orig ++ (PromotedOp.orig (.store .w64 0 14) :: (blk177.ops.drop 14).map PromotedOp.orig) := by
    simpa [List.drop_zero] using
      list_drop_map_split_at PromotedOp.orig blk177.ops (a := 0) (b := 13) (by omega) rfl
  have ht15 : (blk177.ops.drop 14).map PromotedOp.orig = ((blk177.ops.drop 14).take 1).map PromotedOp.orig ++ (PromotedOp.orig (.store .w64 0 19) :: (blk177.ops.drop 16).map PromotedOp.orig) := rfl
  have ht17 : (blk177.ops.drop 16).map PromotedOp.orig = ((blk177.ops.drop 16).take 1).map PromotedOp.orig ++ (PromotedOp.orig (.store .w64 0 16) :: (blk177.ops.drop 18).map PromotedOp.orig) := rfl
  have ht19 : (blk177.ops.drop 18).map PromotedOp.orig = ((blk177.ops.drop 18).take 1).map PromotedOp.orig ++ (PromotedOp.orig (.store .w64 0 21) :: (blk177.ops.drop 20).map PromotedOp.orig) := rfl
  let F_d2 := ptsTo base .full (stack5.take 27888) ∗ ptsTo (base + 27920#64) .full (stack5.drop 27920) ∗ F
  let d2o1 := ptsTo (base + 27896#64) .full ((oldD2.drop 8).take 8)
  let d2o2 := ptsTo (base + 27904#64) .full ((oldD2.drop 16).take 8)
  let d2o3 := ptsTo (base + 27912#64) .full (oldD2.drop 24)
  let d2n0 := ptsTo (base + 27888#64) .full (Val.encodeLE .w64 (.int .w64 (base + 29618#64)))
  let d2n1 := ptsTo (base + 27896#64) .full (Val.encodeLE .w64 (.int .w64 33#64))
  let d2n2 := ptsTo (base + 27904#64) .full (Val.encodeLE .w64 (.int .w64 (base + 29618#64)))
  rw [ht13]
  refine Entails.trans ?_ (arm64WpFuncM_step_store_at (addr := base + 27888#64) (v := .int .w64 (base + 29618#64))
    (F := d2o1 ∗ d2o2 ∗ d2o3 ∗ F_d2) hAl0 hD2.1.1
    (by rw [hD2.1.2.1]; rfl) (by rw [hD2.1.2.2]; rfl) (by simp [hOldD2Len] : (oldD2.take 8).length = 8) ?_)
  · rw [ptsTo_split_slice (a := 27888) (n := 32) (by omega) (by omega), ptsTo_split_4x8 hOldD2Len]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, d2o1, d2o2, d2o3, F_d2]; sep_perm
  rw [ht15]
  refine Entails.trans ?_ (arm64WpFuncM_step_store_at (addr := base + 27896#64) (v := .int .w64 33#64)
    (F := d2n0 ∗ d2o2 ∗ d2o3 ∗ F_d2) hAl0 hD2.2.1.1
    (by rw [hD2.2.1.2.1]; rfl) (by rw [hD2.2.1.2.2]; rfl) (by simp [hOldD2Len] : ((oldD2.drop 8).take 8).length = 8) ?_)
  · simp only [d2o1, d2n0]; sep_perm
  rw [ht17]
  refine Entails.trans ?_ (arm64WpFuncM_step_store_at (addr := base + 27904#64) (v := .int .w64 (base + 29618#64))
    (F := d2n0 ∗ d2n1 ∗ d2o3 ∗ F_d2) hAl0 hD2.2.2.1.1
    (by rw [hD2.2.2.1.2.1]; rfl) (by rw [hD2.2.2.1.2.2]; rfl) (by simp [hOldD2Len] : ((oldD2.drop 16).take 8).length = 8) ?_)
  · simp only [d2o2, d2n1]; sep_perm
  rw [ht19]
  refine Entails.trans ?_ (arm64WpFuncM_step_store_at (addr := base + 27912#64) (v := .int .w64 33#64)
    (F := d2n0 ∗ d2n1 ∗ d2n2 ∗ F_d2) hAl0 hD2.2.2.2.1.1
    (by rw [hD2.2.2.2.1.2.1]; rfl) (by rw [hD2.2.2.2.1.2.2]; rfl) (by simp [hOldD2Len] : (oldD2.drop 24).length = 8) ?_)
  · simp only [d2o3, d2n2]; sep_perm
  let desc2 := keccakSlicePairBytes (base + 29618#64) 33 (base + 29618#64) 33
  have hD2Len : desc2.length = 32 := keccakSlicePairBytes_length _ _ _ _
  let stack6 := replaceSlice stack5 27888 32 desc2
  have hLen6 : stack6.length = 29968 := (replaceSlice_length hD2Len (by omega)).trans hLen5
  have hPres6 : ∀ i, i < 29968 → ¬ (27888 ≤ i ∧ i < 27920) → stack6[i]? = stack5[i]? :=
    fun _ _ hOut => replaceSlice_getElem?_outside hD2Len (by omega) hOut
  have hS6D2 : (stack6.drop 27888).take 32 = desc2 := replaceSlice_slice hD2Len (by omega)
  have hS6M2 : (stack6.drop 29618).take 33 = sigma ++ [5#8] := by
    rw [← hS5M2]; exact drop_take_eq_of_forall_getElem? (by omega) (by omega) fun i hi1 hi2 =>
      hPres6 i (by omega) (by omega)
  -- `b177` `op 20`: `keccak1fSingle_ok`
  have ht20 : (blk177.ops.drop 20).map PromotedOp.orig = ([] : List Op).map PromotedOp.orig ++ (PromotedOp.orig (.call 8 2 [12, 10, 6, 8, 4]) :: (blk177.ops.drop 21).map PromotedOp.orig) := rfl
  rw [ht20]
  let k2b0 := stack6.take 10032
  let k2o1 := (stack6.drop 10032).take 128
  let k2b1 := (stack6.drop 10160).take 17728
  let k2b2 := (stack6.drop 27920).take 1152
  let k2o0 := (stack6.drop 29072).take 128
  let k2b3 := (stack6.drop 29200).take 418
  let k2b4 := stack6.drop 29651
  have hS6Split : stack6 = k2b0 ++ k2o1 ++ k2b1 ++ desc2 ++ k2b2 ++ k2o0 ++ k2b3 ++ (sigma ++ [5#8]) ++ k2b4 := by
    have hTD : ∀ (a b : Nat), a ≤ b → b ≤ stack6.length → stack6.take a ++ (stack6.drop a).take (b - a) = stack6.take b := by
      intro a b hab hb
      rw [← List.take_append_drop a (stack6.take b), List.take_take, Nat.min_eq_left hab, List.drop_take]
    rw [← hS6D2, ← hS6M2]
    have h1 := hTD 10032 10160 (by omega) (by omega)
    have h2 := hTD 10160 27888 (by omega) (by omega)
    have h3 := hTD 27888 27920 (by omega) (by omega)
    have h4 := hTD 27920 29072 (by omega) (by omega)
    have h5 := hTD 29072 29200 (by omega) (by omega)
    have h6 := hTD 29200 29618 (by omega) (by omega)
    have h7 := hTD 29618 29651 (by omega) (by omega)
    simp only [k2b0, k2o1, k2b1, k2b2, k2o0, k2b3, k2b4]
    rw [h1, h2, h3, h4, h5, h6, h7, List.take_append_drop]
  have hK2Spec := hCalls.keccak1fSingle_ok 128 (base + 29618#64) (sigma ++ [5#8]) k2o0 k2o1
  let F_k2 := ptsTo base .full k2b0 ∗ ptsTo (base + 10160#64) .full k2b1 ∗
              ptsTo (base + 27920#64) .full k2b2 ∗ ptsTo (base + 29200#64) .full k2b3 ∗
              ptsTo (base + 29651#64) .full k2b4 ∗ F
  refine arm64WpFuncM_step_call_at _
    (args := [.int .w64 (base + 27888#64), .int .w64 (base + 29072#64), .int .w64 128#64, .int .w64 (base + 10032#64), .int .w64 128#64])
    hAl0 rfl (by rw [hD2.2.2.2.2]; rfl) hK2Spec (F := F_k2) ?_ ?_
  · have hJoinD2 : (F_d2 ∗ ptsTo (base + 27888#64) .full (Val.encodeLE .w64 (.int .w64 (base + 29618#64))) ∗
        ptsTo (base + 27896#64) .full (Val.encodeLE .w64 (.int .w64 33#64)) ∗
        ptsTo (base + 27904#64) .full (Val.encodeLE .w64 (.int .w64 (base + 29618#64))) ∗
        ptsTo (base + 27912#64) .full (Val.encodeLE .w64 (.int .w64 33#64))) ⊢
        (ptsTo base .full stack6 ∗ F) := by
      rw [ptsTo_replaceSlice (a := 27888) (n := 32) hD2Len (by omega) (by omega)]
      have hKP := ptsTo_keccakSlicePair (base + 27888#64) (base + 29618#64) (base + 29618#64) 33 33
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at hKP
      rw [show desc2 = keccakSlicePairBytes (base + 29618#64) 33 (base + 29618#64) 33 from rfl, hKP]
      simp only [encodeLE_w64, F_d2]; sep_perm
    have hK2Split := ptsTo_join_k2 (base := base)
      (b0 := k2b0) (o1 := k2o1) (b1 := k2b1) (d2 := desc2) (b2 := k2b2) (o0 := k2o0)
      (b3 := k2b3) (m2 := sigma ++ [5#8]) (b4 := k2b4)
      (by simp [k2b0, hLen6]) (by simp [k2o1, hLen6]) (by simp [k2b1, hLen6])
      hD2Len (by simp [k2b2, hLen6]) (by simp [k2o0, hLen6])
      (by simp [k2b3, hLen6]) (by simp [hSigLen]) (by simp [k2b4, hLen6])
    rw [← hS6Split] at hK2Split
    have hK2Pure :
        (128 = 32 ∨ 128 = 128) ∧ 128#64 = BitVec.ofNat 64 128 ∧ 128#64 = BitVec.ofNat 64 128 ∧
        (sigma ++ [5#8]).length < 2 ^ 32 ∧
        (base + 29618#64).toNat + (sigma ++ [5#8]).length ≤ 2 ^ 64 ∧
        k2o0.length = 128 ∧ k2o1.length = 128 :=
      ⟨Or.inr rfl, rfl, rfl, by simp [hSigLen], bitvec64_add_toNat_le hBase (by simp [hSigLen]),
       by simp [k2o0, hLen6], by simp [k2o1, hLen6]⟩
    refine Entails.trans (Q := ptsTo base .full stack6 ∗ F)
      (Entails.trans (by simp only [d2n0, d2n1, d2n2]; sep_perm) hJoinD2) ?_
    rw [hK2Split, keccak2_136_1fSingleFullV4Spec_pre]
    simp only [show (sigma ++ [5#8]).length = 33 by simp [hSigLen]] at hK2Pure ⊢
    exact entails_pure_in_sep hK2Pure (by simp only [desc2, F_k2]; sep_perm)
  · intro rets2
    rw [keccak2_136_1fSingleFullV4Spec_post]
    simp only [show (sigma ++ [5#8]).length = 33 by simp [hSigLen]]
    refine entails_elim_pure_5 fun hRets2Len => ?_
    obtain ⟨r2, rfl⟩ : ∃ r2, rets2 = [r2] := by
      rcases rets2 with _ | ⟨r2, _ | _⟩
      · simp at hRets2Len
      · exact ⟨r2, rfl⟩
      · simp at hRets2Len
    let prf2 := shake256List 128 (sigma ++ [5#8])
    have hPrf2Len : prf2.length = 128 := shake256List_len 128 _
    let stack7 := k2b0 ++ prf2 ++ k2b1 ++ desc2 ++ k2b2 ++ prf2 ++ k2b3 ++ (sigma ++ [5#8]) ++ k2b4
    have hLen7 : stack7.length = 29968 := by
      simp [stack7, k2b0, k2b1, hD2Len, k2b2, k2b3, k2b4, hLen6, hSigLen, hPrf2Len]
    have hPres7 : ∀ i, i < 29968 →
        ¬ (10032 ≤ i ∧ i < 10160) → ¬ (29072 ≤ i ∧ i < 29200) → stack7[i]? = stack6[i]? := by
      intro i hi h1 h2
      conv_rhs => rw [hS6Split]
      simp only [stack7, List.append_assoc]
      have hL0 : k2b0.length = 10032 := by simp [k2b0, hLen6]
      have hLo1 : k2o1.length = 128 := by simp [k2o1, hLen6]
      have hL1 : k2b1.length = 17728 := by simp [k2b1, hLen6]
      have hLd : desc2.length = 32 := hD2Len
      have hL2 : k2b2.length = 1152 := by simp [k2b2, hLen6]
      have hLo0 : k2o0.length = 128 := by simp [k2o0, hLen6]
      by_cases c1 : i < 10032
      · rw [List.getElem?_append_left (l₁ := k2b0) (by omega),
            List.getElem?_append_left (l₁ := k2b0) (by omega)]
      · rw [List.getElem?_append_right (l₁ := k2b0) (by omega),
            List.getElem?_append_right (l₁ := k2b0) (by omega), hL0]
        rw [List.getElem?_append_right (l₁ := prf2) (by omega),
            List.getElem?_append_right (l₁ := k2o1) (by omega), hPrf2Len, hLo1]
        by_cases c2 : i - 10032 - 128 < 17728 + 32 + 1152
        · have hMidLen : (k2b1 ++ desc2 ++ k2b2).length = 17728 + 32 + 1152 := by simp [hL1, hLd, hL2]
          rw [← List.append_assoc k2b1 desc2, ← List.append_assoc (k2b1 ++ desc2) k2b2,
              ← List.append_assoc k2b1 desc2, ← List.append_assoc (k2b1 ++ desc2) k2b2,
              List.getElem?_append_left (l₁ := k2b1 ++ desc2 ++ k2b2) (by omega),
              List.getElem?_append_left (l₁ := k2b1 ++ desc2 ++ k2b2) (by omega)]
        · have hMidLen : (k2b1 ++ desc2 ++ k2b2).length = 17728 + 32 + 1152 := by simp [hL1, hLd, hL2]
          rw [← List.append_assoc k2b1 desc2, ← List.append_assoc (k2b1 ++ desc2) k2b2,
              ← List.append_assoc k2b1 desc2, ← List.append_assoc (k2b1 ++ desc2) k2b2,
              List.getElem?_append_right (l₁ := k2b1 ++ desc2 ++ k2b2) (by omega),
              List.getElem?_append_right (l₁ := k2b1 ++ desc2 ++ k2b2) (by omega), hMidLen]
          rw [List.getElem?_append_right (l₁ := prf2) (by omega),
              List.getElem?_append_right (l₁ := k2o0) (by omega), hPrf2Len, hLo0]
    have hS7P0 : (stack7.drop 29664).take 128 = prf0 := by
      have hP01 : (stack7.drop 29664).take 256 = prf0 ++ prf1 := by
        rw [← hS5P01]
        exact drop_take_eq_of_forall_getElem? (by omega) (by omega) fun i hi1 hi2 =>
          (hPres7 i (by omega) (by omega) (by omega)).trans (hPres6 i (by omega) (by omega))
      have h := congrArg (List.take 128) hP01
      simpa [List.take_take, List.take_left' hPrf0Len] using h
    have hS7P1 : (stack7.drop 29792).take 128 = prf1 := by
      have hP01 : (stack7.drop 29664).take 256 = prf0 ++ prf1 := by
        rw [← hS5P01]
        exact drop_take_eq_of_forall_getElem? (by omega) (by omega) fun i hi1 hi2 =>
          (hPres7 i (by omega) (by omega) (by omega)).trans (hPres6 i (by omega) (by omega))
      have h := congrArg (fun l => (l.drop 128).take 128) hP01
      rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega),
          List.drop_left' hPrf0Len, List.take_of_length_le (l := prf1) (by omega)] at h
      exact h
    have hS7P2 : (stack7.drop 29072).take 128 = prf2 := by
      have hPref : (k2b0 ++ prf2 ++ k2b1 ++ desc2 ++ k2b2).length = 29072 := by
        simp [k2b0, k2b1, hD2Len, k2b2, hLen6, hPrf2Len]
      have hS7Pref : stack7 = (k2b0 ++ prf2 ++ k2b1 ++ desc2 ++ k2b2) ++ (prf2 ++ k2b3 ++ (sigma ++ [5#8]) ++ k2b4) := by
        simp only [stack7, List.append_assoc]
      rw [hS7Pref, List.drop_left' hPref, List.append_assoc, List.append_assoc, List.take_left' hPrf2Len]
    -- Step 7: `b177` `ops 21..136` + `Term.br 178` + `b178` `ops 0..37` + `Term.br 179`
    have hEnv21 : [r2].reverse ++ (b177Senv19 zetaBase).map (SymVal.eval b0) =
        (.val r2 :: b177Senv19 zetaBase).map (SymVal.eval b0) := rfl
    rw [hEnv21]
    have hOps21 : (blk177.ops.drop 21).map PromotedOp.orig = (blk177.ops.drop 21).map PromotedOp.orig ++ [] := by simp
    rw [hOps21]
    obtain ⟨⟨e177, sbufs177⟩, hStep177, hMap177⟩ :=
      Option.map_eq_some_iff.mp (b177_copy_run base zetaBase r2 (chunks16 stack7))
    obtain ⟨hArgs177, rfl⟩ := Prod.mk.inj hMap177
    let sbC7 : SymBuf := { base := base, len := 29968, dq := .full, chunk16 := some (chunks16 stack7) }
    have hB0C7 : ∀ i sb, ([sbC7])[i]? = some sb → sb.base = b0 i := by
      intro i sb h; rcases i with _ | _ <;> simp at h; subst h; rfl
    refine Entails.trans (Q := interpBufMem arm64V4Arch.logic [.init base .full stack7] ∗ F) ?_ ?_
    · have hK2Join := ptsTo_join_k2 (base := base)
        (b0 := k2b0) (o1 := prf2) (b1 := k2b1) (d2 := desc2) (b2 := k2b2) (o0 := prf2)
        (b3 := k2b3) (m2 := sigma ++ [5#8]) (b4 := k2b4)
        (by simp [k2b0, hLen6]) hPrf2Len (by simp [k2b1, hLen6])
        hD2Len (by simp [k2b2, hLen6]) hPrf2Len
        (by simp [k2b3, hLen6]) (by simp [hSigLen]) (by simp [k2b4, hLen6])
      rw [interpBufMem_arm64_init, interpBufMem_arm64_nil, hK2Join]; simp only [desc2, F_k2]; sep_perm
    refine arm64WpFuncM_of_stepMlKemOpsFast hB0C7 genKpSymMap_ok hAl0 hStep177
      (MlKemV5BufSim.symBufsMatch_cons
        (by simpa [hLen7] using symBuf_matches_chunks16 base .full stack7 (by omega))
        MlKemV5BufSim.symBufsMatch_nil) ?_
    intro m178 hM178
    simp only [evalPromotedOps, evalPromotedTerm, envGetList_map_eval, hArgs177, arm64WpFuncM_ret]
    -- Enter `b178`
    refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_genKp)
    rw [evalPromotedBlockStep_of_eq _ _ _ _ _ _ blk178_eq, promoteBlock_keptAllocaPlan_ops, blk178_term]
    rw [← List.map_reverse]
    have hOps178 : blk178.ops.map PromotedOp.orig = blk178.ops.map PromotedOp.orig ++ [] := by simp
    rw [hOps178]
    obtain ⟨⟨e178, sbufs178⟩, hStep178, hMap178⟩ :=
      Option.map_eq_some_iff.mp (b178_copy_run base zetaBase (chunks16 stack7))
    obtain ⟨hArgs178, rfl⟩ := Prod.mk.inj hMap178
    let sb8 : SymBuf :=
      { base := base, len := 29968, dq := .full, chunk16 := some (chunks16 stack7),
        cache16 := b177CopyCache (chunks16 stack7) }
    have hB0C8 : ∀ i sb, ([sb8])[i]? = some sb → sb.base = b0 i := by
      intro i sb h; rcases i with _ | _ <;> simp at h; subst h; rfl
    refine arm64WpFuncM_of_stepMlKemOpsFast hB0C8 genKpSymMap_ok hAl0 hStep178 hM178 ?_
    intro m179 hM179
    simp only [evalPromotedOps, evalPromotedTerm, envGetList_map_eval, hArgs178, arm64WpFuncM_ret,
      b0, b179ExitSArgsPtr_eval]
    obtain ⟨c179, mNil179, rfl, hM179_0, hNil179⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hM179
    have := MlKemV5BufSim.symBufsMatch_nil_elim hNil179; subst this
    let fP : Nat → BitVec 128 := fun k =>
      match lookupNat (b178CopyCache (chunks16 stack7)) (16 * k) with
      | some v => v | none => chunks16 stack7 k
    have hMPRe : SymBuf.Matches { base := base, len := 29968, dq := .full, chunk16 := some fP } c179 :=
      symBuf_rechunk16 (f := chunks16 stack7) rfl hM179_0 (fun _ _ => rfl)
    obtain ⟨stackP, rfl, hLenP, hChP⟩ := symBuf_matches_chunks16_elim hMPRe
    have hPresP : ∀ i, i < 29968 → ¬ (10032 ≤ i ∧ i < 10160) → ¬ (27888 ≤ i ∧ i < 28272) →
        ¬ (29072 ≤ i ∧ i < 29200) → stackP[i]? = stack5[i]? := by
      intro i hi h1 h2 h3
      have hMiss := b178CopyCache_miss (chunks16 stack7) (k := i / 16) (fun h => h2 ⟨by omega, by omega⟩)
      have hEq16 : (stackP.drop (16 * (i / 16))).take 16 = (stack7.drop (16 * (i / 16))).take 16 := by
        rw [hChP (i / 16) (by omega)]; simp only [fP, hMiss, chunks16]
        exact AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)
      have hP7 := getElem?_eq_of_drop_take_eq (i := i) hEq16 (by omega) (by omega)
      exact hP7.trans ((hPres7 i hi h1 h3).trans (hPres6 i hi (fun h => h2 ⟨by omega, by omega⟩)))
    have hCopySlice : ∀ (dstBase srcBase : Nat) (tgt : List (BitVec 8)),
        dstBase % 16 = 0 → srcBase % 16 = 0 → dstBase + 128 ≤ 29968 → srcBase + 128 ≤ 29968 →
        tgt.length = 128 → (stack7.drop srcBase).take 128 = tgt →
        (∀ j < 8, lookupNat (b178CopyCache (chunks16 stack7)) (16 * (dstBase / 16 + j)) =
          some (chunks16 stack7 (srcBase / 16 + j))) →
        (stackP.drop dstBase).take 128 = tgt := by
      intro dstBase srcBase tgt hDm hSm hDb hSb hTgtLen hSrc hLk
      rw [← hSrc]
      have hCh : ∀ j < 8, (stackP.drop (dstBase + 16 * j)).take 16 = (stack7.drop (srcBase + 16 * j)).take 16 := by
        intro j hj
        have hD : dstBase + 16 * j = 16 * (dstBase / 16 + j) := by omega
        have hS : srcBase + 16 * j = 16 * (srcBase / 16 + j) := by omega
        rw [hD, hChP (dstBase / 16 + j) (by omega)]
        simp only [fP, hLk j hj, chunks16, ← hS]
        exact AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)
      refine List.ext_getElem? fun idx => ?_
      by_cases hIdx : idx < 128
      · have h1 := getElem?_eq_of_drop_take_eq (bs1 := stackP.drop dstBase) (bs2 := stack7.drop srcBase)
          (off := 16 * (idx / 16)) (n := 16) (i := idx) ?_ (by omega) (by omega)
        · simp only [List.getElem?_take, hIdx, ↓reduceIte]; exact h1
        · rw [List.drop_drop, List.drop_drop]; exact hCh (idx / 16) (by omega)
      · simp only [List.getElem?_take, hIdx, ↓reduceIte]
    have hP0Out : (stackP.drop 27888).take 128 = prf0 :=
      hCopySlice 27888 29664 prf0 (by decide) (by decide) (by omega) (by omega) hPrf0Len hS7P0
        (fun j hj => b178CopyCache_prf0 (chunks16 stack7) hj)
    have hP1Out : (stackP.drop 28016).take 128 = prf1 :=
      hCopySlice 28016 29792 prf1 (by decide) (by decide) (by omega) (by omega) hPrf1Len hS7P1
        (fun j hj => b178CopyCache_prf1 (chunks16 stack7) hj)
    have hP2Out : (stackP.drop 28144).take 128 = prf2 :=
      hCopySlice 28144 29072 prf2 (by decide) (by decide) (by omega) (by omega) hPrf2Len hS7P2
        (fun j hj => b178CopyCache_prf2 (chunks16 stack7) hj)
    refine Entails.trans ?_ (hCont stackP hLenP hPresP hP0Out hP1Out hP2Out)
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm

/-- Part 1 (`b176..b178 → b179`) in `arm64WpPromotedBlock`. -/
private theorem genKpV5_part1_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {base zetaBase : BitVec 64} {sigma stack0 : List (BitVec 8)}
    {regs : RegEnv} {F : SepProp}
    (hCalls : GenKpNoiseECallsOk envCtx)
    (hAb0 : ab 0 = base)
    (hBase : base.toNat + 29968 ≤ 2 ^ 64)
    (hLen0 : stack0.length = 29968)
    (hSigLen : sigma.length = 32)
    (hSig : (stack0.drop 0x7330).take 32 = sigma)
    (hCont : ∀ (stackP : List (BitVec 8)),
      stackP.length = 29968 →
      (∀ i, i < 29968 → ¬ noiseEWritten i → stackP[i]? = stack0[i]?) →
      (stackP.drop 27888).take 128 = shake256List 128 (sigma ++ [3#8]) →
      (stackP.drop 28016).take 128 = shake256List 128 (sigma ++ [4#8]) →
      (stackP.drop 28144).take 128 = shake256List 128 (sigma ++ [5#8]) →
      (ptsTo base .full stackP ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost 179
          ((b179ValSArgs (base + 27888#64) (base + 17440#64) (base + 10032#64) (base + 30032#64) zetaBase 0).map
            (SymVal.eval (bases2 base 0#64)))
          regs) :
    (ptsTo base .full stack0 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost 176
        [.int .w64 (base + 30032#64), .int .w64 zetaBase] regs := by
  refine genKpV5_b176_pack_zero_ok hCalls hAb0 hBase hLen0 hSigLen hSig ?_
  intro stack3 hLen3 hPres30 hPack3
  refine genKpV5_b176_k1_ok hCalls hAb0 hBase hLen3 hSigLen hPack3 ?_
  intro stack5 hLen5 hPres53 hS5P01 hS5M2
  refine genKpV5_b177_b178_ok hCalls hAb0 hBase hLen5 hSigLen hS5P01 hS5M2 ?_
  intro stackP hLenP hPresP5 hP0 hP1 hP2
  refine hCont stackP hLenP ?_ hP0 hP1 hP2
  intro i hi hNot
  simp only [noiseEWritten, not_or] at hNot
  obtain ⟨_, ho2, ho3, ho4, ho5, ho6, _⟩ := hNot
  exact (hPresP5 i hi (fun h => ho2 ⟨by omega, by omega⟩) ho4 ho5).trans
    ((hPres53 i hi (fun h => ho2 ⟨by omega, by omega⟩) (fun h => ho6 ⟨by omega, by omega⟩)).trans
      (hPres30 i hi ho3 ho5 (fun h => ho6 ⟨by omega, by omega⟩) (fun h => ho6 ⟨by omega, by omega⟩)))

/-! ## 8. Public Exported Phase 3 Theorem (`genKpV5_noiseE_ok`) -/

private theorem vec3Represents_of_3 {B : Int} {e0 e1 e2 : Poly16} {v : Array Poly}
    {f0 f1 f2 : Poly}
    (hG0 : v.getD 0 zeroPoly = f0)
    (hG1 : v.getD 1 zeroPoly = f1)
    (hG2 : v.getD 2 zeroPoly = f2)
    (hR0 : PolyBounded16 B e0 ∧ PolyRepresents e0 f0)
    (hR1 : PolyBounded16 B e1 ∧ PolyRepresents e1 f1)
    (hR2 : PolyBounded16 B e2 ∧ PolyRepresents e2 f2) :
    Vec3Represents B (fun r : Fin 3 => match r.1 with | 0 => e0 | 1 => e1 | _ => e2) v := by
  intro ⟨rn, hrn⟩
  match rn, hrn with
  | 0, _ => dsimp only; rw [hG0]; exact hR0
  | 1, _ => dsimp only; rw [hG1]; exact hR1
  | 2, _ => dsimp only; rw [hG2]; exact hR2

private theorem vec3Bytes_of_3 {stack1 : List (BitVec 8)} {e0 e1 e2 : Poly16}
    (hE0 : (stack1.drop 0x4410).take 512 = poly16VecBytes e0)
    (hE1 : (stack1.drop 0x4610).take 512 = poly16VecBytes e1)
    (hE2 : (stack1.drop 0x4810).take 512 = poly16VecBytes e2) :
    ∀ r : Fin 3, (stack1.drop (0x4410 + 512 * r.1)).take 512 =
      poly16VecBytes (match r.1 with | 0 => e0 | 1 => e1 | _ => e2) := by
  intro ⟨rn, hrn⟩
  match rn, hrn with
  | 0, _ => exact hE0
  | 1, _ => exact hE1
  | 2, _ => exact hE2

/-- Wave 4B Phase 3 (`b176..b204 → b205`) of `generate_keypair_compressed`
    (`GeneratedLean.VDec.MlKemV5GenKpDecomp.mlkemV5GenKp_l1`) under `keptAllocaPlan 29968`:
    zeroes `[0x4410..0x4a10)`, computes `2× keccak2<136, 0x1f>` (`SHAKE-256`, 128 B each) on
    `sigma‖3, 4, 5`, runs the 3-polynomial CBD2 + Forward NTT + Barrett loop storing `eHat[0..2]`
    into `[0x4410..0x4a10)`, and preserves every byte outside `noiseEWritten` (including `rho`,
    `seedPtr`, `outPtr`, `&A`, `A`, `sHat`, spilled constants, and `sigma`). -/
theorem genKpV5_noiseE_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {base zetaBase : BitVec 64} {sigma stack0 : List (BitVec 8)}
    {regs : RegEnv} {F : SepProp}
    (hCalls : GenKpNoiseECallsOk envCtx)
    (hAb0 : ab 0 = base)
    (hBase : base.toNat + 29968 ≤ 2 ^ 64)
    (hLen0 : stack0.length = 29968)
    (hSigLen : sigma.length = 32)
    (hSig : (stack0.drop 0x7330).take 32 = sigma)
    (hCsts : StackHasCbd2Csts stack0)
    (hCont : ∀ (stack1 : List (BitVec 8)) (eHat : Fin 3 → Poly16),
      stack1.length = 29968 →
      (∀ i, i < 29968 → ¬ noiseEWritten i → stack1[i]? = stack0[i]?) →
      (∀ r : Fin 3, (stack1.drop (0x4410 + 512 * r.1)).take 512 = poly16VecBytes (eHat r)) →
      Vec3Represents 1664 eHat ((sampleVecCbd2 3 sigma 3).map polyNtt) →
      (ptsTo base .full stack1 ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost 205
          [.int .w64 (base + 30032#64)] regs) :
    (ptsTo base .full stack0 ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968) post tailPost 176
        [.int .w64 (base + 30032#64), .int .w64 zetaBase] regs := by
  refine genKpV5_part1_ok (F := ptsTo zetaBase .discarded zetaAtom.bytes ∗ F)
    hCalls hAb0 hBase hLen0 hSigLen hSig ?_
  intro stackP hLenP hPresP hP0 hP1 hP2
  have hCstsP : StackHasCbd2Csts stackP := by
    intro p hp
    have hBnd := (cbd2CstEntries_mem_bounds hp).2
    rw [← hCsts p hp]
    exact drop_take_eq_of_forall_getElem? (by omega) (by omega) fun i hi1 hi2 =>
      hPresP i (by omega) fun hW => by
        rcases hBnd with hB | hB <;> rcases hW with h | h | h | h | h | h | h <;> omega
  refine genKpV5_loop3_ok hAb0 hLenP hCstsP
    (shake256List_len 128 _) (shake256List_len 128 _) (shake256List_len 128 _) hP0 hP1 hP2 ?_
  intro stack1 hLen1 hPres1 hE0 hE1 hE2
  have hPresAll : ∀ i, i < 29968 → ¬ noiseEWritten i → stack1[i]? = stack0[i]? := by
    intro i hi hNot
    have hNot' := hNot
    simp only [noiseEWritten, not_or] at hNot'
    obtain ⟨ho1, ho2, ho3, _, _, _, ho7⟩ := hNot'
    exact (hPres1 i hi ho1 ho2 ho3 (fun h => ho7 ⟨by omega, h.2⟩)).trans (hPresP i hi hNot)
  have ⟨hG0, hG1, hG2⟩ := FromSeedCbdPure.sampleVecCbd2_eHat_getD hSigLen
  exact hCont stack1
    (fun r : Fin 3 => match r.1 with
      | 0 => neonPolyNttBinomial16 (neonCbd2Poly16 (shake256List 128 (sigma ++ [3#8])))
      | 1 => neonPolyNttBinomial16 (neonCbd2Poly16 (shake256List 128 (sigma ++ [4#8])))
      | _ => neonPolyNttBinomial16 (neonCbd2Poly16 (shake256List 128 (sigma ++ [5#8]))))
    hLen1 hPresAll
    (vec3Bytes_of_3 hE0 hE1 hE2)
    (vec3Represents_of_3 hG0 hG1 hG2
      (FromSeedCbdPure.binomNtt_cbd2_spec (shake256List_len 128 _))
      (FromSeedCbdPure.binomNtt_cbd2_spec (shake256List_len 128 _))
      (FromSeedCbdPure.binomNtt_cbd2_spec (shake256List_len 128 _)))

end

end LibsignalBinary.Proofs.Crypto.MlKem.GenKpV5NoiseE
