/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import GeneratedLean.VDec.MlKemV5KyberKgDecompShards.Meta -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import

import ProofLib.Arm64.Sep.Tactics
import ProofLib.Core.Solvers.ListSliceLemmas
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdPure
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase

/-!
# ProofLib V5 Wave 4B Phase 2 (`b153..b182` → `b183`) of `kyber_generate_keypair`

Verifies `kyberKgV5_noiseS_ok` on `GeneratedLean.VDec.MlKemV5KyberKgDecomp.mlkemV5KyberKg_l1`
under `keptAllocaPlan 25440`:
- **Entry `b153`**: 3 parameters `[x24, ab 0 + 23504#64, ab 0 + 25504#64]`.
  Reads `sigma` (`32` B at `ab 0 + [20976..21008)`), copies `sigma` to `[21008..21040)` (consumed
  by Phase 3 `eHat` at `b183`), builds `sigma‖0..3` at `[23504..23636)`, zeroes the 4×128 B
  SHAKE256 output buffers, and calls `2× keccak2<136, 0x1f>` (`sym 9, ccId 2`) in `b154`.
- **Copy + Spill (`b154[34..]..b156`)**: Copies `4×128` B SHAKE256 outputs to `[21072..21584)` and
  spills the 24 `.rodata` CBD2/NTT shuffle constants (`sym 10..33`) to `[1632..1664)` (`0x660..0x680`)
  and `[2032..2384)` (`0x7f0..0x950`), matching `KyberKeyGenDefs.kgCbd2CstSlots`.
- **Outer 4-Poly Loop (`b157..b182`)**: Pure Tier-1 `BufReaches` (zero external calls):
  - `b157..b163`: CBD2 sampling (`2` halves) into `[2384..2896)` (`neonCbd2Poly16`).
  - `b164..b176`: Forward NTT binomial layer 7 + layers 6..3 (`hwFwdStages1To5Vecs`).
  - `b177..b178`: Forward NTT layer 4 loop (`16` iterations, `hwFwdLayer4Pair`).
  - `b179`: Forward NTT layer 2 loop (`16` iterations, `hwFwdLayer2Pair`).
  - `b180..b182`: Barrett reduction (`hwStage8Barrett`) and store `sHat[i]` at
    `[8656 + 512 * i .. +512)` (`0x21d0..0x29d0`).
- **Exit `b183`**: 3 parameters `[zetaPtr, x24, ab 0 + 25504#64]`, preserving all downstream slices
  outside `kyberKgNoiseSWritten` (including `[0..64)` header, `[10704..18896)` matrix `A`, and
  `[20976..21008)` `sigma`), with `[21008..21040) = sigma` and `kyberKgCbd2CstSlotsInStack stack'`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKgV5NoiseS

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AsmCore (word32OfBytesLE word64OfBytesLE word128OfBytesLE)
open AtomSep (Dfrac SepProp Entails emp ptsTo ptsTo_append sepConj_mono_left sepConj_mono_right)
open AtomSep.Pure (readSlice writeSlice writeSlice_length readSlice_writeSlice_same)
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open CryptoGames.MLKEM (Poly Poly16 zeroPoly samplePolyCbd2 sampleVecCbd2 polyNtt)
open CryptoGames.SHA3 (shake256List)
open GeneratedLean.VDec.MlKemV5KyberKgDecomp (mlkemV5KyberKg_l1)
open LibsignalBinary.Generated.Crypto (
  cst16_off2960Atom cst16_off2970Atom cst16_off2980Atom cst16_off2990Atom
  cst16_off29a0Atom cst16_off29b0Atom cst16_off29c0Atom cst16_off29d0Atom
  cst16_off29e0Atom cst16_off29f0Atom cst16_off2a00Atom cst16_off2a10Atom
  cst16_off2a20Atom cst16_off2a30Atom cst16_off2a40Atom cst16_off2a50Atom
  cst16_off2a60Atom cst16_off2a70Atom cst16_off2a80Atom cst16_off2a90Atom
  cst16_off2aa0Atom cst16_off2ab0Atom cst16_off2ac0Atom cst16_off2ad0Atom
  libcrux_ml_kem_cst16_off3d0Atom libcrux_ml_kem_cst16_off3e0Atom
  libcrux_ml_kem_cst16_off460Atom libcrux_ml_kem_cst16_off470Atom
  libcrux_ml_kem_cst16_off480Atom libcrux_ml_kem_cst16_off490Atom
  libcrux_ml_kem_cst16_off4a0Atom libcrux_ml_kem_cst16_off4b0Atom
  libcrux_ml_kem_cst16_off4c0Atom libcrux_ml_kem_cst16_off4d0Atom
  libcrux_ml_kem_cst16_off4e0Atom libcrux_ml_kem_cst16_off4f0Atom
  libcrux_ml_kem_cst16_off500Atom libcrux_ml_kem_cst16_off510Atom
  libcrux_ml_kem_cst16_off520Atom libcrux_ml_kem_cst16_off530Atom
  libcrux_ml_kem_cst16_off540Atom libcrux_ml_kem_cst16_off550Atom
  libcrux_ml_kem_cst16_off560Atom libcrux_ml_kem_cst16_off570Atom
  libcrux_ml_kem_cst16_off580Atom libcrux_ml_kem_cst16_off590Atom
  libcrux_ml_kem_cst16_off5a0Atom libcrux_ml_kem_cst16_off5b0Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (Vec4Represents)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (zetaAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase (poly32Bytes poly32Bytes_length)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (keccakSlicePairBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (
  SymVal SymBuf SymBuf.Matches SymBufsMatch symBases symBases_agree
  symBufsMatch_nil symBufsMatch_cons symBufsMatch_cons_elim
  lookupNat symEnvGet stepMlKemOpsFast stepBlockBrFast runBrChain keptAllocaPlan
  bufReaches_keptAllocaPlan bufReaches_runBrChain
  bufReaches_br_of_stepMlKemOpsFast bufReaches_condBr_of_stepMlKemOpsFast
  arm64WpFuncM_of_stepMlKemOpsFast evalPromotedOps_append_bind
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (shake256List_length)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128 dup8x16 lane32 lane64)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16 neonCbd2Poly16_spec)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (neonPolyNttBinomial16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdPure (
  neonCbd2Poly16_size neonPolyNttBinomial16_size binomNtt_cbd2_spec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  PolyVec128 lane32 lane64 dup8x16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdMla8h simdSqdmulh8h simdSshr8h simdUshr8h simdTbl16b
  simdTrn1_8h simdTrn2_8h simdUzp1_8h simdUzp2_8h simdZip1_8h simdZip2_8h
  simdTrn1_4s simdTrn2_4s
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  simdAdd4s simdShl4s simdUshr4s simdIns32 simdIns64 simdTbl2_16b
  simdAddhn4h simdAddhn2_8h simdZip1_2d simdZip2_2d
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure (
  hwCbd2PartA hwCbd2PartA_eq hwCbd2Row hwTranspose8x8 hwCbd2PartB
  hwCbd2OutVec hwCbd2OutVec_eq hwCbd2Full_eq_polyVec128
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure (
  Vec32 hwBarrett8h hwBarrett8h_eq hwStage8Barrett hwMontMulTwisted8h hwMontZeta hwMontZetaTw
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure (
  hwMontMulFwd8h hwMontMulFwd8h_eq hwZetaTblFwd4 hwFwdLayer4Pair hwFwdLayer4Pair_eq
  hwZetaTblFwd2 hwFwdLayer2Pair hwFwdLayer2Pair_eq
  hwFwdStage1 hwFwdStage2 hwFwdStage3 hwFwdStage4 hwFwdStage5 hwFwdStages1To5Vecs
  hwFwdNttBinomialFull_polyVec128 neonPolyNttBinomial16_cbd2_spec
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure (simdBarrett_mla_lit_eq)

public section

/-! ## 1. External Callee Contract, `.rodata` Context, Spilled Constants, & Pure Spec -/

/-- External `keccak2<136, 0x1f>` (`SHAKE-256`, 128-byte output) contract at `(sym := 9, ccId := 2)`
    for 33-byte input messages overwriting initialized 128-byte output slices. -/
@[expose] def KyberKgKeccak136_1fOk (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (dq0 dq1 : Dfrac) (p0 p1 : BitVec 64) (msg0 msg1 oldOut0 oldOut1 : List (BitVec 8)),
    msg0.length = 33 → msg1.length = 33 →
    oldOut0.length = 128 → oldOut1.length = 128 →
    p0.toNat + 33 ≤ 2 ^ 64 → p1.toNat + 33 ≤ 2 ^ 64 →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 9 2 spec ∧
      (∀ descPtr out0Ptr out1Ptr : BitVec 64,
        descPtr.toNat + 32 ≤ 2 ^ 64 →
        out0Ptr.toNat + 128 ≤ 2 ^ 64 →
        out1Ptr.toNat + 128 ≤ 2 ^ 64 →
        (ptsTo descPtr .full (keccakSlicePairBytes p0 33 p1 33) ∗
          ptsTo p0 dq0 msg0 ∗
          ptsTo p1 dq1 msg1 ∗
          ptsTo out0Ptr .full oldOut0 ∗
          ptsTo out1Ptr .full oldOut1) ⊢
          spec.pre [.int .w64 descPtr, .int .w64 out0Ptr, .int .w64 128#64,
            .int .w64 out1Ptr, .int .w64 128#64]) ∧
      (∀ descPtr out0Ptr out1Ptr : BitVec 64, ∀ rets : List Val,
        spec.post [.int .w64 descPtr, .int .w64 out0Ptr, .int .w64 128#64,
            .int .w64 out1Ptr, .int .w64 128#64] rets ⊢
          ptsTo descPtr .full (keccakSlicePairBytes p0 33 p1 33) ∗
          ptsTo p0 dq0 msg0 ∗
          ptsTo p1 dq1 msg1 ∗
          ptsTo out0Ptr .full (shake256List 128 msg0) ∗
          ptsTo out1Ptr .full (shake256List 128 msg1) ∗
          ⌜∃ rv, rets = [rv]⌝)

/-- The 24 `.rodata` 16-byte shuffle constants (`sym 10..33`) loaded in `b154..b156` and spilled
    onto the stack at `[0x660..0x680)` and `[0x7f0..0x950)`. -/
@[expose] def kyberKgNoiseSCbdRoSep (envCtx : Arm64EnvCtx) : SepProp :=
  ptsTo (envCtx.symAddr 10) .discarded cst16_off29a0Atom.bytes ∗
  ptsTo (envCtx.symAddr 11) .discarded cst16_off29e0Atom.bytes ∗
  ptsTo (envCtx.symAddr 12) .discarded cst16_off29f0Atom.bytes ∗
  ptsTo (envCtx.symAddr 13) .discarded cst16_off2a00Atom.bytes ∗
  ptsTo (envCtx.symAddr 14) .discarded cst16_off2a10Atom.bytes ∗
  ptsTo (envCtx.symAddr 15) .discarded cst16_off2a20Atom.bytes ∗
  ptsTo (envCtx.symAddr 16) .discarded cst16_off2a30Atom.bytes ∗
  ptsTo (envCtx.symAddr 17) .discarded cst16_off2a40Atom.bytes ∗
  ptsTo (envCtx.symAddr 18) .discarded cst16_off2a50Atom.bytes ∗
  ptsTo (envCtx.symAddr 19) .discarded cst16_off2a60Atom.bytes ∗
  ptsTo (envCtx.symAddr 20) .discarded cst16_off2a70Atom.bytes ∗
  ptsTo (envCtx.symAddr 21) .discarded cst16_off2a80Atom.bytes ∗
  ptsTo (envCtx.symAddr 22) .discarded cst16_off2a90Atom.bytes ∗
  ptsTo (envCtx.symAddr 23) .discarded cst16_off2aa0Atom.bytes ∗
  ptsTo (envCtx.symAddr 24) .discarded cst16_off2ab0Atom.bytes ∗
  ptsTo (envCtx.symAddr 25) .discarded cst16_off2960Atom.bytes ∗
  ptsTo (envCtx.symAddr 26) .discarded cst16_off2ac0Atom.bytes ∗
  ptsTo (envCtx.symAddr 27) .discarded cst16_off2970Atom.bytes ∗
  ptsTo (envCtx.symAddr 28) .discarded cst16_off2980Atom.bytes ∗
  ptsTo (envCtx.symAddr 29) .discarded cst16_off2990Atom.bytes ∗
  ptsTo (envCtx.symAddr 30) .discarded cst16_off29b0Atom.bytes ∗
  ptsTo (envCtx.symAddr 31) .discarded cst16_off29c0Atom.bytes ∗
  ptsTo (envCtx.symAddr 32) .discarded cst16_off29d0Atom.bytes ∗
  ptsTo (envCtx.symAddr 33) .discarded cst16_off2ad0Atom.bytes

/-- All 24 CBD2/NTT shuffle constants spilled to `[0x660..0x680)` and `[0x7f0..0x950)` by `b155..b156`,
    persisted across `b157..b182` and reused by Phase 3 (`eHat`, `b183..b211`), matching
    `KyberKeyGenDefs.kgCbd2CstSlots`. -/
@[expose] def kyberKgCbd2CstTable : List (Nat × BitVec 128) := [
  (0x660, 0x07060706030203020504050401000100#128),
  (0x670, 0x03020302030203020100010001000100#128),
  (0x7f0, 0xfffefffe1f1e0f0efffefffefffefffe#128),
  (0x800, 0xfffefffefffefffefffefffe1f1e0f0e#128),
  (0x810, 0xfffefffefffefffe1f1e0f0efffefffe#128),
  (0x820, 0xfffefffefffefffefffefffe1d1c0d0c#128),
  (0x830, 0xfffefffefffefffe1d1c0d0cfffefffe#128),
  (0x840, 0x1b1a0b0afffefffefffefffefffefffe#128),
  (0x850, 0xfffefffefffefffefffefffe1b1a0b0a#128),
  (0x860, 0x19180908fffefffefffefffefffefffe#128),
  (0x870, 0xfffefffefffefffe19180908fffefffe#128),
  (0x880, 0xfffefffe17160706fffefffefffefffe#128),
  (0x890, 0xfffefffefffefffefffefffe17160706#128),
  (0x8a0, 0x15140504fffefffefffefffefffefffe#128),
  (0x8b0, 0xfffefffefffefffefffefffe15140504#128),
  (0x8c0, 0x13120302fffefffefffefffefffefffe#128),
  (0x8d0, 0xfffefffefffefffe11100100fffefffe#128),
  (0x8e0, 0xffffff03ffffff02ffffff01ffffff00#128),
  (0x8f0, 0xffffff07ffffff06ffffff05ffffff04#128),
  (0x900, 0xffffff0bffffff0affffff09ffffff08#128),
  (0x910, 0xffffff0fffffff0effffff0dffffff0c#128),
  (0x920, 0xfffefffe13120302fffefffefffefffe#128),
  (0x930, 0xfffefffe11100100fffefffefffefffe#128),
  (0x940, 0x11100100fffefffefffefffefffefffe#128)
]

/-- Stack-slice predicate asserting all 24 `kyberKgCbd2CstTable` entries are stored in `s`. -/
@[expose] def kyberKgCbd2CstSlotsInStack (s : List (BitVec 8)) : Prop :=
  ∀ p ∈ kyberKgCbd2CstTable, (s.drop p.1).take 16 = leBytes128 p.2

/-- Byte offsets within `alloca 0` (`25440` B) potentially written by `b153..b182`.
    Every byte outside `kyberKgNoiseSWritten` (including `[0..64)` header, `[10704..18896)`
    matrix `A`, and `[20976..21008)` original `sigma`) is preserved byte-for-byte. -/
@[expose] def kyberKgNoiseSWritten (idx : Nat) : Prop :=
  (0x0660 ≤ idx ∧ idx < 0x0b50) ∨
  (0x21d0 ≤ idx ∧ idx < 0x29d0) ∨
  (0x5210 ≤ idx ∧ idx < 0x5230) ∨
  (0x5250 ≤ idx ∧ idx < 0x5450) ∨
  (0x5ab0 ≤ idx ∧ idx < 0x5bb0) ∨
  (0x5bd0 ≤ idx ∧ idx < 0x5c54) ∨
  (0x61d0 ≤ idx ∧ idx < 0x6250) ∨
  (0x6350 ≤ idx ∧ idx < 0x6360)

/-- Concrete `Poly16` computed for `sHat[i]` (`i : Fin 4`) from `sigma`:
    `neonPolyNttBinomial16 (neonCbd2Poly16 (SHAKE-256(sigma ‖ i)))`. -/
@[expose] def kyberKgSHat16 (sigma : List (BitVec 8)) (i : Fin 4) : Poly16 :=
  neonPolyNttBinomial16 (neonCbd2Poly16 (shake256List 128 (sigma ++ [BitVec.ofNat 8 i.val])))

/-- Pure correctness and `[-1664, 1664]` bound for `kyberKgSHat16 sigma` against
    `(sampleVecCbd2 4 sigma 0).map polyNtt`. -/
theorem kyberKgSHat16_spec {sigma : List (BitVec 8)} (hSig : sigma.length = 32) :
    Vec4Represents 1664 (kyberKgSHat16 sigma) ((sampleVecCbd2 4 sigma 0).map polyNtt) := by
  intro i
  have hLen : (shake256List 128 (sigma ++ [BitVec.ofNat 8 i.val])).length = 128 :=
    shake256List_length 128 _
  have hSpec := binomNtt_cbd2_spec hLen
  have hGet :
      ((sampleVecCbd2 4 sigma 0).map polyNtt).getD i.val zeroPoly =
      polyNtt (samplePolyCbd2 (shake256List 128 (sigma ++ [BitVec.ofNat 8 i.val]))) := by
    have hSz : ((sampleVecCbd2 4 sigma 0).map polyNtt).size = 4 := by
      simp [sampleVecCbd2]
    have hD : ((sampleVecCbd2 4 sigma 0).map polyNtt).getD i.val zeroPoly =
        ((sampleVecCbd2 4 sigma 0).map polyNtt)[i.val]'(by omega) := by
      simp only [Array.getD, hSz, i.isLt, ↓reduceDIte]; rfl
    have hOf : (sampleVecCbd2 4 sigma 0)[i.val]'(by simp [sampleVecCbd2]) =
        samplePolyCbd2 (shake256List 128 (sigma ++ [BitVec.ofNat 8 i.val])) := by
      have h1 : (sampleVecCbd2 4 sigma 0)[i.val]'(by simp [sampleVecCbd2]) =
          samplePolyCbd2 (shake256List 128 (sigma.take 32 ++ [BitVec.ofNat 8 (0 + i.val)])) := by
        dsimp only [sampleVecCbd2]
        exact Array.getElem_ofFn (h := by rw [Array.size_ofFn]; exact i.isLt)
      rw [h1, Nat.zero_add, List.take_of_length_le (by omega : sigma.length ≤ 32)]
    rw [hD, Array.getElem_map]
    exact congrArg polyNtt hOf
  rw [hGet]
  exact ⟨hSpec.1, hSpec.2⟩

/-- O(1) `checkMem2Reg` certificate for `keptAllocaPlan 25440` on `mlkemV5KyberKg_l1`. -/
theorem checkMem2Reg_kyberKg_noiseS :
    checkMem2Reg mlkemV5KyberKg_l1 (keptAllocaPlan 25440) = true := by
  have hAllocas : mlkemV5KyberKg_l1.allocas = [{ size := 25440, align := 16 }] := rfl
  simp only [checkMem2Reg, checkPlanValid, checkPlanLayout, checkEntryAbs, keptAllocaPlan,
    hAllocas, List.isEmpty_nil, ↓reduceIte, Bool.and_true, List.all_nil, List.zipIdx_nil]
  decide

end

/-! ## 2. Rodata Constant Alignment & Pure Byte/Slice Helpers -/

private theorem ro_sym10 : word128OfBytesLE cst16_off29a0Atom.bytes 0 = 0xfffefffefffefffe11100100fffefffe#128 := by decide
private theorem ro_sym11 : word128OfBytesLE cst16_off29e0Atom.bytes 0 = 0xfffefffe13120302fffefffefffefffe#128 := by decide
private theorem ro_sym12 : word128OfBytesLE cst16_off29f0Atom.bytes 0 = 0xfffefffefffefffefffefffe15140504#128 := by decide
private theorem ro_sym13 : word128OfBytesLE cst16_off2a00Atom.bytes 0 = 0x15140504fffefffefffefffefffefffe#128 := by decide
private theorem ro_sym14 : word128OfBytesLE cst16_off2a10Atom.bytes 0 = 0xfffefffefffefffefffefffe17160706#128 := by decide
private theorem ro_sym15 : word128OfBytesLE cst16_off2a20Atom.bytes 0 = 0xfffefffe17160706fffefffefffefffe#128 := by decide
private theorem ro_sym16 : word128OfBytesLE cst16_off2a30Atom.bytes 0 = 0xfffefffefffefffe19180908fffefffe#128 := by decide
private theorem ro_sym17 : word128OfBytesLE cst16_off2a40Atom.bytes 0 = 0x19180908fffefffefffefffefffefffe#128 := by decide
private theorem ro_sym18 : word128OfBytesLE cst16_off2a50Atom.bytes 0 = 0xfffefffefffefffefffefffe1b1a0b0a#128 := by decide
private theorem ro_sym19 : word128OfBytesLE cst16_off2a60Atom.bytes 0 = 0x1b1a0b0afffefffefffefffefffefffe#128 := by decide
private theorem ro_sym20 : word128OfBytesLE cst16_off2a70Atom.bytes 0 = 0xfffefffefffefffe1d1c0d0cfffefffe#128 := by decide
private theorem ro_sym21 : word128OfBytesLE cst16_off2a80Atom.bytes 0 = 0xfffefffefffefffefffefffe1d1c0d0c#128 := by decide
private theorem ro_sym22 : word128OfBytesLE cst16_off2a90Atom.bytes 0 = 0xfffefffefffefffe1f1e0f0efffefffe#128 := by decide
private theorem ro_sym23 : word128OfBytesLE cst16_off2aa0Atom.bytes 0 = 0xfffefffefffefffefffefffe1f1e0f0e#128 := by decide
private theorem ro_sym24 : word128OfBytesLE cst16_off2ab0Atom.bytes 0 = 0xfffefffe1f1e0f0efffefffefffefffe#128 := by decide
private theorem ro_sym25 : word128OfBytesLE cst16_off2960Atom.bytes 0 = 0xffffff0fffffff0effffff0dffffff0c#128 := by decide
private theorem ro_sym26 : word128OfBytesLE cst16_off2ac0Atom.bytes 0 = 0x03020302030203020100010001000100#128 := by decide
private theorem ro_sym27 : word128OfBytesLE cst16_off2970Atom.bytes 0 = 0xffffff0bffffff0affffff09ffffff08#128 := by decide
private theorem ro_sym28 : word128OfBytesLE cst16_off2980Atom.bytes 0 = 0xffffff07ffffff06ffffff05ffffff04#128 := by decide
private theorem ro_sym29 : word128OfBytesLE cst16_off2990Atom.bytes 0 = 0xffffff03ffffff02ffffff01ffffff00#128 := by decide
private theorem ro_sym30 : word128OfBytesLE cst16_off29b0Atom.bytes 0 = 0x11100100fffefffefffefffefffefffe#128 := by decide
private theorem ro_sym31 : word128OfBytesLE cst16_off29c0Atom.bytes 0 = 0xfffefffe11100100fffefffefffefffe#128 := by decide
private theorem ro_sym32 : word128OfBytesLE cst16_off29d0Atom.bytes 0 = 0x13120302fffefffefffefffefffefffe#128 := by decide
private theorem ro_sym33 : word128OfBytesLE cst16_off2ad0Atom.bytes 0 = 0x07060706030203020504050401000100#128 := by decide

private theorem ro_eq_3d0 : word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0 = 0x03020302030203020100010001000100#128 := by decide
private theorem ro_eq_3e0 : word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0 = 0x07060706030203020504050401000100#128 := by decide
private theorem ro_eq_460 : word128OfBytesLE libcrux_ml_kem_cst16_off460Atom.bytes 0 = 0xffffff0fffffff0effffff0dffffff0c#128 := by decide
private theorem ro_eq_470 : word128OfBytesLE libcrux_ml_kem_cst16_off470Atom.bytes 0 = 0xffffff0bffffff0affffff09ffffff08#128 := by decide
private theorem ro_eq_480 : word128OfBytesLE libcrux_ml_kem_cst16_off480Atom.bytes 0 = 0xffffff07ffffff06ffffff05ffffff04#128 := by decide
private theorem ro_eq_490 : word128OfBytesLE libcrux_ml_kem_cst16_off490Atom.bytes 0 = 0xffffff03ffffff02ffffff01ffffff00#128 := by decide
private theorem ro_eq_4a0 : word128OfBytesLE libcrux_ml_kem_cst16_off4a0Atom.bytes 0 = 0xfffefffefffefffe11100100fffefffe#128 := by decide
private theorem ro_eq_4b0 : word128OfBytesLE libcrux_ml_kem_cst16_off4b0Atom.bytes 0 = 0x11100100fffefffefffefffefffefffe#128 := by decide
private theorem ro_eq_4c0 : word128OfBytesLE libcrux_ml_kem_cst16_off4c0Atom.bytes 0 = 0xfffefffe11100100fffefffefffefffe#128 := by decide
private theorem ro_eq_4d0 : word128OfBytesLE libcrux_ml_kem_cst16_off4d0Atom.bytes 0 = 0x13120302fffefffefffefffefffefffe#128 := by decide
private theorem ro_eq_4e0 : word128OfBytesLE libcrux_ml_kem_cst16_off4e0Atom.bytes 0 = 0xfffefffe13120302fffefffefffefffe#128 := by decide
private theorem ro_eq_4f0 : word128OfBytesLE libcrux_ml_kem_cst16_off4f0Atom.bytes 0 = 0xfffefffefffefffefffefffe15140504#128 := by decide
private theorem ro_eq_500 : word128OfBytesLE libcrux_ml_kem_cst16_off500Atom.bytes 0 = 0x15140504fffefffefffefffefffefffe#128 := by decide
private theorem ro_eq_510 : word128OfBytesLE libcrux_ml_kem_cst16_off510Atom.bytes 0 = 0xfffefffefffefffefffefffe17160706#128 := by decide
private theorem ro_eq_520 : word128OfBytesLE libcrux_ml_kem_cst16_off520Atom.bytes 0 = 0xfffefffe17160706fffefffefffefffe#128 := by decide
private theorem ro_eq_530 : word128OfBytesLE libcrux_ml_kem_cst16_off530Atom.bytes 0 = 0xfffefffefffefffe19180908fffefffe#128 := by decide
private theorem ro_eq_540 : word128OfBytesLE libcrux_ml_kem_cst16_off540Atom.bytes 0 = 0x19180908fffefffefffefffefffefffe#128 := by decide
private theorem ro_eq_550 : word128OfBytesLE libcrux_ml_kem_cst16_off550Atom.bytes 0 = 0xfffefffefffefffefffefffe1b1a0b0a#128 := by decide
private theorem ro_eq_560 : word128OfBytesLE libcrux_ml_kem_cst16_off560Atom.bytes 0 = 0x1b1a0b0afffefffefffefffefffefffe#128 := by decide
private theorem ro_eq_570 : word128OfBytesLE libcrux_ml_kem_cst16_off570Atom.bytes 0 = 0xfffefffefffefffe1d1c0d0cfffefffe#128 := by decide
private theorem ro_eq_580 : word128OfBytesLE libcrux_ml_kem_cst16_off580Atom.bytes 0 = 0xfffefffefffefffefffefffe1d1c0d0c#128 := by decide
private theorem ro_eq_590 : word128OfBytesLE libcrux_ml_kem_cst16_off590Atom.bytes 0 = 0xfffefffefffefffe1f1e0f0efffefffe#128 := by decide
private theorem ro_eq_5a0 : word128OfBytesLE libcrux_ml_kem_cst16_off5a0Atom.bytes 0 = 0xfffefffefffefffefffefffe1f1e0f0e#128 := by decide
private theorem ro_eq_5b0 : word128OfBytesLE libcrux_ml_kem_cst16_off5b0Atom.bytes 0 = 0xfffefffe1f1e0f0efffefffefffefffe#128 := by decide

/-! ## 3. Pure Byte-Slice, `updateBytes`, Write-Log Stepper, & Part A (`b153..b154[0..34]`) -/

private theorem updateBytes_length {bs patch : List (BitVec 8)} {off : Nat}
    (h : off + patch.length ≤ bs.length) :
    (updateBytes bs off patch).length = bs.length := by
  simp [updateBytes]; omega

private theorem updateBytes_getElem {bs patch : List (BitVec 8)} {off idx : Nat}
    (h : off + patch.length ≤ bs.length) (hIdx : idx < bs.length) :
    (updateBytes bs off patch)[idx]'(by rw [updateBytes_length h]; exact hIdx) =
      if h1 : off ≤ idx ∧ idx < off + patch.length then
        patch[idx - off]'(by omega)
      else bs[idx] := by
  simp only [updateBytes]
  by_cases hlt : idx < off
  · have h1 : ¬ (off ≤ idx ∧ idx < off + patch.length) := by omega
    rw [dite_eq_right h1, List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_take]
  · by_cases hin : idx < off + patch.length
    · have h1 : off ≤ idx ∧ idx < off + patch.length := ⟨by omega, hin⟩
      rw [dite_eq_left h1, List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp; omega)]
      simp only [List.length_take, Nat.min_eq_left (by omega : off ≤ bs.length)]
    · have h1 : ¬ (off ≤ idx ∧ idx < off + patch.length) := by omega
      rw [dite_eq_right h1, List.getElem_append_right (by simp; omega)]
      simp only [List.length_append, List.length_take, Nat.min_eq_left (by omega : off ≤ bs.length),
        List.getElem_drop]
      congr 1; omega

private theorem updateBytes_getElem_outside {bs patch : List (BitVec 8)} {off idx : Nat}
    (h : off + patch.length ≤ bs.length) (hIdx : idx < bs.length)
    (hOut : idx < off ∨ off + patch.length ≤ idx) :
    (updateBytes bs off patch)[idx]'(by rw [updateBytes_length h]; exact hIdx) = bs[idx] := by
  rw [updateBytes_getElem h hIdx, dite_eq_right (by omega)]

private theorem slice_eq_of_getElem {a b : List (BitVec 8)} {off len : Nat}
    (ha : off + len ≤ a.length) (hb : off + len ≤ b.length)
    (hEq : ∀ k (hk : k < len), a[off + k]'(by omega) = b[off + k]'(by omega)) :
    (a.drop off).take len = (b.drop off).take len := by
  apply List.ext_getElem
  · simp; omega
  · intro k hk1 hk2
    simp only [List.length_take, List.length_drop] at hk1
    have hk : k < len := by omega
    simp only [List.getElem_take, List.getElem_drop]
    exact hEq k hk

private theorem drop_take_updateBytes_same {bs patch : List (BitVec 8)} {off : Nat}
    (h : off + patch.length ≤ bs.length) :
    ((updateBytes bs off patch).drop off).take patch.length = patch := by
  apply List.ext_getElem
  · simp [updateBytes_length h]; omega
  · intro k hk1 hk2
    simp only [List.getElem_take, List.getElem_drop]
    rw [updateBytes_getElem h (by omega), dite_eq_left (by omega)]
    congr 1; omega

private theorem drop_take_updateBytes_disjoint {bs patch : List (BitVec 8)} {off rOff rLen : Nat}
    (h : off + patch.length ≤ bs.length) (hR : rOff + rLen ≤ bs.length)
    (hDisj : rOff + rLen ≤ off ∨ off + patch.length ≤ rOff) :
    ((updateBytes bs off patch).drop rOff).take rLen = (bs.drop rOff).take rLen := by
  apply slice_eq_of_getElem (by rw [updateBytes_length h]; exact hR) hR
  intro k hk
  exact updateBytes_getElem_outside h (by omega) (by omega)

private theorem drop_take_append_slice {bs : List (BitVec 8)} {off n m : Nat}
    (h : off + (n + m) ≤ bs.length) :
    (bs.drop off).take (n + m) = (bs.drop off).take n ++ (bs.drop (off + n)).take m := by
  apply List.ext_getElem
  · simp; omega
  · intro k hk1 hk2
    simp only [List.length_take, List.length_drop] at hk1
    have hk : k < n + m := by omega
    simp only [List.getElem_take, List.getElem_drop]
    by_cases hkn : k < n
    · rw [List.getElem_append_left (by simp; omega)]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_take, List.length_drop,
        Nat.min_eq_left (by omega : n ≤ bs.length - off),
        List.getElem_take, List.getElem_drop]
      congr 1; omega

private theorem leBytes128_eq_encodeLE (v : BitVec 128) :
    leBytes128 v = Val.encodeLE .w128 (.v128 v) := rfl

private theorem leBytes64_eq_encodeLE (v : BitVec 64) :
    leBytes64 v = Val.encodeLE .w64 (.int .w64 v) := rfl

private theorem decodeLE_w128_leBytes128 (v : BitVec 128) :
    Val.decodeLE .w128 (leBytes128 v) = .v128 v := by
  simpa [leBytes128_eq_encodeLE] using (Val.decodeLE_encodeLE (w := .w128) (v := .v128 v) rfl)

private theorem ptsTo_split_at (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (k : Nat)
    (hk : k ≤ bs.length) (hB : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take k) ∗ ptsTo (base + BitVec.ofNat 64 k) dq (bs.drop k)) := by
  have hApp : bs = bs.take k ++ bs.drop k := (List.take_append_drop k bs).symm
  have hLen : (bs.take k).length = k := List.length_take_of_le hk
  conv_lhs => rw [hApp]
  rw [ptsTo_append (by simp; omega), hLen]

private theorem ptsTo_slice_replace {base : BitVec 64} {bs patch : List (BitVec 8)} {off : Nat}
    (hRange : off + patch.length ≤ bs.length) (hB : bs.length ≤ 2 ^ 64) :
    ptsTo base .full (bs.take off) ∗
    ptsTo (base + BitVec.ofNat 64 off) .full patch ∗
    ptsTo (base + BitVec.ofNat 64 (off + patch.length)) .full (bs.drop (off + patch.length)) =
    ptsTo base .full (updateBytes bs off patch) := by
  have hL1 : (bs.take off).length = off := List.length_take_of_le (by omega)
  have hL3 : (bs.drop (off + patch.length)).length = bs.length - (off + patch.length) := List.length_drop
  unfold updateBytes
  rw [AtomSep.ptsTo_split3 (by omega), hL1]

private theorem ptsTo_split_slice {base : BitVec 64} {bs : List (BitVec 8)} {off len : Nat}
    (hRange : off + len ≤ bs.length) (hB : bs.length ≤ 2 ^ 64) :
    ptsTo base .full bs =
      ptsTo base .full (bs.take off) ∗
      ptsTo (base + BitVec.ofNat 64 off) .full ((bs.drop off).take len) ∗
      ptsTo (base + BitVec.ofNat 64 (off + len)) .full (bs.drop (off + len)) := by
  have hL : ((bs.drop off).take len).length = len := by simp; omega
  have hEq : updateBytes bs off ((bs.drop off).take len) = bs := by
    unfold updateBytes
    rw [hL, List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have h := ptsTo_slice_replace (base := base) (bs := bs) (patch := (bs.drop off).take len) (off := off)
    (by omega) hB
  rw [hL, hEq] at h
  exact h.symm

/-- Sequential application of `(off, patch)` writes onto `bs` via `updateBytes`. -/
private def applyWrites (bs : List (BitVec 8)) : List (Nat × List (BitVec 8)) → List (BitVec 8)
  | [] => bs
  | (off, patch) :: rest => applyWrites (updateBytes bs off patch) rest

private theorem applyWrites_append (bs : List (BitVec 8)) (w1 w2 : List (Nat × List (BitVec 8))) :
    applyWrites bs (w1 ++ w2) = applyWrites (applyWrites bs w1) w2 := by
  induction w1 generalizing bs with
  | nil => rfl
  | cons x rest ih => exact ih (updateBytes bs x.1 x.2)

private theorem applyWrites_length (bs : List (BitVec 8)) (ws : List (Nat × List (BitVec 8)))
    (hIn : ∀ p ∈ ws, p.1 + p.2.length ≤ bs.length) :
    (applyWrites bs ws).length = bs.length := by
  induction ws generalizing bs with
  | nil => rfl
  | cons p rest ih =>
      have hp : p.1 + p.2.length ≤ bs.length := hIn p (by simp)
      have hLen := updateBytes_length hp
      rw [applyWrites, ih (updateBytes bs p.1 p.2) (fun q hq => by rw [hLen]; exact hIn q (by simp [hq])), hLen]

private theorem applyWrites_getElem_outside (bs : List (BitVec 8)) (ws : List (Nat × List (BitVec 8)))
    (idx : Nat) (hIdx : idx < bs.length)
    (hIn : ∀ p ∈ ws, p.1 + p.2.length ≤ bs.length)
    (hOut : ∀ p ∈ ws, idx < p.1 ∨ p.1 + p.2.length ≤ idx) :
    (applyWrites bs ws)[idx]'(by rw [applyWrites_length bs ws hIn]; exact hIdx) = bs[idx] := by
  induction ws generalizing bs with
  | nil => rfl
  | cons p rest ih =>
      have hp : p.1 + p.2.length ≤ bs.length := hIn p (by simp)
      have hLen := updateBytes_length hp
      have h1 := ih (updateBytes bs p.1 p.2) (by rw [hLen]; exact hIdx)
        (fun q hq => by rw [hLen]; exact hIn q (by simp [hq]))
        (fun q hq => hOut q (by simp [hq]))
      have h2 := updateBytes_getElem_outside hp hIdx (hOut p (by simp))
      simpa [applyWrites] using h1.trans h2

private theorem drop_take_applyWrites_disjoint (bs : List (BitVec 8)) (ws : List (Nat × List (BitVec 8)))
    (rOff rLen : Nat) (hR : rOff + rLen ≤ bs.length)
    (hIn : ∀ p ∈ ws, p.1 + p.2.length ≤ bs.length)
    (hDisj : ∀ p ∈ ws, rOff + rLen ≤ p.1 ∨ p.1 + p.2.length ≤ rOff) :
    ((applyWrites bs ws).drop rOff).take rLen = (bs.drop rOff).take rLen := by
  apply slice_eq_of_getElem (by rw [applyWrites_length bs ws hIn]; exact hR) hR
  intro k hk
  exact applyWrites_getElem_outside bs ws (rOff + k) (by omega) hIn (fun p hp => by
    have := hDisj p hp; omega)

/-- Exact write-logging symbolic stepper for `b153` and `b154[0..34]` (no SIMD `isaRaw`,
    only `pure`, reads of `sigma` at `[20976..21008)`, and byte/word/128-bit stores to `ab 0`). -/
private def logAllocaMap : AllocaId → Option SymVal
  | 0 => some (.ptr 0 0)
  | _ => none

private def stepLogOp (ab0 : BitVec 64) (vSigLo vSigHi : BitVec 128) (op : Op)
    (senv : List SymVal) (revWrites : List (Nat × List (BitVec 8))) :
    Option (List SymVal × List (Nat × List (BitVec 8))) :=
  match op with
  | .pure p argVars =>
      (MlKemV5BufSim.stepMlKemPure (fun _ => none) logAllocaMap p
        (argVars.map (symEnvGet senv))).map fun sv => (sv :: senv, revWrites)
  | .load .w128 addrVar =>
      match symEnvGet senv addrVar with
      | .ptr bi off =>
          if Nat.beq bi 0 && Nat.beq off 20976 then some (.val (.v128 vSigLo) :: senv, revWrites)
          else if Nat.beq bi 0 && Nat.beq off 20992 then some (.val (.v128 vSigHi) :: senv, revWrites)
          else none
      | _ => none
  | .store w addrVar valVar =>
      match symEnvGet senv addrVar with
      | .ptr 0 off =>
          if Nat.ble (off + w.bytes) 25440 && MlKemV5BufSim.disjointRange off w.bytes 20976 32 then
            let v := (symEnvGet senv valVar).eval (fun _ => ab0)
            some (senv, (off, Val.encodeLE w v) :: revWrites)
          else none
      | _ => none
  | _ => none

private def stepLogOps (ab0 : BitVec 64) (vSigLo vSigHi : BitVec 128) :
    List Op → List SymVal → List (Nat × List (BitVec 8)) →
    Option (List SymVal × List (Nat × List (BitVec 8)))
  | [], senv, rw => some (senv, rw.reverse)
  | op :: rest, senv, rw =>
      match stepLogOp ab0 vSigLo vSigHi op senv rw with
      | none => none
      | some (senv', rw') => stepLogOps ab0 vSigLo vSigHi rest senv' rw'

private theorem stepMlKemPure_eval_log {ab : AllocaId → BitVec 64} {symAddr : SymId → BitVec 64}
    {tls : BitVec 64} {p : CorePureOp} {sargs : List SymVal} {sv : SymVal}
    (h : MlKemV5BufSim.stepMlKemPure (fun _ => none) logAllocaMap p sargs = some sv) :
    evalCorePureOp symAddr ab tls p (sargs.map (SymVal.eval (fun _ => ab 0))) =
      sv.eval (fun _ => ab 0) := by
  have hB : ∀ (i : Nat) (sb : SymBuf), ([{ base := ab 0, len := 0 : SymBuf }])[i]? = some sb →
      sb.base = (fun _ => ab 0) i := by
    intro i sb hi; cases i with | zero => cases hi; rfl | succ _ => cases hi
  have hAlloca : ∀ slot sv', logAllocaMap slot = some sv' →
      sv'.eval (fun _ => ab 0) = .int .w64 (ab slot) := by
    intro slot sv' hs; cases slot with | zero => cases hs; rfl | succ _ => cases hs
  have hStep : MlKemV5BufSim.stepMlKemOpsFast (fun _ => none) logAllocaMap [.pure p (List.range sargs.length)]
      sargs [{ base := ab 0, len := 0 }] =
      some (sv :: sargs, [{ base := ab 0, len := 0 }]) := by
    have hMap : (List.range sargs.length).map (symEnvGet sargs) = sargs := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp [symEnvGet, List.getD_eq_getElem?_getD, hi2]
    simp [stepMlKemOpsFast, MlKemV5BufSim.stepMlKemOp, hMap, h]
    cases sv <;> rfl
  have hMatch : SymBufsMatch [{ base := ab 0, len := 0 }] [.init (ab 0) .full []] :=
    symBufsMatch_cons (SymBuf.Matches.init_scratch (by decide)) symBufsMatch_nil
  have hReach := MlKemV5BufSim.bufFuncMReaches_of_stepMlKemOpsFast
    (symAddr := symAddr) (ab := ab) (tls := tls) (bases := fun _ => ab 0)
    (ops := [.pure p (List.range sargs.length)]) (rest := []) (regs := [])
    (k := fun e _ => .ret (e.getD 0 (.int .w64 0#64)))
    (Q := fun v _ => v = sv.eval (fun _ => ab 0))
    hB (fun _ _ h' => by cases h') hAlloca hStep hMatch
    (fun m' _ => BufFuncMReaches.ret rfl)
  have hGet : envGetList (sargs.map (SymVal.eval (fun _ => ab 0))) (List.range sargs.length) =
      sargs.map (SymVal.eval (fun _ => ab 0)) := by
    apply List.ext_getElem
    · simp [envGetList]
    · intro i hi1 hi2
      simp [envGetList, envGet, List.getD_eq_getElem?_getD] at hi1 ⊢
      have hi : i < sargs.length := by simpa using hi2
      simp [hi]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    evalPromotedOps, hGet, List.getD_cons_zero] at hReach
  unfold BufFuncMReaches at hReach
  cases hReach with
  | ret hq => exact hq

private theorem bv64_add_sub_toNat (a : BitVec 64) (n : Nat) (hn : n < 2 ^ 64) :
    (a + BitVec.ofNat 64 n - a).toNat = n := by
  have h1 : a + BitVec.ofNat 64 n - a = BitVec.ofNat 64 n := by
    rw [BitVec.add_comm]; exact BitVec.add_sub_cancel (BitVec.ofNat 64 n) a
  rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem bufFuncMReaches_of_stepLogOps_aux
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {vSigLo vSigHi : BitVec 128}
    {ops : List Op} {rest : List PromotedOp} {regs : RegEnv}
    {α : Type} {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop}
    {senv senv' : List SymVal} {acc writes : List (Nat × List (BitVec 8))}
    {bs : List (BitVec 8)}
    (hBsLen : bs.length = 25440)
    (hLo : (bs.drop 20976).take 16 = leBytes128 vSigLo)
    (hHi : (bs.drop 20992).take 16 = leBytes128 vSigHi)
    (hStep : stepLogOps (ab 0) vSigLo vSigHi ops senv acc = some (senv', writes))
    (hCont : ∀ ws, writes = acc.reverse ++ ws →
      (∀ p ∈ ws, p.1 + p.2.length ≤ 25440) →
      BufFuncMReaches [.init (ab 0) .full (applyWrites bs ws)]
        (evalPromotedOps symAddr ab tls rest (senv'.map (SymVal.eval (fun _ => ab 0))) regs k)
        Q arm64BufRawSem) :
    BufFuncMReaches [.init (ab 0) .full bs]
      (evalPromotedOps symAddr ab tls (ops.map .orig ++ rest)
        (senv.map (SymVal.eval (fun _ => ab 0))) regs k)
      Q arm64BufRawSem := by
  induction ops generalizing senv acc bs with
  | nil =>
      simp only [stepLogOps, Option.some.injEq, Prod.mk.injEq] at hStep
      rcases hStep with ⟨rfl, rfl⟩
      simpa [applyWrites] using hCont [] (by simp) (fun _ h => nomatch h)
  | cons op ops' ih =>
      simp only [stepLogOps] at hStep
      cases hOp : stepLogOp (ab 0) vSigLo vSigHi op senv acc with
      | none => rw [hOp] at hStep; cases hStep
      | some p =>
          rcases p with ⟨senv1, acc1⟩
          rw [hOp] at hStep
          cases op with
          | pure pop argVars =>
              simp only [stepLogOp, Option.map_eq_some_iff] at hOp
              rcases hOp with ⟨sv, hPure, hEq⟩
              cases hEq
              have hArgs : envGetList (senv.map (SymVal.eval (fun _ => ab 0))) argVars =
                  (argVars.map (symEnvGet senv)).map (SymVal.eval (fun _ => ab 0)) := by
                simp only [envGetList, List.map_map]
                apply List.map_congr_left
                intro v _
                simp only [Function.comp, envGet, symEnvGet, List.getD_eq_getElem?_getD,
                  List.getElem?_map]
                cases h : senv[v]? <;> rfl
              simp only [List.map_cons, List.cons_append, evalPromotedOps, hArgs,
                stepMlKemPure_eval_log hPure]
              exact ih hBsLen hLo hHi hStep hCont
          | load w addrVar =>
              cases w with
              | w128 =>
                  simp only [stepLogOp] at hOp
                  cases hA : symEnvGet senv addrVar with
                  | val _ | ptrPage _ _ | ptrPageOff _ _ => rw [hA] at hOp; cases hOp
                  | ptr bi off =>
                      rw [hA] at hOp
                      have hEnv : envGet (senv.map (SymVal.eval (fun _ => ab 0))) addrVar =
                          (SymVal.ptr bi off).eval (fun _ => ab 0) := by
                        rw [← hA]; simp only [envGet, symEnvGet, List.getD_eq_getElem?_getD,
                          List.getElem?_map]; cases senv[addrVar]? <;> rfl
                      dsimp only at hOp
                      split at hOp
                      · rename_i hC1
                        simp only [Bool.and_eq_true, Nat.beq_eq] at hC1
                        rcases hC1 with ⟨rfl, rfl⟩; cases hOp
                        simp only [List.map_cons, List.cons_append, evalPromotedOps, hEnv,
                          SymVal.eval, Val.as64]
                        refine BufFuncMReaches.load_at (idx := 0) (v := .v128 vSigLo) rfl ?_ ?_
                        · have hOff : (ab 0 + BitVec.ofNat 64 20976 - ab 0).toNat = 20976 :=
                            bv64_add_sub_toNat (ab 0) 20976 (by decide)
                          have hCond : 25440 ≤ 2 ^ 64 ∧ 20976 + 16 ≤ 25440 := by decide
                          dsimp only [BufCell.read, MemW.bytes]
                          rw [hOff, hBsLen, ite_eq_left hCond, hLo, decodeLE_w128_leBytes128]
                        · exact ih hBsLen hLo hHi hStep hCont
                      · split at hOp
                        · rename_i hC2
                          simp only [Bool.and_eq_true, Nat.beq_eq] at hC2
                          rcases hC2 with ⟨rfl, rfl⟩; cases hOp
                          simp only [List.map_cons, List.cons_append, evalPromotedOps, hEnv,
                            SymVal.eval, Val.as64]
                          refine BufFuncMReaches.load_at (idx := 0) (v := .v128 vSigHi) rfl ?_ ?_
                          · have hOff : (ab 0 + BitVec.ofNat 64 20992 - ab 0).toNat = 20992 :=
                              bv64_add_sub_toNat (ab 0) 20992 (by decide)
                            have hCond : 25440 ≤ 2 ^ 64 ∧ 20992 + 16 ≤ 25440 := by decide
                            dsimp only [BufCell.read, MemW.bytes]
                            rw [hOff, hBsLen, ite_eq_left hCond, hHi, decodeLE_w128_leBytes128]
                          · exact ih hBsLen hLo hHi hStep hCont
                        · cases hOp
              | w8 | w16 | w32 | w64 => cases hOp
          | store w addrVar valVar =>
              simp only [stepLogOp] at hOp
              cases hA : symEnvGet senv addrVar with
              | val _ | ptrPage _ _ | ptrPageOff _ _ => rw [hA] at hOp; cases hOp
              | ptr bi off =>
                  rw [hA] at hOp
                  cases bi with
                  | succ _ => cases hOp
                  | zero =>
                      cases hCond : (Nat.ble (off + w.bytes) 25440 &&
                          MlKemV5BufSim.disjointRange off w.bytes 20976 32)
                      · simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hOp; cases hOp
                      · simp only [hCond, ↓reduceIte] at hOp
                        cases hOp
                        simp only [Bool.and_eq_true, Nat.ble_eq, MlKemV5BufSim.disjointRange,
                          Bool.or_eq_true] at hCond
                        rcases hCond with ⟨hRng, hDisj⟩
                        have hEnvA : envGet (senv.map (SymVal.eval (fun _ => ab 0))) addrVar =
                            (SymVal.ptr 0 off).eval (fun _ => ab 0) := by
                          rw [← hA]; simp only [envGet, symEnvGet, List.getD_eq_getElem?_getD,
                            List.getElem?_map]; cases senv[addrVar]? <;> rfl
                        have hEnvV : envGet (senv.map (SymVal.eval (fun _ => ab 0))) valVar =
                            (symEnvGet senv valVar).eval (fun _ => ab 0) := by
                          simp only [envGet, symEnvGet, List.getD_eq_getElem?_getD,
                            List.getElem?_map]; cases senv[valVar]? <;> rfl
                        have hPtrEq : ((SymVal.ptr 0 off).eval (fun _ => ab 0)).as64 =
                            ab 0 + BitVec.ofNat 64 off := by
                          cases off <;> simp [SymVal.eval, Val.as64]
                        let v := (symEnvGet senv valVar).eval (fun _ => ab 0)
                        let patch := Val.encodeLE w v
                        have hPatchLen : patch.length = w.bytes := Val.encodeLE_length w v
                        have hWrite := BufCell.write_init_at (ab 0) bs off w v
                          (by omega) (by omega)
                        simp only [List.map_cons, List.cons_append, evalPromotedOps, hEnvA, hEnvV,
                          hPtrEq]
                        refine BufFuncMReaches.store_at (idx := 0)
                          (cs' := [.init (ab 0) .full (updateBytes bs off patch)]) rfl hWrite ?_
                        have hLen' : (updateBytes bs off patch).length = 25440 := by
                          rw [updateBytes_length (by omega), hBsLen]
                        have hLo' : ((updateBytes bs off patch).drop 20976).take 16 = leBytes128 vSigLo := by
                          rw [drop_take_updateBytes_disjoint (by omega) (by omega) (by omega), hLo]
                        have hHi' : ((updateBytes bs off patch).drop 20992).take 16 = leBytes128 vSigHi := by
                          rw [drop_take_updateBytes_disjoint (by omega) (by omega) (by omega), hHi]
                        exact ih hLen' hLo' hHi' hStep (fun ws hW hIn => by
                          have hW' : writes = acc.reverse ++ (off, patch) :: ws := by
                            simpa [List.reverse_cons, List.append_assoc] using hW
                          exact hCont ((off, patch) :: ws) hW' (fun q hq => by
                            rcases List.mem_cons.mp hq with rfl | hq'
                            · dsimp only; omega
                            · exact hIn q hq'))
          | _ => cases hOp

private theorem arm64WpFuncM_of_stepLogOps
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {α : Type} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {F : SepProp} {vSigLo vSigHi : BitVec 128}
    {ops : List Op} {rest : List PromotedOp} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    {senv senv' : List SymVal} {writes : List (Nat × List (BitVec 8))} {bs : List (BitVec 8)}
    (hBsLen : bs.length = 25440)
    (hLo : (bs.drop 20976).take 16 = leBytes128 vSigLo)
    (hHi : (bs.drop 20992).take 16 = leBytes128 vSigHi)
    (hStep : stepLogOps (ab 0) vSigLo vSigHi ops senv [] = some (senv', writes))
    (hCont : (∀ p ∈ writes, p.1 + p.2.length ≤ 25440) →
      (ptsTo (ab 0) .full (applyWrites bs writes) ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest
            (senv'.map (SymVal.eval (fun _ => ab 0))) regs k)) :
    (ptsTo (ab 0) .full bs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest)
          (senv.map (SymVal.eval (fun _ => ab 0))) regs k) := by
  rw [evalPromotedOps_append_bind]
  have hReach : BufFuncMReaches [.init (ab 0) .full bs]
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ [])
        (senv.map (SymVal.eval (fun _ => ab 0))) regs (fun e r => .ret (e, r)))
      (fun p m' => p = (senv'.map (SymVal.eval (fun _ => ab 0)), regs) ∧
        m' = [.init (ab 0) .full (applyWrites bs writes)] ∧
        (∀ q ∈ writes, q.1 + q.2.length ≤ 25440)) arm64BufRawSem :=
    bufFuncMReaches_of_stepLogOps_aux hBsLen hLo hHi hStep (fun ws hW hIn => by
      simp only [List.reverse_nil, List.nil_append] at hW; subst hW
      exact BufFuncMReaches.ret ⟨rfl, rfl, hIn⟩)
  rw [List.append_nil] at hReach
  have hWp := wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o)
    (F := F) (post := fun p => arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest p.1 p.2 k))
    (tailPost := Qtail) hReach (fun p m' ⟨hp, hm', hIn⟩ => by
      subst hp; subst hm'
      refine Entails.trans (by simp [interpBufMem, interpBufCell]; sep_perm) (hCont hIn))
  have hBind := wpFuncM_bind arm64V4Arch envCtx cfg (fun o _ => onExit o) Q Qtail
    (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig)
      (senv.map (SymVal.eval (fun _ => ab 0))) regs (fun e r => .ret (e, r)))
    (fun p => evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest p.1 p.2 k)
  simpa [arm64WpFuncM, interpBufMem, interpBufCell, hBind] using
    Entails.trans (by sep_perm :
      ptsTo (ab 0) .full bs ∗ F ⊢ (ptsTo (ab 0) .full bs ∗ emp) ∗ F) hWp

private def b153Writes (vSigLo vSigHi : BitVec 128) : List (Nat × List (BitVec 8)) :=
  [ (23569, [1#8]),
    (21008, leBytes128 vSigLo), (23504, leBytes128 vSigLo),
    (23537, leBytes128 vSigLo), (23570, leBytes128 vSigLo), (23603, leBytes128 vSigLo),
    (23602, [2#8]), (23635, [3#8]),
    (21024, leBytes128 vSigHi), (23520, leBytes128 vSigHi),
    (23553, leBytes128 vSigHi), (23586, leBytes128 vSigHi), (23619, leBytes128 vSigHi),
    (23536, [0#8]),
    (2496, leBytes128 0#128), (2480, leBytes128 0#128), (2464, leBytes128 0#128),
    (2448, leBytes128 0#128), (2432, leBytes128 0#128), (2416, leBytes128 0#128),
    (2400, leBytes128 0#128), (2384, leBytes128 0#128),
    (23328, leBytes128 0#128), (23312, leBytes128 0#128), (23296, leBytes128 0#128),
    (23280, leBytes128 0#128), (23264, leBytes128 0#128), (23248, leBytes128 0#128),
    (23232, leBytes128 0#128), (23216, leBytes128 0#128),
    (23456, leBytes128 0#128), (23440, leBytes128 0#128), (23424, leBytes128 0#128),
    (23408, leBytes128 0#128), (23392, leBytes128 0#128), (23376, leBytes128 0#128),
    (23360, leBytes128 0#128), (23344, leBytes128 0#128),
    (25152, leBytes128 0#128), (25136, leBytes128 0#128), (25120, leBytes128 0#128),
    (25104, leBytes128 0#128), (25088, leBytes128 0#128), (25072, leBytes128 0#128) ]

private def b154aWrites (ab0 : BitVec 64) : List (Nat × List (BitVec 8)) :=
  [ (25056, leBytes128 0#128), (25040, leBytes128 0#128),
    (21072, leBytes64 (ab0 + 23504#64)), (21080, leBytes64 33#64),
    (21088, leBytes64 (ab0 + 23537#64)), (21096, leBytes64 33#64) ]

private def b154bWrites (ab0 : BitVec 64) : List (Nat × List (BitVec 8)) :=
  [ (21072, leBytes64 (ab0 + 23570#64)), (21080, leBytes64 33#64),
    (21088, leBytes64 (ab0 + 23603#64)), (21096, leBytes64 33#64) ]

private def b154EntryArgs (x24 : BitVec 64) : List SymVal :=
  [ .ptr 0 21072, .ptr 0 23216, .val (.int .w64 128#64), .ptr 0 23504,
    .val (.int .w64 33#64), .ptr 0 23570, .val (.int .w64 x24), .ptr 0 25504,
    .val (.v128 0#128), .ptr 0 23537, .ptr 0 23603, .ptr 0 23344, .val (.int .w64 128#64) ]

private def b154EnvAfterC2 (x24 : BitVec 64) (rv0 rv1 : Val) : List SymVal :=
  [ .val rv1, .ptr 0 21096, .ptr 0 21088, .ptr 0 21080, .ptr 0 2384, .ptr 0 21072,
    .val (.int .w64 128#64), .val (.int .w32 128#32), .val (.int .w64 128#64), .val (.int .w32 128#32),
    .ptr 0 25040, .val (.int .w64 464#64), .ptr 0 21072, .val (.int .w64 592#64),
    .ptr 0 2384, .ptr 0 24576, .ptr 0 20480, .val rv0,
    .ptr 0 21096, .ptr 0 21088, .ptr 0 21080, .ptr 0 21072, .ptr 0 25040, .ptr 0 25056 ] ++
  (b154EntryArgs x24).reverse

private theorem step_b153_b154a_b154b_log (ab0 x24 : BitVec 64) (vSigLo vSigHi : BitVec 128) :
    match mlkemV5KyberKg_l1.blocks[153]?, mlkemV5KyberKg_l1.blocks[154]? with
    | some blk153, some blk154 =>
        (promoteBlock (keptAllocaPlan 25440) 153 blk153).ops = blk153.ops.map .orig ++ [] ∧
        blk153.term = .br 154 [74, 70, 64, 48, 76, 42, 96, 94, 59, 45, 38, 68, 62] ∧
        (promoteBlock (keptAllocaPlan 25440) 154 blk154).ops =
          (blk154.ops.take 12).map .orig ++
          (.orig (.call 9 2 [18, 17, 16, 7, 6])) ::
          (((blk154.ops.drop 13).take 20).map .orig ++
          (.orig (.call 9 2 [11, 9, 7, 13, 5])) ::
          (blk154.ops.drop 34).map .orig) ∧
        (∃ senv153,
          stepLogOps ab0 vSigLo vSigHi blk153.ops
            [.ptr 0 25504, .ptr 0 23504, .val (.int .w64 x24)] [] =
              some (senv153, b153Writes vSigLo vSigHi) ∧
          [74, 70, 64, 48, 76, 42, 96, 94, 59, 45, 38, 68, 62].map (symEnvGet senv153) =
            b154EntryArgs x24) ∧
        (∃ senv154a,
          stepLogOps ab0 vSigLo vSigHi (blk154.ops.take 12) (b154EntryArgs x24).reverse [] =
            some (senv154a, b154aWrites ab0) ∧
          [18, 17, 16, 7, 6].map (symEnvGet senv154a) =
            [.ptr 0 21072, .ptr 0 23216, .val (.int .w64 128#64),
             .ptr 0 23344, .val (.int .w64 128#64)] ∧
          ∀ rv0, ∃ senv154b,
            stepLogOps ab0 vSigLo vSigHi ((blk154.ops.drop 13).take 20) (.val rv0 :: senv154a) [] =
              some (senv154b, b154bWrites ab0) ∧
            [11, 9, 7, 13, 5].map (symEnvGet senv154b) =
              [.ptr 0 21072, .ptr 0 25040, .val (.int .w64 128#64),
               .ptr 0 2384, .val (.int .w64 128#64)] ∧
            ∀ rv1, .val rv1 :: senv154b = b154EnvAfterC2 x24 rv0 rv1)
    | _, _ => False := by
  refine ⟨rfl, rfl, rfl, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl, fun rv0 => ⟨_, rfl, rfl, fun rv1 => rfl⟩⟩⟩

private theorem b153Writes_in_written (vSigLo vSigHi : BitVec 128) :
    ∀ p ∈ b153Writes vSigLo vSigHi,
      p.1 + p.2.length ≤ 25440 ∧
      ∀ idx, p.1 ≤ idx → idx < p.1 + p.2.length → kyberKgNoiseSWritten idx := by
  intro p hp
  simp only [b153Writes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [leBytes128_eq_encodeLE, Val.encodeLE_length, MemW.bytes, List.length_singleton]
    refine ⟨by omega, fun idx h1 h2 => by unfold kyberKgNoiseSWritten; omega⟩

private theorem b154aWrites_in_written (ab0 : BitVec 64) :
    ∀ p ∈ b154aWrites ab0,
      p.1 + p.2.length ≤ 25440 ∧
      ∀ idx, p.1 ≤ idx → idx < p.1 + p.2.length → kyberKgNoiseSWritten idx := by
  intro p hp
  simp only [b154aWrites, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [leBytes128_eq_encodeLE, leBytes64_eq_encodeLE, Val.encodeLE_length, MemW.bytes]
    refine ⟨by omega, fun idx h1 h2 => by unfold kyberKgNoiseSWritten; omega⟩

private theorem b154bWrites_in_written (ab0 : BitVec 64) :
    ∀ p ∈ b154bWrites ab0,
      p.1 + p.2.length ≤ 25440 ∧
      ∀ idx, p.1 ≤ idx → idx < p.1 + p.2.length → kyberKgNoiseSWritten idx := by
  intro p hp
  simp only [b154bWrites, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  all_goals
    simp only [leBytes64_eq_encodeLE, Val.encodeLE_length, MemW.bytes]
    refine ⟨by omega, fun idx h1 h2 => by unfold kyberKgNoiseSWritten; omega⟩

/-- Helper: extract a written patch `(off, patch)` from `applyWrites bs (ws1 ++ (off, patch) :: ws2)`
    whenever no subsequent write in `ws2` overlaps `[off .. off + patch.length)`. -/
private theorem drop_take_applyWrites_hit {bs patch : List (BitVec 8)} {off : Nat}
    {ws1 ws2 : List (Nat × List (BitVec 8))}
    (hBs : off + patch.length ≤ bs.length)
    (h1 : ∀ p ∈ ws1, p.1 + p.2.length ≤ bs.length)
    (h2 : ∀ p ∈ ws2, p.1 + p.2.length ≤ bs.length)
    (hDisj2 : ∀ p ∈ ws2, off + patch.length ≤ p.1 ∨ p.1 + p.2.length ≤ off) :
    ((applyWrites bs (ws1 ++ (off, patch) :: ws2)).drop off).take patch.length = patch := by
  rw [applyWrites_append, applyWrites]
  have hL1 : (applyWrites bs ws1).length = bs.length := applyWrites_length bs ws1 h1
  have hL2 : (updateBytes (applyWrites bs ws1) off patch).length = bs.length := by
    rw [updateBytes_length (by omega), hL1]
  rw [drop_take_applyWrites_disjoint _ ws2 off patch.length (by omega)
    (fun p hp => by rw [hL2]; exact h2 p hp) hDisj2]
  exact drop_take_updateBytes_same (by omega)

private def disjWrites (ws : List (Nat × List (BitVec 8))) (off len : Nat) : Bool :=
  ws.all fun p => Nat.ble (off + len) p.1 || Nat.ble (p.1 + p.2.length) off

private theorem forall_of_disjWrites {ws : List (Nat × List (BitVec 8))} {off len : Nat}
    (h : disjWrites ws off len = true) :
    ∀ p ∈ ws, off + len ≤ p.1 ∨ p.1 + p.2.length ≤ off := by
  intro p hp
  have h1 := List.all_eq_true.mp h p hp
  simp only [Bool.or_eq_true, Nat.ble_eq] at h1
  exact h1

private theorem b153_sigma_slices {bs : List (BitVec 8)} {vSigLo vSigHi : BitVec 128}
    (hLen : bs.length = 25440) :
    let bs1 := applyWrites bs (b153Writes vSigLo vSigHi)
    let sig := leBytes128 vSigLo ++ leBytes128 vSigHi
    bs1.length = 25440 ∧
    (bs1.drop 21008).take 32 = sig ∧
    (bs1.drop 23504).take 33 = sig ++ [0#8] ∧
    (bs1.drop 23537).take 33 = sig ++ [1#8] ∧
    (bs1.drop 23570).take 33 = sig ++ [2#8] ∧
    (bs1.drop 23603).take 33 = sig ++ [3#8] := by
  have hIn : ∀ p ∈ b153Writes vSigLo vSigHi, p.1 + p.2.length ≤ bs.length := by
    rw [hLen]; exact fun p hp => (b153Writes_in_written vSigLo vSigHi p hp).1
  have hL1 : (applyWrites bs (b153Writes vSigLo vSigHi)).length = 25440 := by
    rw [applyWrites_length bs _ hIn, hLen]
  have hit : ∀ (k off : Nat) (patch : List (BitVec 8)),
      b153Writes vSigLo vSigHi =
        (b153Writes vSigLo vSigHi).take k ++ (off, patch) :: (b153Writes vSigLo vSigHi).drop (k + 1) →
      disjWrites ((b153Writes vSigLo vSigHi).drop (k + 1)) off patch.length = true →
      off + patch.length ≤ 25440 →
      ((applyWrites bs (b153Writes vSigLo vSigHi)).drop off).take patch.length = patch := by
    intro k off patch hSp hD hRng
    rw [hSp]
    exact drop_take_applyWrites_hit (by omega)
      (fun p hp => hIn p (by rw [hSp]; exact List.mem_append_left _ hp))
      (fun p hp => hIn p (by rw [hSp]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hp)))
      (forall_of_disjWrites hD)
  have h21008 : ((applyWrites bs (b153Writes vSigLo vSigHi)).drop 21008).take 16 = leBytes128 vSigLo :=
    hit 1 21008 (leBytes128 vSigLo) rfl rfl (by simp [leBytes128_eq_encodeLE, Val.encodeLE_length, MemW.bytes])
  have h21024 : ((applyWrites bs (b153Writes vSigLo vSigHi)).drop 21024).take 16 = leBytes128 vSigHi :=
    hit 8 21024 (leBytes128 vSigHi) rfl rfl (by simp [leBytes128_eq_encodeLE, Val.encodeLE_length, MemW.bytes])
  have h23504 : ((applyWrites bs (b153Writes vSigLo vSigHi)).drop 23504).take 16 = leBytes128 vSigLo :=
    hit 2 23504 (leBytes128 vSigLo) rfl rfl (by simp [leBytes128_eq_encodeLE, Val.encodeLE_length, MemW.bytes])
  have h23520 : ((applyWrites bs (b153Writes vSigLo vSigHi)).drop 23520).take 16 = leBytes128 vSigHi :=
    hit 9 23520 (leBytes128 vSigHi) rfl rfl (by simp [leBytes128_eq_encodeLE, Val.encodeLE_length, MemW.bytes])
  have h23536 : ((applyWrites bs (b153Writes vSigLo vSigHi)).drop 23536).take 1 = [0#8] :=
    hit 13 23536 [0#8] rfl rfl (by decide)
  have h23537 : ((applyWrites bs (b153Writes vSigLo vSigHi)).drop 23537).take 16 = leBytes128 vSigLo :=
    hit 3 23537 (leBytes128 vSigLo) rfl rfl (by simp [leBytes128_eq_encodeLE, Val.encodeLE_length, MemW.bytes])
  have h23553 : ((applyWrites bs (b153Writes vSigLo vSigHi)).drop 23553).take 16 = leBytes128 vSigHi :=
    hit 10 23553 (leBytes128 vSigHi) rfl rfl (by simp [leBytes128_eq_encodeLE, Val.encodeLE_length, MemW.bytes])
  have h23569 : ((applyWrites bs (b153Writes vSigLo vSigHi)).drop 23569).take 1 = [1#8] :=
    hit 0 23569 [1#8] rfl rfl (by decide)
  have h23570 : ((applyWrites bs (b153Writes vSigLo vSigHi)).drop 23570).take 16 = leBytes128 vSigLo :=
    hit 4 23570 (leBytes128 vSigLo) rfl rfl (by simp [leBytes128_eq_encodeLE, Val.encodeLE_length, MemW.bytes])
  have h23586 : ((applyWrites bs (b153Writes vSigLo vSigHi)).drop 23586).take 16 = leBytes128 vSigHi :=
    hit 11 23586 (leBytes128 vSigHi) rfl rfl (by simp [leBytes128_eq_encodeLE, Val.encodeLE_length, MemW.bytes])
  have h23602 : ((applyWrites bs (b153Writes vSigLo vSigHi)).drop 23602).take 1 = [2#8] :=
    hit 6 23602 [2#8] rfl rfl (by decide)
  have h23603 : ((applyWrites bs (b153Writes vSigLo vSigHi)).drop 23603).take 16 = leBytes128 vSigLo :=
    hit 5 23603 (leBytes128 vSigLo) rfl rfl (by simp [leBytes128_eq_encodeLE, Val.encodeLE_length, MemW.bytes])
  have h23619 : ((applyWrites bs (b153Writes vSigLo vSigHi)).drop 23619).take 16 = leBytes128 vSigHi :=
    hit 12 23619 (leBytes128 vSigHi) rfl rfl (by simp [leBytes128_eq_encodeLE, Val.encodeLE_length, MemW.bytes])
  have h23635 : ((applyWrites bs (b153Writes vSigLo vSigHi)).drop 23635).take 1 = [3#8] :=
    hit 7 23635 [3#8] rfl rfl (by decide)
  refine ⟨hL1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (32 : Nat) = 16 + 16 from rfl, drop_take_append_slice (by omega), h21008, h21024]
  · rw [show (33 : Nat) = 32 + 1 from rfl, drop_take_append_slice (by omega),
        show (32 : Nat) = 16 + 16 from rfl, drop_take_append_slice (by omega),
        h23504, h23520, h23536]
  · rw [show (33 : Nat) = 32 + 1 from rfl, drop_take_append_slice (by omega),
        show (32 : Nat) = 16 + 16 from rfl, drop_take_append_slice (by omega),
        h23537, h23553, h23569]
  · rw [show (33 : Nat) = 32 + 1 from rfl, drop_take_append_slice (by omega),
        show (32 : Nat) = 16 + 16 from rfl, drop_take_append_slice (by omega),
        h23570, h23586, h23602]
  · rw [show (33 : Nat) = 32 + 1 from rfl, drop_take_append_slice (by omega),
        show (32 : Nat) = 16 + 16 from rfl, drop_take_append_slice (by omega),
        h23603, h23619, h23635]

private theorem b154a_desc_slice {bs : List (BitVec 8)} {ab0 : BitVec 64} (hLen : bs.length = 25440) :
    let bs' := applyWrites bs (b154aWrites ab0)
    bs'.length = 25440 ∧
    (bs'.drop 21072).take 32 = keccakSlicePairBytes (ab0 + 23504#64) 33 (ab0 + 23537#64) 33 := by
  have hIn : ∀ p ∈ b154aWrites ab0, p.1 + p.2.length ≤ bs.length := by
    rw [hLen]; exact fun p hp => (b154aWrites_in_written ab0 p hp).1
  have hL : (applyWrites bs (b154aWrites ab0)).length = 25440 := by
    rw [applyWrites_length bs _ hIn, hLen]
  have hit : ∀ (k off : Nat) (patch : List (BitVec 8)),
      b154aWrites ab0 = (b154aWrites ab0).take k ++ (off, patch) :: (b154aWrites ab0).drop (k + 1) →
      disjWrites ((b154aWrites ab0).drop (k + 1)) off patch.length = true →
      off + patch.length ≤ 25440 →
      ((applyWrites bs (b154aWrites ab0)).drop off).take patch.length = patch := by
    intro k off patch hSp hD hRng
    rw [hSp]
    exact drop_take_applyWrites_hit (by omega)
      (fun p hp => hIn p (by rw [hSp]; exact List.mem_append_left _ hp))
      (fun p hp => hIn p (by rw [hSp]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hp)))
      (forall_of_disjWrites hD)
  have h0 : ((applyWrites bs (b154aWrites ab0)).drop 21072).take 8 = leBytes64 (ab0 + 23504#64) :=
    hit 2 21072 (leBytes64 (ab0 + 23504#64)) rfl rfl (by simp [leBytes64_eq_encodeLE, Val.encodeLE_length, MemW.bytes])
  have h1 : ((applyWrites bs (b154aWrites ab0)).drop 21080).take 8 = leBytes64 33#64 :=
    hit 3 21080 (leBytes64 33#64) rfl rfl (by decide)
  have h2 : ((applyWrites bs (b154aWrites ab0)).drop 21088).take 8 = leBytes64 (ab0 + 23537#64) :=
    hit 4 21088 (leBytes64 (ab0 + 23537#64)) rfl rfl (by simp [leBytes64_eq_encodeLE, Val.encodeLE_length, MemW.bytes])
  have h3 : ((applyWrites bs (b154aWrites ab0)).drop 21096).take 8 = leBytes64 33#64 :=
    hit 5 21096 (leBytes64 33#64) rfl rfl (by decide)
  refine ⟨hL, ?_⟩
  rw [show (32 : Nat) = 16 + 16 from rfl, drop_take_append_slice (by omega),
      show (16 : Nat) = 8 + 8 from rfl, drop_take_append_slice (by omega),
      drop_take_append_slice (by omega), h0, h1, h2, h3]
  simp [keccakSlicePairBytes, List.append_assoc]

private theorem b154b_desc_slice {bs : List (BitVec 8)} {ab0 : BitVec 64} (hLen : bs.length = 25440) :
    let bs' := applyWrites bs (b154bWrites ab0)
    bs'.length = 25440 ∧
    (bs'.drop 21072).take 32 = keccakSlicePairBytes (ab0 + 23570#64) 33 (ab0 + 23603#64) 33 := by
  have hIn : ∀ p ∈ b154bWrites ab0, p.1 + p.2.length ≤ bs.length := by
    rw [hLen]; exact fun p hp => (b154bWrites_in_written ab0 p hp).1
  have hL : (applyWrites bs (b154bWrites ab0)).length = 25440 := by
    rw [applyWrites_length bs _ hIn, hLen]
  have hit : ∀ (k off : Nat) (patch : List (BitVec 8)),
      b154bWrites ab0 = (b154bWrites ab0).take k ++ (off, patch) :: (b154bWrites ab0).drop (k + 1) →
      disjWrites ((b154bWrites ab0).drop (k + 1)) off patch.length = true →
      off + patch.length ≤ 25440 →
      ((applyWrites bs (b154bWrites ab0)).drop off).take patch.length = patch := by
    intro k off patch hSp hD hRng
    rw [hSp]
    exact drop_take_applyWrites_hit (by omega)
      (fun p hp => hIn p (by rw [hSp]; exact List.mem_append_left _ hp))
      (fun p hp => hIn p (by rw [hSp]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hp)))
      (forall_of_disjWrites hD)
  have h0 : ((applyWrites bs (b154bWrites ab0)).drop 21072).take 8 = leBytes64 (ab0 + 23570#64) :=
    hit 0 21072 (leBytes64 (ab0 + 23570#64)) rfl rfl (by simp [leBytes64_eq_encodeLE, Val.encodeLE_length, MemW.bytes])
  have h1 : ((applyWrites bs (b154bWrites ab0)).drop 21080).take 8 = leBytes64 33#64 :=
    hit 1 21080 (leBytes64 33#64) rfl rfl (by decide)
  have h2 : ((applyWrites bs (b154bWrites ab0)).drop 21088).take 8 = leBytes64 (ab0 + 23603#64) :=
    hit 2 21088 (leBytes64 (ab0 + 23603#64)) rfl rfl (by simp [leBytes64_eq_encodeLE, Val.encodeLE_length, MemW.bytes])
  have h3 : ((applyWrites bs (b154bWrites ab0)).drop 21096).take 8 = leBytes64 33#64 :=
    hit 3 21096 (leBytes64 33#64) rfl rfl (by decide)
  refine ⟨hL, ?_⟩
  rw [show (32 : Nat) = 16 + 16 from rfl, drop_take_append_slice (by omega),
      show (16 : Nat) = 8 + 8 from rfl, drop_take_append_slice (by omega),
      drop_take_append_slice (by omega), h0, h1, h2, h3]
  simp [keccakSlicePairBytes, List.append_assoc]

private theorem sigma_eq_leBytes128_pair {bs sigma : List (BitVec 8)}
    (hLen : bs.length = 25440) (hSig : (bs.drop 20976).take 32 = sigma) :
    let vLo := word128OfBytesLE ((bs.drop 20976).take 16) 0
    let vHi := word128OfBytesLE ((bs.drop 20992).take 16) 0
    (bs.drop 20976).take 16 = leBytes128 vLo ∧
    (bs.drop 20992).take 16 = leBytes128 vHi ∧
    leBytes128 vLo ++ leBytes128 vHi = sigma := by
  have h16 : ∀ (s : List (BitVec 8)), s.length = 16 →
      s = leBytes128 (word128OfBytesLE s 0) := fun s hs => by
    have h1 := Val.encodeLE_decodeLE (w := .w128) (bs := s) hs
    simpa [leBytes128_eq_encodeLE, Val.decodeLE] using h1.symm
  have hLo := h16 ((bs.drop 20976).take 16) (by simp [hLen])
  have hHi := h16 ((bs.drop 20992).take 16) (by simp [hLen])
  refine ⟨hLo, hHi, ?_⟩
  rw [← hLo, ← hHi, ← drop_take_append_slice (by omega), hSig]

private theorem ptsTo_keccak_call1_split {base : BitVec 64} {bs : List (BitVec 8)}
    (hLen : bs.length = 25440) :
    ptsTo base .full bs =
      (ptsTo (base + 21072#64) .full ((bs.drop 21072).take 32) ∗
       ptsTo (base + 23504#64) .full ((bs.drop 23504).take 33) ∗
       ptsTo (base + 23537#64) .full ((bs.drop 23537).take 33) ∗
       ptsTo (base + 23216#64) .full ((bs.drop 23216).take 128) ∗
       ptsTo (base + 23344#64) .full ((bs.drop 23344).take 128)) ∗
      (ptsTo base .full (bs.take 21072) ∗
       ptsTo (base + 21104#64) .full ((bs.drop 21104).take 2112) ∗
       ptsTo (base + 23472#64) .full ((bs.drop 23472).take 32) ∗
       ptsTo (base + 23570#64) .full (bs.drop 23570)) := by
  have hS : ∀ (a b : Nat), b ≤ a → a ≤ 25440 →
      ptsTo base .full (bs.take a) =
        ptsTo base .full (bs.take b) ∗ ptsTo (base + BitVec.ofNat 64 b) .full ((bs.drop b).take (a - b)) := by
    intro a b hba ha
    rw [ptsTo_split_at base .full (bs.take a) b (by rw [List.length_take, hLen]; omega)
          (by rw [List.length_take, hLen]; omega),
        List.take_take, Nat.min_eq_left hba, List.drop_take]
  rw [ptsTo_split_at base .full bs 23570 (by omega) (by omega),
      hS 23570 23537 (by omega) (by omega),
      hS 23537 23504 (by omega) (by omega),
      hS 23504 23472 (by omega) (by omega),
      hS 23472 23344 (by omega) (by omega),
      hS 23344 23216 (by omega) (by omega),
      hS 23216 21104 (by omega) (by omega),
      hS 21104 21072 (by omega) (by omega)]
  exact AtomSep.Entails.antisymm (by sep_perm) (by sep_perm)

private theorem ptsTo_keccak_call2_split {base : BitVec 64} {bs : List (BitVec 8)}
    (hLen : bs.length = 25440) :
    ptsTo base .full bs =
      (ptsTo (base + 21072#64) .full ((bs.drop 21072).take 32) ∗
       ptsTo (base + 23570#64) .full ((bs.drop 23570).take 33) ∗
       ptsTo (base + 23603#64) .full ((bs.drop 23603).take 33) ∗
       ptsTo (base + 25040#64) .full ((bs.drop 25040).take 128) ∗
       ptsTo (base + 2384#64) .full ((bs.drop 2384).take 128)) ∗
      (ptsTo base .full (bs.take 2384) ∗
       ptsTo (base + 2512#64) .full ((bs.drop 2512).take 18560) ∗
       ptsTo (base + 21104#64) .full ((bs.drop 21104).take 2466) ∗
       ptsTo (base + 23636#64) .full ((bs.drop 23636).take 1404) ∗
       ptsTo (base + 25168#64) .full (bs.drop 25168)) := by
  have hS : ∀ (a b : Nat), b ≤ a → a ≤ 25440 →
      ptsTo base .full (bs.take a) =
        ptsTo base .full (bs.take b) ∗ ptsTo (base + BitVec.ofNat 64 b) .full ((bs.drop b).take (a - b)) := by
    intro a b hba ha
    rw [ptsTo_split_at base .full (bs.take a) b (by rw [List.length_take, hLen]; omega)
          (by rw [List.length_take, hLen]; omega),
        List.take_take, Nat.min_eq_left hba, List.drop_take]
  rw [ptsTo_split_at base .full bs 25168 (by omega) (by omega),
      hS 25168 25040 (by omega) (by omega),
      hS 25040 23636 (by omega) (by omega),
      hS 23636 23603 (by omega) (by omega),
      hS 23603 23570 (by omega) (by omega),
      hS 23570 21104 (by omega) (by omega),
      hS 21104 21072 (by omega) (by omega),
      hS 21072 2512 (by omega) (by omega),
      hS 2512 2384 (by omega) (by omega)]
  exact AtomSep.Entails.antisymm (by sep_perm) (by sep_perm)

/-- Part A (`b153` + `b154[0..34]`): copies `sigma`, builds `sigma‖0..3`, runs both
    `keccak2<136, 0x1f>` calls, and hands off to `b154.ops.drop 34`. -/
private theorem kyberKgV5_b153_to_b154Post_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {F : SepProp}
    {x24 : BitVec 64} {stack sigma : List (BitVec 8)}
    (hKeccak : KyberKgKeccak136_1fOk envCtx)
    (hAb : (ab 0).toNat + 25440 ≤ 2 ^ 64)
    (hStackLen : stack.length = 25440)
    (hSigLen : sigma.length = 32)
    (hSig : (stack.drop 20976).take 32 = sigma)
    (hCont : ∀ (stack2 : List (BitVec 8)) (rv0 rv1 : Val),
      (hLen2 : stack2.length = 25440) →
      (stack2.drop 21008).take 32 = sigma →
      (stack2.drop 23216).take 128 = shake256List 128 (sigma ++ [0#8]) →
      (stack2.drop 23344).take 128 = shake256List 128 (sigma ++ [1#8]) →
      (stack2.drop 25040).take 128 = shake256List 128 (sigma ++ [2#8]) →
      (stack2.drop 2384).take 128 = shake256List 128 (sigma ++ [3#8]) →
      (∀ idx (hIdx : idx < 25440), ¬ kyberKgNoiseSWritten idx →
        stack2[idx]'(by omega) = stack[idx]'(by omega)) →
      match mlkemV5KyberKg_l1.blocks[154]? with
      | some blk154 =>
          (ptsTo (ab 0) .full stack2 ∗ F) ⊢
            arm64WpFuncM envCtx cfg onExit
              (fun out => match out with
                | .jump nb nvs nrs => arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1
                    (keptAllocaPlan 25440) post tailPost nb nvs nrs
                | .ret vals _ => |==> (planKeptRes arm64V4Arch.logic mlkemV5KyberKg_l1.allocas
                    (keptAllocaPlan 25440) ab ∗ post vals))
              (fun vals => |==> (planKeptRes arm64V4Arch.logic mlkemV5KyberKg_l1.allocas
                  (keptAllocaPlan 25440) ab ∗ tailPost vals))
              (evalPromotedOps envCtx.symAddr ab cfg.tlsBase
                ((blk154.ops.drop 34).map .orig)
                ((b154EnvAfterC2 x24 rv0 rv1).map (SymVal.eval (fun _ => ab 0))) []
                (fun env' regs' => evalPromotedTerm blk154.term env' regs'))
      | none => False) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
        post tailPost 153 [.int .w64 x24, .int .w64 (ab 0 + 23504#64), .int .w64 (ab 0 + 25504#64)] [] := by
  let vSigLo := word128OfBytesLE ((stack.drop 20976).take 16) 0
  let vSigHi := word128OfBytesLE ((stack.drop 20992).take 16) 0
  have ⟨hLo, hHi, hSigPair⟩ := sigma_eq_leBytes128_pair hStackLen hSig
  have hLog := step_b153_b154a_b154b_log (ab 0) x24 vSigLo vSigHi
  cases hB153 : mlkemV5KyberKg_l1.blocks[153]? with
  | none => rw [hB153] at hLog; exact False.elim hLog
  | some blk153 =>
  cases hB154 : mlkemV5KyberKg_l1.blocks[154]? with
  | none => rw [hB153, hB154] at hLog; exact False.elim hLog
  | some blk154 =>
  rw [hB153, hB154] at hLog
  rcases hLog with ⟨hOps153, hTerm153, hOps154, ⟨senv153, hStep153, hArgs154⟩,
    ⟨senv154a, hStep154a, hC1Args, hRest154b⟩⟩
  -- Step b153
  refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_kyberKg_noiseS)
  rw [evalPromotedBlockStep_of_eq _ _ _ _ _ 153 hB153, hOps153]
  have hInit153 : ([.int .w64 x24, .int .w64 (ab 0 + 23504#64), .int .w64 (ab 0 + 25504#64)] : List Val).reverse =
      ([.ptr 0 25504, .ptr 0 23504, .val (.int .w64 x24)] : List SymVal).map (SymVal.eval (fun _ => ab 0)) := rfl
  rw [hInit153]
  refine arm64WpFuncM_of_stepLogOps hStackLen hLo hHi hStep153 (fun _ => ?_)
  let stack153 := applyWrites stack (b153Writes vSigLo vSigHi)
  have ⟨hL153', hSig153, hM0_153, hM1_153, hM2_153, hM3_153⟩ := b153_sigma_slices (bs := stack) (vSigLo := vSigLo) (vSigHi := vSigHi) hStackLen
  have hL153 : stack153.length = 25440 := hL153'
  rw [hSigPair] at hSig153 hM0_153 hM1_153 hM2_153 hM3_153
  have h153Pres : ∀ idx (hIdx : idx < 25440), ¬ kyberKgNoiseSWritten idx →
      stack153[idx]'(by omega) = stack[idx]'(by omega) := by
    intro idx hIdx hNot
    exact applyWrites_getElem_outside stack (b153Writes vSigLo vSigHi) idx (by omega)
      (fun p hp => by rw [hStackLen]; exact (b153Writes_in_written vSigLo vSigHi p hp).1)
      (fun p hp => by
        by_contra hIn; push Not at hIn
        exact hNot ((b153Writes_in_written vSigLo vSigHi p hp).2 idx hIn.1 hIn.2))
  have hLo153 : (stack153.drop 20976).take 16 = leBytes128 vSigLo := by
    rw [← hLo]; exact slice_eq_of_getElem (by omega) (by omega) (fun k hk =>
      h153Pres (20976 + k) (by omega) (by unfold kyberKgNoiseSWritten; omega))
  have hHi153 : (stack153.drop 20992).take 16 = leBytes128 vSigHi := by
    rw [← hHi]; exact slice_eq_of_getElem (by omega) (by omega) (fun k hk =>
      h153Pres (20992 + k) (by omega) (by unfold kyberKgNoiseSWritten; omega))
  -- Jump b153 -> b154
  simp only [evalPromotedOps, hTerm153, evalPromotedTerm, arm64WpFuncM_ret]
  have hBr154 : envGetList (senv153.map (SymVal.eval (fun _ => ab 0)))
      [74, 70, 64, 48, 76, 42, 96, 94, 59, 45, 38, 68, 62] =
      (b154EntryArgs x24).map (SymVal.eval (fun _ => ab 0)) := by
    rw [← hArgs154, List.map_map]; simp only [envGetList]
    apply List.map_congr_left; intro v _
    simp only [Function.comp, envGet, symEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases senv153[v]? <;> rfl
  rw [hBr154]
  -- Step b154[0..12]
  refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_kyberKg_noiseS)
  rw [evalPromotedBlockStep_of_eq _ _ _ _ _ 154 hB154, hOps154, ← List.map_reverse]
  refine arm64WpFuncM_of_stepLogOps hL153 hLo153 hHi153 hStep154a (fun _ => ?_)
  let stack154a := applyWrites stack153 (b154aWrites (ab 0))
  have ⟨hL154a', hDesc1⟩ := b154a_desc_slice (bs := stack153) (ab0 := ab 0) hL153
  have hL154a : stack154a.length = 25440 := hL154a'
  have h154aPres : ∀ idx (hIdx : idx < 25440), ¬ kyberKgNoiseSWritten idx →
      stack154a[idx]'(by omega) = stack[idx]'(by omega) := by
    intro idx hIdx hNot
    have h1 := applyWrites_getElem_outside stack153 (b154aWrites (ab 0)) idx (by omega)
      (fun p hp => by rw [hL153]; exact (b154aWrites_in_written (ab 0) p hp).1)
      (fun p hp => by
        by_contra hIn; push Not at hIn
        exact hNot ((b154aWrites_in_written (ab 0) p hp).2 idx hIn.1 hIn.2))
    exact h1.trans (h153Pres idx hIdx hNot)
  have hSig154a : (stack154a.drop 21008).take 32 = sigma := by
    rw [drop_take_applyWrites_disjoint stack153 _ 21008 32 (by omega)
      (fun p hp => by rw [hL153]; exact (b154aWrites_in_written (ab 0) p hp).1)
      (forall_of_disjWrites (by rfl)), hSig153]
  have hM0_154a : (stack154a.drop 23504).take 33 = sigma ++ [0#8] := by
    rw [drop_take_applyWrites_disjoint stack153 _ 23504 33 (by omega)
      (fun p hp => by rw [hL153]; exact (b154aWrites_in_written (ab 0) p hp).1)
      (forall_of_disjWrites (by rfl)), hM0_153]
  have hM1_154a : (stack154a.drop 23537).take 33 = sigma ++ [1#8] := by
    rw [drop_take_applyWrites_disjoint stack153 _ 23537 33 (by omega)
      (fun p hp => by rw [hL153]; exact (b154aWrites_in_written (ab 0) p hp).1)
      (forall_of_disjWrites (by rfl)), hM1_153]
  have hM2_154a : (stack154a.drop 23570).take 33 = sigma ++ [2#8] := by
    rw [drop_take_applyWrites_disjoint stack153 _ 23570 33 (by omega)
      (fun p hp => by rw [hL153]; exact (b154aWrites_in_written (ab 0) p hp).1)
      (forall_of_disjWrites (by rfl)), hM2_153]
  have hM3_154a : (stack154a.drop 23603).take 33 = sigma ++ [3#8] := by
    rw [drop_take_applyWrites_disjoint stack153 _ 23603 33 (by omega)
      (fun p hp => by rw [hL153]; exact (b154aWrites_in_written (ab 0) p hp).1)
      (forall_of_disjWrites (by rfl)), hM3_153]
  -- Call 1: keccak2<136, 0x1f> on (sigma‖0, sigma‖1) -> ([23216..+128), [23344..+128))
  have hC1ArgsEv : envGetList (senv154a.map (SymVal.eval (fun _ => ab 0))) [18, 17, 16, 7, 6] =
      [.int .w64 (ab 0 + 21072#64), .int .w64 (ab 0 + 23216#64), .int .w64 128#64,
       .int .w64 (ab 0 + 23344#64), .int .w64 128#64] := by
    have hMap : envGetList (senv154a.map (SymVal.eval (fun _ => ab 0))) [18, 17, 16, 7, 6] =
        ([18, 17, 16, 7, 6].map (symEnvGet senv154a)).map (SymVal.eval (fun _ => ab 0)) := by
      rw [List.map_map]; simp only [envGetList]
      apply List.map_congr_left; intro v _
      simp only [Function.comp, envGet, symEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases senv154a[v]? <;> rfl
    rw [hMap, hC1Args]; rfl
  have hAddBound : ∀ (n l : Nat), 0 < l → n + l ≤ 25440 → (ab 0 + BitVec.ofNat 64 n).toNat + l ≤ 2 ^ 64 := by
    intro n l hl hnl
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (ab 0).toNat + n < 2 ^ 64)]
    omega
  rcases hKeccak .full .full (ab 0 + 23504#64) (ab 0 + 23537#64)
      (sigma ++ [0#8]) (sigma ++ [1#8])
      ((stack154a.drop 23216).take 128) ((stack154a.drop 23344).take 128)
      (by simp [hSigLen]) (by simp [hSigLen])
      (by simp; omega) (by simp; omega)
      (hAddBound 23504 33 (by omega) (by omega)) (hAddBound 23537 33 (by omega) (by omega))
    with ⟨spec1, hCall1, hPre1, hPost1⟩
  simp only [evalPromotedOps, hC1ArgsEv]
  refine arm64WpFuncM_call spec1
    (F := (ptsTo (ab 0) .full (stack154a.take 21072) ∗
           ptsTo (ab 0 + 21104#64) .full ((stack154a.drop 21104).take 2112) ∗
           ptsTo (ab 0 + 23472#64) .full ((stack154a.drop 23472).take 32) ∗
           ptsTo (ab 0 + 23570#64) .full (stack154a.drop 23570)) ∗ F)
    hCall1 ?_ (fun rets1 => ?_)
  · rw [ptsTo_keccak_call1_split (base := ab 0) hL154a, hDesc1, hM0_154a, hM1_154a]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo (ab 0 + 21072#64) .full (keccakSlicePairBytes (ab 0 + 23504#64) 33 (ab 0 + 23537#64) 33) ∗
           ptsTo (ab 0 + 23504#64) .full (sigma ++ [0#8]) ∗
           ptsTo (ab 0 + 23537#64) .full (sigma ++ [1#8]) ∗
           ptsTo (ab 0 + 23216#64) .full ((stack154a.drop 23216).take 128) ∗
           ptsTo (ab 0 + 23344#64) .full ((stack154a.drop 23344).take 128)) ∗
          ((ptsTo (ab 0) .full (stack154a.take 21072) ∗
            ptsTo (ab 0 + 21104#64) .full ((stack154a.drop 21104).take 2112) ∗
            ptsTo (ab 0 + 23472#64) .full ((stack154a.drop 23472).take 32) ∗
            ptsTo (ab 0 + 23570#64) .full (stack154a.drop 23570)) ∗ F)) ?_
    exact sepConj_mono_left _ (hPre1 (ab 0 + 21072#64) (ab 0 + 23216#64) (ab 0 + 23344#64)
      (hAddBound 21072 32 (by omega) (by omega)) (hAddBound 23216 128 (by omega) (by omega))
      (hAddBound 23344 128 (by omega) (by omega)))
  · refine Entails.trans (sepConj_mono_right _ (hPost1 _ _ _ rets1)) ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ ⌜∃ rv, rets1 = [rv]⌝ ∗
          ((ptsTo (ab 0 + 21072#64) .full (keccakSlicePairBytes (ab 0 + 23504#64) 33 (ab 0 + 23537#64) 33) ∗
            ptsTo (ab 0 + 23504#64) .full (sigma ++ [0#8]) ∗
            ptsTo (ab 0 + 23537#64) .full (sigma ++ [1#8]) ∗
            ptsTo (ab 0 + 23216#64) .full (shake256List 128 (sigma ++ [0#8])) ∗
            ptsTo (ab 0 + 23344#64) .full (shake256List 128 (sigma ++ [1#8]))) ∗
           (ptsTo (ab 0) .full (stack154a.take 21072) ∗
            ptsTo (ab 0 + 21104#64) .full ((stack154a.drop 21104).take 2112) ∗
            ptsTo (ab 0 + 23472#64) .full ((stack154a.drop 23472).take 32) ∗
            ptsTo (ab 0 + 23570#64) .full (stack154a.drop 23570)) ∗ F)) ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨rv0, hRets1⟩ => ?_
    subst hRets1
    let prf0 := shake256List 128 (sigma ++ [0#8])
    let prf1 := shake256List 128 (sigma ++ [1#8])
    have hP0Len : prf0.length = 128 := shake256List_length 128 _
    have hP1Len : prf1.length = 128 := shake256List_length 128 _
    let stack1 := updateBytes (updateBytes stack154a 23216 prf0) 23344 prf1
    have hL1a : (updateBytes stack154a 23216 prf0).length = 25440 := by
      rw [updateBytes_length (by omega), hL154a]
    have hL1 : stack1.length = 25440 := by
      rw [updateBytes_length (by omega), hL1a]
    have hRejoin1 :
        (ptsTo (ab 0 + 21072#64) .full (keccakSlicePairBytes (ab 0 + 23504#64) 33 (ab 0 + 23537#64) 33) ∗
         ptsTo (ab 0 + 23504#64) .full (sigma ++ [0#8]) ∗
         ptsTo (ab 0 + 23537#64) .full (sigma ++ [1#8]) ∗
         ptsTo (ab 0 + 23216#64) .full prf0 ∗
         ptsTo (ab 0 + 23344#64) .full prf1) ∗
        (ptsTo (ab 0) .full (stack154a.take 21072) ∗
         ptsTo (ab 0 + 21104#64) .full ((stack154a.drop 21104).take 2112) ∗
         ptsTo (ab 0 + 23472#64) .full ((stack154a.drop 23472).take 32) ∗
         ptsTo (ab 0 + 23570#64) .full (stack154a.drop 23570)) =
        ptsTo (ab 0) .full stack1 := by
      rw [ptsTo_keccak_call1_split (base := ab 0) hL1]
      have hU : ∀ rOff rLen, rOff + rLen ≤ 25440 →
          (rOff + rLen ≤ 23216 ∨ 23472 ≤ rOff) →
          (stack1.drop rOff).take rLen = (stack154a.drop rOff).take rLen := by
        intro rOff rLen hR hD
        rw [drop_take_updateBytes_disjoint (by omega) (by omega) (by omega),
            drop_take_updateBytes_disjoint (by omega) (by omega) (by omega)]
      have hTake : stack1.take 21072 = stack154a.take 21072 := by
        simpa using hU 0 21072 (by omega) (by omega)
      have hDrop : stack1.drop 23570 = stack154a.drop 23570 := by
        have h := hU 23570 (25440 - 23570) (by omega) (by omega)
        rw [List.take_of_length_le (by simp [hL1]), List.take_of_length_le (by simp [hL154a])] at h
        exact h
      have hS0 : (stack1.drop 23216).take 128 = prf0 := by
        rw [drop_take_updateBytes_disjoint (by omega) (by omega) (by omega)]
        simpa [hP0Len] using drop_take_updateBytes_same (bs := stack154a) (patch := prf0) (off := 23216) (by omega)
      have hS1 : (stack1.drop 23344).take 128 = prf1 := by
        simpa [hP1Len] using drop_take_updateBytes_same (bs := updateBytes stack154a 23216 prf0) (patch := prf1) (off := 23344) (by omega)
      rw [hTake, hDrop, hS0, hS1,
          hU 21072 32 (by omega) (by omega), hDesc1,
          hU 23504 33 (by omega) (by omega), hM0_154a,
          hU 23537 33 (by omega) (by omega), hM1_154a,
          hU 21104 2112 (by omega) (by omega),
          hU 23472 32 (by omega) (by omega)]
    refine Entails.trans (by rw [← AtomSep.sepConj_assoc, hRejoin1]; exact Entails.rfl) ?_
    have h1Pres : ∀ idx (hIdx : idx < 25440), ¬ kyberKgNoiseSWritten idx →
        stack1[idx]'(by omega) = stack[idx]'(by omega) := by
      intro idx hIdx hNot
      have hOut0 : idx < 23216 ∨ 23216 + 128 ≤ idx := by
        by_contra hc; apply hNot; unfold kyberKgNoiseSWritten; omega
      have hOut1 : idx < 23344 ∨ 23344 + 128 ≤ idx := by
        by_contra hc; apply hNot; unfold kyberKgNoiseSWritten; omega
      have hA := updateBytes_getElem_outside (bs := updateBytes stack154a 23216 prf0) (patch := prf1)
        (off := 23344) (idx := idx) (by omega) (by omega) (by omega)
      have hB := updateBytes_getElem_outside (bs := stack154a) (patch := prf0)
        (off := 23216) (idx := idx) (by omega) (by omega) (by omega)
      exact hA.trans (hB.trans (h154aPres idx hIdx hNot))
    have hLo1 : (stack1.drop 20976).take 16 = leBytes128 vSigLo := by
      rw [← hLo]; exact slice_eq_of_getElem (by omega) (by omega) (fun k hk =>
        h1Pres (20976 + k) (by omega) (by unfold kyberKgNoiseSWritten; omega))
    have hHi1 : (stack1.drop 20992).take 16 = leBytes128 vSigHi := by
      rw [← hHi]; exact slice_eq_of_getElem (by omega) (by omega) (fun k hk =>
        h1Pres (20992 + k) (by omega) (by unfold kyberKgNoiseSWritten; omega))
    -- Step b154[13..33]
    rcases hRest154b rv0 with ⟨senv154b, hStep154b, hC2Args, hAfterC2⟩
    have hEnvC1 : ([rv0].reverse ++ senv154a.map (SymVal.eval (fun _ => ab 0))) =
        (.val rv0 :: senv154a).map (SymVal.eval (fun _ => ab 0)) := rfl
    rw [hEnvC1]
    refine arm64WpFuncM_of_stepLogOps hL1 hLo1 hHi1 hStep154b (fun _ => ?_)
    let stack154b := applyWrites stack1 (b154bWrites (ab 0))
    have ⟨hL154b', hDesc2⟩ := b154b_desc_slice (bs := stack1) (ab0 := ab 0) hL1
    have hL154b : stack154b.length = 25440 := hL154b'
    have h154bPres : ∀ idx (hIdx : idx < 25440), ¬ kyberKgNoiseSWritten idx →
        stack154b[idx]'(by omega) = stack[idx]'(by omega) := by
      intro idx hIdx hNot
      have h1 := applyWrites_getElem_outside stack1 (b154bWrites (ab 0)) idx (by omega)
        (fun p hp => by rw [hL1]; exact (b154bWrites_in_written (ab 0) p hp).1)
        (fun p hp => by
          by_contra hIn; push Not at hIn
          exact hNot ((b154bWrites_in_written (ab 0) p hp).2 idx hIn.1 hIn.2))
      exact h1.trans (h1Pres idx hIdx hNot)
    have hDisj1b : ∀ rOff rLen, rOff + rLen ≤ 25440 →
        (rOff + rLen ≤ 21072 ∨ 21104 ≤ rOff) →
        (stack154b.drop rOff).take rLen = (stack1.drop rOff).take rLen := by
      intro rOff rLen hR hD
      exact drop_take_applyWrites_disjoint stack1 (b154bWrites (ab 0)) rOff rLen (by omega)
        (fun p hp => by rw [hL1]; exact (b154bWrites_in_written (ab 0) p hp).1)
        (fun p hp => by
          simp only [b154bWrites, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl
          all_goals (simp only [leBytes64_eq_encodeLE, Val.encodeLE_length, MemW.bytes]; omega))
    have hSig154b : (stack154b.drop 21008).take 32 = sigma := by
      rw [hDisj1b 21008 32 (by omega) (by omega),
          drop_take_updateBytes_disjoint (by omega) (by omega) (by omega),
          drop_take_updateBytes_disjoint (by omega) (by omega) (by omega), hSig154a]
    have hP0_154b : (stack154b.drop 23216).take 128 = prf0 := by
      rw [hDisj1b 23216 128 (by omega) (by omega),
          drop_take_updateBytes_disjoint (by omega) (by omega) (by omega)]
      simpa [hP0Len] using drop_take_updateBytes_same (bs := stack154a) (patch := prf0) (off := 23216) (by omega)
    have hP1_154b : (stack154b.drop 23344).take 128 = prf1 := by
      rw [hDisj1b 23344 128 (by omega) (by omega)]
      simpa [hP1Len] using drop_take_updateBytes_same (bs := updateBytes stack154a 23216 prf0) (patch := prf1) (off := 23344) (by omega)
    have hM2_154b : (stack154b.drop 23570).take 33 = sigma ++ [2#8] := by
      rw [hDisj1b 23570 33 (by omega) (by omega),
          drop_take_updateBytes_disjoint (by omega) (by omega) (by omega),
          drop_take_updateBytes_disjoint (by omega) (by omega) (by omega), hM2_154a]
    have hM3_154b : (stack154b.drop 23603).take 33 = sigma ++ [3#8] := by
      rw [hDisj1b 23603 33 (by omega) (by omega),
          drop_take_updateBytes_disjoint (by omega) (by omega) (by omega),
          drop_take_updateBytes_disjoint (by omega) (by omega) (by omega), hM3_154a]
    -- Call 2: keccak2<136, 0x1f> on (sigma‖2, sigma‖3) -> ([25040..+128), [2384..+128))
    have hC2ArgsEv : envGetList (senv154b.map (SymVal.eval (fun _ => ab 0))) [11, 9, 7, 13, 5] =
        [.int .w64 (ab 0 + 21072#64), .int .w64 (ab 0 + 25040#64), .int .w64 128#64,
         .int .w64 (ab 0 + 2384#64), .int .w64 128#64] := by
      have hMap : envGetList (senv154b.map (SymVal.eval (fun _ => ab 0))) [11, 9, 7, 13, 5] =
          ([11, 9, 7, 13, 5].map (symEnvGet senv154b)).map (SymVal.eval (fun _ => ab 0)) := by
        rw [List.map_map]; simp only [envGetList]
        apply List.map_congr_left; intro v _
        simp only [Function.comp, envGet, symEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases senv154b[v]? <;> rfl
      rw [hMap, hC2Args]; rfl
    rcases hKeccak .full .full (ab 0 + 23570#64) (ab 0 + 23603#64)
        (sigma ++ [2#8]) (sigma ++ [3#8])
        ((stack154b.drop 25040).take 128) ((stack154b.drop 2384).take 128)
        (by simp [hSigLen]) (by simp [hSigLen])
        (by simp; omega) (by simp; omega)
        (hAddBound 23570 33 (by omega) (by omega)) (hAddBound 23603 33 (by omega) (by omega))
      with ⟨spec2, hCall2, hPre2, hPost2⟩
    simp only [evalPromotedOps, hC2ArgsEv]
    refine arm64WpFuncM_call spec2
      (F := (ptsTo (ab 0) .full (stack154b.take 2384) ∗
             ptsTo (ab 0 + 2512#64) .full ((stack154b.drop 2512).take 18560) ∗
             ptsTo (ab 0 + 21104#64) .full ((stack154b.drop 21104).take 2466) ∗
             ptsTo (ab 0 + 23636#64) .full ((stack154b.drop 23636).take 1404) ∗
             ptsTo (ab 0 + 25168#64) .full (stack154b.drop 25168)) ∗ F)
      hCall2 ?_ (fun rets2 => ?_)
    · rw [ptsTo_keccak_call2_split (base := ab 0) hL154b, hDesc2, hM2_154b, hM3_154b]
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsTo (ab 0 + 21072#64) .full (keccakSlicePairBytes (ab 0 + 23570#64) 33 (ab 0 + 23603#64) 33) ∗
             ptsTo (ab 0 + 23570#64) .full (sigma ++ [2#8]) ∗
             ptsTo (ab 0 + 23603#64) .full (sigma ++ [3#8]) ∗
             ptsTo (ab 0 + 25040#64) .full ((stack154b.drop 25040).take 128) ∗
             ptsTo (ab 0 + 2384#64) .full ((stack154b.drop 2384).take 128)) ∗
            ((ptsTo (ab 0) .full (stack154b.take 2384) ∗
              ptsTo (ab 0 + 2512#64) .full ((stack154b.drop 2512).take 18560) ∗
              ptsTo (ab 0 + 21104#64) .full ((stack154b.drop 21104).take 2466) ∗
              ptsTo (ab 0 + 23636#64) .full ((stack154b.drop 23636).take 1404) ∗
              ptsTo (ab 0 + 25168#64) .full (stack154b.drop 25168)) ∗ F)) ?_
      exact sepConj_mono_left _ (hPre2 (ab 0 + 21072#64) (ab 0 + 25040#64) (ab 0 + 2384#64)
        (hAddBound 21072 32 (by omega) (by omega)) (hAddBound 25040 128 (by omega) (by omega))
        (hAddBound 2384 128 (by omega) (by omega)))
    · refine Entails.trans (sepConj_mono_right _ (hPost2 _ _ _ rets2)) ?_
      refine Entails.trans (by sep_perm :
        _ ⊢ ⌜∃ rv, rets2 = [rv]⌝ ∗
            ((ptsTo (ab 0 + 21072#64) .full (keccakSlicePairBytes (ab 0 + 23570#64) 33 (ab 0 + 23603#64) 33) ∗
              ptsTo (ab 0 + 23570#64) .full (sigma ++ [2#8]) ∗
              ptsTo (ab 0 + 23603#64) .full (sigma ++ [3#8]) ∗
              ptsTo (ab 0 + 25040#64) .full (shake256List 128 (sigma ++ [2#8])) ∗
              ptsTo (ab 0 + 2384#64) .full (shake256List 128 (sigma ++ [3#8]))) ∗
             (ptsTo (ab 0) .full (stack154b.take 2384) ∗
              ptsTo (ab 0 + 2512#64) .full ((stack154b.drop 2512).take 18560) ∗
              ptsTo (ab 0 + 21104#64) .full ((stack154b.drop 21104).take 2466) ∗
              ptsTo (ab 0 + 23636#64) .full ((stack154b.drop 23636).take 1404) ∗
              ptsTo (ab 0 + 25168#64) .full (stack154b.drop 25168)) ∗ F)) ?_
      refine AtomSep.pure_sepConj_elim_left fun ⟨rv1, hRets2⟩ => ?_
      subst hRets2
      let prf2 := shake256List 128 (sigma ++ [2#8])
      let prf3 := shake256List 128 (sigma ++ [3#8])
      have hP2Len : prf2.length = 128 := shake256List_length 128 _
      have hP3Len : prf3.length = 128 := shake256List_length 128 _
      let stack2 := updateBytes (updateBytes stack154b 25040 prf2) 2384 prf3
      have hL2a : (updateBytes stack154b 25040 prf2).length = 25440 := by
        rw [updateBytes_length (by omega), hL154b]
      have hL2 : stack2.length = 25440 := by
        rw [updateBytes_length (by omega), hL2a]
      have hU2 : ∀ rOff rLen, rOff + rLen ≤ 25440 →
          (rOff + rLen ≤ 2384 ∨ 2512 ≤ rOff) →
          (rOff + rLen ≤ 25040 ∨ 25168 ≤ rOff) →
          (stack2.drop rOff).take rLen = (stack154b.drop rOff).take rLen := by
        intro rOff rLen hR hD3 hD2
        rw [drop_take_updateBytes_disjoint (by omega) (by omega) (by omega),
            drop_take_updateBytes_disjoint (by omega) (by omega) (by omega)]
      have hS2 : (stack2.drop 25040).take 128 = prf2 := by
        rw [drop_take_updateBytes_disjoint (by omega) (by omega) (by omega)]
        simpa [hP2Len] using drop_take_updateBytes_same (bs := stack154b) (patch := prf2) (off := 25040) (by omega)
      have hS3 : (stack2.drop 2384).take 128 = prf3 := by
        simpa [hP3Len] using drop_take_updateBytes_same (bs := updateBytes stack154b 25040 prf2) (patch := prf3) (off := 2384) (by omega)
      have hRejoin2 :
          (ptsTo (ab 0 + 21072#64) .full (keccakSlicePairBytes (ab 0 + 23570#64) 33 (ab 0 + 23603#64) 33) ∗
           ptsTo (ab 0 + 23570#64) .full (sigma ++ [2#8]) ∗
           ptsTo (ab 0 + 23603#64) .full (sigma ++ [3#8]) ∗
           ptsTo (ab 0 + 25040#64) .full prf2 ∗
           ptsTo (ab 0 + 2384#64) .full prf3) ∗
          (ptsTo (ab 0) .full (stack154b.take 2384) ∗
           ptsTo (ab 0 + 2512#64) .full ((stack154b.drop 2512).take 18560) ∗
           ptsTo (ab 0 + 21104#64) .full ((stack154b.drop 21104).take 2466) ∗
           ptsTo (ab 0 + 23636#64) .full ((stack154b.drop 23636).take 1404) ∗
           ptsTo (ab 0 + 25168#64) .full (stack154b.drop 25168)) =
          ptsTo (ab 0) .full stack2 := by
        rw [ptsTo_keccak_call2_split (base := ab 0) hL2]
        have hTake : stack2.take 2384 = stack154b.take 2384 := by
          simpa using hU2 0 2384 (by omega) (by omega) (by omega)
        have hDrop : stack2.drop 25168 = stack154b.drop 25168 := by
          have h := hU2 25168 (25440 - 25168) (by omega) (by omega) (by omega)
          rw [List.take_of_length_le (by simp [hL2]), List.take_of_length_le (by simp [hL154b])] at h
          exact h
        rw [hTake, hDrop, hS2, hS3,
            hU2 21072 32 (by omega) (by omega) (by omega), hDesc2,
            hU2 23570 33 (by omega) (by omega) (by omega), hM2_154b,
            hU2 23603 33 (by omega) (by omega) (by omega), hM3_154b,
            hU2 2512 18560 (by omega) (by omega) (by omega),
            hU2 21104 2466 (by omega) (by omega) (by omega),
            hU2 23636 1404 (by omega) (by omega) (by omega)]
      refine Entails.trans (by rw [← AtomSep.sepConj_assoc, hRejoin2]; exact Entails.rfl) ?_
      have h2Pres : ∀ idx (hIdx : idx < 25440), ¬ kyberKgNoiseSWritten idx →
          stack2[idx]'(by omega) = stack[idx]'(by omega) := by
        intro idx hIdx hNot
        have hOut2 : idx < 25040 ∨ 25040 + 128 ≤ idx := by
          by_contra hc; apply hNot; unfold kyberKgNoiseSWritten; omega
        have hOut3 : idx < 2384 ∨ 2384 + 128 ≤ idx := by
          by_contra hc; apply hNot; unfold kyberKgNoiseSWritten; omega
        have hA := updateBytes_getElem_outside (bs := updateBytes stack154b 25040 prf2) (patch := prf3)
          (off := 2384) (idx := idx) (by omega) (by omega) (by omega)
        have hB := updateBytes_getElem_outside (bs := stack154b) (patch := prf2)
          (off := 25040) (idx := idx) (by omega) (by omega) (by omega)
        exact hA.trans (hB.trans (h154bPres idx hIdx hNot))
      have hSig2 : (stack2.drop 21008).take 32 = sigma := by
        rw [hU2 21008 32 (by omega) (by omega) (by omega), hSig154b]
      have hP0_2 : (stack2.drop 23216).take 128 = prf0 := by
        rw [hU2 23216 128 (by omega) (by omega) (by omega), hP0_154b]
      have hP1_2 : (stack2.drop 23344).take 128 = prf1 := by
        rw [hU2 23344 128 (by omega) (by omega) (by omega), hP1_154b]
      have hEnvC2 : ([rv1].reverse ++ senv154b.map (SymVal.eval (fun _ => ab 0))) =
          (b154EnvAfterC2 x24 rv0 rv1).map (SymVal.eval (fun _ => ab 0)) := by
        rw [← hAfterC2 rv1]; rfl
      rw [hEnvC2]
      have hK := hCont stack2 rv0 rv1 hL2 hSig2 hP0_2 hP1_2 hS2 hS3 h2Pres
      rw [hB154] at hK
      exact hK

/-! ## 4. Copy + Constant Spill (`b154[34..]` + `b155` + `b156` → `b157`) -/

private def copyAllocaMap : AllocaId → Option SymVal
  | 0 => some (.ptr 0 0)
  | _ => none

private def copySymMap : SymId → Option SymVal
  | 10 => some (.ptr 3 0)  | 11 => some (.ptr 4 0)  | 12 => some (.ptr 5 0)
  | 13 => some (.ptr 6 0)  | 14 => some (.ptr 7 0)  | 15 => some (.ptr 8 0)
  | 16 => some (.ptr 9 0)  | 17 => some (.ptr 10 0) | 18 => some (.ptr 11 0)
  | 19 => some (.ptr 12 0) | 20 => some (.ptr 13 0) | 21 => some (.ptr 14 0)
  | 22 => some (.ptr 15 0) | 23 => some (.ptr 16 0) | 24 => some (.ptr 17 0)
  | 25 => some (.ptr 18 0) | 26 => some (.ptr 19 0) | 27 => some (.ptr 20 0)
  | 28 => some (.ptr 21 0) | 29 => some (.ptr 22 0) | 30 => some (.ptr 23 0)
  | 31 => some (.ptr 24 0) | 32 => some (.ptr 25 0) | 33 => some (.ptr 26 0)
  | 34 => some (.ptr 2 0)
  | _  => none

private def copyRoBuf (base : BitVec 64) (v : BitVec 128) : SymBuf :=
  { base := base, len := 16, dq := .discarded, chunk16 := some (fun _ => v) }

private theorem copyRoBuf_matches {base : BitVec 64} {bs : List (BitVec 8)} {v : BitVec 128}
    (hLen : bs.length = 16) (hW : word128OfBytesLE bs 0 = v) :
    (copyRoBuf base v).Matches (.init base .discarded bs) := by
  refine ⟨bs, rfl, hLen, show 16 ≤ 2 ^ 64 by decide, fun _ h => (by cases h), fun _ _ h => (by cases h),
    fun _ _ h => (by cases h), fun f k hF _ hLt => ?_⟩
  simp only [copyRoBuf] at hF hLt
  cases hF
  have hk : k = 0 := by omega
  subst hk
  rw [← hW, ← leBytes128_eq_encodeLE]
  simpa using (AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)).symm

private def copyRoSymBufs (envCtx : Arm64EnvCtx) : List SymBuf :=
  [ copyRoBuf (envCtx.symAddr 10) 0xfffefffefffefffe11100100fffefffe#128,
    copyRoBuf (envCtx.symAddr 11) 0xfffefffe13120302fffefffefffefffe#128,
    copyRoBuf (envCtx.symAddr 12) 0xfffefffefffefffefffefffe15140504#128,
    copyRoBuf (envCtx.symAddr 13) 0x15140504fffefffefffefffefffefffe#128,
    copyRoBuf (envCtx.symAddr 14) 0xfffefffefffefffefffefffe17160706#128,
    copyRoBuf (envCtx.symAddr 15) 0xfffefffe17160706fffefffefffefffe#128,
    copyRoBuf (envCtx.symAddr 16) 0xfffefffefffefffe19180908fffefffe#128,
    copyRoBuf (envCtx.symAddr 17) 0x19180908fffefffefffefffefffefffe#128,
    copyRoBuf (envCtx.symAddr 18) 0xfffefffefffefffefffefffe1b1a0b0a#128,
    copyRoBuf (envCtx.symAddr 19) 0x1b1a0b0afffefffefffefffefffefffe#128,
    copyRoBuf (envCtx.symAddr 20) 0xfffefffefffefffe1d1c0d0cfffefffe#128,
    copyRoBuf (envCtx.symAddr 21) 0xfffefffefffefffefffefffe1d1c0d0c#128,
    copyRoBuf (envCtx.symAddr 22) 0xfffefffefffefffe1f1e0f0efffefffe#128,
    copyRoBuf (envCtx.symAddr 23) 0xfffefffefffefffefffefffe1f1e0f0e#128,
    copyRoBuf (envCtx.symAddr 24) 0xfffefffe1f1e0f0efffefffefffefffe#128,
    copyRoBuf (envCtx.symAddr 25) 0xffffff0fffffff0effffff0dffffff0c#128,
    copyRoBuf (envCtx.symAddr 26) 0x03020302030203020100010001000100#128,
    copyRoBuf (envCtx.symAddr 27) 0xffffff0bffffff0affffff09ffffff08#128,
    copyRoBuf (envCtx.symAddr 28) 0xffffff07ffffff06ffffff05ffffff04#128,
    copyRoBuf (envCtx.symAddr 29) 0xffffff03ffffff02ffffff01ffffff00#128,
    copyRoBuf (envCtx.symAddr 30) 0x11100100fffefffefffefffefffefffe#128,
    copyRoBuf (envCtx.symAddr 31) 0xfffefffe11100100fffefffefffefffe#128,
    copyRoBuf (envCtx.symAddr 32) 0x13120302fffefffefffefffefffefffe#128,
    copyRoBuf (envCtx.symAddr 33) 0x07060706030203020504050401000100#128 ]

private def copyRoBufCells (envCtx : Arm64EnvCtx) : BufMem :=
  [ .init (envCtx.symAddr 10) .discarded cst16_off29a0Atom.bytes,
    .init (envCtx.symAddr 11) .discarded cst16_off29e0Atom.bytes,
    .init (envCtx.symAddr 12) .discarded cst16_off29f0Atom.bytes,
    .init (envCtx.symAddr 13) .discarded cst16_off2a00Atom.bytes,
    .init (envCtx.symAddr 14) .discarded cst16_off2a10Atom.bytes,
    .init (envCtx.symAddr 15) .discarded cst16_off2a20Atom.bytes,
    .init (envCtx.symAddr 16) .discarded cst16_off2a30Atom.bytes,
    .init (envCtx.symAddr 17) .discarded cst16_off2a40Atom.bytes,
    .init (envCtx.symAddr 18) .discarded cst16_off2a50Atom.bytes,
    .init (envCtx.symAddr 19) .discarded cst16_off2a60Atom.bytes,
    .init (envCtx.symAddr 20) .discarded cst16_off2a70Atom.bytes,
    .init (envCtx.symAddr 21) .discarded cst16_off2a80Atom.bytes,
    .init (envCtx.symAddr 22) .discarded cst16_off2a90Atom.bytes,
    .init (envCtx.symAddr 23) .discarded cst16_off2aa0Atom.bytes,
    .init (envCtx.symAddr 24) .discarded cst16_off2ab0Atom.bytes,
    .init (envCtx.symAddr 25) .discarded cst16_off2960Atom.bytes,
    .init (envCtx.symAddr 26) .discarded cst16_off2ac0Atom.bytes,
    .init (envCtx.symAddr 27) .discarded cst16_off2970Atom.bytes,
    .init (envCtx.symAddr 28) .discarded cst16_off2980Atom.bytes,
    .init (envCtx.symAddr 29) .discarded cst16_off2990Atom.bytes,
    .init (envCtx.symAddr 30) .discarded cst16_off29b0Atom.bytes,
    .init (envCtx.symAddr 31) .discarded cst16_off29c0Atom.bytes,
    .init (envCtx.symAddr 32) .discarded cst16_off29d0Atom.bytes,
    .init (envCtx.symAddr 33) .discarded cst16_off2ad0Atom.bytes ]

private theorem copyRoBufs_match (envCtx : Arm64EnvCtx) :
    SymBufsMatch (copyRoSymBufs envCtx) (copyRoBufCells envCtx) := by
  refine symBufsMatch_cons (copyRoBuf_matches rfl ro_sym10) ?_
  refine symBufsMatch_cons (copyRoBuf_matches rfl ro_sym11) ?_
  refine symBufsMatch_cons (copyRoBuf_matches rfl ro_sym12) ?_
  refine symBufsMatch_cons (copyRoBuf_matches rfl ro_sym13) ?_
  refine symBufsMatch_cons (copyRoBuf_matches rfl ro_sym14) ?_
  refine symBufsMatch_cons (copyRoBuf_matches rfl ro_sym15) ?_
  refine symBufsMatch_cons (copyRoBuf_matches rfl ro_sym16) ?_
  refine symBufsMatch_cons (copyRoBuf_matches rfl ro_sym17) ?_
  refine symBufsMatch_cons (copyRoBuf_matches rfl ro_sym18) ?_
  refine symBufsMatch_cons (copyRoBuf_matches rfl ro_sym19) ?_
  refine symBufsMatch_cons (copyRoBuf_matches rfl ro_sym20) ?_
  refine symBufsMatch_cons (copyRoBuf_matches rfl ro_sym21) ?_
  refine symBufsMatch_cons (copyRoBuf_matches rfl ro_sym22) ?_
  refine symBufsMatch_cons (copyRoBuf_matches rfl ro_sym23) ?_
  refine symBufsMatch_cons (copyRoBuf_matches rfl ro_sym24) ?_
  refine symBufsMatch_cons (copyRoBuf_matches rfl ro_sym25) ?_
  refine symBufsMatch_cons (copyRoBuf_matches rfl ro_sym26) ?_
  refine symBufsMatch_cons (copyRoBuf_matches rfl ro_sym27) ?_
  refine symBufsMatch_cons (copyRoBuf_matches rfl ro_sym28) ?_
  refine symBufsMatch_cons (copyRoBuf_matches rfl ro_sym29) ?_
  refine symBufsMatch_cons (copyRoBuf_matches rfl ro_sym30) ?_
  refine symBufsMatch_cons (copyRoBuf_matches rfl ro_sym31) ?_
  refine symBufsMatch_cons (copyRoBuf_matches rfl ro_sym32) ?_
  exact symBufsMatch_cons (copyRoBuf_matches rfl ro_sym33) symBufsMatch_nil

private theorem interpBufMem_copyRoBufCells (envCtx : Arm64EnvCtx) :
    interpBufMem arm64V4Arch.logic (copyRoBufCells envCtx) = kyberKgNoiseSCbdRoSep envCtx ∗ emp := by
  change
    (ptsTo (envCtx.symAddr 10) .discarded cst16_off29a0Atom.bytes ∗
     ptsTo (envCtx.symAddr 11) .discarded cst16_off29e0Atom.bytes ∗
     ptsTo (envCtx.symAddr 12) .discarded cst16_off29f0Atom.bytes ∗
     ptsTo (envCtx.symAddr 13) .discarded cst16_off2a00Atom.bytes ∗
     ptsTo (envCtx.symAddr 14) .discarded cst16_off2a10Atom.bytes ∗
     ptsTo (envCtx.symAddr 15) .discarded cst16_off2a20Atom.bytes ∗
     ptsTo (envCtx.symAddr 16) .discarded cst16_off2a30Atom.bytes ∗
     ptsTo (envCtx.symAddr 17) .discarded cst16_off2a40Atom.bytes ∗
     ptsTo (envCtx.symAddr 18) .discarded cst16_off2a50Atom.bytes ∗
     ptsTo (envCtx.symAddr 19) .discarded cst16_off2a60Atom.bytes ∗
     ptsTo (envCtx.symAddr 20) .discarded cst16_off2a70Atom.bytes ∗
     ptsTo (envCtx.symAddr 21) .discarded cst16_off2a80Atom.bytes ∗
     ptsTo (envCtx.symAddr 22) .discarded cst16_off2a90Atom.bytes ∗
     ptsTo (envCtx.symAddr 23) .discarded cst16_off2aa0Atom.bytes ∗
     ptsTo (envCtx.symAddr 24) .discarded cst16_off2ab0Atom.bytes ∗
     ptsTo (envCtx.symAddr 25) .discarded cst16_off2960Atom.bytes ∗
     ptsTo (envCtx.symAddr 26) .discarded cst16_off2ac0Atom.bytes ∗
     ptsTo (envCtx.symAddr 27) .discarded cst16_off2970Atom.bytes ∗
     ptsTo (envCtx.symAddr 28) .discarded cst16_off2980Atom.bytes ∗
     ptsTo (envCtx.symAddr 29) .discarded cst16_off2990Atom.bytes ∗
     ptsTo (envCtx.symAddr 30) .discarded cst16_off29b0Atom.bytes ∗
     ptsTo (envCtx.symAddr 31) .discarded cst16_off29c0Atom.bytes ∗
     ptsTo (envCtx.symAddr 32) .discarded cst16_off29d0Atom.bytes ∗
     ptsTo (envCtx.symAddr 33) .discarded cst16_off2ad0Atom.bytes ∗ emp) = _
  unfold kyberKgNoiseSCbdRoSep
  exact AtomSep.Entails.antisymm (by sep_perm) (by sep_perm)

private def b154EnvAfterC2Split (x24 : BitVec 64) (rv0 rv1 : Val) : List SymVal :=
  [ .val rv1, .ptr 0 21096, .ptr 0 21088, .ptr 0 21080, .ptr 0 2384, .ptr 0 21072,
    .val (.int .w64 128#64), .val (.int .w32 128#32), .val (.int .w64 128#64), .val (.int .w32 128#32),
    .ptr 0 25040, .val (.int .w64 464#64), .ptr 0 21072, .val (.int .w64 592#64),
    .ptr 0 2384, .ptr 0 24576, .ptr 0 20480, .val rv0,
    .ptr 0 21096, .ptr 0 21088, .ptr 0 21080, .ptr 0 21072, .ptr 0 25040, .ptr 0 25056,
    .val (.int .w64 128#64), .ptr 0 23344, .ptr 0 23603, .ptr 0 23537, .val (.v128 0#128),
    .ptr 1 80, .val (.int .w64 x24), .ptr 0 23570, .val (.int .w64 33#64),
    .ptr 0 23504, .val (.int .w64 128#64), .ptr 0 23216, .ptr 0 21072 ]

private def b157Args (x24 : BitVec 64) (i : Nat) : List SymVal :=
  [ .val (.int .w64 20159#64),
    .val (.int .w64 (BitVec.ofNat 64 i)),
    .val (.int .w64 8800#64),
    .ptr 2 0,
    .ptr 0 2384,
    .val (.int .w64 64855#64),
    .val (.int .w64 x24),
    .val (.int .w64 1017#64),
    .val (.int .w64 732#64),
    .ptr 1 80,
    .ptr 0 (8672 + 512 * i),
    .val (.int .w64 37463#64),
    .val (.int .w64 24313#64),
    .val (.int .w64 55004#64),
    .val (.int .w64 39294#64),
    .val (.int .w64 63994#64),
    .val (.int .w64 18426#64),
    .val (.int .w64 411#64),
    .val (.int .w64 8859#64),
    .val (.int .w64 26675#64),
    .val (.int .w64 49373#64),
    .val (.int .w64 63965#64),
    .val (.int .w64 62209#64),
    .ptr 0 (21072 + 128 * i),
    .val (.int .w64 63934#64),
    .val (.int .w64 21438#64),
    .val (.int .w64 608#64) ]

private def copyBuf0PostCache (f : Nat → BitVec 128) : List (Nat × BitVec 128) :=
  [ (2240, 0x13120302fffefffefffefffefffefffe#128),
    (2352, 0xfffefffe11100100fffefffefffefffe#128),
    (2368, 0x11100100fffefffefffefffefffefffe#128),
    (2272, 0xffffff03ffffff02ffffff01ffffff00#128),
    (1632, 0x07060706030203020504050401000100#128),
    (2288, 0xffffff07ffffff06ffffff05ffffff04#128),
    (1648, 0x03020302030203020100010001000100#128),
    (2304, 0xffffff0bffffff0affffff09ffffff08#128),
    (2032, 0xfffefffe1f1e0f0efffefffefffefffe#128),
    (2320, 0xffffff0fffffff0effffff0dffffff0c#128),
    (2048, 0xfffefffefffefffefffefffe1f1e0f0e#128),
    (21520, f 153),
    (2064, 0xfffefffefffefffe1f1e0f0efffefffe#128),
    (21536, f 154),
    (2080, 0xfffefffefffefffefffefffe1d1c0d0c#128),
    (21568, f 156),
    (2096, 0xfffefffefffefffe1d1c0d0cfffefffe#128),
    (21280, f 1464),
    (2112, 0x1b1a0b0afffefffefffefffefffefffe#128),
    (2128, 0xfffefffefffefffefffefffe1b1a0b0a#128),
    (2144, 0x19180908fffefffefffefffefffefffe#128),
    (2160, 0xfffefffefffefffe19180908fffefffe#128),
    (21456, f 149),
    (2176, 0xfffefffe17160706fffefffefffefffe#128),
    (21472, f 150),
    (2192, 0xfffefffefffefffefffefffe17160706#128),
    (21504, f 152),
    (2208, 0x15140504fffefffefffefffefffefffe#128),
    (21120, f 1454),
    (2224, 0xfffefffefffefffefffefffe15140504#128),
    (21392, f 1569),
    (2336, 0xfffefffe13120302fffefffefffefffe#128),
    (21408, f 1570),
    (2256, 0xfffefffefffefffe11100100fffefffe#128),
    (21440, f 1572),
    (21552, f 155),
    (21088, f 1452),
    (21488, f 151),
    (21328, f 1565),
    (21424, f 1571),
    (21344, f 1566),
    (21360, f 1567),
    (21376, f 1568),
    (21232, f 1461),
    (21152, f 1456),
    (21200, f 1459),
    (21248, f 1462),
    (21296, f 1465),
    (21216, f 1460),
    (21264, f 1463),
    (21312, f 1466),
    (21104, f 1453),
    (21184, f 1458),
    (21072, f 1451),
    (21168, f 1457),
    (21136, f 1455) ]

private theorem step_b154Post_to_b157 (envCtx : Arm64EnvCtx) (ab0 zetaPtr x24 : BitVec 64)
    (dqZeta : Dfrac) (f : Nat → BitVec 128) (rv0 rv1 : Val) :
    let sb0 : SymBuf := { base := ab0, len := 25424, chunk16 := some f }
    let sb1 : SymBuf := { base := ab0 + 25424#64, len := 16 }
    let sbZ : SymBuf := { base := zetaPtr, len := 256, dq := dqZeta, constBytes := some zetaAtom.bytes }
    let sbufs0 : List SymBuf := sb0 :: sb1 :: sbZ :: copyRoSymBufs envCtx
    match mlkemV5KyberKg_l1.blocks[154]? with
    | some blk154 =>
        blk154.term = .br 155 [77, 74, 9, 53, 95, 45, 121, 33, 120, 0, 39, 3, 28, 48, 6, 19, 14, 86, 83, 80, 68, 65, 62, 59] ∧
        ∃ senv1 sbufs1,
          stepMlKemOpsFast copySymMap copyAllocaMap (blk154.ops.drop 34)
            (b154EnvAfterC2Split x24 rv0 rv1) sbufs0 = some (senv1, sbufs1) ∧
          runBrChain mlkemV5KyberKg_l1 copySymMap copyAllocaMap 2 155
            ([77, 74, 9, 53, 95, 45, 121, 33, 120, 0, 39, 3, 28, 48, 6, 19, 14, 86, 83, 80, 68, 65, 62, 59].map (symEnvGet senv1))
            sbufs1 =
            some (157, b157Args x24 0,
              { sb0 with cache16 := copyBuf0PostCache f } :: sb1 :: sbZ :: copyRoSymBufs envCtx)
    | none => False := by
  exact ⟨rfl, _, _, rfl, rfl⟩

private def b157ArgsVal (ab0 zetaPtr x24 : BitVec 64) (i : Nat) : List Val :=
  [ .int .w64 20159#64, .int .w64 (BitVec.ofNat 64 i), .int .w64 8800#64,
    .int .w64 zetaPtr, .int .w64 (ab0 + 2384#64), .int .w64 64855#64,
    .int .w64 x24, .int .w64 1017#64, .int .w64 732#64,
    .int .w64 (ab0 + 25504#64), .int .w64 (ab0 + BitVec.ofNat 64 (8672 + 512 * i)),
    .int .w64 37463#64, .int .w64 24313#64, .int .w64 55004#64, .int .w64 39294#64,
    .int .w64 63994#64, .int .w64 18426#64, .int .w64 411#64, .int .w64 8859#64,
    .int .w64 26675#64, .int .w64 49373#64, .int .w64 63965#64, .int .w64 62209#64,
    .int .w64 (ab0 + BitVec.ofNat 64 (21072 + 128 * i)),
    .int .w64 63934#64, .int .w64 21438#64, .int .w64 608#64 ]

private theorem lookupNat_eq_none_of_forall_ne {α : Type} :
    ∀ (l : List (Nat × α)) (k : Nat), (∀ p ∈ l, p.1 ≠ k) → lookupNat l k = none
  | [], _, _ => rfl
  | (a, b) :: rest, k, h => by
      have hne : a ≠ k := h (a, b) (List.mem_cons_self)
      have hbeq : Nat.beq a k = false := by
        cases hEq : Nat.beq a k
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hEq) hne
      simp only [lookupNat, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact lookupNat_eq_none_of_forall_ne rest k (fun p hp => h p (List.mem_cons_of_mem _ hp))

private theorem list_eq_of_chunks16 {xs ys : List (BitVec 8)} {n : Nat}
    (hx : xs.length = 16 * n) (hy : ys.length = 16 * n)
    (hChunks : ∀ j : Nat, j < n → (xs.drop (16 * j)).take 16 = (ys.drop (16 * j)).take 16) :
    xs = ys := by
  refine List.ext_getElem (by omega) fun idx h1 h2 => ?_
  have hj : idx / 16 < n := by omega
  have hr : idx % 16 < 16 := by omega
  have hCh := congrArg (fun l => l[idx % 16]?) (hChunks (idx / 16) hj)
  have hEq : 16 * (idx / 16) + idx % 16 = idx := by omega
  simp only [List.getElem?_take, List.getElem?_drop, hr, ↓reduceIte, hEq,
    List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.some.injEq] at hCh
  exact hCh

private theorem getElem_eq_of_chunk16 {xs ys : List (BitVec 8)} {idx : Nat}
    (h1 : idx < xs.length) (h2 : idx < ys.length)
    (hCh : (xs.drop (16 * (idx / 16))).take 16 = (ys.drop (16 * (idx / 16))).take 16) :
    xs[idx] = ys[idx] := by
  have hr : idx % 16 < 16 := by omega
  have hEq : 16 * (idx / 16) + idx % 16 = idx := by omega
  have h := congrArg (fun l => l[idx % 16]?) hCh
  simp only [List.getElem?_take, List.getElem?_drop, hr, ↓reduceIte, hEq,
    List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.some.injEq] at h
  exact h

private theorem symBuf_chunk16_matches_init (base : BitVec 64) (dq : Dfrac) (n : Nat)
    (bs : List (BitVec 8)) (hLen : bs.length = 16 * n) (hLe : 16 * n ≤ 2 ^ 64) :
    SymBuf.Matches
      { base := base, len := 16 * n, dq := dq,
        chunk16 := some (fun k => word128OfBytesLE bs (16 * k)) } (.init base dq bs) := by
  refine ⟨bs, rfl, hLen, hLe, fun _ h => (by cases h), fun _ _ h => (by cases h),
    fun _ _ h => (by cases h), fun f k hF _ hLt => ?_⟩
  cases hF
  dsimp only at hLt
  rw [← leBytes128_eq_encodeLE]
  exact (AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 16 * k) (by omega)).symm

private theorem copyRoBuf_matches_inv {base : BitVec 64} {bs : List (BitVec 8)} {v : BitVec 128}
    {c : BufCell} (hLen : bs.length = 16) (hW : word128OfBytesLE bs 0 = v)
    (hM : (copyRoBuf base v).Matches c) : c = .init base .discarded bs := by
  rcases hM with ⟨bs', rfl, hLen', _, _, _, _, hCh⟩
  simp only [copyRoBuf] at hLen' hCh ⊢
  have h0 := hCh _ 0 rfl rfl (by decide)
  rw [List.drop_zero, List.take_of_length_le (by omega), ← leBytes128_eq_encodeLE, ← hW] at h0
  have h1 := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)
  rw [List.drop_zero, List.take_of_length_le (by omega)] at h1
  rw [h0, h1]

private theorem symBuf_raw_matches_init (base : BitVec 64) (dq : Dfrac) (len : Nat)
    (bs : List (BitVec 8)) (hLen : bs.length = len) (hLe : len ≤ 2 ^ 64) :
    SymBuf.Matches ({ base := base, len := len, dq := dq } : SymBuf) (.init base dq bs) :=
  ⟨bs, rfl, hLen, hLe, fun _ h => (by cases h), fun _ _ h => (by cases h),
    fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩

private theorem symBuf_const_matches_init (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hLe : bs.length ≤ 2 ^ 64) :
    SymBuf.Matches ({ base := base, len := bs.length, dq := dq, constBytes := some bs } : SymBuf) (.init base dq bs) :=
  ⟨bs, rfl, rfl, hLe, fun _ h => by cases h; rfl, fun _ _ h => (by cases h),
    fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩

private theorem copyBuf0PostCache_keys_written (f : Nat → BitVec 128) :
    ∀ p ∈ copyBuf0PostCache f,
      (0x0660 ≤ p.1 ∧ p.1 + 16 ≤ 0x0b50) ∨ (0x5250 ≤ p.1 ∧ p.1 + 16 ≤ 0x5450) := by
  simp only [copyBuf0PostCache, List.mem_cons, List.not_mem_nil, or_false]
  intro p hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem copyBuf0PostCache_cst (f : Nat → BitVec 128) :
    ∀ p ∈ kyberKgCbd2CstTable, lookupNat (copyBuf0PostCache f) p.1 = some p.2 := by
  simp only [kyberKgCbd2CstTable, List.mem_cons, List.not_mem_nil, or_false]
  intro p hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> rfl

private theorem copyBuf0PostCache_prf (f : Nat → BitVec 128) :
    (∀ j : Fin 8, lookupNat (copyBuf0PostCache f) (21072 + 16 * j.val) = some (f (1451 + j.val))) ∧
    (∀ j : Fin 8, lookupNat (copyBuf0PostCache f) (21200 + 16 * j.val) = some (f (1459 + j.val))) ∧
    (∀ j : Fin 8, lookupNat (copyBuf0PostCache f) (21328 + 16 * j.val) = some (f (1565 + j.val))) ∧
    (∀ j : Fin 8, lookupNat (copyBuf0PostCache f) (21456 + 16 * j.val) = some (f (149 + j.val))) := by
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩ <;> (fin_cases j <;> rfl)

private theorem kyberKgV5_b154Post_to_b157_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {zetaPtr x24 : BitVec 64} {dqZeta : Dfrac}
    {sigma stack2 : List (BitVec 8)} {rv0 rv1 : Val} {rs : RegEnv}
    {blk154 : V4Block}
    (hB154 : mlkemV5KyberKg_l1.blocks[154]? = some blk154)
    (hZetaAddr : envCtx.symAddr 34 = zetaPtr)
    (hL2 : stack2.length = 25440)
    (hSig2 : (stack2.drop 21008).take 32 = sigma)
    (hP0_2 : (stack2.drop 23216).take 128 = shake256List 128 (sigma ++ [0#8]))
    (hP1_2 : (stack2.drop 23344).take 128 = shake256List 128 (sigma ++ [1#8]))
    (hP2_2 : (stack2.drop 25040).take 128 = shake256List 128 (sigma ++ [2#8]))
    (hP3_2 : (stack2.drop 2384).take 128 = shake256List 128 (sigma ++ [3#8]))
    (hCont : ∀ (stack3 spill3 : List (BitVec 8)) (_hL3 : stack3.length = 25424),
      spill3.length = 16 →
      kyberKgCbd2CstSlotsInStack stack3 →
      (stack3.drop 21008).take 32 = sigma →
      (∀ i : Fin 4, (stack3.drop (21072 + 128 * i.val)).take 128 =
        shake256List 128 (sigma ++ [BitVec.ofNat 8 i.val])) →
      (∀ idx (hIdx : idx < 25424), ¬ kyberKgNoiseSWritten idx →
        stack3[idx]'(by omega) = stack2[idx]'(by omega)) →
      (ptsTo (ab 0) .full stack3 ∗
       ptsTo (ab 0 + 25424#64) .full spill3 ∗
       ptsTo zetaPtr dqZeta zetaAtom.bytes ∗
       kyberKgNoiseSCbdRoSep envCtx ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
          post tailPost 157 (b157ArgsVal (ab 0) zetaPtr x24 0) rs) :
    (ptsTo (ab 0) .full stack2 ∗ ptsTo zetaPtr dqZeta zetaAtom.bytes ∗
     kyberKgNoiseSCbdRoSep envCtx ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit
        (fun (out : StepOutcome) => match out with
          | .jump nb nvs nrs =>
              arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
                post tailPost nb nvs nrs
          | .ret vals _ =>
              |==> (planKeptRes arm64V4Arch.logic mlkemV5KyberKg_l1.allocas (keptAllocaPlan 25440) ab ∗
                post vals))
        (fun vals =>
          |==> (planKeptRes arm64V4Arch.logic mlkemV5KyberKg_l1.allocas (keptAllocaPlan 25440) ab ∗
            tailPost vals))
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase
          ((blk154.ops.drop 34).map PromotedOp.orig)
          ((b154EnvAfterC2 x24 rv0 rv1).map (SymVal.eval (fun _ => ab 0)))
          rs
          (fun env rs' => evalPromotedTerm blk154.term env rs')) := by
  let s2Low := stack2.take 25424
  let s2Spill := stack2.drop 25424
  have hLowLen : s2Low.length = 25424 := by simp [s2Low, hL2]
  have hSpillLen : s2Spill.length = 16 := by simp [s2Spill, hL2]
  let f : Nat → BitVec 128 := fun k => word128OfBytesLE s2Low (16 * k)
  let sb0 : SymBuf := { base := ab 0, len := 25424, chunk16 := some f }
  let sb1 : SymBuf := { base := ab 0 + 25424#64, len := 16 }
  let sbZ : SymBuf := { base := zetaPtr, len := 256, dq := dqZeta, constBytes := some zetaAtom.bytes }
  let sbufs0 : List SymBuf := sb0 :: sb1 :: sbZ :: copyRoSymBufs envCtx
  let m0 : BufMem :=
    .init (ab 0) .full s2Low :: .init (ab 0 + 25424#64) .full s2Spill ::
    .init zetaPtr dqZeta zetaAtom.bytes :: copyRoBufCells envCtx
  have hMatch0 : SymBufsMatch sbufs0 m0 :=
    symBufsMatch_cons (symBuf_chunk16_matches_init (ab 0) .full 1589 s2Low hLowLen (by decide))
      (symBufsMatch_cons (symBuf_raw_matches_init (ab 0 + 25424#64) .full 16 s2Spill hSpillLen (by decide))
        (symBufsMatch_cons (symBuf_const_matches_init zetaPtr dqZeta zetaAtom.bytes (by decide))
          (copyRoBufs_match envCtx)))
  have hInterp0 : interpBufMem arm64V4Arch.logic m0 =
      ptsTo (ab 0) .full s2Low ∗ ptsTo (ab 0 + 25424#64) .full s2Spill ∗
      ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ kyberKgNoiseSCbdRoSep envCtx := by
    simp only [m0, interpBufMem, interpBufCell, interpBufMem_copyRoBufCells]
    change (ptsTo (ab 0) .full s2Low ∗ (ptsTo (ab 0 + 25424#64) .full s2Spill ∗
      (ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ (kyberKgNoiseSCbdRoSep envCtx ∗ emp)))) = _
    exact AtomSep.Entails.antisymm (by sep_perm) (by sep_perm)
  have hPreEq :
      (ptsTo (ab 0) .full stack2 ∗ ptsTo zetaPtr dqZeta zetaAtom.bytes ∗
       kyberKgNoiseSCbdRoSep envCtx ∗ F) =
      (interpBufMem arm64V4Arch.logic m0 ∗ F) := by
    rw [ptsTo_split_at (ab 0) .full stack2 25424 (by omega) (by omega), hInterp0]
    exact AtomSep.Entails.antisymm (by sep_perm) (by sep_perm)
  rw [hPreEq]
  have hEnvEq : (b154EnvAfterC2 x24 rv0 rv1).map (SymVal.eval (fun _ => ab 0)) =
      (b154EnvAfterC2Split x24 rv0 rv1).map (SymVal.eval (symBases sbufs0)) := by
    have hFP : (ab 0 + 25424#64) + 80#64 = ab 0 + 25504#64 := by bv_solve
    simp only [b154EnvAfterC2, b154EnvAfterC2Split, List.map_cons, List.map_nil,
      SymVal.eval, symBases, sbufs0, sb0, sb1, List.getElem?_cons_zero, List.getElem?_cons_succ, hFP]
    rfl
  rw [hEnvEq]
  have hStepAll := step_b154Post_to_b157 envCtx (ab 0) zetaPtr x24 dqZeta f rv0 rv1
  rw [hB154] at hStepAll
  rcases hStepAll with ⟨hTerm154, senv1, sbufs1, hOps154, hChain155⟩
  have hSym : ∀ s sv, copySymMap s = some sv →
      sv.eval (symBases sbufs0) = .int .w64 (envCtx.symAddr s) := by
    intro s sv hS
    unfold copySymMap at hS
    split at hS <;> cases hS <;>
      simp [SymVal.eval, symBases, sbufs0, sb0, sb1, sbZ, copyRoSymBufs, copyRoBuf, hZetaAddr]
  have hAlloca : ∀ slot sv, copyAllocaMap slot = some sv →
      sv.eval (symBases sbufs0) = .int .w64 (ab slot) := by
    intro slot sv hA
    cases slot with
    | zero => cases hA; simp [SymVal.eval, symBases, sbufs0, sb0]
    | succ _ => cases hA
  have hNil : ((blk154.ops.drop 34).map PromotedOp.orig) = ((blk154.ops.drop 34).map PromotedOp.orig) ++ [] := by simp
  rw [hNil]
  refine arm64WpFuncM_of_stepMlKemOpsFast (bases := symBases sbufs0)
    (symBases_agree sbufs0) hSym hAlloca hOps154 hMatch0 fun m1 hM1 => ?_
  simp only [evalPromotedOps, hTerm154, evalPromotedTerm, arm64WpFuncM_ret]
  have hNextArgs :
      envGetList (senv1.map (SymVal.eval (symBases sbufs0)))
        [77, 74, 9, 53, 95, 45, 121, 33, 120, 0, 39, 3, 28, 48, 6, 19, 14, 86, 83, 80, 68, 65, 62, 59] =
      ([77, 74, 9, 53, 95, 45, 121, 33, 120, 0, 39, 3, 28, 48, 6, 19, 14, 86, 83, 80, 68, 65, 62, 59].map
        (symEnvGet senv1)).map (SymVal.eval (symBases sbufs0)) := by
    rw [List.map_map]; simp only [envGetList]
    apply List.map_congr_left; intro v _
    simp only [Function.comp, envGet, symEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases senv1[v]? <;> rfl
  rw [hNextArgs]
  let sbufsEnd : List SymBuf :=
    { sb0 with cache16 := copyBuf0PostCache f } :: sb1 :: sbZ :: copyRoSymBufs envCtx
  have hReach : BufReaches (promoteFn mlkemV5KyberKg_l1 (keptAllocaPlan 25440))
      envCtx.symAddr ab cfg.tlsBase
      (fun out m' =>
        out = .jump 157 ((b157Args x24 0).map (SymVal.eval (symBases sbufs0))) rs ∧
        SymBufsMatch sbufsEnd m')
      155
      (([77, 74, 9, 53, 95, 45, 121, 33, 120, 0, 39, 3, 28, 48, 6, 19, 14, 86, 83, 80, 68, 65, 62, 59].map
        (symEnvGet senv1)).map (SymVal.eval (symBases sbufs0)))
      rs m1 arm64BufRawSem := by
    refine bufReaches_keptAllocaPlan ?_
    exact bufReaches_runBrChain 2
      (MlKemV5BufSim.stepMlKemOpsFast_preserves_bases hOps154 (symBases_agree sbufs0))
      hSym hAlloca hChain155 hM1 fun mEnd hMEnd => .done _ _ _ _ ⟨rfl, hMEnd⟩
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_kyberKg_noiseS hReach
    (fun nb nvs nrs mEnd ⟨hOut, hMEnd⟩ => ?_) (fun _ _ _ ⟨hOut, _⟩ => by cases hOut)
  cases hOut
  have hB157Val : (b157Args x24 0).map (SymVal.eval (symBases sbufs0)) =
      b157ArgsVal (ab 0) zetaPtr x24 0 := by
    have hFP : (ab 0 + 25424#64) + 80#64 = ab 0 + 25504#64 := by bv_solve
    simp only [b157Args, b157ArgsVal, List.map_cons, List.map_nil,
      SymVal.eval, symBases, sbufs0, sb0, sb1, sbZ, List.getElem?_cons_zero, List.getElem?_cons_succ,
      hFP]
  rw [hB157Val]
  rcases symBufsMatch_cons_elim hMEnd with ⟨c0, mR1, rfl, hM0, hMR1⟩
  rcases symBufsMatch_cons_elim hMR1 with ⟨c1, mR2, rfl, hM1', hMR2⟩
  rcases symBufsMatch_cons_elim hMR2 with ⟨cZ, mR3, rfl, hMZ, hMRo⟩
  rcases hM0 with ⟨stack3, rfl, hL3, _, _, hCache16, _, hChunk16⟩
  rcases hM1' with ⟨spill3, rfl, hSp3, _, _, _, _, _⟩
  rcases hMZ with ⟨zbs, rfl, _, _, hZConst, _, _, _⟩
  dsimp only [sb0, sb1, sbZ] at hL3 hSp3 hCache16 hChunk16 hZConst ⊢
  have hZEq : zbs = zetaAtom.bytes := hZConst zetaAtom.bytes rfl
  subst hZEq
  have hRoEq : mR3 = copyRoBufCells envCtx := by
    have hRoLen : mR3.length = 24 := hMRo.1
    refine List.ext_getElem (by simp [copyRoBufCells, hRoLen]) fun idx h1 _ => ?_
    have hIdx : idx < 24 := by omega
    have hFin : ∃ k : Fin 24, k.val = idx := ⟨⟨idx, hIdx⟩, rfl⟩
    rcases hFin with ⟨k, rfl⟩
    have hSb := hMRo.2 k.val ((copyRoSymBufs envCtx)[k.val]'(by simp [copyRoSymBufs]))
      (by simp)
    rcases hSb with ⟨c, hC, hMatchC⟩
    have hGet : mR3[k.val]'(by omega) = c := by
      rw [List.getElem?_eq_getElem (by omega)] at hC
      exact Option.some.inj hC
    rw [hGet]
    fin_cases k <;> (
      simp only [copyRoSymBufs, copyRoBufCells, List.getElem_cons_zero, List.getElem_cons_succ] at hMatchC ⊢
      first
      | exact copyRoBuf_matches_inv (by decide) ro_sym10 hMatchC
      | exact copyRoBuf_matches_inv (by decide) ro_sym11 hMatchC
      | exact copyRoBuf_matches_inv (by decide) ro_sym12 hMatchC
      | exact copyRoBuf_matches_inv (by decide) ro_sym13 hMatchC
      | exact copyRoBuf_matches_inv (by decide) ro_sym14 hMatchC
      | exact copyRoBuf_matches_inv (by decide) ro_sym15 hMatchC
      | exact copyRoBuf_matches_inv (by decide) ro_sym16 hMatchC
      | exact copyRoBuf_matches_inv (by decide) ro_sym17 hMatchC
      | exact copyRoBuf_matches_inv (by decide) ro_sym18 hMatchC
      | exact copyRoBuf_matches_inv (by decide) ro_sym19 hMatchC
      | exact copyRoBuf_matches_inv (by decide) ro_sym20 hMatchC
      | exact copyRoBuf_matches_inv (by decide) ro_sym21 hMatchC
      | exact copyRoBuf_matches_inv (by decide) ro_sym22 hMatchC
      | exact copyRoBuf_matches_inv (by decide) ro_sym23 hMatchC
      | exact copyRoBuf_matches_inv (by decide) ro_sym24 hMatchC
      | exact copyRoBuf_matches_inv (by decide) ro_sym25 hMatchC
      | exact copyRoBuf_matches_inv (by decide) ro_sym26 hMatchC
      | exact copyRoBuf_matches_inv (by decide) ro_sym27 hMatchC
      | exact copyRoBuf_matches_inv (by decide) ro_sym28 hMatchC
      | exact copyRoBuf_matches_inv (by decide) ro_sym29 hMatchC
      | exact copyRoBuf_matches_inv (by decide) ro_sym30 hMatchC
      | exact copyRoBuf_matches_inv (by decide) ro_sym31 hMatchC
      | exact copyRoBuf_matches_inv (by decide) ro_sym32 hMatchC
      | exact copyRoBuf_matches_inv (by decide) ro_sym33 hMatchC)
  subst hRoEq
  have hCst3 : kyberKgCbd2CstSlotsInStack stack3 := by
    intro p hp
    have hL := (hCache16 p.1 p.2 (copyBuf0PostCache_cst f p hp)).2.2
    rwa [← leBytes128_eq_encodeLE] at hL
  have hChunk2Eq : ∀ k, 16 * k + 16 ≤ 25424 →
      Val.encodeLE .w128 (.v128 (f k)) = (stack2.drop (16 * k)).take 16 := by
    intro k hk
    rw [← leBytes128_eq_encodeLE]
    have h1 := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := s2Low) (off := 16 * k) (by omega)
    rw [h1]
    simp only [s2Low, List.drop_take, List.take_take]
    rw [Nat.min_eq_left (by omega)]
  have hSig3 : (stack3.drop 21008).take 32 = sigma := by
    rw [← hSig2]
    refine list_eq_of_chunks16 (n := 2) (by simp [hL3]) (by simp [hL2]) fun j hj => ?_
    have hjCases : j = 0 ∨ j = 1 := by omega
    rcases hjCases with rfl | rfl
    · have h0 := hChunk16 f 1313 rfl rfl (by omega)
      rw [hChunk2Eq 1313 (by omega)] at h0
      simpa [List.drop_take, List.drop_drop, List.take_take] using h0
    · have h1 := hChunk16 f 1314 rfl rfl (by omega)
      rw [hChunk2Eq 1314 (by omega)] at h1
      simpa [List.drop_take, List.drop_drop, List.take_take] using h1
  have hPrf3 : ∀ i : Fin 4, (stack3.drop (21072 + 128 * i.val)).take 128 =
      shake256List 128 (sigma ++ [BitVec.ofNat 8 i.val]) := by
    intro i
    rcases copyBuf0PostCache_prf f with ⟨hQ0, hQ1, hQ2, hQ3⟩
    fin_cases i
    · rw [← hP0_2]
      refine list_eq_of_chunks16 (n := 8) (by simp [hL3]) (by simp [hL2]) fun j hj => ?_
      have h := (hCache16 (21072 + 16 * j) (f (1451 + j)) (hQ0 ⟨j, hj⟩)).2.2
      rw [hChunk2Eq (1451 + j) (by omega)] at h
      have hOff1 : 21072 + 128 * 0 + 16 * j = 21072 + 16 * j := by omega
      have hOff2 : 23216 + 16 * j = 16 * (1451 + j) := by omega
      simp only [List.drop_take, List.drop_drop, List.take_take, hOff1, hOff2]
      rw [show min 16 (128 - 16 * j) = 16 by omega]
      exact h
    · rw [← hP1_2]
      refine list_eq_of_chunks16 (n := 8) (by simp [hL3]) (by simp [hL2]) fun j hj => ?_
      have h := (hCache16 (21200 + 16 * j) (f (1459 + j)) (hQ1 ⟨j, hj⟩)).2.2
      rw [hChunk2Eq (1459 + j) (by omega)] at h
      have hOff1 : 21072 + 128 * 1 + 16 * j = 21200 + 16 * j := by omega
      have hOff2 : 23344 + 16 * j = 16 * (1459 + j) := by omega
      simp only [List.drop_take, List.drop_drop, List.take_take, hOff1, hOff2]
      rw [show min 16 (128 - 16 * j) = 16 by omega]
      exact h
    · rw [← hP2_2]
      refine list_eq_of_chunks16 (n := 8) (by simp [hL3]) (by simp [hL2]) fun j hj => ?_
      have h := (hCache16 (21328 + 16 * j) (f (1565 + j)) (hQ2 ⟨j, hj⟩)).2.2
      rw [hChunk2Eq (1565 + j) (by omega)] at h
      have hOff1 : 21072 + 128 * 2 + 16 * j = 21328 + 16 * j := by omega
      have hOff2 : 25040 + 16 * j = 16 * (1565 + j) := by omega
      simp only [List.drop_take, List.drop_drop, List.take_take, hOff1, hOff2]
      rw [show min 16 (128 - 16 * j) = 16 by omega]
      exact h
    · rw [← hP3_2]
      refine list_eq_of_chunks16 (n := 8) (by simp [hL3]) (by simp [hL2]) fun j hj => ?_
      have h := (hCache16 (21456 + 16 * j) (f (149 + j)) (hQ3 ⟨j, hj⟩)).2.2
      rw [hChunk2Eq (149 + j) (by omega)] at h
      have hOff1 : 21072 + 128 * 3 + 16 * j = 21456 + 16 * j := by omega
      have hOff2 : 2384 + 16 * j = 16 * (149 + j) := by omega
      simp only [List.drop_take, List.drop_drop, List.take_take, hOff1, hOff2]
      rw [show min 16 (128 - 16 * j) = 16 by omega]
      exact h
  have hPres3 : ∀ idx (hIdx : idx < 25424), ¬ kyberKgNoiseSWritten idx →
      stack3[idx]'(by omega) = stack2[idx]'(by omega) := by
    intro idx hIdx hNot
    have hNone : lookupNat (copyBuf0PostCache f) (16 * (idx / 16)) = none := by
      refine lookupNat_eq_none_of_forall_ne _ _ fun p hp hEq => ?_
      have hW := copyBuf0PostCache_keys_written f p hp
      apply hNot; unfold kyberKgNoiseSWritten; omega
    have hCh := hChunk16 f (idx / 16) rfl hNone (by omega)
    rw [hChunk2Eq (idx / 16) (by omega)] at hCh
    exact getElem_eq_of_chunk16 (by omega) (by omega) hCh
  have hPostEq :
      (interpBufMem arm64V4Arch.logic
        (.init (ab 0) .full stack3 :: .init (ab 0 + 25424#64) .full spill3 ::
         .init zetaPtr dqZeta zetaAtom.bytes :: copyRoBufCells envCtx) ∗ F) =
      (ptsTo (ab 0) .full stack3 ∗ ptsTo (ab 0 + 25424#64) .full spill3 ∗
       ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ kyberKgNoiseSCbdRoSep envCtx ∗ F) := by
    simp only [interpBufMem, interpBufCell, interpBufMem_copyRoBufCells]
    change ((ptsTo (ab 0) .full stack3 ∗ (ptsTo (ab 0 + 25424#64) .full spill3 ∗
      (ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ (kyberKgNoiseSCbdRoSep envCtx ∗ emp)))) ∗ F) = _
    exact AtomSep.Entails.antisymm (by sep_perm) (by sep_perm)
  rw [hPostEq]
  exact hCont stack3 spill3 hL3 hSp3 hCst3 hSig3 hPrf3 hPres3

/-! ## 4b. Pointer-`ORR 0` Extension to `MlKemV5BufSim` (`stepKgOp` / `runKgBrChain`) -/

private def stepKgOp
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (op : Op) (senv : List SymVal) (sbufs : List SymBuf) : Option (List SymVal × List SymBuf) :=
  match op with
  | .pure (.bin .or .w64) [a, b] =>
      match symEnvGet senv a, symEnvGet senv b with
      | .val (.int .w64 0#64), .ptr i off => some (.ptr i off :: senv, sbufs)
      | .ptr i off, .val (.int .w64 0#64) => some (.ptr i off :: senv, sbufs)
      | .val (.int .w64 0#64), .val (.int .w64 x) => some (.val (.int .w64 x) :: senv, sbufs)
      | .val (.int .w64 x), .val (.int .w64 0#64) => some (.val (.int .w64 x) :: senv, sbufs)
      | _, _ => MlKemV5BufSim.stepMlKemOp symMap allocaMap op senv sbufs
  | _ => MlKemV5BufSim.stepMlKemOp symMap allocaMap op senv sbufs

private def stepKgOps
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal) :
    List Op → List SymVal → List SymBuf → Option (List SymVal × List SymBuf)
  | [], senv, sbufs => some (senv, sbufs)
  | op :: rest, senv, sbufs =>
      match stepKgOp symMap allocaMap op senv sbufs with
      | none => none
      | some (senv', sbufs') =>
          match op with
          | .store _ _ _ => MlKemV5BufSim.strictSymBufs sbufs' fun sbufs'' => stepKgOps symMap allocaMap rest senv' sbufs''
          | _ => MlKemV5BufSim.strictHead senv' fun senv'' => stepKgOps symMap allocaMap rest senv'' sbufs'

private def stepKgBlockBr (fn : V4Fn)
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (b : BlockId) (sargs : List SymVal) (sbufs : List SymBuf) :
    Option (BlockId × List SymVal × List SymBuf) :=
  match fn.blocks[b]? with
  | some blk =>
      match blk.term with
      | .br nextBlk nextArgs =>
          (stepKgOps symMap allocaMap blk.ops sargs.reverse sbufs).map fun (senv', sbufs') =>
            (nextBlk, nextArgs.map (symEnvGet senv'), sbufs')
      | _ => none
  | none => none

private def runKgBrChain (fn : V4Fn)
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal) :
    Nat → BlockId → List SymVal → List SymBuf → Option (BlockId × List SymVal × List SymBuf)
  | 0, b, sargs, sbufs => some (b, sargs, sbufs)
  | n + 1, b, sargs, sbufs =>
      (stepKgBlockBr fn symMap allocaMap b sargs sbufs).bind fun (b', sargs', sbufs') =>
        runKgBrChain fn symMap allocaMap n b' sargs' sbufs'

private theorem strictHead_eq {β : Type} (s : List SymVal) (k : List SymVal → β) :
    MlKemV5BufSim.strictHead s k = k s := by
  cases s with
  | nil => rfl
  | cons sv rest => cases sv <;> rfl

private theorem strictList_eq {α β : Type} (l : List α) (k : List α → β) :
    MlKemV5BufSim.strictList l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih =>
      simp only [MlKemV5BufSim.strictList]
      exact ih _

private theorem strictSymBufs_eq {β : Type} (bs : List SymBuf) (k : List SymBuf → β) :
    MlKemV5BufSim.strictSymBufs bs k = k bs := by
  induction bs generalizing k with
  | nil => rfl
  | cons sb rest ih =>
      simp only [MlKemV5BufSim.strictSymBufs, MlKemV5BufSim.strictSymBuf, strictList_eq]
      exact ih _

private theorem stepKgOp_preserves_bases
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {op : Op} {senv senv' : List SymVal} {sbufs sbufs' : List SymBuf} {bases : Nat → BitVec 64}
    (hStep : stepKgOp symMap allocaMap op senv sbufs = some (senv', sbufs'))
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i) :
    ∀ i sb, sbufs'[i]? = some sb → sb.base = bases i := by
  have hFallback : MlKemV5BufSim.stepMlKemOp symMap allocaMap op senv sbufs = some (senv', sbufs') →
      ∀ i sb, sbufs'[i]? = some sb → sb.base = bases i := fun h =>
    MlKemV5BufSim.stepMlKemOpsFast_preserves_bases (ops := [op])
      (by rw [MlKemV5BufSim.stepMlKemOpsFast_eq, MlKemV5BufSim.stepMlKemOps, h]; rfl)
      hBases
  cases op with
  | pure p args =>
      cases p with
      | bin bop w =>
          cases bop <;> cases w <;> try exact hFallback hStep
          cases args with
          | nil => exact hFallback hStep
          | cons a r1 =>
              cases r1 with
              | nil => exact hFallback hStep
              | cons b r2 =>
                  cases r2 with
                  | cons _ _ => exact hFallback hStep
                  | nil =>
                      dsimp only [stepKgOp] at hStep
                      split at hStep
                      · cases hStep; exact hBases
                      · cases hStep; exact hBases
                      · cases hStep; exact hBases
                      · cases hStep; exact hBases
                      · exact hFallback hStep
      | _ => exact hFallback hStep
  | _ => exact hFallback hStep

private theorem stepKgOps_preserves_bases
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {ops : List Op} {senv senv' : List SymVal} {sbufs sbufs' : List SymBuf} {bases : Nat → BitVec 64}
    (hStep : stepKgOps symMap allocaMap ops senv sbufs = some (senv', sbufs'))
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i) :
    ∀ i sb, sbufs'[i]? = some sb → sb.base = bases i := by
  induction ops generalizing senv sbufs with
  | nil => cases hStep; exact hBases
  | cons op rest ih =>
      simp only [stepKgOps] at hStep
      cases h1 : stepKgOp symMap allocaMap op senv sbufs with
      | none => rw [h1] at hStep; cases hStep
      | some p =>
          rcases p with ⟨senv1, sbufs1⟩
          rw [h1] at hStep
          have hB1 := stepKgOp_preserves_bases h1 hBases
          have hRest : stepKgOps symMap allocaMap rest senv1 sbufs1 = some (senv', sbufs') := by
            cases op <;> simp only [strictHead_eq, strictSymBufs_eq] at hStep <;> exact hStep
          exact ih hRest hB1

private theorem bufFuncMReaches_of_stepKgOp
    {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {bases : Nat → BitVec 64} {op : Op} {rest : List PromotedOp}
    {senv senv' : List SymVal} {sbufs sbufs' : List SymBuf}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop} {m : BufMem}
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepKgOp symMap allocaMap op senv sbufs = some (senv', sbufs'))
    (hMatch : SymBufsMatch sbufs m)
    (hCont : ∀ m', SymBufsMatch sbufs' m' →
      BufFuncMReaches m' (evalPromotedOps symAddr ab tls rest (senv'.map (SymVal.eval bases)) regs k)
        Q arm64BufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (PromotedOp.orig op :: rest) (senv.map (SymVal.eval bases)) regs k)
      Q arm64BufRawSem := by
  have hFallback : MlKemV5BufSim.stepMlKemOp symMap allocaMap op senv sbufs = some (senv', sbufs') →
      BufFuncMReaches m
        (evalPromotedOps symAddr ab tls (PromotedOp.orig op :: rest) (senv.map (SymVal.eval bases)) regs k)
        Q arm64BufRawSem := fun h => by
    have hFast : stepMlKemOpsFast symMap allocaMap [op] senv sbufs = some (senv', sbufs') := by
      rw [MlKemV5BufSim.stepMlKemOpsFast_eq, MlKemV5BufSim.stepMlKemOps, h]; rfl
    exact MlKemV5BufSim.bufFuncMReaches_of_stepMlKemOpsFast hBases hSym hAlloca hFast hMatch hCont
  have hEnvGet : ∀ v : VarId, envGet (senv.map (SymVal.eval bases)) v = (symEnvGet senv v).eval bases := by
    intro v; simp only [envGet, symEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases senv[v]? <;> rfl
  cases op with
  | pure p args =>
      cases p with
      | bin bop w =>
          cases bop <;> cases w <;> try exact hFallback hStep
          cases args with
          | nil => exact hFallback hStep
          | cons a r1 =>
              cases r1 with
              | nil => exact hFallback hStep
              | cons b r2 =>
                  cases r2 with
                  | cons _ _ => exact hFallback hStep
                  | nil =>
                      dsimp only [stepKgOp] at hStep
                      split at hStep
                      · rename_i i off hA hB
                        cases hStep
                        cases off <;>
                          simp only [evalPromotedOps, envGetList, List.map_cons, List.map_nil,
                            hEnvGet, hA, hB, SymVal.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt,
                            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                            Option.getD_some, ↓reduceDIte, BitVec.zero_or]
                        all_goals simpa [SymVal.eval] using hCont m hMatch
                      · rename_i i off hA hB
                        cases hStep
                        cases off <;>
                          simp only [evalPromotedOps, envGetList, List.map_cons, List.map_nil,
                            hEnvGet, hA, hB, SymVal.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt,
                            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                            Option.getD_some, ↓reduceDIte, BitVec.or_zero]
                        all_goals simpa [SymVal.eval] using hCont m hMatch
                      · rename_i x hA hB
                        cases hStep
                        simp only [evalPromotedOps, envGetList, List.map_cons, List.map_nil,
                          hEnvGet, hA, hB, SymVal.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt,
                          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                          Option.getD_some, ↓reduceDIte, BitVec.zero_or]
                        simpa [SymVal.eval] using hCont m hMatch
                      · rename_i x hA hB
                        cases hStep
                        simp only [evalPromotedOps, envGetList, List.map_cons, List.map_nil,
                          hEnvGet, hA, hB, SymVal.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt,
                          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                          Option.getD_some, ↓reduceDIte, BitVec.or_zero]
                        simpa [SymVal.eval] using hCont m hMatch
                      · exact hFallback hStep
      | _ => exact hFallback hStep
  | _ => exact hFallback hStep

private theorem bufFuncMReaches_of_stepKgOps
    {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {bases : Nat → BitVec 64} {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List SymVal} {sbufs sbufs' : List SymBuf}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop} {m : BufMem}
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepKgOps symMap allocaMap ops senv sbufs = some (senv', sbufs'))
    (hMatch : SymBufsMatch sbufs m)
    (hCont : ∀ m', SymBufsMatch sbufs' m' →
      BufFuncMReaches m' (evalPromotedOps symAddr ab tls rest (senv'.map (SymVal.eval bases)) regs k)
        Q arm64BufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (ops.map PromotedOp.orig ++ rest) (senv.map (SymVal.eval bases)) regs k)
      Q arm64BufRawSem := by
  induction ops generalizing senv sbufs m with
  | nil => cases hStep; exact hCont m hMatch
  | cons op tail ih =>
      simp only [stepKgOps] at hStep
      cases h1 : stepKgOp symMap allocaMap op senv sbufs with
      | none => rw [h1] at hStep; cases hStep
      | some p =>
          rcases p with ⟨senv1, sbufs1⟩
          rw [h1] at hStep
          have hRest : stepKgOps symMap allocaMap tail senv1 sbufs1 = some (senv', sbufs') := by
            cases op <;> simp only [strictHead_eq, strictSymBufs_eq] at hStep <;> exact hStep
          simp only [List.map_cons, List.cons_append]
          exact bufFuncMReaches_of_stepKgOp hBases hSym hAlloca h1 hMatch fun m1 hM1 =>
            ih (stepKgOp_preserves_bases h1 hBases) hRest hM1

private theorem bufReaches_br_of_stepKgOps
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {bases : Nat → BitVec 64} {Stop : StepOutcome → BufMem → Prop}
    {b nextBlk : BlockId} {blk : V4Block} {nextArgs : List VarId}
    {sargs senv' : List SymVal} {sbufs sbufs' : List SymBuf} {rs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[b]? = some blk) (hTerm : blk.term = .br nextBlk nextArgs)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepKgOps symMap allocaMap blk.ops sargs.reverse sbufs = some (senv', sbufs'))
    (hMatch : SymBufsMatch sbufs m)
    (hNext : ∀ m', SymBufsMatch sbufs' m' →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop nextBlk
        ((nextArgs.map (symEnvGet senv')).map (SymVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b
      (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem := by
  refine BufReaches.stepMid b _ rs m
    (fun out m' => out = .jump nextBlk ((nextArgs.map (symEnvGet senv')).map (SymVal.eval bases)) rs ∧
      SymBufsMatch sbufs' m')
    ?_ (fun _ _ _ ⟨hOut, _⟩ => by cases hOut) (fun nb nvs nrs m' ⟨hOut, hM'⟩ => by cases hOut; exact hNext m' hM')
  rw [evalPromotedBlockStep_of_eq fn Mem2RegPlan.empty symAddr ab tls b hBlk]
  have hProm : (promoteBlock Mem2RegPlan.empty b blk).ops = blk.ops.map PromotedOp.orig ++ [] := by
    rw [promoteBlock_ops_empty Mem2RegPlan.empty b blk rfl rfl, List.append_nil]
  rw [hProm, ← List.map_reverse]
  refine bufFuncMReaches_of_stepKgOps hBases hSym hAlloca hStep hMatch fun m' hM' => ?_
  have hArgs : envGetList (senv'.map (SymVal.eval bases)) nextArgs =
      (nextArgs.map (symEnvGet senv')).map (SymVal.eval bases) := by
    rw [List.map_map]; simp only [envGetList]
    apply List.map_congr_left; intro v _
    simp only [Function.comp, envGet, symEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases senv'[v]? <;> rfl
  simp only [evalPromotedOps, hTerm, evalPromotedTerm, hArgs]
  exact BufFuncMReaches.ret ⟨rfl, hM'⟩

private theorem bufReaches_condBr_of_stepKgOps
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {bases : Nat → BitVec 64} {Stop : StepOutcome → BufMem → Prop}
    {b tb eb : BlockId} {blk : V4Block} {condVar : VarId} {tArgs eArgs : List VarId} {cond : Bool}
    {sargs senv' : List SymVal} {sbufs sbufs' : List SymBuf} {rs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[b]? = some blk) (hTerm : blk.term = .condBr condVar tb tArgs eb eArgs)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepKgOps symMap allocaMap blk.ops sargs.reverse sbufs = some (senv', sbufs'))
    (hCond : (symEnvGet senv' condVar).eval bases = .bool cond)
    (hMatch : SymBufsMatch sbufs m)
    (hNext : ∀ m', SymBufsMatch sbufs' m' →
      if cond then
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop tb
          ((tArgs.map (symEnvGet senv')).map (SymVal.eval bases)) rs m' arm64BufRawSem
      else
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop eb
          ((eArgs.map (symEnvGet senv')).map (SymVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b
      (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem := by
  let tgt := if cond then tb else eb
  let tvs := if cond then (tArgs.map (symEnvGet senv')).map (SymVal.eval bases)
    else (eArgs.map (symEnvGet senv')).map (SymVal.eval bases)
  refine BufReaches.stepMid b _ rs m
    (fun out m' => out = .jump tgt tvs rs ∧ SymBufsMatch sbufs' m')
    ?_ (fun _ _ _ ⟨hOut, _⟩ => by cases hOut) (fun nb nvs nrs m' ⟨hOut, hM'⟩ => by
      cases hOut; have := hNext m' hM'; cases cond <;> exact this)
  rw [evalPromotedBlockStep_of_eq fn Mem2RegPlan.empty symAddr ab tls b hBlk]
  have hProm : (promoteBlock Mem2RegPlan.empty b blk).ops = blk.ops.map PromotedOp.orig ++ [] := by
    rw [promoteBlock_ops_empty Mem2RegPlan.empty b blk rfl rfl, List.append_nil]
  rw [hProm, ← List.map_reverse]
  refine bufFuncMReaches_of_stepKgOps hBases hSym hAlloca hStep hMatch fun m' hM' => ?_
  have hEvGet : envGet (senv'.map (SymVal.eval bases)) condVar = .bool cond := by
    rw [← hCond]; simp only [envGet, symEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases senv'[condVar]? <;> rfl
  have hArgs : ∀ vs : List VarId, envGetList (senv'.map (SymVal.eval bases)) vs =
      (vs.map (symEnvGet senv')).map (SymVal.eval bases) := by
    intro vs; rw [List.map_map]; simp only [envGetList]
    apply List.map_congr_left; intro v _
    simp only [Function.comp, envGet, symEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases senv'[v]? <;> rfl
  simp only [evalPromotedOps, hTerm, evalPromotedTerm, hEvGet, hArgs]
  cases cond <;> exact BufFuncMReaches.ret ⟨rfl, hM'⟩

private theorem bufReaches_runKgBrChain
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {bases : Nat → BitVec 64} {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} :
    ∀ (n : Nat) {b bEnd : BlockId} {sargs sargsEnd : List SymVal}
      {sbufs sbufsEnd : List SymBuf} {m : BufMem},
      (∀ i sb, sbufs[i]? = some sb → sb.base = bases i) →
      (∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s)) →
      (∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot)) →
      runKgBrChain fn symMap allocaMap n b sargs sbufs = some (bEnd, sargsEnd, sbufsEnd) →
      SymBufsMatch sbufs m →
      (∀ m', SymBufsMatch sbufsEnd m' →
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop bEnd
          (sargsEnd.map (SymVal.eval bases)) rs m' arm64BufRawSem) →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b
        (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem
  | 0, _, _, _, _, _, _, m, _, _, _, hRun, hMatch, hNext => by cases hRun; exact hNext m hMatch
  | n + 1, b, _, sargs, _, sbufs, _, m, hBases, hSym, hAlloca, hRun, hMatch, hNext => by
      simp only [runKgBrChain, Option.bind_eq_some_iff] at hRun
      rcases hRun with ⟨⟨b1, sargs1, sbufs1⟩, hStep, hRest⟩
      dsimp only [stepKgBlockBr] at hStep
      cases hBlk : fn.blocks[b]? with
      | none => rw [hBlk] at hStep; cases hStep
      | some blk =>
          rw [hBlk] at hStep; dsimp only at hStep
          cases hTerm : blk.term <;> rw [hTerm] at hStep <;> try cases hStep
          rename_i nextBlk nextArgs
          simp only [Option.map_eq_some_iff] at hStep
          rcases hStep with ⟨⟨senv', sbufs'⟩, hOps, hEq⟩; cases hEq
          exact bufReaches_br_of_stepKgOps hBlk hTerm hBases hSym hAlloca hOps hMatch fun m1 hM1 =>
            bufReaches_runKgBrChain n (stepKgOps_preserves_bases hOps hBases) hSym hAlloca hRest hM1 hNext

/-! ## 5. CBD2 Sampling (`b157..b163` → `b164`, Independent of `i : Fin 4`) -/

private theorem dup8x16_fff3_eq : dup8x16 0xfff3#16 = 0xfff3fff3fff3fff3fff3fff3fff3fff3#128 := by decide
private theorem dup8x16_ffc3_eq : dup8x16 0xffc3#16 = 0xffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3#128 := by decide
private theorem dup8x16_ff03_eq : dup8x16 0xff03#16 = 0xff03ff03ff03ff03ff03ff03ff03ff03#128 := by decide

private theorem simdDeinterleave4_16b_eq_reg (bs : List (BitVec 8)) (sIdx : Fin 4) :
    MlKemV5SimdBridgesWave4.simdDeinterleave4_16b sIdx
      (word128OfBytesLE bs 0) (word128OfBytesLE bs 16)
      (word128OfBytesLE bs 32) (word128OfBytesLE bs 48) =
    AsmCore.simdDeinterleaveReg true 0#2 4 sIdx.val
      (word128OfBytesLE bs 0) (word128OfBytesLE bs 16)
      (word128OfBytesLE bs 32) (word128OfBytesLE bs 48) := by
  refine AtomSep.Pure.eq_of_lane8_eq fun i hi => ?_
  rw [Ntt768SimdBase.pure_lane8_eq _ ⟨i, hi⟩, Ntt768SimdBase.pure_lane8_eq _ ⟨i, hi⟩]
  rw [MlKemV5SimdBridgesWave4.lane8_simdDeinterleave4_16b,
      Decaps768ReencNoiseBase.lane8_simdDeinterleaveReg_ld4 bs sIdx.val sIdx.isLt ⟨i, hi⟩]
  rw [← Ntt768SimdBase.pure_lane8_eq]
  split_ifs with h1 h2 h3
  · rw [AtomSep.Pure.lane8_word128OfBytesLE _ _ (by dsimp only at h1 ⊢; omega)]; congr 1; dsimp only at h1 ⊢; omega
  · rw [AtomSep.Pure.lane8_word128OfBytesLE _ _ (by dsimp only at h1 h2 ⊢; omega)]; congr 1; dsimp only at h1 h2 ⊢; omega
  · rw [AtomSep.Pure.lane8_word128OfBytesLE _ _ (by dsimp only at h1 h2 h3 ⊢; omega)]; congr 1; dsimp only at h1 h2 h3 ⊢; omega
  · rw [AtomSep.Pure.lane8_word128OfBytesLE _ _ (by dsimp only at h1 h2 h3 ⊢; omega)]; congr 1; dsimp only at h1 h2 h3 ⊢; omega

private def cbdSymMap : SymId → Option SymVal := fun _ => none

private def cbdAllocaMap : AllocaId → Option SymVal
  | 0 => some (.ptr 0 0)
  | _ => none

private def b157CbdArgs (x24 iv zetaPtr sHat16Ptr : BitVec 64) : List SymVal :=
  [ .val (.int .w64 20159#64),
    .val (.int .w64 iv),
    .val (.int .w64 8800#64),
    .val (.int .w64 zetaPtr),
    .ptr 0 2384,
    .val (.int .w64 64855#64),
    .val (.int .w64 x24),
    .val (.int .w64 1017#64),
    .val (.int .w64 732#64),
    .ptr 1 80,
    .val (.int .w64 sHat16Ptr),
    .val (.int .w64 37463#64),
    .val (.int .w64 24313#64),
    .val (.int .w64 55004#64),
    .val (.int .w64 39294#64),
    .val (.int .w64 63994#64),
    .val (.int .w64 18426#64),
    .val (.int .w64 411#64),
    .val (.int .w64 8859#64),
    .val (.int .w64 26675#64),
    .val (.int .w64 49373#64),
    .val (.int .w64 63965#64),
    .val (.int .w64 62209#64),
    .ptr 2 0,
    .val (.int .w64 63934#64),
    .val (.int .w64 21438#64),
    .val (.int .w64 608#64) ]

private def cbdBufsInit (ab0 prfPtr : BitVec 64) (workF prfF : Nat → BitVec 128) : List SymBuf :=
  [ { base := ab0, len := 2896, chunk16 := some workF, cache16 := kyberKgCbd2CstTable },
    { base := ab0 + 25424#64, len := 16 },
    { base := prfPtr, len := 128, chunk16 := some prfF } ]

private def cbdPartACode (c0 c1 c2 c3 : BitVec 128) :
    BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 :=
  let t1 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 0 c0 c1 c2 c3
  let t2 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 1 c0 c1 c2 c3
  let t3 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 2 c0 c1 c2 c3
  let t4 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 3 c0 c1 c2 c3
  let w4_7 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4 0xffffff07ffffff06ffffff05ffffff04#128
  let w0_3 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4 0xffffff03ffffff02ffffff01ffffff00#128
  let w12_15 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4 0xffffff0fffffff0effffff0dffffff0c#128
  let w8_11 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4 0xffffff0bffffff0affffff09ffffff08#128
  let m55 := 0x55555555555555555555555555555555#128
  let e0 := simdUshr4s w0_3 1 &&& m55
  let o0 := w0_3 &&& m55
  let e1 := simdUshr4s w4_7 1 &&& m55
  let o1 := w4_7 &&& m55
  let e2 := simdUshr4s w8_11 1 &&& m55
  let o2 := w8_11 &&& m55
  let e3 := simdUshr4s w12_15 1 &&& m55
  let o3 := w12_15 &&& m55
  let s0 := simdAdd4s e0 o0
  let s1 := simdAdd4s e1 o1
  let s2 := simdAdd4s e2 o2
  let s3 := simdAdd4s e3 o3
  (simdUzp1_8h s0 s1,
   simdUzp2_8h s0 s1,
   simdAddhn2_8h (simdAddhn4h e0 o0) e1 o1,
   simdUzp1_8h s2 s3,
   simdUzp2_8h s2 s3,
   simdAddhn2_8h (simdAddhn4h e2 o2) e3 o3)

private theorem cbdPartACode_eq_hwCbd2PartA (bs64 : List (BitVec 8)) :
    cbdPartACode (word128OfBytesLE bs64 0) (word128OfBytesLE bs64 16)
      (word128OfBytesLE bs64 32) (word128OfBytesLE bs64 48) = hwCbd2PartA bs64 := by
  dsimp only [cbdPartACode, hwCbd2PartA]
  rw [simdDeinterleave4_16b_eq_reg bs64 0, simdDeinterleave4_16b_eq_reg bs64 1,
      simdDeinterleave4_16b_eq_reg bs64 2, simdDeinterleave4_16b_eq_reg bs64 3,
      ro_eq_460, ro_eq_470, ro_eq_480, ro_eq_490]
  rfl

private def cbdRowCode (lo hi ah : BitVec 128) : Fin 8 → BitVec 128
  | ⟨0, _⟩ => simdSub8h (lo &&& 0x00030003000300030003000300030003#128)
      (simdUshr8h lo 2 &&& 0x00030003000300030003000300030003#128)
  | ⟨1, _⟩ => simdSub8h (simdUshr8h lo 4 &&& 0x00030003000300030003000300030003#128)
      (simdUshr8h lo 6 &&& 0x00030003000300030003000300030003#128)
  | ⟨2, _⟩ => simdSub8h (simdUshr8h lo 8 &&& dup8x16 0xff03#16)
      (simdUshr8h lo 10 &&& dup8x16 0xffc3#16)
  | ⟨3, _⟩ => simdSub8h (simdUshr8h lo 12 &&& dup8x16 0xfff3#16) (simdUshr8h lo 14)
  | ⟨4, _⟩ => simdSub8h (ah &&& 0x00030003000300030003000300030003#128)
      (simdUshr8h hi 2 &&& 0x00030003000300030003000300030003#128)
  | ⟨5, _⟩ => simdSub8h (simdUshr8h hi 4 &&& 0x00030003000300030003000300030003#128)
      (simdUshr8h hi 6 &&& 0x00030003000300030003000300030003#128)
  | ⟨6, _⟩ => simdSub8h (simdUshr8h hi 8 &&& dup8x16 0xff03#16)
      (simdUshr8h hi 10 &&& dup8x16 0xffc3#16)
  | ⟨7, _⟩ => simdSub8h (simdUshr8h hi 12 &&& dup8x16 0xfff3#16) (simdUshr8h hi 14)

private theorem cbdRowCode_eq (lo hi ah : BitVec 128) (r : Fin 8) :
    cbdRowCode lo hi ah r = hwCbd2Row lo hi ah r := by
  fin_cases r <;> simp only [cbdRowCode, hwCbd2Row, dup8x16_ff03_eq, dup8x16_ffc3_eq, dup8x16_fff3_eq]

private def cbdTransposeCode (r0 r1 r2 r3 r4 r5 r6 r7 : BitVec 128) : Fin 8 → BitVec 128
  | ⟨0, _⟩ =>
      simdIns64 (simdIns32 (simdZip1_8h r0 r1) 1
        (lane32 (simdTbl2_16b r2 r3 0xfffefffefffefffe11100100fffefffe#128) 1)) 1
        (lane64 (simdIns32 (simdTbl2_16b r4 r5 0xfffefffe11100100fffefffefffefffe#128) 3
          (lane32 (simdTbl2_16b r6 r7 0x11100100fffefffefffefffefffefffe#128) 3)) 1)
  | ⟨1, _⟩ =>
      simdIns64 (simdIns32 (simdTrn2_8h r0 r1) 1 (lane32 (simdZip1_8h r2 r3) 1)) 1
        (lane64 (simdIns32 (simdTbl2_16b r4 r5 0xfffefffe13120302fffefffefffefffe#128) 3
          (lane32 (simdTbl2_16b r6 r7 0x13120302fffefffefffefffefffefffe#128) 3)) 1)
  | ⟨2, _⟩ =>
      simdIns64 (simdIns32 (simdTbl2_16b r0 r1 0xfffefffefffefffefffefffe15140504#128) 1
        (lane32 (simdTrn1_8h r2 r3) 1)) 1
        (lane64 (simdIns32 (simdZip1_8h r4 r5) 3
          (lane32 (simdTbl2_16b r6 r7 0x15140504fffefffefffefffefffefffe#128) 3)) 1)
  | ⟨3, _⟩ =>
      simdIns64 (simdIns32 (simdTbl2_16b r0 r1 0xfffefffefffefffefffefffe17160706#128) 1
        (lane32 (simdTrn2_8h r2 r3) 1)) 1
        (lane64 (simdIns32 (simdTbl2_16b r4 r5 0xfffefffe17160706fffefffefffefffe#128) 3
          (lane32 (simdZip1_8h r6 r7) 3)) 1)
  | ⟨4, _⟩ =>
      simdIns64 (simdIns32 (simdZip2_8h r0 r1) 1
        (lane32 (simdTbl2_16b r2 r3 0xfffefffefffefffe19180908fffefffe#128) 1)) 1
        (lane64 (simdIns32 (simdTrn1_8h r4 r5) 3
          (lane32 (simdTbl2_16b r6 r7 0x19180908fffefffefffefffefffefffe#128) 3)) 1)
  | ⟨5, _⟩ =>
      simdIns64 (simdIns32 (simdTbl2_16b r0 r1 0xfffefffefffefffefffefffe1b1a0b0a#128) 1
        (lane32 (simdZip2_8h r2 r3) 1)) 1
        (lane64 (simdIns32 (simdTrn2_8h r4 r5) 3
          (lane32 (simdTbl2_16b r6 r7 0x1b1a0b0afffefffefffefffefffefffe#128) 3)) 1)
  | ⟨6, _⟩ =>
      simdIns64 (simdIns32 (simdTbl2_16b r0 r1 0xfffefffefffefffefffefffe1d1c0d0c#128) 1
        (lane32 (simdTbl2_16b r2 r3 0xfffefffefffefffe1d1c0d0cfffefffe#128) 1)) 1
        (lane64 (simdIns32 (simdZip2_8h r4 r5) 3 (lane32 (simdTrn1_8h r6 r7) 3)) 1)
  | ⟨7, _⟩ =>
      simdIns64 (simdIns32 (simdTbl2_16b r0 r1 0xfffefffefffefffefffefffe1f1e0f0e#128) 1
        (lane32 (simdTbl2_16b r2 r3 0xfffefffefffefffe1f1e0f0efffefffe#128) 1)) 1
        (lane64 (simdIns32 (simdTbl2_16b r4 r5 0xfffefffe1f1e0f0efffefffefffefffe#128) 3
          (lane32 (simdZip2_8h r6 r7) 3)) 1)

private theorem cbdTransposeCode_eq (r0 r1 r2 r3 r4 r5 r6 r7 : BitVec 128) (k : Fin 8) :
    cbdTransposeCode r0 r1 r2 r3 r4 r5 r6 r7 k = hwTranspose8x8 r0 r1 r2 r3 r4 r5 r6 r7 k := by
  fin_cases k <;>
    simp only [cbdTransposeCode, hwTranspose8x8,
      ro_eq_4a0, ro_eq_4b0, ro_eq_4c0, ro_eq_4d0, ro_eq_4e0, ro_eq_4f0, ro_eq_500, ro_eq_510,
      ro_eq_520, ro_eq_530, ro_eq_540, ro_eq_550, ro_eq_560, ro_eq_570, ro_eq_580, ro_eq_590,
      ro_eq_5a0, ro_eq_5b0]

private def cbdPartBCode (lo0 hi0 ah0 lo1 hi1 ah1 : BitVec 128) (m : Fin 16) : BitVec 128 :=
  if h : m.val < 8 then
    cbdTransposeCode
      (cbdRowCode lo0 hi0 ah0 0) (cbdRowCode lo0 hi0 ah0 1)
      (cbdRowCode lo0 hi0 ah0 2) (cbdRowCode lo0 hi0 ah0 3)
      (cbdRowCode lo0 hi0 ah0 4) (cbdRowCode lo0 hi0 ah0 5)
      (cbdRowCode lo0 hi0 ah0 6) (cbdRowCode lo0 hi0 ah0 7) ⟨m.val, h⟩
  else
    cbdTransposeCode
      (cbdRowCode lo1 hi1 ah1 0) (cbdRowCode lo1 hi1 ah1 1)
      (cbdRowCode lo1 hi1 ah1 2) (cbdRowCode lo1 hi1 ah1 3)
      (cbdRowCode lo1 hi1 ah1 4) (cbdRowCode lo1 hi1 ah1 5)
      (cbdRowCode lo1 hi1 ah1 6) (cbdRowCode lo1 hi1 ah1 7) ⟨m.val - 8, by omega⟩

private theorem cbdPartBCode_eq_hwCbd2PartB (lo0 hi0 ah0 lo1 hi1 ah1 : BitVec 128) (m : Fin 16) :
    cbdPartBCode lo0 hi0 ah0 lo1 hi1 ah1 m = hwCbd2PartB lo0 hi0 ah0 lo1 hi1 ah1 m := by
  dsimp only [cbdPartBCode, hwCbd2PartB]
  split_ifs with h
  · rw [cbdTransposeCode_eq]; simp only [cbdRowCode_eq]
  · rw [cbdTransposeCode_eq]; simp only [cbdRowCode_eq]

private def b158CbdArgs (x24 iv zetaPtr sHat16Ptr : BitVec 64) (halfOff prfOff : Nat) : List SymVal :=
  [ .val (.int .w64 20159#64), .val (.int .w64 iv), .val (.int .w64 (iv + 1#64)),
    .val (.int .w64 8800#64), .val (.int .w64 zetaPtr), .ptr 0 2384,
    .val (.int .w64 64855#64), .val (.int .w64 x24), .val (.int .w64 1017#64),
    .val (.int .w64 732#64), .ptr 1 80, .val (.int .w64 sHat16Ptr),
    .val (.int .w64 37463#64), .val (.int .w64 24313#64), .val (.int .w64 55004#64),
    .val (.int .w64 39294#64), .ptr 2 prfOff, .val (.int .w64 63994#64),
    .val (.int .w64 18426#64), .val (.int .w64 411#64), .val (.int .w64 8859#64),
    .val (.int .w64 26675#64), .val (.int .w64 49373#64), .val (.int .w64 63965#64),
    .val (.int .w64 62209#64), .val (.int .w64 (BitVec.ofNat 64 halfOff)),
    .ptr 2 0, .val (.int .w64 63934#64), .val (.int .w64 21438#64), .val (.int .w64 608#64) ]

private def b164CbdArgs (x24 iv zetaPtr sHat16Ptr : BitVec 64) : List SymVal :=
  [ .val (.int .w64 20159#64), .val (.int .w64 iv), .val (.int .w64 (iv + 1#64)),
    .val (.int .w64 8800#64), .val (.int .w64 zetaPtr), .ptr 0 2384,
    .val (.int .w64 64855#64), .val (.int .w64 x24), .val (.int .w64 1017#64),
    .val (.int .w64 732#64), .ptr 1 80, .val (.int .w64 sHat16Ptr),
    .val (.int .w64 37463#64), .val (.int .w64 24313#64), .val (.int .w64 55004#64),
    .val (.int .w64 39294#64), .val (.int .w64 63994#64), .val (.int .w64 18426#64),
    .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
    .val (.int .w64 49373#64), .val (.int .w64 63965#64), .val (.int .w64 62209#64),
    .ptr 2 0, .val (.int .w64 63934#64), .val (.int .w64 21438#64), .val (.int .w64 608#64) ]

private def b164ArgsVal (ab0 zetaPtr x24 iv sHat16Ptr prfPtr : BitVec 64) : List Val :=
  [ .int .w64 20159#64, .int .w64 iv, .int .w64 (iv + 1#64), .int .w64 8800#64,
    .int .w64 zetaPtr, .int .w64 (ab0 + 2384#64), .int .w64 64855#64, .int .w64 x24,
    .int .w64 1017#64, .int .w64 732#64, .int .w64 (ab0 + 25504#64), .int .w64 sHat16Ptr,
    .int .w64 37463#64, .int .w64 24313#64, .int .w64 55004#64, .int .w64 39294#64,
    .int .w64 63994#64, .int .w64 18426#64, .int .w64 411#64, .int .w64 8859#64,
    .int .w64 26675#64, .int .w64 49373#64, .int .w64 63965#64, .int .w64 62209#64,
    .int .w64 prfPtr, .int .w64 63934#64, .int .w64 21438#64, .int .w64 608#64 ]

private def b159aEnv (x24 iv zetaPtr sHat16Ptr : BitVec 64) (halfOff prfOff : Nat)
    (lo0 hi0 ah0 lo1 hi1 ah1 : BitVec 128) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 : SymVal) :
    List SymVal :=
  let a159 : List SymVal :=
    [ .val (.int .w64 20159#64), .val (.int .w64 iv), .val (.int .w64 (iv + 1#64)),
      .ptr 0 1952, .val (.int .w64 zetaPtr), .ptr 0 2384,
      .val (.int .w64 64855#64), .val (.int .w64 x24), .val (.int .w64 1017#64),
      .val (.int .w64 732#64), .ptr 1 80, .val (.int .w64 sHat16Ptr),
      .val (.int .w64 37463#64), .val (.int .w64 24313#64), .val (.int .w64 55004#64),
      .val (.int .w64 39294#64),
      d0, d1, d2, d3, d4, d5, d6, d7, d8,
      .ptr 2 (prfOff + 64), .val (.int .w64 63994#64), .val (.int .w64 18426#64),
      .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
      .val (.int .w64 49373#64), .val (.int .w64 63965#64), .val (.int .w64 62209#64),
      .val (.int .w64 (BitVec.ofNat 64 halfOff)), .ptr 2 0, .ptr 0 1952,
      .val (.int .w64 63934#64), .val (.int .w64 21438#64), .val (.int .w64 608#64) ]
  [ .val (.v128 ah1), .val (.v128 hi1), .val (.v128 lo1),
    .val (.v128 ah0), .val (.v128 hi0), .val (.v128 lo0),
    d9, d10, d11 ] ++ a159.reverse

private def cbdZeroCache : List (Nat × BitVec 128) :=
  (List.range 32).map fun k => (2384 + 16 * k, 0#128)

private theorem step_b157_ok (ab0 prfPtr x24 iv zetaPtr sHat16Ptr : BitVec 64)
    (workF prfF : Nat → BitVec 128) :
    stepKgBlockBr mlkemV5KyberKg_l1 cbdSymMap cbdAllocaMap 157
      (b157CbdArgs x24 iv zetaPtr sHat16Ptr) (cbdBufsInit ab0 prfPtr workF prfF) =
    some (158, b158CbdArgs x24 iv zetaPtr sHat16Ptr 0 0,
      [ { base := ab0, len := 2896, chunk16 := some workF,
          cache16 := cbdZeroCache ++ kyberKgCbd2CstTable },
        { base := ab0 + 25424#64, len := 16 },
        { base := prfPtr, len := 128, chunk16 := some prfF } ]) := rfl

private theorem step_cbd_partA_ok (ab0 prfPtr x24 iv zetaPtr sHat16Ptr : BitVec 64)
    (workF prfF : Nat → BitVec 128) (half : Fin 2) :
    let halfOff := if half.val = 0 then 0 else 256
    let prfOff := if half.val = 0 then 0 else 64
    let pBase := if half.val = 0 then 0 else 4
    let (lo0, hi0, ah0, lo1, hi1, ah1) :=
      cbdPartACode (prfF pBase) (prfF (pBase + 1)) (prfF (pBase + 2)) (prfF (pBase + 3))
    match mlkemV5KyberKg_l1.blocks[159]? with
    | some blk159 =>
        ∃ sargs159 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11,
          stepKgBlockBr mlkemV5KyberKg_l1 cbdSymMap cbdAllocaMap 158
            (b158CbdArgs x24 iv zetaPtr sHat16Ptr halfOff prfOff)
            [ { base := ab0, len := 2896, chunk16 := some workF, cache16 := kyberKgCbd2CstTable },
              { base := ab0 + 25424#64, len := 16 },
              { base := prfPtr, len := 128, chunk16 := some prfF } ] =
            some (159, sargs159,
              [ { base := ab0, len := 2896, chunk16 := some workF, cache16 := kyberKgCbd2CstTable },
                { base := ab0 + 25424#64, len := 16, cache8 := [(8, 8800#64)] },
                { base := prfPtr, len := 128, chunk16 := some prfF } ]) ∧
          stepKgOps cbdSymMap cbdAllocaMap (blk159.ops.take 9) sargs159.reverse
            [ { base := ab0, len := 2896, chunk16 := some workF, cache16 := kyberKgCbd2CstTable },
              { base := ab0 + 25424#64, len := 16, cache8 := [(8, 8800#64)] },
              { base := prfPtr, len := 128, chunk16 := some prfF } ] =
            some (b159aEnv x24 iv zetaPtr sHat16Ptr halfOff prfOff lo0 hi0 ah0 lo1 hi1 ah1
              d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11,
              [ { base := ab0, len := 2896, chunk16 := some workF, cache16 := kyberKgCbd2CstTable },
                { base := ab0 + 25424#64, len := 16, cache8 := [(8, 8800#64)] },
                { base := prfPtr, len := 128, chunk16 := some prfF } ])
    | none => False := by
  fin_cases half <;> exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩

private def cbdRunPartB (senv159a : List SymVal) (sbufs : List SymBuf) :
    Option (Bool × List SymVal × List SymVal × List SymBuf) := do
  let blk159 ← mlkemV5KyberKg_l1.blocks[159]?
  let (senv159b, sbufs0) ← stepKgOps cbdSymMap cbdAllocaMap (blk159.ops.drop 9) senv159a sbufs
  let sargs160 ← match blk159.term with
    | .br tgt vs => if tgt == 160 then some (vs.map (symEnvGet senv159b)) else none
    | _ => none
  let (b, sargs163, sbufs1) ← runKgBrChain mlkemV5KyberKg_l1 cbdSymMap cbdAllocaMap 3 160 sargs160 sbufs0
  if b != 163 then none else
  let blk163 ← mlkemV5KyberKg_l1.blocks[163]?
  let (senv163, sbufs2) ← stepKgOps cbdSymMap cbdAllocaMap blk163.ops sargs163.reverse sbufs1
  match blk163.term with
  | .condBr cv tb tArgs eb eArgs =>
      if tb == 158 && eb == 164 then
        match symEnvGet senv163 cv with
        | .val (.bool c) => some (c, tArgs.map (symEnvGet senv163), eArgs.map (symEnvGet senv163), sbufs2)
        | _ => none
      else none
  | _ => none

private theorem step_cbd_partB_ok (ab0 prfPtr x24 iv zetaPtr sHat16Ptr : BitVec 64)
    (workF prfF : Nat → BitVec 128)
    (lo0 hi0 ah0 lo1 hi1 ah1 : BitVec 128)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 : SymVal)
    (half : Fin 2) :
    let halfOff := if half.val = 0 then 0 else 256
    let prfOff := if half.val = 0 then 0 else 64
    let env := b159aEnv x24 iv zetaPtr sHat16Ptr halfOff prfOff lo0 hi0 ah0 lo1 hi1 ah1
      d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11
    ∃ tArgs eArgs cache0' cache8_1',
      cbdRunPartB env
        [ { base := ab0, len := 2896, chunk16 := some workF, cache16 := kyberKgCbd2CstTable },
          { base := ab0 + 25424#64, len := 16, cache8 := [(8, 8800#64)] },
          { base := prfPtr, len := 128, chunk16 := some prfF } ] =
      some (half.val == 0, tArgs, eArgs,
        [ { base := ab0, len := 2896, chunk16 := some workF, cache16 := cache0' },
          { base := ab0 + 25424#64, len := 16, cache8 := cache8_1' },
          { base := prfPtr, len := 128, chunk16 := some prfF } ]) ∧
      (if half.val = 0 then tArgs = b158CbdArgs x24 iv zetaPtr sHat16Ptr 256 64
       else eArgs = b164CbdArgs x24 iv zetaPtr sHat16Ptr) ∧
      (List.ofFn (fun m : Fin 16 => lookupNat cache0' (2384 + halfOff + 16 * m.val)) =
       List.ofFn (fun m : Fin 16 => some (cbdPartBCode lo0 hi0 ah0 lo1 hi1 ah1 m))) ∧
      (kyberKgCbd2CstTable.all (fun p => lookupNat cache0' p.1 == some p.2) = true) ∧
      ((cache0'.map Prod.fst).all (fun off =>
        (1632 ≤ off && off < 2384) || (2384 + halfOff ≤ off && off < 2384 + halfOff + 256)) = true) := by
  fin_cases half <;> exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩

private theorem symBuf_workCbd_matches (base : BitVec 64) (bs : List (BitVec 8))
    (hLen : bs.length = 2896) (hCst : kyberKgCbd2CstSlotsInStack bs) :
    SymBuf.Matches
      { base := base, len := 2896, dq := .full,
        chunk16 := some (fun k => word128OfBytesLE bs (16 * k)),
        cache16 := kyberKgCbd2CstTable } (.init base .full bs) := by
  refine ⟨bs, rfl, hLen, show 2896 ≤ 2 ^ 64 by decide, fun _ h => (by cases h), ?_,
    fun _ _ h => (by cases h), fun f k hF _ hLt => ?_⟩
  · intro off v hL
    have hMem : (off, v) ∈ kyberKgCbd2CstTable := by
      have : ∀ (l : List (Nat × BitVec 128)), lookupNat l off = some v → (off, v) ∈ l := by
        intro l; induction l with
        | nil => intro h; cases h
        | cons p t ih =>
            intro h; simp only [lookupNat] at h
            split_ifs at h with heq
            · cases h; have := Nat.eq_of_beq_eq_true heq; subst this; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih h)
      exact this _ hL
    have hAlign : off % 16 = 0 ∧ off + 16 ≤ 2896 := by
      simp only [kyberKgCbd2CstTable, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with h | h | h | h | h | h | h | h | h | h | h | h |
        h | h | h | h | h | h | h | h | h | h | h | h <;>
        (cases h; decide)
    refine ⟨hAlign.1, hAlign.2, ?_⟩
    rw [← leBytes128_eq_encodeLE]
    exact hCst (off, v) hMem
  · cases hF
    dsimp only at hLt
    rw [← leBytes128_eq_encodeLE]
    exact (AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 16 * k) (by omega)).symm

private theorem cbdRunPartB_elim {senv159a : List SymVal} {sbufs : List SymBuf}
    {c : Bool} {tArgs eArgs : List SymVal} {sbufsEnd : List SymBuf}
    {blk159 : V4Block} (hB159 : mlkemV5KyberKg_l1.blocks[159]? = some blk159)
    (hRun : cbdRunPartB senv159a sbufs = some (c, tArgs, eArgs, sbufsEnd)) :
    ∃ senv159b sbufs0 vs159 sargs163 sbufs1 blk163 senv163 cv163 tvs163 evs163,
      stepKgOps cbdSymMap cbdAllocaMap (blk159.ops.drop 9) senv159a sbufs = some (senv159b, sbufs0) ∧
      blk159.term = .br 160 vs159 ∧
      runKgBrChain mlkemV5KyberKg_l1 cbdSymMap cbdAllocaMap 3 160 (vs159.map (symEnvGet senv159b)) sbufs0 =
        some (163, sargs163, sbufs1) ∧
      mlkemV5KyberKg_l1.blocks[163]? = some blk163 ∧
      stepKgOps cbdSymMap cbdAllocaMap blk163.ops sargs163.reverse sbufs1 = some (senv163, sbufsEnd) ∧
      blk163.term = .condBr cv163 158 tvs163 164 evs163 ∧
      symEnvGet senv163 cv163 = .val (.bool c) ∧
      tArgs = tvs163.map (symEnvGet senv163) ∧
      eArgs = evs163.map (symEnvGet senv163) := by
  unfold cbdRunPartB at hRun
  rw [hB159] at hRun
  dsimp only [Bind.bind, Option.bind] at hRun
  cases hOps159b : stepKgOps cbdSymMap cbdAllocaMap (blk159.ops.drop 9) senv159a sbufs with
  | none => rw [hOps159b] at hRun; cases hRun
  | some p0 =>
      rcases p0 with ⟨senv159b, sbufs0⟩
      rw [hOps159b] at hRun; dsimp only at hRun
      cases hT159 : blk159.term <;> rw [hT159] at hRun <;> dsimp only at hRun <;> try cases hRun
      rename_i tgt159 vs159
      cases hEq160 : (tgt159 == 160)
      · simp only [hEq160, Bool.false_eq_true, ↓reduceIte] at hRun; cases hRun
      · simp only [hEq160, ↓reduceIte] at hRun
        have hTgt : tgt159 = 160 := by simpa using hEq160
        subst hTgt
        cases hCh : runKgBrChain mlkemV5KyberKg_l1 cbdSymMap cbdAllocaMap 3 160 (vs159.map (symEnvGet senv159b)) sbufs0 with
        | none => rw [hCh] at hRun; cases hRun
        | some p1 =>
            rcases p1 with ⟨b163', sargs163, sbufs1⟩
            rw [hCh] at hRun; dsimp only at hRun
            cases hNe : (b163' != 163)
            · simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hRun
              have hb163 : b163' = 163 := by simp at hNe; exact hNe
              subst hb163
              cases hB163 : mlkemV5KyberKg_l1.blocks[163]? with
              | none => rw [hB163] at hRun; cases hRun
              | some blk163 =>
                  rw [hB163] at hRun; dsimp only at hRun
                  cases hOps163 : stepKgOps cbdSymMap cbdAllocaMap blk163.ops sargs163.reverse sbufs1 with
                  | none => rw [hOps163] at hRun; cases hRun
                  | some p2 =>
                      rcases p2 with ⟨senv163, sbufs2⟩
                      rw [hOps163] at hRun; dsimp only at hRun
                      cases hT163 : blk163.term <;> rw [hT163] at hRun <;> dsimp only at hRun <;> try cases hRun
                      rename_i cv163 tb163 tvs163 eb163 evs163
                      cases hEqT : (tb163 == 158 && eb163 == 164)
                      · simp only [hEqT, Bool.false_eq_true, ↓reduceIte] at hRun; cases hRun
                      · simp only [hEqT, ↓reduceIte] at hRun
                        have hTbEb : tb163 = 158 ∧ eb163 = 164 := by simpa using hEqT
                        rcases hTbEb with ⟨rfl, rfl⟩
                        cases hCv : symEnvGet senv163 cv163 <;> rw [hCv] at hRun <;> (try dsimp only at hRun) <;> try cases hRun
                        rename_i cvVal
                        cases cvVal <;> dsimp only at hRun <;> cases hRun
                        exact ⟨senv159b, sbufs0, vs159, sargs163, sbufs1, blk163, senv163, cv163,
                          tvs163, evs163, rfl, rfl, hCh, rfl, hOps163, hT163, hCv, rfl, rfl⟩
            · simp only [hNe, ↓reduceIte] at hRun; cases hRun

private theorem cbd_one_half_ok
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    {x24 iv zetaPtr sHat16Ptr prfPtr : BitVec 64} {rs : RegEnv}
    {workBytes spillBytes prfBytes : List (BitVec 8)} (half : Fin 2)
    (hWorkLen : workBytes.length = 2896) (hSpillLen : spillBytes.length = 16)
    (hPrfLen : prfBytes.length = 128)
    (hCst : kyberKgCbd2CstSlotsInStack workBytes)
    (hNext : ∀ (workBytes' spillBytes' : List (BitVec 8)) (_hWL' : workBytes'.length = 2896),
      spillBytes'.length = 16 →
      kyberKgCbd2CstSlotsInStack workBytes' →
      (∀ m : Fin 16,
        (workBytes'.drop (2384 + (if half.val = 0 then 0 else 256) + 16 * m.val)).take 16 =
          leBytes128 (hwCbd2OutVec (if half.val = 0 then prfBytes.take 64 else prfBytes.drop 64) m)) →
      (∀ idx (hIdx : idx < 2896),
        (idx < 1632 ∨
          (if half.val = 0 then 2640 ≤ idx else (2384 ≤ idx ∧ idx < 2640))) →
        workBytes'[idx]'(by omega) = workBytes[idx]'(by omega)) →
      if half.val = 0 then
        BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 158
          ((b158CbdArgs x24 iv zetaPtr sHat16Ptr 256 64).map
            (SymVal.eval (symBases (cbdBufsInit (ab 0) prfPtr
              (fun k => word128OfBytesLE workBytes (16 * k))
              (fun k => word128OfBytesLE prfBytes (16 * k))))))
          rs [.init (ab 0) .full workBytes', .init (ab 0 + 25424#64) .full spillBytes',
              .init prfPtr .full prfBytes] arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 164
          (b164ArgsVal (ab 0) zetaPtr x24 iv sHat16Ptr prfPtr)
          rs [.init (ab 0) .full workBytes', .init (ab 0 + 25424#64) .full spillBytes',
              .init prfPtr .full prfBytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 158
      ((b158CbdArgs x24 iv zetaPtr sHat16Ptr
          (if half.val = 0 then 0 else 256) (if half.val = 0 then 0 else 64)).map
        (SymVal.eval (symBases (cbdBufsInit (ab 0) prfPtr
          (fun k => word128OfBytesLE workBytes (16 * k))
          (fun k => word128OfBytesLE prfBytes (16 * k))))))
      rs [.init (ab 0) .full workBytes, .init (ab 0 + 25424#64) .full spillBytes,
          .init prfPtr .full prfBytes] arm64BufRawSem := by
  let workF : Nat → BitVec 128 := fun k => word128OfBytesLE workBytes (16 * k)
  let prfF : Nat → BitVec 128 := fun k => word128OfBytesLE prfBytes (16 * k)
  let sbufs0 := cbdBufsInit (ab 0) prfPtr workF prfF
  let bases := symBases sbufs0
  have hSym : ∀ s sv, cbdSymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := by
    intro s sv h; cases h
  have hAlloca : ∀ slot sv, cbdAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h
    cases slot with
    | zero => cases h; simp [SymVal.eval, bases, symBases, sbufs0, cbdBufsInit]
    | succ _ => cases h
  have hMatch0 : SymBufsMatch sbufs0
      [.init (ab 0) .full workBytes, .init (ab 0 + 25424#64) .full spillBytes,
       .init prfPtr .full prfBytes] :=
    symBufsMatch_cons (symBuf_workCbd_matches (ab 0) workBytes hWorkLen hCst)
      (symBufsMatch_cons (symBuf_raw_matches_init (ab 0 + 25424#64) .full 16 spillBytes hSpillLen (by decide))
        (symBufsMatch_cons (symBuf_chunk16_matches_init prfPtr .full 8 prfBytes hPrfLen (by decide))
          symBufsMatch_nil))
  have hA := step_cbd_partA_ok (ab 0) prfPtr x24 iv zetaPtr sHat16Ptr workF prfF half
  cases hB159 : mlkemV5KyberKg_l1.blocks[159]? with
  | none => rw [hB159] at hA; exact False.elim hA
  | some blk159 =>
      rw [hB159] at hA
      rcases hA with ⟨sargs159, d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, hStep158, hStep159a⟩
      have hBases0 : ∀ i sb, sbufs0[i]? = some sb → sb.base = bases i := symBases_agree sbufs0
      -- Step b158 -> b159
      dsimp only [stepKgBlockBr] at hStep158
      cases hB158 : mlkemV5KyberKg_l1.blocks[158]? with
      | none => rw [hB158] at hStep158; cases hStep158
      | some blk158 =>
          rw [hB158] at hStep158; dsimp only at hStep158
          cases hT158 : blk158.term <;> rw [hT158] at hStep158 <;> try cases hStep158
          rename_i nb158 nvs158
          simp only [Option.map_eq_some_iff] at hStep158
          rcases hStep158 with ⟨⟨senv158, sbufs158⟩, hOps158, hEq158⟩
          cases hEq158
          refine bufReaches_br_of_stepKgOps hB158 hT158 hBases0 hSym hAlloca hOps158 hMatch0 fun m1 hM1 => ?_
          have hBases1 : ∀ i sb,
              ([ { base := ab 0, len := 2896, chunk16 := some workF, cache16 := kyberKgCbd2CstTable },
                 { base := ab 0 + 25424#64, len := 16, cache8 := [(8, 8800#64)] },
                 { base := prfPtr, len := 128, chunk16 := some prfF } ] : List SymBuf)[i]? = some sb →
              sb.base = bases i :=
            stepKgOps_preserves_bases hOps158 hBases0
          -- Step b159 (split into take 9 ++ drop 9) + b160..b163 via step_cbd_partB_ok
          let pBase := if half.val = 0 then 0 else 4
          let tup := cbdPartACode (prfF pBase) (prfF (pBase + 1)) (prfF (pBase + 2)) (prfF (pBase + 3))
          have hB := step_cbd_partB_ok (ab 0) prfPtr x24 iv zetaPtr sHat16Ptr workF prfF
            tup.1 tup.2.1 tup.2.2.1 tup.2.2.2.1 tup.2.2.2.2.1 tup.2.2.2.2.2
            d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 half
          rcases hB with ⟨tArgs, eArgs, cache0', cache8_1', hRunB, hNextArgs, hOut16, hCstB, hKeysB⟩
          rcases cbdRunPartB_elim hB159 hRunB with
            ⟨senv159b, sbufs159b, vs159, sargs163, sbufs163a, blk163, senv163, cv163, tvs163, evs163,
             hOps159b, hT159, hChain160, hB163, hOps163, hT163, hCv, hTEq, hEEq⟩
          subst hTEq; subst hEEq
          -- Execute b159 (take 9 ++ drop 9)
          refine BufReaches.stepMid 159 _ rs m1
            (fun out m' => out = .jump 160 ((vs159.map (symEnvGet senv159b)).map (SymVal.eval bases)) rs ∧
              SymBufsMatch sbufs159b m')
            ?_ (fun _ _ _ ⟨hOut, _⟩ => by cases hOut) (fun nb nvs nrs m2 ⟨hOut, hM2⟩ => ?_)
          · rw [evalPromotedBlockStep_of_eq mlkemV5KyberKg_l1 Mem2RegPlan.empty symAddr ab tls 159 hB159]
            have hProm : (promoteBlock Mem2RegPlan.empty 159 blk159).ops =
                (blk159.ops.take 9).map PromotedOp.orig ++ ((blk159.ops.drop 9).map PromotedOp.orig ++ []) := by
              rw [promoteBlock_ops_empty Mem2RegPlan.empty 159 blk159 rfl rfl, List.append_nil,
                  ← List.map_append, List.take_append_drop]
            rw [hProm, ← List.map_reverse]
            refine bufFuncMReaches_of_stepKgOps hBases1 hSym hAlloca hStep159a hM1 fun m1a hM1a => ?_
            refine bufFuncMReaches_of_stepKgOps hBases1 hSym hAlloca hOps159b hM1a fun m1b hM1b => ?_
            have hArgs160 : envGetList (senv159b.map (SymVal.eval bases)) vs159 =
                (vs159.map (symEnvGet senv159b)).map (SymVal.eval bases) := by
              rw [List.map_map]; simp only [envGetList]
              apply List.map_congr_left; intro v _
              simp only [Function.comp, envGet, symEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]
              cases senv159b[v]? <;> rfl
            dsimp only [evalPromotedOps, promoteBlock]
            rw [hT159]
            simp only [evalPromotedTerm]
            exact BufFuncMReaches.ret ⟨by rw [← hArgs160], hM1b⟩
          · cases hOut
            have hBases2 := stepKgOps_preserves_bases hOps159b hBases1
            refine bufReaches_runKgBrChain 3 hBases2 hSym hAlloca hChain160 hM2 fun m3 hM3 => ?_
            have hBases3 : ∀ i sb, sbufs163a[i]? = some sb → sb.base = bases i := by
              clear hM3
              dsimp only [runKgBrChain] at hChain160
              simp only [Option.bind_eq_some_iff] at hChain160
              rcases hChain160 with ⟨⟨_, _, s1⟩, hS1, ⟨_, _, s2⟩, hS2, ⟨_, _, s3⟩, hS3, hEq3⟩
              cases hEq3
              have hPres : ∀ {b' sargs' sbA b'' sargs'' sbB},
                  stepKgBlockBr mlkemV5KyberKg_l1 cbdSymMap cbdAllocaMap b' sargs' sbA = some (b'', sargs'', sbB) →
                  (∀ i sb, sbA[i]? = some sb → sb.base = bases i) →
                  (∀ i sb, sbB[i]? = some sb → sb.base = bases i) := by
                intro b' sargs' sbA b'' sargs'' sbB hSt hBa
                dsimp only [stepKgBlockBr] at hSt
                cases hBk : mlkemV5KyberKg_l1.blocks[b']? with
                | none => rw [hBk] at hSt; cases hSt
                | some bk =>
                    rw [hBk] at hSt; dsimp only at hSt
                    cases hTm : bk.term <;> rw [hTm] at hSt <;> try cases hSt
                    simp only [Option.map_eq_some_iff] at hSt
                    rcases hSt with ⟨⟨_, _⟩, hO, hE⟩; cases hE
                    exact stepKgOps_preserves_bases hO hBa
              exact hPres hS3 (hPres hS2 (hPres hS1 hBases2))
            have hCondEv : (symEnvGet senv163 cv163).eval bases = .bool (half.val == 0) := by
              rw [hCv]; rfl
            refine bufReaches_condBr_of_stepKgOps hB163 hT163 hBases3 hSym hAlloca hOps163 hCondEv hM3
              fun mEnd hMEnd => ?_
            rcases symBufsMatch_cons_elim hMEnd with ⟨c0, mR1, rfl, hM0', hMR1⟩
            rcases symBufsMatch_cons_elim hMR1 with ⟨c1, mR2, rfl, hM1', hMR2⟩
            rcases symBufsMatch_cons_elim hMR2 with ⟨c2, mR3, rfl, hM2', hMR3⟩
            have hNil3 := MlKemV5BufSim.symBufsMatch_nil_elim hMR3; subst hNil3
            rcases hM0' with ⟨workBytes', rfl, hWorkLen', _, _, hCache16', _, hChunk16'⟩
            rcases hM1' with ⟨spillBytes', rfl, hSpillLen', _, _, _, _, _⟩
            rcases hM2' with ⟨prfBytes', rfl, hPrfLen', _, _, _, _, hPrfCh'⟩
            dsimp only at hWorkLen' hSpillLen' hPrfLen' hCache16' hChunk16' hPrfCh'
            have hPrfEq : prfBytes' = prfBytes := by
              refine list_eq_of_chunks16 (n := 8) hPrfLen' hPrfLen fun j hj => ?_
              have hC := hPrfCh' prfF j rfl rfl (by omega)
              rw [← leBytes128_eq_encodeLE] at hC
              exact hC.trans (AtomSep.Pure.leBytes128_word128OfBytesLE (xs := prfBytes) (off := 16 * j) (by omega))
            subst prfBytes'
            have hCst' : kyberKgCbd2CstSlotsInStack workBytes' := by
              intro p hp
              have hA1 := List.all_eq_true.mp hCstB p hp
              have hLook : lookupNat cache0' p.1 = some p.2 := by simpa using hA1
              have hL := (hCache16' p.1 p.2 hLook).2.2
              rwa [← leBytes128_eq_encodeLE] at hL
            have hPartAEq : tup = hwCbd2PartA (if half.val = 0 then prfBytes.take 64 else prfBytes.drop 64) := by
              have hSliceW : ∀ k, k < 4 →
                  prfF (pBase + k) = word128OfBytesLE
                    (if half.val = 0 then prfBytes.take 64 else prfBytes.drop 64) (16 * k) := by
                intro k hk
                refine AtomSep.Pure.eq_of_lane8_eq fun j hj => ?_
                dsimp only [prfF, pBase]
                rw [AtomSep.Pure.lane8_word128OfBytesLE _ _ hj, AtomSep.Pure.lane8_word128OfBytesLE _ _ hj]
                simp only [List.getD_eq_getElem?_getD]
                by_cases hz : half.val = 0
                · simp only [hz, ↓reduceIte, Nat.zero_add, List.getElem?_take,
                    show 16 * k + j < 64 by omega]
                · simp only [hz, ↓reduceIte, List.getElem?_drop]
                  congr 2; omega
              dsimp only [tup]
              have h0 := hSliceW 0 (by omega); simp only [Nat.add_zero] at h0
              rw [h0, hSliceW 1 (by omega), hSliceW 2 (by omega), hSliceW 3 (by omega)]
              exact cbdPartACode_eq_hwCbd2PartA _
            have hOut' : ∀ m : Fin 16,
                (workBytes'.drop (2384 + (if half.val = 0 then 0 else 256) + 16 * m.val)).take 16 =
                  leBytes128 (hwCbd2OutVec (if half.val = 0 then prfBytes.take 64 else prfBytes.drop 64) m) := by
              intro m
              have hEqM := congrArg (fun l => l[m.val]?) hOut16
              simp only [List.getElem?_ofFn, m.isLt, ↓reduceDIte, Option.some.injEq] at hEqM
              have hL := (hCache16' _ _ hEqM).2.2
              rw [← leBytes128_eq_encodeLE] at hL
              rw [hL]
              congr 1
              rw [cbdPartBCode_eq_hwCbd2PartB]
              dsimp only [hwCbd2OutVec]
              rw [← hPartAEq]
            have hPres' : ∀ idx (hIdx : idx < 2896),
                (idx < 1632 ∨ (if half.val = 0 then 2640 ≤ idx else (2384 ≤ idx ∧ idx < 2640))) →
                workBytes'[idx]'(by omega) = workBytes[idx]'(by omega) := by
              intro idx hIdx hSafe
              have hNone : lookupNat cache0' (16 * (idx / 16)) = none := by
                refine lookupNat_eq_none_of_forall_ne _ _ fun p hp hEq => ?_
                have hIn := List.all_eq_true.mp hKeysB p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
                simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hIn
                split_ifs at hSafe hIn <;> omega
              have hCh := hChunk16' workF (idx / 16) rfl hNone (by omega)
              rw [← leBytes128_eq_encodeLE] at hCh
              have hW := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := workBytes) (off := 16 * (idx / 16)) (by omega)
              rw [hW] at hCh
              exact getElem_eq_of_chunk16 (by omega) (by omega) hCh
            have hN := hNext workBytes' spillBytes' hWorkLen' hSpillLen' hCst' hOut' hPres'
            fin_cases half
            · simp only [↓reduceIte, beq_self_eq_true] at hNextArgs hN ⊢
              rw [hNextArgs]; exact hN
            · simp only [beq_iff_eq] at hNextArgs hN ⊢
              rw [hNextArgs]
              have hB164Eq : (b164CbdArgs x24 iv zetaPtr sHat16Ptr).map (SymVal.eval bases) =
                  b164ArgsVal (ab 0) zetaPtr x24 iv sHat16Ptr prfPtr := by
                have hFP : (ab 0 + 25424#64) + 80#64 = ab 0 + 25504#64 := by bv_solve
                simp only [b164CbdArgs, b164ArgsVal, List.map_cons, List.map_nil,
                  SymVal.eval, bases, symBases, sbufs0, cbdBufsInit,
                  List.getElem?_cons_zero, List.getElem?_cons_succ, hFP]
              rw [hB164Eq]; exact hN

private theorem kyberKgV5_cbd2_ok
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    {x24 iv zetaPtr sHat16Ptr prfPtr : BitVec 64} {rs : RegEnv}
    {workBytes spillBytes prfBytes : List (BitVec 8)}
    (hWorkLen : workBytes.length = 2896) (hSpillLen : spillBytes.length = 16)
    (hPrfLen : prfBytes.length = 128)
    (hCst : kyberKgCbd2CstSlotsInStack workBytes)
    (hNext : ∀ (workBytes' spillBytes' : List (BitVec 8)) (_hWL' : workBytes'.length = 2896),
      spillBytes'.length = 16 →
      kyberKgCbd2CstSlotsInStack workBytes' →
      (∀ k : Fin 32, (workBytes'.drop (2384 + 16 * k.val)).take 16 =
        leBytes128 (PolyVec128 (neonCbd2Poly16 prfBytes) k)) →
      (∀ idx (hIdx : idx < 1632), workBytes'[idx]'(by omega) = workBytes[idx]'(by omega)) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 164
        (b164ArgsVal (ab 0) zetaPtr x24 iv sHat16Ptr prfPtr)
        rs [.init (ab 0) .full workBytes', .init (ab 0 + 25424#64) .full spillBytes',
            .init prfPtr .full prfBytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 157
      ((b157CbdArgs x24 iv zetaPtr sHat16Ptr).map
        (SymVal.eval (symBases (cbdBufsInit (ab 0) prfPtr
          (fun k => word128OfBytesLE workBytes (16 * k))
          (fun k => word128OfBytesLE prfBytes (16 * k))))))
      rs [.init (ab 0) .full workBytes, .init (ab 0 + 25424#64) .full spillBytes,
          .init prfPtr .full prfBytes] arm64BufRawSem := by
  let workF : Nat → BitVec 128 := fun k => word128OfBytesLE workBytes (16 * k)
  let prfF : Nat → BitVec 128 := fun k => word128OfBytesLE prfBytes (16 * k)
  let sbufs0 := cbdBufsInit (ab 0) prfPtr workF prfF
  let bases := symBases sbufs0
  have hSym : ∀ s sv, cbdSymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := by
    intro s sv h; cases h
  have hAlloca : ∀ slot sv, cbdAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h
    cases slot with
    | zero => cases h; simp [SymVal.eval, bases, symBases, sbufs0, cbdBufsInit]
    | succ _ => cases h
  have hMatch0 : SymBufsMatch sbufs0
      [.init (ab 0) .full workBytes, .init (ab 0 + 25424#64) .full spillBytes,
       .init prfPtr .full prfBytes] :=
    symBufsMatch_cons (symBuf_workCbd_matches (ab 0) workBytes hWorkLen hCst)
      (symBufsMatch_cons (symBuf_raw_matches_init (ab 0 + 25424#64) .full 16 spillBytes hSpillLen (by decide))
        (symBufsMatch_cons (symBuf_chunk16_matches_init prfPtr .full 8 prfBytes hPrfLen (by decide))
          symBufsMatch_nil))
  have hS157 := step_b157_ok (ab 0) prfPtr x24 iv zetaPtr sHat16Ptr workF prfF
  dsimp only [stepKgBlockBr] at hS157
  cases hB157 : mlkemV5KyberKg_l1.blocks[157]? with
  | none => rw [hB157] at hS157; cases hS157
  | some blk157 =>
      rw [hB157] at hS157; dsimp only at hS157
      cases hT157 : blk157.term <;> rw [hT157] at hS157 <;> try cases hS157
      rename_i nb157 nvs157
      simp only [Option.map_eq_some_iff] at hS157
      rcases hS157 with ⟨⟨senv157, sbufs157⟩, hOps157, hEq157⟩
      simp only [Prod.mk.injEq] at hEq157
      rcases hEq157 with ⟨rfl, hArgs157, rfl⟩
      refine bufReaches_br_of_stepKgOps hB157 hT157 (symBases_agree sbufs0) hSym hAlloca hOps157 hMatch0
        fun m1 hM1 => ?_
      rw [hArgs157]
      rcases symBufsMatch_cons_elim hM1 with ⟨c0, mR1, rfl, hM0_1, hMR1⟩
      rcases symBufsMatch_cons_elim hMR1 with ⟨c1, mR2, rfl, hM1_1, hMR2⟩
      rcases symBufsMatch_cons_elim hMR2 with ⟨c2, mR3, rfl, hM2_1, hMR3⟩
      have hNil := MlKemV5BufSim.symBufsMatch_nil_elim hMR3; subst hNil
      rcases hM0_1 with ⟨w1, rfl, hw1Len, _, _, hCache1, _, hChunk1⟩
      rcases hM1_1 with ⟨sp1, rfl, hsp1Len, _, _, _, _, _⟩
      rcases hM2_1 with ⟨p1, rfl, hp1Len, _, _, _, _, hp1Ch⟩
      dsimp only at hw1Len hsp1Len hp1Len hCache1 hChunk1 hp1Ch
      have hp1Eq : p1 = prfBytes := by
        refine list_eq_of_chunks16 (n := 8) hp1Len hPrfLen fun j hj => ?_
        have hC := hp1Ch prfF j rfl rfl (by omega)
        rw [← leBytes128_eq_encodeLE] at hC
        exact hC.trans (AtomSep.Pure.leBytes128_word128OfBytesLE (xs := prfBytes) (off := 16 * j) (by omega))
      subst p1
      have hZeroNone : ∀ off, off < 2384 → lookupNat cbdZeroCache off = none := by
        intro off hOff
        refine lookupNat_eq_none_of_forall_ne _ _ fun p hp hEq => ?_
        simp only [cbdZeroCache, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨k, _, rfl⟩; dsimp only at hEq; omega
      have hLookApp : ∀ {α : Type} (l1 l2 : List (Nat × α)) (k : Nat),
          lookupNat l1 k = none → lookupNat (l1 ++ l2) k = lookupNat l2 k := by
        intro α l1 l2 k hN
        induction l1 with
        | nil => rfl
        | cons p t ih =>
            simp only [lookupNat] at hN
            cases heq : Nat.beq p.1 k
            · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hN
              simp only [List.cons_append, lookupNat, heq, Bool.false_eq_true, ↓reduceIte]
              exact ih hN
            · simp only [heq, ↓reduceIte] at hN; cases hN
      have hCst1 : kyberKgCbd2CstSlotsInStack w1 := by
        intro p hp
        have hP : p.1 < 2384 ∧ lookupNat kyberKgCbd2CstTable p.1 = some p.2 := by
          simp only [kyberKgCbd2CstTable, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact ⟨by decide, rfl⟩
        have hL := (hCache1 p.1 p.2 (by rw [hLookApp _ _ _ (hZeroNone _ hP.1)]; exact hP.2)).2.2
        rwa [← leBytes128_eq_encodeLE] at hL
      have hPres1 : ∀ idx (hIdx : idx < 1632), w1[idx]'(by omega) = workBytes[idx]'(by omega) := by
        intro idx hIdx
        have hN2 : lookupNat kyberKgCbd2CstTable (16 * (idx / 16)) = none := by
          refine lookupNat_eq_none_of_forall_ne _ _ fun p hp hEq => ?_
          have hP : 1632 ≤ p.1 := by
            simp only [kyberKgCbd2CstTable, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          omega
        have hCh := hChunk1 workF (idx / 16) rfl
          (by rw [hLookApp _ _ _ (hZeroNone _ (by omega))]; exact hN2) (by omega)
        rw [← leBytes128_eq_encodeLE,
            AtomSep.Pure.leBytes128_word128OfBytesLE (xs := workBytes) (off := 16 * (idx / 16)) (by omega)] at hCh
        exact getElem_eq_of_chunk16 (by omega) (by omega) hCh
      have hBasesSame : ∀ f1 f2,
          symBases (cbdBufsInit (ab 0) prfPtr f1 prfF) = symBases (cbdBufsInit (ab 0) prfPtr f2 prfF) := by
        intro f1 f2; funext j; rcases j with _ | _ | _ | j <;> rfl
      rw [hBasesSame workF (fun k => word128OfBytesLE w1 (16 * k))]
      refine cbd_one_half_ok (half := 0) hw1Len hsp1Len hPrfLen hCst1 fun w2 sp2 hw2Len hsp2Len hCst2 hOut0 hPres2 => ?_
      simp only [Fin.val_zero, ↓reduceIte] at hOut0 hPres2 ⊢
      rw [hBasesSame (fun k => word128OfBytesLE w1 (16 * k)) (fun k => word128OfBytesLE w2 (16 * k))]
      refine cbd_one_half_ok (half := 1) hw2Len hsp2Len hPrfLen hCst2 fun w3 sp3 hw3Len hsp3Len hCst3 hOut1 hPres3 => ?_
      simp only [Fin.val_one] at hOut1 hPres3
      refine hNext w3 sp3 hw3Len hsp3Len hCst3 (fun k => ?_) (fun idx hIdx => ?_)
      · rw [← hwCbd2Full_eq_polyVec128 prfBytes k]
        split_ifs with hk
        · have hKeep : (w3.drop (2384 + 16 * k.val)).take 16 = (w2.drop (2384 + 16 * k.val)).take 16 := by
            refine List.ext_getElem (by simp [hw3Len, hw2Len]) fun r h1 h2 => ?_
            have hr : r < 16 := by simp [hw3Len] at h1; omega
            simp only [List.getElem_take, List.getElem_drop]
            exact hPres3 (2384 + 16 * k.val + r) (by omega) (Or.inr ⟨by omega, by omega⟩)
          rw [hKeep]
          simpa using hOut0 ⟨k.val, hk⟩
        · have hOff : 2384 + 16 * k.val = 2384 + 256 + 16 * (k.val - 16) := by omega
          rw [hOff]
          exact hOut1 ⟨k.val - 16, by omega⟩
      · exact (hPres3 idx (by omega) (Or.inl hIdx)).trans
          ((hPres2 idx (by omega) (Or.inl hIdx)).trans (hPres1 idx hIdx))

/-! ## 6. Forward NTT Stages 1..5 (`b164..b176` → `b177`) -/

private theorem dup8x16_202_eq : dup8x16 202#16 = 0x00ca00ca00ca00ca00ca00ca00ca00ca#128 := by decide
private theorem dup8x16_65365_eq : dup8x16 65365#16 = 0xff55ff55ff55ff55ff55ff55ff55ff55#128 := by decide
private theorem dup8x16_182_eq : dup8x16 182#16 = 0x00b600b600b600b600b600b600b600b6#128 := by decide
private theorem dup8x16_65406_eq : dup8x16 65406#16 = 0xff7eff7eff7eff7eff7eff7eff7eff7e#128 := by decide
private theorem dup8x16_65331_eq : dup8x16 65331#16 = 0xff33ff33ff33ff33ff33ff33ff33ff33#128 := by decide

private def nttCodeZetaVec (k : Nat) : BitVec 128 :=
  match k with
  | 7  => 0x00ca00ca00ca00ca00ca00ca00ca00ca#128
  | 8  => 0xff55ff55ff55ff55ff55ff55ff55ff55#128
  | 11 => 0x00b600b600b600b600b600b600b600b6#128
  | 23 => 0xff7eff7eff7eff7eff7eff7eff7eff7e#128
  | 30 => 0xff33ff33ff33ff33ff33ff33ff33ff33#128
  | k  => dup8x16 (hwMontZeta k)

private def nttCodeMontMul (d : BitVec 128) (k : Nat) : BitVec 128 :=
  simdSub8h
    (simdSshr8h (simdSqdmulh8h d (nttCodeZetaVec k)) 1)
    (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 (hwMontZetaTw k))) (dup8x16 3329#16)) 1)

private theorem nttCodeMontMul_eq (d : BitVec 128) (k : Nat) :
    nttCodeMontMul d k = hwMontMulTwisted8h d k := by
  dsimp only [nttCodeMontMul, hwMontMulTwisted8h]
  have hZ : nttCodeZetaVec k = dup8x16 (hwMontZeta k) := by
    match k with
    | 7  => exact dup8x16_202_eq.symm
    | 8  => exact dup8x16_65365_eq.symm
    | 11 => exact dup8x16_182_eq.symm
    | 23 => exact dup8x16_65406_eq.symm
    | 30 => exact dup8x16_65331_eq.symm
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 9 | 10 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
    | 20 | 21 | 22 | 24 | 25 | 26 | 27 | 28 | 29 | _ + 31 => rfl
  rw [hZ]

private def nttCodeStage2 (s : Vec32) : Vec32 :=
  Vec32.mk
    (simdAdd8h (nttCodeMontMul s.v8 2) s.v0) (simdAdd8h (nttCodeMontMul s.v9 2) s.v1) (simdAdd8h (nttCodeMontMul s.v10 2) s.v2) (simdAdd8h (nttCodeMontMul s.v11 2) s.v3)
    (simdAdd8h (nttCodeMontMul s.v12 2) s.v4) (simdAdd8h (nttCodeMontMul s.v13 2) s.v5) (simdAdd8h (nttCodeMontMul s.v14 2) s.v6) (simdAdd8h (nttCodeMontMul s.v15 2) s.v7)
    (simdSub8h s.v0 (nttCodeMontMul s.v8 2)) (simdSub8h s.v1 (nttCodeMontMul s.v9 2)) (simdSub8h s.v2 (nttCodeMontMul s.v10 2)) (simdSub8h s.v3 (nttCodeMontMul s.v11 2))
    (simdSub8h s.v4 (nttCodeMontMul s.v12 2)) (simdSub8h s.v5 (nttCodeMontMul s.v13 2)) (simdSub8h s.v6 (nttCodeMontMul s.v14 2)) (simdSub8h s.v7 (nttCodeMontMul s.v15 2))
    (simdAdd8h (nttCodeMontMul s.v24 3) s.v16) (simdAdd8h (nttCodeMontMul s.v25 3) s.v17) (simdAdd8h (nttCodeMontMul s.v26 3) s.v18) (simdAdd8h (nttCodeMontMul s.v27 3) s.v19)
    (simdAdd8h (nttCodeMontMul s.v28 3) s.v20) (simdAdd8h (nttCodeMontMul s.v29 3) s.v21) (simdAdd8h (nttCodeMontMul s.v30 3) s.v22) (simdAdd8h (nttCodeMontMul s.v31 3) s.v23)
    (simdSub8h s.v16 (nttCodeMontMul s.v24 3)) (simdSub8h s.v17 (nttCodeMontMul s.v25 3)) (simdSub8h s.v18 (nttCodeMontMul s.v26 3)) (simdSub8h s.v19 (nttCodeMontMul s.v27 3))
    (simdSub8h s.v20 (nttCodeMontMul s.v28 3)) (simdSub8h s.v21 (nttCodeMontMul s.v29 3)) (simdSub8h s.v22 (nttCodeMontMul s.v30 3)) (simdSub8h s.v23 (nttCodeMontMul s.v31 3))

private def nttCodeStage3 (s : Vec32) : Vec32 :=
  Vec32.mk
    (simdAdd8h (nttCodeMontMul s.v4 4) s.v0) (simdAdd8h (nttCodeMontMul s.v5 4) s.v1) (simdAdd8h (nttCodeMontMul s.v6 4) s.v2) (simdAdd8h (nttCodeMontMul s.v7 4) s.v3)
    (simdSub8h s.v0 (nttCodeMontMul s.v4 4)) (simdSub8h s.v1 (nttCodeMontMul s.v5 4)) (simdSub8h s.v2 (nttCodeMontMul s.v6 4)) (simdSub8h s.v3 (nttCodeMontMul s.v7 4))
    (simdAdd8h (nttCodeMontMul s.v12 5) s.v8) (simdAdd8h (nttCodeMontMul s.v13 5) s.v9) (simdAdd8h (nttCodeMontMul s.v14 5) s.v10) (simdAdd8h (nttCodeMontMul s.v15 5) s.v11)
    (simdSub8h s.v8 (nttCodeMontMul s.v12 5)) (simdSub8h s.v9 (nttCodeMontMul s.v13 5)) (simdSub8h s.v10 (nttCodeMontMul s.v14 5)) (simdSub8h s.v11 (nttCodeMontMul s.v15 5))
    (simdAdd8h (nttCodeMontMul s.v20 6) s.v16) (simdAdd8h (nttCodeMontMul s.v21 6) s.v17) (simdAdd8h (nttCodeMontMul s.v22 6) s.v18) (simdAdd8h (nttCodeMontMul s.v23 6) s.v19)
    (simdSub8h s.v16 (nttCodeMontMul s.v20 6)) (simdSub8h s.v17 (nttCodeMontMul s.v21 6)) (simdSub8h s.v18 (nttCodeMontMul s.v22 6)) (simdSub8h s.v19 (nttCodeMontMul s.v23 6))
    (simdAdd8h (nttCodeMontMul s.v28 7) s.v24) (simdAdd8h (nttCodeMontMul s.v29 7) s.v25) (simdAdd8h (nttCodeMontMul s.v30 7) s.v26) (simdAdd8h (nttCodeMontMul s.v31 7) s.v27)
    (simdSub8h s.v24 (nttCodeMontMul s.v28 7)) (simdSub8h s.v25 (nttCodeMontMul s.v29 7)) (simdSub8h s.v26 (nttCodeMontMul s.v30 7)) (simdSub8h s.v27 (nttCodeMontMul s.v31 7))

private def nttCodeStage4 (s : Vec32) : Vec32 :=
  Vec32.mk
    (simdAdd8h (nttCodeMontMul s.v2 8) s.v0) (simdAdd8h (nttCodeMontMul s.v3 8) s.v1) (simdSub8h s.v0 (nttCodeMontMul s.v2 8)) (simdSub8h s.v1 (nttCodeMontMul s.v3 8))
    (simdAdd8h (nttCodeMontMul s.v6 9) s.v4) (simdAdd8h (nttCodeMontMul s.v7 9) s.v5) (simdSub8h s.v4 (nttCodeMontMul s.v6 9)) (simdSub8h s.v5 (nttCodeMontMul s.v7 9))
    (simdAdd8h (nttCodeMontMul s.v10 10) s.v8) (simdAdd8h (nttCodeMontMul s.v11 10) s.v9) (simdSub8h s.v8 (nttCodeMontMul s.v10 10)) (simdSub8h s.v9 (nttCodeMontMul s.v11 10))
    (simdAdd8h (nttCodeMontMul s.v14 11) s.v12) (simdAdd8h (nttCodeMontMul s.v15 11) s.v13) (simdSub8h s.v12 (nttCodeMontMul s.v14 11)) (simdSub8h s.v13 (nttCodeMontMul s.v15 11))
    (simdAdd8h (nttCodeMontMul s.v18 12) s.v16) (simdAdd8h (nttCodeMontMul s.v19 12) s.v17) (simdSub8h s.v16 (nttCodeMontMul s.v18 12)) (simdSub8h s.v17 (nttCodeMontMul s.v19 12))
    (simdAdd8h (nttCodeMontMul s.v22 13) s.v20) (simdAdd8h (nttCodeMontMul s.v23 13) s.v21) (simdSub8h s.v20 (nttCodeMontMul s.v22 13)) (simdSub8h s.v21 (nttCodeMontMul s.v23 13))
    (simdAdd8h (nttCodeMontMul s.v26 14) s.v24) (simdAdd8h (nttCodeMontMul s.v27 14) s.v25) (simdSub8h s.v24 (nttCodeMontMul s.v26 14)) (simdSub8h s.v25 (nttCodeMontMul s.v27 14))
    (simdAdd8h (nttCodeMontMul s.v30 15) s.v28) (simdAdd8h (nttCodeMontMul s.v31 15) s.v29) (simdSub8h s.v28 (nttCodeMontMul s.v30 15)) (simdSub8h s.v29 (nttCodeMontMul s.v31 15))

private def nttCodeStage5 (s : Vec32) : Vec32 :=
  Vec32.mk
    (simdAdd8h (nttCodeMontMul s.v1 16) s.v0) (simdSub8h s.v0 (nttCodeMontMul s.v1 16)) (simdAdd8h (nttCodeMontMul s.v3 17) s.v2) (simdSub8h s.v2 (nttCodeMontMul s.v3 17))
    (simdAdd8h (nttCodeMontMul s.v5 18) s.v4) (simdSub8h s.v4 (nttCodeMontMul s.v5 18)) (simdAdd8h (nttCodeMontMul s.v7 19) s.v6) (simdSub8h s.v6 (nttCodeMontMul s.v7 19))
    (simdAdd8h (nttCodeMontMul s.v9 20) s.v8) (simdSub8h s.v8 (nttCodeMontMul s.v9 20)) (simdAdd8h (nttCodeMontMul s.v11 21) s.v10) (simdSub8h s.v10 (nttCodeMontMul s.v11 21))
    (simdAdd8h (nttCodeMontMul s.v13 22) s.v12) (simdSub8h s.v12 (nttCodeMontMul s.v13 22)) (simdAdd8h (nttCodeMontMul s.v15 23) s.v14) (simdSub8h s.v14 (nttCodeMontMul s.v15 23))
    (simdAdd8h (nttCodeMontMul s.v17 24) s.v16) (simdSub8h s.v16 (nttCodeMontMul s.v17 24)) (simdAdd8h (nttCodeMontMul s.v19 25) s.v18) (simdSub8h s.v18 (nttCodeMontMul s.v19 25))
    (simdAdd8h (nttCodeMontMul s.v21 26) s.v20) (simdSub8h s.v20 (nttCodeMontMul s.v21 26)) (simdAdd8h (nttCodeMontMul s.v23 27) s.v22) (simdSub8h s.v22 (nttCodeMontMul s.v23 27))
    (simdAdd8h (nttCodeMontMul s.v25 28) s.v24) (simdSub8h s.v24 (nttCodeMontMul s.v25 28)) (simdAdd8h (nttCodeMontMul s.v27 29) s.v26) (simdSub8h s.v26 (nttCodeMontMul s.v27 29))
    (simdAdd8h (nttCodeMontMul s.v29 30) s.v28) (simdSub8h s.v28 (nttCodeMontMul s.v29 30)) (simdAdd8h (nttCodeMontMul s.v31 31) s.v30) (simdSub8h s.v30 (nttCodeMontMul s.v31 31))

private theorem nttCodeStage2_eq (s : Vec32) : nttCodeStage2 s = hwFwdStage2 s := by
  simp only [nttCodeStage2, hwFwdStage2, nttCodeMontMul_eq]
private theorem nttCodeStage3_eq (s : Vec32) : nttCodeStage3 s = hwFwdStage3 s := by
  simp only [nttCodeStage3, hwFwdStage3, nttCodeMontMul_eq]
private theorem nttCodeStage4_eq (s : Vec32) : nttCodeStage4 s = hwFwdStage4 s := by
  simp only [nttCodeStage4, hwFwdStage4, nttCodeMontMul_eq]
private theorem nttCodeStage5_eq (s : Vec32) : nttCodeStage5 s = hwFwdStage5 s := by
  simp only [nttCodeStage5, hwFwdStage5, nttCodeMontMul_eq]

private def b164NttArgs (ab0 zetaPtr x24 iv sHat16Ptr prfPtr : BitVec 64) : List SymVal :=
  [ .val (.int .w64 20159#64), .val (.int .w64 iv), .val (.int .w64 (iv + 1#64)),
    .val (.int .w64 8800#64), .val (.int .w64 zetaPtr), .ptr 0 2384,
    .val (.int .w64 64855#64), .val (.int .w64 x24), .val (.int .w64 1017#64),
    .val (.int .w64 732#64), .val (.int .w64 (ab0 + 25504#64)), .val (.int .w64 sHat16Ptr),
    .val (.int .w64 37463#64), .val (.int .w64 24313#64), .val (.int .w64 55004#64),
    .val (.int .w64 39294#64), .val (.int .w64 63994#64), .val (.int .w64 18426#64),
    .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
    .val (.int .w64 49373#64), .val (.int .w64 63965#64), .val (.int .w64 62209#64),
    .val (.int .w64 prfPtr), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
    .val (.int .w64 608#64) ]

private def b169NttArgs (ab0 zetaPtr x24 iv sHat16Ptr prfPtr : BitVec 64) (s2 : Vec32) : List SymVal :=
  let s3 := nttCodeStage3 s2
  [ .val (.int .w64 20159#64), .val (.int .w64 iv), .val (.int .w64 (iv + 1#64)),
    .val (.int .w64 8800#64), .val (.int .w64 zetaPtr), .ptr 0 2384,
    .val (.int .w64 64855#64), .val (.int .w64 x24), .val (.int .w64 1017#64),
    .val (.int .w64 732#64), .val (.int .w64 (ab0 + 25504#64)),
    .val (.v128 (simdMul8h s2.v21 (dup8x16 28191#16))),
    .val (.int .w64 sHat16Ptr),
    .val (.int .w64 37463#64), .val (.int .w64 24313#64), .val (.int .w64 55004#64),
    .val (.v128 (simdSqdmulh8h (simdMul8h s2.v15 (dup8x16 53134#16)) (dup8x16 3329#16))),
    .val (.int .w64 39294#64),
    .val (.v128 s2.v17), .val (.v128 s3.v4), .val (.v128 s2.v29), .val (.v128 s2.v19),
    .val (.v128 s3.v5), .val (.v128 s2.v16), .val (.v128 s2.v28),
    .val (.v128 (simdSqdmulh8h s2.v14 (dup8x16 1422#16))),
    .val (.v128 (dup8x16 3329#16)),
    .val (.v128 (simdSshr8h (simdSqdmulh8h s2.v13 (dup8x16 1422#16)) 1)),
    .val (.v128 s2.v22), .val (.v128 s2.v23), .val (.v128 s3.v6), .val (.v128 s3.v7),
    .val (.v128 (dup8x16 28191#16)),
    .val (.v128 s3.v3), .val (.v128 s2.v21),
    .val (.v128 (simdSqdmulh8h (simdMul8h s2.v14 (dup8x16 53134#16)) (dup8x16 3329#16))),
    .val (.v128 (simdSshr8h (simdSqdmulh8h (simdMul8h s2.v13 (dup8x16 53134#16)) (dup8x16 3329#16)) 1)),
    .val (.v128 (simdSqdmulh8h s2.v20 (dup8x16 287#16))),
    .val (.v128 s3.v1),
    .val (.v128 (nttCodeMontMul s2.v12 5)),
    .val (.v128 (simdMul8h s2.v20 (dup8x16 28191#16))),
    .val (.v128 (simdSqdmulh8h s2.v15 (dup8x16 1422#16))),
    .val (.v128 s2.v8), .val (.v128 s3.v2), .val (.v128 (dup8x16 287#16)), .val (.v128 s3.v0),
    .val (.int .w64 44629#64),
    .val (.int .w64 63994#64), .val (.int .w64 18426#64), .val (.int .w64 411#64),
    .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 49373#64),
    .val (.int .w64 63965#64), .val (.int .w64 62209#64), .val (.int .w64 0#64),
    .val (.int .w64 prfPtr), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
    .val (.int .w64 608#64) ]

private def b170NttArgs (ab0 zetaPtr x24 ivNext sHat16Ptr prfPtr : BitVec 64)
    (sHatPtr : SymVal) (s2 : Vec32) : List SymVal :=
  let s3 := nttCodeStage3 s2
  [ .val (.int .w64 20159#64), sHatPtr, .val (.int .w64 ivNext),
    .val (.int .w64 8800#64), .val (.int .w64 zetaPtr), .ptr 0 2384,
    .val (.int .w64 64855#64), .val (.int .w64 x24), .val (.int .w64 1017#64),
    .val (.int .w64 732#64), .val (.int .w64 (ab0 + 25504#64)), .val (.int .w64 sHat16Ptr),
    .val (.int .w64 37463#64), .val (.int .w64 24313#64), .val (.int .w64 55004#64),
    .val (.v128 s2.v18), .val (.int .w64 39294#64),
    .val (.v128 s3.v11), .val (.v128 s3.v14), .val (.v128 s3.v4), .val (.v128 s2.v29),
    .val (.v128 s2.v19), .val (.v128 s3.v5), .val (.v128 s3.v17), .val (.v128 s2.v28),
    .val (.v128 s2.v31), .val (.v128 (dup8x16 3329#16)), .val (.v128 s3.v15),
    .val (.v128 (dup8x16 27758#16)), .val (.v128 s3.v6), .val (.v128 s3.v7),
    .val (.v128 (simdSqdmulh8h s3.v3 0xff55ff55ff55ff55ff55ff55ff55ff55#128)),
    .val (.v128 (simdSqdmulh8h (simdMul8h s3.v3 (dup8x16 44629#16)) (dup8x16 3329#16))),
    .val (.v128 s3.v9), .val (.v128 s3.v8), .val (.v128 s3.v10), .val (.v128 s3.v1),
    .val (.v128 (simdSqdmulh8h (simdMul8h s3.v2 (dup8x16 44629#16)) (dup8x16 3329#16))),
    .val (.v128 (nttCodeMontMul s2.v23 6)), .val (.v128 (nttCodeMontMul s2.v22 6)),
    .val (.v128 (simdSqdmulh8h s3.v2 0xff55ff55ff55ff55ff55ff55ff55ff55#128)),
    .val (.v128 s3.v0),
    .val (.int .w64 48842#64),
    .val (.int .w64 63994#64), .val (.int .w64 18426#64), .val (.int .w64 411#64),
    .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 49373#64),
    .val (.int .w64 63965#64), .val (.int .w64 62209#64), .val (.int .w64 0#64),
    .val (.int .w64 prfPtr), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
    .val (.int .w64 608#64) ]

private def b177NttArgs (ab0 zetaPtr x24 ivNext sHat16Ptr prfPtr : BitVec 64) : List SymVal :=
  [ .val (.int .w64 20159#64), .ptr 1 0, .val (.int .w64 ivNext),
    .val (.int .w64 8800#64), .val (.int .w64 zetaPtr), .ptr 0 2384,
    .val (.int .w64 64855#64), .val (.int .w64 x24), .val (.int .w64 1017#64),
    .val (.int .w64 732#64), .val (.int .w64 (ab0 + 25504#64)), .val (.int .w64 sHat16Ptr),
    .val (.int .w64 37463#64), .val (.int .w64 24313#64), .val (.int .w64 55004#64),
    .val (.int .w64 39294#64), .val (.v128 (dup8x16 3329#16)),
    .val (.v128 0x03020302030203020100010001000100#128),
    .val (.int .w64 sHat16Ptr),
    .val (.int .w64 63994#64), .val (.int .w64 18426#64), .val (.int .w64 411#64),
    .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 49373#64),
    .val (.int .w64 63965#64), .val (.int .w64 62209#64), .val (.int .w64 0#64),
    .val (.int .w64 prfPtr), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
    .val (.int .w64 608#64) ]

private def ntt169LiveSpills (s2 : Vec32) : List (Nat × BitVec 128) :=
  [ (1792, s2.v18), (1824, s2.v31), (1840, s2.v9), (1856, s2.v30), (1872, s2.v11),
    (1936, s2.v10), (1952, s2.v27), (1984, s2.v26), (2000, s2.v24), (2016, s2.v25) ]

private def ntt170LiveSpills (s2 : Vec32) : List (Nat × BitVec 128) :=
  let s3 := nttCodeStage3 s2
  [ (1856, s2.v30), (1888, s3.v13), (1904, s3.v12), (1920, s3.v21), (1936, s3.v20),
    (1952, s2.v27), (1984, s2.v26), (2000, s2.v24), (2016, s2.v25) ]

private def b166NttArgs (ab0 zetaPtr x24 iv sHat16Ptr prfPtr : BitVec 64) (s1 : Vec32) : List SymVal :=
  let s2 := nttCodeStage2 s1
  [ .val (.int .w64 20159#64), .val (.int .w64 iv), .val (.int .w64 (iv + 1#64)),
    .val (.int .w64 8800#64), .val (.int .w64 zetaPtr), .ptr 0 2384,
    .val (.int .w64 64855#64), .val (.int .w64 x24), .val (.int .w64 1017#64),
    .val (.int .w64 732#64), .val (.int .w64 (ab0 + 25504#64)),
    .val (.v128 (simdSshr8h (simdSqdmulh8h s1.v11 (dup8x16 65177#16)) 1)),
    .val (.int .w64 sHat16Ptr),
    .val (.int .w64 37463#64), .val (.int .w64 24313#64), .val (.int .w64 55004#64),
    .val (.v128 (dup8x16 14745#16)), .val (.int .w64 39294#64),
    .val (.v128 (simdSqdmulh8h s1.v12 (dup8x16 65177#16))),
    .val (.v128 s1.v27), .val (.v128 s1.v31), .val (.v128 s1.v30), .val (.v128 s1.v28),
    .val (.v128 s1.v4), .val (.v128 s2.v0), .val (.v128 s1.v24), .val (.v128 s1.v5),
    .val (.v128 (simdMul8h s1.v13 (dup8x16 14745#16))),
    .val (.v128 (dup8x16 3329#16)),
    .val (.v128 (simdMul8h s1.v12 (dup8x16 14745#16))),
    .val (.v128 s1.v14), .val (.v128 s1.v26), .val (.v128 s1.v1),
    .val (.v128 (dup8x16 65177#16)),
    .val (.v128 s1.v2), .val (.v128 s2.v8), .val (.v128 s1.v3), .val (.v128 s1.v29),
    .val (.v128 (simdSshr8h (simdSqdmulh8h s1.v10 (dup8x16 65177#16)) 1)),
    .val (.v128 s1.v15),
    .val (.v128 (simdSshr8h (simdSqdmulh8h (simdMul8h s1.v10 (dup8x16 14745#16)) (dup8x16 3329#16)) 1)),
    .val (.v128 (simdSshr8h (simdSqdmulh8h (simdMul8h s1.v11 (dup8x16 14745#16)) (dup8x16 3329#16)) 1)),
    .val (.v128 (nttCodeMontMul s1.v9 2)),
    .val (.v128 (simdSqdmulh8h s1.v13 (dup8x16 65177#16))),
    .val (.v128 s1.v25),
    .val (.int .w64 787#64),
    .val (.int .w64 63994#64), .val (.int .w64 18426#64), .val (.int .w64 411#64),
    .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 49373#64),
    .val (.int .w64 63965#64), .val (.int .w64 62209#64), .val (.int .w64 0#64),
    .val (.int .w64 prfPtr), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
    .val (.int .w64 608#64) ]

private def ntt166LiveSpills (s1 : Vec32) : List (Nat × BitVec 128) :=
  [ (1792, s1.v7), (1824, s1.v19), (1856, s1.v20), (1888, s1.v22), (1904, s1.v21),
    (1920, s1.v23), (1952, s1.v18), (1984, s1.v17), (2000, s1.v6), (2016, s1.v16) ]

private theorem step_b164_to_b165_ok (ab0 zetaPtr x24 iv sHat16Ptr prfPtr : BitVec 64)
    (workF : Nat → BitVec 128) (s0 : Vec32) :
    let uCache : List (Nat × BitVec 128) := List.ofFn (fun k : Fin 32 => (2384 + 16 * k.val, s0.get k))
    let s1 := hwFwdStage1 s0
    ∃ cache166,
      runKgBrChain mlkemV5KyberKg_l1 cbdSymMap cbdAllocaMap 2 164
        (b164NttArgs ab0 zetaPtr x24 iv sHat16Ptr prfPtr)
        [ { base := ab0, len := 2896, chunk16 := some workF, cache16 := uCache } ] =
      some (166, b166NttArgs ab0 zetaPtr x24 iv sHat16Ptr prfPtr s1,
        [ { base := ab0, len := 2896, chunk16 := some workF, cache16 := cache166 } ]) ∧
      ((ntt166LiveSpills s1).map (fun p => lookupNat cache166 p.1) =
       (ntt166LiveSpills s1).map (fun p => some p.2)) ∧
      ((cache166.map Prod.fst).all (fun off =>
        (1664 ≤ off && off < 2032) || (2384 ≤ off && off < 2896)) = true) :=
  ⟨_, rfl, rfl, rfl⟩

private theorem step_b166_to_b168_ok (ab0 zetaPtr x24 iv sHat16Ptr prfPtr : BitVec 64)
    (workF : Nat → BitVec 128) (s1 : Vec32) :
    let s2 := nttCodeStage2 s1
    ∃ cache169,
      runKgBrChain mlkemV5KyberKg_l1 cbdSymMap cbdAllocaMap 3 166
        (b166NttArgs ab0 zetaPtr x24 iv sHat16Ptr prfPtr s1)
        [ { base := ab0, len := 2896, chunk16 := some workF, cache16 := ntt166LiveSpills s1 } ] =
      some (169, b169NttArgs ab0 zetaPtr x24 iv sHat16Ptr prfPtr s2,
        [ { base := ab0, len := 2896, chunk16 := some workF, cache16 := cache169 } ]) ∧
      ((ntt169LiveSpills s2).map (fun p => lookupNat cache169 p.1) =
       (ntt169LiveSpills s2).map (fun p => some p.2)) ∧
      ((cache169.map Prod.fst).all (fun off =>
        1664 ≤ off && off < 2032) = true) :=
  ⟨_, rfl, rfl, rfl⟩

private theorem step_b169_ok (ab0 zetaPtr x24 sHat16Ptr prfPtr : BitVec 64)
    (f10704 : Nat → BitVec 128) (i : Fin 4) (s2 : Vec32) :
    let s3 := nttCodeStage3 s2
    ∃ cache170,
      stepKgBlockBr mlkemV5KyberKg_l1 cbdSymMap cbdAllocaMap 169
        (b169NttArgs ab0 zetaPtr x24 (BitVec.ofNat 64 i.val) sHat16Ptr prfPtr s2)
        [ { base := ab0, len := 10704, chunk16 := some f10704, cache16 := ntt169LiveSpills s2 } ] =
      some (170,
        b170NttArgs ab0 zetaPtr x24 (BitVec.ofNat 64 i.val + 1#64) sHat16Ptr prfPtr
          (.ptr 0 (8656 + 512 * i.val)) s2,
        [ { base := ab0, len := 10704, chunk16 := some f10704, cache16 := cache170 } ]) ∧
      ((ntt170LiveSpills s2).map (fun p => lookupNat cache170 p.1) =
       (ntt170LiveSpills s2).map (fun p => some p.2)) ∧
      lookupNat cache170 (8656 + 512 * i.val + 256) = some s3.v16 ∧
      lookupNat cache170 (8656 + 512 * i.val + 272) = some s3.v17 ∧
      ((cache170.map Prod.fst).all (fun off =>
        (1664 ≤ off && off < 2032) ||
        off == (8656 + 512 * i.val + 256) || off == (8656 + 512 * i.val + 272)) = true) := by
  fin_cases i <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

private def b174NttArgs (ab0 zetaPtr x24 ivNext sHat16Ptr prfPtr : BitVec 64)
    (s4 : Vec32) : List SymVal :=
  let s5 := nttCodeStage5 s4
  [ .val (.int .w64 20159#64), .ptr 1 0, .val (.int .w64 ivNext),
    .val (.int .w64 8800#64), .val (.int .w64 zetaPtr), .ptr 0 2384,
    .val (.int .w64 64855#64), .val (.int .w64 x24), .val (.int .w64 1017#64),
    .val (.int .w64 732#64), .val (.int .w64 (ab0 + 25504#64)),
    .val (.v128 s5.v1), .val (.int .w64 sHat16Ptr),
    .val (.int .w64 37463#64), .val (.int .w64 24313#64), .val (.int .w64 55004#64),
    .val (.v128 (simdSshr8h (simdSqdmulh8h (simdMul8h s4.v5 (dup8x16 39176#16)) (dup8x16 3329#16)) 1)),
    .val (.int .w64 39294#64),
    .val (.v128 s4.v7),
    .val (.v128 (simdSshr8h (simdSqdmulh8h s4.v3 (dup8x16 64211#16)) 1)),
    .val (.v128 (dup8x16 3329#16)),
    .val (.v128 (simdSshr8h (simdSqdmulh8h (simdMul8h s4.v3 (dup8x16 17363#16)) (dup8x16 3329#16)) 1)),
    .val (.v128 s5.v0),
    .val (.v128 (dup8x16 383#16)),
    .val (.v128 s4.v4),
    .val (.v128 0xff33ff33ff33ff33ff33ff33ff33ff33#128),
    .val (.v128 (dup8x16 5571#16)),
    .val (.v128 (simdMul8h s4.v7 (dup8x16 36479#16))),
    .val (.v128 s4.v17),
    .val (.v128 s4.v2),
    .val (.v128 s4.v6),
    .val (.v128 (simdSshr8h (simdSqdmulh8h s4.v5 (dup8x16 264#16)) 1)),
    .val (.int .w64 64707#64),
    .val (.int .w64 63994#64), .val (.int .w64 18426#64), .val (.int .w64 411#64),
    .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 49373#64),
    .val (.int .w64 63965#64), .val (.int .w64 62209#64), .val (.int .w64 0#64),
    .val (.int .w64 prfPtr), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
    .val (.int .w64 608#64) ]

private theorem step_b170_to_b173_ok (ab0 sHatIPtr zetaPtr x24 ivNext sHat16Ptr prfPtr : BitVec 64)
    (workF sHatF : Nat → BitVec 128) (s2 : Vec32) :
    let s3 := nttCodeStage3 s2
    let s4 := nttCodeStage4 s3
    let workCache := ntt170LiveSpills s2 ++ [(1648, 0x03020302030203020100010001000100#128)]
    ∃ cacheSHat4,
      runKgBrChain mlkemV5KyberKg_l1 cbdSymMap cbdAllocaMap 4 170
        (b170NttArgs ab0 zetaPtr x24 ivNext sHat16Ptr prfPtr (.ptr 1 0) s2)
        [ { base := ab0, len := 2896, chunk16 := some workF, cache16 := workCache },
          { base := sHatIPtr, len := 512, chunk16 := some sHatF, cache16 := [(256, s3.v16), (272, s3.v17)] } ] =
      some (174, b174NttArgs ab0 zetaPtr x24 ivNext sHat16Ptr prfPtr s4,
        [ { base := ab0, len := 2896, chunk16 := some workF, cache16 := workCache },
          { base := sHatIPtr, len := 512, chunk16 := some sHatF, cache16 := cacheSHat4 } ]) ∧
      (List.ofFn (fun k : Fin 32 => lookupNat cacheSHat4 (16 * k.val)) =
       List.ofFn (fun k : Fin 32 => some (s4.get k))) :=
  ⟨_, rfl, rfl⟩

private theorem step_b174_to_b176_ok (ab0 sHatIPtr zetaPtr x24 ivNext sHat16Ptr prfPtr : BitVec 64)
    (workF sHatF : Nat → BitVec 128) (s4 : Vec32) :
    let s5 := nttCodeStage5 s4
    let workCache := [(1648, 0x03020302030203020100010001000100#128)]
    let s4Cache : List (Nat × BitVec 128) := List.ofFn (fun k : Fin 32 => (16 * k.val, s4.get k))
    ∃ cacheSHat5,
      runKgBrChain mlkemV5KyberKg_l1 cbdSymMap cbdAllocaMap 3 174
        (b174NttArgs ab0 zetaPtr x24 ivNext sHat16Ptr prfPtr s4)
        [ { base := ab0, len := 2896, chunk16 := some workF, cache16 := workCache },
          { base := sHatIPtr, len := 512, chunk16 := some sHatF, cache16 := s4Cache } ] =
      some (177, b177NttArgs ab0 zetaPtr x24 ivNext sHat16Ptr prfPtr,
        [ { base := ab0, len := 2896, chunk16 := some workF, cache16 := workCache },
          { base := sHatIPtr, len := 512, chunk16 := some sHatF, cache16 := cacheSHat5 } ]) ∧
      (∀ k : Fin 32, lookupNat cacheSHat5 (16 * k.val) = some (s5.get k)) := by
  refine ⟨_, rfl, fun k => ?_⟩
  fin_cases k <;> rfl

/-! ## 7. Forward NTT Layer 4 (`b177..b178`) & Layer 2 (`b179`) → `b180` -/

private def stepKgBlockCondBr (fn : V4Fn)
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (b : BlockId) (sargs : List SymVal) (sbufs : List SymBuf) :
    Option (Bool × BlockId × List SymVal × BlockId × List SymVal × List SymBuf) :=
  match fn.blocks[b]? with
  | some blk =>
      match blk.term with
      | .condBr cv tb tArgs eb eArgs =>
          (stepKgOps symMap allocaMap blk.ops sargs.reverse sbufs).bind fun (senv', sbufs') =>
            match symEnvGet senv' cv with
            | .val (.bool c) =>
                some (c, tb, tArgs.map (symEnvGet senv'), eb, eArgs.map (symEnvGet senv'), sbufs')
            | _ => none
      | _ => none
  | none => none

private theorem bufReaches_of_stepKgBlockCondBr
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {bases : Nat → BitVec 64} {Stop : StepOutcome → BufMem → Prop}
    {b tb eb : BlockId} {cond : Bool} {sargs tArgs eArgs : List SymVal}
    {sbufs sbufs' : List SymBuf} {rs : RegEnv} {m : BufMem}
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepKgBlockCondBr fn symMap allocaMap b sargs sbufs = some (cond, tb, tArgs, eb, eArgs, sbufs'))
    (hMatch : SymBufsMatch sbufs m)
    (hNext : ∀ m', SymBufsMatch sbufs' m' →
      if cond then
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop tb
          (tArgs.map (SymVal.eval bases)) rs m' arm64BufRawSem
      else
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop eb
          (eArgs.map (SymVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b
      (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem := by
  dsimp only [stepKgBlockCondBr] at hStep
  cases hBlk : fn.blocks[b]? with
  | none => rw [hBlk] at hStep; cases hStep
  | some blk =>
      rw [hBlk] at hStep; dsimp only at hStep
      cases hTerm : blk.term <;> rw [hTerm] at hStep <;> dsimp only at hStep <;> try cases hStep
      rename_i cv tb' tvs eb' evs
      cases hOps : stepKgOps symMap allocaMap blk.ops sargs.reverse sbufs with
      | none => rw [hOps] at hStep; cases hStep
      | some p =>
          rcases p with ⟨senv', sbufs1⟩
          rw [hOps] at hStep; simp only [Option.bind_some] at hStep
          cases hCv : symEnvGet senv' cv <;> rw [hCv] at hStep <;> (try dsimp only at hStep) <;> try cases hStep
          rename_i v
          cases v <;> dsimp only at hStep <;> cases hStep
          exact bufReaches_condBr_of_stepKgOps hBlk hTerm hBases hSym hAlloca hOps
            (by rw [hCv]; rfl) hMatch hNext

private def emptySymMap : SymId → Option SymVal := fun _ => none
private def emptyAllocaMap : AllocaId → Option SymVal := fun _ => none

private def b177Ins64Code (x y : BitVec 128) : BitVec 128 :=
  match evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.insertLane128 64 64) [.v128 x, .v128 y] with
  | .v128 r => r
  | _ => 0#128

private theorem b177Ins64Code_eq (x y : BitVec 128) :
    b177Ins64Code x y = simdIns64 x 1 (lane64 y 0) := by
  have hL : b177Ins64Code x y = bvInsertBits 64 64 x y := by
    dsimp only [b177Ins64Code]
    rw [ProofLib.Core.V5.evalCorePureOp_insertLane128]
  rw [hL]
  dsimp only [bvInsertBits, simdIns64,
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64, lane64]
  bv_solve

private def b177PairCode (vLo vHi zTbl : BitVec 128) : BitVec 128 × BitVec 128 :=
  let a := simdZip1_2d vLo vHi
  let b := simdZip2_2d vLo vHi
  let t := hwMontMulFwd8h b zTbl
  let a' := simdAdd8h t a
  let b' := simdSub8h a t
  (b177Ins64Code (a' ||| a') b', simdZip2_2d a' b')

private theorem b177PairCode_eq (vLo vHi zTbl : BitVec 128) :
    b177PairCode vLo vHi zTbl = hwFwdLayer4Pair vLo vHi zTbl := by
  dsimp only [b177PairCode, hwFwdLayer4Pair]
  rw [BitVec.or_self, b177Ins64Code_eq]

private def b177ZetaCode (c : Nat) : BitVec 128 :=
  let w := match Val.decodeLE .w32 ((zetaAtom.bytes.drop (64 + 4 * c)).take 4) with
           | .int .w32 x => x | _ => 0#32
  simdTbl16b (BitVec.zeroExtend 128 w) 0x03020302030203020100010001000100#128

private theorem b177ZetaCode_eq (c : Fin 16) : b177ZetaCode c.val = hwZetaTblFwd4 c.val := by
  fin_cases c <;> decide

private def b179ZetaCode (c : Nat) : BitVec 128 :=
  let w := match Val.decodeLE .w64 ((zetaAtom.bytes.drop (128 + 8 * c)).take 8) with
           | .int .w64 x => x | _ => 0#64
  simdTbl16b (BitVec.zeroExtend 128 w) 0x07060706030203020504050401000100#128

private theorem b179ZetaCode_eq (c : Fin 16) : b179ZetaCode c.val = hwZetaTblFwd2 c.val := by
  fin_cases c <;> decide

private def b177LoopArgs (ab0 x24 ivNext prfPtr : BitVec 64) (c : Nat) : List SymVal :=
  [ .val (.int .w64 20159#64), .ptr 0 0, .val (.int .w64 ivNext),
    .val (.int .w64 8800#64), .ptr 1 0, .val (.int .w64 (ab0 + 2384#64)),
    .val (.int .w64 64855#64), .val (.int .w64 x24), .val (.int .w64 1017#64),
    .val (.int .w64 732#64), .val (.int .w64 (ab0 + 25504#64)), .ptr 0 16,
    .val (.int .w64 37463#64), .val (.int .w64 24313#64), .val (.int .w64 55004#64),
    .val (.int .w64 39294#64), .val (.v128 (dup8x16 3329#16)),
    .val (.v128 0x03020302030203020100010001000100#128),
    .ptr 0 (16 + 32 * c),
    .val (.int .w64 63994#64), .val (.int .w64 18426#64), .val (.int .w64 411#64),
    .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 49373#64),
    .val (.int .w64 63965#64), .val (.int .w64 62209#64),
    .val (.int .w64 (BitVec.ofNat 64 (4 * c))),
    .val (.int .w64 prfPtr), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
    .val (.int .w64 608#64) ]

private def b178ExitArgs (ab0 x24 ivNext prfPtr : BitVec 64) : List SymVal :=
  [ .val (.int .w64 20159#64), .ptr 0 0, .val (.int .w64 ivNext),
    .val (.int .w64 8800#64), .ptr 1 0, .val (.int .w64 (ab0 + 2384#64)),
    .val (.int .w64 64855#64), .val (.int .w64 x24), .val (.int .w64 1017#64),
    .val (.int .w64 732#64), .val (.int .w64 (ab0 + 25504#64)),
    .val (.v128 (dup8x16 62209#16)), .ptr 0 16,
    .val (.int .w64 37463#64), .val (.int .w64 24313#64), .val (.int .w64 55004#64),
    .val (.int .w64 39294#64), .val (.v128 (dup8x16 3329#16)),
    .val (.int .w64 63994#64), .val (.int .w64 18426#64), .val (.int .w64 411#64),
    .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 49373#64),
    .val (.int .w64 63965#64), .val (.int .w64 62209#64),
    .val (.int .w64 prfPtr), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
    .val (.int .w64 608#64) ]

private def b178WorkArgs (ab0 sHatIPtr zetaPtr x24 ivNext sHat16Ptr prfPtr : BitVec 64) : List SymVal :=
  [ .val (.int .w64 20159#64), .val (.int .w64 sHatIPtr), .val (.int .w64 ivNext),
    .val (.int .w64 8800#64), .val (.int .w64 zetaPtr), .val (.int .w64 (ab0 + 2384#64)),
    .val (.int .w64 64855#64), .val (.int .w64 x24), .val (.int .w64 1017#64),
    .val (.int .w64 732#64), .val (.int .w64 (ab0 + 25504#64)),
    .val (.v128 (dup8x16 62209#16)), .val (.int .w64 sHat16Ptr),
    .val (.int .w64 37463#64), .val (.int .w64 24313#64), .val (.int .w64 55004#64),
    .val (.int .w64 39294#64), .val (.v128 (dup8x16 3329#16)),
    .val (.int .w64 63994#64), .val (.int .w64 18426#64), .val (.int .w64 411#64),
    .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 49373#64),
    .val (.int .w64 63965#64), .val (.int .w64 62209#64),
    .val (.int .w64 prfPtr), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
    .val (.int .w64 608#64) ]

private def b179WorkArgs (ab0 sHatIPtr zetaPtr x24 ivNext sHat16Ptr prfPtr : BitVec 64) : List SymVal :=
  [ .val (.int .w64 20159#64), .val (.int .w64 sHatIPtr), .val (.int .w64 ivNext),
    .val (.int .w64 8800#64), .val (.int .w64 zetaPtr), .val (.int .w64 (ab0 + 2384#64)),
    .val (.int .w64 64855#64), .val (.int .w64 x24), .val (.int .w64 1017#64),
    .val (.int .w64 732#64), .val (.int .w64 (ab0 + 25504#64)),
    .val (.v128 (dup8x16 62209#16)), .val (.int .w64 sHat16Ptr),
    .val (.int .w64 37463#64), .val (.int .w64 24313#64), .val (.int .w64 55004#64),
    .val (.int .w64 39294#64), .val (.v128 (dup8x16 3329#16)),
    .val (.v128 0x07060706030203020504050401000100#128), .val (.int .w64 0#64),
    .val (.int .w64 63994#64), .val (.int .w64 18426#64), .val (.int .w64 411#64),
    .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 49373#64),
    .val (.int .w64 63965#64), .val (.int .w64 62209#64), .val (.int .w64 sHat16Ptr),
    .val (.int .w64 prfPtr), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
    .val (.int .w64 608#64) ]

private def b179LoopArgs (ab0 x24 ivNext prfPtr : BitVec 64) (c : Nat) : List SymVal :=
  [ .val (.int .w64 20159#64), .ptr 0 0, .val (.int .w64 ivNext),
    .val (.int .w64 8800#64), .ptr 1 0, .val (.int .w64 (ab0 + 2384#64)),
    .val (.int .w64 64855#64), .val (.int .w64 x24), .val (.int .w64 1017#64),
    .val (.int .w64 732#64), .val (.int .w64 (ab0 + 25504#64)),
    .val (.v128 (dup8x16 62209#16)), .ptr 0 16,
    .val (.int .w64 37463#64), .val (.int .w64 24313#64), .val (.int .w64 55004#64),
    .val (.int .w64 39294#64), .val (.v128 (dup8x16 3329#16)),
    .val (.v128 0x07060706030203020504050401000100#128),
    .val (.int .w64 (BitVec.ofNat 64 (8 * c))),
    .val (.int .w64 63994#64), .val (.int .w64 18426#64), .val (.int .w64 411#64),
    .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 49373#64),
    .val (.int .w64 63965#64), .val (.int .w64 62209#64), .ptr 0 (16 + 32 * c),
    .val (.int .w64 prfPtr), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
    .val (.int .w64 608#64) ]

private def b180ExitArgs (ab0 x24 ivNext prfPtr : BitVec 64) : List SymVal :=
  [ .val (.int .w64 20159#64), .ptr 0 0, .val (.int .w64 ivNext),
    .val (.int .w64 8800#64), .ptr 1 0, .val (.int .w64 (ab0 + 2384#64)),
    .val (.int .w64 64855#64), .val (.int .w64 x24), .val (.int .w64 1017#64),
    .val (.int .w64 732#64), .val (.int .w64 (ab0 + 25504#64)), .ptr 0 16,
    .val (.int .w64 37463#64), .val (.int .w64 24313#64), .val (.int .w64 55004#64),
    .val (.int .w64 39294#64), .val (.int .w64 63994#64), .val (.int .w64 18426#64),
    .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
    .val (.int .w64 49373#64), .val (.int .w64 63965#64), .val (.int .w64 62209#64),
    .val (.int .w64 prfPtr), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
    .val (.int .w64 608#64) ]

private theorem step_b177_iter_ok (ab0 sHatIPtr zetaPtr x24 ivNext prfPtr : BitVec 64)
    (dqZeta : Dfrac) (sHatF : Nat → BitVec 128) (c : Fin 16) :
    let pair := b177PairCode (sHatF (2 * c.val)) (sHatF (2 * c.val + 1)) (b177ZetaCode c.val)
    stepKgBlockCondBr mlkemV5KyberKg_l1 emptySymMap emptyAllocaMap 177
      (b177LoopArgs ab0 x24 ivNext prfPtr c.val)
      [ { base := sHatIPtr, len := 512, chunk16 := some sHatF },
        { base := zetaPtr, len := 256, dq := dqZeta, constBytes := some zetaAtom.bytes } ] =
    some (c.val != 15, 177, b177LoopArgs ab0 x24 ivNext prfPtr (c.val + 1),
      178, b178ExitArgs ab0 x24 ivNext prfPtr,
      [ { base := sHatIPtr, len := 512, chunk16 := some sHatF,
          cache16 := [(32 * c.val + 16, pair.2), (32 * c.val, pair.1)] },
        { base := zetaPtr, len := 256, dq := dqZeta, constBytes := some zetaAtom.bytes } ]) := by
  fin_cases c <;> rfl

private theorem step_b178_ok (ab0 sHatIPtr zetaPtr x24 ivNext sHat16Ptr prfPtr : BitVec 64)
    (workF : Nat → BitVec 128) :
    let workCache := [(1632, 0x07060706030203020504050401000100#128)]
    stepKgBlockBr mlkemV5KyberKg_l1 emptySymMap cbdAllocaMap 178
      (b178WorkArgs ab0 sHatIPtr zetaPtr x24 ivNext sHat16Ptr prfPtr)
      [ { base := ab0, len := 2896, chunk16 := some workF, cache16 := workCache } ] =
    some (179, b179WorkArgs ab0 sHatIPtr zetaPtr x24 ivNext sHat16Ptr prfPtr,
      [ { base := ab0, len := 2896, chunk16 := some workF, cache16 := workCache } ]) := rfl

private theorem step_b179_iter_ok (ab0 sHatIPtr zetaPtr x24 ivNext prfPtr : BitVec 64)
    (dqZeta : Dfrac) (sHatF : Nat → BitVec 128) (c : Fin 16) :
    let pair := hwFwdLayer2Pair (sHatF (2 * c.val)) (sHatF (2 * c.val + 1)) (b179ZetaCode c.val)
    stepKgBlockCondBr mlkemV5KyberKg_l1 emptySymMap emptyAllocaMap 179
      (b179LoopArgs ab0 x24 ivNext prfPtr c.val)
      [ { base := sHatIPtr, len := 512, chunk16 := some sHatF },
        { base := zetaPtr, len := 256, dq := dqZeta, constBytes := some zetaAtom.bytes } ] =
    some (c.val != 15, 179, b179LoopArgs ab0 x24 ivNext prfPtr (c.val + 1),
      180, b180ExitArgs ab0 x24 ivNext prfPtr,
      [ { base := sHatIPtr, len := 512, chunk16 := some sHatF,
          cache16 := [(32 * c.val + 16, pair.2), (32 * c.val, pair.1)] },
        { base := zetaPtr, len := 256, dq := dqZeta, constBytes := some zetaAtom.bytes } ]) := by
  fin_cases c <;> rfl

/-! ## 8. Barrett Reduction + Store (`b180..b182`), Outer Loop, & Main Theorem -/

private theorem dup8x16_1024_eq :
    dup8x16 1024#16 = 0x04000400040004000400040004000400#128 := by decide
private theorem dup8x16_f2ff_eq :
    dup8x16 0xf2ff#16 = 0xf2fff2fff2fff2fff2fff2fff2fff2ff#128 := by decide

private def barrettCode8h (v : BitVec 128) : BitVec 128 :=
  simdMla8h v
    (simdSshr8h (simdAdd8h (simdSqdmulh8h v (dup8x16 20159#16))
      0x04000400040004000400040004000400#128) 11)
    0xf2fff2fff2fff2fff2fff2fff2fff2ff#128

private theorem barrettCode8h_eq (v : BitVec 128) : barrettCode8h v = hwBarrett8h v := by
  dsimp only [barrettCode8h, hwBarrett8h]
  rw [dup8x16_1024_eq, dup8x16_f2ff_eq]

private def b180BarrettArgs (ab0 zetaPtr x24 ivNext sHat16Ptr prfPtr : BitVec 64) : List SymVal :=
  [ .val (.int .w64 20159#64), .ptr 0 0, .val (.int .w64 ivNext),
    .val (.int .w64 8800#64), .val (.int .w64 zetaPtr), .val (.int .w64 (ab0 + 2384#64)),
    .val (.int .w64 64855#64), .val (.int .w64 x24), .val (.int .w64 1017#64),
    .val (.int .w64 732#64), .val (.int .w64 (ab0 + 25504#64)), .val (.int .w64 sHat16Ptr),
    .val (.int .w64 37463#64), .val (.int .w64 24313#64), .val (.int .w64 55004#64),
    .val (.int .w64 39294#64), .val (.int .w64 63994#64), .val (.int .w64 18426#64),
    .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
    .val (.int .w64 49373#64), .val (.int .w64 63965#64), .val (.int .w64 62209#64),
    .val (.int .w64 prfPtr), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
    .val (.int .w64 608#64) ]

private def b157NextArgs (ab0 zetaPtr x24 ivNext sHat16Ptr prfPtr : BitVec 64) : List SymVal :=
  [ .val (.int .w64 20159#64), .val (.int .w64 ivNext), .val (.int .w64 8800#64),
    .val (.int .w64 zetaPtr), .val (.int .w64 (ab0 + 2384#64)), .val (.int .w64 64855#64),
    .val (.int .w64 x24), .val (.int .w64 1017#64), .val (.int .w64 732#64),
    .val (.int .w64 (ab0 + 25504#64)), .val (.int .w64 (sHat16Ptr + 512#64)),
    .val (.int .w64 37463#64), .val (.int .w64 24313#64), .val (.int .w64 55004#64),
    .val (.int .w64 39294#64), .val (.int .w64 63994#64), .val (.int .w64 18426#64),
    .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
    .val (.int .w64 49373#64), .val (.int .w64 63965#64), .val (.int .w64 62209#64),
    .val (.int .w64 (prfPtr + 128#64)), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
    .val (.int .w64 608#64) ]

private def b183ExitArgs (ab0 zetaPtr x24 : BitVec 64) : List SymVal :=
  [ .val (.int .w64 zetaPtr), .val (.int .w64 x24), .val (.int .w64 (ab0 + 25504#64)) ]

private def step_b180_to_b182_prop (ab0 sHatIPtr zetaPtr x24 sHat16Ptr prfPtr : BitVec 64)
    (sHatF : Nat → BitVec 128) (i : Fin 4) : Prop :=
  let ivNext : BitVec 64 := BitVec.ofNat 64 (i.val + 1)
  ∃ sargs182 sbufs182 cacheEnd,
    runKgBrChain mlkemV5KyberKg_l1 emptySymMap emptyAllocaMap 2 180
      (b180BarrettArgs ab0 zetaPtr x24 ivNext sHat16Ptr prfPtr)
      [ { base := sHatIPtr, len := 512, chunk16 := some sHatF } ] =
    some (182, sargs182, sbufs182) ∧
    stepKgBlockCondBr mlkemV5KyberKg_l1 emptySymMap emptyAllocaMap 182 sargs182 sbufs182 =
    some (i.val != 3, 157, b157NextArgs ab0 zetaPtr x24 ivNext sHat16Ptr prfPtr,
      183, b183ExitArgs ab0 zetaPtr x24,
      [ { base := sHatIPtr, len := 512, chunk16 := some sHatF, cache16 := cacheEnd } ]) ∧
    (List.ofFn (fun k : Fin 32 => lookupNat cacheEnd (16 * k.val)) =
     List.ofFn (fun k : Fin 32 => some (barrettCode8h (sHatF k.val))))

private theorem step_b180_to_b182_ok_0 (ab0 sHatIPtr zetaPtr x24 sHat16Ptr prfPtr : BitVec 64)
    (sHatF : Nat → BitVec 128) :
    step_b180_to_b182_prop ab0 sHatIPtr zetaPtr x24 sHat16Ptr prfPtr sHatF 0 :=
  ⟨_, _, _, rfl, rfl, rfl⟩

private theorem step_b180_to_b182_ok_1 (ab0 sHatIPtr zetaPtr x24 sHat16Ptr prfPtr : BitVec 64)
    (sHatF : Nat → BitVec 128) :
    step_b180_to_b182_prop ab0 sHatIPtr zetaPtr x24 sHat16Ptr prfPtr sHatF 1 :=
  ⟨_, _, _, rfl, rfl, rfl⟩

private theorem step_b180_to_b182_ok_2 (ab0 sHatIPtr zetaPtr x24 sHat16Ptr prfPtr : BitVec 64)
    (sHatF : Nat → BitVec 128) :
    step_b180_to_b182_prop ab0 sHatIPtr zetaPtr x24 sHat16Ptr prfPtr sHatF 2 :=
  ⟨_, _, _, rfl, rfl, rfl⟩

private theorem step_b180_to_b182_ok_3 (ab0 sHatIPtr zetaPtr x24 sHat16Ptr prfPtr : BitVec 64)
    (sHatF : Nat → BitVec 128) :
    step_b180_to_b182_prop ab0 sHatIPtr zetaPtr x24 sHat16Ptr prfPtr sHatF 3 :=
  ⟨_, _, _, rfl, rfl, rfl⟩

private theorem step_b180_to_b182_ok (ab0 sHatIPtr zetaPtr x24 sHat16Ptr prfPtr : BitVec 64)
    (sHatF : Nat → BitVec 128) (i : Fin 4) :
    step_b180_to_b182_prop ab0 sHatIPtr zetaPtr x24 sHat16Ptr prfPtr sHatF i := by
  fin_cases i
  · exact step_b180_to_b182_ok_0 ab0 sHatIPtr zetaPtr x24 sHat16Ptr prfPtr sHatF
  · exact step_b180_to_b182_ok_1 ab0 sHatIPtr zetaPtr x24 sHat16Ptr prfPtr sHatF
  · exact step_b180_to_b182_ok_2 ab0 sHatIPtr zetaPtr x24 sHat16Ptr prfPtr sHatF
  · exact step_b180_to_b182_ok_3 ab0 sHatIPtr zetaPtr x24 sHat16Ptr prfPtr sHatF

/-! ## 8b. Stage Composition, Outer 4-Poly Loop, & Main Theorem `kyberKgV5_noiseS_ok` -/

private theorem ptsTo_split_at_eq {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (n : Nat) (hn : n ≤ bs.length) (hB : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take n) ∗ ptsTo (base + BitVec.ofNat 64 n) dq (bs.drop n)) :=
  ptsTo_split_at base dq bs n hn hB

private theorem interpBufMem_cons_eq (c : BufCell) (cs : BufMem) :
    interpBufMem arm64V4Arch.logic (c :: cs) = (interpBufCell arm64V4Arch.logic c ∗ interpBufMem arm64V4Arch.logic cs) := rfl

private theorem interpBufMem_nil_eq :
    interpBufMem arm64V4Arch.logic [] = emp := rfl

private theorem interpBufCell_init_eq (a : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    interpBufCell arm64V4Arch.logic (.init a dq bs) = ptsTo a dq bs := rfl

private theorem leBytes128_inj {a b : BitVec 128} (h : leBytes128 a = leBytes128 b) : a = b := by
  have h1 := congrArg (Val.decodeLE .w128) h
  rw [decodeLE_w128_leBytes128, decodeLE_w128_leBytes128] at h1
  exact Val.v128.inj h1

private theorem lookupNat_cons_self {α : Type} (k : Nat) (v : α) (rest : List (Nat × α)) :
    lookupNat ((k, v) :: rest) k = some v := by
  simp only [lookupNat, Nat.beq_refl, ↓reduceIte]

private theorem lookupNat_cons_ne {α : Type} {k1 k2 : Nat} (hne : k1 ≠ k2) (v : α) (rest : List (Nat × α)) :
    lookupNat ((k1, v) :: rest) k2 = lookupNat rest k2 := by
  have h : Nat.beq k1 k2 = false := by
    cases hb : Nat.beq k1 k2
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) hne
  simp only [lookupNat, h, Bool.false_eq_true, ↓reduceIte]

private theorem eq_poly32Bytes_of_chunks16 {bs : List (BitVec 8)} {f : Fin 32 → BitVec 128}
    (hLen : bs.length = 512)
    (hCh : ∀ k : Fin 32, (bs.drop (16 * k.val)).take 16 = leBytes128 (f k)) :
    bs = poly32Bytes f := by
  refine List.ext_getElem (by rw [hLen, poly32Bytes_length]) fun b h1 h2 => ?_
  have hb : b < 512 := by omega
  have hL : (poly32Bytes f)[b]'h2 = (poly32Bytes f).getD b 0#8 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rw [hL, Ntt1024FwdBase.getD_poly32Bytes f hb]
  have hC := congrArg (fun l => l.getD (b % 16) 0#8) (hCh ⟨b / 16, by omega⟩)
  have hMod : b % 16 < 16 := by omega
  have hEq : 16 * (b / 16) + b % 16 = b := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
    hMod, ↓reduceIte, hEq, List.getElem?_eq_getElem h1, Option.getD_some] at hC
  exact hC

private theorem arm64WpPromotedBlock_of_bufReaches_jump
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {b : BlockId} {vs : List Val} {rs : RegEnv} {m : BufMem}
    {P : BlockId → List Val → RegEnv → BufMem → Prop}
    (hReach : BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty)
      envCtx.symAddr ab cfg.tlsBase
      (fun out m' => match out with | .jump nb nvs nrs => P nb nvs nrs m' | .ret _ _ => False)
      b vs rs m arm64BufRawSem)
    (hCont : ∀ nb nvs nrs m', P nb nvs nrs m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
          post tailPost nb nvs nrs) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
        post tailPost b vs rs :=
  arm64WpPromotedBlock_of_bufReaches checkMem2Reg_kyberKg_noiseS
    (bufReaches_keptAllocaPlan hReach)
    (fun nb nvs nrs m' hP => hCont nb nvs nrs m' hP)
    (fun _ _ _ hF => False.elim hF)

private theorem symBuf_matches_with_cache16 (base : BitVec 64) (n : Nat) (bs : List (BitVec 8))
    (hLen : bs.length = 16 * n) (hLe : 16 * n ≤ 2 ^ 64)
    (cache : List (Nat × BitVec 128))
    (hCache : ∀ p ∈ cache, p.1 % 16 = 0 ∧ p.1 + 16 ≤ 16 * n ∧
      (bs.drop p.1).take 16 = leBytes128 p.2) :
    SymBuf.Matches
      { base := base, len := 16 * n, dq := .full,
        chunk16 := some (fun k => word128OfBytesLE bs (16 * k)),
        cache16 := cache } (.init base .full bs) := by
  refine ⟨bs, rfl, hLen, hLe, fun _ h => (by cases h), ?_,
    fun _ _ h => (by cases h), fun f k hF _ hLt => ?_⟩
  · intro off v hL
    have hMem : (off, v) ∈ cache := by
      have : ∀ (l : List (Nat × BitVec 128)), lookupNat l off = some v → (off, v) ∈ l := by
        intro l; induction l with
        | nil => intro h; cases h
        | cons p t ih =>
            intro h; simp only [lookupNat] at h
            split_ifs at h with heq
            · cases h; have := Nat.eq_of_beq_eq_true heq; subst this; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih h)
      exact this _ hL
    have ⟨hA, hB, hC⟩ := hCache (off, v) hMem
    refine ⟨hA, hB, ?_⟩
    rwa [← leBytes128_eq_encodeLE]
  · cases hF
    dsimp only at hLt
    rw [← leBytes128_eq_encodeLE]
    exact (AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 16 * k) (by omega)).symm

private theorem kyberKgV5_b164_to_b169_wp_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {zetaPtr x24 iv sHat16Ptr prfPtr : BitVec 64} {rs : RegEnv}
    {workBytes : List (BitVec 8)} {s0 : Vec32}
    (hWorkLen : workBytes.length = 2896)
    (hS0 : ∀ k : Fin 32, (workBytes.drop (2384 + 16 * k.val)).take 16 = leBytes128 (s0.get k))
    (hCont : ∀ (workBytes' : List (BitVec 8)) (_hWL' : workBytes'.length = 2896),
      (∀ p ∈ ntt169LiveSpills (nttCodeStage2 (hwFwdStage1 s0)),
        (workBytes'.drop p.1).take 16 = leBytes128 p.2) →
      (∀ idx (hIdx : idx < 2896), (idx < 1664 ∨ (2032 ≤ idx ∧ idx < 2384)) →
        workBytes'[idx]'(by omega) = workBytes[idx]'(by omega)) →
      (ptsTo (ab 0) .full workBytes' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
          post tailPost 169
          ((b169NttArgs (ab 0) zetaPtr x24 iv sHat16Ptr prfPtr
              (nttCodeStage2 (hwFwdStage1 s0))).map (SymVal.eval (fun _ => ab 0))) rs) :
    (ptsTo (ab 0) .full workBytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
        post tailPost 164 (b164ArgsVal (ab 0) zetaPtr x24 iv sHat16Ptr prfPtr) rs := by
  let workF : Nat → BitVec 128 := fun k => word128OfBytesLE workBytes (16 * k)
  let uCache : List (Nat × BitVec 128) := List.ofFn (fun k : Fin 32 => (2384 + 16 * k.val, s0.get k))
  let s1 := hwFwdStage1 s0
  let s2 := nttCodeStage2 s1
  have hM0 : SymBufsMatch [{ base := ab 0, len := 2896, chunk16 := some workF, cache16 := uCache }]
      [.init (ab 0) .full workBytes] := by
    refine symBufsMatch_cons (symBuf_matches_with_cache16 (ab 0) 181 workBytes hWorkLen (by decide) uCache ?_)
      symBufsMatch_nil
    intro p hp
    simp only [uCache, List.mem_ofFn] at hp
    rcases hp with ⟨k, rfl⟩
    exact ⟨by omega, by omega, hS0 k⟩
  have hSym : ∀ s sv, cbdSymMap s = some sv → sv.eval (fun _ => ab 0) = .int .w64 (envCtx.symAddr s) := by
    intro s sv h; cases h
  have hAlloca : ∀ slot sv, cbdAllocaMap slot = some sv → sv.eval (fun _ => ab 0) = .int .w64 (ab slot) := by
    intro slot sv h; cases slot with
    | zero => cases h; rfl
    | succ _ => cases h
  have hBases : ∀ (i : Nat) (sb : SymBuf), ([{ base := ab 0, len := 2896, chunk16 := some workF, cache16 := uCache }] : List SymBuf)[i]? = some sb →
      sb.base = (fun _ => ab 0) i := by
    intro i sb h; cases i with
    | zero => cases h; rfl
    | succ _ => cases h
  rcases step_b164_to_b165_ok (ab 0) zetaPtr x24 iv sHat16Ptr prfPtr workF s0 with
    ⟨cache166, hRun164, hLive166, hKeys166⟩
  have hB164Eq : (b164NttArgs (ab 0) zetaPtr x24 iv sHat16Ptr prfPtr).map (SymVal.eval (fun _ => ab 0)) =
      b164ArgsVal (ab 0) zetaPtr x24 iv sHat16Ptr prfPtr := rfl
  have hPreEq : (ptsTo (ab 0) .full workBytes ∗ F) =
      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full workBytes] ∗ F) := by
    simp only [interpBufMem_cons_eq, interpBufMem_nil_eq, interpBufCell_init_eq]
    exact AtomSep.Entails.antisymm (by sep_perm) (by sep_perm)
  rw [hPreEq, ← hB164Eq]
  refine arm64WpPromotedBlock_of_bufReaches_jump
    (P := fun nb nvs nrs m' => nb = 169 ∧
      nvs = (b169NttArgs (ab 0) zetaPtr x24 iv sHat16Ptr prfPtr s2).map (SymVal.eval (fun _ => ab 0)) ∧
      nrs = rs ∧
      ∃ (workBytes' : List (BitVec 8)) (_hwLen : workBytes'.length = 2896),
        m' = [.init (ab 0) .full workBytes'] ∧
        (∀ p ∈ ntt169LiveSpills s2, (workBytes'.drop p.1).take 16 = leBytes128 p.2) ∧
        (∀ idx (hIdx : idx < 2896), (idx < 1664 ∨ (2032 ≤ idx ∧ idx < 2384)) →
          workBytes'[idx]'(by omega) = workBytes[idx]'(by omega))) ?_ ?_
  · refine bufReaches_runKgBrChain 2 hBases hSym hAlloca hRun164 hM0 fun m1 hM1 => ?_
    rcases symBufsMatch_cons_elim hM1 with ⟨c1, mR1, rfl, hM1_0, hMR1⟩
    have hN1 := MlKemV5BufSim.symBufsMatch_nil_elim hMR1; subst hN1
    rcases hM1_0 with ⟨w1, rfl, hw1Len, _, _, hCache166, _, hChunk166⟩
    dsimp only at hw1Len hCache166 hChunk166
    have hPres1 : ∀ idx (hIdx : idx < 2896), (idx < 1664 ∨ (2032 ≤ idx ∧ idx < 2384)) →
        w1[idx]'(by omega) = workBytes[idx]'(by omega) := by
      intro idx hIdx hSafe
      have hNone : lookupNat cache166 (16 * (idx / 16)) = none := by
        refine lookupNat_eq_none_of_forall_ne _ _ fun p hp hEq => ?_
        have hIn := List.all_eq_true.mp hKeys166 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hIn
        omega
      have hCh := hChunk166 workF (idx / 16) rfl hNone (by omega)
      rw [← leBytes128_eq_encodeLE,
          AtomSep.Pure.leBytes128_word128OfBytesLE (xs := workBytes) (off := 16 * (idx / 16)) (by omega)] at hCh
      exact getElem_eq_of_chunk16 (by omega) (by omega) hCh
    have hLive1 : ∀ p ∈ ntt166LiveSpills s1, p.1 % 16 = 0 ∧ p.1 + 16 ≤ 2896 ∧
        (w1.drop p.1).take 16 = leBytes128 p.2 := by
      intro p hp
      have hLk : lookupNat cache166 p.1 = some p.2 := by
        dsimp only [s1] at hp
        rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
        have hE := congrArg (fun l => l[j]?) hLive166
        simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq] at hE
        exact hE
      have ⟨hA, hB, hC⟩ := hCache166 p.1 p.2 hLk
      exact ⟨hA, hB, by rwa [← leBytes128_eq_encodeLE] at hC⟩
    let workF1 : Nat → BitVec 128 := fun k => word128OfBytesLE w1 (16 * k)
    have hM1' : SymBufsMatch [{ base := ab 0, len := 2896, chunk16 := some workF1, cache16 := ntt166LiveSpills s1 }]
        [.init (ab 0) .full w1] :=
      symBufsMatch_cons (symBuf_matches_with_cache16 (ab 0) 181 w1 hw1Len (by decide) (ntt166LiveSpills s1) hLive1)
        symBufsMatch_nil
    have hBases1 : ∀ (i : Nat) (sb : SymBuf), ([{ base := ab 0, len := 2896, chunk16 := some workF1, cache16 := ntt166LiveSpills s1 }] : List SymBuf)[i]? = some sb →
        sb.base = (fun _ => ab 0) i := by
      intro i sb h; cases i with | zero => cases h; rfl | succ _ => cases h
    rcases step_b166_to_b168_ok (ab 0) zetaPtr x24 iv sHat16Ptr prfPtr workF1 s1 with
      ⟨cache169, hRun166, hLive169, hKeys169⟩
    refine bufReaches_runKgBrChain 3 hBases1 hSym hAlloca hRun166 hM1' fun m2 hM2 => ?_
    rcases symBufsMatch_cons_elim hM2 with ⟨c2, mR2, rfl, hM2_0, hMR2⟩
    have hN2 := MlKemV5BufSim.symBufsMatch_nil_elim hMR2; subst hN2
    rcases hM2_0 with ⟨w2, rfl, hw2Len, _, _, hCache169, _, hChunk169⟩
    dsimp only at hw2Len hCache169 hChunk169
    refine BufReaches.done _ _ _ _ ⟨rfl, rfl, rfl, w2, hw2Len, rfl, ?_, ?_⟩
    · intro p hp
      dsimp only [s2] at hp
      rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
      have hE := congrArg (fun l => l[j]?) hLive169
      simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq] at hE
      have hC := (hCache169 _ _ hE).2.2
      rwa [← leBytes128_eq_encodeLE] at hC
    · intro idx hIdx hSafe
      have hNone : lookupNat cache169 (16 * (idx / 16)) = none := by
        refine lookupNat_eq_none_of_forall_ne _ _ fun p hp hEq => ?_
        have hIn := List.all_eq_true.mp hKeys169 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hIn
        omega
      have hCh := hChunk169 workF1 (idx / 16) rfl hNone (by omega)
      rw [← leBytes128_eq_encodeLE,
          AtomSep.Pure.leBytes128_word128OfBytesLE (xs := w1) (off := 16 * (idx / 16)) (by omega)] at hCh
      exact (getElem_eq_of_chunk16 (by omega) (by omega) hCh).trans (hPres1 idx hIdx hSafe)
  · intro nb nvs nrs m' hP; rcases hP with ⟨rfl, rfl, rfl, w2, hw2Len, rfl, hLive2, hPres2⟩
    have hPostEq : (interpBufMem arm64V4Arch.logic [.init (ab 0) .full w2] ∗ F) =
        (ptsTo (ab 0) .full w2 ∗ F) := by
      simp only [interpBufMem_cons_eq, interpBufMem_nil_eq, interpBufCell_init_eq]
      exact AtomSep.Entails.antisymm (by sep_perm) (by sep_perm)
    rw [hPostEq]
    exact hCont w2 hw2Len hLive2 hPres2

private theorem kyberKgV5_b169_wp_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {zetaPtr x24 sHat16Ptr prfPtr : BitVec 64} {rs : RegEnv}
    {lowBytes : List (BitVec 8)} (i : Fin 4) {s2 : Vec32}
    (hLowLen : lowBytes.length = 10704)
    (hLive169 : ∀ p ∈ ntt169LiveSpills s2, (lowBytes.drop p.1).take 16 = leBytes128 p.2)
    (hCont : ∀ (lowBytes' : List (BitVec 8)) (_hLL' : lowBytes'.length = 10704),
      (∀ p ∈ ntt170LiveSpills s2, (lowBytes'.drop p.1).take 16 = leBytes128 p.2) →
      (lowBytes'.drop (8656 + 512 * i.val + 256)).take 16 = leBytes128 (nttCodeStage3 s2).v16 →
      (lowBytes'.drop (8656 + 512 * i.val + 272)).take 16 = leBytes128 (nttCodeStage3 s2).v17 →
      (∀ idx (hIdx : idx < 10704),
        (idx < 1664 ∨ (2032 ≤ idx ∧ idx < 8656 + 512 * i.val) ∨ 8656 + 512 * i.val + 512 ≤ idx) →
        lowBytes'[idx]'(by omega) = lowBytes[idx]'(by omega)) →
      (ptsTo (ab 0) .full lowBytes' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
          post tailPost 170
          ((b170NttArgs (ab 0) zetaPtr x24 (BitVec.ofNat 64 i.val + 1#64) sHat16Ptr prfPtr
              (.ptr 0 (8656 + 512 * i.val)) s2).map (SymVal.eval (fun _ => ab 0))) rs) :
    (ptsTo (ab 0) .full lowBytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
        post tailPost 169
        ((b169NttArgs (ab 0) zetaPtr x24 (BitVec.ofNat 64 i.val) sHat16Ptr prfPtr s2).map
          (SymVal.eval (fun _ => ab 0))) rs := by
  let f10704 : Nat → BitVec 128 := fun k => word128OfBytesLE lowBytes (16 * k)
  have hM0 : SymBufsMatch [{ base := ab 0, len := 10704, chunk16 := some f10704, cache16 := ntt169LiveSpills s2 }]
      [.init (ab 0) .full lowBytes] := by
    refine symBufsMatch_cons (symBuf_matches_with_cache16 (ab 0) 669 lowBytes hLowLen (by decide)
      (ntt169LiveSpills s2) ?_) symBufsMatch_nil
    intro p hp
    have hAlign : p.1 % 16 = 0 ∧ p.1 + 16 ≤ 10704 := by
      simp only [ntt169LiveSpills, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
    exact ⟨hAlign.1, hAlign.2, hLive169 p hp⟩
  have hSym : ∀ s sv, cbdSymMap s = some sv → sv.eval (fun _ => ab 0) = .int .w64 (envCtx.symAddr s) := by
    intro s sv h; cases h
  have hAlloca : ∀ slot sv, cbdAllocaMap slot = some sv → sv.eval (fun _ => ab 0) = .int .w64 (ab slot) := by
    intro slot sv h; cases slot with | zero => cases h; rfl | succ _ => cases h
  have hBases : ∀ (j : Nat) (sb : SymBuf), ([{ base := ab 0, len := 10704, chunk16 := some f10704, cache16 := ntt169LiveSpills s2 }] : List SymBuf)[j]? = some sb →
      sb.base = (fun _ => ab 0) j := by
    intro j sb h; cases j with | zero => cases h; rfl | succ _ => cases h
  rcases step_b169_ok (ab 0) zetaPtr x24 sHat16Ptr prfPtr f10704 i s2 with
    ⟨cache170, hStep169, hLive170, hV16, hV17, hKeys170⟩
  have hPreEq : (ptsTo (ab 0) .full lowBytes ∗ F) =
      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full lowBytes] ∗ F) := by
    simp only [interpBufMem_cons_eq, interpBufMem_nil_eq, interpBufCell_init_eq]
    exact AtomSep.Entails.antisymm (by sep_perm) (by sep_perm)
  rw [hPreEq]
  refine arm64WpPromotedBlock_of_bufReaches_jump
    (P := fun nb nvs nrs m' => nb = 170 ∧
      nvs = (b170NttArgs (ab 0) zetaPtr x24 (BitVec.ofNat 64 i.val + 1#64) sHat16Ptr prfPtr
          (.ptr 0 (8656 + 512 * i.val)) s2).map (SymVal.eval (fun _ => ab 0)) ∧
      nrs = rs ∧
      ∃ (lowBytes' : List (BitVec 8)) (_hlLen : lowBytes'.length = 10704),
        m' = [.init (ab 0) .full lowBytes'] ∧
        (∀ p ∈ ntt170LiveSpills s2, (lowBytes'.drop p.1).take 16 = leBytes128 p.2) ∧
        (lowBytes'.drop (8656 + 512 * i.val + 256)).take 16 = leBytes128 (nttCodeStage3 s2).v16 ∧
        (lowBytes'.drop (8656 + 512 * i.val + 272)).take 16 = leBytes128 (nttCodeStage3 s2).v17 ∧
        (∀ idx (hIdx : idx < 10704),
          (idx < 1664 ∨ (2032 ≤ idx ∧ idx < 8656 + 512 * i.val) ∨ 8656 + 512 * i.val + 512 ≤ idx) →
          lowBytes'[idx]'(by omega) = lowBytes[idx]'(by omega))) ?_ ?_
  · have hChain1 : runKgBrChain mlkemV5KyberKg_l1 cbdSymMap cbdAllocaMap 1 169
        (b169NttArgs (ab 0) zetaPtr x24 (BitVec.ofNat 64 i.val) sHat16Ptr prfPtr s2)
        [{ base := ab 0, len := 10704, chunk16 := some f10704, cache16 := ntt169LiveSpills s2 }] =
        some (170,
          b170NttArgs (ab 0) zetaPtr x24 (BitVec.ofNat 64 i.val + 1#64) sHat16Ptr prfPtr
            (.ptr 0 (8656 + 512 * i.val)) s2,
          [{ base := ab 0, len := 10704, chunk16 := some f10704, cache16 := cache170 }]) := by
      simp only [runKgBrChain, hStep169, Option.bind_some]
    refine bufReaches_runKgBrChain 1 hBases hSym hAlloca hChain1 hM0 fun m1 hM1 => ?_
    rcases symBufsMatch_cons_elim hM1 with ⟨c1, mR1, rfl, hM1_0, hMR1⟩
    have hN1 := MlKemV5BufSim.symBufsMatch_nil_elim hMR1; subst hN1
    rcases hM1_0 with ⟨l1, rfl, hl1Len, _, _, hCache170, _, hChunk170⟩
    dsimp only at hl1Len hCache170 hChunk170
    refine BufReaches.done _ _ _ _ ⟨rfl, rfl, rfl, l1, hl1Len, rfl, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
      have hE := congrArg (fun l => l[j]?) hLive170
      simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq] at hE
      have hC := (hCache170 _ _ hE).2.2
      rwa [← leBytes128_eq_encodeLE] at hC
    · have hC := (hCache170 _ _ hV16).2.2; rwa [← leBytes128_eq_encodeLE] at hC
    · have hC := (hCache170 _ _ hV17).2.2; rwa [← leBytes128_eq_encodeLE] at hC
    · intro idx hIdx hSafe
      have hNone : lookupNat cache170 (16 * (idx / 16)) = none := by
        refine lookupNat_eq_none_of_forall_ne _ _ fun p hp hEq => ?_
        have hIn := List.all_eq_true.mp hKeys170 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hIn
        omega
      have hCh := hChunk170 f10704 (idx / 16) rfl hNone (by omega)
      rw [← leBytes128_eq_encodeLE,
          AtomSep.Pure.leBytes128_word128OfBytesLE (xs := lowBytes) (off := 16 * (idx / 16)) (by omega)] at hCh
      exact getElem_eq_of_chunk16 (by omega) (by omega) hCh
  · intro nb nvs nrs m' hP; rcases hP with ⟨rfl, rfl, rfl, l1, hl1Len, rfl, hL170, h16, h17, hPres⟩
    have hPostEq : (interpBufMem arm64V4Arch.logic [.init (ab 0) .full l1] ∗ F) =
        (ptsTo (ab 0) .full l1 ∗ F) := by
      simp only [interpBufMem_cons_eq, interpBufMem_nil_eq, interpBufCell_init_eq]
      exact AtomSep.Entails.antisymm (by sep_perm) (by sep_perm)
    rw [hPostEq]
    exact hCont l1 hl1Len hL170 h16 h17 hPres

private theorem kyberKgV5_b170_to_b177_wp_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {sHatIPtr zetaPtr x24 ivNext sHat16Ptr prfPtr : BitVec 64} {rs : RegEnv}
    {workBytes sHatBytes : List (BitVec 8)} {s2 : Vec32}
    (hWorkLen : workBytes.length = 2896) (hSHatLen : sHatBytes.length = 512)
    (hLive170 : ∀ p ∈ ntt170LiveSpills s2, (workBytes.drop p.1).take 16 = leBytes128 p.2)
    (hCst1648 : (workBytes.drop 1648).take 16 = leBytes128 0x03020302030203020100010001000100#128)
    (hV16 : (sHatBytes.drop 256).take 16 = leBytes128 (nttCodeStage3 s2).v16)
    (hV17 : (sHatBytes.drop 272).take 16 = leBytes128 (nttCodeStage3 s2).v17)
    (hCont : ∀ sHatBytes' : List (BitVec 8),
      sHatBytes'.length = 512 →
      (∀ k : Fin 32, (sHatBytes'.drop (16 * k.val)).take 16 =
        leBytes128 ((nttCodeStage5 (nttCodeStage4 (nttCodeStage3 s2))).get k)) →
      (ptsTo (ab 0) .full workBytes ∗ ptsTo sHatIPtr .full sHatBytes' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
          post tailPost 177
          ((b177NttArgs (ab 0) zetaPtr x24 ivNext sHat16Ptr prfPtr).map
            (SymVal.eval (fun j => if j = 0 then ab 0 else sHatIPtr))) rs) :
    (ptsTo (ab 0) .full workBytes ∗ ptsTo sHatIPtr .full sHatBytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
        post tailPost 170
        ((b170NttArgs (ab 0) zetaPtr x24 ivNext sHat16Ptr prfPtr (.ptr 1 0) s2).map
          (SymVal.eval (fun j => if j = 0 then ab 0 else sHatIPtr))) rs := by
  let s3 := nttCodeStage3 s2
  let s4 := nttCodeStage4 s3
  let s5 := nttCodeStage5 s4
  let bases : Nat → BitVec 64 := fun j => if j = 0 then ab 0 else sHatIPtr
  let workF : Nat → BitVec 128 := fun k => word128OfBytesLE workBytes (16 * k)
  let sHatF : Nat → BitVec 128 := fun k => word128OfBytesLE sHatBytes (16 * k)
  let workCache := ntt170LiveSpills s2 ++ [(1648, 0x03020302030203020100010001000100#128)]
  have hSym : ∀ s sv, cbdSymMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s) := by
    intro s sv h; cases h
  have hAlloca : ∀ slot sv, cbdAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h; cases slot with | zero => cases h; rfl | succ _ => cases h
  have hM0 : SymBufsMatch
      [{ base := ab 0, len := 2896, chunk16 := some workF, cache16 := workCache },
       { base := sHatIPtr, len := 512, chunk16 := some sHatF, cache16 := [(256, s3.v16), (272, s3.v17)] }]
      [.init (ab 0) .full workBytes, .init sHatIPtr .full sHatBytes] := by
    refine symBufsMatch_cons (symBuf_matches_with_cache16 (ab 0) 181 workBytes hWorkLen (by decide) workCache ?_)
      (symBufsMatch_cons (symBuf_matches_with_cache16 sHatIPtr 32 sHatBytes hSHatLen (by decide)
        [(256, s3.v16), (272, s3.v17)] ?_) symBufsMatch_nil)
    · intro p hp
      simp only [workCache, List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · have hAl : p.1 % 16 = 0 ∧ p.1 + 16 ≤ 2896 := by
          simp only [ntt170LiveSpills, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
        exact ⟨hAl.1, hAl.2, hLive170 p hp⟩
      · exact ⟨by decide, by decide, hCst1648⟩
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · dsimp only; exact ⟨by decide, by decide, hV16⟩
      · dsimp only; exact ⟨by decide, by decide, hV17⟩
  have hBases0 : ∀ j sb,
      ([{ base := ab 0, len := 2896, chunk16 := some workF, cache16 := workCache },
        { base := sHatIPtr, len := 512, chunk16 := some sHatF, cache16 := [(256, s3.v16), (272, s3.v17)] }] : List SymBuf)[j]? = some sb →
      sb.base = bases j := by
    intro j sb h; rcases j with _ | _ | j <;> cases h <;> rfl
  rcases step_b170_to_b173_ok (ab 0) sHatIPtr zetaPtr x24 ivNext sHat16Ptr prfPtr workF sHatF s2 with
    ⟨cache4, hRun170, hOut4⟩
  have hPreEq : (ptsTo (ab 0) .full workBytes ∗ ptsTo sHatIPtr .full sHatBytes ∗ F) =
      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full workBytes, .init sHatIPtr .full sHatBytes] ∗ F) := by
    simp only [interpBufMem_cons_eq, interpBufMem_nil_eq, interpBufCell_init_eq]
    exact AtomSep.Entails.antisymm (by sep_perm) (by sep_perm)
  rw [hPreEq]
  refine arm64WpPromotedBlock_of_bufReaches_jump
    (P := fun nb nvs nrs m' => nb = 177 ∧
      nvs = (b177NttArgs (ab 0) zetaPtr x24 ivNext sHat16Ptr prfPtr).map (SymVal.eval bases) ∧
      nrs = rs ∧
      ∃ sHatBytes' : List (BitVec 8),
        m' = [.init (ab 0) .full workBytes, .init sHatIPtr .full sHatBytes'] ∧
        sHatBytes'.length = 512 ∧
        (∀ k : Fin 32, (sHatBytes'.drop (16 * k.val)).take 16 = leBytes128 (s5.get k))) ?_ ?_
  · refine bufReaches_runKgBrChain 4 hBases0 hSym hAlloca hRun170 hM0 fun m1 hM1 => ?_
    rcases symBufsMatch_cons_elim hM1 with ⟨c0, mR1, rfl, hM1_0, hMR1⟩
    rcases symBufsMatch_cons_elim hMR1 with ⟨c1, mR2, rfl, hM1_1, hMR2⟩
    have hN1 := MlKemV5BufSim.symBufsMatch_nil_elim hMR2; subst hN1
    rcases hM1_0 with ⟨w1, rfl, hw1Len, _, _, hCacheW1, _, hChunkW1⟩
    rcases hM1_1 with ⟨sh1, rfl, hsh1Len, _, _, hCache4, _, _⟩
    dsimp only at hw1Len hsh1Len hCacheW1 hChunkW1 hCache4
    have hw1Eq : w1 = workBytes := by
      refine list_eq_of_chunks16 (n := 181) hw1Len hWorkLen fun j hj => ?_
      cases hLk : lookupNat workCache (16 * j) with
      | none =>
          have hC := hChunkW1 workF j rfl hLk (by omega)
          rw [← leBytes128_eq_encodeLE] at hC
          exact hC.trans (AtomSep.Pure.leBytes128_word128OfBytesLE (xs := workBytes) (off := 16 * j) (by omega))
      | some v =>
          have hC := (hCacheW1 (16 * j) v hLk).2.2
          rw [← leBytes128_eq_encodeLE] at hC
          have hMem : (16 * j, v) ∈ workCache := by
            have : ∀ (l : List (Nat × BitVec 128)), lookupNat l (16 * j) = some v → (16 * j, v) ∈ l := by
              intro l; induction l with
              | nil => intro h; cases h
              | cons p t ih =>
                  rcases p with ⟨k0, v0⟩
                  intro h; simp only [lookupNat] at h
                  split_ifs at h with heq
                  · cases h; have := Nat.eq_of_beq_eq_true heq; subst this; exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (ih h)
            exact this _ hLk
          rw [hC]
          simp only [workCache, List.mem_append, List.mem_singleton] at hMem
          rcases hMem with hm | hm
          · exact (hLive170 _ hm).symm
          · rcases Prod.mk.inj hm with ⟨hJ, rfl⟩
            rw [hJ]; exact hCst1648.symm
    subst w1
    let sHatF1 : Nat → BitVec 128 := fun k => word128OfBytesLE sh1 (16 * k)
    let workCache2 := [(1648, 0x03020302030203020100010001000100#128)]
    let s4Cache : List (Nat × BitVec 128) := List.ofFn (fun k : Fin 32 => (16 * k.val, s4.get k))
    have hM1' : SymBufsMatch
        [{ base := ab 0, len := 2896, chunk16 := some workF, cache16 := workCache2 },
         { base := sHatIPtr, len := 512, chunk16 := some sHatF1, cache16 := s4Cache }]
        [.init (ab 0) .full workBytes, .init sHatIPtr .full sh1] := by
      refine symBufsMatch_cons (symBuf_matches_with_cache16 (ab 0) 181 workBytes hWorkLen (by decide) workCache2 ?_)
        (symBufsMatch_cons (symBuf_matches_with_cache16 sHatIPtr 32 sh1 hsh1Len (by decide) s4Cache ?_) symBufsMatch_nil)
      · intro p hp; simp only [workCache2, List.mem_singleton] at hp; subst hp
        exact ⟨by decide, by decide, hCst1648⟩
      · intro p hp; simp only [s4Cache, List.mem_ofFn] at hp; rcases hp with ⟨k, rfl⟩
        have hE := congrArg (fun l => l[k.val]?) hOut4
        simp only [List.getElem?_ofFn, k.isLt, ↓reduceDIte, Option.some.injEq] at hE
        have hC := (hCache4 _ _ hE).2.2
        exact ⟨by omega, by omega, by rwa [← leBytes128_eq_encodeLE] at hC⟩
    have hBases1 : ∀ j sb,
        ([{ base := ab 0, len := 2896, chunk16 := some workF, cache16 := workCache2 },
          { base := sHatIPtr, len := 512, chunk16 := some sHatF1, cache16 := s4Cache }] : List SymBuf)[j]? = some sb →
        sb.base = bases j := by
      intro j sb h; rcases j with _ | _ | j <;> cases h <;> rfl
    rcases step_b174_to_b176_ok (ab 0) sHatIPtr zetaPtr x24 ivNext sHat16Ptr prfPtr workF sHatF1 s4 with
      ⟨cache5, hRun174, hOut5⟩
    refine bufReaches_runKgBrChain 3 hBases1 hSym hAlloca hRun174 hM1' fun m2 hM2 => ?_
    rcases symBufsMatch_cons_elim hM2 with ⟨c0', mR1', rfl, hM2_0, hMR1'⟩
    rcases symBufsMatch_cons_elim hMR1' with ⟨c1', mR2', rfl, hM2_1, hMR2'⟩
    have hN2 := MlKemV5BufSim.symBufsMatch_nil_elim hMR2'; subst hN2
    rcases hM2_0 with ⟨w2, rfl, hw2Len, _, _, hCacheW2, _, hChunkW2⟩
    rcases hM2_1 with ⟨sh2, rfl, hsh2Len, _, _, hCache5, _, _⟩
    dsimp only at hw2Len hsh2Len hCacheW2 hChunkW2 hCache5
    have hw2Eq : w2 = workBytes := by
      refine list_eq_of_chunks16 (n := 181) hw2Len hWorkLen fun j hj => ?_
      by_cases h103 : j = 103
      · subst h103
        have hC := (hCacheW2 1648 0x03020302030203020100010001000100#128 rfl).2.2
        rw [← leBytes128_eq_encodeLE] at hC
        exact hC.trans hCst1648.symm
      · have hLk : lookupNat workCache2 (16 * j) = none := by
          exact lookupNat_cons_ne (by omega) _ []
        have hC := hChunkW2 workF j rfl hLk (by omega)
        rw [← leBytes128_eq_encodeLE] at hC
        exact hC.trans (AtomSep.Pure.leBytes128_word128OfBytesLE (xs := workBytes) (off := 16 * j) (by omega))
    subst w2
    refine BufReaches.done _ _ _ _ ⟨rfl, rfl, rfl, sh2, rfl, hsh2Len, fun k => ?_⟩
    have hC := (hCache5 _ _ (hOut5 k)).2.2
    rwa [← leBytes128_eq_encodeLE] at hC
  · rintro nb nvs nrs m' hP; rcases hP with ⟨rfl, rfl, rfl, sh2, rfl, hsh2Len, hOut5'⟩
    have hPostEq : (interpBufMem arm64V4Arch.logic [.init (ab 0) .full workBytes, .init sHatIPtr .full sh2] ∗ F) =
        (ptsTo (ab 0) .full workBytes ∗ ptsTo sHatIPtr .full sh2 ∗ F) := by
      simp only [interpBufMem_cons_eq, interpBufMem_nil_eq, interpBufCell_init_eq]
      exact AtomSep.Entails.antisymm (by sep_perm) (by sep_perm)
    rw [hPostEq]
    exact hCont sh2 hsh2Len hOut5'

private theorem kyberKgV5_layer4_loop_ok
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    {sHatIPtr zetaPtr x24 ivNext prfPtr : BitVec 64} {dqZeta : Dfrac} {rs : RegEnv}
    (v5 : Fin 32 → BitVec 128) :
    ∀ (rem : Nat) (c : Nat) (hc : c + rem = 16) (sHatBytes : List (BitVec 8)),
      sHatBytes.length = 512 →
      (∀ (j : Nat) (hj : j < c),
        (sHatBytes.drop (32 * j)).take 16 =
          leBytes128 (hwFwdLayer4Pair (v5 ⟨2 * j, by omega⟩) (v5 ⟨2 * j + 1, by omega⟩) (hwZetaTblFwd4 j)).1 ∧
        (sHatBytes.drop (32 * j + 16)).take 16 =
          leBytes128 (hwFwdLayer4Pair (v5 ⟨2 * j, by omega⟩) (v5 ⟨2 * j + 1, by omega⟩) (hwZetaTblFwd4 j)).2) →
      (∀ (k : Fin 32), 2 * c ≤ k.val → (sHatBytes.drop (16 * k.val)).take 16 = leBytes128 (v5 k)) →
      (∀ sHatBytes' : List (BitVec 8),
        sHatBytes'.length = 512 →
        (∀ (j : Nat) (hj : j < 16),
          (sHatBytes'.drop (32 * j)).take 16 =
            leBytes128 (hwFwdLayer4Pair (v5 ⟨2 * j, by omega⟩) (v5 ⟨2 * j + 1, by omega⟩) (hwZetaTblFwd4 j)).1 ∧
          (sHatBytes'.drop (32 * j + 16)).take 16 =
            leBytes128 (hwFwdLayer4Pair (v5 ⟨2 * j, by omega⟩) (v5 ⟨2 * j + 1, by omega⟩) (hwZetaTblFwd4 j)).2) →
        BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 178
          ((b178ExitArgs (ab 0) x24 ivNext prfPtr).map
            (SymVal.eval (fun j => if j = 0 then sHatIPtr else zetaPtr)))
          rs [.init sHatIPtr .full sHatBytes', .init zetaPtr dqZeta zetaAtom.bytes] arm64BufRawSem) →
      (hcLt : c < 16) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 177
        ((b177LoopArgs (ab 0) x24 ivNext prfPtr c).map
          (SymVal.eval (fun j => if j = 0 then sHatIPtr else zetaPtr)))
        rs [.init sHatIPtr .full sHatBytes, .init zetaPtr dqZeta zetaAtom.bytes] arm64BufRawSem := by
  intro rem
  induction rem with
  | zero => intro c hc _ _ _ _ _ hcLt; omega
  | succ rem' ih =>
      intro c hc sHatBytes hLen hDone hTodo hCont hcLt
      let bases : Nat → BitVec 64 := fun j => if j = 0 then sHatIPtr else zetaPtr
      let sHatF : Nat → BitVec 128 := fun k => word128OfBytesLE sHatBytes (16 * k)
      have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := by
        intro s sv h; cases h
      have hAlloca : ∀ slot sv, emptyAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
        intro slot sv h; cases h
      have hBases : ∀ j sb,
          ([{ base := sHatIPtr, len := 512, chunk16 := some sHatF },
            { base := zetaPtr, len := 256, dq := dqZeta, constBytes := some zetaAtom.bytes }] : List SymBuf)[j]? = some sb →
          sb.base = bases j := by
        intro j sb h; rcases j with _ | _ | j <;> cases h <;> rfl
      have hM0 : SymBufsMatch
          [{ base := sHatIPtr, len := 512, chunk16 := some sHatF },
           { base := zetaPtr, len := 256, dq := dqZeta, constBytes := some zetaAtom.bytes }]
          [.init sHatIPtr .full sHatBytes, .init zetaPtr dqZeta zetaAtom.bytes] := by
        refine symBufsMatch_cons (symBuf_chunk16_matches_init sHatIPtr .full 32 sHatBytes hLen (by decide))
          (symBufsMatch_cons ?_ symBufsMatch_nil)
        have hZLen : zetaAtom.bytes.length = 256 := FromSeedDefs.zetaAtom_bytes_len
        have hM := symBuf_const_matches_init zetaPtr dqZeta zetaAtom.bytes (by rw [hZLen]; decide)
        rwa [hZLen] at hM
      have hStep := step_b177_iter_ok (ab 0) sHatIPtr zetaPtr x24 ivNext prfPtr dqZeta sHatF ⟨c, hcLt⟩
      refine bufReaches_of_stepKgBlockCondBr hBases hSym hAlloca hStep hM0 fun m1 hM1 => ?_
      rcases symBufsMatch_cons_elim hM1 with ⟨c0, mR1, rfl, hM1_0, hMR1⟩
      rcases symBufsMatch_cons_elim hMR1 with ⟨c1, mR2, rfl, hM1_1, hMR2⟩
      have hNil := MlKemV5BufSim.symBufsMatch_nil_elim hMR2; subst hNil
      rcases hM1_0 with ⟨sh1, rfl, hsh1Len, _, _, hCache1, _, hChunk1⟩
      rcases hM1_1 with ⟨zb1, rfl, _, _, hZbConst, _, _, _⟩
      dsimp only at hsh1Len hCache1 hChunk1 hZbConst
      have hZbEq : zb1 = zetaAtom.bytes := hZbConst zetaAtom.bytes rfl
      subst zb1
      have hLoEq : sHatF (2 * c) = v5 ⟨2 * c, by omega⟩ := by
        have h := hTodo ⟨2 * c, by omega⟩ (by dsimp only; omega)
        dsimp only [sHatF]
        rw [show 16 * (2 * c) = 16 * (2 * c) from rfl]
        have hW := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := sHatBytes) (off := 16 * (2 * c)) (by omega)
        exact leBytes128_inj (hW.trans h)
      have hHiEq : sHatF (2 * c + 1) = v5 ⟨2 * c + 1, by omega⟩ := by
        have h := hTodo ⟨2 * c + 1, by omega⟩ (by dsimp only; omega)
        dsimp only [sHatF]
        have hW := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := sHatBytes) (off := 16 * (2 * c + 1)) (by omega)
        exact leBytes128_inj (hW.trans h)
      have hPairEq : b177PairCode (sHatF (2 * c)) (sHatF (2 * c + 1)) (b177ZetaCode c) =
          hwFwdLayer4Pair (v5 ⟨2 * c, by omega⟩) (v5 ⟨2 * c + 1, by omega⟩) (hwZetaTblFwd4 c) := by
        rw [hLoEq, hHiEq, b177ZetaCode_eq ⟨c, hcLt⟩, b177PairCode_eq]
      have hOutC0 : (sh1.drop (32 * c)).take 16 =
          leBytes128 (hwFwdLayer4Pair (v5 ⟨2 * c, by omega⟩) (v5 ⟨2 * c + 1, by omega⟩) (hwZetaTblFwd4 c)).1 := by
        have hLk : lookupNat [(32 * c + 16, (b177PairCode (sHatF (2 * c)) (sHatF (2 * c + 1)) (b177ZetaCode c)).2),
            (32 * c, (b177PairCode (sHatF (2 * c)) (sHatF (2 * c + 1)) (b177ZetaCode c)).1)] (32 * c) =
            some (b177PairCode (sHatF (2 * c)) (sHatF (2 * c + 1)) (b177ZetaCode c)).1 := by
          rw [lookupNat_cons_ne (by omega), lookupNat_cons_self]
        have hC := (hCache1 _ _ hLk).2.2
        rw [← leBytes128_eq_encodeLE, hPairEq] at hC; exact hC
      have hOutC1 : (sh1.drop (32 * c + 16)).take 16 =
          leBytes128 (hwFwdLayer4Pair (v5 ⟨2 * c, by omega⟩) (v5 ⟨2 * c + 1, by omega⟩) (hwZetaTblFwd4 c)).2 := by
        have hLk : lookupNat [(32 * c + 16, (b177PairCode (sHatF (2 * c)) (sHatF (2 * c + 1)) (b177ZetaCode c)).2),
            (32 * c, (b177PairCode (sHatF (2 * c)) (sHatF (2 * c + 1)) (b177ZetaCode c)).1)] (32 * c + 16) =
            some (b177PairCode (sHatF (2 * c)) (sHatF (2 * c + 1)) (b177ZetaCode c)).2 :=
          lookupNat_cons_self _ _ _
        have hC := (hCache1 _ _ hLk).2.2
        rw [← leBytes128_eq_encodeLE, hPairEq] at hC; exact hC
      have hKeep : ∀ k : Nat, k < 32 → k ≠ 2 * c → k ≠ 2 * c + 1 →
          (sh1.drop (16 * k)).take 16 = (sHatBytes.drop (16 * k)).take 16 := by
        intro k hk hne0 hne1
        have hLk : lookupNat [(32 * c + 16, (b177PairCode (sHatF (2 * c)) (sHatF (2 * c + 1)) (b177ZetaCode c)).2),
            (32 * c, (b177PairCode (sHatF (2 * c)) (sHatF (2 * c + 1)) (b177ZetaCode c)).1)] (16 * k) = none := by
          rw [lookupNat_cons_ne (by omega), lookupNat_cons_ne (by omega)]; rfl
        have hC := hChunk1 sHatF k rfl hLk (by omega)
        rw [← leBytes128_eq_encodeLE] at hC
        exact hC.trans (AtomSep.Pure.leBytes128_word128OfBytesLE (xs := sHatBytes) (off := 16 * k) (by omega))
      have hDone' : ∀ (j : Nat) (hj : j < c + 1),
          (sh1.drop (32 * j)).take 16 =
            leBytes128 (hwFwdLayer4Pair (v5 ⟨2 * j, by omega⟩) (v5 ⟨2 * j + 1, by omega⟩) (hwZetaTblFwd4 j)).1 ∧
          (sh1.drop (32 * j + 16)).take 16 =
            leBytes128 (hwFwdLayer4Pair (v5 ⟨2 * j, by omega⟩) (v5 ⟨2 * j + 1, by omega⟩) (hwZetaTblFwd4 j)).2 := by
        intro j hj
        by_cases hEq : j = c
        · subst hEq; exact ⟨hOutC0, hOutC1⟩
        · have hlt : j < c := by omega
          constructor
          · rw [show 32 * j = 16 * (2 * j) by omega, hKeep (2 * j) (by omega) (by omega) (by omega),
                show 16 * (2 * j) = 32 * j by omega]
            exact (hDone j hlt).1
          · rw [show 32 * j + 16 = 16 * (2 * j + 1) by omega, hKeep (2 * j + 1) (by omega) (by omega) (by omega),
                show 16 * (2 * j + 1) = 32 * j + 16 by omega]
            exact (hDone j hlt).2
      by_cases hLast : c = 15
      · subst hLast
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact hCont sh1 hsh1Len hDone'
      · have hNe : (c != 15) = true := by simp [bne_iff_ne, hLast]
        simp only [hNe, ↓reduceIte]
        refine ih (c + 1) (by omega) sh1 hsh1Len hDone' (fun k hk => ?_) hCont (by omega)
        rw [hKeep k.val k.isLt (by omega) (by omega)]
        exact hTodo k (by omega)

private theorem kyberKgV5_layer2_loop_ok
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    {sHatIPtr zetaPtr x24 ivNext prfPtr : BitVec 64} {dqZeta : Dfrac} {rs : RegEnv}
    (v6 : Fin 32 → BitVec 128) :
    ∀ (rem : Nat) (c : Nat) (hc : c + rem = 16) (sHatBytes : List (BitVec 8)),
      sHatBytes.length = 512 →
      (∀ (j : Nat) (hj : j < c),
        (sHatBytes.drop (32 * j)).take 16 =
          leBytes128 (hwFwdLayer2Pair (v6 ⟨2 * j, by omega⟩) (v6 ⟨2 * j + 1, by omega⟩) (hwZetaTblFwd2 j)).1 ∧
        (sHatBytes.drop (32 * j + 16)).take 16 =
          leBytes128 (hwFwdLayer2Pair (v6 ⟨2 * j, by omega⟩) (v6 ⟨2 * j + 1, by omega⟩) (hwZetaTblFwd2 j)).2) →
      (∀ (k : Fin 32), 2 * c ≤ k.val → (sHatBytes.drop (16 * k.val)).take 16 = leBytes128 (v6 k)) →
      (∀ sHatBytes' : List (BitVec 8),
        sHatBytes'.length = 512 →
        (∀ (j : Nat) (hj : j < 16),
          (sHatBytes'.drop (32 * j)).take 16 =
            leBytes128 (hwFwdLayer2Pair (v6 ⟨2 * j, by omega⟩) (v6 ⟨2 * j + 1, by omega⟩) (hwZetaTblFwd2 j)).1 ∧
          (sHatBytes'.drop (32 * j + 16)).take 16 =
            leBytes128 (hwFwdLayer2Pair (v6 ⟨2 * j, by omega⟩) (v6 ⟨2 * j + 1, by omega⟩) (hwZetaTblFwd2 j)).2) →
        BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 180
          ((b180ExitArgs (ab 0) x24 ivNext prfPtr).map
            (SymVal.eval (fun j => if j = 0 then sHatIPtr else zetaPtr)))
          rs [.init sHatIPtr .full sHatBytes', .init zetaPtr dqZeta zetaAtom.bytes] arm64BufRawSem) →
      (hcLt : c < 16) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 179
        ((b179LoopArgs (ab 0) x24 ivNext prfPtr c).map
          (SymVal.eval (fun j => if j = 0 then sHatIPtr else zetaPtr)))
        rs [.init sHatIPtr .full sHatBytes, .init zetaPtr dqZeta zetaAtom.bytes] arm64BufRawSem := by
  intro rem
  induction rem with
  | zero => intro c hc _ _ _ _ _ hcLt; omega
  | succ rem' ih =>
      intro c hc sHatBytes hLen hDone hTodo hCont hcLt
      let bases : Nat → BitVec 64 := fun j => if j = 0 then sHatIPtr else zetaPtr
      let sHatF : Nat → BitVec 128 := fun k => word128OfBytesLE sHatBytes (16 * k)
      have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := by
        intro s sv h; cases h
      have hAlloca : ∀ slot sv, emptyAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
        intro slot sv h; cases h
      have hBases : ∀ j sb,
          ([{ base := sHatIPtr, len := 512, chunk16 := some sHatF },
            { base := zetaPtr, len := 256, dq := dqZeta, constBytes := some zetaAtom.bytes }] : List SymBuf)[j]? = some sb →
          sb.base = bases j := by
        intro j sb h; rcases j with _ | _ | j <;> cases h <;> rfl
      have hM0 : SymBufsMatch
          [{ base := sHatIPtr, len := 512, chunk16 := some sHatF },
           { base := zetaPtr, len := 256, dq := dqZeta, constBytes := some zetaAtom.bytes }]
          [.init sHatIPtr .full sHatBytes, .init zetaPtr dqZeta zetaAtom.bytes] := by
        refine symBufsMatch_cons (symBuf_chunk16_matches_init sHatIPtr .full 32 sHatBytes hLen (by decide))
          (symBufsMatch_cons ?_ symBufsMatch_nil)
        have hZLen : zetaAtom.bytes.length = 256 := FromSeedDefs.zetaAtom_bytes_len
        have hM := symBuf_const_matches_init zetaPtr dqZeta zetaAtom.bytes (by rw [hZLen]; decide)
        rwa [hZLen] at hM
      have hStep := step_b179_iter_ok (ab 0) sHatIPtr zetaPtr x24 ivNext prfPtr dqZeta sHatF ⟨c, hcLt⟩
      refine bufReaches_of_stepKgBlockCondBr hBases hSym hAlloca hStep hM0 fun m1 hM1 => ?_
      rcases symBufsMatch_cons_elim hM1 with ⟨c0, mR1, rfl, hM1_0, hMR1⟩
      rcases symBufsMatch_cons_elim hMR1 with ⟨c1, mR2, rfl, hM1_1, hMR2⟩
      have hNil := MlKemV5BufSim.symBufsMatch_nil_elim hMR2; subst hNil
      rcases hM1_0 with ⟨sh1, rfl, hsh1Len, _, _, hCache1, _, hChunk1⟩
      rcases hM1_1 with ⟨zb1, rfl, _, _, hZbConst, _, _, _⟩
      dsimp only at hsh1Len hCache1 hChunk1 hZbConst
      have hZbEq : zb1 = zetaAtom.bytes := hZbConst zetaAtom.bytes rfl
      subst zb1
      have hLoEq : sHatF (2 * c) = v6 ⟨2 * c, by omega⟩ := by
        have h := hTodo ⟨2 * c, by omega⟩ (by dsimp only; omega)
        have hW := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := sHatBytes) (off := 16 * (2 * c)) (by omega)
        exact leBytes128_inj (hW.trans h)
      have hHiEq : sHatF (2 * c + 1) = v6 ⟨2 * c + 1, by omega⟩ := by
        have h := hTodo ⟨2 * c + 1, by omega⟩ (by dsimp only; omega)
        have hW := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := sHatBytes) (off := 16 * (2 * c + 1)) (by omega)
        exact leBytes128_inj (hW.trans h)
      have hPairEq : hwFwdLayer2Pair (sHatF (2 * c)) (sHatF (2 * c + 1)) (b179ZetaCode c) =
          hwFwdLayer2Pair (v6 ⟨2 * c, by omega⟩) (v6 ⟨2 * c + 1, by omega⟩) (hwZetaTblFwd2 c) := by
        rw [hLoEq, hHiEq, b179ZetaCode_eq ⟨c, hcLt⟩]
      have hOutC0 : (sh1.drop (32 * c)).take 16 =
          leBytes128 (hwFwdLayer2Pair (v6 ⟨2 * c, by omega⟩) (v6 ⟨2 * c + 1, by omega⟩) (hwZetaTblFwd2 c)).1 := by
        have hLk : lookupNat [(32 * c + 16, (hwFwdLayer2Pair (sHatF (2 * c)) (sHatF (2 * c + 1)) (b179ZetaCode c)).2),
            (32 * c, (hwFwdLayer2Pair (sHatF (2 * c)) (sHatF (2 * c + 1)) (b179ZetaCode c)).1)] (32 * c) =
            some (hwFwdLayer2Pair (sHatF (2 * c)) (sHatF (2 * c + 1)) (b179ZetaCode c)).1 := by
          rw [lookupNat_cons_ne (by omega), lookupNat_cons_self]
        have hC := (hCache1 _ _ hLk).2.2
        rw [← leBytes128_eq_encodeLE, hPairEq] at hC; exact hC
      have hOutC1 : (sh1.drop (32 * c + 16)).take 16 =
          leBytes128 (hwFwdLayer2Pair (v6 ⟨2 * c, by omega⟩) (v6 ⟨2 * c + 1, by omega⟩) (hwZetaTblFwd2 c)).2 := by
        have hLk : lookupNat [(32 * c + 16, (hwFwdLayer2Pair (sHatF (2 * c)) (sHatF (2 * c + 1)) (b179ZetaCode c)).2),
            (32 * c, (hwFwdLayer2Pair (sHatF (2 * c)) (sHatF (2 * c + 1)) (b179ZetaCode c)).1)] (32 * c + 16) =
            some (hwFwdLayer2Pair (sHatF (2 * c)) (sHatF (2 * c + 1)) (b179ZetaCode c)).2 :=
          lookupNat_cons_self _ _ _
        have hC := (hCache1 _ _ hLk).2.2
        rw [← leBytes128_eq_encodeLE, hPairEq] at hC; exact hC
      have hKeep : ∀ k : Nat, k < 32 → k ≠ 2 * c → k ≠ 2 * c + 1 →
          (sh1.drop (16 * k)).take 16 = (sHatBytes.drop (16 * k)).take 16 := by
        intro k hk hne0 hne1
        have hLk : lookupNat [(32 * c + 16, (hwFwdLayer2Pair (sHatF (2 * c)) (sHatF (2 * c + 1)) (b179ZetaCode c)).2),
            (32 * c, (hwFwdLayer2Pair (sHatF (2 * c)) (sHatF (2 * c + 1)) (b179ZetaCode c)).1)] (16 * k) = none := by
          rw [lookupNat_cons_ne (by omega), lookupNat_cons_ne (by omega)]; rfl
        have hC := hChunk1 sHatF k rfl hLk (by omega)
        rw [← leBytes128_eq_encodeLE] at hC
        exact hC.trans (AtomSep.Pure.leBytes128_word128OfBytesLE (xs := sHatBytes) (off := 16 * k) (by omega))
      have hDone' : ∀ (j : Nat) (hj : j < c + 1),
          (sh1.drop (32 * j)).take 16 =
            leBytes128 (hwFwdLayer2Pair (v6 ⟨2 * j, by omega⟩) (v6 ⟨2 * j + 1, by omega⟩) (hwZetaTblFwd2 j)).1 ∧
          (sh1.drop (32 * j + 16)).take 16 =
            leBytes128 (hwFwdLayer2Pair (v6 ⟨2 * j, by omega⟩) (v6 ⟨2 * j + 1, by omega⟩) (hwZetaTblFwd2 j)).2 := by
        intro j hj
        by_cases hEq : j = c
        · subst hEq; exact ⟨hOutC0, hOutC1⟩
        · have hlt : j < c := by omega
          constructor
          · rw [show 32 * j = 16 * (2 * j) by omega, hKeep (2 * j) (by omega) (by omega) (by omega),
                show 16 * (2 * j) = 32 * j by omega]
            exact (hDone j hlt).1
          · rw [show 32 * j + 16 = 16 * (2 * j + 1) by omega, hKeep (2 * j + 1) (by omega) (by omega) (by omega),
                show 16 * (2 * j + 1) = 32 * j + 16 by omega]
            exact (hDone j hlt).2
      by_cases hLast : c = 15
      · subst hLast
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact hCont sh1 hsh1Len hDone'
      · have hNe : (c != 15) = true := by simp [bne_iff_ne, hLast]
        simp only [hNe, ↓reduceIte]
        refine ih (c + 1) (by omega) sh1 hsh1Len hDone' (fun k hk => ?_) hCont (by omega)
        rw [hKeep k.val k.isLt (by omega) (by omega)]
        exact hTodo k (by omega)

private theorem kyberKgV5_barrett_wp_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {sHatIPtr zetaPtr x24 sHat16Ptr prfPtr : BitVec 64} {rs : RegEnv}
    {sHatBytes : List (BitVec 8)} (i : Fin 4) (v7 : Fin 32 → BitVec 128)
    (hLen : sHatBytes.length = 512)
    (hV7 : ∀ k : Fin 32, (sHatBytes.drop (16 * k.val)).take 16 = leBytes128 (v7 k))
    (hCont : ∀ sHatBytes' : List (BitVec 8),
      sHatBytes' = poly32Bytes (hwStage8Barrett (Vec32.ofFn v7)).get →
      (ptsTo sHatIPtr .full sHatBytes' ∗ F) ⊢
        if i.val ≠ 3 then
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
            post tailPost 157
            ((b157NextArgs (ab 0) zetaPtr x24 (BitVec.ofNat 64 (i.val + 1)) sHat16Ptr prfPtr).map
              (SymVal.eval (fun _ => sHatIPtr))) rs
        else
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
            post tailPost 183 [.int .w64 zetaPtr, .int .w64 x24, .int .w64 (ab 0 + 25504#64)] rs) :
    (ptsTo sHatIPtr .full sHatBytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
        post tailPost 180
        ((b180BarrettArgs (ab 0) zetaPtr x24 (BitVec.ofNat 64 (i.val + 1)) sHat16Ptr prfPtr).map
          (SymVal.eval (fun _ => sHatIPtr))) rs := by
  let sHatF : Nat → BitVec 128 := fun k => word128OfBytesLE sHatBytes (16 * k)
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval (fun _ => sHatIPtr) = .int .w64 (envCtx.symAddr s) := by
    intro s sv h; cases h
  have hAlloca : ∀ slot sv, emptyAllocaMap slot = some sv → sv.eval (fun _ => sHatIPtr) = .int .w64 (ab slot) := by
    intro slot sv h; cases h
  have hBases : ∀ (j : Nat) (sb : SymBuf), ([{ base := sHatIPtr, len := 512, chunk16 := some sHatF }] : List SymBuf)[j]? = some sb →
      sb.base = (fun _ => sHatIPtr) j := by
    intro j sb h; cases j with | zero => cases h; rfl | succ _ => cases h
  have hM0 : SymBufsMatch [{ base := sHatIPtr, len := 512, chunk16 := some sHatF }]
      [.init sHatIPtr .full sHatBytes] :=
    symBufsMatch_cons (symBuf_chunk16_matches_init sHatIPtr .full 32 sHatBytes hLen (by decide)) symBufsMatch_nil
  rcases step_b180_to_b182_ok (ab 0) sHatIPtr zetaPtr x24 sHat16Ptr prfPtr sHatF i with
    ⟨sargs182, sbufs182, cacheEnd, hRun180, hStep182, hOutEnd⟩
  have hPreEq : (ptsTo sHatIPtr .full sHatBytes ∗ F) =
      (interpBufMem arm64V4Arch.logic [.init sHatIPtr .full sHatBytes] ∗ F) := by
    simp only [interpBufMem_cons_eq, interpBufMem_nil_eq, interpBufCell_init_eq]
    exact AtomSep.Entails.antisymm (by sep_perm) (by sep_perm)
  rw [hPreEq]
  refine arm64WpPromotedBlock_of_bufReaches_jump
    (P := fun nb nvs nrs m' =>
      nrs = rs ∧
      ∃ sHatBytes' : List (BitVec 8),
        m' = [.init sHatIPtr .full sHatBytes'] ∧
        sHatBytes' = poly32Bytes (hwStage8Barrett (Vec32.ofFn v7)).get ∧
        if i.val ≠ 3 then
          nb = 157 ∧ nvs = (b157NextArgs (ab 0) zetaPtr x24 (BitVec.ofNat 64 (i.val + 1)) sHat16Ptr prfPtr).map
            (SymVal.eval (fun _ => sHatIPtr))
        else
          nb = 183 ∧ nvs = [.int .w64 zetaPtr, .int .w64 x24, .int .w64 (ab 0 + 25504#64)]) ?_ ?_
  · refine bufReaches_runKgBrChain 2 hBases hSym hAlloca hRun180 hM0 fun m1 hM1 => ?_
    have hBases1 : ∀ (j : Nat) (sb : SymBuf), sbufs182[j]? = some sb → sb.base = (fun _ => sHatIPtr) j := by
      clear hM1
      dsimp only [runKgBrChain] at hRun180
      simp only [Option.bind_eq_some_iff] at hRun180
      rcases hRun180 with ⟨⟨_, _, s1⟩, hS1, ⟨_, _, s2⟩, hS2, hEq⟩; cases hEq
      have hPres : ∀ {b' sargs' sbA b'' sargs'' sbB},
          stepKgBlockBr mlkemV5KyberKg_l1 emptySymMap emptyAllocaMap b' sargs' sbA = some (b'', sargs'', sbB) →
          (∀ (j : Nat) (sb : SymBuf), sbA[j]? = some sb → sb.base = (fun _ => sHatIPtr) j) →
          (∀ (j : Nat) (sb : SymBuf), sbB[j]? = some sb → sb.base = (fun _ => sHatIPtr) j) := by
        intro b' sargs' sbA b'' sargs'' sbB hSt hBa
        dsimp only [stepKgBlockBr] at hSt
        cases hBk : mlkemV5KyberKg_l1.blocks[b']? with
        | none => rw [hBk] at hSt; cases hSt
        | some bk =>
            rw [hBk] at hSt; dsimp only at hSt
            cases hTm : bk.term <;> rw [hTm] at hSt <;> try cases hSt
            simp only [Option.map_eq_some_iff] at hSt
            rcases hSt with ⟨⟨_, _⟩, hO, hE⟩; cases hE
            exact stepKgOps_preserves_bases hO hBa
      exact hPres hS2 (hPres hS1 hBases)
    refine bufReaches_of_stepKgBlockCondBr hBases1 hSym hAlloca hStep182 hM1 fun m2 hM2 => ?_
    rcases symBufsMatch_cons_elim hM2 with ⟨c2, mR2, rfl, hM2_0, hMR2⟩
    have hN2 := MlKemV5BufSim.symBufsMatch_nil_elim hMR2; subst hN2
    rcases hM2_0 with ⟨sh2, rfl, hsh2Len, _, _, hCacheEnd, _, _⟩
    dsimp only at hsh2Len hCacheEnd
    have hSh2Eq : sh2 = poly32Bytes (hwStage8Barrett (Vec32.ofFn v7)).get := by
      refine eq_poly32Bytes_of_chunks16 hsh2Len fun k => ?_
      have hE := congrArg (fun l => l[k.val]?) hOutEnd
      simp only [List.getElem?_ofFn, k.isLt, ↓reduceDIte, Option.some.injEq] at hE
      have hC := (hCacheEnd _ _ hE).2.2
      rw [← leBytes128_eq_encodeLE, barrettCode8h_eq] at hC
      have hFk : sHatF k.val = v7 k := by
        have hW := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := sHatBytes) (off := 16 * k.val) (by omega)
        exact leBytes128_inj (hW.trans (hV7 k))
      rw [hFk] at hC
      have hStage : (hwStage8Barrett (Vec32.ofFn v7)).get k = hwBarrett8h (v7 k) := by
        fin_cases k <;> rfl
      rw [hStage]; exact hC
    by_cases hNe3 : i.val ≠ 3
    · have hBne : (i.val != 3) = true := by simp [bne_iff_ne, hNe3]
      simp only [hBne, ↓reduceIte]
      exact BufReaches.done _ _ _ _ ⟨rfl, sh2, rfl, hSh2Eq, by simp [hNe3]⟩
    · have hEq3 : i.val = 3 := by omega
      simp only [hEq3, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact BufReaches.done _ _ _ _ ⟨rfl, sh2, rfl, hSh2Eq, by simp [b183ExitArgs, SymVal.eval]⟩
  · intro nb nvs nrs m' hP; rcases hP with ⟨rfl, sh2, rfl, hSh2Eq, hBr⟩
    have hPostEq : (interpBufMem arm64V4Arch.logic [.init sHatIPtr .full sh2] ∗ F) =
        (ptsTo sHatIPtr .full sh2 ∗ F) := by
      simp only [interpBufMem_cons_eq, interpBufMem_nil_eq, interpBufCell_init_eq]
      exact AtomSep.Entails.antisymm (by sep_perm) (by sep_perm)
    rw [hPostEq]
    have hC := hCont sh2 hSh2Eq
    split_ifs at hBr hC
    · rcases hBr with ⟨rfl, rfl⟩; exact hC
    · rcases hBr with ⟨rfl, rfl⟩; exact hC

private theorem bv64_add_add (a : BitVec 64) (m n : Nat) :
    (a + BitVec.ofNat 64 m) + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem kyberKgCbd2CstTable_bounds :
    ∀ p ∈ kyberKgCbd2CstTable, (p.1 + 16 ≤ 1664) ∨ (2032 ≤ p.1 ∧ p.1 + 16 ≤ 2384) := by
  decide

private theorem kyberKgCbd2CstTable_covers (q : Nat)
    (hQ : q = 102 ∨ q = 103 ∨ (127 ≤ q ∧ q ≤ 148)) :
    ∃ v, (16 * q, v) ∈ kyberKgCbd2CstTable := by
  have hMem : 16 * q ∈ kyberKgCbd2CstTable.map Prod.fst := by
    have hAll : ∀ n ∈ [102, 103] ++ List.range' 127 22, 16 * n ∈ kyberKgCbd2CstTable.map Prod.fst := by decide
    apply hAll
    rcases hQ with rfl | rfl | ⟨h1, h2⟩
    · simp
    · simp
    · simp only [List.mem_append, List.mem_range']
      right; exact ⟨q - 127, by omega, by omega⟩
  rcases List.mem_map.mp hMem with ⟨⟨k, v⟩, hp, hEq⟩
  dsimp only at hEq; subst hEq; exact ⟨v, hp⟩

private theorem kyberKgV5_outerIter_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {zetaPtr x24 : BitVec 64} {dqZeta : Dfrac}
    {sigma stack spill : List (BitVec 8)} (i : Fin 4)
    (hLen : stack.length = 25424) (hSpillLen : spill.length = 16)
    (hCst : kyberKgCbd2CstSlotsInStack stack)
    (hPrfI : (stack.drop (21072 + 128 * i.val)).take 128 = shake256List 128 (sigma ++ [BitVec.ofNat 8 i.val]))
    (hCont : ∀ (stack' spill' : List (BitVec 8)) (_hL' : stack'.length = 25424),
      spill'.length = 16 →
      kyberKgCbd2CstSlotsInStack stack' →
      (stack'.drop (8656 + 512 * i.val)).take 512 = poly32Bytes (PolyVec128 (kyberKgSHat16 sigma i)) →
      (∀ idx (hIdx : idx < 25424),
        (idx < 1664 ∨ (2032 ≤ idx ∧ idx < 2384) ∨ (2896 ≤ idx ∧ idx < 8656 + 512 * i.val) ∨
         8656 + 512 * i.val + 512 ≤ idx) →
        stack'[idx]'(by omega) = stack[idx]'(by omega)) →
      (ptsTo (ab 0) .full stack' ∗ ptsTo (ab 0 + 25424#64) .full spill' ∗
       ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ F) ⊢
        if i.val ≠ 3 then
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
            post tailPost 157 (b157ArgsVal (ab 0) zetaPtr x24 (i.val + 1)) []
        else
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
            post tailPost 183 [.int .w64 zetaPtr, .int .w64 x24, .int .w64 (ab 0 + 25504#64)] []) :
    (ptsTo (ab 0) .full stack ∗ ptsTo (ab 0 + 25424#64) .full spill ∗
     ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
        post tailPost 157 (b157ArgsVal (ab 0) zetaPtr x24 i.val) [] := by
  let work0 := stack.take 2896
  let mid0 := (stack.drop 2896).take 5760
  let sHatAll0 := (stack.drop 8656).take 2048
  let high0 := stack.drop 10704
  let prfOff := 21072 + 128 * i.val
  let prfRel := prfOff - 10704
  let hiPre := high0.take prfRel
  let prfI := (high0.drop prfRel).take 128
  let hiSuf := high0.drop (prfRel + 128)
  have hWork0Len : work0.length = 2896 := by simp [work0, hLen]
  have hMid0Len : mid0.length = 5760 := by simp [mid0, hLen]
  have hSHatAll0Len : sHatAll0.length = 2048 := by simp [sHatAll0, hLen]
  have hHigh0Len : high0.length = 14720 := by simp [high0, hLen]
  have hPrfILen : prfI.length = 128 := by simp [prfI, hHigh0Len, prfRel, prfOff]; omega
  have hPrfIEq : prfI = shake256List 128 (sigma ++ [BitVec.ofNat 8 i.val]) := by
    have hEq : prfI = (stack.drop prfOff).take 128 := by
      simp only [prfI, high0, List.drop_drop, prfRel, prfOff]
      rw [show 10704 + (21072 + 128 * i.val - 10704) = 21072 + 128 * i.val by omega]
    rw [hEq]; exact hPrfI
  have hCstWork0 : kyberKgCbd2CstSlotsInStack work0 := by
    intro p hp
    have hBnd := kyberKgCbd2CstTable_bounds p hp
    have hTake : (work0.drop p.1).take 16 = (stack.drop p.1).take 16 := by
      simp only [work0, List.drop_take, List.take_take]
      rw [show min 16 (2896 - p.1) = 16 by omega]
    rw [hTake]; exact hCst p hp
  -- Split stack into work0, mid0, sHatAll0, hiPre, prfI, hiSuf
  have ha3 : (ab 0 + 10704#64) + BitVec.ofNat 64 prfRel = ab 0 + BitVec.ofNat 64 prfOff := by
    rw [show (10704#64 : BitVec 64) = BitVec.ofNat 64 10704 from rfl, bv64_add_add,
        show 10704 + prfRel = prfOff by dsimp only [prfRel, prfOff]; omega]
  have ha4 : (ab 0 + BitVec.ofNat 64 prfOff) + 128#64 = ab 0 + BitVec.ofNat 64 (prfOff + 128) := by
    exact bv64_add_add (ab 0) prfOff 128
  have hSplitStack : ptsTo (ab 0) .full stack =
      (ptsTo (ab 0) .full work0 ∗
       ptsTo (ab 0 + 2896#64) .full mid0 ∗
       ptsTo (ab 0 + 8656#64) .full sHatAll0 ∗
       ptsTo (ab 0 + 10704#64) .full hiPre ∗
       ptsTo (ab 0 + BitVec.ofNat 64 prfOff) .full prfI ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (prfOff + 128)) .full hiSuf) := by
    have h1 := ptsTo_split_at_eq (base := ab 0) (dq := .full) (bs := stack) 2896 (by omega) (by omega)
    have h2 := ptsTo_split_at_eq (base := ab 0 + 2896#64) (dq := .full) (bs := stack.drop 2896) 5760 (by simp [hLen]) (by simp [hLen])
    have h3 := ptsTo_split_at_eq (base := ab 0 + 8656#64) (dq := .full) (bs := stack.drop 8656) 2048 (by simp [hLen]) (by simp [hLen])
    have h4 := ptsTo_split_at_eq (base := ab 0 + 10704#64) (dq := .full) (bs := high0) prfRel (by omega) (by omega)
    have h5 := ptsTo_split_at_eq (base := ab 0 + BitVec.ofNat 64 prfOff) (dq := .full) (bs := high0.drop prfRel) 128 (by simp [hHigh0Len, prfRel, prfOff]; omega) (by simp [hHigh0Len]; omega)
    have ha1 : (ab 0 + 2896#64) + 5760#64 = ab 0 + 8656#64 := bv64_add_add (ab 0) 2896 5760
    have ha2 : (ab 0 + 8656#64) + 2048#64 = ab 0 + 10704#64 := bv64_add_add (ab 0) 8656 2048
    simp only [List.drop_drop] at h2 h3 h5
    rw [h1, h2, ha1, h3, ha2]
    change ptsTo (ab 0) .full work0 ∗ (ptsTo (ab 0 + 2896#64) .full mid0 ∗
      (ptsTo (ab 0 + 8656#64) .full sHatAll0 ∗ ptsTo (ab 0 + 10704#64) .full high0)) = _
    rw [h4, ha3, h5, ha4]
  have hRejoinHigh :
      (ptsTo (ab 0 + 10704#64) .full hiPre ∗
       ptsTo (ab 0 + BitVec.ofNat 64 prfOff) .full prfI ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (prfOff + 128)) .full hiSuf) =
      ptsTo (ab 0 + 10704#64) .full high0 := by
    have h4 := ptsTo_split_at_eq (base := ab 0 + 10704#64) (dq := .full) (bs := high0) prfRel (by omega) (by omega)
    have h5 := ptsTo_split_at_eq (base := ab 0 + BitVec.ofNat 64 prfOff) (dq := .full) (bs := high0.drop prfRel) 128 (by simp [hHigh0Len, prfRel, prfOff]; omega) (by simp [hHigh0Len]; omega)
    simp only [List.drop_drop] at h5
    rw [h4, ha3, h5, ha4]
  -- Step 1: CBD2 (b157..b163 -> b164)
  let sHatIPtr : BitVec 64 := ab 0 + BitVec.ofNat 64 (8656 + 512 * i.val)
  let sHat16Ptr : BitVec 64 := ab 0 + BitVec.ofNat 64 (8672 + 512 * i.val)
  let prfPtr : BitVec 64 := ab 0 + BitVec.ofNat 64 prfOff
  have hB157Eq :
      (b157CbdArgs x24 (BitVec.ofNat 64 i.val) zetaPtr sHat16Ptr).map
        (SymVal.eval (symBases (cbdBufsInit (ab 0) prfPtr
          (fun k => word128OfBytesLE work0 (16 * k))
          (fun k => word128OfBytesLE prfI (16 * k))))) =
      b157ArgsVal (ab 0) zetaPtr x24 i.val := by
    have hFP : (ab 0 + 25424#64) + 80#64 = ab 0 + 25504#64 := bv64_add_add (ab 0) 25424 80
    simp only [b157CbdArgs, b157ArgsVal, List.map_cons, List.map_nil, SymVal.eval,
      symBases, cbdBufsInit, List.getElem?_cons_zero, List.getElem?_cons_succ, hFP,
      sHat16Ptr, prfPtr, prfOff]
  rw [hSplitStack]
  have hFrame1 :
      ((ptsTo (ab 0) .full work0 ∗ ptsTo (ab 0 + 2896#64) .full mid0 ∗
        ptsTo (ab 0 + 8656#64) .full sHatAll0 ∗ ptsTo (ab 0 + 10704#64) .full hiPre ∗
        ptsTo prfPtr .full prfI ∗ ptsTo (ab 0 + BitVec.ofNat 64 (prfOff + 128)) .full hiSuf) ∗
       ptsTo (ab 0 + 25424#64) .full spill ∗ ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ F) =
      (interpBufMem arm64V4Arch.logic
        [.init (ab 0) .full work0, .init (ab 0 + 25424#64) .full spill, .init prfPtr .full prfI] ∗
       (ptsTo (ab 0 + 2896#64) .full mid0 ∗ ptsTo (ab 0 + 8656#64) .full sHatAll0 ∗
        ptsTo (ab 0 + 10704#64) .full hiPre ∗ ptsTo (ab 0 + BitVec.ofNat 64 (prfOff + 128)) .full hiSuf ∗
        ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ F)) := by
    simp only [interpBufMem_cons_eq, interpBufMem_nil_eq, interpBufCell_init_eq]
    exact AtomSep.Entails.antisymm (by sep_perm) (by sep_perm)
  rw [hFrame1, ← hB157Eq]
  refine arm64WpPromotedBlock_of_bufReaches_jump
    (P := fun nb nvs nrs m' => nb = 164 ∧
      nvs = b164ArgsVal (ab 0) zetaPtr x24 (BitVec.ofNat 64 i.val) sHat16Ptr prfPtr ∧
      nrs = [] ∧
      ∃ (work1 spill1 : List (BitVec 8)) (hw1 : work1.length = 2896),
        m' = [.init (ab 0) .full work1, .init (ab 0 + 25424#64) .full spill1, .init prfPtr .full prfI] ∧
        spill1.length = 16 ∧
        kyberKgCbd2CstSlotsInStack work1 ∧
        (∀ k : Fin 32, (work1.drop (2384 + 16 * k.val)).take 16 =
          leBytes128 (PolyVec128 (neonCbd2Poly16 prfI) k)) ∧
        (∀ idx (hIdx : idx < 1632), work1[idx]'(by omega) = work0[idx]'(by omega))) ?_ ?_
  · exact kyberKgV5_cbd2_ok hWork0Len hSpillLen hPrfILen hCstWork0 fun w1 sp1 hw1Len hsp1Len hCst1 hOut1 hPres1 =>
      BufReaches.done _ _ _ _ ⟨rfl, rfl, rfl, w1, sp1, hw1Len, rfl, hsp1Len, hCst1, hOut1, hPres1⟩
  · intro nb nvs nrs m' hP; rcases hP with ⟨rfl, rfl, rfl, work1, spill1, hw1Len, rfl, hsp1Len, hCst1, hOutCbd, hPresCbd⟩
    -- Reassemble high0, keep work1, mid0, sHatAll0 ready for NTT stages 1..5
    have hFrame2 :
        (interpBufMem arm64V4Arch.logic
          [.init (ab 0) .full work1, .init (ab 0 + 25424#64) .full spill1, .init prfPtr .full prfI] ∗
         (ptsTo (ab 0 + 2896#64) .full mid0 ∗ ptsTo (ab 0 + 8656#64) .full sHatAll0 ∗
          ptsTo (ab 0 + 10704#64) .full hiPre ∗ ptsTo (ab 0 + BitVec.ofNat 64 (prfOff + 128)) .full hiSuf ∗
          ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ F)) =
        (ptsTo (ab 0) .full work1 ∗
         (ptsTo (ab 0 + 2896#64) .full mid0 ∗ ptsTo (ab 0 + 8656#64) .full sHatAll0 ∗
          ptsTo (ab 0 + 10704#64) .full high0 ∗ ptsTo (ab 0 + 25424#64) .full spill1 ∗
          ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ F)) := by
      rw [← hRejoinHigh]
      simp only [interpBufMem_cons_eq, interpBufMem_nil_eq, interpBufCell_init_eq]
      exact AtomSep.Entails.antisymm (by sep_perm) (by sep_perm)
    rw [hFrame2]
    let s0 : Vec32 := Vec32.ofFn (PolyVec128 (neonCbd2Poly16 prfI))
    have hS0 : ∀ k : Fin 32, (work1.drop (2384 + 16 * k.val)).take 16 = leBytes128 (s0.get k) := by
      intro k
      have hG : s0.get k = PolyVec128 (neonCbd2Poly16 prfI) k := by fin_cases k <;> rfl
      rw [hG]; exact hOutCbd k
    -- Step 2: b164..b168 -> b169
    refine kyberKgV5_b164_to_b169_wp_ok hw1Len hS0 fun work2 hw2Len hLive169 hPres2 => ?_
    let s2 := nttCodeStage2 (hwFwdStage1 s0)
    -- Rejoin work2 ++ mid0 ++ sHatAll0 into low2 (10704 B)
    let low2 := work2 ++ mid0 ++ sHatAll0
    have hLow2Len : low2.length = 10704 := by simp [low2, hw2Len, hMid0Len, hSHatAll0Len]
    have hJoinLow2 :
        (ptsTo (ab 0) .full work2 ∗
         (ptsTo (ab 0 + 2896#64) .full mid0 ∗ ptsTo (ab 0 + 8656#64) .full sHatAll0 ∗
          ptsTo (ab 0 + 10704#64) .full high0 ∗ ptsTo (ab 0 + 25424#64) .full spill1 ∗
          ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ F)) =
        (ptsTo (ab 0) .full low2 ∗
         (ptsTo (ab 0 + 10704#64) .full high0 ∗ ptsTo (ab 0 + 25424#64) .full spill1 ∗
          ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ F)) := by
      have ha1 : ab 0 + BitVec.ofNat 64 (work2 ++ mid0).length = ab 0 + 8656#64 := by
        simp only [List.length_append, hw2Len, hMid0Len]
      dsimp only [low2]
      rw [ptsTo_append (by simp [hw2Len, hMid0Len, hSHatAll0Len]), ha1,
          ptsTo_append (by simp [hw2Len, hMid0Len]), hw2Len]
      exact AtomSep.Entails.antisymm (by sep_perm) (by sep_perm)
    rw [hJoinLow2]
    have hLive169Low : ∀ p ∈ ntt169LiveSpills s2, (low2.drop p.1).take 16 = leBytes128 p.2 := by
      intro p hp
      have hP : p.1 + 16 ≤ 2896 := by
        simp only [ntt169LiveSpills, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
      have hTake : (low2.drop p.1).take 16 = (work2.drop p.1).take 16 := by
        have hAssoc : low2 = work2 ++ (mid0 ++ sHatAll0) := by simp only [low2, List.append_assoc]
        rw [hAssoc, List.drop_append_of_le_length (by omega : p.1 ≤ work2.length),
            List.take_append_of_le_length (by rw [List.length_drop, hw2Len]; omega)]
      rw [hTake]; exact hLive169 p hp
    -- Step 3: b169 -> b170
    refine kyberKgV5_b169_wp_ok i hLow2Len hLive169Low fun low3 hl3Len hLive170Low hV16Low hV17Low hPres3 => ?_
    -- Split low3 into work3 (2896), mid3 (5760), sHatPre (512*i), sHatI0 (512), sHatSuf (1536 - 512*i)
    let work3 := low3.take 2896
    let mid3 := (low3.drop 2896).take 5760
    let sHatPre := (low3.drop 8656).take (512 * i.val)
    let sHatI0 := (low3.drop (8656 + 512 * i.val)).take 512
    let sHatSuf := low3.drop (8656 + 512 * i.val + 512)
    have hw3Len : work3.length = 2896 := by simp [work3, hl3Len]
    have hSHatI0Len : sHatI0.length = 512 := by simp [sHatI0, hl3Len]; omega
    have hSplitLow3 : ptsTo (ab 0) .full low3 =
        (ptsTo (ab 0) .full work3 ∗ ptsTo (ab 0 + 2896#64) .full mid3 ∗
         ptsTo (ab 0 + 8656#64) .full sHatPre ∗ ptsTo sHatIPtr .full sHatI0 ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (8656 + 512 * i.val + 512)) .full sHatSuf) := by
      have h1 := ptsTo_split_at_eq (base := ab 0) (dq := .full) (bs := low3) 2896 (by omega) (by omega)
      have h2 := ptsTo_split_at_eq (base := ab 0 + 2896#64) (dq := .full) (bs := low3.drop 2896) 5760 (by simp [hl3Len]) (by simp [hl3Len])
      have h3 := ptsTo_split_at_eq (base := ab 0 + 8656#64) (dq := .full) (bs := low3.drop 8656) (512 * i.val) (by simp [hl3Len]; omega) (by simp [hl3Len])
      have h4 := ptsTo_split_at_eq (base := sHatIPtr) (dq := .full) (bs := low3.drop (8656 + 512 * i.val)) 512 (by simp [hl3Len]; omega) (by simp [hl3Len]; omega)
      have ha1 : (ab 0 + 2896#64) + 5760#64 = ab 0 + 8656#64 := bv64_add_add (ab 0) 2896 5760
      have ha2 : (ab 0 + 8656#64) + BitVec.ofNat 64 (512 * i.val) = sHatIPtr :=
        bv64_add_add (ab 0) 8656 (512 * i.val)
      have ha3 : sHatIPtr + 512#64 = ab 0 + BitVec.ofNat 64 (8656 + 512 * i.val + 512) :=
        bv64_add_add (ab 0) (8656 + 512 * i.val) 512
      simp only [List.drop_drop] at h2 h3 h4
      rw [h1, h2, ha1, h3, ha2, h4, ha3]
    have hFrame3 :
        (ptsTo (ab 0) .full low3 ∗
         (ptsTo (ab 0 + 10704#64) .full high0 ∗ ptsTo (ab 0 + 25424#64) .full spill1 ∗
          ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ F)) =
        (ptsTo (ab 0) .full work3 ∗ ptsTo sHatIPtr .full sHatI0 ∗
         (ptsTo (ab 0 + 2896#64) .full mid3 ∗ ptsTo (ab 0 + 8656#64) .full sHatPre ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (8656 + 512 * i.val + 512)) .full sHatSuf ∗
          ptsTo (ab 0 + 10704#64) .full high0 ∗ ptsTo (ab 0 + 25424#64) .full spill1 ∗
          ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ F)) := by
      rw [hSplitLow3]
      exact AtomSep.Entails.antisymm (by sep_perm) (by sep_perm)
    have hIvEq : BitVec.ofNat 64 i.val + 1#64 = BitVec.ofNat 64 (i.val + 1) := by
      fin_cases i <;> decide
    have hB170Eq :
        (b170NttArgs (ab 0) zetaPtr x24 (BitVec.ofNat 64 i.val + 1#64) sHat16Ptr prfPtr
          (.ptr 0 (8656 + 512 * i.val)) s2).map (SymVal.eval (fun _ => ab 0)) =
        (b170NttArgs (ab 0) zetaPtr x24 (BitVec.ofNat 64 (i.val + 1)) sHat16Ptr prfPtr
          (.ptr 1 0) s2).map (SymVal.eval (fun j => if j = 0 then ab 0 else sHatIPtr)) := by
      rw [hIvEq]
      simp only [b170NttArgs, List.map_cons, List.map_nil, SymVal.eval, ↓reduceIte, sHatIPtr]
      fin_cases i <;> rfl
    rw [hFrame3, hB170Eq]
    have hLive170W3 : ∀ p ∈ ntt170LiveSpills s2, (work3.drop p.1).take 16 = leBytes128 p.2 := by
      intro p hp
      have hP : p.1 + 16 ≤ 2896 := by
        simp only [ntt170LiveSpills, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
      have hTake : (work3.drop p.1).take 16 = (low3.drop p.1).take 16 := by
        simp only [work3, List.drop_take, List.take_take]
        rw [show min 16 (2896 - p.1) = 16 by omega]
      rw [hTake]; exact hLive170Low p hp
    have hWork3Pres : ∀ idx (hIdx : idx < 2896), (idx < 1664 ∨ (2032 ≤ idx ∧ idx < 2384)) →
        work3[idx]'(by omega) = work1[idx]'(by omega) := by
      intro idx hIdx hSafe
      have h1 : work3[idx]'(by omega) = low3[idx]'(by omega) := by simp [work3]
      have h2 := hPres3 idx (by omega) (by omega)
      have h3 : low2[idx]'(by omega) = work2[idx]'(by omega) := by
        dsimp only [low2]
        rw [List.getElem_append_left (by simp [hw2Len, hMid0Len]; omega),
            List.getElem_append_left (by omega : idx < work2.length)]
      exact h1.trans (h2.trans (h3.trans (hPres2 idx hIdx hSafe)))
    have hCstWork3 : kyberKgCbd2CstSlotsInStack work3 := by
      intro p hp
      have hRng := kyberKgCbd2CstTable_bounds p hp
      have hEqSl : (work3.drop p.1).take 16 = (work1.drop p.1).take 16 :=
        slice_eq_of_getElem (by omega) (by omega) fun r hr =>
          hWork3Pres (p.1 + r) (by omega) (by omega)
      rw [hEqSl]; exact hCst1 p hp
    have hCst1648 : (work3.drop 1648).take 16 = leBytes128 0x03020302030203020100010001000100#128 :=
      hCstWork3 (1648, 0x03020302030203020100010001000100#128) (by simp [kyberKgCbd2CstTable])
    have hCst1632 : (work3.drop 1632).take 16 = leBytes128 0x07060706030203020504050401000100#128 :=
      hCstWork3 (1632, 0x07060706030203020504050401000100#128) (by simp [kyberKgCbd2CstTable])
    have hV16I : (sHatI0.drop 256).take 16 = leBytes128 (nttCodeStage3 s2).v16 := by
      have hEq : (sHatI0.drop 256).take 16 = (low3.drop (8656 + 512 * i.val + 256)).take 16 := by
        simp only [sHatI0, List.drop_take, List.drop_drop, List.take_take]
        rw [show min 16 (512 - 256) = 16 by omega]
      rw [hEq]; exact hV16Low
    have hV17I : (sHatI0.drop 272).take 16 = leBytes128 (nttCodeStage3 s2).v17 := by
      have hEq : (sHatI0.drop 272).take 16 = (low3.drop (8656 + 512 * i.val + 272)).take 16 := by
        simp only [sHatI0, List.drop_take, List.drop_drop, List.take_take]
        rw [show min 16 (512 - 272) = 16 by omega]
      rw [hEq]; exact hV17Low
    -- Step 4: b170..b176 -> b177
    refine kyberKgV5_b170_to_b177_wp_ok hw3Len hSHatI0Len hLive170W3 hCst1648 hV16I hV17I
      fun sHat5 hsh5Len hOut5 => ?_
    let v5 : Fin 32 → BitVec 128 := hwFwdStages1To5Vecs (PolyVec128 (neonCbd2Poly16 prfI))
    have hv5Eq : ∀ k : Fin 32, (sHat5.drop (16 * k.val)).take 16 = leBytes128 (v5 k) := by
      intro k
      have hEq : (nttCodeStage5 (nttCodeStage4 (nttCodeStage3 s2))).get k = v5 k := by
        dsimp only [v5, s2, s0, hwFwdStages1To5Vecs]
        rw [nttCodeStage2_eq, nttCodeStage3_eq, nttCodeStage4_eq, nttCodeStage5_eq]
      rw [← hEq]; exact hOut5 k
    -- Step 5: Layer 4 loop (b177 -> b178)
    have hSHat16Eq : sHatIPtr + 16#64 = sHat16Ptr := by
      dsimp only [sHatIPtr, sHat16Ptr]
      rw [bv64_add_add, show 8656 + 512 * i.val + 16 = 8672 + 512 * i.val by omega]
    have hB177Eq :
        (b177NttArgs (ab 0) zetaPtr x24 (BitVec.ofNat 64 (i.val + 1)) sHat16Ptr prfPtr).map
          (SymVal.eval (fun j => if j = 0 then ab 0 else sHatIPtr)) =
        (b177LoopArgs (ab 0) x24 (BitVec.ofNat 64 (i.val + 1)) prfPtr 0).map
          (SymVal.eval (fun j => if j = 0 then sHatIPtr else zetaPtr)) := by
      simp only [b177NttArgs, b177LoopArgs, List.map_cons, List.map_nil, SymVal.eval,
        Nat.one_ne_zero, ↓reduceIte, Nat.mul_zero, Nat.add_zero, hSHat16Eq]
    have hFrame4 :
        (ptsTo (ab 0) .full work3 ∗ ptsTo sHatIPtr .full sHat5 ∗
         (ptsTo (ab 0 + 2896#64) .full mid3 ∗ ptsTo (ab 0 + 8656#64) .full sHatPre ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (8656 + 512 * i.val + 512)) .full sHatSuf ∗
          ptsTo (ab 0 + 10704#64) .full high0 ∗ ptsTo (ab 0 + 25424#64) .full spill1 ∗
          ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ F)) =
        (interpBufMem arm64V4Arch.logic [.init sHatIPtr .full sHat5, .init zetaPtr dqZeta zetaAtom.bytes] ∗
         (ptsTo (ab 0) .full work3 ∗ ptsTo (ab 0 + 2896#64) .full mid3 ∗
          ptsTo (ab 0 + 8656#64) .full sHatPre ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (8656 + 512 * i.val + 512)) .full sHatSuf ∗
          ptsTo (ab 0 + 10704#64) .full high0 ∗ ptsTo (ab 0 + 25424#64) .full spill1 ∗ F)) := by
      simp only [interpBufMem_cons_eq, interpBufMem_nil_eq, interpBufCell_init_eq]
      exact AtomSep.Entails.antisymm (by sep_perm) (by sep_perm)
    rw [hFrame4, hB177Eq]
    refine arm64WpPromotedBlock_of_bufReaches_jump
      (P := fun nb nvs nrs m' => nb = 178 ∧
        nvs = (b178ExitArgs (ab 0) x24 (BitVec.ofNat 64 (i.val + 1)) prfPtr).map
          (SymVal.eval (fun j => if j = 0 then sHatIPtr else zetaPtr)) ∧
        nrs = [] ∧
        ∃ sHat6 : List (BitVec 8),
          m' = [.init sHatIPtr .full sHat6, .init zetaPtr dqZeta zetaAtom.bytes] ∧
          sHat6.length = 512 ∧
          (∀ (j : Nat) (hj : j < 16),
            (sHat6.drop (32 * j)).take 16 =
              leBytes128 (hwFwdLayer4Pair (v5 ⟨2 * j, by omega⟩) (v5 ⟨2 * j + 1, by omega⟩) (hwZetaTblFwd4 j)).1 ∧
            (sHat6.drop (32 * j + 16)).take 16 =
              leBytes128 (hwFwdLayer4Pair (v5 ⟨2 * j, by omega⟩) (v5 ⟨2 * j + 1, by omega⟩) (hwZetaTblFwd4 j)).2)) ?_ ?_
    · exact kyberKgV5_layer4_loop_ok v5 16 0 rfl sHat5 hsh5Len (fun _ hj => by omega) (fun k _ => hv5Eq k)
        (fun sh6 hsh6Len hOut6 => BufReaches.done _ _ _ _ ⟨rfl, rfl, rfl, sh6, rfl, hsh6Len, hOut6⟩) (by omega)
    · intro nb nvs nrs m' hP; rcases hP with ⟨rfl, rfl, rfl, sHat6, rfl, hsh6Len, hOut6⟩
      -- Step 6: b178 -> b179
      let workF3 : Nat → BitVec 128 := fun k => word128OfBytesLE work3 (16 * k)
      have hB178Eq :
          (b178ExitArgs (ab 0) x24 (BitVec.ofNat 64 (i.val + 1)) prfPtr).map
            (SymVal.eval (fun j => if j = 0 then sHatIPtr else zetaPtr)) =
          (b178WorkArgs (ab 0) sHatIPtr zetaPtr x24 (BitVec.ofNat 64 (i.val + 1)) sHat16Ptr prfPtr).map
            (SymVal.eval (fun _ => ab 0)) := by
        simp only [b178ExitArgs, b178WorkArgs, List.map_cons, List.map_nil, SymVal.eval,
          Nat.one_ne_zero, ↓reduceIte, hSHat16Eq]
      have hFrame5 :
          (interpBufMem arm64V4Arch.logic [.init sHatIPtr .full sHat6, .init zetaPtr dqZeta zetaAtom.bytes] ∗
           (ptsTo (ab 0) .full work3 ∗ ptsTo (ab 0 + 2896#64) .full mid3 ∗
            ptsTo (ab 0 + 8656#64) .full sHatPre ∗
            ptsTo (ab 0 + BitVec.ofNat 64 (8656 + 512 * i.val + 512)) .full sHatSuf ∗
            ptsTo (ab 0 + 10704#64) .full high0 ∗ ptsTo (ab 0 + 25424#64) .full spill1 ∗ F)) =
          (interpBufMem arm64V4Arch.logic [.init (ab 0) .full work3] ∗
           (ptsTo sHatIPtr .full sHat6 ∗ ptsTo zetaPtr dqZeta zetaAtom.bytes ∗
            ptsTo (ab 0 + 2896#64) .full mid3 ∗ ptsTo (ab 0 + 8656#64) .full sHatPre ∗
            ptsTo (ab 0 + BitVec.ofNat 64 (8656 + 512 * i.val + 512)) .full sHatSuf ∗
            ptsTo (ab 0 + 10704#64) .full high0 ∗ ptsTo (ab 0 + 25424#64) .full spill1 ∗ F)) := by
        simp only [interpBufMem_cons_eq, interpBufMem_nil_eq, interpBufCell_init_eq]
        exact AtomSep.Entails.antisymm (by sep_perm) (by sep_perm)
      rw [hFrame5, hB178Eq]
      refine arm64WpPromotedBlock_of_bufReaches_jump
        (P := fun nb nvs nrs m' => nb = 179 ∧
          nvs = (b179WorkArgs (ab 0) sHatIPtr zetaPtr x24 (BitVec.ofNat 64 (i.val + 1)) sHat16Ptr prfPtr).map
            (SymVal.eval (fun _ => ab 0)) ∧
          nrs = [] ∧ m' = [.init (ab 0) .full work3]) ?_ ?_
      · have hSymE : ∀ s sv, emptySymMap s = some sv → sv.eval (fun _ => ab 0) = .int .w64 (envCtx.symAddr s) := by
          intro s sv h; cases h
        have hAllocaC : ∀ slot sv, cbdAllocaMap slot = some sv → sv.eval (fun _ => ab 0) = .int .w64 (ab slot) := by
          intro slot sv h; cases slot with | zero => cases h; rfl | succ _ => cases h
        have hBasesW : ∀ (j : Nat) (sb : SymBuf),
            ([{ base := ab 0, len := 2896, chunk16 := some workF3,
                cache16 := [(1632, 0x07060706030203020504050401000100#128)] }] : List SymBuf)[j]? = some sb →
            sb.base = (fun _ => ab 0) j := by
          intro j sb h; cases j with | zero => cases h; rfl | succ _ => cases h
        have hMW : SymBufsMatch
            [{ base := ab 0, len := 2896, chunk16 := some workF3,
               cache16 := [(1632, 0x07060706030203020504050401000100#128)] }]
            [.init (ab 0) .full work3] := by
          refine symBufsMatch_cons (symBuf_matches_with_cache16 (ab 0) 181 work3 hw3Len (by decide)
            [(1632, 0x07060706030203020504050401000100#128)] ?_) symBufsMatch_nil
          intro p hp; simp only [List.mem_singleton] at hp; subst hp
          exact ⟨by decide, by decide, hCst1632⟩
        have hChain178 : runKgBrChain mlkemV5KyberKg_l1 emptySymMap cbdAllocaMap 1 178
            (b178WorkArgs (ab 0) sHatIPtr zetaPtr x24 (BitVec.ofNat 64 (i.val + 1)) sHat16Ptr prfPtr)
            [{ base := ab 0, len := 2896, chunk16 := some workF3,
               cache16 := [(1632, 0x07060706030203020504050401000100#128)] }] =
            some (179, b179WorkArgs (ab 0) sHatIPtr zetaPtr x24 (BitVec.ofNat 64 (i.val + 1)) sHat16Ptr prfPtr,
              [{ base := ab 0, len := 2896, chunk16 := some workF3,
                 cache16 := [(1632, 0x07060706030203020504050401000100#128)] }]) := by
          simp only [runKgBrChain, step_b178_ok, Option.bind_some]
        refine bufReaches_runKgBrChain 1 hBasesW hSymE hAllocaC hChain178 hMW fun m1 hM1 => ?_
        rcases symBufsMatch_cons_elim hM1 with ⟨c1, mR1, rfl, hM1_0, hMR1⟩
        have hN1 := MlKemV5BufSim.symBufsMatch_nil_elim hMR1; subst hN1
        rcases hM1_0 with ⟨w4, rfl, hw4Len, _, _, hCacheW4, _, hChunkW4⟩
        dsimp only at hw4Len hCacheW4 hChunkW4
        have hw4Eq : w4 = work3 := by
          refine list_eq_of_chunks16 (n := 181) hw4Len hw3Len fun j hj => ?_
          by_cases h102 : j = 102
          · subst h102
            have hC := (hCacheW4 1632 0x07060706030203020504050401000100#128 rfl).2.2
            rw [← leBytes128_eq_encodeLE] at hC; exact hC.trans hCst1632.symm
          · have hLk : lookupNat [(1632, 0x07060706030203020504050401000100#128)] (16 * j) = none :=
              lookupNat_cons_ne (by omega) _ []
            have hC := hChunkW4 workF3 j rfl hLk (by omega)
            rw [← leBytes128_eq_encodeLE] at hC
            exact hC.trans (AtomSep.Pure.leBytes128_word128OfBytesLE (xs := work3) (off := 16 * j) (by omega))
        subst w4
        exact BufReaches.done _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩
      · intro nb nvs nrs m' hP; rcases hP with ⟨rfl, rfl, rfl, rfl⟩
        -- Step 7: Layer 2 loop (b179 -> b180)
        let v6 : Fin 32 → BitVec 128 := fun k =>
          if k.val % 2 = 0 then
            (hwFwdLayer4Pair (v5 ⟨2 * (k.val / 2), by omega⟩) (v5 ⟨2 * (k.val / 2) + 1, by omega⟩) (hwZetaTblFwd4 (k.val / 2))).1
          else
            (hwFwdLayer4Pair (v5 ⟨2 * (k.val / 2), by omega⟩) (v5 ⟨2 * (k.val / 2) + 1, by omega⟩) (hwZetaTblFwd4 (k.val / 2))).2
        have hv6Chunks : ∀ k : Fin 32, (sHat6.drop (16 * k.val)).take 16 = leBytes128 (v6 k) := by
          intro k
          have hP := hOut6 (k.val / 2) (by omega)
          dsimp only [v6]
          by_cases hEven : k.val % 2 = 0
          · simp only [hEven, ↓reduceIte]
            rw [show 16 * k.val = 32 * (k.val / 2) by omega]; exact hP.1
          · simp only [hEven, ↓reduceIte]
            rw [show 16 * k.val = 32 * (k.val / 2) + 16 by omega]; exact hP.2
        have hv6Spec : ∀ (c : Nat) (hc : c < 16),
            (v6 ⟨2 * c, by omega⟩, v6 ⟨2 * c + 1, by omega⟩) =
              hwFwdLayer4Pair (v5 ⟨2 * c, by omega⟩) (v5 ⟨2 * c + 1, by omega⟩) (hwZetaTblFwd4 c) := by
          intro c hc
          dsimp only [v6]
          have h1 : (2 * c) % 2 = 0 := by omega
          have h2 : (2 * c) / 2 = c := by omega
          have h3 : (2 * c + 1) % 2 ≠ 0 := by omega
          have h4 : (2 * c + 1) / 2 = c := by omega
          simp only [h1, h2, h3, h4, ↓reduceIte]
        have hB179Eq :
            (b179WorkArgs (ab 0) sHatIPtr zetaPtr x24 (BitVec.ofNat 64 (i.val + 1)) sHat16Ptr prfPtr).map
              (SymVal.eval (fun _ => ab 0)) =
            (b179LoopArgs (ab 0) x24 (BitVec.ofNat 64 (i.val + 1)) prfPtr 0).map
              (SymVal.eval (fun j => if j = 0 then sHatIPtr else zetaPtr)) := by
          simp only [b179WorkArgs, b179LoopArgs, List.map_cons, List.map_nil, SymVal.eval,
            Nat.one_ne_zero, ↓reduceIte, Nat.mul_zero, Nat.add_zero, hSHat16Eq]
        have hFrame6 :
            (interpBufMem arm64V4Arch.logic [.init (ab 0) .full work3] ∗
             (ptsTo sHatIPtr .full sHat6 ∗ ptsTo zetaPtr dqZeta zetaAtom.bytes ∗
              ptsTo (ab 0 + 2896#64) .full mid3 ∗ ptsTo (ab 0 + 8656#64) .full sHatPre ∗
              ptsTo (ab 0 + BitVec.ofNat 64 (8656 + 512 * i.val + 512)) .full sHatSuf ∗
              ptsTo (ab 0 + 10704#64) .full high0 ∗ ptsTo (ab 0 + 25424#64) .full spill1 ∗ F)) =
            (interpBufMem arm64V4Arch.logic [.init sHatIPtr .full sHat6, .init zetaPtr dqZeta zetaAtom.bytes] ∗
             (ptsTo (ab 0) .full work3 ∗ ptsTo (ab 0 + 2896#64) .full mid3 ∗
              ptsTo (ab 0 + 8656#64) .full sHatPre ∗
              ptsTo (ab 0 + BitVec.ofNat 64 (8656 + 512 * i.val + 512)) .full sHatSuf ∗
              ptsTo (ab 0 + 10704#64) .full high0 ∗ ptsTo (ab 0 + 25424#64) .full spill1 ∗ F)) := by
          simp only [interpBufMem_cons_eq, interpBufMem_nil_eq, interpBufCell_init_eq]
          exact AtomSep.Entails.antisymm (by sep_perm) (by sep_perm)
        rw [hFrame6, hB179Eq]
        refine arm64WpPromotedBlock_of_bufReaches_jump
          (P := fun nb nvs nrs m' => nb = 180 ∧
            nvs = (b180ExitArgs (ab 0) x24 (BitVec.ofNat 64 (i.val + 1)) prfPtr).map
              (SymVal.eval (fun j => if j = 0 then sHatIPtr else zetaPtr)) ∧
            nrs = [] ∧
            ∃ sHat7 : List (BitVec 8),
              m' = [.init sHatIPtr .full sHat7, .init zetaPtr dqZeta zetaAtom.bytes] ∧
              sHat7.length = 512 ∧
              (∀ (j : Nat) (hj : j < 16),
                (sHat7.drop (32 * j)).take 16 =
                  leBytes128 (hwFwdLayer2Pair (v6 ⟨2 * j, by omega⟩) (v6 ⟨2 * j + 1, by omega⟩) (hwZetaTblFwd2 j)).1 ∧
                (sHat7.drop (32 * j + 16)).take 16 =
                  leBytes128 (hwFwdLayer2Pair (v6 ⟨2 * j, by omega⟩) (v6 ⟨2 * j + 1, by omega⟩) (hwZetaTblFwd2 j)).2)) ?_ ?_
        · exact kyberKgV5_layer2_loop_ok v6 16 0 rfl sHat6 hsh6Len (fun _ hj => by omega) (fun k _ => hv6Chunks k)
            (fun sh7 hsh7Len hOut7 => BufReaches.done _ _ _ _ ⟨rfl, rfl, rfl, sh7, rfl, hsh7Len, hOut7⟩) (by omega)
        · intro nb nvs nrs m' hP; rcases hP with ⟨rfl, rfl, rfl, sHat7, rfl, hsh7Len, hOut7⟩
          -- Step 8: Barrett + store + branch (b180..b182 -> b157 or b183)
          let v7 : Fin 32 → BitVec 128 := fun k =>
            if k.val % 2 = 0 then
              (hwFwdLayer2Pair (v6 ⟨2 * (k.val / 2), by omega⟩) (v6 ⟨2 * (k.val / 2) + 1, by omega⟩) (hwZetaTblFwd2 (k.val / 2))).1
            else
              (hwFwdLayer2Pair (v6 ⟨2 * (k.val / 2), by omega⟩) (v6 ⟨2 * (k.val / 2) + 1, by omega⟩) (hwZetaTblFwd2 (k.val / 2))).2
          have hv7Chunks : ∀ k : Fin 32, (sHat7.drop (16 * k.val)).take 16 = leBytes128 (v7 k) := by
            intro k
            have hP := hOut7 (k.val / 2) (by omega)
            dsimp only [v7]
            by_cases hEven : k.val % 2 = 0
            · simp only [hEven, ↓reduceIte]
              rw [show 16 * k.val = 32 * (k.val / 2) by omega]; exact hP.1
            · simp only [hEven, ↓reduceIte]
              rw [show 16 * k.val = 32 * (k.val / 2) + 16 by omega]; exact hP.2
          have hv7Spec : ∀ (c : Nat) (hc : c < 16),
              (v7 ⟨2 * c, by omega⟩, v7 ⟨2 * c + 1, by omega⟩) =
                hwFwdLayer2Pair (v6 ⟨2 * c, by omega⟩) (v6 ⟨2 * c + 1, by omega⟩) (hwZetaTblFwd2 c) := by
            intro c hc
            dsimp only [v7]
            have h1 : (2 * c) % 2 = 0 := by omega
            have h2 : (2 * c) / 2 = c := by omega
            have h3 : (2 * c + 1) % 2 ≠ 0 := by omega
            have h4 : (2 * c + 1) / 2 = c := by omega
            simp only [h1, h2, h3, h4, ↓reduceIte]
          have hB180Eq :
              (b180ExitArgs (ab 0) x24 (BitVec.ofNat 64 (i.val + 1)) prfPtr).map
                (SymVal.eval (fun j => if j = 0 then sHatIPtr else zetaPtr)) =
              (b180BarrettArgs (ab 0) zetaPtr x24 (BitVec.ofNat 64 (i.val + 1)) sHat16Ptr prfPtr).map
                (SymVal.eval (fun _ => sHatIPtr)) := by
            simp only [b180ExitArgs, b180BarrettArgs, List.map_cons, List.map_nil, SymVal.eval,
              Nat.one_ne_zero, ↓reduceIte, hSHat16Eq]
          have hFrame7 :
              (interpBufMem arm64V4Arch.logic [.init sHatIPtr .full sHat7, .init zetaPtr dqZeta zetaAtom.bytes] ∗
               (ptsTo (ab 0) .full work3 ∗ ptsTo (ab 0 + 2896#64) .full mid3 ∗
                ptsTo (ab 0 + 8656#64) .full sHatPre ∗
                ptsTo (ab 0 + BitVec.ofNat 64 (8656 + 512 * i.val + 512)) .full sHatSuf ∗
                ptsTo (ab 0 + 10704#64) .full high0 ∗ ptsTo (ab 0 + 25424#64) .full spill1 ∗ F)) =
              (ptsTo sHatIPtr .full sHat7 ∗
               (ptsTo (ab 0) .full work3 ∗ ptsTo (ab 0 + 2896#64) .full mid3 ∗
                ptsTo (ab 0 + 8656#64) .full sHatPre ∗
                ptsTo (ab 0 + BitVec.ofNat 64 (8656 + 512 * i.val + 512)) .full sHatSuf ∗
                ptsTo (ab 0 + 10704#64) .full high0 ∗ ptsTo (ab 0 + 25424#64) .full spill1 ∗
                ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ F)) := by
            simp only [interpBufMem_cons_eq, interpBufMem_nil_eq, interpBufCell_init_eq]
            exact AtomSep.Entails.antisymm (by sep_perm) (by sep_perm)
          rw [hFrame7, hB180Eq]
          refine kyberKgV5_barrett_wp_ok i v7 hsh7Len hv7Chunks fun sHatEnd hSHatEnd => ?_
          have hBarrettFull : (hwStage8Barrett (Vec32.ofFn v7)).get = PolyVec128 (kyberKgSHat16 sigma i) := by
            have hFull := hwFwdNttBinomialFull_polyVec128 (neonCbd2Poly16_size prfI) hv6Spec hv7Spec
            rw [hFull, hPrfIEq]; rfl
          rw [hBarrettFull] at hSHatEnd
          have hSHatEndLen : sHatEnd.length = 512 := by rw [hSHatEnd, poly32Bytes_length]
          -- Reassemble stack' = work3 ++ mid3 ++ sHatPre ++ sHatEnd ++ sHatSuf ++ high0
          let lowEnd := work3 ++ mid3 ++ sHatPre ++ sHatEnd ++ sHatSuf
          let stackEnd := lowEnd ++ high0
          have hMid3Len : mid3.length = 5760 := by simp [mid3, hl3Len]
          have hPreLen : sHatPre.length = 512 * i.val := by simp [sHatPre, hl3Len]; omega
          have hSufLen : sHatSuf.length = 1536 - 512 * i.val := by simp [sHatSuf, hl3Len]; omega
          have hLowEndLen : lowEnd.length = 10704 := by
            simp only [lowEnd, List.length_append, hw3Len, hMid3Len, hPreLen, hSHatEndLen, hSufLen]; omega
          have hStackEndLen : stackEnd.length = 25424 := by
            simp only [stackEnd, List.length_append, hLowEndLen, hHigh0Len]
          have hRejoinEnd :
              (ptsTo sHatIPtr .full sHatEnd ∗
               (ptsTo (ab 0) .full work3 ∗ ptsTo (ab 0 + 2896#64) .full mid3 ∗
                ptsTo (ab 0 + 8656#64) .full sHatPre ∗
                ptsTo (ab 0 + BitVec.ofNat 64 (8656 + 512 * i.val + 512)) .full sHatSuf ∗
                ptsTo (ab 0 + 10704#64) .full high0 ∗ ptsTo (ab 0 + 25424#64) .full spill1 ∗
                ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ F)) =
              (ptsTo (ab 0) .full stackEnd ∗ ptsTo (ab 0 + 25424#64) .full spill1 ∗
               ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ F) := by
            have ha1 : ab 0 + BitVec.ofNat 64 (work3 ++ mid3).length = ab 0 + 8656#64 := by
              simp only [List.length_append, hw3Len, hMid3Len]
            have ha2 : ab 0 + BitVec.ofNat 64 (work3 ++ mid3 ++ sHatPre).length = sHatIPtr := by
              simp only [List.length_append, hw3Len, hMid3Len, hPreLen, sHatIPtr]
            have ha3 : ab 0 + BitVec.ofNat 64 (work3 ++ mid3 ++ sHatPre ++ sHatEnd).length =
                ab 0 + BitVec.ofNat 64 (8656 + 512 * i.val + 512) := by
              simp only [List.length_append, hw3Len, hMid3Len, hPreLen, hSHatEndLen]
            dsimp only [stackEnd, lowEnd]
            rw [ptsTo_append (by simp [hw3Len, hMid3Len, hPreLen, hSHatEndLen, hSufLen, hHigh0Len]; omega),
                show (work3 ++ mid3 ++ sHatPre ++ sHatEnd ++ sHatSuf).length = 10704 from hLowEndLen,
                ptsTo_append (by simp [hw3Len, hMid3Len, hPreLen, hSHatEndLen, hSufLen]; omega), ha3,
                ptsTo_append (by simp [hw3Len, hMid3Len, hPreLen, hSHatEndLen]; omega), ha2,
                ptsTo_append (by simp [hw3Len, hMid3Len, hPreLen]; omega), ha1,
                ptsTo_append (by simp [hw3Len, hMid3Len]), hw3Len]
            exact AtomSep.Entails.antisymm (by sep_perm) (by sep_perm)
          have hCstEnd : kyberKgCbd2CstSlotsInStack stackEnd := by
            intro p hp
            have hBnd := kyberKgCbd2CstTable_bounds p hp
            have hTake : (stackEnd.drop p.1).take 16 = (work3.drop p.1).take 16 := by
              have hAssoc : stackEnd = work3 ++ (mid3 ++ sHatPre ++ sHatEnd ++ sHatSuf ++ high0) := by
                simp only [stackEnd, lowEnd, List.append_assoc]
              rw [hAssoc, List.drop_append_of_le_length (by omega : p.1 ≤ work3.length),
                  List.take_append_of_le_length (by simp [hw3Len]; omega)]
            rw [hTake]; exact hCstWork3 p hp
          have hSHatSlot : (stackEnd.drop (8656 + 512 * i.val)).take 512 =
              poly32Bytes (PolyVec128 (kyberKgSHat16 sigma i)) := by
            have hPrefLen : (work3 ++ mid3 ++ sHatPre).length = 8656 + 512 * i.val := by
              simp only [List.length_append, hw3Len, hMid3Len, hPreLen]
            have hEq : (stackEnd.drop (8656 + 512 * i.val)).take 512 = sHatEnd := by
              have hAssoc : stackEnd = (work3 ++ mid3 ++ sHatPre) ++ (sHatEnd ++ (sHatSuf ++ high0)) := by
                simp only [stackEnd, lowEnd, List.append_assoc]
              rw [hAssoc, ← hPrefLen, List.drop_left, List.take_append_of_le_length (by omega),
                  List.take_of_length_le (by omega)]
            rw [hEq, hSHatEnd]
          have hPresEnd : ∀ idx (hIdx : idx < 25424),
              (idx < 1664 ∨ (2032 ≤ idx ∧ idx < 2384) ∨ (2896 ≤ idx ∧ idx < 8656 + 512 * i.val) ∨
               8656 + 512 * i.val + 512 ≤ idx) →
              stackEnd[idx]'(by omega) = stack[idx]'(by omega) := by
            intro idx hIdx hSafe
            by_cases hHi : 10704 ≤ idx
            · have h1 : stackEnd[idx]'(by omega) = high0[idx - 10704]'(by omega) := by
                simp only [stackEnd, List.getElem_append_right (by omega : lowEnd.length ≤ idx), hLowEndLen]
              rw [h1]; simp [high0, Nat.add_sub_of_le hHi]
            · have hInLow : stackEnd[idx]'(by omega) = lowEnd[idx]'(by omega) := by
                simp only [stackEnd, List.getElem_append_left (by omega : idx < lowEnd.length)]
              rw [hInLow]
              by_cases hW : idx < 2896
              · have h1 : lowEnd[idx]'(by omega) = work3[idx]'(by omega) := by
                  dsimp only [lowEnd]
                  rw [List.getElem_append_left (by simp [hw3Len, hMid3Len, hPreLen, hSHatEndLen]; omega),
                      List.getElem_append_left (by simp [hw3Len, hMid3Len, hPreLen]; omega),
                      List.getElem_append_left (by simp [hw3Len, hMid3Len]; omega),
                      List.getElem_append_left (by omega : idx < work3.length)]
                rw [h1]
                by_cases h1632 : idx < 1632
                · exact (hWork3Pres idx hW (Or.inl (by omega))).trans
                    ((hPresCbd idx h1632).trans (by simp [work0]))
                · have hSlot : ∃ v, (16 * (idx / 16), v) ∈ kyberKgCbd2CstTable :=
                    kyberKgCbd2CstTable_covers (idx / 16) (by omega)
                  rcases hSlot with ⟨v, hv⟩
                  have hC1 := hCstWork3 _ hv
                  have hC0 := hCst _ hv
                  exact getElem_eq_of_chunk16 (by omega) (by omega) (hC1.trans hC0.symm)
              · -- 2896 ≤ idx < 10704 and outside sHat[i]
                have hLow3Eq : lowEnd[idx]'(by omega) = low3[idx]'(by omega) := by
                  dsimp only [lowEnd]
                  by_cases hMid : idx < 8656
                  · rw [List.getElem_append_left (by simp [hw3Len, hMid3Len, hPreLen, hSHatEndLen]; omega),
                        List.getElem_append_left (by simp [hw3Len, hMid3Len, hPreLen]; omega),
                        List.getElem_append_left (by simp [hw3Len, hMid3Len]; omega),
                        List.getElem_append_right (by omega : work3.length ≤ idx)]
                    simp [mid3, hw3Len, Nat.add_sub_of_le (by omega : 2896 ≤ idx)]
                  · by_cases hPre : idx < 8656 + 512 * i.val
                    · rw [List.getElem_append_left (by simp [hw3Len, hMid3Len, hPreLen, hSHatEndLen]; omega),
                          List.getElem_append_left (by simp [hw3Len, hMid3Len, hPreLen]; omega),
                          List.getElem_append_right (by simp [hw3Len, hMid3Len]; omega)]
                      simp [sHatPre, List.length_append, hw3Len, hMid3Len, Nat.add_sub_of_le (by omega : 8656 ≤ idx)]
                    · rw [List.getElem_append_right (by simp [hw3Len, hMid3Len, hPreLen, hSHatEndLen]; omega)]
                      simp only [sHatSuf, List.getElem_drop, List.length_append, hw3Len, hMid3Len, hPreLen, hSHatEndLen]
                      have hIdxEq : 8656 + 512 * i.val + 512 + (idx - (2896 + 5760 + 512 * i.val + 512)) = idx := by omega
                      simp only [hIdxEq]
                rw [hLow3Eq, hPres3 idx (by omega) (by omega)]
                dsimp only [low2]
                by_cases hMid : idx < 8656
                · rw [List.getElem_append_left (by simp [hw2Len, hMid0Len]; omega),
                      List.getElem_append_right (by omega : work2.length ≤ idx)]
                  simp [mid0, hw2Len, Nat.add_sub_of_le (by omega : 2896 ≤ idx)]
                · rw [List.getElem_append_right (by simp [hw2Len, hMid0Len]; omega)]
                  simp [sHatAll0, List.length_append, hw2Len, hMid0Len, Nat.add_sub_of_le (by omega : 8656 ≤ idx)]
          rw [hRejoinEnd]
          have hC := hCont stackEnd spill1 hStackEndLen hsp1Len hCstEnd hSHatSlot hPresEnd
          split_ifs at hC ⊢
          · have hArgsEq :
                (b157NextArgs (ab 0) zetaPtr x24 (BitVec.ofNat 64 (i.val + 1)) sHat16Ptr prfPtr).map
                  (SymVal.eval (fun _ => sHatIPtr)) =
                b157ArgsVal (ab 0) zetaPtr x24 (i.val + 1) := by
              have hSNext : sHat16Ptr + 512#64 = ab 0 + BitVec.ofNat 64 (8672 + 512 * (i.val + 1)) := by
                dsimp only [sHat16Ptr]
                rw [bv64_add_add, show 8672 + 512 * i.val + 512 = 8672 + 512 * (i.val + 1) by omega]
              have hPNext : prfPtr + 128#64 = ab 0 + BitVec.ofNat 64 (21072 + 128 * (i.val + 1)) := by
                dsimp only [prfPtr, prfOff]
                rw [bv64_add_add, show 21072 + 128 * i.val + 128 = 21072 + 128 * (i.val + 1) by omega]
              simp only [b157NextArgs, b157ArgsVal, List.map_cons, List.map_nil, SymVal.eval, hSNext, hPNext]
            rw [hArgsEq]; exact hC
          · exact hC

/-- **Wave 4B Phase 2 (`b153..b182` → `b183`)** of `kyber_generate_keypair`:
    executes `2× keccak2<136, 0x1f>` on `sigma‖0..3`, spills the 24 `.rodata` CBD2/NTT shuffle
    constants into `[1632..1664)` and `[2032..2384)`, samples `s[0..3]` via CBD2, computes the
    Forward NTT `sHat[0..3]` into `[8656..10704)` matching `Vec4Represents 1664 (kyberKgSHat16 sigma)
    ((sampleVecCbd2 4 sigma 0).map polyNtt)`, preserves `[21008..21040) = sigma`, and preserves
    every byte outside `kyberKgNoiseSWritten` (including `[0..64)` header, `[10704..18896)` matrix `A`,
    and `[20976..21008)` `sigma`). -/
public theorem kyberKgV5_noiseS_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {zetaPtr x24 : BitVec 64} {dqZeta : Dfrac}
    {sigma stack : List (BitVec 8)}
    (hKeccak : KyberKgKeccak136_1fOk envCtx)
    (hZetaAddr : envCtx.symAddr 34 = zetaPtr)
    (hAb : (ab 0).toNat + 25440 ≤ 2 ^ 64)
    (hStackLen : stack.length = 25440)
    (hSigLen : sigma.length = 32)
    (hSig : (stack.drop 20976).take 32 = sigma)
    (hCont : ∀ (stack' : List (BitVec 8)) (_hSL' : stack'.length = 25440),
      (∀ i : Fin 4, (stack'.drop (8656 + 512 * i.val)).take 512 =
        poly32Bytes (PolyVec128 (kyberKgSHat16 sigma i))) →
      Vec4Represents 1664 (kyberKgSHat16 sigma) ((sampleVecCbd2 4 sigma 0).map polyNtt) →
      (stack'.drop 21008).take 32 = sigma →
      kyberKgCbd2CstSlotsInStack stack' →
      (∀ idx (hIdx : idx < 25440), ¬ kyberKgNoiseSWritten idx →
        stack'[idx]'(by omega) = stack[idx]'(by omega)) →
      (ptsTo (ab 0) .full stack' ∗ ptsTo zetaPtr dqZeta zetaAtom.bytes ∗
       kyberKgNoiseSCbdRoSep envCtx ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
          post tailPost 183 [.int .w64 zetaPtr, .int .w64 x24, .int .w64 (ab 0 + 25504#64)] []) :
    (ptsTo (ab 0) .full stack ∗ ptsTo zetaPtr dqZeta zetaAtom.bytes ∗
     kyberKgNoiseSCbdRoSep envCtx ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
        post tailPost 153
        [.int .w64 x24, .int .w64 (ab 0 + 23504#64), .int .w64 (ab 0 + 25504#64)] [] := by
  refine kyberKgV5_b153_to_b154Post_ok hKeccak hAb hStackLen hSigLen hSig
    fun stack2 rv0 rv1 hL2 hSig2 hP0_2 hP1_2 hP2_2 hP3_2 hPres2 => ?_
  cases hB154 : mlkemV5KyberKg_l1.blocks[154]? with
  | none =>
      have hLog := step_b153_b154a_b154b_log (ab 0) x24 0#128 0#128
      cases hB153 : mlkemV5KyberKg_l1.blocks[153]? <;> simp [hB153, hB154] at hLog
  | some blk154 =>
  refine kyberKgV5_b154Post_to_b157_ok hB154 hZetaAddr hL2 hSig2 hP0_2 hP1_2 hP2_2 hP3_2
    fun s0 sp0 hL0 hSp0 hCst0 hSig0 hPrf0 hPres0 => ?_
  -- Helper to preserve slices in [10704..25424) across outer iterations
  have hKeepSlice : ∀ {a b : List (BitVec 8)} {off len : Nat}
      (_ha : a.length = 25424) (_hb : b.length = 25424) (_hle : off + len ≤ 25424),
      (∀ k (_hk : k < len), b[off + k]'(by omega) = a[off + k]'(by omega)) →
      (b.drop off).take len = (a.drop off).take len := fun ha hb hle hEq =>
    slice_eq_of_getElem (by omega) (by omega) hEq
  -- Outer iteration i = 0
  refine kyberKgV5_outerIter_ok (i := 0) hL0 hSp0 hCst0 (hPrf0 0)
    fun s1 sp1 hL1 hSp1 hCst1 hSHat0 hPres1 => ?_
  simp only [Fin.val_zero, OfNat.zero_ne_ofNat, ne_eq, not_false_eq_true, ↓reduceIte,
    Nat.mul_zero, Nat.add_zero] at hSHat0 hPres1 ⊢
  have hPrf1 : (s1.drop (21072 + 128 * (1 : Fin 4).val)).take 128 = shake256List 128 (sigma ++ [BitVec.ofNat 8 (1 : Fin 4).val]) := by
    rw [← hPrf0 1]; exact hKeepSlice hL0 hL1 (by decide) (fun k hk => hPres1 _ (by omega) (by omega))
  -- Outer iteration i = 1
  refine kyberKgV5_outerIter_ok (i := 1) hL1 hSp1 hCst1 hPrf1
    fun s2 sp2 hL2' hSp2 hCst2 hSHat1 hPres2' => ?_
  simp only [Fin.val_one, ne_eq, Nat.reduceEqDiff, not_false_eq_true, ↓reduceIte] at hSHat1 hPres2' ⊢
  have hPrf2 : (s2.drop (21072 + 128 * (2 : Fin 4).val)).take 128 = shake256List 128 (sigma ++ [BitVec.ofNat 8 (2 : Fin 4).val]) := by
    rw [← hPrf0 2]
    exact hKeepSlice hL0 hL2' (by decide) fun k hk =>
      (hPres2' _ (by omega) (by omega)).trans (hPres1 _ (by omega) (by omega))
  -- Outer iteration i = 2
  refine kyberKgV5_outerIter_ok (i := 2) hL2' hSp2 hCst2 hPrf2
    fun s3 sp3 hL3' hSp3 hCst3 hSHat2 hPres3' => ?_
  simp only [Fin.val_two, ne_eq, Nat.reduceEqDiff, not_false_eq_true, ↓reduceIte] at hSHat2 hPres3' ⊢
  have hPrf3 : (s3.drop (21072 + 128 * (3 : Fin 4).val)).take 128 = shake256List 128 (sigma ++ [BitVec.ofNat 8 (3 : Fin 4).val]) := by
    rw [← hPrf0 3]
    exact hKeepSlice hL0 hL3' (by decide) fun k hk =>
      (hPres3' _ (by omega) (by omega)).trans ((hPres2' _ (by omega) (by omega)).trans (hPres1 _ (by omega) (by omega)))
  -- Outer iteration i = 3 -> b183
  refine kyberKgV5_outerIter_ok (i := 3) hL3' hSp3 hCst3 hPrf3
    fun s4 sp4 hL4' hSp4 hCst4 hSHat3 hPres4' => ?_
  simp only [show (3 : Fin 4).val = 3 from rfl, ne_eq, not_true_eq_false, ↓reduceIte] at hSHat3 hPres4' ⊢
  let stack' := s4 ++ sp4
  have hStack'Len : stack'.length = 25440 := by simp [stack', hL4', hSp4]
  have hRejoin :
      (ptsTo (ab 0) .full s4 ∗ ptsTo (ab 0 + 25424#64) .full sp4 ∗
       ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ kyberKgNoiseSCbdRoSep envCtx ∗ F) =
      (ptsTo (ab 0) .full stack' ∗ ptsTo zetaPtr dqZeta zetaAtom.bytes ∗
       kyberKgNoiseSCbdRoSep envCtx ∗ F) := by
    dsimp only [stack']
    rw [ptsTo_append (by simp [hL4', hSp4]), hL4']
    exact AtomSep.Entails.antisymm (by sep_perm) (by sep_perm)
  rw [hRejoin]
  refine hCont stack' hStack'Len ?_ (kyberKgSHat16_spec hSigLen) ?_ ?_ ?_
  · intro i
    have hTake : (stack'.drop (8656 + 512 * i.val)).take 512 = (s4.drop (8656 + 512 * i.val)).take 512 := by
      rw [show stack' = s4 ++ sp4 from rfl,
          List.drop_append_of_le_length (by omega : 8656 + 512 * i.val ≤ s4.length),
          List.take_append_of_le_length (by rw [List.length_drop, hL4']; omega)]
    rw [hTake]
    fin_cases i
    · change (s4.drop 8656).take 512 = poly32Bytes (PolyVec128 (kyberKgSHat16 sigma 0))
      rw [← hSHat0]
      exact hKeepSlice hL1 hL4' (by decide) fun k hk =>
        (hPres4' _ (by omega) (by omega)).trans ((hPres3' _ (by omega) (by omega)).trans (hPres2' _ (by omega) (by omega)))
    · change (s4.drop (8656 + 512 * 1)).take 512 = poly32Bytes (PolyVec128 (kyberKgSHat16 sigma 1))
      rw [← hSHat1]
      exact hKeepSlice hL2' hL4' (by decide) fun k hk =>
        (hPres4' _ (by omega) (by omega)).trans (hPres3' _ (by omega) (by omega))
    · change (s4.drop (8656 + 512 * 2)).take 512 = poly32Bytes (PolyVec128 (kyberKgSHat16 sigma 2))
      rw [← hSHat2]
      exact hKeepSlice hL3' hL4' (by decide) fun k hk =>
        hPres4' _ (by omega) (by omega)
    · change (s4.drop (8656 + 512 * 3)).take 512 = poly32Bytes (PolyVec128 (kyberKgSHat16 sigma 3))
      exact hSHat3
  · have hTake : (stack'.drop 21008).take 32 = (s4.drop 21008).take 32 := by
      rw [show stack' = s4 ++ sp4 from rfl,
          List.drop_append_of_le_length (by omega : 21008 ≤ s4.length),
          List.take_append_of_le_length (by rw [List.length_drop, hL4']; omega)]
    rw [hTake, ← hSig0]
    exact hKeepSlice hL0 hL4' (by decide) fun k hk =>
      (hPres4' _ (by omega) (by omega)).trans ((hPres3' _ (by omega) (by omega)).trans
        ((hPres2' _ (by omega) (by omega)).trans (hPres1 _ (by omega) (by omega))))
  · intro p hp
    have hBnd := kyberKgCbd2CstTable_bounds p hp
    have hTake : (stack'.drop p.1).take 16 = (s4.drop p.1).take 16 := by
      rw [show stack' = s4 ++ sp4 from rfl,
          List.drop_append_of_le_length (by omega : p.1 ≤ s4.length),
          List.take_append_of_le_length (by rw [List.length_drop, hL4']; omega)]
    rw [hTake]; exact hCst4 p hp
  · intro idx hIdx hNot
    have hLt : idx < 25424 := by
      by_contra hGe; apply hNot; unfold kyberKgNoiseSWritten; omega
    have hSafe4 : idx < 1664 ∨ (2032 ≤ idx ∧ idx < 2384) ∨ (2896 ≤ idx ∧ idx < 8656) ∨ 10704 ≤ idx := by
      unfold kyberKgNoiseSWritten at hNot; omega
    have hInS4 : stack'[idx]'(by omega) = s4[idx]'(by omega) := by
      simp only [stack', List.getElem_append_left (by omega : idx < s4.length)]
    rw [hInS4]
    exact (hPres4' idx hLt (by omega)).trans ((hPres3' idx hLt (by omega)).trans
      ((hPres2' idx hLt (by omega)).trans ((hPres1 idx hLt (by omega)).trans
        ((hPres0 idx hLt hNot).trans (hPres2 idx hIdx hNot)))))

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKgV5NoiseS
