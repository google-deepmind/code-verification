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
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase

/-!
# ProofLib V5 Wave 4B Phase 3 (`b183..b211` → `b212`) of `kyber_generate_keypair`

Verifies `kyberKgV5_noiseE_ok` on `GeneratedLean.VDec.MlKemV5KyberKgDecomp.mlkemV5KyberKg_l1`
under `keptAllocaPlan 25440`:
- **Part 1 (`b183..b185` → `b186`)**:
  - `b183`: `memset(ab 0 + 2384#64, 0, 2048)` (`sym 0, ccId 1`), reads `sigma` from
    `[21008..21040)` (`0x5210..0x5230`), packs `sigma‖4, sigma‖5, sigma‖6, sigma‖7` at
    `[25040..25172)` (`0x61d0..0x6254`), and zeroes SHAKE256 output buffers.
  - `b184`: `2× keccak2<136, 0x1f>` (`sym 9, ccId 2`) computing
    `shake256List 128 (sigma ++ [4+i])` for `i = 0..3` into `[23088..23472)` and `[21072..21200)`.
  - `b184[46..]..b185`: copies the `4 × 128` B SHAKE256 outputs contiguously into
    `[23504..24016)` (`0x5bd0..0x5dd0`) and initializes loop constants.
- **Part 2 (`b186..b211` → `b212`)**: Pure Tier-1 `BufReaches` outer 4-polynomial loop (`r = 0..3`):
  - `b186` + `b187..b192`: CBD2 sampling (`2` halves) into `[21072..21584)` (`neonCbd2Poly16`).
  - `b193..b205`: Forward NTT binomial layer 7 + layers 6..3 (`hwFwdStages1To5Vecs`) into
    `eHat[r]` at `[2384 + 512 * r .. +512)`.
  - `b206`: Forward NTT layer 4 loop (`16` iterations, `hwFwdLayer4Pair`).
  - `b207..b208`: Forward NTT layer 2 loop (`16` iterations, `hwFwdLayer2Pair`).
  - `b209..b211`: Barrett reduction (`hwStage8Barrett`) in-place on `eHat[r]`, exiting to `b212`
    with `[] []` (matching `KyberKgV5DotSer.kyberKgV5_dotSer_ok` verbatim).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKgV5NoiseE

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
  lookupNat symEnvGet stepMlKemPure stepMlKemOpsFast stepBlockBrFast runBrChain keptAllocaPlan
  bufReaches_keptAllocaPlan bufReaches_runBrChain
  bufReaches_br_of_stepMlKemOpsFast bufReaches_condBr_of_stepMlKemOpsFast
  arm64WpFuncM_of_stepMlKemOpsFast evalPromotedOps_append_bind
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (shake256List_length)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128 dup8x16 lane32 lane64 pack2x64)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdMla8h simdSqdmulh8h simdSshr8h simdUshr8h simdTbl16b
  simdZip1_8h simdZip2_8h simdTrn1_8h simdTrn2_8h simdUzp1_8h simdUzp2_8h
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  simdAdd4s simdShl4s simdUshr4s simdIns32 simdIns64 simdTbl2_16b
  simdAddhn4h simdAddhn2_8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16 neonCbd2Poly16_spec)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (neonPolyNttBinomial16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdPure (
  neonCbd2Poly16_size neonPolyNttBinomial16_size binomNtt_cbd2_spec
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure (
  hwCbd2PartA hwCbd2PartA_eq hwCbd2Row hwTranspose8x8 hwCbd2PartB
  hwCbd2OutVec hwCbd2OutVec_eq hwCbd2Full_eq_polyVec128
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure (
  Vec32 hwBarrett8h hwBarrett8h_eq hwStage8Barrett
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure (
  hwMontMulFwd8h hwMontMulFwd8h_eq hwZetaTblFwd4 hwFwdLayer4Pair hwFwdLayer4Pair_eq
  hwZetaTblFwd2 hwFwdLayer2Pair hwFwdLayer2Pair_eq
  hwFwdStage1 hwFwdStage2 hwFwdStage3 hwFwdStage4 hwFwdStage5 hwFwdStages1To5Vecs
  hwFwdNttBinomialFull_polyVec128 neonPolyNttBinomial16_cbd2_spec
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure (simdBarrett_mla_lit_eq)

public section

/-! ## 1. External Callee Contracts, Spilled Constants, & Pure Spec -/

/-- External `memset` contract at `(sym := 0, ccId := 1)` for 2048-byte zero-fills (`eHat[0..3]`). -/
@[expose] def KyberKgMemset2048Ok (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (dstBs : List (BitVec 8)),
    dstBs.length = 2048 →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 0 1 spec ∧
      (∀ dst : BitVec 64,
        dst.toNat + 2048 ≤ 2 ^ 64 →
        ptsTo dst .full dstBs ⊢
          spec.pre [.int .w64 dst, .int .w64 0#64, .int .w64 2048#64]) ∧
      (∀ dst : BitVec 64, ∀ rets : List Val,
        spec.post [.int .w64 dst, .int .w64 0#64, .int .w64 2048#64] rets ⊢
          ptsTo dst .full (List.replicate 2048 0#8) ∗ ⌜∃ rv, rets = [rv]⌝)

/-- External `keccak2<136, 0x1f>` (`SHAKE-256`, 128-byte output) contract at `(sym := 9, ccId := 2)`
    for 33-byte input messages overwriting initialized 128-byte output slices
    (definitionally identical to `KyberKgV5NoiseS.KyberKgKeccak136_1fOk`). -/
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

/-- All 24 CBD2/NTT shuffle constants spilled by Phase 2 into `[0x660..0x680)` and `[0x7f0..0x950)`
    (definitionally identical to `KyberKgV5NoiseS.kyberKgCbd2CstTable`). -/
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

/-- Stack-slice predicate asserting all 24 `kyberKgCbd2CstTable` entries are stored in `s`
    (definitionally identical to `KyberKgV5NoiseS.kyberKgCbd2CstSlotsInStack`). -/
@[expose] def kyberKgCbd2CstSlotsInStack (s : List (BitVec 8)) : Prop :=
  ∀ p ∈ kyberKgCbd2CstTable, (s.drop p.1).take 16 = leBytes128 p.2

/-- Byte offsets within `alloca 0` (`25440` B) potentially written by `b183..b211`.
    Every byte outside `kyberKgNoiseEWritten` (including `[0..64)` header, `[1632..1664)` and
    `[2032..2384)` shuffle constants, `[8656..10704)` `sHat`, `[10704..18896)` matrix `A`, and
    `[20976..21040)` `sigma`) is preserved byte-for-byte from `b183` to `b212`. -/
@[expose] def kyberKgNoiseEWritten (idx : Nat) : Prop :=
  (0x0680 ≤ idx ∧ idx < 0x07f0) ∨
  (0x0950 ≤ idx ∧ idx < 0x1150) ∨
  (0x5250 ≤ idx ∧ idx < 0x5450) ∨
  (0x5a30 ≤ idx ∧ idx < 0x5bb0) ∨
  (0x5bd0 ≤ idx ∧ idx < 0x5dd0) ∨
  (0x61d0 ≤ idx ∧ idx < 0x6254) ∨
  (0x6358 ≤ idx ∧ idx < 0x6360)

/-- Concrete `Poly16` computed for `eHat[i]` (`i : Fin 4`) from `sigma`:
    `neonPolyNttBinomial16 (neonCbd2Poly16 (SHAKE-256(sigma ‖ (4 + i))))`. -/
@[expose] def kyberKgEHat16 (sigma : List (BitVec 8)) (i : Fin 4) : Poly16 :=
  neonPolyNttBinomial16 (neonCbd2Poly16 (shake256List 128 (sigma ++ [BitVec.ofNat 8 (4 + i.val)])))

/-- Pure correctness and `[-1664, 1664]` bound for `kyberKgEHat16 sigma` against
    `(sampleVecCbd2 4 sigma 4).map polyNtt`. -/
theorem kyberKgEHat16_spec {sigma : List (BitVec 8)} (hSig : sigma.length = 32) :
    Vec4Represents 1664 (kyberKgEHat16 sigma) ((sampleVecCbd2 4 sigma 4).map polyNtt) := by
  intro i
  have hLen : (shake256List 128 (sigma ++ [BitVec.ofNat 8 (4 + i.val)])).length = 128 :=
    shake256List_length 128 _
  have hSpec := binomNtt_cbd2_spec hLen
  have hGet :
      ((sampleVecCbd2 4 sigma 4).map polyNtt).getD i.val zeroPoly =
      polyNtt (samplePolyCbd2 (shake256List 128 (sigma ++ [BitVec.ofNat 8 (4 + i.val)]))) := by
    have hSz : ((sampleVecCbd2 4 sigma 4).map polyNtt).size = 4 := by
      simp [sampleVecCbd2]
    have hD : ((sampleVecCbd2 4 sigma 4).map polyNtt).getD i.val zeroPoly =
        ((sampleVecCbd2 4 sigma 4).map polyNtt)[i.val]'(by omega) := by
      simp only [Array.getD, hSz, i.isLt, ↓reduceDIte]; rfl
    have hOf : (sampleVecCbd2 4 sigma 4)[i.val]'(by simp [sampleVecCbd2]) =
        samplePolyCbd2 (shake256List 128 (sigma ++ [BitVec.ofNat 8 (4 + i.val)])) := by
      have h1 : (sampleVecCbd2 4 sigma 4)[i.val]'(by simp [sampleVecCbd2]) =
          samplePolyCbd2 (shake256List 128 (sigma.take 32 ++ [BitVec.ofNat 8 (4 + i.val)])) := by
        dsimp only [sampleVecCbd2]
        exact Array.getElem_ofFn (h := by rw [Array.size_ofFn]; exact i.isLt)
      rw [h1, List.take_of_length_le (by omega : sigma.length ≤ 32)]
    rw [hD, Array.getElem_map]
    exact congrArg polyNtt hOf
  rw [hGet]
  exact ⟨hSpec.1, hSpec.2⟩

/-- O(1) `checkMem2Reg` certificate for `keptAllocaPlan 25440` on `mlkemV5KyberKg_l1`. -/
theorem checkMem2Reg_kyberKg_noiseE :
    checkMem2Reg mlkemV5KyberKg_l1 (keptAllocaPlan 25440) = true := by
  have hAllocas : mlkemV5KyberKg_l1.allocas = [{ size := 25440, align := 16 }] := rfl
  simp only [checkMem2Reg, checkPlanValid, checkPlanLayout, checkEntryAbs, keptAllocaPlan,
    hAllocas, List.isEmpty_nil, ↓reduceIte, Bool.and_true, List.all_nil, List.zipIdx_nil]
  decide

end

/-! ## 2. Pure Byte-Slice, `writeSlice`, & `BufMem` Helpers -/

private theorem bitvec64_add_toNat_le {base : BitVec 64} {off n : Nat}
    (hBase : base.toNat + 25440 ≤ 2 ^ 64) (hOff : off + n ≤ 25440) (hPos : 0 < n) :
    (base + BitVec.ofNat 64 off).toNat + n ≤ 2 ^ 64 := by
  have h1 : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have h2 : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  omega

private theorem ptsTo_split_at {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {n : Nat}
    (hB : bs.length ≤ 2 ^ 64) (hN : n ≤ bs.length) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take n) ∗ ptsTo (base + BitVec.ofNat 64 n) dq (bs.drop n)) := by
  have hEq : bs = bs.take n ++ bs.drop n := (List.take_append_drop n bs).symm
  conv_lhs => rw [hEq]
  rw [ptsTo_append (by simp; omega), List.length_take, Nat.min_eq_left hN]

private theorem ptsTo_split_sub {base : BitVec 64} {bs : List (BitVec 8)} {off len : Nat}
    (hB : bs.length ≤ 2 ^ 64) (hHi : off + len ≤ bs.length) :
    ptsTo base .full bs ⊢
      (ptsTo (base + BitVec.ofNat 64 off) .full ((bs.drop off).take len) ∗
        (ptsTo base .full (bs.take off) ∗
          ptsTo (base + BitVec.ofNat 64 (off + len)) .full (bs.drop (off + len)))) := by
  rw [ptsTo_split_at hB (n := off) (by omega),
      ptsTo_split_at (base := base + BitVec.ofNat 64 off) (by simp; omega) (n := len) (by simp; omega)]
  have hDrop : (bs.drop off).drop len = bs.drop (off + len) := by
    rw [List.drop_drop, Nat.add_comm]
  have hAddr : base + BitVec.ofNat 64 off + BitVec.ofNat 64 len = base + BitVec.ofNat 64 (off + len) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hDrop, hAddr]
  sep_perm

private theorem ptsTo_join_sub {base : BitVec 64} {bs patch : List (BitVec 8)} {off len : Nat}
    (hB : bs.length ≤ 2 ^ 64) (hHi : off + len ≤ bs.length) (hP : patch.length = len) :
    (ptsTo (base + BitVec.ofNat 64 off) .full patch ∗
      (ptsTo base .full (bs.take off) ∗
        ptsTo (base + BitVec.ofNat 64 (off + len)) .full (bs.drop (off + len)))) ⊢
      ptsTo base .full (updateBytes bs off patch) := by
  have hWS : updateBytes bs off patch = bs.take off ++ (patch ++ bs.drop (off + len)) := by
    simp only [updateBytes, hP, List.append_assoc]
  rw [hWS, ptsTo_append (by simp [hP]; omega), ptsTo_append (by simp [hP]; omega),
      List.length_take, Nat.min_eq_left (by omega), hP]
  have hAddr : base + BitVec.ofNat 64 off + BitVec.ofNat 64 len = base + BitVec.ofNat 64 (off + len) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hAddr]
  sep_perm

private theorem updateBytes_length' {bs patch : List (BitVec 8)} {off : Nat}
    (hHi : off + patch.length ≤ bs.length) :
    (updateBytes bs off patch).length = bs.length := by
  simp only [updateBytes, List.length_append, List.length_take, List.length_drop]; omega

private theorem updateBytes_getElem?_inside {bs patch : List (BitVec 8)} {off idx : Nat}
    (hHi : off + patch.length ≤ bs.length) (hLo : off ≤ idx) (hLt : idx < off + patch.length) :
    (updateBytes bs off patch)[idx]? = patch[idx - off]? := by
  unfold updateBytes
  have hTakeLen : (bs.take off).length = off := by simp; omega
  rw [List.getElem?_append_left (by simp [hTakeLen]; omega),
      List.getElem?_append_right (by omega), hTakeLen]

private theorem updateBytes_getElem?_outside {bs patch : List (BitVec 8)} {off idx : Nat}
    (hHi : off + patch.length ≤ bs.length) (hOut : idx < off ∨ off + patch.length ≤ idx) :
    (updateBytes bs off patch)[idx]? = bs[idx]? := by
  unfold updateBytes
  have hTakeLen : (bs.take off).length = off := by simp; omega
  rcases hOut with hLt | hGe
  · rw [List.getElem?_append_left (by simp [hTakeLen]; omega),
        List.getElem?_append_left (by omega), List.getElem?_take_of_lt hLt]
  · have hPreLen : (bs.take off ++ patch).length = off + patch.length := by
      simp [hTakeLen]
    rw [List.getElem?_append_right (by omega), hPreLen, List.getElem?_drop]
    have hEq : off + patch.length + (idx - (off + patch.length)) = idx := by omega
    rw [hEq]

private theorem drop_take_eq_of_getElem? {xs ys : List (BitVec 8)} {off len : Nat}
    (h : ∀ k, k < len → xs[off + k]? = ys[off + k]?) :
    (xs.drop off).take len = (ys.drop off).take len := by
  apply List.ext_getElem?; intro k
  by_cases hk : k < len
  · simp only [List.getElem?_take_of_lt hk, List.getElem?_drop]; exact h k hk
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

private theorem updateBytes_drop_take_self {bs patch : List (BitVec 8)} {off : Nat}
    (hHi : off + patch.length ≤ bs.length) :
    ((updateBytes bs off patch).drop off).take patch.length = patch := by
  apply List.ext_getElem?; intro k
  by_cases hk : k < patch.length
  · rw [List.getElem?_take_of_lt hk, List.getElem?_drop,
        updateBytes_getElem?_inside hHi (by omega) (by omega)]
    simp
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

private theorem updateBytes_drop_take_disjoint {bs patch : List (BitVec 8)} {off a len : Nat}
    (hHi : off + patch.length ≤ bs.length) (hDisj : a + len ≤ off ∨ off + patch.length ≤ a) :
    ((updateBytes bs off patch).drop a).take len = (bs.drop a).take len :=
  drop_take_eq_of_getElem? fun k hk =>
    updateBytes_getElem?_outside hHi (by omega)

private theorem leBytes128_eq_encodeLE (v : BitVec 128) :
    leBytes128 v = Val.encodeLE .w128 (.v128 v) := rfl

private theorem leBytes64_eq_encodeLE (v : BitVec 64) :
    leBytes64 v = Val.encodeLE .w64 (.int .w64 v) := rfl

private theorem word128OfBytesLE_encodeLE_seg {bs : List (BitVec 8)} {off : Nat}
    (h : off + 16 ≤ bs.length) :
    Val.encodeLE .w128 (.v128 (word128OfBytesLE bs off)) = (bs.drop off).take 16 := by
  have h1 := AtomSep.Solvers.leBytes128_word128OfBytesLE_seg (xs := bs) (off := off) h
  simpa [leBytes128_eq_encodeLE, AtomSep.Solvers.sliceSeg] using h1

private theorem leBytes128_sigma_append {sigma : List (BitVec 8)} (hSig : sigma.length = 32) :
    Val.encodeLE .w128 (.v128 (word128OfBytesLE sigma 0)) ++
      Val.encodeLE .w128 (.v128 (word128OfBytesLE sigma 16)) = sigma := by
  rw [word128OfBytesLE_encodeLE_seg (by omega), word128OfBytesLE_encodeLE_seg (by omega),
      List.drop_zero]
  have hDrop : (sigma.drop 16).take 16 = sigma.drop 16 := List.take_of_length_le (by simp; omega)
  rw [hDrop, List.take_append_drop]

private theorem lookupNat_eq_none_of_forall_ne {α : Type} :
    ∀ (l : List (Nat × α)) (k : Nat), (∀ p ∈ l, p.1 ≠ k) → lookupNat l k = none
  | [], _, _ => rfl
  | (a, _) :: rest, k, h => by
      have hne : a ≠ k := h (a, _) (List.Mem.head _)
      have hbeq : Nat.beq a k = false := by
        cases h' : Nat.beq a k
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h') hne
      simp only [lookupNat, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact lookupNat_eq_none_of_forall_ne rest k (fun p hp => h p (List.Mem.tail _ hp))

private theorem list_eq_of_chunks16 {xs ys : List (BitVec 8)} {n : Nat}
    (hx : xs.length = 16 * n) (hy : ys.length = 16 * n)
    (hChunks : ∀ j : Nat, j < n → (xs.drop (16 * j)).take 16 = (ys.drop (16 * j)).take 16) :
    xs = ys := by
  apply List.ext_getElem?; intro idx
  by_cases hLt : idx < 16 * n
  · have hj : idx / 16 < n := by omega
    have hr : idx % 16 < 16 := Nat.mod_lt _ (by decide)
    have hCh := congrArg (fun l => l[idx % 16]?) (hChunks (idx / 16) hj)
    simp only [List.getElem?_take_of_lt hr, List.getElem?_drop] at hCh
    have hIdx : 16 * (idx / 16) + idx % 16 = idx := Nat.div_add_mod idx 16
    rwa [hIdx] at hCh
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

private theorem getElem?_eq_of_chunk16 {xs ys : List (BitVec 8)} {idx : Nat}
    (hCh : (xs.drop (16 * (idx / 16))).take 16 = (ys.drop (16 * (idx / 16))).take 16) :
    xs[idx]? = ys[idx]? := by
  have hr : idx % 16 < 16 := Nat.mod_lt _ (by decide)
  have h := congrArg (fun l => l[idx % 16]?) hCh
  simp only [List.getElem?_take_of_lt hr, List.getElem?_drop] at h
  have hIdx : 16 * (idx / 16) + idx % 16 = idx := Nat.div_add_mod idx 16
  rwa [hIdx] at h

private theorem symBuf_chunk16_matches_init (base : BitVec 64) (dq : Dfrac) (n : Nat)
    (bs : List (BitVec 8)) (hLen : bs.length = 16 * n) (hLe : 16 * n ≤ 2 ^ 64) :
    SymBuf.Matches
      { base := base, len := 16 * n, dq := dq,
        chunk16 := some (fun k => word128OfBytesLE bs (16 * k)) }
      (.init base dq bs) := by
  refine ⟨bs, rfl, hLen, hLe, (fun _ h => by cases h), (fun _ _ h => by cases h),
    (fun _ _ h => by cases h), ?_⟩
  intro f k hf _ hLt
  cases hf
  dsimp only at hLt ⊢
  exact (word128OfBytesLE_encodeLE_seg (by omega)).symm

private theorem interpBufMem_cons_init (a : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (rest : BufMem) :
    interpBufMem arm64V4Arch.logic (.init a dq bs :: rest) =
      (ptsTo a dq bs ∗ interpBufMem arm64V4Arch.logic rest) := rfl

private theorem interpBufMem_nil : interpBufMem arm64V4Arch.logic [] = emp := rfl

/-! ## 3. Exact Byte-Write-Log Stepper for Unaligned Packing & Descriptor Stores -/

/-- Pure byte-write entry targeting buffer `0` (`alloca 0`) at byte offset `off`. -/
private structure ByteWrite where
  w : MemW
  off : Nat
  val : SymVal

/-- Apply a list of `ByteWrite`s (in chronological order) to a byte buffer via `updateBytes`. -/
private def applyByteWrites (bases : Nat → BitVec 64) (bs : List (BitVec 8)) :
    List ByteWrite → List (BitVec 8)
  | [] => bs
  | bw :: rest => applyByteWrites bases (updateBytes bs bw.off (Val.encodeLE bw.w (bw.val.eval bases))) rest

/-- Exact pure symbolic stepper for call-free pure/load/store op slices targeting buffer `0`
    (`len = 25440`), logging every store into `writes` (for unaligned `.w128`/`.w8` and pointer `.w64`
    stores in `b183` and `b184`), while reading `.w128` loads from a static cache `r128`. -/
private def stepLogOp (allocaMap : AllocaId → Option SymVal) (r128 : Nat → Option (BitVec 128))
    (len0 : Nat) (op : Op) (senv : List SymVal) : Option (List SymVal × Option ByteWrite) :=
  match op with
  | .pure p args =>
      (stepMlKemPure (fun _ => none) allocaMap p (args.map (symEnvGet senv))).map fun sv =>
        (sv :: senv, none)
  | .load .w128 aVar =>
      match symEnvGet senv aVar with
      | .ptr 0 off =>
          if Nat.ble (off + 16) len0 then
            (r128 off).map fun v => (.val (.v128 v) :: senv, none)
          else none
      | _ => none
  | .store w aVar vVar =>
      match symEnvGet senv aVar with
      | .ptr 0 off =>
          if Nat.ble (off + w.bytes) len0 then
            some (senv, some { w := w, off := off, val := symEnvGet senv vVar })
          else none
      | _ => none
  | _ => none

private def stepLogOps (allocaMap : AllocaId → Option SymVal) (r128 : Nat → Option (BitVec 128))
    (len0 : Nat) : List Op → List SymVal → Option (List SymVal × List ByteWrite)
  | [], senv => some (senv, [])
  | op :: ops, senv =>
      match stepLogOp allocaMap r128 len0 op senv with
      | none => none
      | some (senv1, none) => stepLogOps allocaMap r128 len0 ops senv1
      | some (senv1, some bw) =>
          (stepLogOps allocaMap r128 len0 ops senv1).map fun (senv2, ws) => (senv2, bw :: ws)

private theorem stepLogOps_sound {α : Type}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {allocaMap : AllocaId → Option SymVal} {r128 : Nat → Option (BitVec 128)}
    {bases : Nat → BitVec 64} {len0 : Nat}
    {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List SymVal} {ws : List ByteWrite}
    {bs : List (BitVec 8)} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    {Q : α → BufMem → Prop}
    (hB0 : bases 0 = ab 0)
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hLen : bs.length = len0) (hLe : len0 ≤ 2 ^ 64)
    (hReads : ∀ off v, r128 off = some v →
      (bs.drop off).take 16 = Val.encodeLE .w128 (.v128 v))
    (hNoOverwrite : ∀ bw ∈ ws, ∀ off v, r128 off = some v →
      bw.off + bw.w.bytes ≤ off ∨ off + 16 ≤ bw.off)
    (hStep : stepLogOps allocaMap r128 len0 ops senv = some (senv', ws))
    (hCont : BufFuncMReaches [.init (ab 0) .full (applyByteWrites bases bs ws)]
      (evalPromotedOps symAddr ab tls rest (senv'.map (SymVal.eval bases)) regs k) Q arm64BufRawSem) :
    BufFuncMReaches [.init (ab 0) .full bs]
      (evalPromotedOps symAddr ab tls (ops.map .orig ++ rest) (senv.map (SymVal.eval bases)) regs k)
      Q arm64BufRawSem := by
  induction ops generalizing senv ws bs with
  | nil =>
      cases hStep; exact hCont
  | cons op tl ih =>
      simp only [stepLogOps] at hStep
      cases h1 : stepLogOp allocaMap r128 len0 op senv with
      | none => rw [h1] at hStep; cases hStep
      | some p =>
          rcases p with ⟨senv1, mbw⟩
          rw [h1] at hStep
          cases op with
          | pure p args =>
              simp only [stepLogOp, Option.map_eq_some_iff] at h1
              rcases h1 with ⟨sv, hP, hEq⟩; cases hEq
              have hStep1 : stepMlKemOpsFast (fun _ => none) allocaMap [.pure p args] senv
                  [{ base := ab 0, len := bs.length, dq := .full, constBytes := some bs }] =
                  some (sv :: senv, [{ base := ab 0, len := bs.length, dq := .full, constBytes := some bs }]) := by
                simp only [stepMlKemOpsFast, MlKemV5BufSim.stepMlKemOp, hP, Option.map,
                  MlKemV5BufSim.strictHead]
                cases sv <;> rfl
              have hMatch0 : SymBufsMatch
                  [{ base := ab 0, len := bs.length, dq := .full, constBytes := some bs }]
                  [.init (ab 0) .full bs] :=
                symBufsMatch_cons (SymBuf.Matches.init_constBytes (by omega)) symBufsMatch_nil
              have hSplit : ((Op.pure p args :: tl).map PromotedOp.orig ++ rest) =
                  ([Op.pure p args].map PromotedOp.orig ++ (tl.map PromotedOp.orig ++ rest)) := rfl
              rw [hSplit]
              refine MlKemV5BufSim.bufFuncMReaches_of_stepMlKemOpsFast
                (symMap := fun _ => none) (allocaMap := allocaMap) (bases := bases)
                (fun i sb hi => by cases i with | zero => cases hi; exact hB0.symm | succ _ => cases hi)
                (fun _ _ h => nomatch h) hAlloca hStep1 hMatch0 ?_
              intro m1 hM1
              rcases symBufsMatch_cons_elim hM1 with ⟨c1, r1, hm1, hMc1, hMr1⟩
              have hr1 : r1 = [] := MlKemV5BufSim.symBufsMatch_nil_elim hMr1
              rcases hMc1 with ⟨bs1, hc1, _, _, hConst1, _⟩
              have hbs1 : bs1 = bs := hConst1 bs rfl
              subst hr1; subst hc1; subst hbs1; subst hm1
              exact ih hLen hReads hNoOverwrite hStep hCont
          | load w aVar =>
              simp only [List.map_cons, List.cons_append, evalPromotedOps]
              cases w <;> simp only [stepLogOp] at h1
              · cases h1
              · cases h1
              · cases h1
              · cases h1
              · cases hAddr : symEnvGet senv aVar with
                | val _ | ptrPage _ _ | ptrPageOff _ _ => rw [hAddr] at h1; cases h1
                | ptr bi off =>
                    cases bi with
                    | succ _ => rw [hAddr] at h1; cases h1
                    | zero =>
                        rw [hAddr] at h1
                        by_cases hBle : Nat.ble (off + 16) len0 = true
                        · simp only [hBle, ↓reduceIte, Option.map_eq_some_iff] at h1
                          rcases h1 with ⟨v, hR, hEq⟩; cases hEq
                          have hHi : off + 16 ≤ bs.length := by
                            have := Nat.ble_eq.mp hBle; omega
                          have hAddrEv : (envGet (senv.map (SymVal.eval bases)) aVar).as64 =
                              ab 0 + BitVec.ofNat 64 off := by
                            have hG : envGet (senv.map (SymVal.eval bases)) aVar =
                                (symEnvGet senv aVar).eval bases := by
                              simp only [envGet, symEnvGet, List.getD_eq_getElem?_getD,
                                List.getElem?_map]
                              cases senv[aVar]? <;> rfl
                            rw [hG, hAddr]
                            cases off with
                            | zero => simp [SymVal.eval, hB0]
                            | succ _ => simp [SymVal.eval, hB0]
                          rw [hAddrEv]
                          have hOffSub : (ab 0 + BitVec.ofNat 64 off - ab 0).toNat = off := by
                            have hSub : ab 0 + BitVec.ofNat 64 off - ab 0 = BitVec.ofNat 64 off := by bv_omega
                            rw [hSub, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
                          have hSlice := hReads off v hR
                          have hRd : (BufCell.init (ab 0) .full bs).read (ab 0 + BitVec.ofNat 64 off) .w128 =
                              some (.v128 v) := by
                            have hCond : bs.length ≤ 2 ^ 64 ∧ off + 16 ≤ bs.length := ⟨by omega, hHi⟩
                            simp only [BufCell.read, hOffSub, MemW.bytes, hCond, and_self,
                              ↓reduceIte, hSlice]
                            exact congrArg some (Val.decodeLE_encodeLE .w128 (v := .v128 v) rfl)
                          refine BufFuncMReaches.load_at (idx := 0) (by rfl) hRd ?_
                          exact ih hLen hReads hNoOverwrite hStep hCont
                        · simp only [hBle, Bool.false_eq_true, ↓reduceIte] at h1; cases h1
          | store w aVar vVar =>
              simp only [List.map_cons, List.cons_append, evalPromotedOps]
              simp only [stepLogOp] at h1
              cases hAddr : symEnvGet senv aVar with
              | val _ | ptrPage _ _ | ptrPageOff _ _ => rw [hAddr] at h1; cases h1
              | ptr bi off =>
                  cases bi with
                  | succ _ => rw [hAddr] at h1; cases h1
                  | zero =>
                      rw [hAddr] at h1
                      by_cases hBle : Nat.ble (off + w.bytes) len0 = true
                      · simp only [hBle, ↓reduceIte] at h1; cases h1
                        simp only [Option.map_eq_some_iff] at hStep
                        rcases hStep with ⟨⟨senv2, ws'⟩, hRest, hEq⟩; cases hEq
                        have hHi : off + w.bytes ≤ bs.length := by
                          have := Nat.ble_eq.mp hBle; omega
                        have hAddrEv : (envGet (senv.map (SymVal.eval bases)) aVar).as64 =
                            ab 0 + BitVec.ofNat 64 off := by
                          have hG : envGet (senv.map (SymVal.eval bases)) aVar =
                              (symEnvGet senv aVar).eval bases := by
                            simp only [envGet, symEnvGet, List.getD_eq_getElem?_getD,
                              List.getElem?_map]
                            cases senv[aVar]? <;> rfl
                          rw [hG, hAddr]
                          cases off with
                          | zero => simp [SymVal.eval, hB0]
                          | succ _ => simp [SymVal.eval, hB0]
                        have hValEv : envGet (senv.map (SymVal.eval bases)) vVar =
                            (symEnvGet senv vVar).eval bases := by
                          simp only [envGet, symEnvGet, List.getD_eq_getElem?_getD,
                            List.getElem?_map]
                          cases senv[vVar]? <;> rfl
                        rw [hAddrEv, hValEv]
                        have hwPos : 0 < w.bytes := by cases w <;> decide
                        have hOffSub : (ab 0 + BitVec.ofNat 64 off - ab 0).toNat = off := by
                          have hSub : ab 0 + BitVec.ofNat 64 off - ab 0 = BitVec.ofNat 64 off := by bv_omega
                          rw [hSub, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
                        have hEncLen : (Val.encodeLE w ((symEnvGet senv vVar).eval bases)).length = w.bytes :=
                          Val.encodeLE_length w _
                        have hWr : (BufCell.init (ab 0) .full bs).write (ab 0 + BitVec.ofNat 64 off) w
                            ((symEnvGet senv vVar).eval bases) =
                            some [.init (ab 0) .full (updateBytes bs off (Val.encodeLE w ((symEnvGet senv vVar).eval bases)))] := by
                          have hCond : bs.length ≤ 2 ^ 64 ∧ off + w.bytes ≤ bs.length := ⟨by omega, hHi⟩
                          simp only [BufCell.write, hOffSub, hCond, and_self, ↓reduceIte]
                        refine BufFuncMReaches.store_at (idx := 0) (by rfl) hWr ?_
                        dsimp only [BufMem.replaceAt, List.take, List.drop, List.nil_append, List.append_nil]
                        have hLen' : (updateBytes bs off (Val.encodeLE w ((symEnvGet senv vVar).eval bases))).length = len0 := by
                          rw [updateBytes_length' (by omega), hLen]
                        have hReads' : ∀ o v, r128 o = some v →
                            ((updateBytes bs off (Val.encodeLE w ((symEnvGet senv vVar).eval bases))).drop o).take 16 =
                              Val.encodeLE .w128 (.v128 v) := by
                          intro o v hR
                          have hDisj := hNoOverwrite ⟨w, off, symEnvGet senv vVar⟩ (List.Mem.head _) o v hR
                          dsimp only at hDisj
                          rw [updateBytes_drop_take_disjoint (by omega) (by rw [hEncLen]; omega)]
                          exact hReads o v hR
                        exact ih hLen' hReads'
                          (fun bw hbw => hNoOverwrite bw (List.Mem.tail _ hbw))
                          hRest hCont
                      · simp only [hBle, Bool.false_eq_true, ↓reduceIte] at h1; cases h1
          | _ => simp only [stepLogOp] at h1; cases h1

private theorem arm64WpFuncM_of_stepLogOps {α : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {allocaMap : AllocaId → Option SymVal} {r128 : Nat → Option (BitVec 128)}
    {bases : Nat → BitVec 64} {len0 : Nat}
    {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List SymVal} {ws : List ByteWrite}
    {bs : List (BitVec 8)} {F : SepProp} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    (hB0 : bases 0 = ab 0)
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hLen : bs.length = len0) (hLe : len0 ≤ 2 ^ 64)
    (hReads : ∀ off v, r128 off = some v →
      (bs.drop off).take 16 = Val.encodeLE .w128 (.v128 v))
    (hNoOverwrite : ∀ bw ∈ ws, ∀ off v, r128 off = some v →
      bw.off + bw.w.bytes ≤ off ∨ off + 16 ≤ bw.off)
    (hStep : stepLogOps allocaMap r128 len0 ops senv = some (senv', ws))
    (hCont : (ptsTo (ab 0) .full (applyByteWrites bases bs ws) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (senv'.map (SymVal.eval bases)) regs k)) :
    (ptsTo (ab 0) .full bs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest)
          (senv.map (SymVal.eval bases)) regs k) := by
  rw [evalPromotedOps_append_bind]
  dsimp only [arm64WpFuncM]
  rw [wpFuncM_bind arm64V4Arch envCtx cfg (fun o _ => onExit o)]
  have hReach : BufFuncMReaches [.init (ab 0) .full bs]
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ [])
        (senv.map (SymVal.eval bases)) regs (fun e r => .ret (e, r)))
      (fun p m' => p = (senv'.map (SymVal.eval bases), regs) ∧
        m' = [.init (ab 0) .full (applyByteWrites bases bs ws)]) arm64BufRawSem :=
    stepLogOps_sound hB0 hAlloca hLen hLe hReads hNoOverwrite hStep
      (BufFuncMReaches.ret ⟨rfl, rfl⟩)
  rw [List.append_nil] at hReach
  refine Entails.trans (by simp only [interpBufMem_cons_init, interpBufMem_nil]; sep_perm :
    (ptsTo (ab 0) .full bs ∗ F) ⊢
    (interpBufMem arm64V4Arch.logic [.init (ab 0) .full bs] ∗ F)) ?_
  exact wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o) hReach
    fun _ m' ⟨hp, hm'⟩ => by
      subst hp; subst hm'
      refine Entails.trans ?_ hCont
      simp only [interpBufMem_cons_init, interpBufMem_nil]
      change (ptsTo (ab 0) .full (applyByteWrites bases bs ws) ∗ emp) ∗ F ⊢ _
      sep_perm

/-! ## 4. Part 1 (`b183..b185` → `b186`): `memset`, `2× keccak2<136, 0x1f>`, & 4×128 B Copy -/

private theorem applyByteWrites_length (bases : Nat → BitVec 64) (bs : List (BitVec 8))
    (ws : List ByteWrite) (hFits : ∀ bw ∈ ws, bw.off + bw.w.bytes ≤ bs.length) :
    (applyByteWrites bases bs ws).length = bs.length := by
  induction ws generalizing bs with
  | nil => rfl
  | cons bw rest ih =>
      simp only [applyByteWrites]
      have hHead := hFits bw (List.Mem.head _)
      have hEnc : (Val.encodeLE bw.w (bw.val.eval bases)).length = bw.w.bytes :=
        Val.encodeLE_length bw.w _
      have hLen1 : (updateBytes bs bw.off (Val.encodeLE bw.w (bw.val.eval bases))).length = bs.length :=
        updateBytes_length' (by omega)
      rw [ih _ (fun w hw => by rw [hLen1]; exact hFits w (List.Mem.tail _ hw)), hLen1]

private theorem applyByteWrites_getElem?_outside (bases : Nat → BitVec 64) (bs : List (BitVec 8))
    (ws : List ByteWrite) (idx : Nat)
    (hFits : ∀ bw ∈ ws, bw.off + bw.w.bytes ≤ bs.length)
    (hOut : ∀ bw ∈ ws, idx < bw.off ∨ bw.off + bw.w.bytes ≤ idx) :
    (applyByteWrites bases bs ws)[idx]? = bs[idx]? := by
  induction ws generalizing bs with
  | nil => rfl
  | cons bw rest ih =>
      simp only [applyByteWrites]
      have hHead := hFits bw (List.Mem.head _)
      have hEnc : (Val.encodeLE bw.w (bw.val.eval bases)).length = bw.w.bytes :=
        Val.encodeLE_length bw.w _
      have hLen1 : (updateBytes bs bw.off (Val.encodeLE bw.w (bw.val.eval bases))).length = bs.length :=
        updateBytes_length' (by omega)
      rw [ih _ (fun w hw => by rw [hLen1]; exact hFits w (List.Mem.tail _ hw))
          (fun w hw => hOut w (List.Mem.tail _ hw))]
      exact updateBytes_getElem?_outside (by omega) (by rw [hEnc]; exact hOut bw (List.Mem.head _))

private theorem applyByteWrites_drop_take_disjoint (bases : Nat → BitVec 64) (bs : List (BitVec 8))
    (ws : List ByteWrite) (a len : Nat)
    (hFits : ∀ bw ∈ ws, bw.off + bw.w.bytes ≤ bs.length)
    (hDisj : ∀ bw ∈ ws, a + len ≤ bw.off ∨ bw.off + bw.w.bytes ≤ a) :
    ((applyByteWrites bases bs ws).drop a).take len = (bs.drop a).take len :=
  drop_take_eq_of_getElem? fun k hk =>
    applyByteWrites_getElem?_outside bases bs ws (a + k) hFits fun bw hbw => by
      have := hDisj bw hbw; omega

private theorem applyByteWrites_append (bases : Nat → BitVec 64) (bs : List (BitVec 8))
    (ws1 ws2 : List ByteWrite) :
    applyByteWrites bases bs (ws1 ++ ws2) =
      applyByteWrites bases (applyByteWrites bases bs ws1) ws2 := by
  induction ws1 generalizing bs with
  | nil => rfl
  | cons bw rest ih => exact ih _

private def ptsTo5Gaps (base : BitVec 64) (bs : List (BitVec 8))
    (o1 l1 o2 l2 o3 l3 o4 l4 o5 l5 : Nat) : SepProp :=
  ptsTo base .full (bs.take o1) ∗
  ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
  ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full ((bs.drop (o2 + l2)).take (o3 - (o2 + l2))) ∗
  ptsTo (base + BitVec.ofNat 64 (o3 + l3)) .full ((bs.drop (o3 + l3)).take (o4 - (o3 + l3))) ∗
  ptsTo (base + BitVec.ofNat 64 (o4 + l4)) .full ((bs.drop (o4 + l4)).take (o5 - (o4 + l4))) ∗
  ptsTo (base + BitVec.ofNat 64 (o5 + l5)) .full (bs.drop (o5 + l5))

/-- Split `ptsTo base .full bs` into 5 ordered disjoint slices + opaque `ptsTo5Gaps`. -/
private theorem ptsTo_split5 {base : BitVec 64} {bs : List (BitVec 8)}
    {o1 l1 o2 l2 o3 l3 o4 l4 o5 l5 : Nat}
    (hB : bs.length ≤ 2 ^ 64)
    (h1 : o1 + l1 ≤ o2) (h2 : o2 + l2 ≤ o3) (h3 : o3 + l3 ≤ o4)
    (h4 : o4 + l4 ≤ o5) (h5 : o5 + l5 ≤ bs.length) :
    ptsTo base .full bs ⊢
      (ptsTo (base + BitVec.ofNat 64 o1) .full ((bs.drop o1).take l1) ∗
       ptsTo (base + BitVec.ofNat 64 o2) .full ((bs.drop o2).take l2) ∗
       ptsTo (base + BitVec.ofNat 64 o3) .full ((bs.drop o3).take l3) ∗
       ptsTo (base + BitVec.ofNat 64 o4) .full ((bs.drop o4).take l4) ∗
       ptsTo (base + BitVec.ofNat 64 o5) .full ((bs.drop o5).take l5) ∗
       ptsTo5Gaps base bs o1 l1 o2 l2 o3 l3 o4 l4 o5 l5) := by
  dsimp only [ptsTo5Gaps]
  have hDecomp :
      bs = bs.take o1 ++
        ((bs.drop o1).take l1 ++
        ((bs.drop (o1 + l1)).take (o2 - (o1 + l1)) ++
        ((bs.drop o2).take l2 ++
        ((bs.drop (o2 + l2)).take (o3 - (o2 + l2)) ++
        ((bs.drop o3).take l3 ++
        ((bs.drop (o3 + l3)).take (o4 - (o3 + l3)) ++
        ((bs.drop o4).take l4 ++
        ((bs.drop (o4 + l4)).take (o5 - (o4 + l4)) ++
        ((bs.drop o5).take l5 ++ bs.drop (o5 + l5)))))))))) := by
    have step : ∀ a b : Nat, a ≤ b → b ≤ bs.length →
        bs.drop a = (bs.drop a).take (b - a) ++ bs.drop b := fun a b hab hbl => by
      have := (List.take_append_drop (b - a) (bs.drop a)).symm
      rwa [List.drop_drop, show a + (b - a) = b by omega] at this
    have hEq := (List.take_append_drop o1 bs).symm
    rw [step o1 (o1 + l1) (by omega) (by omega), show o1 + l1 - o1 = l1 by omega] at hEq
    rw [step (o1 + l1) o2 (by omega) (by omega)] at hEq
    rw [step o2 (o2 + l2) (by omega) (by omega), show o2 + l2 - o2 = l2 by omega] at hEq
    rw [step (o2 + l2) o3 (by omega) (by omega)] at hEq
    rw [step o3 (o3 + l3) (by omega) (by omega), show o3 + l3 - o3 = l3 by omega] at hEq
    rw [step (o3 + l3) o4 (by omega) (by omega)] at hEq
    rw [step o4 (o4 + l4) (by omega) (by omega), show o4 + l4 - o4 = l4 by omega] at hEq
    rw [step (o4 + l4) o5 (by omega) (by omega)] at hEq
    rw [step o5 (o5 + l5) (by omega) (by omega), show o5 + l5 - o5 = l5 by omega] at hEq
    exact hEq
  have hAdd : ∀ x y : Nat, base + BitVec.ofNat 64 x + BitVec.ofNat 64 y = base + BitVec.ofNat 64 (x + y) :=
    fun x y => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  conv_lhs => rw [hDecomp]
  repeat' rw [ptsTo_append (by simp; omega)]
  simp only [List.length_take, List.length_drop,
    Nat.min_eq_left (show o1 ≤ bs.length by omega),
    Nat.min_eq_left (show l1 ≤ bs.length - o1 by omega),
    Nat.min_eq_left (show o2 - (o1 + l1) ≤ bs.length - (o1 + l1) by omega),
    Nat.min_eq_left (show l2 ≤ bs.length - o2 by omega),
    Nat.min_eq_left (show o3 - (o2 + l2) ≤ bs.length - (o2 + l2) by omega),
    Nat.min_eq_left (show l3 ≤ bs.length - o3 by omega),
    Nat.min_eq_left (show o4 - (o3 + l3) ≤ bs.length - (o3 + l3) by omega),
    Nat.min_eq_left (show l4 ≤ bs.length - o4 by omega),
    Nat.min_eq_left (show o5 - (o4 + l4) ≤ bs.length - (o4 + l4) by omega),
    Nat.min_eq_left (show l5 ≤ bs.length - o5 by omega),
    hAdd,
    show o1 + l1 + (o2 - (o1 + l1)) = o2 by omega,
    show o2 + l2 + (o3 - (o2 + l2)) = o3 by omega,
    show o3 + l3 + (o4 - (o3 + l3)) = o4 by omega,
    show o4 + l4 + (o5 - (o4 + l4)) = o5 by omega]
  sep_perm

/-- Re-join the 5 slices after updating slices 1 and 2 (`out0` and `out1` of `keccak2`). -/
private theorem ptsTo_join5_upd12 {base : BitVec 64} {bs p1 p2 : List (BitVec 8)}
    {o1 l1 o2 l2 o3 l3 o4 l4 o5 l5 : Nat}
    (hB : bs.length ≤ 2 ^ 64)
    (h1 : o1 + l1 ≤ o2) (h2 : o2 + l2 ≤ o3) (h3 : o3 + l3 ≤ o4)
    (h4 : o4 + l4 ≤ o5) (h5 : o5 + l5 ≤ bs.length)
    (hp1 : p1.length = l1) (hp2 : p2.length = l2) :
    (ptsTo (base + BitVec.ofNat 64 o1) .full p1 ∗
     ptsTo (base + BitVec.ofNat 64 o2) .full p2 ∗
     ptsTo (base + BitVec.ofNat 64 o3) .full ((bs.drop o3).take l3) ∗
     ptsTo (base + BitVec.ofNat 64 o4) .full ((bs.drop o4).take l4) ∗
     ptsTo (base + BitVec.ofNat 64 o5) .full ((bs.drop o5).take l5) ∗
     ptsTo5Gaps base bs o1 l1 o2 l2 o3 l3 o4 l4 o5 l5) ⊢
      ptsTo base .full (updateBytes (updateBytes bs o1 p1) o2 p2) := by
  dsimp only [ptsTo5Gaps]
  set bs' := updateBytes (updateBytes bs o1 p1) o2 p2
  have hLen1 : (updateBytes bs o1 p1).length = bs.length := updateBytes_length' (by omega)
  have hLen' : bs'.length = bs.length := by
    dsimp only [bs']; rw [updateBytes_length' (by omega), hLen1]
  have hEq : bs' =
      bs.take o1 ++
        (p1 ++
        ((bs.drop (o1 + l1)).take (o2 - (o1 + l1)) ++
        (p2 ++
        ((bs.drop (o2 + l2)).take (o3 - (o2 + l2)) ++
        ((bs.drop o3).take l3 ++
        ((bs.drop (o3 + l3)).take (o4 - (o3 + l3)) ++
        ((bs.drop o4).take l4 ++
        ((bs.drop (o4 + l4)).take (o5 - (o4 + l4)) ++
        ((bs.drop o5).take l5 ++ bs.drop (o5 + l5)))))))))) := by
    have hOut : ∀ idx, idx < bs.length →
        (idx < o1 ∨ (o1 + l1 ≤ idx ∧ idx < o2) ∨ o2 + l2 ≤ idx) →
        bs'[idx]? = bs[idx]? := by
      intro idx _ h
      dsimp only [bs']
      rw [updateBytes_getElem?_outside (by omega) (by omega),
          updateBytes_getElem?_outside (by omega) (by omega)]
    have hIn1 : ∀ idx, o1 ≤ idx → idx < o1 + l1 → bs'[idx]? = p1[idx - o1]? := by
      intro idx hlo hhi
      dsimp only [bs']
      rw [updateBytes_getElem?_outside (by omega) (by omega),
          updateBytes_getElem?_inside (by omega) hlo (by omega)]
    have hIn2 : ∀ idx, o2 ≤ idx → idx < o2 + l2 → bs'[idx]? = p2[idx - o2]? := by
      intro idx hlo hhi
      dsimp only [bs']
      rw [updateBytes_getElem?_inside (by omega) hlo (by omega)]
    have hTail :
        (bs.drop (o2 + l2)).take (o3 - (o2 + l2)) ++
        ((bs.drop o3).take l3 ++
        ((bs.drop (o3 + l3)).take (o4 - (o3 + l3)) ++
        ((bs.drop o4).take l4 ++
        ((bs.drop (o4 + l4)).take (o5 - (o4 + l4)) ++
        ((bs.drop o5).take l5 ++ bs.drop (o5 + l5)))))) = bs.drop (o2 + l2) := by
      have step : ∀ a b : Nat, a ≤ b → b ≤ bs.length →
          (bs.drop a).take (b - a) ++ bs.drop b = bs.drop a := fun a b hab hbl => by
        have := List.take_append_drop (b - a) (bs.drop a)
        rwa [List.drop_drop, show a + (b - a) = b by omega] at this
      have stepL : ∀ a l : Nat, a + l ≤ bs.length →
          (bs.drop a).take l ++ bs.drop (a + l) = bs.drop a := fun a l hal => by
        have := List.take_append_drop l (bs.drop a)
        rwa [List.drop_drop] at this
      rw [stepL o5 l5 (by omega), step (o4 + l4) o5 (by omega) (by omega),
          stepL o4 l4 (by omega), step (o3 + l3) o4 (by omega) (by omega),
          stepL o3 l3 (by omega), step (o2 + l2) o3 (by omega) (by omega)]
    rw [hTail]
    apply List.ext_getElem?; intro idx
    by_cases hLt : idx < bs.length
    · by_cases c1 : idx < o1
      · rw [hOut idx hLt (Or.inl c1), List.getElem?_append_left (by simp; omega),
            List.getElem?_take_of_lt c1]
      · rw [List.getElem?_append_right (by simp; omega)]
        have hT1 : (bs.take o1).length = o1 := by simp; omega
        rw [hT1]
        by_cases c2 : idx < o1 + l1
        · rw [hIn1 idx (by omega) c2, List.getElem?_append_left (by omega)]
        · rw [List.getElem?_append_right (by omega), hp1]
          by_cases c3 : idx < o2
          · rw [hOut idx hLt (Or.inr (Or.inl ⟨by omega, c3⟩)),
                List.getElem?_append_left (by simp; omega),
                List.getElem?_take_of_lt (by omega), List.getElem?_drop]
            congr 1; omega
          · rw [List.getElem?_append_right (by simp; omega)]
            have hT2 : ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))).length = o2 - (o1 + l1) := by
              simp; omega
            rw [hT2]
            by_cases c4 : idx < o2 + l2
            · rw [hIn2 idx (by omega) c4, List.getElem?_append_left (by omega)]
              congr 1; omega
            · rw [hOut idx hLt (Or.inr (Or.inr (by omega))),
                  List.getElem?_append_right (by omega), hp2, List.getElem?_drop]
              congr 1; omega
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp [hp1, hp2]; omega)]
  have hAdd : ∀ x y : Nat, base + BitVec.ofNat 64 x + BitVec.ofNat 64 y = base + BitVec.ofNat 64 (x + y) :=
    fun x y => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  conv_rhs => rw [hEq]
  repeat' rw [ptsTo_append (by simp [hp1, hp2]; omega)]
  simp only [List.length_take, List.length_drop, hp1, hp2,
    Nat.min_eq_left (show o1 ≤ bs.length by omega),
    Nat.min_eq_left (show o2 - (o1 + l1) ≤ bs.length - (o1 + l1) by omega),
    Nat.min_eq_left (show o3 - (o2 + l2) ≤ bs.length - (o2 + l2) by omega),
    Nat.min_eq_left (show l3 ≤ bs.length - o3 by omega),
    Nat.min_eq_left (show o4 - (o3 + l3) ≤ bs.length - (o3 + l3) by omega),
    Nat.min_eq_left (show l4 ≤ bs.length - o4 by omega),
    Nat.min_eq_left (show o5 - (o4 + l4) ≤ bs.length - (o4 + l4) by omega),
    Nat.min_eq_left (show l5 ≤ bs.length - o5 by omega),
    hAdd,
    show o1 + l1 + (o2 - (o1 + l1)) = o2 by omega,
    show o2 + l2 + (o3 - (o2 + l2)) = o3 by omega,
    show o3 + l3 + (o4 - (o3 + l3)) = o4 by omega,
    show o4 + l4 + (o5 - (o4 + l4)) = o5 by omega]
  sep_perm

private def blk183 : V4Block := mlkemV5KyberKg_l1.blocks[183]'(by decide)
private def blk184 : V4Block := mlkemV5KyberKg_l1.blocks[184]'(by decide)
private def blk185 : V4Block := mlkemV5KyberKg_l1.blocks[185]'(by decide)

private theorem blk183_eq : mlkemV5KyberKg_l1.blocks[183]? = some blk183 := rfl
private theorem blk184_eq : mlkemV5KyberKg_l1.blocks[184]? = some blk184 := rfl
private theorem blk185_eq : mlkemV5KyberKg_l1.blocks[185]? = some blk185 := rfl

private def p1AllocaMap : AllocaId → Option SymVal | 0 => some (.ptr 0 0) | _ => none

private def p1R128 (s0 s1 : BitVec 128) : Nat → Option (BitVec 128)
  | 21008 => some s0
  | 21024 => some s1
  | _ => none

private def b183EntrySArgs (zetaPtr : BitVec 64) : List SymVal :=
  [.val (.int .w64 zetaPtr), .ptr 0 25040, .ptr 0 25504]

private def b184InitSArgs (zetaPtr : BitVec 64) : List SymVal := [
  .ptr 0 23504, .ptr 0 23088, .val (.int .w64 128#64), .ptr 0 25040,
  .val (.int .w64 zetaPtr), .val (.int .w64 33#64), .ptr 0 25139, .ptr 0 25504,
  .val (.v128 0#128), .ptr 0 25073, .ptr 0 2384, .ptr 0 25106,
  .ptr 0 23216, .val (.int .w64 128#64)
]

private def b183PostWrites (s0 s1 : BitVec 128) : List ByteWrite := [
  ⟨.w8, 25072, .val (.int .w8 4#8)⟩,
  ⟨.w8, 25105, .val (.int .w8 5#8)⟩,
  ⟨.w128, 25040, .val (.v128 s0)⟩,
  ⟨.w128, 25073, .val (.v128 s0)⟩,
  ⟨.w128, 25106, .val (.v128 s0)⟩,
  ⟨.w128, 25139, .val (.v128 s0)⟩,
  ⟨.w8, 25138, .val (.int .w8 6#8)⟩,
  ⟨.w8, 25171, .val (.int .w8 7#8)⟩,
  ⟨.w128, 25056, .val (.v128 s1)⟩,
  ⟨.w128, 25089, .val (.v128 s1)⟩,
  ⟨.w128, 25122, .val (.v128 s1)⟩,
  ⟨.w128, 25155, .val (.v128 s1)⟩,
  ⟨.w128, 21184, .val (.v128 0#128)⟩, ⟨.w128, 21168, .val (.v128 0#128)⟩,
  ⟨.w128, 21152, .val (.v128 0#128)⟩, ⟨.w128, 21136, .val (.v128 0#128)⟩,
  ⟨.w128, 21120, .val (.v128 0#128)⟩, ⟨.w128, 21104, .val (.v128 0#128)⟩,
  ⟨.w128, 21088, .val (.v128 0#128)⟩, ⟨.w128, 21072, .val (.v128 0#128)⟩,
  ⟨.w128, 23200, .val (.v128 0#128)⟩, ⟨.w128, 23184, .val (.v128 0#128)⟩,
  ⟨.w128, 23168, .val (.v128 0#128)⟩, ⟨.w128, 23152, .val (.v128 0#128)⟩,
  ⟨.w128, 23136, .val (.v128 0#128)⟩, ⟨.w128, 23120, .val (.v128 0#128)⟩,
  ⟨.w128, 23104, .val (.v128 0#128)⟩, ⟨.w128, 23088, .val (.v128 0#128)⟩,
  ⟨.w128, 23328, .val (.v128 0#128)⟩, ⟨.w128, 23312, .val (.v128 0#128)⟩,
  ⟨.w128, 23296, .val (.v128 0#128)⟩, ⟨.w128, 23280, .val (.v128 0#128)⟩,
  ⟨.w128, 23264, .val (.v128 0#128)⟩, ⟨.w128, 23248, .val (.v128 0#128)⟩,
  ⟨.w128, 23232, .val (.v128 0#128)⟩, ⟨.w128, 23216, .val (.v128 0#128)⟩,
  ⟨.w128, 23456, .val (.v128 0#128)⟩, ⟨.w128, 23440, .val (.v128 0#128)⟩
]

private def b184C1Writes : List ByteWrite := [
  ⟨.w128, 23424, .val (.v128 0#128)⟩, ⟨.w128, 23408, .val (.v128 0#128)⟩,
  ⟨.w128, 23392, .val (.v128 0#128)⟩, ⟨.w128, 23376, .val (.v128 0#128)⟩,
  ⟨.w128, 23360, .val (.v128 0#128)⟩, ⟨.w128, 23344, .val (.v128 0#128)⟩,
  ⟨.w64, 23504, .ptr 0 25040⟩,
  ⟨.w64, 23512, .val (.int .w64 33#64)⟩,
  ⟨.w64, 23520, .ptr 0 25073⟩,
  ⟨.w64, 23528, .val (.int .w64 33#64)⟩
]

private def b184C2Writes : List ByteWrite := [
  ⟨.w64, 23504, .ptr 0 25106⟩,
  ⟨.w64, 23512, .val (.int .w64 33#64)⟩,
  ⟨.w64, 23520, .ptr 0 25139⟩,
  ⟨.w64, 23528, .val (.int .w64 33#64)⟩
]

private def b186ArgsVal (ab0 zetaPtr : BitVec 64) (r : Nat) : List Val := [
  .int .w64 (ab0 + BitVec.ofNat 64 (23504 + 128 * r)),
  .int .w64 (ab0 + BitVec.ofNat 64 (2400 + 512 * r)),
  .int .w64 zetaPtr,
  .int .w64 18426#64, .int .w64 37463#64, .int .w64 24313#64, .int .w64 732#64, .int .w64 608#64,
  .int .w64 (ab0 + 25504#64),
  .int .w64 1017#64, .int .w64 55004#64, .int .w64 8800#64,
  .int .w64 (ab0 + 21072#64),
  .int .w64 411#64, .int .w64 8859#64, .int .w64 26675#64, .int .w64 63965#64,
  .int .w64 49373#64, .int .w64 62209#64,
  .int .w64 (BitVec.ofNat 64 r),
  .int .w64 20159#64, .int .w64 64434#64, .int .w64 63934#64, .int .w64 21438#64,
  .int .w64 39294#64, .int .w64 64855#64, .int .w64 63994#64
]

private def b186EntrySArgs (zetaPtr : BitVec 64) : List SymVal := [
  .ptr 0 23504, .ptr 0 2400, .val (.int .w64 zetaPtr),
  .val (.int .w64 18426#64), .val (.int .w64 37463#64), .val (.int .w64 24313#64),
  .val (.int .w64 732#64), .val (.int .w64 608#64),
  .ptr 0 25504,
  .val (.int .w64 1017#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64),
  .ptr 0 21072,
  .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
  .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
  .val (.int .w64 0#64),
  .val (.int .w64 20159#64), .val (.int .w64 64434#64), .val (.int .w64 63934#64),
  .val (.int .w64 21438#64), .val (.int .w64 39294#64), .val (.int .w64 64855#64),
  .val (.int .w64 63994#64)
]

private def b185CopyCache (f : Nat → BitVec 128) : List (Nat × BitVec 128) := [
  (23952, f 1321), (23968, f 1322), (23984, f 1323), (24000, f 1324),
  (23520, f 1444), (23888, f 1317), (23904, f 1318), (23920, f 1319),
  (23936, f 1320), (23584, f 1448), (23824, f 1463), (23840, f 1464),
  (23856, f 1465), (23872, f 1466), (23760, f 1459), (23792, f 1461),
  (23776, f 1460), (23664, f 1453), (23808, f 1462), (23632, f 1451),
  (23680, f 1454), (23728, f 1457), (23648, f 1452), (23696, f 1455),
  (23744, f 1458), (23536, f 1445), (23712, f 1456), (23504, f 1443),
  (23552, f 1446), (23600, f 1449), (23616, f 1450), (23568, f 1447)
]

private theorem part1_b183_step (zetaPtr : BitVec 64) (s0 s1 : BitVec 128) :
    (promoteBlock (keptAllocaPlan 25440) 183 blk183).ops =
      (blk183.ops.take 8).map .orig ++
        (.orig (.call 0 1 [7, 3, 1])) :: (blk183.ops.drop 9).map .orig ∧
    blk183.term = .br 184 [63, 61, 55, 39, 100, 67, 28, 98, 52, 36, 90, 32, 57, 50] ∧
    ∃ senvPre,
      stepLogOps p1AllocaMap (fun _ => none) 25440 (blk183.ops.take 8)
        (b183EntrySArgs zetaPtr).reverse = some (senvPre, []) ∧
      [7, 3, 1].map (symEnvGet senvPre) =
        [.ptr 0 2384, .val (.int .w64 0#64), .val (.int .w64 2048#64)] ∧
      ∀ rv0 : Val, ∃ senvPost,
        stepLogOps p1AllocaMap (p1R128 s0 s1) 25440 (blk183.ops.drop 9) (.val rv0 :: senvPre) =
          some (senvPost, b183PostWrites s0 s1) ∧
        [63, 61, 55, 39, 100, 67, 28, 98, 52, 36, 90, 32, 57, 50].map (symEnvGet senvPost) =
          b184InitSArgs zetaPtr :=
  ⟨rfl, rfl, _, rfl, rfl, fun _ => ⟨_, rfl, rfl⟩⟩

private theorem part1_b184_b185_step (ab0 zetaPtr : BitVec 64) :
    (promoteBlock (keptAllocaPlan 25440) 184 blk184).ops =
      (blk184.ops.take 20).map .orig ++
        (.orig (.call 9 2 [23, 22, 21, 11, 10])) ::
        (((blk184.ops.drop 21).take 24).map .orig ++
          (.orig (.call 9 2 [14, 12, 8, 10, 6])) :: (blk184.ops.drop 46).map .orig) ∧
    blk184.term = .br 185 [43, 48, 106, 13, 3, 103, 0, 8, 67, 5, 58, 56, 53, 38, 33, 28, 23, 18] ∧
    (promoteBlock (keptAllocaPlan 25440) 185 blk185).ops = blk185.ops.map .orig ++ [] ∧
    blk185.term = .br 186 [98, 97, 96, 54, 95, 94, 79, 69, 93, 91, 74, 64, 90, 49, 44, 39, 34, 29, 24, 86, 19, 85, 84, 83, 82, 81, 59] ∧
    ∃ senvC1,
      stepLogOps p1AllocaMap (fun _ => none) 25440 (blk184.ops.take 20)
        (b184InitSArgs zetaPtr).reverse = some (senvC1, b184C1Writes) ∧
      [23, 22, 21, 11, 10].map (symEnvGet senvC1) =
        [.ptr 0 23504, .ptr 0 23088, .val (.int .w64 128#64), .ptr 0 23216, .val (.int .w64 128#64)] ∧
      ∀ rv1 : Val, ∃ senvC2,
        stepLogOps p1AllocaMap (fun _ => none) 25440 ((blk184.ops.drop 21).take 24)
          (.val rv1 :: senvC1) = some (senvC2, b184C2Writes) ∧
        [14, 12, 8, 10, 6].map (symEnvGet senvC2) =
          [.ptr 0 23504, .ptr 0 23344, .val (.int .w64 128#64), .ptr 0 21072, .val (.int .w64 128#64)] ∧
        ∀ (rv2 : Val) (f : Nat → BitVec 128),
          let sb0 : SymBuf := { base := ab0, len := 25440, chunk16 := some f }
          ∃ senv184 sbufs184 senv185,
            stepMlKemOpsFast (fun _ => none) p1AllocaMap (blk184.ops.drop 46)
              (.val rv2 :: senvC2) [sb0] = some (senv184, sbufs184) ∧
            stepMlKemOpsFast (fun _ => none) p1AllocaMap blk185.ops
              ([43, 48, 106, 13, 3, 103, 0, 8, 67, 5, 58, 56, 53, 38, 33, 28, 23, 18].map
                (symEnvGet senv184)).reverse sbufs184 =
              some (senv185, [{ sb0 with cache16 := b185CopyCache f }]) ∧
            [98, 97, 96, 54, 95, 94, 79, 69, 93, 91, 74, 64, 90, 49, 44, 39, 34, 29, 24, 86, 19,
              85, 84, 83, 82, 81, 59].map (symEnvGet senv185) = b186EntrySArgs zetaPtr :=
  ⟨rfl, rfl, rfl, rfl, _, rfl, rfl, fun _ => ⟨_, rfl, rfl, fun _ _ => ⟨_, _, _, rfl, rfl, rfl⟩⟩⟩

private theorem drop_take_add {bs : List (BitVec 8)} {a n m : Nat} :
    (bs.drop a).take (n + m) = (bs.drop a).take n ++ (bs.drop (a + n)).take m := by
  have h1 : ((bs.drop a).take (n + m)).take n = (bs.drop a).take n := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have h2 : ((bs.drop a).take (n + m)).drop n = (bs.drop (a + n)).take m := by
    rw [List.drop_take, List.drop_drop, show n + m - n = m by omega]
  rw [← h1, ← h2, List.take_append_drop]

private theorem applyByteWrites_drop_take_hit (bases : Nat → BitVec 64) (bs : List (BitVec 8))
    (ws1 ws2 : List ByteWrite) (bw : ByteWrite)
    (hFits : ∀ w ∈ ws1 ++ bw :: ws2, w.off + w.w.bytes ≤ bs.length)
    (hAfter : ∀ w ∈ ws2, bw.off + bw.w.bytes ≤ w.off ∨ w.off + w.w.bytes ≤ bw.off) :
    ((applyByteWrites bases bs (ws1 ++ bw :: ws2)).drop bw.off).take bw.w.bytes =
      Val.encodeLE bw.w (bw.val.eval bases) := by
  rw [applyByteWrites_append]
  set bs1 := applyByteWrites bases bs ws1
  have hLen1 : bs1.length = bs.length :=
    applyByteWrites_length bases bs ws1 (fun w hw => hFits w (List.mem_append_left _ hw))
  have hBwFits : bw.off + bw.w.bytes ≤ bs1.length := by
    rw [hLen1]; exact hFits bw (List.mem_append_right _ (List.Mem.head _))
  have hEnc : (Val.encodeLE bw.w (bw.val.eval bases)).length = bw.w.bytes :=
    Val.encodeLE_length bw.w _
  simp only [applyByteWrites]
  set bs2 := updateBytes bs1 bw.off (Val.encodeLE bw.w (bw.val.eval bases))
  have hLen2 : bs2.length = bs1.length := updateBytes_length' (by omega)
  rw [applyByteWrites_drop_take_disjoint bases bs2 ws2 bw.off bw.w.bytes
        (fun w hw => by rw [hLen2, hLen1]; exact hFits w (List.mem_append_right _ (List.Mem.tail _ hw)))
        hAfter]
  simpa [bs2, hEnc] using updateBytes_drop_take_self (bs := bs1)
    (patch := Val.encodeLE bw.w (bw.val.eval bases)) (off := bw.off) (by omega)

private theorem b183PostWrites_fits (s0 s1 : BitVec 128) :
    ∀ bw ∈ b183PostWrites s0 s1, bw.off + bw.w.bytes ≤ 25440 := by
  intro bw hbw; simp only [b183PostWrites, List.mem_cons, List.not_mem_nil, or_false] at hbw
  rcases hbw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [MemW.bytes]; decide)

private theorem b183PostWrites_written (s0 s1 : BitVec 128) :
    ∀ bw ∈ b183PostWrites s0 s1, ∀ idx, bw.off ≤ idx → idx < bw.off + bw.w.bytes →
      kyberKgNoiseEWritten idx := by
  intro bw hbw idx hlo hhi
  simp only [b183PostWrites, List.mem_cons, List.not_mem_nil, or_false] at hbw
  rcases hbw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [MemW.bytes, kyberKgNoiseEWritten] at hlo hhi ⊢; omega)

private theorem b184C1Writes_fits : ∀ bw ∈ b184C1Writes, bw.off + bw.w.bytes ≤ 25440 := by
  intro bw hbw; simp only [b184C1Writes, List.mem_cons, List.not_mem_nil, or_false] at hbw
  rcases hbw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem b184C1Writes_written :
    ∀ bw ∈ b184C1Writes, ∀ idx, bw.off ≤ idx → idx < bw.off + bw.w.bytes →
      kyberKgNoiseEWritten idx := by
  intro bw hbw idx hlo hhi
  simp only [b184C1Writes, List.mem_cons, List.not_mem_nil, or_false] at hbw
  rcases hbw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [MemW.bytes, kyberKgNoiseEWritten] at hlo hhi ⊢; omega)

private theorem b184C2Writes_fits : ∀ bw ∈ b184C2Writes, bw.off + bw.w.bytes ≤ 25440 := by
  intro bw hbw; simp only [b184C2Writes, List.mem_cons, List.not_mem_nil, or_false] at hbw
  rcases hbw with rfl | rfl | rfl | rfl <;> decide

private theorem b184C2Writes_written :
    ∀ bw ∈ b184C2Writes, ∀ idx, bw.off ≤ idx → idx < bw.off + bw.w.bytes →
      kyberKgNoiseEWritten idx := by
  intro bw hbw idx hlo hhi
  simp only [b184C2Writes, List.mem_cons, List.not_mem_nil, or_false] at hbw
  rcases hbw with rfl | rfl | rfl | rfl <;>
    (simp only [MemW.bytes, kyberKgNoiseEWritten] at hlo hhi ⊢; omega)

private theorem b183PostWrites_msgs (bases : Nat → BitVec 64) {bs sigma : List (BitVec 8)}
    (hLen : bs.length = 25440) (hSigLen : sigma.length = 32) :
    let s0 := word128OfBytesLE sigma 0
    let s1 := word128OfBytesLE sigma 16
    let bs' := applyByteWrites bases bs (b183PostWrites s0 s1)
    (bs'.drop 25040).take 33 = sigma ++ [4#8] ∧
    (bs'.drop 25073).take 33 = sigma ++ [5#8] ∧
    (bs'.drop 25106).take 33 = sigma ++ [6#8] ∧
    (bs'.drop 25139).take 33 = sigma ++ [7#8] := by
  intro s0 s1 bs'
  have hLen' : bs'.length = 25440 := by
    rw [applyByteWrites_length bases bs _ (fun w hw => by rw [hLen]; exact b183PostWrites_fits s0 s1 w hw), hLen]
  have hFits : ∀ w ∈ b183PostWrites s0 s1, w.off + w.w.bytes ≤ bs.length :=
    fun w hw => by rw [hLen]; exact b183PostWrites_fits s0 s1 w hw
  have hSigApp := leBytes128_sigma_append hSigLen
  have hHit : ∀ (k : Nat) (hk : k < (b183PostWrites s0 s1).length),
      let bw := (b183PostWrites s0 s1)[k]'hk
      (∀ w ∈ (b183PostWrites s0 s1).drop (k + 1),
        bw.off + bw.w.bytes ≤ w.off ∨ w.off + w.w.bytes ≤ bw.off) →
      (bs'.drop bw.off).take bw.w.bytes = Val.encodeLE bw.w (bw.val.eval bases) := by
    intro k hk bw hDisj
    have hSplit : b183PostWrites s0 s1 =
        (b183PostWrites s0 s1).take k ++ bw :: (b183PostWrites s0 s1).drop (k + 1) := by
      have h1 := (List.take_append_drop k (b183PostWrites s0 s1)).symm
      have h2 : (b183PostWrites s0 s1).drop k = bw :: (b183PostWrites s0 s1).drop (k + 1) :=
        List.drop_eq_getElem_cons hk
      rwa [h2] at h1
    dsimp only [bs']
    conv_lhs => rw [hSplit]
    exact applyByteWrites_drop_take_hit bases bs _ _ bw (by rw [← hSplit]; exact hFits) hDisj
  have mkMsg : ∀ (off : Nat) (kLo kHi kB : Nat) (hkLo : kLo < (b183PostWrites s0 s1).length)
      (hkHi : kHi < (b183PostWrites s0 s1).length) (hkB : kB < (b183PostWrites s0 s1).length)
      (b : BitVec 8),
      (b183PostWrites s0 s1)[kLo]'hkLo = ⟨.w128, off, .val (.v128 s0)⟩ →
      (b183PostWrites s0 s1)[kHi]'hkHi = ⟨.w128, off + 16, .val (.v128 s1)⟩ →
      (b183PostWrites s0 s1)[kB]'hkB = ⟨.w8, off + 32, .val (.int .w8 b)⟩ →
      (∀ w ∈ (b183PostWrites s0 s1).drop (kLo + 1), off + 16 ≤ w.off ∨ w.off + w.w.bytes ≤ off) →
      (∀ w ∈ (b183PostWrites s0 s1).drop (kHi + 1), off + 32 ≤ w.off ∨ w.off + w.w.bytes ≤ off + 16) →
      (∀ w ∈ (b183PostWrites s0 s1).drop (kB + 1), off + 33 ≤ w.off ∨ w.off + w.w.bytes ≤ off + 32) →
      off + 33 ≤ 25440 →
      (bs'.drop off).take 33 = sigma ++ [b] := by
    intro off kLo kHi kB hkLo hkHi hkB b hLo hHi hB dLo dHi dB hOff
    have pLo := hHit kLo hkLo (by rw [hLo]; exact dLo)
    have pHi := hHit kHi hkHi (by rw [hHi]; exact dHi)
    have pB := hHit kB hkB (by rw [hB]; exact dB)
    rw [hLo] at pLo; rw [hHi] at pHi; rw [hB] at pB
    dsimp only [MemW.bytes, SymVal.eval] at pLo pHi pB
    rw [show (33 : Nat) = 16 + (16 + 1) by rfl,
        drop_take_add, drop_take_add,
        show off + 16 + 16 = off + 32 by omega,
        pLo, pHi, pB, ← List.append_assoc, hSigApp]
    rfl
  have hPostLen : (b183PostWrites s0 s1).length = 38 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact mkMsg 25040 2 8 0 (by omega) (by omega) (by omega) 4#8 rfl rfl rfl
      (by intro w hw; simp only [b183PostWrites, List.drop, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only [MemW.bytes]; decide))
      (by intro w hw; simp only [b183PostWrites, List.drop, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only [MemW.bytes]; decide))
      (by intro w hw; simp only [b183PostWrites, List.drop, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only [MemW.bytes]; decide))
      (by decide)
  · exact mkMsg 25073 3 9 1 (by omega) (by omega) (by omega) 5#8 rfl rfl rfl
      (by intro w hw; simp only [b183PostWrites, List.drop, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only [MemW.bytes]; decide))
      (by intro w hw; simp only [b183PostWrites, List.drop, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only [MemW.bytes]; decide))
      (by intro w hw; simp only [b183PostWrites, List.drop, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only [MemW.bytes]; decide))
      (by decide)
  · exact mkMsg 25106 4 10 6 (by omega) (by omega) (by omega) 6#8 rfl rfl rfl
      (by intro w hw; simp only [b183PostWrites, List.drop, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only [MemW.bytes]; decide))
      (by intro w hw; simp only [b183PostWrites, List.drop, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only [MemW.bytes]; decide))
      (by intro w hw; simp only [b183PostWrites, List.drop, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only [MemW.bytes]; decide))
      (by decide)
  · exact mkMsg 25139 5 11 7 (by omega) (by omega) (by omega) 7#8 rfl rfl rfl
      (by intro w hw; simp only [b183PostWrites, List.drop, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only [MemW.bytes]; decide))
      (by intro w hw; simp only [b183PostWrites, List.drop, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only [MemW.bytes]; decide))
      (by intro w hw; simp only [b183PostWrites, List.drop, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only [MemW.bytes]; decide))
      (by decide)

private theorem symVal_eval_ptr (bases : Nat → BitVec 64) (i off : Nat) :
    (SymVal.ptr i off).eval bases = .int .w64 (bases i + BitVec.ofNat 64 off) := by
  cases off with
  | zero => simp [SymVal.eval]
  | succ _ => rfl

private theorem applyByteWrites_desc32 (bases : Nat → BitVec 64) {bs : List (BitVec 8)}
    (hLen : bs.length = 25440) (o0 o1 : Nat) :
    let ws : List ByteWrite := [
      ⟨.w64, 23504, .ptr 0 o0⟩,
      ⟨.w64, 23512, .val (.int .w64 33#64)⟩,
      ⟨.w64, 23520, .ptr 0 o1⟩,
      ⟨.w64, 23528, .val (.int .w64 33#64)⟩
    ]
    ((applyByteWrites bases bs ws).drop 23504).take 32 =
      keccakSlicePairBytes (bases 0 + BitVec.ofNat 64 o0) 33 (bases 0 + BitVec.ofNat 64 o1) 33 := by
  intro ws
  have hFits : ∀ w ∈ ws, w.off + w.w.bytes ≤ bs.length := by
    intro w hw; rw [hLen]
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> (dsimp only [MemW.bytes]; decide)
  have h0 : ((applyByteWrites bases bs ws).drop 23504).take 8 =
      leBytes64 (bases 0 + BitVec.ofNat 64 o0) := by
    have h := applyByteWrites_drop_take_hit bases bs [] (ws.drop 1) ⟨.w64, 23504, .ptr 0 o0⟩ hFits
      (by intro w hw; simp only [ws, List.drop, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl <;> (dsimp only [MemW.bytes]; decide))
    simpa [ws, leBytes64_eq_encodeLE, symVal_eval_ptr] using h
  have h1 : ((applyByteWrites bases bs ws).drop 23512).take 8 = leBytes64 33#64 := by
    have h := applyByteWrites_drop_take_hit bases bs (ws.take 1) (ws.drop 2)
      ⟨.w64, 23512, .val (.int .w64 33#64)⟩ hFits
      (by intro w hw; simp only [ws, List.drop, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> (dsimp only [MemW.bytes]; decide))
    simpa [ws, leBytes64_eq_encodeLE, SymVal.eval] using h
  have h2 : ((applyByteWrites bases bs ws).drop 23520).take 8 =
      leBytes64 (bases 0 + BitVec.ofNat 64 o1) := by
    have h := applyByteWrites_drop_take_hit bases bs (ws.take 2) (ws.drop 3)
      ⟨.w64, 23520, .ptr 0 o1⟩ hFits
      (by intro w hw; simp only [ws, List.drop, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl; dsimp only [MemW.bytes]; decide)
    simpa [ws, leBytes64_eq_encodeLE, symVal_eval_ptr] using h
  have h3 : ((applyByteWrites bases bs ws).drop 23528).take 8 = leBytes64 33#64 := by
    have h := applyByteWrites_drop_take_hit bases bs (ws.take 3) []
      ⟨.w64, 23528, .val (.int .w64 33#64)⟩ hFits (by intro w hw; cases hw)
    simpa [ws, leBytes64_eq_encodeLE, SymVal.eval] using h
  rw [show (32 : Nat) = 8 + (8 + (8 + 8)) by rfl,
      drop_take_add, drop_take_add, drop_take_add,
      show 23504 + 8 = 23512 by rfl, show 23512 + 8 = 23520 by rfl, show 23520 + 8 = 23528 by rfl,
      h0, h1, h2, h3]
  simp only [keccakSlicePairBytes, List.append_assoc]

private theorem b185CopyCache_keys_written (f : Nat → BitVec 128) :
    ∀ p ∈ b185CopyCache f, 23504 ≤ p.1 ∧ p.1 + 16 ≤ 24016 := by
  intro p hp
  simp only [b185CopyCache, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)

private theorem b185CopyCache_sha (f : Nat → BitVec 128) :
    (∀ j : Fin 8, lookupNat (b185CopyCache f) (23504 + 16 * j.val) = some (f (1443 + j.val))) ∧
    (∀ j : Fin 8, lookupNat (b185CopyCache f) (23632 + 16 * j.val) = some (f (1451 + j.val))) ∧
    (∀ j : Fin 8, lookupNat (b185CopyCache f) (23760 + 16 * j.val) = some (f (1459 + j.val))) ∧
    (∀ j : Fin 8, lookupNat (b185CopyCache f) (23888 + 16 * j.val) = some (f (1317 + j.val))) := by
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩ <;>
    (fin_cases j <;> rfl)

/-- Part 1a (`b183` → `b184`): runs `memset(0, 2048)` on `[2384..4432)`, packs `sigma‖4..7` at
    `[25040..25172)`, zeroes scratch buffers, preserves everything outside `kyberKgNoiseEWritten`,
    and jumps to `b184` with `(b184InitSArgs zetaPtr).map (SymVal.eval bases)`. -/
private theorem kyberKgV5_b183_to_b184_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetaPtr : BitVec 64} {sigma stack0 : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hMemset : KyberKgMemset2048Ok envCtx)
    (hAb : (ab 0).toNat + 25440 ≤ 2 ^ 64)
    (hLen0 : stack0.length = 25440)
    (hSigLen : sigma.length = 32)
    (hSig : (stack0.drop 21008).take 32 = sigma)
    (hCont : ∀ stack2 : List (BitVec 8),
      stack2.length = 25440 →
      (∀ idx, ¬ kyberKgNoiseEWritten idx → stack2[idx]? = stack0[idx]?) →
      (stack2.drop 25040).take 33 = sigma ++ [4#8] →
      (stack2.drop 25073).take 33 = sigma ++ [5#8] →
      (stack2.drop 25106).take 33 = sigma ++ [6#8] →
      (stack2.drop 25139).take 33 = sigma ++ [7#8] →
      (ptsTo (ab 0) .full stack2 ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
          post tailPost 184 ((b184InitSArgs zetaPtr).map (SymVal.eval (fun _ => ab 0))) regs) :
    (ptsTo (ab 0) .full stack0 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
        post tailPost 183
        [.int .w64 zetaPtr, .int .w64 (ab 0 + 25040#64), .int .w64 (ab 0 + 25504#64)] regs := by
  let bases : Nat → BitVec 64 := fun _ => ab 0
  have hB0 : bases 0 = ab 0 := rfl
  have hAlloca : ∀ slot sv, p1AllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h; cases slot with
    | zero => cases h; rfl
    | succ _ => cases h
  let s0 := word128OfBytesLE sigma 0
  let s1 := word128OfBytesLE sigma 16
  rcases part1_b183_step zetaPtr s0 s1 with
    ⟨hOps183, hTerm183, senvPre, hPre183, hCall0Args, hPost183All⟩
  refine Entails.trans ?_ (arm64WpPromotedBlock_step (fn := mlkemV5KyberKg_l1)
    (plan := keptAllocaPlan 25440) checkMem2Reg_kyberKg_noiseE)
  rw [evalPromotedBlockStep_of_eq _ _ _ _ _ 183 blk183_eq, hOps183]
  have hArgs183 : ([.int .w64 zetaPtr, .int .w64 (ab 0 + 25040#64), .int .w64 (ab 0 + 25504#64)] : List Val).reverse =
      (b183EntrySArgs zetaPtr).reverse.map (SymVal.eval bases) := rfl
  rw [hArgs183]
  refine arm64WpFuncM_of_stepLogOps hB0 hAlloca hLen0 (by decide)
    (fun _ _ h => by cases h) (fun _ h => by cases h) hPre183 ?_
  simp only [applyByteWrites]
  dsimp only [evalPromotedOps]
  have hCall0Ev : envGetList (senvPre.map (SymVal.eval bases)) [7, 3, 1] =
      [.int .w64 (ab 0 + 2384#64), .int .w64 0#64, .int .w64 2048#64] := by
    rw [MlKemV5BufSim.envGetList_map_symVal, hCall0Args]; rfl
  rw [hCall0Ev]
  rcases hMemset ((stack0.drop 2384).take 2048) (by simp [hLen0]) with
    ⟨specM, hCallM, hPreM, hPostM⟩
  refine arm64WpFuncM_call specM hCallM
    (F := (ptsTo (ab 0) .full (stack0.take 2384) ∗
      ptsTo (ab 0 + 4432#64) .full (stack0.drop 4432)) ∗ F) ?_ ?_
  · refine Entails.trans (sepConj_mono_left _ (ptsTo_split_sub (off := 2384) (len := 2048)
      (by omega) (by omega))) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (ab 0 + 2384#64) .full ((stack0.drop 2384).take 2048) ∗
        ((ptsTo (ab 0) .full (stack0.take 2384) ∗
          ptsTo (ab 0 + 4432#64) .full (stack0.drop 4432)) ∗ F)) ?_
    exact sepConj_mono_left _ (hPreM (ab 0 + 2384#64) (bitvec64_add_toNat_le hAb (by decide) (by decide)))
  intro retsM
  refine Entails.trans (sepConj_mono_right _ (hPostM (ab 0 + 2384#64) retsM)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜∃ rv, retsM = [rv]⌝ ∗
      ((ptsTo (ab 0 + 2384#64) .full (List.replicate 2048 0#8) ∗
        (ptsTo (ab 0) .full (stack0.take 2384) ∗
          ptsTo (ab 0 + 4432#64) .full (stack0.drop 4432))) ∗ F)) ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨rv0, hRetsM⟩ => ?_
  subst hRetsM
  refine Entails.trans (sepConj_mono_left _ (ptsTo_join_sub (off := 2384) (len := 2048)
    (by omega) (by omega) (List.length_replicate))) ?_
  obtain ⟨stack1, hEq1⟩ : ∃ s, s = updateBytes stack0 2384 (List.replicate 2048 0#8) := ⟨_, rfl⟩
  rw [← hEq1]
  have hLen1 : stack1.length = 25440 := by
    rw [hEq1, updateBytes_length' (by simp [hLen0]), hLen0]
  have hPres1 : ∀ idx, ¬ kyberKgNoiseEWritten idx → stack1[idx]? = stack0[idx]? := by
    intro idx hNot
    rw [hEq1]
    exact updateBytes_getElem?_outside (by simp [hLen0])
      (by simp only [List.length_replicate]; simp only [kyberKgNoiseEWritten] at hNot; omega)
  have hSig1 : (stack1.drop 21008).take 32 = sigma := by
    rw [hEq1, ← hSig]
    exact updateBytes_drop_take_disjoint (by simp [hLen0]) (by simp)
  rcases hPost183All rv0 with ⟨senvPost, hPost183, hExit183⟩
  have hReads1 : ∀ off v, p1R128 s0 s1 off = some v →
      (stack1.drop off).take 16 = Val.encodeLE .w128 (.v128 v) := by
    intro off v hR
    unfold p1R128 at hR
    split at hR <;> cases hR
    · have hS0 : (stack1.drop 21008).take 16 = (sigma.drop 0).take 16 := by
        have := congrArg (fun l => l.take 16) hSig1
        simpa [List.take_take] using this
      rw [hS0, word128OfBytesLE_encodeLE_seg (by omega)]
    · have hS1 : (stack1.drop 21024).take 16 = (sigma.drop 16).take 16 := by
        have := congrArg (fun l => (l.drop 16).take 16) hSig1
        rw [List.drop_take, List.drop_drop, List.take_take] at this
        simpa using this
      rw [hS1, word128OfBytesLE_encodeLE_seg (by omega)]
  have hNoOv1 : ∀ bw ∈ b183PostWrites s0 s1, ∀ off v, p1R128 s0 s1 off = some v →
      bw.off + bw.w.bytes ≤ off ∨ off + 16 ≤ bw.off := by
    intro bw hbw off v hR
    unfold p1R128 at hR
    split at hR <;> cases hR <;>
    · simp only [b183PostWrites, List.mem_cons, List.not_mem_nil, or_false] at hbw
      rcases hbw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only [MemW.bytes]; decide)
  have hEnv183 : ([rv0].reverse ++ senvPre.map (SymVal.eval bases)) =
      (.val rv0 :: senvPre).map (SymVal.eval bases) := rfl
  rw [hEnv183, ← List.append_nil ((blk183.ops.drop 9).map PromotedOp.orig)]
  refine arm64WpFuncM_of_stepLogOps hB0 hAlloca hLen1 (by decide) hReads1 hNoOv1 hPost183 ?_
  obtain ⟨stack2, hEq2⟩ : ∃ s, s = applyByteWrites bases stack1 (b183PostWrites s0 s1) := ⟨_, rfl⟩
  rw [← hEq2]
  have hLen2 : stack2.length = 25440 := by
    rw [hEq2, applyByteWrites_length bases stack1 _ (fun w hw => by rw [hLen1]; exact b183PostWrites_fits s0 s1 w hw), hLen1]
  have hPres2 : ∀ idx, ¬ kyberKgNoiseEWritten idx → stack2[idx]? = stack0[idx]? := by
    intro idx hNot
    rw [hEq2, ← hPres1 idx hNot]
    exact applyByteWrites_getElem?_outside bases stack1 _ idx
      (fun w hw => by rw [hLen1]; exact b183PostWrites_fits s0 s1 w hw)
      (fun w hw => by
        by_contra hIn; push Not at hIn
        exact hNot (b183PostWrites_written s0 s1 w hw idx hIn.1 hIn.2))
  have ⟨hM4_2, hM5_2, hM6_2, hM7_2⟩ := b183PostWrites_msgs bases hLen1 hSigLen
  simp only [evalPromotedOps, hTerm183, evalPromotedTerm]
  rw [arm64WpFuncM_ret]
  dsimp only
  rw [MlKemV5BufSim.envGetList_map_symVal, hExit183]
  exact hCont stack2 hLen2 hPres2 (hEq2.symm ▸ hM4_2) (hEq2.symm ▸ hM5_2) (hEq2.symm ▸ hM6_2) (hEq2.symm ▸ hM7_2)

/-- Part 1b (`b184..b185` → `b186`): runs `2× keccak2<136, 0x1f>` on `sigma‖4..7`, copies the
    `4 × 128` B SHAKE256 outputs into `[23504..24016)`, preserves every byte outside
    `kyberKgNoiseEWritten`, and jumps to `b186` with `b186ArgsVal (ab 0) zetaPtr 0`. -/
private theorem kyberKgV5_b184_to_b186_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetaPtr : BitVec 64} {sigma stack0 stack2 : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hKeccak : KyberKgKeccak136_1fOk envCtx)
    (hAb : (ab 0).toNat + 25440 ≤ 2 ^ 64)
    (hSigLen : sigma.length = 32)
    (hLen2 : stack2.length = 25440)
    (hPres2 : ∀ idx, ¬ kyberKgNoiseEWritten idx → stack2[idx]? = stack0[idx]?)
    (hM4_2 : (stack2.drop 25040).take 33 = sigma ++ [4#8])
    (hM5_2 : (stack2.drop 25073).take 33 = sigma ++ [5#8])
    (hM6_2 : (stack2.drop 25106).take 33 = sigma ++ [6#8])
    (hM7_2 : (stack2.drop 25139).take 33 = sigma ++ [7#8])
    (hCont : ∀ stackP : List (BitVec 8),
      stackP.length = 25440 →
      (∀ idx, idx < 25440 → ¬ kyberKgNoiseEWritten idx → stackP[idx]? = stack0[idx]?) →
      (∀ r : Fin 4, (stackP.drop (23504 + 128 * r.val)).take 128 =
        shake256List 128 (sigma ++ [BitVec.ofNat 8 (4 + r.val)])) →
      (ptsTo (ab 0) .full stackP ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
          post tailPost 186 (b186ArgsVal (ab 0) zetaPtr 0) regs) :
    (ptsTo (ab 0) .full stack2 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
        post tailPost 184 ((b184InitSArgs zetaPtr).map (SymVal.eval (fun _ => ab 0))) regs := by
  let bases : Nat → BitVec 64 := fun _ => ab 0
  have hB0 : bases 0 = ab 0 := rfl
  have hAlloca : ∀ slot sv, p1AllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h; cases slot with
    | zero => cases h; rfl
    | succ _ => cases h
  rcases part1_b184_b185_step (ab 0) zetaPtr with
    ⟨hOps184, hTerm184, hOps185, hTerm185, senvC1, hC1Step, hC1Args, hC2All⟩
  -- Step 1: Enter b184, step ops[0..19]
  refine Entails.trans ?_ (arm64WpPromotedBlock_step (fn := mlkemV5KyberKg_l1)
    (plan := keptAllocaPlan 25440) checkMem2Reg_kyberKg_noiseE)
  rw [evalPromotedBlockStep_of_eq _ _ _ _ _ 184 blk184_eq, hOps184, ← List.map_reverse]
  refine arm64WpFuncM_of_stepLogOps hB0 hAlloca hLen2 (by decide)
    (fun _ _ h => by cases h) (fun _ _ _ _ h => by cases h) hC1Step ?_
  obtain ⟨stack3, hEq3⟩ : ∃ s, s = applyByteWrites bases stack2 b184C1Writes := ⟨_, rfl⟩
  rw [← hEq3]
  have hLen3 : stack3.length = 25440 := by
    rw [hEq3, applyByteWrites_length bases stack2 _ (fun w hw => by rw [hLen2]; exact b184C1Writes_fits w hw), hLen2]
  have hPres3 : ∀ idx, ¬ kyberKgNoiseEWritten idx → stack3[idx]? = stack0[idx]? := by
    intro idx hNot
    rw [hEq3, ← hPres2 idx hNot]
    exact applyByteWrites_getElem?_outside bases stack2 _ idx
      (fun w hw => by rw [hLen2]; exact b184C1Writes_fits w hw)
      (fun w hw => by
        by_contra hIn; push Not at hIn
        exact hNot (b184C1Writes_written w hw idx hIn.1 hIn.2))
  have hC1DisjMsg : ∀ a len, 25040 ≤ a → ((stack3.drop a).take len) = ((stack2.drop a).take len) := by
    intro a len ha
    rw [hEq3]
    exact applyByteWrites_drop_take_disjoint bases stack2 _ a len
      (fun w hw => by rw [hLen2]; exact b184C1Writes_fits w hw)
      (fun w hw => by
        simp only [b184C1Writes, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (simp only [MemW.bytes]; omega))
  have hM4_3 : (stack3.drop 25040).take 33 = sigma ++ [4#8] := by rw [hC1DisjMsg 25040 33 (by omega), hM4_2]
  have hM5_3 : (stack3.drop 25073).take 33 = sigma ++ [5#8] := by rw [hC1DisjMsg 25073 33 (by omega), hM5_2]
  have hM6_3 : (stack3.drop 25106).take 33 = sigma ++ [6#8] := by rw [hC1DisjMsg 25106 33 (by omega), hM6_2]
  have hM7_3 : (stack3.drop 25139).take 33 = sigma ++ [7#8] := by rw [hC1DisjMsg 25139 33 (by omega), hM7_2]
  have hDesc1 : (stack3.drop 23504).take 32 =
      keccakSlicePairBytes (ab 0 + 25040#64) 33 (ab 0 + 25073#64) 33 := by
    have hSplitC1 : b184C1Writes = b184C1Writes.take 6 ++ b184C1Writes.drop 6 := rfl
    rw [hEq3, hSplitC1, applyByteWrites_append]
    have hLen3a : (applyByteWrites bases stack2 (b184C1Writes.take 6)).length = 25440 := by
      rw [applyByteWrites_length bases stack2 _ (fun w hw => by
        rw [hLen2]; exact b184C1Writes_fits w (List.mem_of_mem_take hw)), hLen2]
    exact applyByteWrites_desc32 bases hLen3a 25040 25073
  -- Call 1: keccak2(desc1, out0=23088, 128, out1=23216, 128)
  dsimp only [evalPromotedOps]
  have hCall1Ev : envGetList (senvC1.map (SymVal.eval bases)) [23, 22, 21, 11, 10] =
      [.int .w64 (ab 0 + 23504#64), .int .w64 (ab 0 + 23088#64), .int .w64 128#64,
        .int .w64 (ab 0 + 23216#64), .int .w64 128#64] := by
    rw [MlKemV5BufSim.envGetList_map_symVal, hC1Args]; rfl
  rw [hCall1Ev]
  rcases hKeccak .full .full (ab 0 + 25040#64) (ab 0 + 25073#64)
      (sigma ++ [4#8]) (sigma ++ [5#8])
      ((stack3.drop 23088).take 128) ((stack3.drop 23216).take 128)
      (by simp [hSigLen]) (by simp [hSigLen]) (by simp [hLen3]) (by simp [hLen3])
      (bitvec64_add_toNat_le hAb (by decide) (by decide))
      (bitvec64_add_toNat_le hAb (by decide) (by decide)) with
    ⟨specK1, hCallK1, hPreK1, hPostK1⟩
  refine arm64WpFuncM_call specK1 hCallK1
    (F := ptsTo5Gaps (ab 0) stack3 23088 128 23216 128 23504 32 25040 33 25073 33 ∗ F) ?_ ?_
  · refine Entails.trans (sepConj_mono_left _ (ptsTo_split5 (o1 := 23088) (l1 := 128)
      (o2 := 23216) (l2 := 128) (o3 := 23504) (l3 := 32) (o4 := 25040) (l4 := 33)
      (o5 := 25073) (l5 := 33) (by omega) (by decide) (by decide) (by decide) (by decide) (by omega))) ?_
    rw [hDesc1, hM4_3, hM5_3]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (ab 0 + 23504#64) .full (keccakSlicePairBytes (ab 0 + 25040#64) 33 (ab 0 + 25073#64) 33) ∗
       ptsTo (ab 0 + 25040#64) .full (sigma ++ [4#8]) ∗
       ptsTo (ab 0 + 25073#64) .full (sigma ++ [5#8]) ∗
       ptsTo (ab 0 + 23088#64) .full ((stack3.drop 23088).take 128) ∗
       ptsTo (ab 0 + 23216#64) .full ((stack3.drop 23216).take 128)) ∗
      (ptsTo5Gaps (ab 0) stack3 23088 128 23216 128 23504 32 25040 33 25073 33 ∗ F)) ?_
    exact sepConj_mono_left _ (hPreK1 (ab 0 + 23504#64) (ab 0 + 23088#64) (ab 0 + 23216#64)
      (bitvec64_add_toNat_le hAb (by decide) (by decide))
      (bitvec64_add_toNat_le hAb (by decide) (by decide))
      (bitvec64_add_toNat_le hAb (by decide) (by decide)))
  intro retsK1
  refine Entails.trans (sepConj_mono_right _ (hPostK1 (ab 0 + 23504#64) (ab 0 + 23088#64) (ab 0 + 23216#64) retsK1)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜∃ rv, retsK1 = [rv]⌝ ∗
      ((ptsTo (ab 0 + 23088#64) .full (shake256List 128 (sigma ++ [4#8])) ∗
        ptsTo (ab 0 + 23216#64) .full (shake256List 128 (sigma ++ [5#8])) ∗
        ptsTo (ab 0 + 23504#64) .full (keccakSlicePairBytes (ab 0 + 25040#64) 33 (ab 0 + 25073#64) 33) ∗
        ptsTo (ab 0 + 25040#64) .full (sigma ++ [4#8]) ∗
        ptsTo (ab 0 + 25073#64) .full (sigma ++ [5#8]) ∗
        ptsTo5Gaps (ab 0) stack3 23088 128 23216 128 23504 32 25040 33 25073 33) ∗ F)) ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨rv1, hRetsK1⟩ => ?_
  subst hRetsK1
  rw [← hDesc1, ← hM4_3, ← hM5_3]
  refine Entails.trans (sepConj_mono_left _ (ptsTo_join5_upd12
    (o1 := 23088) (l1 := 128) (o2 := 23216) (l2 := 128) (o3 := 23504) (l3 := 32)
    (o4 := 25040) (l4 := 33) (o5 := 25073) (l5 := 33)
    (by omega) (by decide) (by decide) (by decide) (by decide) (by omega)
    (shake256List_length 128 _) (shake256List_length 128 _))) ?_
  obtain ⟨stack4, hEq4⟩ : ∃ s, s = updateBytes (updateBytes stack3 23088 (shake256List 128 (sigma ++ [4#8])))
      23216 (shake256List 128 (sigma ++ [5#8])) := ⟨_, rfl⟩
  rw [hM4_3, hM5_3, ← hEq4]
  have hLen4a : (updateBytes stack3 23088 (shake256List 128 (sigma ++ [4#8]))).length = 25440 := by
    rw [updateBytes_length' (by rw [shake256List_length, hLen3]; omega), hLen3]
  have hLen4 : stack4.length = 25440 := by
    rw [hEq4, updateBytes_length' (by rw [shake256List_length, hLen4a]; omega), hLen4a]
  have hPres4 : ∀ idx, ¬ kyberKgNoiseEWritten idx → stack4[idx]? = stack0[idx]? := by
    intro idx hNot
    rw [hEq4, ← hPres3 idx hNot]
    rw [updateBytes_getElem?_outside (by rw [shake256List_length, hLen4a]; omega)
          (by rw [shake256List_length]; simp only [kyberKgNoiseEWritten] at hNot; omega),
        updateBytes_getElem?_outside (by rw [shake256List_length, hLen3]; omega)
          (by rw [shake256List_length]; simp only [kyberKgNoiseEWritten] at hNot; omega)]
  have hK1a_4 : (stack4.drop 23088).take 128 = shake256List 128 (sigma ++ [4#8]) := by
    rw [hEq4, updateBytes_drop_take_disjoint (by rw [shake256List_length, hLen4a]; omega)
          (by rw [shake256List_length]; omega)]
    simpa [shake256List_length] using updateBytes_drop_take_self (bs := stack3)
      (patch := shake256List 128 (sigma ++ [4#8])) (off := 23088) (by rw [shake256List_length, hLen3]; omega)
  have hK1b_4 : (stack4.drop 23216).take 128 = shake256List 128 (sigma ++ [5#8]) := by
    rw [hEq4]
    simpa [shake256List_length] using updateBytes_drop_take_self
      (bs := updateBytes stack3 23088 (shake256List 128 (sigma ++ [4#8])))
      (patch := shake256List 128 (sigma ++ [5#8])) (off := 23216) (by rw [shake256List_length, hLen4a]; omega)
  have hM6_4 : (stack4.drop 25106).take 33 = sigma ++ [6#8] := by
    rw [hEq4,
        updateBytes_drop_take_disjoint (by rw [shake256List_length, hLen4a]; omega) (by rw [shake256List_length]; omega),
        updateBytes_drop_take_disjoint (by rw [shake256List_length, hLen3]; omega) (by rw [shake256List_length]; omega),
        hM6_3]
  have hM7_4 : (stack4.drop 25139).take 33 = sigma ++ [7#8] := by
    rw [hEq4,
        updateBytes_drop_take_disjoint (by rw [shake256List_length, hLen4a]; omega) (by rw [shake256List_length]; omega),
        updateBytes_drop_take_disjoint (by rw [shake256List_length, hLen3]; omega) (by rw [shake256List_length]; omega),
        hM7_3]
  -- Step 2: b184[21..44] -> descriptor 2
  rcases hC2All rv1 with ⟨senvC2, hC2Step, hC2Args, hCopyAll⟩
  have hEnv184_2 : ([rv1].reverse ++ senvC1.map (SymVal.eval bases)) =
      (.val rv1 :: senvC1).map (SymVal.eval bases) := rfl
  rw [hEnv184_2]
  refine arm64WpFuncM_of_stepLogOps hB0 hAlloca hLen4 (by decide)
    (fun _ _ h => by cases h) (fun _ _ _ _ h => by cases h) hC2Step ?_
  obtain ⟨stack5, hEq5⟩ : ∃ s, s = applyByteWrites bases stack4 b184C2Writes := ⟨_, rfl⟩
  rw [← hEq5]
  have hLen5 : stack5.length = 25440 := by
    rw [hEq5, applyByteWrites_length bases stack4 _ (fun w hw => by rw [hLen4]; exact b184C2Writes_fits w hw), hLen4]
  have hPres5 : ∀ idx, ¬ kyberKgNoiseEWritten idx → stack5[idx]? = stack0[idx]? := by
    intro idx hNot
    rw [hEq5, ← hPres4 idx hNot]
    exact applyByteWrites_getElem?_outside bases stack4 _ idx
      (fun w hw => by rw [hLen4]; exact b184C2Writes_fits w hw)
      (fun w hw => by
        by_contra hIn; push Not at hIn
        exact hNot (b184C2Writes_written w hw idx hIn.1 hIn.2))
  have hC2Disj : ∀ a len, (a + len ≤ 23504 ∨ 23536 ≤ a) →
      (stack5.drop a).take len = (stack4.drop a).take len := by
    intro a len hD
    rw [hEq5]
    exact applyByteWrites_drop_take_disjoint bases stack4 _ a len
      (fun w hw => by rw [hLen4]; exact b184C2Writes_fits w hw)
      (fun w hw => by
        simp only [b184C2Writes, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl|rfl|rfl|rfl <;> (simp only [MemW.bytes]; omega))
  have hK1a_5 : (stack5.drop 23088).take 128 = shake256List 128 (sigma ++ [4#8]) := by
    rw [hC2Disj 23088 128 (by omega), hK1a_4]
  have hK1b_5 : (stack5.drop 23216).take 128 = shake256List 128 (sigma ++ [5#8]) := by
    rw [hC2Disj 23216 128 (by omega), hK1b_4]
  have hM6_5 : (stack5.drop 25106).take 33 = sigma ++ [6#8] := by
    rw [hC2Disj 25106 33 (by omega), hM6_4]
  have hM7_5 : (stack5.drop 25139).take 33 = sigma ++ [7#8] := by
    rw [hC2Disj 25139 33 (by omega), hM7_4]
  have hDesc2 : (stack5.drop 23504).take 32 =
      keccakSlicePairBytes (ab 0 + 25106#64) 33 (ab 0 + 25139#64) 33 := by
    rw [hEq5]; exact applyByteWrites_desc32 bases hLen4 25106 25139
  -- Call 2: keccak2(desc2, out0=23344, 128, out1=21072, 128)
  dsimp only [evalPromotedOps]
  have hCall2Ev : envGetList (senvC2.map (SymVal.eval bases)) [14, 12, 8, 10, 6] =
      [.int .w64 (ab 0 + 23504#64), .int .w64 (ab 0 + 23344#64), .int .w64 128#64,
        .int .w64 (ab 0 + 21072#64), .int .w64 128#64] := by
    rw [MlKemV5BufSim.envGetList_map_symVal, hC2Args]; rfl
  rw [hCall2Ev]
  rcases hKeccak .full .full (ab 0 + 25106#64) (ab 0 + 25139#64)
      (sigma ++ [6#8]) (sigma ++ [7#8])
      ((stack5.drop 23344).take 128) ((stack5.drop 21072).take 128)
      (by simp [hSigLen]) (by simp [hSigLen]) (by simp [hLen5]) (by simp [hLen5])
      (bitvec64_add_toNat_le hAb (by decide) (by decide))
      (bitvec64_add_toNat_le hAb (by decide) (by decide)) with
    ⟨specK2, hCallK2, hPreK2, hPostK2⟩
  refine arm64WpFuncM_call specK2 hCallK2
    (F := ptsTo5Gaps (ab 0) stack5 21072 128 23344 128 23504 32 25106 33 25139 33 ∗ F) ?_ ?_
  · refine Entails.trans (sepConj_mono_left _ (ptsTo_split5 (o1 := 21072) (l1 := 128)
      (o2 := 23344) (l2 := 128) (o3 := 23504) (l3 := 32) (o4 := 25106) (l4 := 33)
      (o5 := 25139) (l5 := 33) (by omega) (by decide) (by decide) (by decide) (by decide) (by omega))) ?_
    rw [hDesc2, hM6_5, hM7_5]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (ab 0 + 23504#64) .full (keccakSlicePairBytes (ab 0 + 25106#64) 33 (ab 0 + 25139#64) 33) ∗
       ptsTo (ab 0 + 25106#64) .full (sigma ++ [6#8]) ∗
       ptsTo (ab 0 + 25139#64) .full (sigma ++ [7#8]) ∗
       ptsTo (ab 0 + 23344#64) .full ((stack5.drop 23344).take 128) ∗
       ptsTo (ab 0 + 21072#64) .full ((stack5.drop 21072).take 128)) ∗
      (ptsTo5Gaps (ab 0) stack5 21072 128 23344 128 23504 32 25106 33 25139 33 ∗ F)) ?_
    exact sepConj_mono_left _ (hPreK2 (ab 0 + 23504#64) (ab 0 + 23344#64) (ab 0 + 21072#64)
      (bitvec64_add_toNat_le hAb (by decide) (by decide))
      (bitvec64_add_toNat_le hAb (by decide) (by decide))
      (bitvec64_add_toNat_le hAb (by decide) (by decide)))
  intro retsK2
  refine Entails.trans (sepConj_mono_right _ (hPostK2 (ab 0 + 23504#64) (ab 0 + 23344#64) (ab 0 + 21072#64) retsK2)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜∃ rv, retsK2 = [rv]⌝ ∗
      ((ptsTo (ab 0 + 21072#64) .full (shake256List 128 (sigma ++ [7#8])) ∗
        ptsTo (ab 0 + 23344#64) .full (shake256List 128 (sigma ++ [6#8])) ∗
        ptsTo (ab 0 + 23504#64) .full (keccakSlicePairBytes (ab 0 + 25106#64) 33 (ab 0 + 25139#64) 33) ∗
        ptsTo (ab 0 + 25106#64) .full (sigma ++ [6#8]) ∗
        ptsTo (ab 0 + 25139#64) .full (sigma ++ [7#8]) ∗
        ptsTo5Gaps (ab 0) stack5 21072 128 23344 128 23504 32 25106 33 25139 33) ∗ F)) ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨rv2, hRetsK2⟩ => ?_
  subst hRetsK2
  rw [← hDesc2, ← hM6_5, ← hM7_5]
  refine Entails.trans (sepConj_mono_left _ (ptsTo_join5_upd12
    (o1 := 21072) (l1 := 128) (o2 := 23344) (l2 := 128) (o3 := 23504) (l3 := 32)
    (o4 := 25106) (l4 := 33) (o5 := 25139) (l5 := 33)
    (by omega) (by decide) (by decide) (by decide) (by decide) (by omega)
    (shake256List_length 128 _) (shake256List_length 128 _))) ?_
  obtain ⟨stack6, hEq6⟩ : ∃ s, s = updateBytes (updateBytes stack5 21072 (shake256List 128 (sigma ++ [7#8])))
      23344 (shake256List 128 (sigma ++ [6#8])) := ⟨_, rfl⟩
  rw [hM6_5, hM7_5, ← hEq6]
  have hLen6a : (updateBytes stack5 21072 (shake256List 128 (sigma ++ [7#8]))).length = 25440 := by
    rw [updateBytes_length' (by rw [shake256List_length, hLen5]; omega), hLen5]
  have hLen6 : stack6.length = 25440 := by
    rw [hEq6, updateBytes_length' (by rw [shake256List_length, hLen6a]; omega), hLen6a]
  have hPres6 : ∀ idx, ¬ kyberKgNoiseEWritten idx → stack6[idx]? = stack0[idx]? := by
    intro idx hNot
    rw [hEq6, ← hPres5 idx hNot]
    rw [updateBytes_getElem?_outside (by rw [shake256List_length, hLen6a]; omega)
          (by rw [shake256List_length]; simp only [kyberKgNoiseEWritten] at hNot; omega),
        updateBytes_getElem?_outside (by rw [shake256List_length, hLen5]; omega)
          (by rw [shake256List_length]; simp only [kyberKgNoiseEWritten] at hNot; omega)]
  have hK1a_6 : (stack6.drop 23088).take 128 = shake256List 128 (sigma ++ [4#8]) := by
    rw [hEq6,
        updateBytes_drop_take_disjoint (by rw [shake256List_length, hLen6a]; omega) (by rw [shake256List_length]; omega),
        updateBytes_drop_take_disjoint (by rw [shake256List_length, hLen5]; omega) (by rw [shake256List_length]; omega),
        hK1a_5]
  have hK1b_6 : (stack6.drop 23216).take 128 = shake256List 128 (sigma ++ [5#8]) := by
    rw [hEq6,
        updateBytes_drop_take_disjoint (by rw [shake256List_length, hLen6a]; omega) (by rw [shake256List_length]; omega),
        updateBytes_drop_take_disjoint (by rw [shake256List_length, hLen5]; omega) (by rw [shake256List_length]; omega),
        hK1b_5]
  have hK2a_6 : (stack6.drop 23344).take 128 = shake256List 128 (sigma ++ [6#8]) := by
    rw [hEq6]
    simpa [shake256List_length] using updateBytes_drop_take_self
      (bs := updateBytes stack5 21072 (shake256List 128 (sigma ++ [7#8])))
      (patch := shake256List 128 (sigma ++ [6#8])) (off := 23344) (by rw [shake256List_length, hLen6a]; omega)
  have hK2b_6 : (stack6.drop 21072).take 128 = shake256List 128 (sigma ++ [7#8]) := by
    rw [hEq6, updateBytes_drop_take_disjoint (by rw [shake256List_length, hLen6a]; omega) (by rw [shake256List_length]; omega)]
    simpa [shake256List_length] using updateBytes_drop_take_self (bs := stack5)
      (patch := shake256List 128 (sigma ++ [7#8])) (off := 21072) (by rw [shake256List_length, hLen5]; omega)
  -- Step 3: Copy 4×128 B SHAKE outputs in b184[46..121] + b185 -> b186 via stepMlKemOpsFast
  let f6 : Nat → BitVec 128 := fun k => word128OfBytesLE stack6 (16 * k)
  rcases hCopyAll rv2 f6 with ⟨senv184, sbufs184, senv185, hStep184, hStep185, hExit185⟩
  have hMatch6 : SymBufsMatch [{ base := ab 0, len := 25440, chunk16 := some f6 }]
      [.init (ab 0) .full stack6] :=
    symBufsMatch_cons (symBuf_chunk16_matches_init (ab 0) .full 1590 stack6 hLen6 (by decide))
      symBufsMatch_nil
  have hEnv184_3 : ([rv2].reverse ++ senvC2.map (SymVal.eval bases)) =
      (.val rv2 :: senvC2).map (SymVal.eval bases) := rfl
  rw [hEnv184_3, ← List.append_nil ((blk184.ops.drop 46).map PromotedOp.orig)]
  refine Entails.trans (by simp only [interpBufMem_cons_init, interpBufMem_nil]; sep_perm :
    (ptsTo (ab 0) .full stack6 ∗ F) ⊢
      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack6] ∗ F)) ?_
  refine arm64WpFuncM_of_stepMlKemOpsFast (symMap := fun _ => none) (allocaMap := p1AllocaMap)
    (bases := bases)
    (fun i sb hi => by cases i with | zero => cases hi; rfl | succ _ => cases hi)
    (fun _ _ h => nomatch h) hAlloca hStep184 hMatch6 ?_
  intro m184 hM184
  simp only [evalPromotedOps, hTerm184, evalPromotedTerm]
  rw [arm64WpFuncM_ret]
  dsimp only
  rw [MlKemV5BufSim.envGetList_map_symVal]
  -- Enter b185
  refine Entails.trans ?_ (arm64WpPromotedBlock_step (fn := mlkemV5KyberKg_l1)
    (plan := keptAllocaPlan 25440) checkMem2Reg_kyberKg_noiseE)
  rw [evalPromotedBlockStep_of_eq _ _ _ _ _ 185 blk185_eq, hOps185, ← List.map_reverse]
  have hBases184 : ∀ i sb, sbufs184[i]? = some sb → sb.base = bases i :=
    MlKemV5BufSim.stepMlKemOpsFast_preserves_bases hStep184
      (fun i sb hi => by cases i with | zero => cases hi; rfl | succ _ => cases hi)
  refine arm64WpFuncM_of_stepMlKemOpsFast (symMap := fun _ => none) (allocaMap := p1AllocaMap)
    (bases := bases) hBases184 (fun _ _ h => nomatch h) hAlloca hStep185 hM184 ?_
  intro m185 hM185
  simp only [evalPromotedOps, hTerm185, evalPromotedTerm]
  rw [arm64WpFuncM_ret]
  dsimp only
  have hB186Args : envGetList (senv185.map (SymVal.eval bases))
      [98, 97, 96, 54, 95, 94, 79, 69, 93, 91, 74, 64, 90, 49, 44, 39, 34, 29, 24, 86, 19,
        85, 84, 83, 82, 81, 59] = b186ArgsVal (ab 0) zetaPtr 0 := by
    rw [MlKemV5BufSim.envGetList_map_symVal, hExit185]; rfl
  rw [hB186Args]
  rcases symBufsMatch_cons_elim hM185 with ⟨cP, rP, hm185, hMcP, hMrP⟩
  have hrP : rP = [] := MlKemV5BufSim.symBufsMatch_nil_elim hMrP
  rcases hMcP with ⟨stackP, hcP, hLenP, _, _, hCacheP, _, hChunkP⟩
  subst hrP; subst hcP; subst hm185
  dsimp only at hLenP hCacheP hChunkP
  have hPresP : ∀ idx, idx < 25440 → ¬ kyberKgNoiseEWritten idx → stackP[idx]? = stack0[idx]? := by
    intro idx hLt hNot
    rw [← hPres6 idx hNot]
    have hMiss : lookupNat (b185CopyCache f6) (16 * (idx / 16)) = none := by
      refine lookupNat_eq_none_of_forall_ne _ _ fun p hp hEq => ?_
      have ⟨hLo, hHi⟩ := b185CopyCache_keys_written f6 p hp
      simp only [kyberKgNoiseEWritten] at hNot
      omega
    have hChP := hChunkP f6 (idx / 16) rfl hMiss (by omega)
    have hCh6 : (stack6.drop (16 * (idx / 16))).take 16 = Val.encodeLE .w128 (.v128 (f6 (idx / 16))) :=
      (word128OfBytesLE_encodeLE_seg (by omega)).symm
    exact getElem?_eq_of_chunk16 (hChP.trans hCh6.symm)
  have ⟨hSh0, hSh1, hSh2, hSh3⟩ := b185CopyCache_sha f6
  have hShaP : ∀ r : Fin 4, (stackP.drop (23504 + 128 * r.val)).take 128 =
      shake256List 128 (sigma ++ [BitVec.ofNat 8 (4 + r.val)]) := by
    intro r
    have hPiece : ∀ (dstOff srcIdx : Nat) (target : List (BitVec 8)),
        dstOff + 128 ≤ 25440 →
        target.length = 128 →
        (stack6.drop (16 * srcIdx)).take 128 = target →
        (∀ j : Fin 8, lookupNat (b185CopyCache f6) (dstOff + 16 * j.val) = some (f6 (srcIdx + j.val))) →
        (stackP.drop dstOff).take 128 = target := by
      intro dstOff srcIdx target hDst hT hSrc hLk
      refine list_eq_of_chunks16 (n := 8) (by simp [hLenP]; omega) (by omega) fun j hj => ?_
      have h1 : (((stackP.drop dstOff).take 128).drop (16 * j)).take 16 =
          (stackP.drop (dstOff + 16 * j)).take 16 := by
        rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]
      have h2 : (stackP.drop (dstOff + 16 * j)).take 16 = Val.encodeLE .w128 (.v128 (f6 (srcIdx + j))) :=
        (hCacheP (dstOff + 16 * j) (f6 (srcIdx + j)) (hLk ⟨j, hj⟩)).2.2
      have h3 : (target.drop (16 * j)).take 16 = (stack6.drop (16 * (srcIdx + j))).take 16 := by
        rw [← hSrc, List.drop_take, List.take_take, List.drop_drop,
            Nat.min_eq_left (by omega), Nat.mul_add]
      rw [h1, h2, h3, word128OfBytesLE_encodeLE_seg (by
        have hSrcLt : 16 * srcIdx + 128 ≤ 25440 := by
          by_contra hGe
          have hTL : ((stack6.drop (16 * srcIdx)).take 128).length < 128 := by simp [hLen6]; omega
          rw [hSrc] at hTL; omega
        omega)]
    fin_cases r
    · exact hPiece 23504 1443 _ (by decide) (shake256List_length 128 _) hK1a_6 hSh0
    · exact hPiece 23632 1451 _ (by decide) (shake256List_length 128 _) hK1b_6 hSh1
    · exact hPiece 23760 1459 _ (by decide) (shake256List_length 128 _) hK2a_6 hSh2
    · exact hPiece 23888 1317 _ (by decide) (shake256List_length 128 _) hK2b_6 hSh3
  refine Entails.trans ?_ (hCont stackP hLenP hPresP hShaP)
  simp only [interpBufMem_cons_init, interpBufMem_nil]
  sep_perm

/-- End-to-end Part 1 (`b183..b185` → `b186`): runs `memset(2048)` and `2× keccak2<136, 0x1f>`,
    copies the `4 × 128` B SHAKE256 outputs (`sigma‖4..7`) into `[23504..24016)`, preserves every
    byte outside `kyberKgNoiseEWritten`, and enters `b186` with `b186ArgsVal (ab 0) zetaPtr 0`. -/
private theorem kyberKgV5_b183_to_b186_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetaPtr : BitVec 64} {sigma stack0 : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hMemset : KyberKgMemset2048Ok envCtx)
    (hKeccak : KyberKgKeccak136_1fOk envCtx)
    (hAb : (ab 0).toNat + 25440 ≤ 2 ^ 64)
    (hLen0 : stack0.length = 25440)
    (hSigLen : sigma.length = 32)
    (hSig : (stack0.drop 21008).take 32 = sigma)
    (hCont : ∀ stackP : List (BitVec 8),
      stackP.length = 25440 →
      (∀ idx, idx < 25440 → ¬ kyberKgNoiseEWritten idx → stackP[idx]? = stack0[idx]?) →
      (∀ r : Fin 4, (stackP.drop (23504 + 128 * r.val)).take 128 =
        shake256List 128 (sigma ++ [BitVec.ofNat 8 (4 + r.val)])) →
      (ptsTo (ab 0) .full stackP ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
          post tailPost 186 (b186ArgsVal (ab 0) zetaPtr 0) regs) :
    (ptsTo (ab 0) .full stack0 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
        post tailPost 183
        [.int .w64 zetaPtr, .int .w64 (ab 0 + 25040#64), .int .w64 (ab 0 + 25504#64)] regs :=
  kyberKgV5_b183_to_b184_ok hMemset hAb hLen0 hSigLen hSig fun _ hLen2 hPres2 hM4 hM5 hM6 hM7 =>
    kyberKgV5_b184_to_b186_ok hKeccak hAb hSigLen hLen2 hPres2 hM4 hM5 hM6 hM7 hCont

/-! ## 5. Part 2 Helpers & Stages 2C–2E (`b206`, `b207..b208`, `b209..b211` → `b186`/`b212`) -/

private theorem symBuf_rechunk16 {sb : SymBuf} {cell : BufCell} {f f' : Nat → BitVec 128}
    (hCh : sb.chunk16 = some f)
    (hM : sb.Matches cell)
    (hEq : ∀ k, 16 * k + 16 ≤ sb.len →
      f' k = match lookupNat sb.cache16 (16 * k) with | some v => v | none => f k) :
    SymBuf.Matches { base := sb.base, len := sb.len, dq := sb.dq, chunk16 := some f' } cell := by
  rcases hM with ⟨bs, hCell, hLen, hLe, _, hC16, _, hChk⟩
  refine ⟨bs, hCell, hLen, hLe, (fun _ h => by cases h), (fun _ _ h => by cases h),
    (fun _ _ h => by cases h), ?_⟩
  intro g k hg _ hLt
  cases hg
  rw [hEq k hLt]
  cases hLk : lookupNat sb.cache16 (16 * k) with
  | some v => exact (hC16 (16 * k) v hLk).2.2
  | none => exact hChk f k hCh hLk hLt

private theorem bs_eq_poly32Bytes {bs : List (BitVec 8)} {f : Fin 32 → BitVec 128}
    (hLen : bs.length = 512)
    (hCh : ∀ j : Fin 32, (bs.drop (16 * j.val)).take 16 = Val.encodeLE .w128 (.v128 (f j))) :
    bs = poly32Bytes f := by
  apply List.ext_getElem?
  intro idx
  by_cases hLt : idx < 512
  · have hP : (poly32Bytes f).length = 512 := poly32Bytes_length f
    have hL1 : bs[idx]? = some (bs.getD idx 0#8) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : idx < bs.length)]
    have hL2 : (poly32Bytes f)[idx]? = some ((poly32Bytes f).getD idx 0#8) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : idx < (poly32Bytes f).length)]
    rw [hL1, hL2, Ntt1024FwdBase.getD_poly32Bytes f hLt]
    congr 1
    have hChunk := hCh ⟨idx / 16, by omega⟩
    have hAt : ((bs.drop (16 * (idx / 16))).take 16)[idx % 16]? =
        (leBytes128 (f ⟨idx / 16, by omega⟩))[idx % 16]? := by
      simpa [Val.encodeLE] using congrArg (fun l => l[idx % 16]?) hChunk
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
        show 16 * (idx / 16) + idx % 16 = idx by omega] at hAt
    simp only [List.getD_eq_getElem?_getD, hAt]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [poly32Bytes_length]; omega)]

private theorem nat_beq_true {a b : Nat} (h : a = b) : Nat.beq a b = true := by
  subst h; exact Nat.beq_refl a

private theorem nat_beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hq : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hq) h

private theorem bvInsertBits_64_64_or_self (a b : BitVec 128) :
    bvInsertBits 64 64 (a ||| a) b = simdIns64 a 1 (lane64 b 0) := by
  rw [BitVec.or_self]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [bvInsertBits, simdIns64, lane64, pack2x64, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one, Fin.val_one, Fin.val_zero, ↓reduceIte,
    Nat.mul_zero, Nat.zero_add, hi, decide_true, Bool.true_and]
  by_cases h64 : i < 64
  · simp [h64]
  · have hLt : i - 64 < 64 := by omega
    have hLt128 : i - 64 < 128 := by omega
    simp [h64, hLt, hLt128]

private theorem cst16_off3d0_eq :
    word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0 =
      0x03020302030203020100010001000100#128 := by decide

private theorem cst16_off3e0_eq :
    word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0 =
      0x07060706030203020504050401000100#128 := by decide

private theorem zetaAtom_bytes_len : zetaAtom.bytes.length = 256 := by decide

private def blk206 : V4Block := mlkemV5KyberKg_l1.blocks[206]'(by decide)
private def blk207 : V4Block := mlkemV5KyberKg_l1.blocks[207]'(by decide)
private def blk208 : V4Block := mlkemV5KyberKg_l1.blocks[208]'(by decide)
private def blk209 : V4Block := mlkemV5KyberKg_l1.blocks[209]'(by decide)
private def blk210 : V4Block := mlkemV5KyberKg_l1.blocks[210]'(by decide)
private def blk211 : V4Block := mlkemV5KyberKg_l1.blocks[211]'(by decide)

private theorem blk206_eq : mlkemV5KyberKg_l1.blocks[206]? = some blk206 := rfl
private theorem blk207_eq : mlkemV5KyberKg_l1.blocks[207]? = some blk207 := rfl
private theorem blk208_eq : mlkemV5KyberKg_l1.blocks[208]? = some blk208 := rfl
private theorem blk211_eq : mlkemV5KyberKg_l1.blocks[211]? = some blk211 := rfl

private theorem blk206_term :
    blk206.term = .condBr 0
      206 [74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 1, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54,
           53, 52, 51, 50, 29, 48, 47, 46, 45, 44, 43]
      207 [74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 35, 63, 62, 61, 60, 59, 57, 56, 55, 54, 53,
           52, 51, 50, 48, 47, 46, 45, 44, 43] := rfl

private theorem blk207_term :
    blk207.term = .br 208 [36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 2, 25, 24, 23, 22, 21,
      5, 20, 19, 18, 17, 16, 15, 14, 13, 0, 12, 11, 10, 9, 8, 7] := rfl

private theorem blk208_term :
    blk208.term = .condBr 0
      208 [73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 28, 61, 60, 59, 58, 57, 56, 55, 54, 53,
           52, 51, 50, 49, 48, 1, 46, 45, 44, 43, 42, 41]
      209 [73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 61, 60, 59, 58, 55, 54, 53, 52, 51, 50, 49,
           48, 46, 45, 44, 43, 42, 41] := rfl

private theorem blk211_term :
    blk211.term = .condBr 0
      186 [101, 100, 99, 98, 97, 96, 95, 94, 93, 91, 90, 89, 87, 69, 68, 67, 66, 65, 64, 1,
           62, 61, 60, 59, 58, 57, 56]
      212 [] := rfl

private def bases2 (b0 b1 : BitVec 64) : Nat → BitVec 64
  | 0 => b0
  | 1 => b1
  | _ => 0#64

private def sbPoly512 (ePtr : BitVec 64) (f : Nat → BitVec 128) : SymBuf :=
  { base := ePtr, len := 512, dq := .full, chunk16 := some f }

private theorem sbPoly512_matches_init {ePtr : BitVec 64} {eBs : List (BitVec 8)}
    {v : Fin 32 → BitVec 128} (hELen : eBs.length = 512)
    (hECh : ∀ k : Fin 32, (eBs.drop (16 * k.val)).take 16 = Val.encodeLE .w128 (.v128 (v k))) :
    (sbPoly512 ePtr (fun k => if h : k < 32 then v ⟨k, h⟩ else 0#128)).Matches (.init ePtr .full eBs) := by
  refine ⟨eBs, rfl, hELen, (by dsimp only [sbPoly512]; decide), (fun _ h => by cases h),
    (fun _ _ h => by cases h), (fun _ _ h => by cases h), ?_⟩
  intro g k hg _ hLt
  cases hg
  have hk32 : k < 32 := by dsimp only [sbPoly512] at hLt; omega
  simpa [hk32] using hECh ⟨k, hk32⟩

private theorem runBrChain_preserves_bases {fn : V4Fn}
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {bases : Nat → BitVec 64} :
    ∀ {n : Nat} {b bEnd : BlockId} {sargs sargsEnd : List SymVal}
      {sbufs sbufsEnd : List SymBuf},
      runBrChain fn symMap allocaMap n b sargs sbufs = some (bEnd, sargsEnd, sbufsEnd) →
      (∀ i sb, sbufs[i]? = some sb → sb.base = bases i) →
      ∀ i sb, sbufsEnd[i]? = some sb → sb.base = bases i
  | 0, _, _, _, _, _, _, hRun, hB => by cases hRun; exact hB
  | n + 1, b, _, sargs, _, sbufs, _, hRun, hB => by
    simp only [runBrChain, Option.bind_eq_some_iff] at hRun
    rcases hRun with ⟨⟨b1, a1, sb1⟩, hStep, hRest⟩
    simp only [stepBlockBrFast] at hStep
    cases hBlk : fn.blocks[b]? with
    | none => simp only [hBlk] at hStep; cases hStep
    | some blk =>
      simp only [hBlk] at hStep
      cases hTerm : blk.term with
      | br nxt args =>
        simp only [hTerm, Option.map_eq_some_iff] at hStep
        rcases hStep with ⟨⟨e', b'⟩, hOps, hEq⟩
        cases hEq
        exact runBrChain_preserves_bases hRest (MlKemV5BufSim.stepMlKemOpsFast_preserves_bases hOps hB)
      | _ => simp only [hTerm] at hStep; cases hStep

private def sbZeta (zetaPtr : BitVec 64) (dqZeta : Dfrac) : SymBuf :=
  { base := zetaPtr, len := 256, dq := dqZeta, constBytes := some zetaAtom.bytes }

private def b206SArgs (r1 shaR eHatR16 x29 ab21072 ePtr : BitVec 64) (c : Nat) : List SymVal := [
  .val (.int .w64 r1), .val (.int .w64 shaR), .val (.int .w64 eHatR16), .ptr 1 0,
  .val (.int .w64 18426#64), .val (.int .w64 37463#64), .val (.int .w64 24313#64),
  .val (.int .w64 732#64), .val (.int .w64 608#64), .val (.int .w64 x29),
  .ptr 0 (16 + 32 * c),
  .val (.int .w64 1017#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64),
  .val (.int .w64 ab21072),
  .val (.v128 (dup8x16 3329#16)),
  .val (.v128 0x03020302030203020100010001000100#128),
  .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
  .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
  .val (.int .w64 ePtr), .val (.int .w64 20159#64),
  .val (.int .w64 (BitVec.ofNat 64 (4 * c))),
  .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
  .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64)
]

private def b207ArgsVal (r1 shaR eHatR16 zetaPtr x29 ab21072 ePtr : BitVec 64) : List Val := [
  .int .w64 r1, .int .w64 shaR, .int .w64 eHatR16, .int .w64 zetaPtr,
  .int .w64 18426#64, .int .w64 37463#64, .int .w64 24313#64, .int .w64 732#64, .int .w64 608#64,
  .int .w64 x29, .v128 (dup8x16 62209#16),
  .int .w64 1017#64, .int .w64 55004#64, .int .w64 8800#64, .int .w64 ab21072,
  .v128 (dup8x16 3329#16),
  .int .w64 411#64, .int .w64 8859#64, .int .w64 26675#64, .int .w64 63965#64,
  .int .w64 49373#64, .int .w64 62209#64, .int .w64 ePtr, .int .w64 20159#64,
  .int .w64 64434#64, .int .w64 63934#64, .int .w64 21438#64, .int .w64 39294#64,
  .int .w64 64855#64, .int .w64 63994#64
]

private def b208SArgs (r1 shaR eHatR16 x29 ab21072 ePtr : BitVec 64) (c : Nat) : List SymVal := [
  .val (.int .w64 r1), .val (.int .w64 shaR), .val (.int .w64 eHatR16), .ptr 1 0,
  .val (.int .w64 18426#64), .val (.int .w64 37463#64), .val (.int .w64 24313#64),
  .val (.int .w64 732#64), .val (.int .w64 608#64), .val (.int .w64 x29),
  .val (.v128 (dup8x16 62209#16)),
  .val (.int .w64 (BitVec.ofNat 64 (8 * c))),
  .val (.int .w64 1017#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64),
  .val (.int .w64 ab21072),
  .val (.v128 (dup8x16 3329#16)),
  .val (.v128 0x07060706030203020504050401000100#128),
  .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
  .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
  .val (.int .w64 ePtr), .val (.int .w64 20159#64),
  .ptr 0 (16 + 32 * c),
  .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
  .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64)
]

private def b209SArgs (r1 shaR eHatR16 zetaPtr x29 ab21072 : BitVec 64) : List SymVal := [
  .val (.int .w64 r1), .val (.int .w64 shaR), .val (.int .w64 eHatR16), .val (.int .w64 zetaPtr),
  .val (.int .w64 18426#64), .val (.int .w64 37463#64), .val (.int .w64 24313#64),
  .val (.int .w64 732#64), .val (.int .w64 608#64), .val (.int .w64 x29),
  .val (.int .w64 1017#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64),
  .val (.int .w64 ab21072),
  .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
  .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
  .ptr 0 0, .val (.int .w64 20159#64),
  .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
  .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64)
]

private def b209ArgsVal (r1 shaR eHatR16 zetaPtr x29 ab21072 ePtr : BitVec 64) : List Val :=
  (b209SArgs r1 shaR eHatR16 zetaPtr x29 ab21072).map (SymVal.eval (bases2 ePtr 0#64))

/-- One iteration of `b206` (Forward NTT layer 4) for `c : Fin 16`. -/
private theorem step_b206_iter (r1 shaR eHatR16 zetaPtr x29 ab21072 ePtr : BitVec 64)
    (dqZeta : Dfrac) (f : Nat → BitVec 128) (c : Fin 16) :
    ∃ senv' vLo' vHi',
      stepMlKemOpsFast (fun _ => none) (fun _ => none) blk206.ops
        (b206SArgs r1 shaR eHatR16 x29 ab21072 ePtr c.val).reverse
        [sbPoly512 ePtr f, sbZeta zetaPtr dqZeta] =
        some (senv',
          [{ sbPoly512 ePtr f with cache16 := [(32 * c.val + 16, vHi'), (32 * c.val, vLo')] },
           sbZeta zetaPtr dqZeta]) ∧
      (vLo', vHi') = hwFwdLayer4Pair (f (2 * c.val)) (f (2 * c.val + 1)) (hwZetaTblFwd4 c.val) ∧
      symEnvGet senv' 0 = .val (.bool (decide (c.val < 15))) ∧
      ([74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 1, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54,
        53, 52, 51, 50, 29, 48, 47, 46, 45, 44, 43].map (symEnvGet senv')) =
        b206SArgs r1 shaR eHatR16 x29 ab21072 ePtr (c.val + 1) ∧
      (([74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 35, 63, 62, 61, 60, 59, 57, 56, 55, 54, 53,
        52, 51, 50, 48, 47, 46, 45, 44, 43].map (symEnvGet senv')).map
        (SymVal.eval (bases2 ePtr zetaPtr))) =
        b207ArgsVal r1 shaR eHatR16 zetaPtr x29 ab21072 ePtr := by
  fin_cases c <;>
    refine ⟨_, _, _, rfl, ?_, rfl, rfl, rfl⟩ <;>
    (dsimp only [hwFwdLayer4Pair, hwMontMulFwd8h, hwZetaTblFwd4];
     rw [cst16_off3d0_eq, ← bvInsertBits_64_64_or_self]; rfl)

/-- Full 16-iteration `b206` loop (Forward NTT layer 4) as pure Tier-1 `BufReaches`. -/
private theorem kyberKgV5_b206_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {r1 shaR eHatR16 zetaPtr x29 ab21072 ePtr : BitVec 64} {dqZeta : Dfrac}
    {v5 : Fin 32 → BitVec 128} {eBs : List (BitVec 8)}
    (hELen : eBs.length = 512)
    (hECh : ∀ k : Fin 32, (eBs.drop (16 * k.val)).take 16 = Val.encodeLE .w128 (.v128 (v5 k)))
    (hNext : ∀ (v6 : Fin 32 → BitVec 128) (eBs' : List (BitVec 8)),
      eBs'.length = 512 →
      (∀ k : Fin 32, (eBs'.drop (16 * k.val)).take 16 = Val.encodeLE .w128 (.v128 (v6 k))) →
      (∀ (c : Nat) (hc : c < 16),
        (v6 ⟨2 * c, by omega⟩, v6 ⟨2 * c + 1, by omega⟩) =
          hwFwdLayer4Pair (v5 ⟨2 * c, by omega⟩) (v5 ⟨2 * c + 1, by omega⟩) (hwZetaTblFwd4 c)) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 .empty) symAddr ab tls Stop
        207 (b207ArgsVal r1 shaR eHatR16 zetaPtr x29 ab21072 ePtr) rs
        [.init ePtr .full eBs', .init zetaPtr dqZeta zetaAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 .empty) symAddr ab tls Stop
      206 ((b206SArgs r1 shaR eHatR16 x29 ab21072 ePtr 0).map (SymVal.eval (bases2 ePtr zetaPtr))) rs
      [.init ePtr .full eBs, .init zetaPtr dqZeta zetaAtom.bytes] arm64BufRawSem := by
  let f0 : Nat → BitVec 128 := fun k => if h : k < 32 then v5 ⟨k, h⟩ else 0#128
  have hLoop : ∀ (rem : Nat) (hRem : rem ≤ 15) (f : Nat → BitVec 128) (m : BufMem),
      (∀ (c : Nat) (hc : c < 15 - rem),
        (f (2 * c), f (2 * c + 1)) =
          hwFwdLayer4Pair (v5 ⟨2 * c, by omega⟩) (v5 ⟨2 * c + 1, by omega⟩) (hwZetaTblFwd4 c)) →
      (∀ (c : Nat) (hc1 : 15 - rem ≤ c) (hc2 : c < 16),
        f (2 * c) = v5 ⟨2 * c, by omega⟩ ∧ f (2 * c + 1) = v5 ⟨2 * c + 1, by omega⟩) →
      SymBufsMatch [sbPoly512 ePtr f, sbZeta zetaPtr dqZeta] m →
      BufReaches (promoteFn mlkemV5KyberKg_l1 .empty) symAddr ab tls Stop
        206 ((b206SArgs r1 shaR eHatR16 x29 ab21072 ePtr (15 - rem)).map
          (SymVal.eval (bases2 ePtr zetaPtr))) rs m arm64BufRawSem := by
    intro rem
    induction rem with
    | zero =>
      intro _ f m hDone hTodo hMatch
      let c : Fin 16 := ⟨15, by decide⟩
      rcases step_b206_iter r1 shaR eHatR16 zetaPtr x29 ab21072 ePtr dqZeta f c with
        ⟨senv', vLo', vHi', hStep, hPair, hCond, _, hExitArgs⟩
      refine bufReaches_condBr_of_stepMlKemOpsFast (bases := bases2 ePtr zetaPtr)
        (symMap := fun _ => none) (allocaMap := fun _ => none)
        blk206_eq blk206_term
        (fun i sb hi => by
          cases i with
          | zero => cases hi; rfl
          | succ i' => cases i' with | zero => cases hi; rfl | succ _ => cases hi)
        (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
        hStep (by rw [hCond]; rfl) hMatch ?_
      intro m' hM'
      rcases symBufsMatch_cons_elim hM' with ⟨c0, rest1, hm', hMc0, hMr1⟩
      rcases symBufsMatch_cons_elim hMr1 with ⟨c1, rest2, hrest1, hMc1, hMr2⟩
      have hrest2 : rest2 = [] := MlKemV5BufSim.symBufsMatch_nil_elim hMr2
      subst hrest2; subst hrest1; subst hm'
      let f' : Nat → BitVec 128 := fun k =>
        if k = 30 then vLo' else if k = 31 then vHi' else f k
      have hMc0' : (sbPoly512 ePtr f').Matches c0 :=
        symBuf_rechunk16 rfl hMc0 fun k _ => by
          dsimp only [f', c, lookupNat]
          by_cases h1 : k = 30
          · subst h1; simp [nat_beq_false (by omega : 496 ≠ 480)]
          · by_cases h2 : k = 31
            · subst h2; simp
            · simp [h1, h2, nat_beq_false (by omega : 496 ≠ 16 * k), nat_beq_false (by omega : 480 ≠ 16 * k)]
      have ⟨hFc0, hFc1⟩ := hTodo 15 (by omega) (by omega)
      have hPair' : (vLo', vHi') =
          hwFwdLayer4Pair (v5 ⟨30, by decide⟩) (v5 ⟨31, by decide⟩) (hwZetaTblFwd4 15) := by
        simpa [c, hFc0, hFc1] using hPair
      have hFalse : decide (c.val < 15) = false := rfl
      rw [hFalse]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hExitArgs]
      rcases hMc0' with ⟨eBs', hc0, hELen', _, _, _, _, hEChk'⟩
      rcases hMc1 with ⟨zBs', hc1, _, _, hZConst, _, _, _⟩
      have hzBs' : zBs' = zetaAtom.bytes := hZConst _ rfl
      subst hc0; subst hc1; subst hzBs'
      refine hNext (fun k => f' k.val) eBs' hELen'
        (fun k => hEChk' f' k.val rfl rfl (by have := k.isLt; dsimp only [sbPoly512]; omega)) fun j hj => ?_
      by_cases hj15 : j = 15
      · subst hj15; simpa [f'] using hPair'
      · have hA : f' (2 * j) = f (2 * j) := by simp [f', show 2 * j ≠ 30 by omega, show 2 * j ≠ 31 by omega]
        have hB : f' (2 * j + 1) = f (2 * j + 1) := by simp [f', show 2 * j + 1 ≠ 30 by omega, show 2 * j + 1 ≠ 31 by omega]
        rw [hA, hB]; exact hDone j (by omega)
    | succ rem' ih =>
      intro hRem f m hDone hTodo hMatch
      have hcLt : 15 - (rem' + 1) < 16 := by omega
      let c : Fin 16 := ⟨15 - (rem' + 1), hcLt⟩
      have hcVal : c.val = 15 - (rem' + 1) := rfl
      rcases step_b206_iter r1 shaR eHatR16 zetaPtr x29 ab21072 ePtr dqZeta f c with
        ⟨senv', vLo', vHi', hStep, hPair, hCond, hLoopArgs, _⟩
      refine bufReaches_condBr_of_stepMlKemOpsFast (bases := bases2 ePtr zetaPtr)
        (symMap := fun _ => none) (allocaMap := fun _ => none)
        blk206_eq blk206_term
        (fun i sb hi => by
          cases i with
          | zero => cases hi; rfl
          | succ i' => cases i' with | zero => cases hi; rfl | succ _ => cases hi)
        (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
        hStep (by rw [hCond]; rfl) hMatch ?_
      intro m' hM'
      rcases symBufsMatch_cons_elim hM' with ⟨c0, rest1, hm', hMc0, hMr1⟩
      rcases symBufsMatch_cons_elim hMr1 with ⟨c1, rest2, hrest1, hMc1, hMr2⟩
      have hrest2 : rest2 = [] := MlKemV5BufSim.symBufsMatch_nil_elim hMr2
      subst hrest2; subst hrest1; subst hm'
      let f' : Nat → BitVec 128 := fun k =>
        if k = 2 * c.val then vLo' else if k = 2 * c.val + 1 then vHi' else f k
      have hMc0' : (sbPoly512 ePtr f').Matches c0 :=
        symBuf_rechunk16 rfl hMc0 fun k _ => by
          dsimp only [f', lookupNat]
          by_cases h1 : k = 2 * c.val
          · subst h1
            simp [nat_beq_false (by omega : 32 * c.val + 16 ≠ 16 * (2 * c.val)),
              nat_beq_true (by omega : 32 * c.val = 16 * (2 * c.val))]
          · by_cases h2 : k = 2 * c.val + 1
            · subst h2
              simp [nat_beq_true (by omega : 32 * c.val + 16 = 16 * (2 * c.val + 1))]
            · simp [h1, h2, nat_beq_false (by omega : 32 * c.val + 16 ≠ 16 * k),
                nat_beq_false (by omega : 32 * c.val ≠ 16 * k)]
      have ⟨hFc0, hFc1⟩ := hTodo c.val (by omega) hcLt
      have hPair' : (vLo', vHi') =
          hwFwdLayer4Pair (v5 ⟨2 * c.val, by omega⟩) (v5 ⟨2 * c.val + 1, by omega⟩) (hwZetaTblFwd4 c.val) := by
        rw [hPair, hFc0, hFc1]
      have hTrue : decide (c.val < 15) = true := by
        simp only [c, decide_eq_true_eq]; omega
      rw [hTrue]; simp only [↓reduceIte]; rw [hLoopArgs]
      have hIdx : c.val + 1 = 15 - rem' := by omega
      rw [hIdx]
      refine ih (by omega) f' [c0, c1] ?_ ?_ (symBufsMatch_cons hMc0' (symBufsMatch_cons hMc1 symBufsMatch_nil))
      · intro j hj
        by_cases heq : j = c.val
        · subst heq; simpa [f'] using hPair'
        · have hA : f' (2 * j) = f (2 * j) := by
            simp [f', heq, show 2 * j ≠ 2 * c.val + 1 by omega]
          have hB : f' (2 * j + 1) = f (2 * j + 1) := by
            simp [f', heq, show 2 * j + 1 ≠ 2 * c.val by omega]
          rw [hA, hB]; exact hDone j (by omega)
      · intro j hj1 hj2
        have hne : j ≠ c.val := by omega
        have hA : f' (2 * j) = f (2 * j) := by
          simp [f', hne, show 2 * j ≠ 2 * c.val + 1 by omega]
        have hB : f' (2 * j + 1) = f (2 * j + 1) := by
          simp [f', hne, show 2 * j + 1 ≠ 2 * c.val by omega]
        rw [hA, hB]; exact hTodo j (by omega) hj2
  have hMatch0 : SymBufsMatch [sbPoly512 ePtr f0, sbZeta zetaPtr dqZeta]
      [.init ePtr .full eBs, .init zetaPtr dqZeta zetaAtom.bytes] :=
    symBufsMatch_cons (sbPoly512_matches_init hELen hECh)
      (symBufsMatch_cons (by
        have hZ : zetaAtom.bytes.length ≤ 2 ^ 64 := by rw [zetaAtom_bytes_len]; decide
        simpa [sbZeta, zetaAtom_bytes_len] using SymBuf.Matches.init_constBytes (base := zetaPtr) (dq := dqZeta) hZ)
        symBufsMatch_nil)
  exact hLoop 15 (by omega) f0 _ (fun _ hc => by omega)
    (fun c _ hc => ⟨by simp [f0, show 2 * c < 32 by omega], by simp [f0, show 2 * c + 1 < 32 by omega]⟩)
    hMatch0

/-- One step of `b207` (loads `0x660` constant into `v6` and enters `b208` at `c = 0`). -/
private theorem step_b207_exact (ab0 r1 shaR eHatR16 zetaPtr x29 ab21072 ePtr : BitVec 64)
    (fLow : Nat → BitVec 128) :
    let sbLow : SymBuf := { base := ab0, len := 2384, dq := .full, chunk16 := some fLow }
    ∃ senv',
      stepMlKemOpsFast (fun _ => none) p1AllocaMap blk207.ops
        ((b207ArgsVal r1 shaR eHatR16 zetaPtr x29 ab21072 ePtr).map SymVal.val).reverse [sbLow] =
        some (senv', [sbLow]) ∧
      (([36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 2, 25, 24, 23, 22, 21,
         5, 20, 19, 18, 17, 16, 15, 14, 13, 0, 12, 11, 10, 9, 8, 7].map (symEnvGet senv')).map
        (SymVal.eval (fun _ => ab0))) =
      [ .int .w64 r1, .int .w64 shaR, .int .w64 eHatR16, .int .w64 zetaPtr,
        .int .w64 18426#64, .int .w64 37463#64, .int .w64 24313#64, .int .w64 732#64, .int .w64 608#64,
        .int .w64 x29, .v128 (dup8x16 62209#16), .int .w64 0#64,
        .int .w64 1017#64, .int .w64 55004#64, .int .w64 8800#64, .int .w64 ab21072,
        .v128 (dup8x16 3329#16), .v128 (fLow 102),
        .int .w64 411#64, .int .w64 8859#64, .int .w64 26675#64, .int .w64 63965#64,
        .int .w64 49373#64, .int .w64 62209#64, .int .w64 ePtr, .int .w64 20159#64,
        .int .w64 eHatR16,
        .int .w64 64434#64, .int .w64 63934#64, .int .w64 21438#64, .int .w64 39294#64,
        .int .w64 64855#64, .int .w64 63994#64 ] := by
  have h : ∃ senv',
      stepMlKemOpsFast (fun _ => none) p1AllocaMap blk207.ops
        ((b207ArgsVal r1 shaR eHatR16 zetaPtr x29 ab21072 ePtr).map SymVal.val).reverse
        [{ base := ab0, len := 2384, dq := .full, chunk16 := some fLow }] =
        some (senv', [{ base := ab0, len := 2384, dq := .full, chunk16 := some fLow }]) ∧
      (([36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 2, 25, 24, 23, 22, 21,
         5, 20, 19, 18, 17, 16, 15, 14, 13, 0, 12, 11, 10, 9, 8, 7].map (symEnvGet senv')).map
        (SymVal.eval (fun _ => ab0))) =
      [ .int .w64 r1, .int .w64 shaR, .int .w64 eHatR16, .int .w64 zetaPtr,
        .int .w64 18426#64, .int .w64 37463#64, .int .w64 24313#64, .int .w64 732#64, .int .w64 608#64,
        .int .w64 x29, .v128 (dup8x16 62209#16), .int .w64 0#64,
        .int .w64 1017#64, .int .w64 55004#64, .int .w64 8800#64, .int .w64 ab21072,
        .v128 (dup8x16 3329#16), .v128 (fLow 102),
        .int .w64 411#64, .int .w64 8859#64, .int .w64 26675#64, .int .w64 63965#64,
        .int .w64 49373#64, .int .w64 62209#64, .int .w64 ePtr, .int .w64 20159#64,
        .int .w64 (0#64 ||| eHatR16),
        .int .w64 64434#64, .int .w64 63934#64, .int .w64 21438#64, .int .w64 39294#64,
        .int .w64 64855#64, .int .w64 63994#64 ] := ⟨_, rfl, rfl⟩
  rwa [BitVec.zero_or] at h

/-- One iteration of `b208` (Forward NTT layer 2) for `c : Fin 16`. -/
private theorem step_b208_iter (r1 shaR eHatR16 zetaPtr x29 ab21072 ePtr : BitVec 64)
    (dqZeta : Dfrac) (f : Nat → BitVec 128) (c : Fin 16) :
    ∃ senv' vLo' vHi',
      stepMlKemOpsFast (fun _ => none) (fun _ => none) blk208.ops
        (b208SArgs r1 shaR eHatR16 x29 ab21072 ePtr c.val).reverse
        [sbPoly512 ePtr f, sbZeta zetaPtr dqZeta] =
        some (senv',
          [{ sbPoly512 ePtr f with cache16 := [(32 * c.val + 16, vHi'), (32 * c.val, vLo')] },
           sbZeta zetaPtr dqZeta]) ∧
      (vLo', vHi') = hwFwdLayer2Pair (f (2 * c.val)) (f (2 * c.val + 1)) (hwZetaTblFwd2 c.val) ∧
      symEnvGet senv' 0 = .val (.bool (decide (c.val < 15))) ∧
      ([73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 28, 61, 60, 59, 58, 57, 56, 55, 54, 53,
        52, 51, 50, 49, 48, 1, 46, 45, 44, 43, 42, 41].map (symEnvGet senv')) =
        b208SArgs r1 shaR eHatR16 x29 ab21072 ePtr (c.val + 1) ∧
      (([73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 61, 60, 59, 58, 55, 54, 53, 52, 51, 50, 49,
        48, 46, 45, 44, 43, 42, 41].map (symEnvGet senv')).map
        (SymVal.eval (bases2 ePtr zetaPtr))) =
        b209ArgsVal r1 shaR eHatR16 zetaPtr x29 ab21072 ePtr := by
  fin_cases c <;>
    refine ⟨_, _, _, rfl, ?_, rfl, rfl, rfl⟩ <;>
    (dsimp only [hwFwdLayer2Pair, hwMontMulFwd8h, hwZetaTblFwd2];
     rw [cst16_off3e0_eq]; rfl)

/-- Full 16-iteration `b208` loop (Forward NTT layer 2) as pure Tier-1 `BufReaches`. -/
private theorem kyberKgV5_b208_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {r1 shaR eHatR16 zetaPtr x29 ab21072 ePtr : BitVec 64} {dqZeta : Dfrac}
    {v6 : Fin 32 → BitVec 128} {eBs : List (BitVec 8)}
    (hELen : eBs.length = 512)
    (hECh : ∀ k : Fin 32, (eBs.drop (16 * k.val)).take 16 = Val.encodeLE .w128 (.v128 (v6 k)))
    (hNext : ∀ (v7 : Fin 32 → BitVec 128) (eBs' : List (BitVec 8)),
      eBs'.length = 512 →
      (∀ k : Fin 32, (eBs'.drop (16 * k.val)).take 16 = Val.encodeLE .w128 (.v128 (v7 k))) →
      (∀ (c : Nat) (hc : c < 16),
        (v7 ⟨2 * c, by omega⟩, v7 ⟨2 * c + 1, by omega⟩) =
          hwFwdLayer2Pair (v6 ⟨2 * c, by omega⟩) (v6 ⟨2 * c + 1, by omega⟩) (hwZetaTblFwd2 c)) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 .empty) symAddr ab tls Stop
        209 (b209ArgsVal r1 shaR eHatR16 zetaPtr x29 ab21072 ePtr) rs
        [.init ePtr .full eBs', .init zetaPtr dqZeta zetaAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 .empty) symAddr ab tls Stop
      208 ((b208SArgs r1 shaR eHatR16 x29 ab21072 ePtr 0).map (SymVal.eval (bases2 ePtr zetaPtr))) rs
      [.init ePtr .full eBs, .init zetaPtr dqZeta zetaAtom.bytes] arm64BufRawSem := by
  let f0 : Nat → BitVec 128 := fun k => if h : k < 32 then v6 ⟨k, h⟩ else 0#128
  have hLoop : ∀ (rem : Nat) (hRem : rem ≤ 15) (f : Nat → BitVec 128) (m : BufMem),
      (∀ (c : Nat) (hc : c < 15 - rem),
        (f (2 * c), f (2 * c + 1)) =
          hwFwdLayer2Pair (v6 ⟨2 * c, by omega⟩) (v6 ⟨2 * c + 1, by omega⟩) (hwZetaTblFwd2 c)) →
      (∀ (c : Nat) (hc1 : 15 - rem ≤ c) (hc2 : c < 16),
        f (2 * c) = v6 ⟨2 * c, by omega⟩ ∧ f (2 * c + 1) = v6 ⟨2 * c + 1, by omega⟩) →
      SymBufsMatch [sbPoly512 ePtr f, sbZeta zetaPtr dqZeta] m →
      BufReaches (promoteFn mlkemV5KyberKg_l1 .empty) symAddr ab tls Stop
        208 ((b208SArgs r1 shaR eHatR16 x29 ab21072 ePtr (15 - rem)).map
          (SymVal.eval (bases2 ePtr zetaPtr))) rs m arm64BufRawSem := by
    intro rem
    induction rem with
    | zero =>
      intro _ f m hDone hTodo hMatch
      let c : Fin 16 := ⟨15, by decide⟩
      rcases step_b208_iter r1 shaR eHatR16 zetaPtr x29 ab21072 ePtr dqZeta f c with
        ⟨senv', vLo', vHi', hStep, hPair, hCond, _, hExitArgs⟩
      refine bufReaches_condBr_of_stepMlKemOpsFast (bases := bases2 ePtr zetaPtr)
        (symMap := fun _ => none) (allocaMap := fun _ => none)
        blk208_eq blk208_term
        (fun i sb hi => by
          cases i with
          | zero => cases hi; rfl
          | succ i' => cases i' with | zero => cases hi; rfl | succ _ => cases hi)
        (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
        hStep (by rw [hCond]; rfl) hMatch ?_
      intro m' hM'
      rcases symBufsMatch_cons_elim hM' with ⟨c0, rest1, hm', hMc0, hMr1⟩
      rcases symBufsMatch_cons_elim hMr1 with ⟨c1, rest2, hrest1, hMc1, hMr2⟩
      have hrest2 : rest2 = [] := MlKemV5BufSim.symBufsMatch_nil_elim hMr2
      subst hrest2; subst hrest1; subst hm'
      let f' : Nat → BitVec 128 := fun k =>
        if k = 30 then vLo' else if k = 31 then vHi' else f k
      have hMc0' : (sbPoly512 ePtr f').Matches c0 :=
        symBuf_rechunk16 rfl hMc0 fun k _ => by
          dsimp only [f', c, lookupNat]
          by_cases h1 : k = 30
          · subst h1; simp [nat_beq_false (by omega : 496 ≠ 480)]
          · by_cases h2 : k = 31
            · subst h2; simp
            · simp [h1, h2, nat_beq_false (by omega : 496 ≠ 16 * k), nat_beq_false (by omega : 480 ≠ 16 * k)]
      have ⟨hFc0, hFc1⟩ := hTodo 15 (by omega) (by omega)
      have hPair' : (vLo', vHi') =
          hwFwdLayer2Pair (v6 ⟨30, by decide⟩) (v6 ⟨31, by decide⟩) (hwZetaTblFwd2 15) := by
        simpa [c, hFc0, hFc1] using hPair
      have hFalse : decide (c.val < 15) = false := rfl
      rw [hFalse]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hExitArgs]
      rcases hMc0' with ⟨eBs', hc0, hELen', _, _, _, _, hEChk'⟩
      rcases hMc1 with ⟨zBs', hc1, _, _, hZConst, _, _, _⟩
      have hzBs' : zBs' = zetaAtom.bytes := hZConst _ rfl
      subst hc0; subst hc1; subst hzBs'
      refine hNext (fun k => f' k.val) eBs' hELen'
        (fun k => hEChk' f' k.val rfl rfl (by have := k.isLt; dsimp only [sbPoly512]; omega)) fun j hj => ?_
      by_cases hj15 : j = 15
      · subst hj15; simpa [f'] using hPair'
      · have hA : f' (2 * j) = f (2 * j) := by simp [f', show 2 * j ≠ 30 by omega, show 2 * j ≠ 31 by omega]
        have hB : f' (2 * j + 1) = f (2 * j + 1) := by simp [f', show 2 * j + 1 ≠ 30 by omega, show 2 * j + 1 ≠ 31 by omega]
        rw [hA, hB]; exact hDone j (by omega)
    | succ rem' ih =>
      intro hRem f m hDone hTodo hMatch
      have hcLt : 15 - (rem' + 1) < 16 := by omega
      let c : Fin 16 := ⟨15 - (rem' + 1), hcLt⟩
      have hcVal : c.val = 15 - (rem' + 1) := rfl
      rcases step_b208_iter r1 shaR eHatR16 zetaPtr x29 ab21072 ePtr dqZeta f c with
        ⟨senv', vLo', vHi', hStep, hPair, hCond, hLoopArgs, _⟩
      refine bufReaches_condBr_of_stepMlKemOpsFast (bases := bases2 ePtr zetaPtr)
        (symMap := fun _ => none) (allocaMap := fun _ => none)
        blk208_eq blk208_term
        (fun i sb hi => by
          cases i with
          | zero => cases hi; rfl
          | succ i' => cases i' with | zero => cases hi; rfl | succ _ => cases hi)
        (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
        hStep (by rw [hCond]; rfl) hMatch ?_
      intro m' hM'
      rcases symBufsMatch_cons_elim hM' with ⟨c0, rest1, hm', hMc0, hMr1⟩
      rcases symBufsMatch_cons_elim hMr1 with ⟨c1, rest2, hrest1, hMc1, hMr2⟩
      have hrest2 : rest2 = [] := MlKemV5BufSim.symBufsMatch_nil_elim hMr2
      subst hrest2; subst hrest1; subst hm'
      let f' : Nat → BitVec 128 := fun k =>
        if k = 2 * c.val then vLo' else if k = 2 * c.val + 1 then vHi' else f k
      have hMc0' : (sbPoly512 ePtr f').Matches c0 :=
        symBuf_rechunk16 rfl hMc0 fun k _ => by
          dsimp only [f', lookupNat]
          by_cases h1 : k = 2 * c.val
          · subst h1
            simp [nat_beq_false (by omega : 32 * c.val + 16 ≠ 16 * (2 * c.val)),
              nat_beq_true (by omega : 32 * c.val = 16 * (2 * c.val))]
          · by_cases h2 : k = 2 * c.val + 1
            · subst h2
              simp [nat_beq_true (by omega : 32 * c.val + 16 = 16 * (2 * c.val + 1))]
            · simp [h1, h2, nat_beq_false (by omega : 32 * c.val + 16 ≠ 16 * k),
                nat_beq_false (by omega : 32 * c.val ≠ 16 * k)]
      have ⟨hFc0, hFc1⟩ := hTodo c.val (by omega) hcLt
      have hPair' : (vLo', vHi') =
          hwFwdLayer2Pair (v6 ⟨2 * c.val, by omega⟩) (v6 ⟨2 * c.val + 1, by omega⟩) (hwZetaTblFwd2 c.val) := by
        rw [hPair, hFc0, hFc1]
      have hTrue : decide (c.val < 15) = true := by
        simp only [c, decide_eq_true_eq]; omega
      rw [hTrue]; simp only [↓reduceIte]; rw [hLoopArgs]
      have hIdx : c.val + 1 = 15 - rem' := by omega
      rw [hIdx]
      refine ih (by omega) f' [c0, c1] ?_ ?_ (symBufsMatch_cons hMc0' (symBufsMatch_cons hMc1 symBufsMatch_nil))
      · intro j hj
        by_cases heq : j = c.val
        · subst heq; simpa [f'] using hPair'
        · have hA : f' (2 * j) = f (2 * j) := by
            simp [f', heq, show 2 * j ≠ 2 * c.val + 1 by omega]
          have hB : f' (2 * j + 1) = f (2 * j + 1) := by
            simp [f', heq, show 2 * j + 1 ≠ 2 * c.val by omega]
          rw [hA, hB]; exact hDone j (by omega)
      · intro j hj1 hj2
        have hne : j ≠ c.val := by omega
        have hA : f' (2 * j) = f (2 * j) := by
          simp [f', hne, show 2 * j ≠ 2 * c.val + 1 by omega]
        have hB : f' (2 * j + 1) = f (2 * j + 1) := by
          simp [f', hne, show 2 * j + 1 ≠ 2 * c.val by omega]
        rw [hA, hB]; exact hTodo j (by omega) hj2
  have hMatch0 : SymBufsMatch [sbPoly512 ePtr f0, sbZeta zetaPtr dqZeta]
      [.init ePtr .full eBs, .init zetaPtr dqZeta zetaAtom.bytes] :=
    symBufsMatch_cons (sbPoly512_matches_init hELen hECh)
      (symBufsMatch_cons (by
        have hZ : zetaAtom.bytes.length ≤ 2 ^ 64 := by rw [zetaAtom_bytes_len]; decide
        simpa [sbZeta, zetaAtom_bytes_len] using SymBuf.Matches.init_constBytes (base := zetaPtr) (dq := dqZeta) hZ)
        symBufsMatch_nil)
  exact hLoop 15 (by omega) f0 _ (fun _ hc => by omega)
    (fun c _ hc => ⟨by simp [f0, show 2 * c < 32 by omega], by simp [f0, show 2 * c + 1 < 32 by omega]⟩)
    hMatch0

private def hwBarrett8hLit (u : BitVec 128) : BitVec 128 :=
  simdMla8h u
    (simdSshr8h
      (simdAdd8h (simdSqdmulh8h u (dup8x16 20159#16))
        5316993114016037027336470557871834112#128) 11)
    323002139300386343124531078118684750591#128

private theorem hwBarrett8hLit_eq (u : BitVec 128) : hwBarrett8hLit u = hwBarrett8h u :=
  (simdBarrett_mla_lit_eq u).trans (hwBarrett8h_eq u).symm

private def b211BarrettCache (f : Nat → BitVec 128) : List (Nat × BitVec 128) :=
  ([31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 15, 14,
    17, 16, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] : List Nat).map
    fun k => (16 * k, hwBarrett8hLit (f k))

private theorem b211BarrettCache_lookup (f : Nat → BitVec 128) (k : Fin 32) :
    lookupNat (b211BarrettCache f) (16 * k.val) = some (hwBarrett8hLit (f k.val)) := by
  fin_cases k <;> rfl

/-- Exact 3-block symbolic trace of `b209..b211` (Stage 8 Barrett reduction + loop control),
    evaluated once parametrically over arbitrary `r1`, `shaR`, `eHatR16`, `ePtr`. -/
private theorem step_b209_to_b211_exact
    (r1 shaR eHatR16 zetaPtr x29 ab21072 ePtr : BitVec 64) (f : Nat → BitVec 128) :
    ∃ sargs211 sbufs211 senv211,
      runBrChain mlkemV5KyberKg_l1 (fun _ => none) (fun _ => none) 2 209
        (b209SArgs r1 shaR eHatR16 zetaPtr x29 ab21072)
        [sbPoly512 ePtr f] =
        some (211, sargs211, sbufs211) ∧
      stepMlKemOpsFast (fun _ => none) (fun _ => none) blk211.ops sargs211.reverse sbufs211 =
        some (senv211, [{ sbPoly512 ePtr f with cache16 := b211BarrettCache f }]) ∧
      symEnvGet senv211 0 = .val (.bool (!(r1 - 4#64 == 0#64))) ∧
      (([101, 100, 99, 98, 97, 96, 95, 94, 93, 91, 90, 89, 87, 69, 68, 67, 66, 65, 64, 1,
         62, 61, 60, 59, 58, 57, 56].map (symEnvGet senv211)).map
        (SymVal.eval (bases2 ePtr 0#64))) =
        [ .int .w64 (shaR + 128#64), .int .w64 (eHatR16 + 512#64), .int .w64 zetaPtr,
          .int .w64 18426#64, .int .w64 37463#64, .int .w64 24313#64, .int .w64 732#64, .int .w64 608#64,
          .int .w64 x29,
          .int .w64 1017#64, .int .w64 55004#64, .int .w64 8800#64, .int .w64 ab21072,
          .int .w64 411#64, .int .w64 8859#64, .int .w64 26675#64, .int .w64 63965#64,
          .int .w64 49373#64, .int .w64 62209#64,
          .int .w64 (0#64 ||| r1),
          .int .w64 20159#64, .int .w64 64434#64, .int .w64 63934#64, .int .w64 21438#64,
          .int .w64 39294#64, .int .w64 64855#64, .int .w64 63994#64 ] :=
  ⟨_, _, _, rfl, rfl, rfl, rfl⟩

/-- Full `b209..b211` (Barrett reduction + loop exit/backedge) as pure Tier-1 `BufReaches`. -/
private theorem kyberKgV5_b209_to_exit_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {ab0 zetaPtr : BitVec 64} (r : Fin 4)
    {v7 : Fin 32 → BitVec 128} {eBs : List (BitVec 8)}
    (hELen : eBs.length = 512)
    (hECh : ∀ k : Fin 32, (eBs.drop (16 * k.val)).take 16 = Val.encodeLE .w128 (.v128 (v7 k)))
    (hNext : ∀ eBs' : List (BitVec 8),
      eBs' = poly32Bytes (hwStage8Barrett (Vec32.ofFn v7)).get →
      if r.val < 3 then
        BufReaches (promoteFn mlkemV5KyberKg_l1 .empty) symAddr ab tls Stop
          186 (b186ArgsVal ab0 zetaPtr (r.val + 1)) rs
          [.init (ab0 + BitVec.ofNat 64 (2384 + 512 * r.val)) .full eBs'] arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5KyberKg_l1 .empty) symAddr ab tls Stop
          212 [] rs
          [.init (ab0 + BitVec.ofNat 64 (2384 + 512 * r.val)) .full eBs'] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 .empty) symAddr ab tls Stop
      209 (b209ArgsVal (BitVec.ofNat 64 (r.val + 1))
        (ab0 + BitVec.ofNat 64 (23504 + 128 * r.val))
        (ab0 + BitVec.ofNat 64 (2400 + 512 * r.val))
        zetaPtr (ab0 + 25504#64) (ab0 + 21072#64)
        (ab0 + BitVec.ofNat 64 (2384 + 512 * r.val))) rs
      [.init (ab0 + BitVec.ofNat 64 (2384 + 512 * r.val)) .full eBs] arm64BufRawSem := by
  let ePtr := ab0 + BitVec.ofNat 64 (2384 + 512 * r.val)
  let shaR := ab0 + BitVec.ofNat 64 (23504 + 128 * r.val)
  let eHatR16 := ab0 + BitVec.ofNat 64 (2400 + 512 * r.val)
  let f7 : Nat → BitVec 128 := fun k => if h : k < 32 then v7 ⟨k, h⟩ else 0#128
  rcases step_b209_to_b211_exact (BitVec.ofNat 64 (r.val + 1)) shaR eHatR16 zetaPtr
      (ab0 + 25504#64) (ab0 + 21072#64) ePtr f7 with
    ⟨sargs211, sbufs211, senv211, hChain, hStep211, hCond, hLoopArgs⟩
  have hMatch0 : SymBufsMatch [sbPoly512 ePtr f7] [.init ePtr .full eBs] :=
    symBufsMatch_cons (sbPoly512_matches_init hELen hECh) symBufsMatch_nil
  have hBases0 : ∀ i sb, ([sbPoly512 ePtr f7])[i]? = some sb → sb.base = bases2 ePtr 0#64 i := by
    intro i sb hi; cases i with | zero => cases hi; rfl | succ _ => cases hi
  refine bufReaches_runBrChain (bases := bases2 ePtr 0#64)
    (symMap := fun _ => none) (allocaMap := fun _ => none)
    2 hBases0 (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) hChain hMatch0 ?_
  intro m211 hM211
  have hBases211 := runBrChain_preserves_bases hChain hBases0
  refine bufReaches_condBr_of_stepMlKemOpsFast (bases := bases2 ePtr 0#64)
    (symMap := fun _ => none) (allocaMap := fun _ => none)
    blk211_eq blk211_term hBases211 (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
    hStep211 (by rw [hCond]; rfl) hM211 ?_
  intro m' hM'
  rcases symBufsMatch_cons_elim hM' with ⟨c0, rest, hm', hMc0, hMr⟩
  have hrest : rest = [] := MlKemV5BufSim.symBufsMatch_nil_elim hMr
  rcases hMc0 with ⟨eBs', hc0, hELen', _, _, hC16', _, _⟩
  subst hrest; subst hc0; subst hm'
  have hEBytes : eBs' = poly32Bytes (hwStage8Barrett (Vec32.ofFn v7)).get := by
    refine bs_eq_poly32Bytes hELen' fun k => ?_
    have hLk := b211BarrettCache_lookup f7 k
    have hEqC := (hC16' (16 * k.val) (hwBarrett8hLit (f7 k.val)) hLk).2.2
    rw [hEqC]
    congr 2
    have hFk : f7 k.val = v7 k := by simp [f7, k.isLt]
    rw [hFk, hwBarrett8hLit_eq]
    fin_cases k <;> rfl
  have hCondEq : (!(BitVec.ofNat 64 (r.val + 1) - 4#64 == 0#64)) = decide (r.val < 3) := by
    fin_cases r <;> decide
  have hLoopArgsEq :
      [ .int .w64 (shaR + 128#64), .int .w64 (eHatR16 + 512#64), .int .w64 zetaPtr,
        .int .w64 18426#64, .int .w64 37463#64, .int .w64 24313#64, .int .w64 732#64, .int .w64 608#64,
        .int .w64 (ab0 + 25504#64),
        .int .w64 1017#64, .int .w64 55004#64, .int .w64 8800#64, .int .w64 (ab0 + 21072#64),
        .int .w64 411#64, .int .w64 8859#64, .int .w64 26675#64, .int .w64 63965#64,
        .int .w64 49373#64, .int .w64 62209#64,
        .int .w64 (0#64 ||| BitVec.ofNat 64 (r.val + 1)),
        .int .w64 20159#64, .int .w64 64434#64, .int .w64 63934#64, .int .w64 21438#64,
        .int .w64 39294#64, .int .w64 64855#64, .int .w64 63994#64 ] =
      b186ArgsVal ab0 zetaPtr (r.val + 1) := by
    have h1 : shaR + 128#64 = ab0 + BitVec.ofNat 64 (23504 + 128 * (r.val + 1)) := by
      dsimp only [shaR]
      rw [BitVec.add_assoc, show (BitVec.ofNat 64 (23504 + 128 * r.val) + 128#64) =
        BitVec.ofNat 64 (23504 + 128 * (r.val + 1)) by
        rw [show (128#64 : BitVec 64) = BitVec.ofNat 64 128 from rfl, ← BitVec.ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)]
    have h2 : eHatR16 + 512#64 = ab0 + BitVec.ofNat 64 (2400 + 512 * (r.val + 1)) := by
      dsimp only [eHatR16]
      rw [BitVec.add_assoc, show (BitVec.ofNat 64 (2400 + 512 * r.val) + 512#64) =
        BitVec.ofNat 64 (2400 + 512 * (r.val + 1)) by
        rw [show (512#64 : BitVec 64) = BitVec.ofNat 64 512 from rfl, ← BitVec.ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)]
    have h3 : (0#64 ||| BitVec.ofNat 64 (r.val + 1)) = BitVec.ofNat 64 (r.val + 1) := by
      simp [BitVec.zero_or]
    simp only [b186ArgsVal, h1, h2, h3]
  have hOut := hNext eBs' hEBytes
  rw [hCondEq]
  by_cases hr : r.val < 3
  · rw [decide_eq_true hr]; simp only [↓reduceIte]; rw [hLoopArgs, hLoopArgsEq]
    simp only [hr, ↓reduceIte] at hOut; exact hOut
  · rw [decide_eq_false hr]; simp only [Bool.false_eq_true, ↓reduceIte, List.map_nil]
    simp only [hr, ↓reduceIte] at hOut; exact hOut

/-! ## 6. Stage 2A (`b186` + `b187..b192` → `b193`, CBD2 Sampling) -/

private theorem dup8x16_ff03_eq : dup8x16 0xff03#16 = 0xff03ff03ff03ff03ff03ff03ff03ff03#128 := by decide
private theorem dup8x16_ffc3_eq : dup8x16 0xffc3#16 = 0xffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3#128 := by decide
private theorem dup8x16_fff3_eq : dup8x16 0xfff3#16 = 0xfff3fff3fff3fff3fff3fff3fff3fff3#128 := by decide

private theorem simdDeinterleave4_16b_eq_ld4 (bs : List (BitVec 8)) (sIdx : Nat) (hS : sIdx < 4) :
    MlKemV5SimdBridgesWave4.simdDeinterleave4_16b ⟨sIdx, hS⟩
      (word128OfBytesLE bs 0) (word128OfBytesLE bs 16)
      (word128OfBytesLE bs 32) (word128OfBytesLE bs 48) =
    AsmCore.simdDeinterleaveReg true 0#2 4 sIdx
      (word128OfBytesLE bs 0) (word128OfBytesLE bs 16)
      (word128OfBytesLE bs 32) (word128OfBytesLE bs 48) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  let e : Fin 16 := ⟨i / 8, by omega⟩
  have h1 : ∀ v : BitVec 128, v.getLsbD i =
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane8 v e).getLsbD (i % 8) := by
    intro v
    simp only [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane8, e,
      BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, decide_true, Bool.true_and]
    congr 1; omega
  rw [h1, h1, MlKemV5SimdBridgesWave4.lane8_simdDeinterleave4_16b,
      Decaps768ReencNoiseBase.lane8_simdDeinterleaveReg_ld4 bs sIdx hS]
  have hE : e.val < 16 := e.isLt
  split_ifs with c1 c2 c3 <;>
    rw [Decaps768ReencNoiseBase.lane8_word128OfBytesLE] <;>
    congr 2 <;> dsimp only <;> omega

private abbrev c460 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off460Atom.bytes 0
private abbrev c470 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off470Atom.bytes 0
private abbrev c480 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off480Atom.bytes 0
private abbrev c490 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off490Atom.bytes 0
private abbrev c4a0 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off4a0Atom.bytes 0
private abbrev c4b0 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off4b0Atom.bytes 0
private abbrev c4c0 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off4c0Atom.bytes 0
private abbrev c4d0 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off4d0Atom.bytes 0
private abbrev c4e0 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off4e0Atom.bytes 0
private abbrev c4f0 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off4f0Atom.bytes 0
private abbrev c500 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off500Atom.bytes 0
private abbrev c510 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off510Atom.bytes 0
private abbrev c520 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off520Atom.bytes 0
private abbrev c530 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off530Atom.bytes 0
private abbrev c540 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off540Atom.bytes 0
private abbrev c550 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off550Atom.bytes 0
private abbrev c560 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off560Atom.bytes 0
private abbrev c570 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off570Atom.bytes 0
private abbrev c580 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off580Atom.bytes 0
private abbrev c590 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off590Atom.bytes 0
private abbrev c5a0 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off5a0Atom.bytes 0
private abbrev c5b0 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off5b0Atom.bytes 0
private abbrev cbdM03 : BitVec 128 := 0x00030003000300030003000300030003#128

private def cbdLowChunk (orig : Nat → BitVec 128) (k : Nat) : BitVec 128 :=
  if k = 102 then 0x07060706030203020504050401000100#128
  else if k = 103 then 0x03020302030203020100010001000100#128
  else if 127 ≤ k ∧ k ≤ 148 then
    match k with
    | 127 => c5b0 | 128 => c5a0 | 129 => c590 | 130 => c580 | 131 => c570 | 132 => c560
    | 133 => c550 | 134 => c540 | 135 => c530 | 136 => c520 | 137 => c510 | 138 => c500
    | 139 => c4f0 | 140 => c4d0 | 141 => c4a0 | 142 => c490 | 143 => c480 | 144 => c470
    | 145 => c460 | 146 => c4e0 | 147 => c4c0 | 148 => c4b0
    | _ => orig k
  else orig k

private theorem cbdLowChunk_matches_table :
    kyberKgCbd2CstTable.all (fun p =>
      (p.1 % 16 == 0) && (cbdLowChunk (fun _ => 0#128) (p.1 / 16) == p.2)) = true := by
  decide

private theorem cbdLowChunk_matches_init {ab0 : BitVec 64} {bs : List (BitVec 8)}
    (hLen : bs.length = 2384)
    (hCsts : ∀ p ∈ kyberKgCbd2CstTable, (bs.drop p.1).take 16 = leBytes128 p.2) :
    SymBuf.Matches
      { base := ab0, len := 2384, dq := .full,
        chunk16 := some (cbdLowChunk (fun k => word128OfBytesLE bs (16 * k))) }
      (.init ab0 .full bs) := by
  have hBase := symBuf_chunk16_matches_init ab0 .full 149 bs hLen (by decide)
  rcases hBase with ⟨bs', hCell, hL, hLe, hCB, hC16, hC8, hChk⟩
  cases hCell
  refine ⟨bs, rfl, hL, hLe, hCB, hC16, hC8, ?_⟩
  intro g k hg _ hLt
  cases hg
  have hCstCase : ∀ (off : Nat) (v : BitVec 128),
      (off, v) ∈ kyberKgCbd2CstTable → k = off / 16 →
      (bs.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (cbdLowChunk (fun j => word128OfBytesLE bs (16 * j)) k)) := by
    intro off v hMem hk
    have hAll := List.all_eq_true.mp cbdLowChunk_matches_table (off, v) hMem
    simp only [Bool.and_eq_true, beq_iff_eq] at hAll
    have hSlot := hCsts (off, v) hMem
    have h16k : 16 * k = off := by omega
    rw [h16k, hSlot, Val.encodeLE, hk]
    have hCbdEq : cbdLowChunk (fun j => word128OfBytesLE bs (16 * j)) (off / 16) =
        cbdLowChunk (fun _ => 0#128) (off / 16) := by
      simp only [kyberKgCbd2CstTable, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
        (cases h; rfl)
    rw [hCbdEq, hAll.2]
  by_cases h102 : k = 102
  · exact hCstCase 0x660 0x07060706030203020504050401000100#128 (by decide) (by omega)
  · by_cases h103 : k = 103
    · exact hCstCase 0x670 0x03020302030203020100010001000100#128 (by decide) (by omega)
    · by_cases hHi : 127 ≤ k ∧ k ≤ 148
      · rcases hHi with ⟨hLo, hUp⟩
        interval_cases k
        · exact hCstCase 0x7f0 c5b0 (by decide) rfl
        · exact hCstCase 0x800 c5a0 (by decide) rfl
        · exact hCstCase 0x810 c590 (by decide) rfl
        · exact hCstCase 0x820 c580 (by decide) rfl
        · exact hCstCase 0x830 c570 (by decide) rfl
        · exact hCstCase 0x840 c560 (by decide) rfl
        · exact hCstCase 0x850 c550 (by decide) rfl
        · exact hCstCase 0x860 c540 (by decide) rfl
        · exact hCstCase 0x870 c530 (by decide) rfl
        · exact hCstCase 0x880 c520 (by decide) rfl
        · exact hCstCase 0x890 c510 (by decide) rfl
        · exact hCstCase 0x8a0 c500 (by decide) rfl
        · exact hCstCase 0x8b0 c4f0 (by decide) rfl
        · exact hCstCase 0x8c0 c4d0 (by decide) rfl
        · exact hCstCase 0x8d0 c4a0 (by decide) rfl
        · exact hCstCase 0x8e0 c490 (by decide) rfl
        · exact hCstCase 0x8f0 c480 (by decide) rfl
        · exact hCstCase 0x900 c470 (by decide) rfl
        · exact hCstCase 0x910 c460 (by decide) rfl
        · exact hCstCase 0x920 c4e0 (by decide) rfl
        · exact hCstCase 0x930 c4c0 (by decide) rfl
        · exact hCstCase 0x940 c4b0 (by decide) rfl
      · have hOrig : cbdLowChunk (fun j => word128OfBytesLE bs (16 * j)) k =
            word128OfBytesLE bs (16 * k) := by
          simp only [cbdLowChunk, h102, h103, hHi, ↓reduceIte]
        rw [hOrig]
        exact hChk (fun j => word128OfBytesLE bs (16 * j)) k rfl rfl hLt

private def blk186 : V4Block := mlkemV5KyberKg_l1.blocks[186]'(by decide)
private def blk187 : V4Block := mlkemV5KyberKg_l1.blocks[187]'(by decide)
private def blk188 : V4Block := mlkemV5KyberKg_l1.blocks[188]'(by decide)
private def blk189 : V4Block := mlkemV5KyberKg_l1.blocks[189]'(by decide)
private def blk190 : V4Block := mlkemV5KyberKg_l1.blocks[190]'(by decide)
private def blk191 : V4Block := mlkemV5KyberKg_l1.blocks[191]'(by decide)
private def blk192 : V4Block := mlkemV5KyberKg_l1.blocks[192]'(by decide)

private theorem blk186_eq : mlkemV5KyberKg_l1.blocks[186]? = some blk186 := rfl
private theorem blk187_eq : mlkemV5KyberKg_l1.blocks[187]? = some blk187 := rfl
private theorem blk188_eq : mlkemV5KyberKg_l1.blocks[188]? = some blk188 := rfl
private theorem blk189_eq : mlkemV5KyberKg_l1.blocks[189]? = some blk189 := rfl
private theorem blk192_eq : mlkemV5KyberKg_l1.blocks[192]? = some blk192 := rfl

private theorem blk186_term :
    blk186.term = .br 187 [34, 66, 65, 64, 63, 62, 61, 60, 59, 58, 32, 57, 56, 55, 54,
      53, 52, 51, 50, 49, 48, 47, 46, 36, 45, 44, 43, 42, 41, 40] := rfl

private theorem blk187_term :
    blk187.term = .br 188 [113, 112, 67, 56, 110, 109, 108, 107, 106, 105, 104, 68, 102, 101,
      100, 99, 4, 1, 6, 3, 11, 8, 5, 2, 0, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87,
      86, 85, 84] := rfl

private theorem blk188_term :
    blk188.term = .br 189 [105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 0, 94, 93, 92,
      91, 21, 90, 7, 8, 11, 2, 16, 58, 61, 4, 26, 6, 12, 3, 20, 23, 37, 17, 25, 10, 18, 36,
      5, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66] := rfl

private theorem blk189_term :
    blk189.term = .br 190 [136, 135, 51, 133, 132, 131, 130, 129, 128, 127, 126, 5, 124, 123,
      122, 121, 11, 119, 4, 117, 31, 64, 72, 114, 28, 77, 45, 26, 73, 110, 37, 70, 59, 75,
      47, 58, 106, 105, 13, 103, 102, 22, 100, 40, 7, 0, 97, 96, 95, 94, 93, 92, 91, 90, 49,
      88, 87, 86, 85, 84, 83] := rfl

private theorem blk192_term :
    blk192.term = .condBr 0
      187 [77, 76, 17, 74, 73, 72, 71, 70, 69, 68, 66, 65, 64, 63, 61, 47, 46, 45, 44, 43,
           42, 41, 40, 39, 38, 37, 36, 35, 34, 33]
      193 [77, 76, 17, 74, 73, 72, 71, 70, 69, 68, 65, 64, 63, 61, 47, 46, 45, 44, 43, 42,
           41, 40, 38, 37, 36, 35, 34, 33] := rfl

private def bases4 (b0 b1 b2 b3 : BitVec 64) : Nat → BitVec 64
  | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ => 0#64

private def b186ZeroCache : List (Nat × BitVec 128) :=
  (List.range 32).map fun k => (21072 + 16 * k, 0#128)

private theorem b186ZeroCache_keys_written :
    ∀ p ∈ b186ZeroCache, 21072 ≤ p.1 ∧ p.1 + 16 ≤ 21584 := by
  intro p hp
  simp only [b186ZeroCache, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨k, hk, rfl⟩; omega

private def b187ArgsVal (ab0 zetaPtr : BitVec 64) (r : Nat) : List Val := [
  .int .w64 (BitVec.ofNat 64 r + 1#64),
  .int .w64 (ab0 + BitVec.ofNat 64 (23504 + 128 * r)),
  .int .w64 (ab0 + BitVec.ofNat 64 (2400 + 512 * r)),
  .int .w64 zetaPtr,
  .int .w64 18426#64, .int .w64 37463#64, .int .w64 24313#64, .int .w64 732#64, .int .w64 608#64,
  .int .w64 (ab0 + 25504#64),
  .int .w64 (ab0 + BitVec.ofNat 64 (23504 + 128 * r)),
  .int .w64 1017#64, .int .w64 55004#64, .int .w64 8800#64,
  .int .w64 (ab0 + 21072#64),
  .int .w64 411#64, .int .w64 8859#64, .int .w64 26675#64, .int .w64 63965#64,
  .int .w64 49373#64, .int .w64 62209#64,
  .int .w64 (BitVec.ofNat 64 r),
  .int .w64 20159#64, .int .w64 0#64,
  .int .w64 64434#64, .int .w64 63934#64, .int .w64 21438#64, .int .w64 39294#64,
  .int .w64 64855#64, .int .w64 63994#64
]

private theorem step_b186_exact (ab0 zetaPtr : BitVec 64) (r : Nat) (f : Nat → BitVec 128) :
    let sb0 : SymBuf := { base := ab0, len := 25440, dq := .full, chunk16 := some f }
    ∃ senv',
      stepMlKemOpsFast (fun _ => none) p1AllocaMap blk186.ops
        ((b186ArgsVal ab0 zetaPtr r).map SymVal.val).reverse [sb0] =
        some (senv', [{ sb0 with cache16 := b186ZeroCache }]) ∧
      (([34, 66, 65, 64, 63, 62, 61, 60, 59, 58, 32, 57, 56, 55, 54, 53, 52, 51, 50,
         49, 48, 47, 46, 36, 45, 44, 43, 42, 41, 40].map (symEnvGet senv')).map
        (SymVal.eval (fun _ => ab0))) =
        b187ArgsVal ab0 zetaPtr r := by
  let shaR := ab0 + BitVec.ofNat 64 (23504 + 128 * r)
  have h : ∃ senv',
      stepMlKemOpsFast (fun _ => none) p1AllocaMap blk186.ops
        ((b186ArgsVal ab0 zetaPtr r).map SymVal.val).reverse
        [{ base := ab0, len := 25440, dq := .full, chunk16 := some f }] =
        some (senv', [{ base := ab0, len := 25440, dq := .full, cache16 := b186ZeroCache, chunk16 := some f }]) ∧
      (([34, 66, 65, 64, 63, 62, 61, 60, 59, 58, 32, 57, 56, 55, 54, 53, 52, 51, 50,
         49, 48, 47, 46, 36, 45, 44, 43, 42, 41, 40].map (symEnvGet senv')).map
        (SymVal.eval (fun _ => ab0))) =
      [ .int .w64 (BitVec.ofNat 64 r + 1#64),
        .int .w64 shaR,
        .int .w64 (ab0 + BitVec.ofNat 64 (2400 + 512 * r)),
        .int .w64 zetaPtr,
        .int .w64 18426#64, .int .w64 37463#64, .int .w64 24313#64, .int .w64 732#64, .int .w64 608#64,
        .int .w64 (ab0 + 25504#64),
        .int .w64 (0#64 ||| shaR),
        .int .w64 1017#64, .int .w64 55004#64, .int .w64 8800#64,
        .int .w64 (ab0 + 21072#64),
        .int .w64 411#64, .int .w64 8859#64, .int .w64 26675#64, .int .w64 63965#64,
        .int .w64 49373#64, .int .w64 62209#64,
        .int .w64 (BitVec.ofNat 64 r),
        .int .w64 20159#64, .int .w64 0#64,
        .int .w64 64434#64, .int .w64 63934#64, .int .w64 21438#64, .int .w64 39294#64,
        .int .w64 64855#64, .int .w64 63994#64 ] := ⟨_, rfl, rfl⟩
  rw [BitVec.zero_or] at h
  exact h

private def b187SArgs (r1 shaR eHatR16 zetaPtr rVal : BitVec 64) (half : Bool) : List SymVal := [
  .val (.int .w64 r1), .val (.int .w64 shaR), .val (.int .w64 eHatR16), .val (.int .w64 zetaPtr),
  .val (.int .w64 18426#64), .val (.int .w64 37463#64), .val (.int .w64 24313#64),
  .val (.int .w64 732#64), .val (.int .w64 608#64), .ptr 3 72,
  .ptr 2 (if half then 64 else 0),
  .val (.int .w64 1017#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64), .ptr 1 0,
  .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
  .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
  .val (.int .w64 rVal), .val (.int .w64 20159#64),
  .val (.int .w64 (if half then 256#64 else 0#64)),
  .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
  .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64)
]

private def b188SArgs (r1 shaR zetaPtr rVal : BitVec 64) (half : Bool)
    (e3 s0 e1 e2 o1 o2 o3 s1 ah0Lo : BitVec 128) : List SymVal := [
  .val (.int .w64 r1), .val (.int .w64 shaR), .ptr 0 1952, .ptr 0 1952,
  .val (.int .w64 zetaPtr),
  .val (.int .w64 18426#64), .val (.int .w64 37463#64), .val (.int .w64 24313#64),
  .val (.int .w64 732#64), .val (.int .w64 608#64), .ptr 3 72,
  .ptr 2 (if half then 128 else 64),
  .val (.int .w64 1017#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64), .ptr 1 0,
  .val (.v128 e3), .val (.v128 s0), .val (.v128 e1), .val (.v128 e2),
  .val (.v128 o1), .val (.v128 o2), .val (.v128 o3), .val (.v128 s1), .val (.v128 ah0Lo),
  .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
  .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
  .val (.int .w64 rVal), .val (.int .w64 20159#64),
  .val (.int .w64 (if half then 256#64 else 0#64)),
  .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
  .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64)
]

private def b189SArgs (r1 shaR zetaPtr rVal : BitVec 64) (half : Bool)
    (lo0 hi0 ah0 lo1 hi1 ah1 : BitVec 128) : List SymVal := [
  .val (.int .w64 r1), .val (.int .w64 shaR), .ptr 0 1952, .ptr 0 1952,
  .val (.int .w64 zetaPtr),
  .val (.int .w64 18426#64), .val (.int .w64 37463#64), .val (.int .w64 24313#64),
  .val (.int .w64 732#64), .val (.int .w64 608#64), .ptr 3 72,
  .val (.v128 (simdUshr8h hi0 14)),
  .ptr 2 (if half then 128 else 64),
  .val (.int .w64 1017#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64),
  .val (.v128 (ah0 &&& cbdM03)),
  .ptr 1 0,
  .val (.v128 (simdUshr8h hi1 4 &&& cbdM03)),
  .val (.v128 c5b0),
  .val (.v128 (simdUshr8h hi0 12 &&& dup8x16 0xfff3#16)),
  .val (.v128 (simdUshr8h hi0 2 &&& cbdM03)),
  .val (.v128 (simdSub8h (simdUshr8h lo0 12 &&& dup8x16 0xfff3#16) (simdUshr8h lo0 14))),
  .val (.v128 hi1), .val (.v128 hi0),
  .val (.v128 (simdUshr8h hi1 6 &&& cbdM03)),
  .val (.v128 (simdSub8h (simdUshr8h lo1 4 &&& cbdM03) (simdUshr8h lo1 6 &&& cbdM03))),
  .val (.v128 (ah1 &&& cbdM03)),
  .val (.v128 (simdUshr8h lo0 8)),
  .val (.v128 (simdUshr8h hi1 2 &&& cbdM03)),
  .val (.v128 (simdSub8h (lo0 &&& cbdM03) (simdUshr8h lo0 2 &&& cbdM03))),
  .val (.v128 (simdSub8h (simdUshr8h lo0 4 &&& cbdM03) (simdUshr8h lo0 6 &&& cbdM03))),
  .val (.v128 (simdUshr8h lo0 10)),
  .val (.v128 (simdSub8h (simdUshr8h lo1 8 &&& dup8x16 0xff03#16) (simdUshr8h lo1 10 &&& dup8x16 0xffc3#16))),
  .val (.v128 (simdSub8h (simdUshr8h lo1 12 &&& dup8x16 0xfff3#16) (simdUshr8h lo1 14))),
  .val (.v128 (simdUshr8h hi0 4 &&& cbdM03)),
  .val (.v128 (simdSub8h (lo1 &&& cbdM03) (simdUshr8h lo1 2 &&& cbdM03))),
  .val (.v128 (simdUshr8h hi1 10)),
  .val (.v128 (simdUshr8h hi0 6 &&& cbdM03)),
  .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
  .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
  .val (.int .w64 rVal), .val (.int .w64 20159#64),
  .val (.int .w64 (if half then 256#64 else 0#64)),
  .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
  .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64)
]

private def b190ScrCache (r0 : Fin 8 → BitVec 128) : List (Nat × BitVec 128) := [
  (1872, simdIns32 (simdTbl2_16b (r0 0) (r0 1) c580) 1 (lane32 (simdTbl2_16b (r0 2) (r0 3) c570) 1)),
  (1904, simdIns32 (simdTbl2_16b (r0 0) (r0 1) c550) 1 (lane32 (simdZip2_8h (r0 2) (r0 3)) 1)),
  (1888, simdTbl2_16b (r0 0) (r0 1) c4f0),
  (1824, simdZip2_8h (r0 0) (r0 1)),
  (1984, simdTrn2_8h (r0 0) (r0 1)),
  (2000, simdZip1_8h (r0 2) (r0 3)),
  (1920, simdTrn1_8h (r0 2) (r0 3)),
  (2016, simdTbl2_16b (r0 2) (r0 3) c4a0),
  (1968, r0 5),
  (1952, r0 4),
  (1936, simdZip1_8h (r0 0) (r0 1))
]

private def b190SArgs (r1 shaR zetaPtr rVal : BitVec 64) (half : Bool)
    (r0 r1Vec : Fin 8 → BitVec 128) : List SymVal := [
  .val (.int .w64 r1), .val (.int .w64 shaR),
  .ptr 1 (if half then 256 else 0), .ptr 0 1952,
  .val (.int .w64 zetaPtr),
  .val (.int .w64 18426#64), .val (.int .w64 37463#64), .val (.int .w64 24313#64),
  .val (.int .w64 732#64), .val (.int .w64 608#64), .ptr 3 72,
  .val (.v128 (simdTbl2_16b (r1Vec 6) (r1Vec 7) c4b0)),
  .ptr 2 (if half then 128 else 64),
  .val (.int .w64 1017#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64),
  .val (.v128 (simdTbl2_16b (r1Vec 2) (r1Vec 3) c4a0)),
  .ptr 1 0,
  .val (.v128 (simdTrn2_8h (r0 2) (r0 3))),
  .val (.v128 c5b0),
  .val (.v128 (simdZip1_8h (r1Vec 0) (r1Vec 1))),
  .val (.v128 c520),
  .val (.v128 (r0 2)), .val (.v128 (r0 3)), .val (.v128 (r0 6)), .val (.v128 (r0 7)),
  .val (.v128 c550), .val (.v128 c570), .val (.v128 c580),
  .val (.v128 (r1Vec 1)),
  .val (.v128 (simdTbl2_16b (r1Vec 4) (r1Vec 5) c4c0)),
  .val (.v128 c560),
  .val (.v128 (r1Vec 4)), .val (.v128 (r1Vec 5)), .val (.v128 (r1Vec 6)), .val (.v128 (r1Vec 7)),
  .val (.v128 (r0 0)), .val (.v128 (r0 1)),
  .val (.v128 c530),
  .val (.v128 (r1Vec 2)), .val (.v128 (r1Vec 3)),
  .val (.v128 c4f0),
  .val (.v128 (r1Vec 0)),
  .val (.bool half),
  .val (.v128 (simdTbl2_16b (r0 2) (r0 3) c530)),
  .val (.v128 c5a0),
  .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
  .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
  .val (.int .w64 rVal), .val (.int .w64 20159#64),
  .val (.int .w64 (if half then 512#64 else 256#64)),
  .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
  .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64)
]

private def b192OutCache (half : Bool) (r0 r1Vec : Fin 8 → BitVec 128) : List (Nat × BitVec 128) :=
  let base := if half then 256 else 0
  let t0 := hwTranspose8x8 (r0 0) (r0 1) (r0 2) (r0 3) (r0 4) (r0 5) (r0 6) (r0 7)
  let t1 := hwTranspose8x8 (r1Vec 0) (r1Vec 1) (r1Vec 2) (r1Vec 3) (r1Vec 4) (r1Vec 5) (r1Vec 6) (r1Vec 7)
  [ (base + 16, t0 1), (base + 0, t0 0), (base + 80, t0 5), (base + 64, t0 4),
    (base + 48, t0 3), (base + 32, t0 2), (base + 112, t0 7), (base + 96, t0 6),
    (base + 144, t1 1), (base + 128, t1 0), (base + 176, t1 3), (base + 160, t1 2),
    (base + 240, t1 7), (base + 224, t1 6), (base + 208, t1 5), (base + 192, t1 4) ]

private theorem b192OutCache_lookup (half : Bool) (r0 r1Vec : Fin 8 → BitVec 128) (m : Fin 16) :
    lookupNat (b192OutCache half r0 r1Vec) ((if half then 256 else 0) + 16 * m.val) =
      some (if hm : m.val < 8 then
              hwTranspose8x8 (r0 0) (r0 1) (r0 2) (r0 3) (r0 4) (r0 5) (r0 6) (r0 7) ⟨m.val, hm⟩
            else
              hwTranspose8x8 (r1Vec 0) (r1Vec 1) (r1Vec 2) (r1Vec 3) (r1Vec 4) (r1Vec 5) (r1Vec 6) (r1Vec 7) ⟨m.val - 8, by omega⟩) := by
  cases half <;> fin_cases m <;> rfl

private theorem b192OutCache_miss_other_half (half : Bool) (r0 r1Vec : Fin 8 → BitVec 128)
    {k : Nat} (hk : if half then k < 16 else 16 ≤ k) :
    lookupNat (b192OutCache half r0 r1Vec) (16 * k) = none := by
  refine lookupNat_eq_none_of_forall_ne _ _ fun p hp hEq => ?_
  cases half <;>
    (simp only [Bool.false_eq_true, ↓reduceIte] at hk;
     simp only [b192OutCache, List.mem_cons, List.not_mem_nil, or_false] at hp;
     rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
       (simp only [Bool.false_eq_true, ↓reduceIte] at hEq; omega))

private def b193ArgsVal (ab0 zetaPtr : BitVec 64) (r : Nat) : List Val := [
  .int .w64 (BitVec.ofNat 64 r + 1#64),
  .int .w64 (ab0 + BitVec.ofNat 64 (23504 + 128 * r)),
  .int .w64 (ab0 + BitVec.ofNat 64 (2400 + 512 * r)),
  .int .w64 zetaPtr,
  .int .w64 18426#64, .int .w64 37463#64, .int .w64 24313#64, .int .w64 732#64, .int .w64 608#64,
  .int .w64 (ab0 + 25504#64),
  .int .w64 1017#64, .int .w64 55004#64, .int .w64 8800#64,
  .int .w64 (ab0 + 21072#64),
  .int .w64 411#64, .int .w64 8859#64, .int .w64 26675#64, .int .w64 63965#64,
  .int .w64 49373#64, .int .w64 62209#64,
  .int .w64 (BitVec.ofNat 64 r),
  .int .w64 20159#64,
  .int .w64 64434#64, .int .w64 63934#64, .int .w64 21438#64, .int .w64 39294#64,
  .int .w64 64855#64, .int .w64 63994#64
]

private theorem word128OfBytesLE_eq_of_slice_eq {xs ys : List (BitVec 8)} {a b : Nat}
    (hSlice : (xs.drop a).take 16 = (ys.drop b).take 16) :
    word128OfBytesLE xs a = word128OfBytesLE ys b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 : ∀ v : BitVec 128, v.getLsbD i =
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane8 v ⟨i / 8, by omega⟩).getLsbD (i % 8) := by
    intro v
    simp only [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane8,
      BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, decide_true, Bool.true_and]
    congr 1; omega
  rw [h1, h1, Decaps768ReencNoiseBase.lane8_word128OfBytesLE, Decaps768ReencNoiseBase.lane8_word128OfBytesLE]
  have hAt : ((xs.drop a).take 16)[i / 8]? = ((ys.drop b).take 16)[i / 8]? :=
    congrArg (fun l => l[i / 8]?) hSlice
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
      List.getElem?_take_of_lt (by omega), List.getElem?_drop] at hAt
  simp only [List.getD_eq_getElem?_getD, hAt]

private theorem step_b187_exact (ab0 r1 shaR eHatR16 zetaPtr rVal : BitVec 64)
    (half : Bool) (origChunk outChunk : Nat → BitVec 128) (shaBs : List (BitVec 8)) :
    let bs64 := if half then shaBs.drop 64 else shaBs.take 64
    let sb0 : SymBuf := { base := ab0, len := 2384, dq := .full, chunk16 := some (cbdLowChunk origChunk) }
    let sb1 : SymBuf := { base := ab0 + 21072#64, len := 512, dq := .full, chunk16 := some outChunk }
    let sb2 : SymBuf := { base := shaR, len := 128, dq := .full, chunk16 := some (fun k => word128OfBytesLE shaBs (16 * k)) }
    let sb3 : SymBuf := { base := ab0 + 25432#64, len := 8, dq := .full }
    let c0 := word128OfBytesLE bs64 0
    let c1 := word128OfBytesLE bs64 16
    let c2 := word128OfBytesLE bs64 32
    let c3 := word128OfBytesLE bs64 48
    let t1 := AsmCore.simdDeinterleaveReg true 0#2 4 0 c0 c1 c2 c3
    let t2 := AsmCore.simdDeinterleaveReg true 0#2 4 1 c0 c1 c2 c3
    let t3 := AsmCore.simdDeinterleaveReg true 0#2 4 2 c0 c1 c2 c3
    let t4 := AsmCore.simdDeinterleaveReg true 0#2 4 3 c0 c1 c2 c3
    let w0_3 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4 c490
    let w4_7 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4 c480
    let w8_11 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4 c470
    let w12_15 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4 c460
    let m55 := 0x55555555555555555555555555555555#128
    let e0 := simdUshr4s w0_3 1 &&& m55
    let o0 := w0_3 &&& m55
    let e1 := simdUshr4s w4_7 1 &&& m55
    let o1 := w4_7 &&& m55
    let e2 := simdUshr4s w8_11 1 &&& m55
    let o2 := w8_11 &&& m55
    let e3 := simdUshr4s w12_15 1 &&& m55
    let o3 := w12_15 &&& m55
    ∃ senv',
      stepMlKemOpsFast (fun _ => none) p1AllocaMap blk187.ops
        (b187SArgs r1 shaR eHatR16 zetaPtr rVal half).reverse [sb0, sb1, sb2, sb3] =
        some (senv', [sb0, sb1, sb2, { sb3 with cache8 := [(0, eHatR16)] }]) ∧
      ([113, 112, 67, 56, 110, 109, 108, 107, 106, 105, 104, 68, 102, 101,
        100, 99, 4, 1, 6, 3, 11, 8, 5, 2, 0, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87,
        86, 85, 84].map (symEnvGet senv')) =
        b188SArgs r1 shaR zetaPtr rVal half
          e3 (simdAdd4s e0 o0) e1 e2 o1 o2 o3 (simdAdd4s e1 o1) (simdAddhn4h e0 o0) := by
  cases half
  · have h0 : word128OfBytesLE shaBs 0 = word128OfBytesLE (shaBs.take 64) 0 :=
      word128OfBytesLE_eq_of_slice_eq (by simp [List.take_take])
    have h1 : word128OfBytesLE shaBs 16 = word128OfBytesLE (shaBs.take 64) 16 :=
      word128OfBytesLE_eq_of_slice_eq (by rw [List.drop_take, List.take_take, Nat.min_eq_left (by decide)])
    have h2 : word128OfBytesLE shaBs 32 = word128OfBytesLE (shaBs.take 64) 32 :=
      word128OfBytesLE_eq_of_slice_eq (by rw [List.drop_take, List.take_take, Nat.min_eq_left (by decide)])
    have h3 : word128OfBytesLE shaBs 48 = word128OfBytesLE (shaBs.take 64) 48 :=
      word128OfBytesLE_eq_of_slice_eq (by rw [List.drop_take, List.take_take, Nat.min_eq_left (by decide)])
    refine ⟨_, rfl, ?_⟩
    dsimp only [b188SArgs, Decaps768ReencNoiseCbdPure.hwGatherU32x4]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← simdDeinterleave4_16b_eq_ld4 (shaBs.take 64) 0 (by decide),
        ← simdDeinterleave4_16b_eq_ld4 (shaBs.take 64) 1 (by decide),
        ← simdDeinterleave4_16b_eq_ld4 (shaBs.take 64) 2 (by decide),
        ← simdDeinterleave4_16b_eq_ld4 (shaBs.take 64) 3 (by decide)]
    rw [← h0, ← h1, ← h2, ← h3]; rfl
  · have h0 : word128OfBytesLE shaBs 64 = word128OfBytesLE (shaBs.drop 64) 0 :=
      word128OfBytesLE_eq_of_slice_eq (by simp)
    have h1 : word128OfBytesLE shaBs 80 = word128OfBytesLE (shaBs.drop 64) 16 :=
      word128OfBytesLE_eq_of_slice_eq (by simp [List.drop_drop])
    have h2 : word128OfBytesLE shaBs 96 = word128OfBytesLE (shaBs.drop 64) 32 :=
      word128OfBytesLE_eq_of_slice_eq (by simp [List.drop_drop])
    have h3 : word128OfBytesLE shaBs 112 = word128OfBytesLE (shaBs.drop 64) 48 :=
      word128OfBytesLE_eq_of_slice_eq (by simp [List.drop_drop])
    refine ⟨_, rfl, ?_⟩
    dsimp only [b188SArgs, Decaps768ReencNoiseCbdPure.hwGatherU32x4]
    simp only [↓reduceIte]
    rw [← simdDeinterleave4_16b_eq_ld4 (shaBs.drop 64) 0 (by decide),
        ← simdDeinterleave4_16b_eq_ld4 (shaBs.drop 64) 1 (by decide),
        ← simdDeinterleave4_16b_eq_ld4 (shaBs.drop 64) 2 (by decide),
        ← simdDeinterleave4_16b_eq_ld4 (shaBs.drop 64) 3 (by decide)]
    rw [← h0, ← h1, ← h2, ← h3]; rfl

private theorem step_b188_exact (ab0 r1 shaR eHatR16 zetaPtr rVal : BitVec 64)
    (half : Bool) (origChunk outChunk shaChunk : Nat → BitVec 128)
    (e3 s0 e1 e2 o1 o2 o3 s1 ah0Lo : BitVec 128) :
    let sb0 : SymBuf := { base := ab0, len := 2384, dq := .full, chunk16 := some (cbdLowChunk origChunk) }
    let sb1 : SymBuf := { base := ab0 + 21072#64, len := 512, dq := .full, chunk16 := some outChunk }
    let sb2 : SymBuf := { base := shaR, len := 128, dq := .full, chunk16 := some shaChunk }
    let sb3 : SymBuf := { base := ab0 + 25432#64, len := 8, dq := .full, cache8 := [(0, eHatR16)] }
    let lo0 := simdUzp1_8h s0 s1
    let hi0 := simdUzp2_8h s0 s1
    let ah0 := simdAddhn2_8h ah0Lo e1 o1
    let lo1 := simdUzp1_8h (simdAdd4s e2 o2) (simdAdd4s e3 o3)
    let hi1 := simdUzp2_8h (simdAdd4s e2 o2) (simdAdd4s e3 o3)
    let ah1 := simdAddhn2_8h (simdAddhn4h e2 o2) e3 o3
    ∃ senv',
      stepMlKemOpsFast (fun _ => none) p1AllocaMap blk188.ops
        (b188SArgs r1 shaR zetaPtr rVal half e3 s0 e1 e2 o1 o2 o3 s1 ah0Lo).reverse
        [sb0, sb1, sb2, sb3] =
        some (senv', [{ sb0 with cache16 := [(2016, simdUshr8h hi0 14)] }, sb1, sb2, sb3]) ∧
      ([105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 0, 94, 93, 92,
        91, 21, 90, 7, 8, 11, 2, 16, 58, 61, 4, 26, 6, 12, 3, 20, 23, 37, 17, 25, 10, 18, 36,
        5, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66].map (symEnvGet senv')) =
        b189SArgs r1 shaR zetaPtr rVal half lo0 hi0 ah0 lo1 hi1 ah1 := by
  cases half <;> exact ⟨_, rfl, rfl⟩

private theorem step_b189_exact (ab0 r1 shaR eHatR16 zetaPtr rVal : BitVec 64)
    (half : Bool) (origChunk outChunk shaChunk : Nat → BitVec 128)
    (lo0 hi0 ah0 lo1 hi1 ah1 : BitVec 128) :
    let sb0 : SymBuf := { base := ab0, len := 2384, dq := .full, cache16 := [(2016, simdUshr8h hi0 14)], chunk16 := some (cbdLowChunk origChunk) }
    let sb1 : SymBuf := { base := ab0 + 21072#64, len := 512, dq := .full, chunk16 := some outChunk }
    let sb2 : SymBuf := { base := shaR, len := 128, dq := .full, chunk16 := some shaChunk }
    let sb3 : SymBuf := { base := ab0 + 25432#64, len := 8, dq := .full, cache8 := [(0, eHatR16)] }
    let r0 := hwCbd2Row lo0 hi0 ah0
    let r1Vec := hwCbd2Row lo1 hi1 ah1
    ∃ senv',
      stepMlKemOpsFast (fun _ => none) p1AllocaMap blk189.ops
        (b189SArgs r1 shaR zetaPtr rVal half lo0 hi0 ah0 lo1 hi1 ah1).reverse
        [sb0, sb1, sb2, sb3] =
        some (senv', [{ sb0 with cache16 := b190ScrCache r0 }, sb1, sb2, sb3]) ∧
      ([136, 135, 51, 133, 132, 131, 130, 129, 128, 127, 126, 5, 124, 123,
        122, 121, 11, 119, 4, 117, 31, 64, 72, 114, 28, 77, 45, 26, 73, 110, 37, 70, 59, 75,
        47, 58, 106, 105, 13, 103, 102, 22, 100, 40, 7, 0, 97, 96, 95, 94, 93, 92, 91, 90, 49,
        88, 87, 86, 85, 84, 83].map (symEnvGet senv')) =
        b190SArgs r1 shaR zetaPtr rVal half r0 r1Vec := by
  cases half <;>
    (dsimp only [b190ScrCache, b190SArgs, hwCbd2Row];
     simp only [← dup8x16_ff03_eq, ← dup8x16_ffc3_eq, ← dup8x16_fff3_eq];
     exact ⟨_, rfl, rfl⟩)

private theorem step_b190_to_b192_exact (ab0 r1 shaR eHatR16 zetaPtr rVal : BitVec 64)
    (half : Bool) (origChunk outChunk shaChunk : Nat → BitVec 128)
    (r0 r1Vec : Fin 8 → BitVec 128) :
    let sb0 : SymBuf := { base := ab0, len := 2384, dq := .full, cache16 := b190ScrCache r0, chunk16 := some (cbdLowChunk origChunk) }
    let sb1 : SymBuf := { base := ab0 + 21072#64, len := 512, dq := .full, chunk16 := some outChunk }
    let sb2 : SymBuf := { base := shaR, len := 128, dq := .full, chunk16 := some shaChunk }
    let sb3 : SymBuf := { base := ab0 + 25432#64, len := 8, dq := .full, cache8 := [(0, eHatR16)] }
    ∃ sargs192 sbufs192 senv192 scrCache192,
      runBrChain mlkemV5KyberKg_l1 (fun _ => none) p1AllocaMap 2 190
        (b190SArgs r1 shaR zetaPtr rVal half r0 r1Vec) [sb0, sb1, sb2, sb3] =
        some (192, sargs192, sbufs192) ∧
      stepMlKemOpsFast (fun _ => none) p1AllocaMap blk192.ops sargs192.reverse sbufs192 =
        some (senv192,
          [{ sb0 with cache16 := scrCache192 },
           { sb1 with cache16 := b192OutCache half r0 r1Vec },
           sb2, sb3]) ∧
      (∀ p ∈ scrCache192, 1664 ≤ p.1 ∧ p.1 + 16 ≤ 2032) ∧
      symEnvGet senv192 0 = .val (.bool (!half)) ∧
      ([77, 76, 17, 74, 73, 72, 71, 70, 69, 68, 66, 65, 64, 63, 61, 47, 46, 45, 44, 43,
        42, 41, 40, 39, 38, 37, 36, 35, 34, 33].map (symEnvGet senv192)) =
        (if half then
          [ .val (.int .w64 r1), .val (.int .w64 shaR), .val (.int .w64 eHatR16), .val (.int .w64 zetaPtr),
            .val (.int .w64 18426#64), .val (.int .w64 37463#64), .val (.int .w64 24313#64),
            .val (.int .w64 732#64), .val (.int .w64 608#64), .ptr 3 72, .ptr 2 128,
            .val (.int .w64 1017#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64), .ptr 1 0,
            .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
            .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
            .val (.int .w64 rVal), .val (.int .w64 20159#64), .val (.int .w64 512#64),
            .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
            .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64) ]
        else b187SArgs r1 shaR eHatR16 zetaPtr rVal true) ∧
      ([77, 76, 17, 74, 73, 72, 71, 70, 69, 68, 65, 64, 63, 61, 47, 46, 45, 44, 43, 42,
        41, 40, 38, 37, 36, 35, 34, 33].map (symEnvGet senv192)) =
        [ .val (.int .w64 r1), .val (.int .w64 shaR), .val (.int .w64 eHatR16), .val (.int .w64 zetaPtr),
          .val (.int .w64 18426#64), .val (.int .w64 37463#64), .val (.int .w64 24313#64),
          .val (.int .w64 732#64), .val (.int .w64 608#64), .ptr 3 72,
          .val (.int .w64 1017#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64), .ptr 1 0,
          .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
          .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
          .val (.int .w64 rVal), .val (.int .w64 20159#64),
          .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
          .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64) ] := by
  cases half <;>
    refine ⟨_, _, _, _, rfl, rfl, ?_, rfl, rfl, rfl⟩ <;>
    (intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp;
     rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only; decide))

private theorem list4_base_eq {α : Type} {f : α → BitVec 64} {a0 a1 a2 a3 : α}
    {b0 b1 b2 b3 : BitVec 64}
    (h0 : f a0 = b0) (h1 : f a1 = b1) (h2 : f a2 = b2) (h3 : f a3 = b3) :
    ∀ i x, ([a0, a1, a2, a3])[i]? = some x → f x = bases4 b0 b1 b2 b3 i := by
  intro i x hi
  match i with
  | 0 => cases hi; exact h0
  | 1 => cases hi; exact h1
  | 2 => cases hi; exact h2
  | 3 => cases hi; exact h3
  | _ + 4 => cases hi

/-- One half (`half = false` or `half = true`) of CBD2 (`b187..b192`) as pure Tier-1 `BufReaches`. -/
private theorem kyberKgV5_cbd2_half_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {ab0 r1 shaR eHatR16 zetaPtr rVal : BitVec 64} (half : Bool)
    {lowBs outBs shaBs spillBs : List (BitVec 8)}
    (hAb0 : ab 0 = ab0)
    (hLowLen : lowBs.length = 2384)
    (hCsts : ∀ p ∈ kyberKgCbd2CstTable, (lowBs.drop p.1).take 16 = leBytes128 p.2)
    (hOutLen : outBs.length = 512)
    (hShaLen : shaBs.length = 128)
    (hSpillLen : spillBs.length = 8)
    (hNext : ∀ (lowBs' outBs' spillBs' : List (BitVec 8)),
      lowBs'.length = 2384 →
      (∀ idx, idx < 2384 → (idx < 1664 ∨ 2032 ≤ idx) → lowBs'[idx]? = lowBs[idx]?) →
      outBs'.length = 512 →
      (∀ m : Fin 16,
        (outBs'.drop ((if half then 256 else 0) + 16 * m.val)).take 16 =
          Val.encodeLE .w128 (.v128 (hwCbd2OutVec (if half then shaBs.drop 64 else shaBs.take 64) m))) →
      (∀ k : Nat, (if half then k < 16 else (16 ≤ k ∧ k < 32)) →
        (outBs'.drop (16 * k)).take 16 = (outBs.drop (16 * k)).take 16) →
      spillBs'.length = 8 →
      if !half then
        BufReaches (promoteFn mlkemV5KyberKg_l1 .empty) symAddr ab tls Stop
          187 ((b187SArgs r1 shaR eHatR16 zetaPtr rVal true).map
            (SymVal.eval (bases4 ab0 (ab0 + 21072#64) shaR (ab0 + 25432#64)))) rs
          [.init ab0 .full lowBs', .init (ab0 + 21072#64) .full outBs',
           .init shaR .full shaBs, .init (ab0 + 25432#64) .full spillBs'] arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5KyberKg_l1 .empty) symAddr ab tls Stop
          193 ([ .int .w64 r1, .int .w64 shaR, .int .w64 eHatR16, .int .w64 zetaPtr,
            .int .w64 18426#64, .int .w64 37463#64, .int .w64 24313#64, .int .w64 732#64, .int .w64 608#64,
            .int .w64 (ab0 + 25432#64 + 72#64),
            .int .w64 1017#64, .int .w64 55004#64, .int .w64 8800#64, .int .w64 (ab0 + 21072#64),
            .int .w64 411#64, .int .w64 8859#64, .int .w64 26675#64, .int .w64 63965#64,
            .int .w64 49373#64, .int .w64 62209#64, .int .w64 rVal, .int .w64 20159#64,
            .int .w64 64434#64, .int .w64 63934#64, .int .w64 21438#64, .int .w64 39294#64,
            .int .w64 64855#64, .int .w64 63994#64 ]) rs
          [.init ab0 .full lowBs', .init (ab0 + 21072#64) .full outBs',
           .init shaR .full shaBs, .init (ab0 + 25432#64) .full spillBs'] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 .empty) symAddr ab tls Stop
      187 ((b187SArgs r1 shaR eHatR16 zetaPtr rVal half).map
        (SymVal.eval (bases4 ab0 (ab0 + 21072#64) shaR (ab0 + 25432#64)))) rs
      [.init ab0 .full lowBs, .init (ab0 + 21072#64) .full outBs,
       .init shaR .full shaBs, .init (ab0 + 25432#64) .full spillBs] arm64BufRawSem := by
  let bases := bases4 ab0 (ab0 + 21072#64) shaR (ab0 + 25432#64)
  let origChunk : Nat → BitVec 128 := fun k => word128OfBytesLE lowBs (16 * k)
  let outChunk : Nat → BitVec 128 := fun k => word128OfBytesLE outBs (16 * k)
  let shaChunk : Nat → BitVec 128 := fun k => word128OfBytesLE shaBs (16 * k)
  let bs64 := if half then shaBs.drop 64 else shaBs.take 64
  have hAlloca : ∀ slot sv, p1AllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h; cases slot with | zero => cases h; simp [bases, bases4, SymVal.eval, hAb0] | succ _ => cases h
  have hMatch0 : SymBufsMatch
      [{ base := ab0, len := 2384, dq := .full, chunk16 := some (cbdLowChunk origChunk) },
       { base := ab0 + 21072#64, len := 512, dq := .full, chunk16 := some outChunk },
       { base := shaR, len := 128, dq := .full, chunk16 := some shaChunk },
       { base := ab0 + 25432#64, len := 8, dq := .full }]
      [.init ab0 .full lowBs, .init (ab0 + 21072#64) .full outBs,
       .init shaR .full shaBs, .init (ab0 + 25432#64) .full spillBs] :=
    symBufsMatch_cons (cbdLowChunk_matches_init hLowLen hCsts)
      (symBufsMatch_cons (symBuf_chunk16_matches_init (ab0 + 21072#64) .full 32 outBs hOutLen (by decide))
        (symBufsMatch_cons (symBuf_chunk16_matches_init shaR .full 8 shaBs hShaLen (by decide))
          (symBufsMatch_cons (by simpa [hSpillLen] using SymBuf.Matches.init_scratch (base := ab0 + 25432#64) (bs := spillBs) (by omega))
            symBufsMatch_nil)))
  have hBases4 : ∀ (c0 c1 : List (Nat × BitVec 128)) (c3 : List (Nat × BitVec 64)),
      ∀ i sb,
        ([{ base := ab0, len := 2384, dq := .full, cache16 := c0, chunk16 := some (cbdLowChunk origChunk) },
          { base := ab0 + 21072#64, len := 512, dq := .full, cache16 := c1, chunk16 := some outChunk },
          { base := shaR, len := 128, dq := .full, chunk16 := some shaChunk },
          { base := ab0 + 25432#64, len := 8, dq := .full, cache8 := c3 }] : List SymBuf)[i]? = some sb →
        sb.base = bases i :=
    fun _ _ _ => list4_base_eq (f := SymBuf.base) rfl rfl rfl rfl
  -- Step b187
  rcases step_b187_exact ab0 r1 shaR eHatR16 zetaPtr rVal half origChunk outChunk shaBs with
    ⟨senv187, hStep187, hExit187⟩
  refine bufReaches_br_of_stepMlKemOpsFast (bases := bases) (symMap := fun _ => none)
    (allocaMap := p1AllocaMap) blk187_eq blk187_term (hBases4 [] [] []) (fun _ _ h => nomatch h)
    hAlloca hStep187 hMatch0 ?_
  intro m188 hM188
  rw [hExit187]
  -- Step b188
  let c0 := word128OfBytesLE bs64 0
  let c1 := word128OfBytesLE bs64 16
  let c2 := word128OfBytesLE bs64 32
  let c3 := word128OfBytesLE bs64 48
  let t1 := AsmCore.simdDeinterleaveReg true 0#2 4 0 c0 c1 c2 c3
  let t2 := AsmCore.simdDeinterleaveReg true 0#2 4 1 c0 c1 c2 c3
  let t3 := AsmCore.simdDeinterleaveReg true 0#2 4 2 c0 c1 c2 c3
  let t4 := AsmCore.simdDeinterleaveReg true 0#2 4 3 c0 c1 c2 c3
  let w0_3 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4 c490
  let w4_7 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4 c480
  let w8_11 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4 c470
  let w12_15 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4 c460
  let m55 := 0x55555555555555555555555555555555#128
  let e0 := simdUshr4s w0_3 1 &&& m55
  let o0 := w0_3 &&& m55
  let e1 := simdUshr4s w4_7 1 &&& m55
  let o1 := w4_7 &&& m55
  let e2 := simdUshr4s w8_11 1 &&& m55
  let o2 := w8_11 &&& m55
  let e3 := simdUshr4s w12_15 1 &&& m55
  let o3 := w12_15 &&& m55
  rcases step_b188_exact ab0 r1 shaR eHatR16 zetaPtr rVal half origChunk outChunk shaChunk
      e3 (simdAdd4s e0 o0) e1 e2 o1 o2 o3 (simdAdd4s e1 o1) (simdAddhn4h e0 o0) with
    ⟨senv188, hStep188, hExit188⟩
  refine bufReaches_br_of_stepMlKemOpsFast (bases := bases) (symMap := fun _ => none)
    (allocaMap := p1AllocaMap) blk188_eq blk188_term (hBases4 [] [] [(0, eHatR16)])
    (fun _ _ h => nomatch h) hAlloca hStep188 hM188 ?_
  intro m189 hM189
  rw [hExit188]
  -- Step b189
  let lo0 := simdUzp1_8h (simdAdd4s e0 o0) (simdAdd4s e1 o1)
  let hi0 := simdUzp2_8h (simdAdd4s e0 o0) (simdAdd4s e1 o1)
  let ah0 := simdAddhn2_8h (simdAddhn4h e0 o0) e1 o1
  let lo1 := simdUzp1_8h (simdAdd4s e2 o2) (simdAdd4s e3 o3)
  let hi1 := simdUzp2_8h (simdAdd4s e2 o2) (simdAdd4s e3 o3)
  let ah1 := simdAddhn2_8h (simdAddhn4h e2 o2) e3 o3
  rcases step_b189_exact ab0 r1 shaR eHatR16 zetaPtr rVal half origChunk outChunk shaChunk
      lo0 hi0 ah0 lo1 hi1 ah1 with ⟨senv189, hStep189, hExit189⟩
  refine bufReaches_br_of_stepMlKemOpsFast (bases := bases) (symMap := fun _ => none)
    (allocaMap := p1AllocaMap) blk189_eq blk189_term
    (hBases4 [(2016, simdUshr8h hi0 14)] [] [(0, eHatR16)])
    (fun _ _ h => nomatch h) hAlloca hStep189 hM189 ?_
  intro m190 hM190
  rw [hExit189]
  -- Step b190..b192
  let r0Vec := hwCbd2Row lo0 hi0 ah0
  let r1Vec := hwCbd2Row lo1 hi1 ah1
  rcases step_b190_to_b192_exact ab0 r1 shaR eHatR16 zetaPtr rVal half origChunk outChunk shaChunk
      r0Vec r1Vec with ⟨sargs192, sbufs192, senv192, scrCache192, hChain190, hStep192, hScrRange, hCond192, hLoop192, hExit192⟩
  refine bufReaches_runBrChain (bases := bases) (symMap := fun _ => none) (allocaMap := p1AllocaMap)
    2 (hBases4 (b190ScrCache r0Vec) [] [(0, eHatR16)]) (fun _ _ h => nomatch h) hAlloca
    hChain190 hM190 ?_
  intro m192 hM192
  have hBases192 := runBrChain_preserves_bases hChain190 (hBases4 (b190ScrCache r0Vec) [] [(0, eHatR16)])
  refine bufReaches_condBr_of_stepMlKemOpsFast (bases := bases) (symMap := fun _ => none)
    (allocaMap := p1AllocaMap) blk192_eq blk192_term hBases192 (fun _ _ h => nomatch h) hAlloca
    hStep192 (by rw [hCond192]; rfl) hM192 ?_
  intro m' hM'
  rcases symBufsMatch_cons_elim hM' with ⟨c0', r1', hm', hMc0', hMr1'⟩
  rcases symBufsMatch_cons_elim hMr1' with ⟨c1', r2', hr1', hMc1', hMr2'⟩
  rcases symBufsMatch_cons_elim hMr2' with ⟨c2', r3', hr2', hMc2', hMr3'⟩
  rcases symBufsMatch_cons_elim hMr3' with ⟨c3', r4', hr3', hMc3', hMr4'⟩
  have hr4' : r4' = [] := MlKemV5BufSim.symBufsMatch_nil_elim hMr4'
  subst hr4'; subst hr3'; subst hr2'; subst hr1'; subst hm'
  rcases hMc0' with ⟨lowBs', hc0', hLowLen', _, _, _, _, hLowChk'⟩
  rcases hMc1' with ⟨outBs', hc1', hOutLen', _, _, hOutC16', _, hOutChk'⟩
  rcases hMc2' with ⟨shaBs', hc2', hShaLen', _, _, _, _, hShaChk'⟩
  rcases hMc3' with ⟨spillBs', hc3', hSpillLen', _, _, _, _, _⟩
  subst hc0'; subst hc1'; subst hc2'; subst hc3'
  have hShaSame : shaBs' = shaBs := by
    refine list_eq_of_chunks16 (n := 8) (by omega) (by omega) fun j hj => ?_
    have h1 := hShaChk' shaChunk j rfl rfl (by dsimp only; omega)
    have h2 := (word128OfBytesLE_encodeLE_seg (bs := shaBs) (off := 16 * j) (by omega)).symm
    exact h1.trans h2.symm
  subst hShaSame
  have hLowPres : ∀ idx, idx < 2384 → (idx < 1664 ∨ 2032 ≤ idx) → lowBs'[idx]? = lowBs[idx]? := by
    intro idx hLt hOut
    have hMiss : lookupNat scrCache192 (16 * (idx / 16)) = none := by
      refine lookupNat_eq_none_of_forall_ne _ _ fun p hp hEq => ?_
      have ⟨hLo, hHi⟩ := hScrRange p hp
      omega
    have hCh' := hLowChk' (cbdLowChunk origChunk) (idx / 16) rfl hMiss (by dsimp only; omega)
    have hCh0 : (lowBs.drop (16 * (idx / 16))).take 16 =
        Val.encodeLE .w128 (.v128 (cbdLowChunk origChunk (idx / 16))) := by
      have hM0 := cbdLowChunk_matches_init (ab0 := ab0) hLowLen hCsts
      exact hM0.get_chunk16 rfl rfl (by dsimp only; omega)
    exact getElem?_eq_of_chunk16 (hCh'.trans hCh0.symm)
  have hOutNew : ∀ m : Fin 16,
      (outBs'.drop ((if half then 256 else 0) + 16 * m.val)).take 16 =
        Val.encodeLE .w128 (.v128 (hwCbd2OutVec bs64 m)) := by
    intro m
    have hLk := b192OutCache_lookup half r0Vec r1Vec m
    have hEq := (hOutC16' _ _ hLk).2.2
    rw [hEq]
    congr 2
  have hOutOld : ∀ k : Nat, (if half then k < 16 else (16 ≤ k ∧ k < 32)) →
      (outBs'.drop (16 * k)).take 16 = (outBs.drop (16 * k)).take 16 := by
    intro k hk
    have hMiss := b192OutCache_miss_other_half half r0Vec r1Vec (k := k)
      (by cases half <;> simp only [↓reduceIte, Bool.false_eq_true] at hk ⊢ <;> omega)
    have hCh' := hOutChk' outChunk k rfl hMiss
      (by dsimp only; cases half <;> simp only [↓reduceIte, Bool.false_eq_true] at hk <;> omega)
    have hCh0 := (word128OfBytesLE_encodeLE_seg (bs := outBs) (off := 16 * k)
      (by cases half <;> simp only [↓reduceIte, Bool.false_eq_true] at hk <;> omega)).symm
    exact hCh'.trans hCh0.symm
  have hCont := hNext lowBs' outBs' spillBs' hLowLen' hLowPres hOutLen' hOutNew hOutOld hSpillLen'
  cases half
  · simp only [Bool.not_false, ↓reduceIte] at hCont ⊢
    rw [hLoop192]; exact hCont
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hCont ⊢
    rw [hExit192]; exact hCont

/-! ## 7. Stage 2B (`b193..b205` → `b206`, Forward NTT Stages 1–5) -/

private theorem dup8x16_hwMontZeta_7 :
    dup8x16 (Decaps768InvNttPure.hwMontZeta 7) = 1048859969757069804220670949892686026#128 := by decide
private theorem dup8x16_hwMontZeta_8 :
    dup8x16 (Decaps768InvNttPure.hwMontZeta 8) = 339399662985994394816258201186809020245#128 := by decide
private theorem dup8x16_hwMontZeta_11 :
    dup8x16 (Decaps768InvNttPure.hwMontZeta 11) = 945012447998944081030505509309251766#128 := by decide
private theorem dup8x16_hwMontZeta_23 :
    dup8x16 (Decaps768InvNttPure.hwMontZeta 23) = 339612550405598552548798040340005060478#128 := by decide
private theorem dup8x16_202_eq :
    dup8x16 202#16 = 1048859969757069804220670949892686026#128 := by decide
private theorem dup8x16_182_eq :
    dup8x16 182#16 = 945012447998944081030505509309251766#128 := by decide
private theorem dup8x16_65331_eq :
    dup8x16 65331#16 = 339223122199005581086834919937817182003#128 := by decide

private def blk198 : V4Block := mlkemV5KyberKg_l1.blocks[198]'(by decide)
private theorem blk198_eq : mlkemV5KyberKg_l1.blocks[198]? = some blk198 := rfl
private def blk198BrArgs : List VarId :=
  [134, 133, 132, 131, 130, 129, 128, 127, 126, 125, 6, 122, 121, 120, 19, 118, 31, 35, 116, 115,
   114, 113, 10, 111, 25, 109, 33, 8, 105, 104, 4, 3, 55, 71, 34, 97, 17, 0, 9, 18, 90, 89, 88, 87,
   86, 85, 84, 43, 82, 81, 80, 79, 78, 77, 76, 75]
private theorem blk198_term : blk198.term = .br 199 blk198BrArgs := rfl

private def b193SArgs (r1 shaR eHatR16 zetaPtr x29 ab21072 rVal : BitVec 64) : List SymVal := [
  .val (.int .w64 r1), .val (.int .w64 shaR), .val (.int .w64 eHatR16), .val (.int .w64 zetaPtr),
  .val (.int .w64 18426#64), .val (.int .w64 37463#64), .val (.int .w64 24313#64),
  .val (.int .w64 732#64), .val (.int .w64 608#64), .val (.int .w64 x29),
  .val (.int .w64 1017#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64),
  .val (.int .w64 ab21072),
  .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
  .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
  .val (.int .w64 rVal), .val (.int .w64 20159#64),
  .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
  .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64)
]

private def b195SArgs (r1 shaR eHatR16 zetaPtr x29 ab21072 rVal : BitVec 64) (s1 s2 : Vec32) : List SymVal := [
  .val (.int .w64 r1), .val (.int .w64 shaR), .val (.int .w64 eHatR16), .val (.int .w64 zetaPtr),
  .val (.int .w64 18426#64), .val (.int .w64 37463#64), .val (.int .w64 24313#64),
  .val (.int .w64 732#64), .val (.int .w64 608#64), .val (.int .w64 x29),
  .val (.v128 (simdSshr8h (simdSqdmulh8h s1.v11 (dup8x16 65177#16)) 1)),
  .val (.int .w64 787#64), .val (.int .w64 1017#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64),
  .val (.v128 (dup8x16 14745#16)), .val (.int .w64 ab21072),
  .val (.v128 (simdSqdmulh8h s1.v12 (dup8x16 65177#16))),
  .val (.v128 s1.v27), .val (.v128 s1.v31), .val (.v128 s1.v30), .val (.v128 s1.v28),
  .val (.v128 s1.v4), .val (.v128 s2.v0), .val (.v128 s1.v24), .val (.v128 s1.v5),
  .val (.v128 (simdMul8h s1.v13 (dup8x16 14745#16))), .val (.v128 (dup8x16 3329#16)),
  .val (.v128 (simdMul8h s1.v12 (dup8x16 14745#16))),
  .val (.v128 s1.v14), .val (.v128 s1.v26), .val (.v128 s1.v1),
  .val (.v128 (dup8x16 65177#16)), .val (.v128 s1.v2), .val (.v128 s2.v8),
  .val (.v128 s1.v3), .val (.v128 s1.v29),
  .val (.v128 (simdSshr8h (simdSqdmulh8h s1.v10 (dup8x16 65177#16)) 1)),
  .val (.v128 s1.v15),
  .val (.v128 (simdSshr8h (simdSqdmulh8h (simdMul8h s1.v10 (dup8x16 14745#16)) (dup8x16 3329#16)) 1)),
  .val (.v128 (simdSshr8h (simdSqdmulh8h (simdMul8h s1.v11 (dup8x16 14745#16)) (dup8x16 3329#16)) 1)),
  .val (.v128 (simdSub8h (simdSshr8h (simdSqdmulh8h s1.v9 (dup8x16 65177#16)) 1)
    (simdSshr8h (simdSqdmulh8h (simdMul8h s1.v9 (dup8x16 14745#16)) (dup8x16 3329#16)) 1))),
  .val (.v128 (simdSqdmulh8h s1.v13 (dup8x16 65177#16))),
  .val (.v128 s1.v25),
  .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
  .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
  .val (.int .w64 rVal), .val (.int .w64 20159#64), .val (.int .w64 0#64),
  .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
  .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64)
]

private def b195ScrCache (s1 : Vec32) : List (Nat × BitVec 128) := [
  (1792, s1.v7), (1904, s1.v21), (1920, s1.v23), (2000, s1.v6), (1888, s1.v22),
  (1856, s1.v20), (1984, s1.v17), (1824, s1.v19), (2016, s1.v16), (1952, s1.v18)
]

private def vec32From1317 (f : Nat → BitVec 128) : Vec32 :=
  Vec32.mk
    (f 1317) (f 1318) (f 1319) (f 1320) (f 1321) (f 1322) (f 1323) (f 1324)
    (f 1325) (f 1326) (f 1327) (f 1328) (f 1329) (f 1330) (f 1331) (f 1332)
    (f 1333) (f 1334) (f 1335) (f 1336) (f 1337) (f 1338) (f 1339) (f 1340)
    (f 1341) (f 1342) (f 1343) (f 1344) (f 1345) (f 1346) (f 1347) (f 1348)

private def b195LowChunk (orig : Nat → BitVec 128) (s1 : Vec32) (k : Nat) : BitVec 128 :=
  if k = 103 then 0x03020302030203020100010001000100#128
  else if k = 112 then s1.v7
  else if k = 114 then s1.v19
  else if k = 116 then s1.v20
  else if k = 118 then s1.v22
  else if k = 119 then s1.v21
  else if k = 120 then s1.v23
  else if k = 122 then s1.v18
  else if k = 124 then s1.v17
  else if k = 125 then s1.v6
  else if k = 126 then s1.v16
  else orig k

private def b198SArgs (r1 shaR eHatR16 zetaPtr x29 ab21072 rVal : BitVec 64) (s2 s3 : Vec32) : List SymVal := [
  .val (.int .w64 r1), .val (.int .w64 shaR), .val (.int .w64 eHatR16), .val (.int .w64 zetaPtr),
  .val (.int .w64 18426#64), .val (.int .w64 37463#64), .val (.int .w64 24313#64),
  .val (.int .w64 732#64), .val (.int .w64 608#64), .val (.int .w64 x29),
  .val (.v128 (simdMul8h s2.v21 (dup8x16 28191#16))),
  .val (.int .w64 44629#64), .val (.int .w64 1017#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64),
  .val (.v128 (simdSqdmulh8h (simdMul8h s2.v15 (dup8x16 53134#16)) (dup8x16 3329#16))),
  .val (.int .w64 ab21072),
  .val (.v128 s2.v17), .val (.v128 s3.v4), .val (.v128 s2.v29), .val (.v128 s2.v19),
  .val (.v128 s3.v5), .val (.v128 s2.v16), .val (.v128 s2.v28),
  .val (.v128 (simdSqdmulh8h s2.v14 (dup8x16 1422#16))), .val (.v128 (dup8x16 3329#16)),
  .val (.v128 (simdSshr8h (simdSqdmulh8h s2.v13 (dup8x16 1422#16)) 1)),
  .val (.v128 s2.v22), .val (.v128 s2.v23), .val (.v128 s3.v6), .val (.v128 s3.v7),
  .val (.v128 (dup8x16 28191#16)), .val (.v128 s3.v3), .val (.v128 s2.v21),
  .val (.v128 (simdSqdmulh8h (simdMul8h s2.v14 (dup8x16 53134#16)) (dup8x16 3329#16))),
  .val (.v128 (simdSshr8h (simdSqdmulh8h (simdMul8h s2.v13 (dup8x16 53134#16)) (dup8x16 3329#16)) 1)),
  .val (.v128 (simdSqdmulh8h s2.v20 (dup8x16 287#16))),
  .val (.v128 s3.v1),
  .val (.v128 (simdSub8h (simdSshr8h (simdSqdmulh8h s2.v12 (dup8x16 1422#16)) 1)
    (simdSshr8h (simdSqdmulh8h (simdMul8h s2.v12 (dup8x16 53134#16)) (dup8x16 3329#16)) 1))),
  .val (.v128 (simdMul8h s2.v20 (dup8x16 28191#16))),
  .val (.v128 (simdSqdmulh8h s2.v15 (dup8x16 1422#16))),
  .val (.v128 s2.v8), .val (.v128 s3.v2), .val (.v128 (dup8x16 287#16)), .val (.v128 s3.v0),
  .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
  .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
  .val (.int .w64 rVal), .val (.int .w64 20159#64), .val (.int .w64 0#64),
  .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
  .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64)
]

private def b198ScrCache12 (s2 : Vec32) : List (Nat × BitVec 128) := [
  (1824, s2.v31), (1856, s2.v30), (1952, s2.v27), (1792, s2.v18),
  (1984, s2.v26), (2016, s2.v25), (2000, s2.v24), (1872, s2.v11),
  (1776, s2.v2), (1840, s2.v9), (1936, s2.v10), (1808, s2.v8)
]

private def b201SArgs (r1 shaR eHatR16 zetaPtr x29 ab21072 : BitVec 64)
    (s2 s3 s4In : Vec32) : List SymVal := [
  .val (.int .w64 r1), .val (.int .w64 shaR), .val (.int .w64 eHatR16), .val (.int .w64 zetaPtr),
  .val (.int .w64 18426#64), .val (.int .w64 37463#64), .val (.int .w64 24313#64),
  .val (.int .w64 732#64), .val (.int .w64 608#64), .val (.int .w64 x29),
  .val (.v128 (simdSshr8h (simdSqdmulh8h s3.v18 (dup8x16 962#16)) 1)),
  .val (.int .w64 54334#64), .val (.int .w64 1017#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64),
  .val (.int .w64 ab21072),
  .val (.v128 (dup8x16 64334#16)), .val (.v128 s2.v27), .val (.v128 s3.v17),
  .val (.v128 (simdSub8h (simdSshr8h (simdSqdmulh8h s3.v14 (dup8x16 182#16)) 1)
    (simdSshr8h (simdSqdmulh8h (simdMul8h s3.v14 (dup8x16 49846#16)) (dup8x16 3329#16)) 1))),
  .val (.v128 (dup8x16 3329#16)),
  .val (.v128 (simdSub8h (simdSshr8h (simdSqdmulh8h s3.v15 (dup8x16 182#16)) 1)
    (simdSshr8h (simdSqdmulh8h (simdMul8h s3.v15 (dup8x16 49846#16)) (dup8x16 3329#16)) 1))),
  .val (.v128 s3.v23), .val (.v128 s3.v22), .val (.v128 (dup8x16 1358#16)), .val (.v128 s4In.v13),
  .val (.v128 (simdSub8h (simdSshr8h (simdSqdmulh8h s2.v29 (dup8x16 202#16)) 1)
    (simdSshr8h (simdSqdmulh8h (simdMul8h s2.v29 (dup8x16 48842#16)) (dup8x16 3329#16)) 1))),
  .val (.v128 (simdSub8h (simdSshr8h (simdSqdmulh8h s2.v28 (dup8x16 202#16)) 1)
    (simdSshr8h (simdSqdmulh8h (simdMul8h s2.v28 (dup8x16 48842#16)) (dup8x16 3329#16)) 1))),
  .val (.v128 s3.v12),
  .val (.v128 (simdSshr8h (simdSqdmulh8h (simdMul8h s3.v18 (dup8x16 10690#16)) (dup8x16 3329#16)) 1)),
  .val (.v128 s3.v26), .val (.v128 s3.v30), .val (.v128 s3.v13),
  .val (.v128 (simdSub8h (simdSshr8h (simdSqdmulh8h s3.v19 (dup8x16 962#16)) 1)
    (simdSshr8h (simdSqdmulh8h (simdMul8h s3.v19 (dup8x16 10690#16)) (dup8x16 3329#16)) 1))),
  .val (.v128 (simdSub8h (simdSshr8h (simdSqdmulh8h s2.v31 (dup8x16 202#16)) 1)
    (simdSshr8h (simdSqdmulh8h (simdMul8h s2.v31 (dup8x16 48842#16)) (dup8x16 3329#16)) 1))),
  .val (.v128 (simdMul8h s3.v22 (dup8x16 1358#16))),
  .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
  .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
  .ptr 1 0, .val (.int .w64 20159#64), .val (.int .w64 0#64),
  .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
  .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64)
]

private def b201ScrCache (s2 s3 : Vec32) : List (Nat × BitVec 128) := [
  (1920, s3.v21), (1936, s3.v20), (1888, s3.v13), (1904, s3.v12),
  (1824, s2.v31), (1856, s2.v30), (1952, s2.v27), (1792, s2.v18),
  (1984, s2.v26), (2016, s2.v25), (2000, s2.v24), (1872, s2.v11),
  (1776, s2.v2), (1840, s2.v9), (1808, s2.v8)
]

private def b201EhatCache (s3 s4In : Vec32) : List (Nat × BitVec 128) := [
  (176, s4In.v11), (160, s4In.v10), (144, s4In.v9), (128, s4In.v8),
  (112, s4In.v7), (96, s4In.v6), (80, s4In.v5), (64, s4In.v4),
  (48, s4In.v3), (32, s4In.v2), (16, s4In.v1), (0, s4In.v0),
  (272, s3.v17), (256, s3.v16)
]

private def b203SArgsMix (r1 shaR eHatR16 zetaPtr x29 ab21072 : BitVec 64)
    (s4In s4 s5In : Vec32) : List SymVal := [
  .val (.int .w64 r1), .val (.int .w64 shaR), .val (.int .w64 eHatR16), .val (.int .w64 zetaPtr),
  .val (.int .w64 18426#64), .val (.int .w64 37463#64), .val (.int .w64 24313#64),
  .val (.int .w64 732#64), .val (.int .w64 608#64), .val (.int .w64 x29),
  .val (.v128 s5In.v1),
  .val (.int .w64 64707#64), .val (.int .w64 1017#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64),
  .val (.v128 (simdSshr8h (simdSqdmulh8h (simdMul8h s4In.v5 (dup8x16 39176#16)) (dup8x16 3329#16)) 1)),
  .val (.int .w64 ab21072),
  .val (.v128 s4In.v7),
  .val (.v128 (simdSshr8h (simdSqdmulh8h s4In.v3 (dup8x16 64211#16)) 1)),
  .val (.v128 (dup8x16 3329#16)),
  .val (.v128 (simdSshr8h (simdSqdmulh8h (simdMul8h s4In.v3 (dup8x16 17363#16)) (dup8x16 3329#16)) 1)),
  .val (.v128 s5In.v0), .val (.v128 (dup8x16 383#16)), .val (.v128 s4In.v4),
  .val (.v128 (dup8x16 65331#16)), .val (.v128 (dup8x16 5571#16)),
  .val (.v128 (simdMul8h s4In.v7 (dup8x16 36479#16))),
  .val (.v128 s4.v17), .val (.v128 s4In.v2), .val (.v128 s4In.v6),
  .val (.v128 (simdSshr8h (simdSqdmulh8h s4In.v5 (dup8x16 264#16)) 1)),
  .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
  .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
  .ptr 1 0, .val (.int .w64 20159#64), .val (.int .w64 0#64),
  .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
  .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64)
]

private def b203EhatCacheMix (s4In s4 : Vec32) : List (Nat × BitVec 128) := [
  (496, s4.v31), (480, s4.v30), (464, s4.v29), (448, s4.v28),
  (432, s4.v27), (416, s4.v26), (400, s4.v25), (384, s4.v24),
  (368, s4.v23), (352, s4.v22), (336, s4.v21), (320, s4.v20),
  (304, s4.v19), (288, s4.v18), (256, s4.v16), (240, s4.v15),
  (224, s4.v14), (272, s4.v17), (208, s4In.v13), (192, s4.v12),
  (176, s4In.v11), (160, s4In.v10), (144, s4In.v9), (128, s4In.v8),
  (112, s4In.v7), (96, s4In.v6), (80, s4In.v5), (64, s4In.v4),
  (48, s4In.v3), (32, s4In.v2), (16, s4In.v1), (0, s4In.v0)
]

private def b206EhatCache (s5 : Vec32) : List (Nat × BitVec 128) := [
  (496, s5.v31), (480, s5.v30), (464, s5.v29), (448, s5.v28),
  (432, s5.v27), (416, s5.v26), (400, s5.v25), (384, s5.v24),
  (368, s5.v23), (352, s5.v22), (336, s5.v21), (320, s5.v20),
  (304, s5.v19), (288, s5.v18), (272, s5.v17), (256, s5.v16),
  (240, s5.v15), (224, s5.v14), (208, s5.v13), (192, s5.v12),
  (176, s5.v11), (160, s5.v10), (144, s5.v9), (128, s5.v8),
  (112, s5.v7), (96, s5.v6), (80, s5.v5), (64, s5.v4),
  (48, s5.v3), (32, s5.v2), (16, s5.v1), (0, s5.v0)
]

private theorem b195ScrCache_keys_written (s1 : Vec32) :
    ∀ p ∈ b195ScrCache s1, 1792 ≤ p.1 ∧ p.1 + 16 ≤ 2032 := by
  intro p hp
  simp only [b195ScrCache, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only; decide)

private theorem b201ScrCache_keys_written (s2 s3 : Vec32) :
    ∀ p ∈ b201ScrCache s2 s3, 1776 ≤ p.1 ∧ p.1 + 16 ≤ 2032 := by
  intro p hp
  simp only [b201ScrCache, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only; decide)

private theorem b203EhatCacheMix_diag_lookup (s4 : Vec32) (k : Fin 32) :
    lookupNat (b203EhatCacheMix s4 s4) (16 * k.val) = some (s4.get k) := by
  fin_cases k <;> rfl

private theorem b206EhatCache_lookup (s5 : Vec32) (k : Fin 32) :
    lookupNat (b206EhatCache s5) (16 * k.val) = some (s5.get k) := by
  fin_cases k <;> rfl

/-- Stage 2B chunk 1 (`b193..b194` → `b195`): reads `s0` from `[21072..21584)` and writes
    10 scratch slots in `[1792..2032)`. -/
private theorem step_b193_b194_exact (ab0 r1 shaR eHatR16 zetaPtr x29 ab21072 rVal : BitVec 64)
    (f : Nat → BitVec 128) :
    let s0 := vec32From1317 f
    let s1 := hwFwdStage1 s0
    let s2 := hwFwdStage2 s1
    let sb0 : SymBuf := { base := ab0, len := 25440, dq := .full, chunk16 := some f }
    ∃ a194 b194,
      runBrChain mlkemV5KyberKg_l1 (fun _ => none) p1AllocaMap 1 193
        (b193SArgs r1 shaR eHatR16 zetaPtr x29 ab21072 rVal) [sb0] = some (194, a194, b194) ∧
      runBrChain mlkemV5KyberKg_l1 (fun _ => none) p1AllocaMap 1 194 a194 b194 =
        some (195, b195SArgs r1 shaR eHatR16 zetaPtr x29 ab21072 rVal s1 s2,
          [{ sb0 with cache16 := b195ScrCache s1 }]) :=
  ⟨_, _, rfl, rfl⟩

/-- Stage 2B chunk 2 (`b195..b197` → `b198`): reads 10 `s1` slots via `b195LowChunk` and writes
    12 `s2` scratch slots in `[1776..2032)`. -/
private theorem step_b195_b197_exact (ab0 ePtr r1 shaR eHatR16 zetaPtr x29 ab21072 rVal : BitVec 64)
    (orig eChunk : Nat → BitVec 128) (s1 : Vec32) :
    let s2 := hwFwdStage2 s1
    let s3 := hwFwdStage3 s2
    let sb0 : SymBuf := { base := ab0, len := 2384, dq := .full, chunk16 := some (b195LowChunk orig s1) }
    let sb1 : SymBuf := sbPoly512 ePtr eChunk
    runBrChain mlkemV5KyberKg_l1 (fun _ => none) p1AllocaMap 3 195
      (b195SArgs r1 shaR eHatR16 zetaPtr x29 ab21072 rVal s1 s2) [sb0, sb1] =
      some (198, b198SArgs r1 shaR eHatR16 zetaPtr x29 ab21072 rVal s2 s3,
        [{ sb0 with cache16 := b198ScrCache12 s2 }, sb1]) := rfl

/-- Stage 2B chunk 3 (`b198..b200` → `b201`): splits `b198` at op 33 (`(ab0 + 2384) + (rVal <<< 9)`
    rebound to `.ptr 1 0 = ePtr`), then runs `b198[34..]`, `b199`, `b200`. -/
private theorem step_b198_to_b200_exact (ab0 ePtr r1 shaR eHatR16 zetaPtr x29 ab21072 rVal : BitVec 64)
    (lowChunk eChunk : Nat → BitVec 128) (s2 : Vec32) :
    let s3 := hwFwdStage3 s2
    let s4 := hwFwdStage4 s3
    let sb0 : SymBuf := { base := ab0, len := 2384, dq := .full, cache16 := b198ScrCache12 s2, chunk16 := some lowChunk }
    let sb1 : SymBuf := sbPoly512 ePtr eChunk
    ∃ senv198a sbufs198a senv198b sbufs198b,
      stepMlKemOpsFast (fun _ => none) p1AllocaMap (blk198.ops.take 33)
        (b198SArgs r1 shaR eHatR16 zetaPtr x29 ab21072 rVal s2 s3).reverse [sb0, sb1] =
        some (senv198a, sbufs198a) ∧
      symEnvGet senv198a 3 = .ptr 0 2384 ∧
      symEnvGet senv198a 0 = .val (.int .w64 (rVal <<< 9#64)) ∧
      stepMlKemOpsFast (fun _ => none) p1AllocaMap (blk198.ops.drop 34)
        (.ptr 1 0 :: senv198a) sbufs198a =
        some (senv198b, sbufs198b) ∧
      runBrChain mlkemV5KyberKg_l1 (fun _ => none) p1AllocaMap 2 199
        (blk198BrArgs.map (symEnvGet senv198b)) sbufs198b =
        some (201, b201SArgs r1 shaR eHatR16 zetaPtr x29 ab21072 s2 s3 s4,
          [{ sb0 with cache16 := b201ScrCache s2 s3 }, { sb1 with cache16 := b201EhatCache s3 s4 }]) := by
  dsimp only [b201SArgs, b201ScrCache, b201EhatCache, hwFwdStage3, hwFwdStage4,
    Decaps768InvNttPure.hwMontMulTwisted8h]
  simp only [dup8x16_hwMontZeta_7, dup8x16_hwMontZeta_8, dup8x16_hwMontZeta_11,
    dup8x16_202_eq, dup8x16_182_eq]
  exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩

/-- Stage 2B chunk 4 (`b201..b202` → `b203`): reads `s2, s3` scratch + `s4In`, stores all 32
    `s4` vectors into `eHat[r]` (`buf 1`). -/
private theorem step_b201_b202_exact (ab0 ePtr r1 shaR eHatR16 zetaPtr x29 ab21072 : BitVec 64)
    (lowChunk eChunk : Nat → BitVec 128) (s2 s4In : Vec32) :
    let s3 := hwFwdStage3 s2
    let s4 := hwFwdStage4 s3
    let s5In := hwFwdStage5 s4In
    let sb0 : SymBuf := { base := ab0, len := 2384, dq := .full, cache16 := b201ScrCache s2 s3, chunk16 := some lowChunk }
    let sb1 : SymBuf := { sbPoly512 ePtr eChunk with cache16 := b201EhatCache s3 s4In }
    runBrChain mlkemV5KyberKg_l1 (fun _ => none) p1AllocaMap 2 201
      (b201SArgs r1 shaR eHatR16 zetaPtr x29 ab21072 s2 s3 s4In) [sb0, sb1] =
      some (203, b203SArgsMix r1 shaR eHatR16 zetaPtr x29 ab21072 s4In s4 s5In,
        [sb0, { sb1 with cache16 := b203EhatCacheMix s4In s4 }]) := by
  dsimp only [b203SArgsMix, b203EhatCacheMix, hwFwdStage3, hwFwdStage4, hwFwdStage5,
    Decaps768InvNttPure.hwMontMulTwisted8h]
  simp only [dup8x16_65331_eq]
  rfl

/-- Stage 2B chunk 5 (`b203..b205` → `b206`): completes Stage 5 (`hwFwdStage5 s4`), writes all 32
    `s5` vectors into `eHat[r]`, loads `0x670` (`fLow 103`), and enters `b206` at `c = 0`. -/
private theorem step_b203_b205_exact (ab0 ePtr r1 shaR eHatR16 zetaPtr x29 ab21072 : BitVec 64)
    (fLow : Nat → BitVec 128) (s4 : Vec32) :
    let s5 := hwFwdStage5 s4
    let sb0 : SymBuf := { base := ab0, len := 2384, dq := .full, chunk16 := some fLow }
    let sb1 : SymBuf := sbPoly512 ePtr (fun k => if h : k < 32 then s4.get ⟨k, h⟩ else 0#128)
    ∃ sargs206,
      runBrChain mlkemV5KyberKg_l1 (fun _ => none) p1AllocaMap 3 203
        (b203SArgsMix r1 shaR eHatR16 zetaPtr x29 ab21072 s4 s4 s5) [sb0, sb1] =
        some (206, sargs206, [sb0, { sb1 with cache16 := b206EhatCache s5 }]) ∧
      sargs206.map (SymVal.eval (bases2 ab0 ePtr)) =
        [ .int .w64 r1, .int .w64 shaR, .int .w64 eHatR16, .int .w64 zetaPtr,
          .int .w64 18426#64, .int .w64 37463#64, .int .w64 24313#64,
          .int .w64 732#64, .int .w64 608#64, .int .w64 x29,
          .int .w64 eHatR16,
          .int .w64 1017#64, .int .w64 55004#64, .int .w64 8800#64, .int .w64 ab21072,
          .v128 (dup8x16 3329#16), .v128 (fLow 103),
          .int .w64 411#64, .int .w64 8859#64, .int .w64 26675#64,
          .int .w64 63965#64, .int .w64 49373#64, .int .w64 62209#64,
          .int .w64 ePtr, .int .w64 20159#64, .int .w64 0#64,
          .int .w64 64434#64, .int .w64 63934#64, .int .w64 21438#64,
          .int .w64 39294#64, .int .w64 64855#64, .int .w64 63994#64 ] := by
  have h : ∃ sargs206,
      runBrChain mlkemV5KyberKg_l1 (fun _ => none) p1AllocaMap 3 203
        (b203SArgsMix r1 shaR eHatR16 zetaPtr x29 ab21072 s4 s4 (hwFwdStage5 s4))
        [{ base := ab0, len := 2384, dq := .full, chunk16 := some fLow },
         sbPoly512 ePtr (fun k => if h : k < 32 then s4.get ⟨k, h⟩ else 0#128)] =
        some (206, sargs206,
          [{ base := ab0, len := 2384, dq := .full, chunk16 := some fLow },
           { sbPoly512 ePtr (fun k => if h : k < 32 then s4.get ⟨k, h⟩ else 0#128) with
             cache16 := b206EhatCache (hwFwdStage5 s4) }]) ∧
      sargs206.map (SymVal.eval (bases2 ab0 ePtr)) =
        [ .int .w64 r1, .int .w64 shaR, .int .w64 eHatR16, .int .w64 zetaPtr,
          .int .w64 18426#64, .int .w64 37463#64, .int .w64 24313#64,
          .int .w64 732#64, .int .w64 608#64, .int .w64 x29,
          .int .w64 (0#64 ||| eHatR16),
          .int .w64 1017#64, .int .w64 55004#64, .int .w64 8800#64, .int .w64 ab21072,
          .v128 (dup8x16 3329#16), .v128 (fLow 103),
          .int .w64 411#64, .int .w64 8859#64, .int .w64 26675#64,
          .int .w64 63965#64, .int .w64 49373#64, .int .w64 62209#64,
          .int .w64 ePtr, .int .w64 20159#64, .int .w64 0#64,
          .int .w64 64434#64, .int .w64 63934#64, .int .w64 21438#64,
          .int .w64 39294#64, .int .w64 64855#64, .int .w64 63994#64 ] := by
    dsimp only [b206EhatCache, hwFwdStage5, Decaps768InvNttPure.hwMontMulTwisted8h]
    simp only [dup8x16_hwMontZeta_23]
    exact ⟨_, rfl, rfl⟩
  rwa [BitVec.zero_or] at h

/-- Pure Tier-1 `BufReaches` for `b193..b194` → `b195` on the full `25,440`-byte frame. -/
private theorem kyberKgV5_b193_to_b195_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {ab0 r1 shaR eHatR16 zetaPtr x29 ab21072 rVal : BitVec 64}
    {inVecs : Fin 32 → BitVec 128} {stack0 : List (BitVec 8)}
    (hAb0 : ab 0 = ab0)
    (hLen0 : stack0.length = 25440)
    (hIn : ∀ k : Fin 32,
      (stack0.drop (21072 + 16 * k.val)).take 16 = Val.encodeLE .w128 (.v128 (inVecs k)))
    (hNext : ∀ stack1 : List (BitVec 8),
      stack1.length = 25440 →
      (∀ idx, idx < 25440 → (idx < 1792 ∨ 2032 ≤ idx) → stack1[idx]? = stack0[idx]?) →
      (∀ p ∈ b195ScrCache (hwFwdStage1 (Vec32.ofFn inVecs)),
        (stack1.drop p.1).take 16 = Val.encodeLE .w128 (.v128 p.2)) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 .empty) symAddr ab tls Stop
        195 ((b195SArgs r1 shaR eHatR16 zetaPtr x29 ab21072 rVal
          (hwFwdStage1 (Vec32.ofFn inVecs))
          (hwFwdStage2 (hwFwdStage1 (Vec32.ofFn inVecs)))).map
            (SymVal.eval (fun _ => ab0))) rs
        [.init ab0 .full stack1] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 .empty) symAddr ab tls Stop
      193 ((b193SArgs r1 shaR eHatR16 zetaPtr x29 ab21072 rVal).map
        (SymVal.eval (fun _ => ab0))) rs
      [.init ab0 .full stack0] arm64BufRawSem := by
  let f : Nat → BitVec 128 := fun k => word128OfBytesLE stack0 (16 * k)
  let s0 := Vec32.ofFn inVecs
  let s1 := hwFwdStage1 s0
  let sb0 : SymBuf := { base := ab0, len := 25440, dq := .full, chunk16 := some f }
  have hS0Eq : vec32From1317 f = s0 := by
    have hAt : ∀ k : Fin 32, f (1317 + k.val) = inVecs k := fun k => by
      dsimp only [f]
      have hSl := hIn k
      rw [show 16 * (1317 + k.val) = 21072 + 16 * k.val by omega]
      have hW := word128OfBytesLE_eq_of_slice_eq (xs := stack0) (ys := leBytes128 (inVecs k))
        (a := 21072 + 16 * k.val) (b := 0)
        (by rw [List.drop_zero, List.take_of_length_le (Nat.le_of_eq (AtomSep.Pure.leBytes128_length _))]; exact hSl)
      rw [hW, AtomSep.Pure.word128OfBytesLE_leBytes128]
    exact congrArg Vec32.ofFn (funext hAt)
  have hMatch0 : SymBufsMatch [sb0] [.init ab0 .full stack0] :=
    symBufsMatch_cons (symBuf_chunk16_matches_init ab0 .full 1590 stack0 hLen0 (by decide))
      symBufsMatch_nil
  have hBases0 : ∀ (i : Nat) (sb : SymBuf), ([sb0])[i]? = some sb → sb.base = ab0 := by
    intro i sb hi; cases i with | zero => cases hi; rfl | succ _ => cases hi
  have hAlloca : ∀ slot sv, p1AllocaMap slot = some sv → sv.eval (fun _ => ab0) = .int .w64 (ab slot) := by
    intro slot sv h; cases slot with | zero => cases h; simp [SymVal.eval, hAb0] | succ _ => cases h
  rcases step_b193_b194_exact ab0 r1 shaR eHatR16 zetaPtr x29 ab21072 rVal f with ⟨a194, b194, hRun1, hRun2⟩
  rw [hS0Eq] at hRun2
  refine bufReaches_runBrChain (bases := fun _ => ab0) (symMap := fun _ => none)
    (allocaMap := p1AllocaMap) 1 hBases0 (fun _ _ h => nomatch h) hAlloca hRun1 hMatch0 ?_
  intro m194 hM194
  have hBases194 := runBrChain_preserves_bases hRun1 hBases0
  refine bufReaches_runBrChain (bases := fun _ => ab0) (symMap := fun _ => none)
    (allocaMap := p1AllocaMap) 1 hBases194 (fun _ _ h => nomatch h) hAlloca hRun2 hM194 ?_
  intro m1 hM1
  rcases symBufsMatch_cons_elim hM1 with ⟨c0, rest, hm1, hMc0, hMr⟩
  have hrest : rest = [] := MlKemV5BufSim.symBufsMatch_nil_elim hMr
  rcases hMc0 with ⟨stack1, hc0, hLen1, _, _, hC16, _, hChk⟩
  subst hrest; subst hc0; subst hm1
  have hPres : ∀ idx, idx < 25440 → (idx < 1792 ∨ 2032 ≤ idx) → stack1[idx]? = stack0[idx]? := by
    intro idx hLt hOut
    have hMiss : lookupNat (b195ScrCache s1) (16 * (idx / 16)) = none := by
      refine lookupNat_eq_none_of_forall_ne _ _ fun p hp hEq => ?_
      have ⟨hLo, hHi⟩ := b195ScrCache_keys_written s1 p hp
      omega
    have hCh1 := hChk f (idx / 16) rfl hMiss (by dsimp only [sb0]; omega)
    have hCh0 := (word128OfBytesLE_encodeLE_seg (bs := stack0) (off := 16 * (idx / 16)) (by omega)).symm
    exact getElem?_eq_of_chunk16 (hCh1.trans hCh0.symm)
  have hScr : ∀ p ∈ b195ScrCache s1, (stack1.drop p.1).take 16 = Val.encodeLE .w128 (.v128 p.2) := by
    intro p hp
    simp only [b195ScrCache, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (hC16 _ _ rfl).2.2
  exact hNext stack1 hLen1 hPres hScr

/-- Pure Tier-1 `BufReaches` for `b195..b205` → `b206` on `[buf 0 = [0..2384), buf 1 = eHat[r]]`. -/
private theorem kyberKgV5_b195_to_b206_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {ab0 r1 shaR zetaPtr x29 ab21072 : BitVec 64} (r : Fin 4)
    {inVecs : Fin 32 → BitVec 128} {lowBs eBs : List (BitVec 8)}
    (hAb0 : ab 0 = ab0)
    (hLowLen : lowBs.length = 2384)
    (hC3d0 : (lowBs.drop 1648).take 16 = leBytes128 0x03020302030203020100010001000100#128)
    (hScr : ∀ p ∈ b195ScrCache (hwFwdStage1 (Vec32.ofFn inVecs)),
      (lowBs.drop p.1).take 16 = Val.encodeLE .w128 (.v128 p.2))
    (hELen : eBs.length = 512)
    (hNext : ∀ (lowBs' eBs' : List (BitVec 8)),
      lowBs'.length = 2384 →
      (∀ idx, idx < 2384 → (idx < 1776 ∨ 2032 ≤ idx) → lowBs'[idx]? = lowBs[idx]?) →
      eBs'.length = 512 →
      (∀ k : Fin 32,
        (eBs'.drop (16 * k.val)).take 16 =
          Val.encodeLE .w128 (.v128 (hwFwdStages1To5Vecs inVecs k))) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 .empty) symAddr ab tls Stop
        206 ((b206SArgs r1 shaR (ab0 + BitVec.ofNat 64 (2400 + 512 * r.val))
          x29 ab21072 (ab0 + BitVec.ofNat 64 (2384 + 512 * r.val)) 0).map
            (SymVal.eval (bases2 (ab0 + BitVec.ofNat 64 (2384 + 512 * r.val)) zetaPtr))) rs
        [.init ab0 .full lowBs',
         .init (ab0 + BitVec.ofNat 64 (2384 + 512 * r.val)) .full eBs'] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 .empty) symAddr ab tls Stop
      195 ((b195SArgs r1 shaR (ab0 + BitVec.ofNat 64 (2400 + 512 * r.val))
        zetaPtr x29 ab21072 (BitVec.ofNat 64 r.val)
        (hwFwdStage1 (Vec32.ofFn inVecs))
        (hwFwdStage2 (hwFwdStage1 (Vec32.ofFn inVecs)))).map
          (SymVal.eval (bases2 ab0 (ab0 + BitVec.ofNat 64 (2384 + 512 * r.val))))) rs
      [.init ab0 .full lowBs,
       .init (ab0 + BitVec.ofNat 64 (2384 + 512 * r.val)) .full eBs] arm64BufRawSem := by
  let ePtr := ab0 + BitVec.ofNat 64 (2384 + 512 * r.val)
  let eHatR16 := ab0 + BitVec.ofNat 64 (2400 + 512 * r.val)
  let rVal := BitVec.ofNat 64 r.val
  let bases := bases2 ab0 ePtr
  let s0 := Vec32.ofFn inVecs
  let s1 := hwFwdStage1 s0
  let s2 := hwFwdStage2 s1
  let s3 := hwFwdStage3 s2
  let s4 := hwFwdStage4 s3
  let s5 := hwFwdStage5 s4
  let orig : Nat → BitVec 128 := fun k => word128OfBytesLE lowBs (16 * k)
  let eChunk : Nat → BitVec 128 := fun k => word128OfBytesLE eBs (16 * k)
  let sbLow : SymBuf := { base := ab0, len := 2384, dq := .full, chunk16 := some (b195LowChunk orig s1) }
  let sbE : SymBuf := sbPoly512 ePtr eChunk
  have hAlloca : ∀ slot sv, p1AllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h; cases slot with | zero => cases h; simp [bases, bases2, SymVal.eval, hAb0] | succ _ => cases h
  have hBases2 : ∀ (c0 c1 : List (Nat × BitVec 128)) (f0 f1 : Nat → BitVec 128),
      ∀ i sb, ([{ base := ab0, len := 2384, dq := .full, cache16 := c0, chunk16 := some f0 },
                { base := ePtr, len := 512, dq := .full, cache16 := c1, chunk16 := some f1 }] : List SymBuf)[i]? = some sb →
        sb.base = bases i := by
    intro _ _ _ _ i sb hi
    match i with
    | 0 => cases hi; rfl
    | 1 => cases hi; rfl
    | _ + 2 => cases hi
  have hMatchLow0 : sbLow.Matches (.init ab0 .full lowBs) := by
    refine ⟨lowBs, rfl, hLowLen, (by dsimp only [sbLow]; decide),
      (fun _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h), ?_⟩
    intro g k hg _ hLt
    cases hg
    have hSlot : ∀ off v, (off, v) ∈ b195ScrCache s1 → 16 * k = off →
        (lowBs.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 v) := fun off v hMem hOff => by
      rw [hOff]; exact hScr (off, v) hMem
    by_cases h103 : k = 103
    · subst h103; simpa [b195LowChunk, Val.encodeLE] using hC3d0
    · by_cases h112 : k = 112
      · subst h112; exact hSlot 1792 s1.v7 (by simp [b195ScrCache]) rfl
      · by_cases h114 : k = 114
        · subst h114; exact hSlot 1824 s1.v19 (by simp [b195ScrCache]) rfl
        · by_cases h116 : k = 116
          · subst h116; exact hSlot 1856 s1.v20 (by simp [b195ScrCache]) rfl
          · by_cases h118 : k = 118
            · subst h118; exact hSlot 1888 s1.v22 (by simp [b195ScrCache]) rfl
            · by_cases h119 : k = 119
              · subst h119; exact hSlot 1904 s1.v21 (by simp [b195ScrCache]) rfl
              · by_cases h120 : k = 120
                · subst h120; exact hSlot 1920 s1.v23 (by simp [b195ScrCache]) rfl
                · by_cases h122 : k = 122
                  · subst h122; exact hSlot 1952 s1.v18 (by simp [b195ScrCache]) rfl
                  · by_cases h124 : k = 124
                    · subst h124; exact hSlot 1984 s1.v17 (by simp [b195ScrCache]) rfl
                    · by_cases h125 : k = 125
                      · subst h125; exact hSlot 2000 s1.v6 (by simp [b195ScrCache]) rfl
                      · by_cases h126 : k = 126
                        · subst h126; exact hSlot 2016 s1.v16 (by simp [b195ScrCache]) rfl
                        · have hEq : b195LowChunk orig s1 k = orig k := by
                            simp only [b195LowChunk, h103, h112, h114, h116, h118, h119,
                              h120, h122, h124, h125, h126, ↓reduceIte]
                          rw [hEq]
                          exact (word128OfBytesLE_encodeLE_seg (by dsimp only [sbLow] at hLt; omega)).symm
  have hMatch0 : SymBufsMatch [sbLow, sbE] [.init ab0 .full lowBs, .init ePtr .full eBs] :=
    symBufsMatch_cons hMatchLow0
      (symBufsMatch_cons (symBuf_chunk16_matches_init ePtr .full 32 eBs hELen (by decide))
        symBufsMatch_nil)
  -- Chunk 2: b195..b197 -> b198
  refine bufReaches_runBrChain (bases := bases) (symMap := fun _ => none)
    (allocaMap := p1AllocaMap) 3 (hBases2 [] [] _ _) (fun _ _ h => nomatch h) hAlloca
    (step_b195_b197_exact ab0 ePtr r1 shaR eHatR16 zetaPtr x29 ab21072 rVal orig eChunk s1) hMatch0 ?_
  intro m198 hM198
  -- Chunk 3: b198 (split at op 33) + b199..b200 -> b201
  rcases step_b198_to_b200_exact ab0 ePtr r1 shaR eHatR16 zetaPtr x29 ab21072 rVal
      (b195LowChunk orig s1) eChunk s2 with
    ⟨senv198a, sbufs198a, senv198b, sbufs198b, hPre198, hGet3, hGet0, hPost198, hChain199⟩
  have hOps198 : (promoteBlock .empty 198 blk198).ops =
      (blk198.ops.take 33).map .orig ++
        (.orig (.pure (.bin .add .w64) [3, 0]) :: ((blk198.ops.drop 34).map .orig ++ [])) := rfl
  refine BufReaches.step_blk_eq blk198_eq hOps198 ?_
  rw [← List.map_reverse]
  refine MlKemV5BufSim.bufFuncMReaches_of_stepMlKemOpsFast (symMap := fun _ => none)
    (hBases2 (b198ScrCache12 s2) [] _ _)
    (fun _ _ h => nomatch h) hAlloca hPre198 hM198 ?_
  intro m198a hM198a
  dsimp only [evalPromotedOps]
  have hEptrEq : (ab0 + 2384#64) + (rVal <<< 9#64) = ePtr := by
    have hShl : rVal <<< 9#64 = BitVec.ofNat 64 (512 * r.val) := by
      dsimp only [rVal]; fin_cases r <;> decide
    rw [hShl, BitVec.add_assoc]
    dsimp only [ePtr]
    rw [show (2384#64 : BitVec 64) = BitVec.ofNat 64 2384 from rfl, ← BitVec.ofNat_add]
  have hAdd198 :
      evalCorePureOp symAddr ab tls (.bin .add .w64)
        (envGetList (senv198a.map (SymVal.eval bases)) [3, 0]) =
        (SymVal.ptr 1 0).eval bases := by
    rw [MlKemV5BufSim.envGetList_map_symVal]
    simp only [List.map, hGet3, hGet0, SymVal.eval, bases, bases2, evalCorePureOp, evalBinOp]
    exact congrArg (Val.int .w64) hEptrEq
  rw [hAdd198]
  change BufFuncMReaches m198a
    (evalPromotedOps symAddr ab tls ((blk198.ops.drop 34).map .orig ++ [])
      ((.ptr 1 0 :: senv198a).map (SymVal.eval bases)) rs _) _ _
  have hBases198a := MlKemV5BufSim.stepMlKemOpsFast_preserves_bases hPre198 (hBases2 (b198ScrCache12 s2) [] _ _)
  refine MlKemV5BufSim.bufFuncMReaches_of_stepMlKemOpsFast (symMap := fun _ => none) hBases198a
    (fun _ _ h => nomatch h) hAlloca hPost198 hM198a ?_
  intro m198b hM198b
  dsimp only [evalPromotedOps]
  rw [blk198_term]
  dsimp only [evalPromotedTerm]
  refine BufFuncMReaches.ret ?_
  rw [MlKemV5BufSim.envGetList_map_symVal]
  have hBases198b := MlKemV5BufSim.stepMlKemOpsFast_preserves_bases hPost198 hBases198a
  refine bufReaches_runBrChain (bases := bases) (symMap := fun _ => none)
    (allocaMap := p1AllocaMap) 2 hBases198b (fun _ _ h => nomatch h) hAlloca hChain199 hM198b ?_
  intro m201 hM201
  -- Chunk 4: b201..b202 -> b203
  refine bufReaches_runBrChain (bases := bases) (symMap := fun _ => none)
    (allocaMap := p1AllocaMap) 2 (hBases2 (b201ScrCache s2 s3) (b201EhatCache s3 s4) _ _)
    (fun _ _ h => nomatch h) hAlloca
    (step_b201_b202_exact ab0 ePtr r1 shaR eHatR16 zetaPtr x29 ab21072
      (b195LowChunk orig s1) eChunk s2 s4) hM201 ?_
  intro m203 hM203
  -- Re-chunk both buffers to empty cache16 at b203 entry
  rcases symBufsMatch_cons_elim hM203 with ⟨cLow203, rest203, hm203, hMcLow203, hMr203⟩
  rcases symBufsMatch_cons_elim hMr203 with ⟨cE203, rest203', hrest203, hMcE203, hMr203'⟩
  have hrest203' : rest203' = [] := MlKemV5BufSim.symBufsMatch_nil_elim hMr203'
  subst hrest203'; subst hrest203; subst hm203
  let fLowMid : Nat → BitVec 128 := fun k =>
    match lookupNat (b201ScrCache s2 s3) (16 * k) with
    | some v => v
    | none => b195LowChunk orig s1 k
  have hMcLow203' : ({ base := ab0, len := 2384, dq := .full, chunk16 := some fLowMid } : SymBuf).Matches cLow203 :=
    symBuf_rechunk16 rfl hMcLow203 (fun _ _ => rfl)
  let fS4 : Nat → BitVec 128 := fun k => if h : k < 32 then s4.get ⟨k, h⟩ else 0#128
  have hMcE203' : (sbPoly512 ePtr fS4).Matches cE203 :=
    symBuf_rechunk16 rfl hMcE203 fun k hk => by
      have hk32 : k < 32 := by dsimp only [sbE, sbPoly512] at hk; omega
      have hLk := b203EhatCacheMix_diag_lookup s4 ⟨k, hk32⟩
      dsimp only [fS4]
      simp only [hk32, ↓reduceDIte]
      change s4.get ⟨k, hk32⟩ =
        match lookupNat (b203EhatCacheMix s4 s4) (16 * (⟨k, hk32⟩ : Fin 32).val) with
        | some v => v
        | none => eChunk k
      rw [hLk]
  have hM203' : SymBufsMatch
      [{ base := ab0, len := 2384, dq := .full, chunk16 := some fLowMid }, sbPoly512 ePtr fS4]
      [cLow203, cE203] :=
    symBufsMatch_cons hMcLow203' (symBufsMatch_cons hMcE203' symBufsMatch_nil)
  -- Chunk 5: b203..b205 -> b206
  rcases step_b203_b205_exact ab0 ePtr r1 shaR eHatR16 zetaPtr x29 ab21072 fLowMid s4 with
    ⟨sargs206, hChain203, hArgs206⟩
  refine bufReaches_runBrChain (bases := bases) (symMap := fun _ => none)
    (allocaMap := p1AllocaMap) 3 (hBases2 [] [] _ _) (fun _ _ h => nomatch h) hAlloca
    hChain203 hM203' ?_
  intro m206 hM206
  rcases symBufsMatch_cons_elim hM206 with ⟨cLow206, rest206, hm206, hMcLow206, hMr206⟩
  rcases symBufsMatch_cons_elim hMr206 with ⟨cE206, rest206', hrest206, hMcE206, hMr206'⟩
  have hrest206' : rest206' = [] := MlKemV5BufSim.symBufsMatch_nil_elim hMr206'
  subst hrest206'; subst hrest206; subst hm206
  rcases hMcLow206 with ⟨lowBs', hcLow206, hLowLen', _, _, _, _, hLowChk'⟩
  rcases hMcE206 with ⟨eBs', hcE206, hELen', _, _, hEC16', _, _⟩
  subst hcLow206; subst hcE206
  have hLowPres : ∀ idx, idx < 2384 → (idx < 1776 ∨ 2032 ≤ idx) → lowBs'[idx]? = lowBs[idx]? := by
    intro idx hLt hOut
    have hMiss : lookupNat (b201ScrCache s2 s3) (16 * (idx / 16)) = none := by
      refine lookupNat_eq_none_of_forall_ne _ _ fun p hp hEq => ?_
      have ⟨hLo, hHi⟩ := b201ScrCache_keys_written s2 s3 p hp
      omega
    have hCh' := hLowChk' fLowMid (idx / 16) rfl rfl (by dsimp only; omega)
    have hFmid : fLowMid (idx / 16) = b195LowChunk orig s1 (idx / 16) := by
      simp only [fLowMid, hMiss]
    rw [hFmid] at hCh'
    have hCh0 := hMatchLow0.get_chunk16 (k := idx / 16) rfl rfl (by dsimp only [sbLow]; omega)
    exact getElem?_eq_of_chunk16 (hCh'.trans hCh0.symm)
  have hEOut : ∀ k : Fin 32,
      (eBs'.drop (16 * k.val)).take 16 = Val.encodeLE .w128 (.v128 (hwFwdStages1To5Vecs inVecs k)) := by
    intro k
    have hLk := b206EhatCache_lookup s5 k
    exact (hEC16' (16 * k.val) (s5.get k) hLk).2.2
  have hF103 : fLowMid 103 = 0x03020302030203020100010001000100#128 := rfl
  have hE16 : ePtr + 16#64 = eHatR16 := by
    dsimp only [ePtr, eHatR16]
    rw [BitVec.add_assoc, show (BitVec.ofNat 64 (2384 + 512 * r.val) + 16#64) =
      BitVec.ofNat 64 (2400 + 512 * r.val) by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)]
  have hArgsMatch : sargs206.map (SymVal.eval bases) =
      (b206SArgs r1 shaR eHatR16 x29 ab21072 ePtr 0).map (SymVal.eval (bases2 ePtr zetaPtr)) := by
    rw [hArgs206, hF103]
    simp only [b206SArgs, List.map, SymVal.eval, bases2, Nat.mul_zero, Nat.add_zero, hE16]
  rw [hArgsMatch]
  exact hNext lowBs' eBs' hLowLen' hLowPres hELen' hEOut

/-! ## 8. Outer 4-Iteration Loop & Top-Level `kyberKgV5_noiseE_ok` -/

private theorem wp_of_bufReaches_kyberKg
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {b : BlockId} {vs : List Val} {rs : RegEnv} {m : BufMem} {F : SepProp}
    {Stop : StepOutcome → BufMem → Prop}
    (hReach : BufReaches (promoteFn mlkemV5KyberKg_l1 .empty) envCtx.symAddr ab cfg.tlsBase
      Stop b vs rs m arm64BufRawSem)
    (hJump : ∀ nb nvs nrs m', Stop (.jump nb nvs nrs) m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
          post tailPost nb nvs nrs)
    (hNoRet : ∀ vals nrs m', Stop (.ret vals nrs) m' → False) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
        post tailPost b vs rs :=
  arm64WpPromotedBlock_of_bufReaches checkMem2Reg_kyberKg_noiseE
    (bufReaches_keptAllocaPlan hReach) hJump
    (fun vals nrs m' h => False.elim (hNoRet vals nrs m' h))

private theorem updateBytes_drop_take_idem {bs : List (BitVec 8)} {off len : Nat}
    (hHi : off + len ≤ bs.length) :
    updateBytes bs off ((bs.drop off).take len) = bs := by
  have hLen : ((bs.drop off).take len).length = len := by simp; omega
  apply List.ext_getElem?; intro idx
  by_cases hIn : off ≤ idx ∧ idx < off + len
  · rw [updateBytes_getElem?_inside (by omega) hIn.1 (by omega),
        List.getElem?_take_of_lt (by omega), List.getElem?_drop]
    congr 1; omega
  · rw [updateBytes_getElem?_outside (by omega) (by omega)]

private def cbd2Join (stack low' out' spill' : List (BitVec 8)) : List (BitVec 8) :=
  low' ++ (stack.drop 2384).take 18688 ++ out' ++ (stack.drop 21584).take 3848 ++ spill'

private theorem cbd2Join_length {stack low' out' spill' : List (BitVec 8)}
    (hS : stack.length = 25440) (hL : low'.length = 2384)
    (hO : out'.length = 512) (hSp : spill'.length = 8) :
    (cbd2Join stack low' out' spill').length = 25440 := by
  simp [cbd2Join, hS, hL, hO, hSp]

private theorem cbd2Join_getElem?_low {stack low' out' spill' : List (BitVec 8)}
    (hL : low'.length = 2384) {idx : Nat} (hLt : idx < 2384) :
    (cbd2Join stack low' out' spill')[idx]? = low'[idx]? := by
  unfold cbd2Join
  simp only [List.append_assoc]
  rw [List.getElem?_append_left (by omega)]

private theorem cbd2Join_getElem?_gap1 {stack low' out' spill' : List (BitVec 8)}
    (hS : stack.length = 25440) (hL : low'.length = 2384)
    {idx : Nat} (hLo : 2384 ≤ idx) (hHi : idx < 21072) :
    (cbd2Join stack low' out' spill')[idx]? = stack[idx]? := by
  unfold cbd2Join
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by omega),
      List.getElem?_append_left (by simp [hS]; omega),
      List.getElem?_take_of_lt (by omega), List.getElem?_drop]
  congr 1; omega

private theorem cbd2Join_getElem?_out {stack low' out' spill' : List (BitVec 8)}
    (hS : stack.length = 25440) (hL : low'.length = 2384) (hO : out'.length = 512)
    {idx : Nat} (hLo : 21072 ≤ idx) (hHi : idx < 21584) :
    (cbd2Join stack low' out' spill')[idx]? = out'[idx - 21072]? := by
  unfold cbd2Join
  simp only [List.append_assoc]
  have hG1 : ((stack.drop 2384).take 18688).length = 18688 := by simp [hS]
  rw [List.getElem?_append_right (by omega), hL,
      List.getElem?_append_right (by omega), hG1,
      List.getElem?_append_left (by omega)]
  exact congrArg (fun k => out'[k]?) (by omega)

private theorem cbd2Join_getElem?_mid {stack low' out' spill' : List (BitVec 8)}
    (hS : stack.length = 25440) (hL : low'.length = 2384) (hO : out'.length = 512)
    {idx : Nat} (hLo : 21584 ≤ idx) (hHi : idx < 25432) :
    (cbd2Join stack low' out' spill')[idx]? = stack[idx]? := by
  unfold cbd2Join
  simp only [List.append_assoc]
  have hG1 : ((stack.drop 2384).take 18688).length = 18688 := by simp [hS]
  have hM : ((stack.drop 21584).take 3848).length = 3848 := by simp [hS]
  rw [List.getElem?_append_right (by omega), hL,
      List.getElem?_append_right (by omega), hG1,
      List.getElem?_append_right (by omega), hO,
      List.getElem?_append_left (by omega),
      List.getElem?_take_of_lt (by omega), List.getElem?_drop]
  exact congrArg (fun k => stack[k]?) (by omega)

private theorem ptsTo_split4_cbd2 {ab0 : BitVec 64} {stack : List (BitVec 8)} (r : Fin 4)
    (hLen : stack.length = 25440) :
    let mid := (stack.drop 21584).take 3848
    let relOff := 1920 + 128 * r.val
    ptsTo ab0 .full stack ⊢
      (ptsTo ab0 .full (stack.take 2384) ∗
       ptsTo (ab0 + 21072#64) .full ((stack.drop 21072).take 512) ∗
       ptsTo (ab0 + BitVec.ofNat 64 (23504 + 128 * r.val)) .full ((stack.drop (23504 + 128 * r.val)).take 128) ∗
       ptsTo (ab0 + 25432#64) .full (stack.drop 25432) ∗
       ptsTo (ab0 + 2384#64) .full ((stack.drop 2384).take 18688) ∗
       ptsTo (ab0 + 21584#64) .full (mid.take relOff) ∗
       ptsTo (ab0 + 21584#64 + BitVec.ofNat 64 (relOff + 128)) .full (mid.drop (relOff + 128))) := by
  intro mid relOff
  have hS1 := ptsTo_split_at (base := ab0) (dq := .full) (bs := stack) (n := 2384)
    (by rw [hLen]; decide) (by omega)
  have hL1 : (stack.drop 2384).length = 23056 := by simp [hLen]
  have hS2 := ptsTo_split_at (base := ab0 + 2384#64) (dq := .full) (bs := stack.drop 2384) (n := 18688)
    (by rw [hL1]; decide) (by omega)
  have hD2 : (stack.drop 2384).drop 18688 = stack.drop 21072 := by rw [List.drop_drop]
  have hA2 : (ab0 + 2384#64) + 18688#64 = ab0 + 21072#64 := by rw [BitVec.add_assoc]; rfl
  have hL2 : (stack.drop 21072).length = 4368 := by simp [hLen]
  have hS3 := ptsTo_split_at (base := ab0 + 21072#64) (dq := .full) (bs := stack.drop 21072) (n := 512)
    (by rw [hL2]; decide) (by omega)
  have hD3 : (stack.drop 21072).drop 512 = stack.drop 21584 := by rw [List.drop_drop]
  have hA3 : (ab0 + 21072#64) + 512#64 = ab0 + 21584#64 := by rw [BitVec.add_assoc]; rfl
  have hL3 : (stack.drop 21584).length = 3856 := by simp [hLen]
  have hS4 := ptsTo_split_at (base := ab0 + 21584#64) (dq := .full) (bs := stack.drop 21584) (n := 3848)
    (by rw [hL3]; decide) (by omega)
  have hD4 : (stack.drop 21584).drop 3848 = stack.drop 25432 := by rw [List.drop_drop]
  have hA4 : (ab0 + 21584#64) + 3848#64 = ab0 + 25432#64 := by rw [BitVec.add_assoc]; rfl
  have hLMid : mid.length = 3848 := by simp [mid, hLen]
  have hRelHi : relOff + 128 ≤ mid.length := by have := r.isLt; omega
  have hS5 := ptsTo_split_sub (base := ab0 + 21584#64) (bs := mid) (off := relOff) (len := 128)
    (by rw [hLMid]; decide) hRelHi
  have hShaSlice : (mid.drop relOff).take 128 = (stack.drop (23504 + 128 * r.val)).take 128 := by
    dsimp only [mid, relOff]
    rw [List.drop_take, List.take_take, List.drop_drop,
        Nat.min_eq_left (by have := r.isLt; omega)]
    exact congrArg (fun k => (stack.drop k).take 128) (by omega)
  have hShaAddr : (ab0 + 21584#64) + BitVec.ofNat 64 relOff =
      ab0 + BitVec.ofNat 64 (23504 + 128 * r.val) := by
    rw [BitVec.add_assoc]
    apply congrArg (ab0 + ·)
    rw [show (21584#64 : BitVec 64) = BitVec.ofNat 64 21584 from rfl, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by dsimp only [relOff]; omega)
  rw [hS1, hS2, hD2, hA2, hS3, hD3, hA3, hS4, hD4, hA4]
  change (ptsTo ab0 .full (stack.take 2384) ∗
    (ptsTo (ab0 + 2384#64) .full ((stack.drop 2384).take 18688) ∗
     (ptsTo (ab0 + 21072#64) .full ((stack.drop 21072).take 512) ∗
      (ptsTo (ab0 + 21584#64) .full mid ∗ ptsTo (ab0 + 25432#64) .full (stack.drop 25432))))) ⊢ _
  rw [hShaSlice, hShaAddr] at hS5
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hS5)))) ?_
  sep_perm

private theorem ptsTo_join4_cbd2 {ab0 : BitVec 64} {stack low' out' spill' : List (BitVec 8)}
    (r : Fin 4) (hLen : stack.length = 25440) (hL : low'.length = 2384)
    (hO : out'.length = 512) (hSp : spill'.length = 8) :
    let mid := (stack.drop 21584).take 3848
    let relOff := 1920 + 128 * r.val
    (ptsTo ab0 .full low' ∗
     ptsTo (ab0 + 21072#64) .full out' ∗
     ptsTo (ab0 + BitVec.ofNat 64 (23504 + 128 * r.val)) .full ((stack.drop (23504 + 128 * r.val)).take 128) ∗
     ptsTo (ab0 + 25432#64) .full spill' ∗
     ptsTo (ab0 + 2384#64) .full ((stack.drop 2384).take 18688) ∗
     ptsTo (ab0 + 21584#64) .full (mid.take relOff) ∗
     ptsTo (ab0 + 21584#64 + BitVec.ofNat 64 (relOff + 128)) .full (mid.drop (relOff + 128))) ⊢
      ptsTo ab0 .full (cbd2Join stack low' out' spill') := by
  intro mid relOff
  have hLMid : mid.length = 3848 := by simp [mid, hLen]
  have hRelHi : relOff + 128 ≤ mid.length := by have := r.isLt; omega
  have hShaSlice : (mid.drop relOff).take 128 = (stack.drop (23504 + 128 * r.val)).take 128 := by
    dsimp only [mid, relOff]
    rw [List.drop_take, List.take_take, List.drop_drop,
        Nat.min_eq_left (by have := r.isLt; omega)]
    exact congrArg (fun k => (stack.drop k).take 128) (by omega)
  have hShaAddr : (ab0 + 21584#64) + BitVec.ofNat 64 relOff =
      ab0 + BitVec.ofNat 64 (23504 + 128 * r.val) := by
    rw [BitVec.add_assoc]
    apply congrArg (ab0 + ·)
    rw [show (21584#64 : BitVec 64) = BitVec.ofNat 64 21584 from rfl, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by dsimp only [relOff]; omega)
  have hJMid :
      (ptsTo (ab0 + BitVec.ofNat 64 (23504 + 128 * r.val)) .full ((stack.drop (23504 + 128 * r.val)).take 128) ∗
       (ptsTo (ab0 + 21584#64) .full (mid.take relOff) ∗
        ptsTo (ab0 + 21584#64 + BitVec.ofNat 64 (relOff + 128)) .full (mid.drop (relOff + 128)))) ⊢
        ptsTo (ab0 + 21584#64) .full mid := by
    rw [← hShaSlice, ← hShaAddr]
    have hJ := ptsTo_join_sub (base := ab0 + 21584#64) (bs := mid) (patch := (mid.drop relOff).take 128)
      (off := relOff) (len := 128) (by rw [hLMid]; decide) hRelHi (by simp [hLMid]; have := r.isLt; omega)
    rwa [updateBytes_drop_take_idem hRelHi] at hJ
  have hTotLen := cbd2Join_length hLen hL hO hSp
  have hG1Len : ((stack.drop 2384).take 18688).length = 18688 := by simp [hLen]
  have hA2 : (ab0 + 2384#64) + 18688#64 = ab0 + 21072#64 := by rw [BitVec.add_assoc]; rfl
  have hA3 : (ab0 + 21072#64) + 512#64 = ab0 + 21584#64 := by rw [BitVec.add_assoc]; rfl
  have hA4 : (ab0 + 21584#64) + 3848#64 = ab0 + 25432#64 := by rw [BitVec.add_assoc]; rfl
  have hP4 := ptsTo_append (addr := ab0 + 21584#64) (dq := .full) (bs1 := mid) (bs2 := spill')
    (by simp [hLMid, hSp])
  rw [hLMid, show BitVec.ofNat 64 3848 = 3848#64 from rfl, hA4] at hP4
  have hP3 := ptsTo_append (addr := ab0 + 21072#64) (dq := .full) (bs1 := out') (bs2 := mid ++ spill')
    (by simp [hO, hLMid, hSp])
  rw [hO, show BitVec.ofNat 64 512 = 512#64 from rfl, hA3] at hP3
  have hP2 := ptsTo_append (addr := ab0 + 2384#64) (dq := .full)
    (bs1 := (stack.drop 2384).take 18688) (bs2 := out' ++ (mid ++ spill'))
    (by simp [hG1Len, hO, hLMid, hSp])
  rw [hG1Len, show BitVec.ofNat 64 18688 = 18688#64 from rfl, hA2] at hP2
  have hP1 := ptsTo_append (addr := ab0) (dq := .full)
    (bs1 := low') (bs2 := (stack.drop 2384).take 18688 ++ (out' ++ (mid ++ spill')))
    (by simp [hL, hG1Len, hO, hLMid, hSp])
  rw [hL, show BitVec.ofNat 64 2384 = 2384#64 from rfl] at hP1
  have hJoinEq : low' ++ ((stack.drop 2384).take 18688 ++ (out' ++ (mid ++ spill'))) =
      cbd2Join stack low' out' spill' := by
    simp [cbd2Join, mid, List.append_assoc]
  rw [hJoinEq] at hP1
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo ab0 .full low' ∗
     (ptsTo (ab0 + 2384#64) .full ((stack.drop 2384).take 18688) ∗
      (ptsTo (ab0 + 21072#64) .full out' ∗
       ((ptsTo (ab0 + BitVec.ofNat 64 (23504 + 128 * r.val)) .full ((stack.drop (23504 + 128 * r.val)).take 128) ∗
         (ptsTo (ab0 + 21584#64) .full (mid.take relOff) ∗
          ptsTo (ab0 + 21584#64 + BitVec.ofNat 64 (relOff + 128)) .full (mid.drop (relOff + 128)))) ∗
        ptsTo (ab0 + 25432#64) .full spill'))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hJMid)))) ?_
  rw [← hP4, ← hP3, ← hP2, ← hP1]
  exact Entails.refl _

private def nttJoin (stack : List (BitVec 8)) (r : Fin 4) (low' e' : List (BitVec 8)) : List (BitVec 8) :=
  low' ++ updateBytes (stack.drop 2384) (512 * r.val) e'

private theorem nttJoin_length {stack low' e' : List (BitVec 8)} {r : Fin 4}
    (hS : stack.length = 25440) (hL : low'.length = 2384) (hE : e'.length = 512) :
    (nttJoin stack r low' e').length = 25440 := by
  have hT : (stack.drop 2384).length = 23056 := by simp [hS]
  have hU : (updateBytes (stack.drop 2384) (512 * r.val) e').length = 23056 :=
    (updateBytes_length' (by have := r.isLt; omega)).trans hT
  simp [nttJoin, hL, hU]

private theorem ptsTo_split2_ntt {ab0 : BitVec 64} {stack : List (BitVec 8)} (r : Fin 4)
    (hLen : stack.length = 25440) :
    let tail := stack.drop 2384
    ptsTo ab0 .full stack ⊢
      (ptsTo ab0 .full (stack.take 2384) ∗
       ptsTo (ab0 + BitVec.ofNat 64 (2384 + 512 * r.val)) .full ((stack.drop (2384 + 512 * r.val)).take 512) ∗
       ptsTo (ab0 + 2384#64) .full (tail.take (512 * r.val)) ∗
       ptsTo (ab0 + 2384#64 + BitVec.ofNat 64 (512 * r.val + 512)) .full (tail.drop (512 * r.val + 512))) := by
  intro tail
  have hS1 := ptsTo_split_at (base := ab0) (dq := .full) (bs := stack) (n := 2384)
    (by rw [hLen]; decide) (by omega)
  have hLT : tail.length = 23056 := by simp [tail, hLen]
  have hS2 := ptsTo_split_sub (base := ab0 + 2384#64) (bs := tail) (off := 512 * r.val) (len := 512)
    (by rw [hLT]; decide) (by have := r.isLt; omega)
  have hESlice : (tail.drop (512 * r.val)).take 512 = (stack.drop (2384 + 512 * r.val)).take 512 := by
    dsimp only [tail]; rw [List.drop_drop]
  have hEAddr : (ab0 + 2384#64) + BitVec.ofNat 64 (512 * r.val) =
      ab0 + BitVec.ofNat 64 (2384 + 512 * r.val) := by
    rw [BitVec.add_assoc]
    apply congrArg (ab0 + ·)
    rw [show (2384#64 : BitVec 64) = BitVec.ofNat 64 2384 from rfl, ← BitVec.ofNat_add]
  rw [hESlice, hEAddr] at hS2
  rw [hS1, show BitVec.ofNat 64 2384 = 2384#64 from rfl]
  refine Entails.trans (sepConj_mono_right _ hS2) ?_
  sep_perm

private theorem ptsTo_join2_ntt {ab0 : BitVec 64} {stack low' e' : List (BitVec 8)} (r : Fin 4)
    (hLen : stack.length = 25440) (hL : low'.length = 2384) (hE : e'.length = 512) :
    let tail := stack.drop 2384
    (ptsTo ab0 .full low' ∗
     ptsTo (ab0 + BitVec.ofNat 64 (2384 + 512 * r.val)) .full e' ∗
     ptsTo (ab0 + 2384#64) .full (tail.take (512 * r.val)) ∗
     ptsTo (ab0 + 2384#64 + BitVec.ofNat 64 (512 * r.val + 512)) .full (tail.drop (512 * r.val + 512))) ⊢
      ptsTo ab0 .full (nttJoin stack r low' e') := by
  intro tail
  have hLT : tail.length = 23056 := by simp [tail, hLen]
  have hEAddr : (ab0 + 2384#64) + BitVec.ofNat 64 (512 * r.val) =
      ab0 + BitVec.ofNat 64 (2384 + 512 * r.val) := by
    rw [BitVec.add_assoc]
    apply congrArg (ab0 + ·)
    rw [show (2384#64 : BitVec 64) = BitVec.ofNat 64 2384 from rfl, ← BitVec.ofNat_add]
  have hJT :
      (ptsTo (ab0 + BitVec.ofNat 64 (2384 + 512 * r.val)) .full e' ∗
       (ptsTo (ab0 + 2384#64) .full (tail.take (512 * r.val)) ∗
        ptsTo (ab0 + 2384#64 + BitVec.ofNat 64 (512 * r.val + 512)) .full (tail.drop (512 * r.val + 512)))) ⊢
        ptsTo (ab0 + 2384#64) .full (updateBytes tail (512 * r.val) e') := by
    rw [← hEAddr]
    exact ptsTo_join_sub (base := ab0 + 2384#64) (bs := tail) (patch := e')
      (off := 512 * r.val) (len := 512) (by rw [hLT]; decide) (by have := r.isLt; omega) hE
  have hU : (updateBytes tail (512 * r.val) e').length = 23056 :=
    (updateBytes_length' (by have := r.isLt; omega)).trans hLT
  have hP := ptsTo_append (addr := ab0) (dq := .full)
    (bs1 := low') (bs2 := updateBytes tail (512 * r.val) e')
    (by simp [hL, hU])
  rw [hL, show BitVec.ofNat 64 2384 = 2384#64 from rfl] at hP
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo ab0 .full low' ∗
     (ptsTo (ab0 + BitVec.ofNat 64 (2384 + 512 * r.val)) .full e' ∗
      (ptsTo (ab0 + 2384#64) .full (tail.take (512 * r.val)) ∗
       ptsTo (ab0 + 2384#64 + BitVec.ofNat 64 (512 * r.val + 512)) .full (tail.drop (512 * r.val + 512)))))) ?_
  refine Entails.trans (sepConj_mono_right _ hJT) ?_
  rw [← hP]
  exact Entails.refl _

private theorem csts_preserved {s0 s1 : List (BitVec 8)}
    (hC0 : kyberKgCbd2CstSlotsInStack s0)
    (hPres : ∀ idx, idx < 25440 → ¬ kyberKgNoiseEWritten idx → s1[idx]? = s0[idx]?) :
    kyberKgCbd2CstSlotsInStack s1 := by
  intro p hp
  have hRange : p.1 + 16 ≤ 25440 ∧ (p.1 + 16 ≤ 0x0680 ∨ (0x07f0 ≤ p.1 ∧ p.1 + 16 ≤ 0x0950)) := by
    simp only [kyberKgCbd2CstTable, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      (dsimp only; decide)
  rw [drop_take_eq_of_getElem? (ys := s0) fun k hk => hPres (p.1 + k) (by omega) (by
    unfold kyberKgNoiseEWritten; omega)]
  exact hC0 p hp

/-- One full iteration `r : Fin 4` of the outer loop (`b186..b211` → `b186 (r+1)` or `b212 []`):
    samples `neonCbd2Poly16 (sha[r])`, runs Forward NTT + Barrett reduction into
    `eHat[r]` at `[2384 + 512 * r .. +512)`, and preserves every byte outside
    `[1664..2032) ∪ [21072..21584) ∪ [25432..25440) ∪ [2384 + 512 * r .. +512)`. -/
private theorem kyberKgV5_outer_iter_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetaPtr : BitVec 64} {dqZeta : Dfrac} {sigma stack0 : List (BitVec 8)}
    {regs : RegEnv} {F : SepProp} (r : Fin 4)
    (hLen0 : stack0.length = 25440)
    (hCsts0 : kyberKgCbd2CstSlotsInStack stack0)
    (hShaR : (stack0.drop (23504 + 128 * r.val)).take 128 =
      shake256List 128 (sigma ++ [BitVec.ofNat 8 (4 + r.val)]))
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 25440 →
      (∀ idx, idx < 25440 →
        (idx < 1664 ∨ 2032 ≤ idx) →
        (idx < 21072 ∨ 21584 ≤ idx) →
        (idx < 25432) →
        (idx < 2384 + 512 * r.val ∨ 2384 + 512 * r.val + 512 ≤ idx) →
        stack'[idx]? = stack0[idx]?) →
      (stack'.drop (2384 + 512 * r.val)).take 512 =
        poly32Bytes (PolyVec128 (kyberKgEHat16 sigma r)) →
      if r.val < 3 then
        (ptsTo (ab 0) .full stack' ∗ ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ F) ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
            post tailPost 186 (b186ArgsVal (ab 0) zetaPtr (r.val + 1)) regs
      else
        (ptsTo (ab 0) .full stack' ∗ ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ F) ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
            post tailPost 212 [] regs) :
    (ptsTo (ab 0) .full stack0 ∗ ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
        post tailPost 186 (b186ArgsVal (ab 0) zetaPtr r.val) regs := by
  let ab0 := ab 0
  let shaR := ab0 + BitVec.ofNat 64 (23504 + 128 * r.val)
  let ePtr := ab0 + BitVec.ofNat 64 (2384 + 512 * r.val)
  let eHatR16 := ab0 + BitVec.ofNat 64 (2400 + 512 * r.val)
  let rVal := BitVec.ofNat 64 r.val
  let r1 := BitVec.ofNat 64 r.val + 1#64
  let shaBs := shake256List 128 (sigma ++ [BitVec.ofNat 8 (4 + r.val)])
  have hShaLen : shaBs.length = 128 := shake256List_length 128 _
  have hX29 : ab0 + 25432#64 + 72#64 = ab0 + 25504#64 := by rw [BitVec.add_assoc]; rfl
  have hR1Eq : r1 = BitVec.ofNat 64 (r.val + 1) := by
    dsimp only [r1]
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  -- Step A: b186 (zero [21072..21584)) -> b187
  let f0 : Nat → BitVec 128 := fun k => word128OfBytesLE stack0 (16 * k)
  let sb186 : SymBuf := { base := ab0, len := 25440, dq := .full, chunk16 := some f0 }
  have hMatch186 : SymBufsMatch [sb186] [.init ab0 .full stack0] :=
    symBufsMatch_cons (symBuf_chunk16_matches_init ab0 .full 1590 stack0 hLen0 (by decide))
      symBufsMatch_nil
  rcases step_b186_exact ab0 zetaPtr r.val f0 with ⟨senv186, hStep186, hExit186⟩
  have hAlloca1 : ∀ slot sv, p1AllocaMap slot = some sv →
      sv.eval (fun _ => ab0) = .int .w64 (ab slot) := by
    intro slot sv h; cases slot with | zero => cases h; simp [SymVal.eval, ab0] | succ _ => cases h
  have hReach186 :
      BufReaches (promoteFn mlkemV5KyberKg_l1 .empty) envCtx.symAddr ab cfg.tlsBase
        (fun out m' => ∃ stack1 : List (BitVec 8),
          out = .jump 187 (b187ArgsVal ab0 zetaPtr r.val) regs ∧
          m' = [.init ab0 .full stack1] ∧
          stack1.length = 25440 ∧
          (∀ idx, idx < 25440 → (idx < 21072 ∨ 21584 ≤ idx) → stack1[idx]? = stack0[idx]?))
        186 (b186ArgsVal ab0 zetaPtr r.val) regs [.init ab0 .full stack0] arm64BufRawSem := by
    have hMapVal : (b186ArgsVal ab0 zetaPtr r.val) =
        ((b186ArgsVal ab0 zetaPtr r.val).map SymVal.val).map (SymVal.eval (fun _ => ab0)) := by
      rw [List.map_map]; exact (List.map_id _).symm
    rw [hMapVal]
    refine bufReaches_br_of_stepMlKemOpsFast (bases := fun _ => ab0) (symMap := fun _ => none)
      (allocaMap := p1AllocaMap) blk186_eq blk186_term
      (fun i sb hi => by cases i with | zero => cases hi; rfl | succ _ => cases hi)
      (fun _ _ h => nomatch h) hAlloca1 hStep186 hMatch186 ?_
    intro m1 hM1
    rw [hExit186]
    rcases symBufsMatch_cons_elim hM1 with ⟨c0, rest, hm1, hMc0, hMr⟩
    have hrest : rest = [] := MlKemV5BufSim.symBufsMatch_nil_elim hMr
    rcases hMc0 with ⟨stack1, hc0, hLen1, _, _, _, _, hChk1⟩
    subst hrest; subst hc0; subst hm1
    refine BufReaches.done _ _ _ _ ⟨stack1, rfl, rfl, hLen1, fun idx hLt hOut => ?_⟩
    have hMiss : lookupNat b186ZeroCache (16 * (idx / 16)) = none := by
      refine lookupNat_eq_none_of_forall_ne _ _ fun p hp hEq => ?_
      have ⟨hLo, hHi⟩ := b186ZeroCache_keys_written p hp; omega
    have hCh1 := hChk1 f0 (idx / 16) rfl hMiss (by dsimp only [sb186]; omega)
    have hCh0 := (word128OfBytesLE_encodeLE_seg (bs := stack0) (off := 16 * (idx / 16)) (by omega)).symm
    exact getElem?_eq_of_chunk16 (hCh1.trans hCh0.symm)
  refine Entails.trans (by simp only [interpBufMem_cons_init, interpBufMem_nil]; sep_perm :
    (ptsTo ab0 .full stack0 ∗ ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ F) ⊢
      (interpBufMem arm64V4Arch.logic [.init ab0 .full stack0] ∗
        (ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ F))) ?_
  refine wp_of_bufReaches_kyberKg hReach186 ?_ (fun _ _ _ ⟨_, h, _⟩ => nomatch h)
  intro nb nvs nrs m1 ⟨stack1, hJ1, hm1, hLen1, hPres1⟩
  cases hJ1; subst hm1
  simp only [interpBufMem_cons_init, interpBufMem_nil]
  -- Step B: b187..b192 (2 halves of CBD2) -> b193
  let low1 := stack1.take 2384
  let out1 := (stack1.drop 21072).take 512
  let spill1 := stack1.drop 25432
  have hLow1Len : low1.length = 2384 := by simp [low1, hLen1]
  have hOut1Len : out1.length = 512 := by simp [out1, hLen1]
  have hSpill1Len : spill1.length = 8 := by simp [spill1, hLen1]
  have hSha1 : (stack1.drop (23504 + 128 * r.val)).take 128 = shaBs := by
    rw [drop_take_eq_of_getElem? (ys := stack0) fun k hk =>
      hPres1 (23504 + 128 * r.val + k) (by have := r.isLt; omega) (by omega)]
    exact hShaR
  have hCsts1 : ∀ p ∈ kyberKgCbd2CstTable, (low1.drop p.1).take 16 = leBytes128 p.2 := by
    intro p hp
    have hP2384 : p.1 + 16 ≤ 2384 := by
      simp only [kyberKgCbd2CstTable, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        (dsimp only; decide)
    have hSub : (low1.drop p.1).take 16 = (stack1.drop p.1).take 16 := by
      dsimp only [low1]; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    rw [hSub, drop_take_eq_of_getElem? (ys := stack0) fun k hk =>
      hPres1 (p.1 + k) (by omega) (by omega)]
    exact hCsts0 p hp
  have hB187Args : b187ArgsVal ab0 zetaPtr r.val =
      (b187SArgs r1 shaR eHatR16 zetaPtr rVal false).map
        (SymVal.eval (bases4 ab0 (ab0 + 21072#64) shaR (ab0 + 25432#64))) := by
    simp only [b187ArgsVal, b187SArgs, List.map, SymVal.eval, bases4,
      Bool.false_eq_true, ↓reduceIte, hX29, r1, shaR, eHatR16, rVal]
  have hReachCbd :
      BufReaches (promoteFn mlkemV5KyberKg_l1 .empty) envCtx.symAddr ab cfg.tlsBase
        (fun out m' => ∃ low2 out2 spill2 : List (BitVec 8),
          out = .jump 193 ((b193SArgs r1 shaR eHatR16 zetaPtr (ab0 + 25504#64) (ab0 + 21072#64) rVal).map
            (SymVal.eval (fun _ => ab0))) regs ∧
          m' = [.init ab0 .full low2, .init (ab0 + 21072#64) .full out2,
                .init shaR .full shaBs, .init (ab0 + 25432#64) .full spill2] ∧
          low2.length = 2384 ∧
          (∀ idx, idx < 2384 → (idx < 1664 ∨ 2032 ≤ idx) → low2[idx]? = low1[idx]?) ∧
          out2.length = 512 ∧
          (∀ k : Fin 32, (out2.drop (16 * k.val)).take 16 =
            Val.encodeLE .w128 (.v128 (PolyVec128 (neonCbd2Poly16 shaBs) k))) ∧
          spill2.length = 8)
        187 (b187ArgsVal ab0 zetaPtr r.val) regs
        [.init ab0 .full low1, .init (ab0 + 21072#64) .full out1,
         .init shaR .full shaBs, .init (ab0 + 25432#64) .full spill1] arm64BufRawSem := by
    rw [hB187Args]
    refine kyberKgV5_cbd2_half_bufReaches false rfl hLow1Len hCsts1 hOut1Len hShaLen hSpill1Len
      fun low1a out1a spill1a hLow1aLen hLow1aPres hOut1aLen hOut1aNew _ hSpill1aLen => ?_
    simp only [Bool.not_false, ↓reduceIte]
    have hCsts1a : ∀ p ∈ kyberKgCbd2CstTable, (low1a.drop p.1).take 16 = leBytes128 p.2 := by
      intro p hp
      have hPR : p.1 + 16 ≤ 1664 ∨ (2032 ≤ p.1 ∧ p.1 + 16 ≤ 2384) := by
        simp only [kyberKgCbd2CstTable, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          (dsimp only; decide)
      rw [drop_take_eq_of_getElem? (ys := low1) fun k hk =>
        hLow1aPres (p.1 + k) (by omega) (by omega)]
      exact hCsts1 p hp
    refine kyberKgV5_cbd2_half_bufReaches true rfl hLow1aLen hCsts1a hOut1aLen hShaLen hSpill1aLen
      fun low2 out2 spill2 hLow2Len hLow2Pres hOut2Len hOut2New hOut2Old hSpill2Len => ?_
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hB193Eq :
        [ .int .w64 r1, .int .w64 shaR, .int .w64 eHatR16, .int .w64 zetaPtr,
          .int .w64 18426#64, .int .w64 37463#64, .int .w64 24313#64, .int .w64 732#64, .int .w64 608#64,
          .int .w64 (ab0 + 25432#64 + 72#64),
          .int .w64 1017#64, .int .w64 55004#64, .int .w64 8800#64, .int .w64 (ab0 + 21072#64),
          .int .w64 411#64, .int .w64 8859#64, .int .w64 26675#64, .int .w64 63965#64,
          .int .w64 49373#64, .int .w64 62209#64, .int .w64 rVal, .int .w64 20159#64,
          .int .w64 64434#64, .int .w64 63934#64, .int .w64 21438#64, .int .w64 39294#64,
          .int .w64 64855#64, .int .w64 63994#64 ] =
        (b193SArgs r1 shaR eHatR16 zetaPtr (ab0 + 25504#64) (ab0 + 21072#64) rVal).map
          (SymVal.eval (fun _ => ab0)) := by
      rw [hX29]; rfl
    rw [hB193Eq]
    refine BufReaches.done _ _ _ _ ⟨low2, out2, spill2, rfl, rfl, hLow2Len,
      (fun idx hLt hOut => (hLow2Pres idx hLt hOut).trans (hLow1aPres idx hLt hOut)),
      hOut2Len, (fun k => ?_), hSpill2Len⟩
    rw [← Decaps768ReencNoiseCbdPure.hwCbd2Full_eq_polyVec128 shaBs k]
    by_cases hk16 : k.val < 16
    · simp only [hk16, ↓reduceDIte]
      have hOld := hOut2Old k.val (by simp [hk16])
      have hNew := hOut1aNew ⟨k.val, hk16⟩
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hNew
      exact hOld.trans hNew
    · simp only [hk16, ↓reduceDIte]
      have hNew := hOut2New ⟨k.val - 16, by have := k.isLt; omega⟩
      simp only [↓reduceIte] at hNew
      simpa [show 256 + 16 * (k.val - 16) = 16 * k.val by omega] using hNew
  let mid1 := (stack1.drop 21584).take 3848
  let relOff := 1920 + 128 * r.val
  let FCbd : SepProp :=
    ptsTo (ab0 + 2384#64) .full ((stack1.drop 2384).take 18688) ∗
    ptsTo (ab0 + 21584#64) .full (mid1.take relOff) ∗
    ptsTo (ab0 + 21584#64 + BitVec.ofNat 64 (relOff + 128)) .full (mid1.drop (relOff + 128)) ∗
    ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ F
  have hSplitCbd := ptsTo_split4_cbd2 (ab0 := ab0) (stack := stack1) r hLen1
  rw [hSha1] at hSplitCbd
  refine Entails.trans (by
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hSplitCbd)) ?_
    simp only [interpBufMem_cons_init, interpBufMem_nil, low1, out1, spill1, shaR, mid1, relOff, FCbd]
    sep_perm :
    ((ptsTo ab0 .full stack1 ∗ emp) ∗ (ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ F)) ⊢
      (interpBufMem arm64V4Arch.logic
        [.init ab0 .full low1, .init (ab0 + 21072#64) .full out1,
         .init shaR .full shaBs, .init (ab0 + 25432#64) .full spill1] ∗ FCbd)) ?_
  refine wp_of_bufReaches_kyberKg hReachCbd ?_ (fun _ _ _ ⟨_, _, _, h, _⟩ => nomatch h)
  intro nb2 nvs2 nrs2 m2 ⟨low2, out2, spill2, hJ2, hm2, hLow2Len, hLow2Pres, hOut2Len, hOut2Cbd, hSpill2Len⟩
  cases hJ2; subst hm2
  obtain ⟨stack2, hEq2⟩ : ∃ s, s = cbd2Join stack1 low2 out2 spill2 := ⟨_, rfl⟩
  have hLen2 : stack2.length = 25440 := by rw [hEq2]; exact cbd2Join_length hLen1 hLow2Len hOut2Len hSpill2Len
  have hPres2 : ∀ idx, idx < 25440 →
      (idx < 1664 ∨ 2032 ≤ idx) → (idx < 21072 ∨ 21584 ≤ idx) → idx < 25432 →
      stack2[idx]? = stack0[idx]? := by
    intro idx hLt hScr hOut hSp
    rw [hEq2]
    by_cases h2384 : idx < 2384
    · rw [cbd2Join_getElem?_low hLow2Len h2384, hLow2Pres idx h2384 hScr]
      have hL1 : low1[idx]? = stack1[idx]? := by dsimp only [low1]; rw [List.getElem?_take_of_lt h2384]
      rw [hL1, hPres1 idx hLt (Or.inl (by omega))]
    · by_cases h21072 : idx < 21072
      · rw [cbd2Join_getElem?_gap1 hLen1 hLow2Len (by omega) h21072, hPres1 idx hLt (Or.inl h21072)]
      · rw [cbd2Join_getElem?_mid hLen1 hLow2Len hOut2Len (by omega) hSp, hPres1 idx hLt (Or.inr (by omega))]
  have hIn2 : ∀ k : Fin 32,
      (stack2.drop (21072 + 16 * k.val)).take 16 =
        Val.encodeLE .w128 (.v128 (PolyVec128 (neonCbd2Poly16 shaBs) k)) := by
    intro k
    have hEqSl : (stack2.drop (21072 + 16 * k.val)).take 16 = (out2.drop (16 * k.val)).take 16 := by
      apply List.ext_getElem?; intro j
      by_cases hj : j < 16
      · rw [List.getElem?_take_of_lt hj, List.getElem?_drop,
            List.getElem?_take_of_lt hj, List.getElem?_drop, hEq2,
            cbd2Join_getElem?_out hLen1 hLow2Len hOut2Len (by omega) (by have := k.isLt; omega)]
        exact congrArg (fun m => out2[m]?) (by omega)
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    rw [hEqSl]; exact hOut2Cbd k
  have hJoinCbd := ptsTo_join4_cbd2 (ab0 := ab0) (stack := stack1) (low' := low2) (out' := out2)
    (spill' := spill2) r hLen1 hLow2Len hOut2Len hSpill2Len
  rw [hSha1, ← hEq2] at hJoinCbd
  -- Step C: b193..b194 -> b195
  let inVecs := PolyVec128 (neonCbd2Poly16 shaBs)
  have hReach193 :
      BufReaches (promoteFn mlkemV5KyberKg_l1 .empty) envCtx.symAddr ab cfg.tlsBase
        (fun out m' => ∃ stack3 : List (BitVec 8),
          out = .jump 195 ((b195SArgs r1 shaR eHatR16 zetaPtr (ab0 + 25504#64) (ab0 + 21072#64) rVal
            (hwFwdStage1 (Vec32.ofFn inVecs))
            (hwFwdStage2 (hwFwdStage1 (Vec32.ofFn inVecs)))).map
              (SymVal.eval (fun _ => ab0))) regs ∧
          m' = [.init ab0 .full stack3] ∧
          stack3.length = 25440 ∧
          (∀ idx, idx < 25440 → (idx < 1792 ∨ 2032 ≤ idx) → stack3[idx]? = stack2[idx]?) ∧
          (∀ p ∈ b195ScrCache (hwFwdStage1 (Vec32.ofFn inVecs)),
            (stack3.drop p.1).take 16 = Val.encodeLE .w128 (.v128 p.2)))
        193 ((b193SArgs r1 shaR eHatR16 zetaPtr (ab0 + 25504#64) (ab0 + 21072#64) rVal).map
          (SymVal.eval (fun _ => ab0))) regs
        [.init ab0 .full stack2] arm64BufRawSem :=
    kyberKgV5_b193_to_b195_bufReaches rfl hLen2 hIn2 fun stack3 hLen3 hPres3 hScr3 =>
      BufReaches.done _ _ _ _ ⟨stack3, rfl, rfl, hLen3, hPres3, hScr3⟩
  refine Entails.trans (by
    refine Entails.trans (by
      simp only [interpBufMem_cons_init, interpBufMem_nil, shaR, mid1, relOff, FCbd]
      sep_perm : _ ⊢
        ((ptsTo ab0 .full low2 ∗ ptsTo (ab0 + 21072#64) .full out2 ∗
          ptsTo (ab0 + BitVec.ofNat 64 (23504 + 128 * r.val)) .full shaBs ∗
          ptsTo (ab0 + 25432#64) .full spill2 ∗
          ptsTo (ab0 + 2384#64) .full ((stack1.drop 2384).take 18688) ∗
          ptsTo (ab0 + 21584#64) .full (mid1.take relOff) ∗
          ptsTo (ab0 + 21584#64 + BitVec.ofNat 64 (relOff + 128)) .full (mid1.drop (relOff + 128))) ∗
         (ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ F))) ?_
    refine Entails.trans (sepConj_mono_left _ hJoinCbd) ?_
    simp only [interpBufMem_cons_init, interpBufMem_nil]; sep_perm :
    _ ⊢ (interpBufMem arm64V4Arch.logic [.init ab0 .full stack2] ∗
      (ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ F))) ?_
  refine wp_of_bufReaches_kyberKg hReach193 ?_ (fun _ _ _ ⟨_, h, _⟩ => nomatch h)
  intro nb3 nvs3 nrs3 m3 ⟨stack3, hJ3, hm3, hLen3, hPres3, hScr3⟩
  cases hJ3; subst hm3
  simp only [interpBufMem_cons_init, interpBufMem_nil]
  -- Step D: Split stack3 ONCE into low3 [0..2384) and e3 [2384+512*r..+512), then run b195..b211!
  let low3 := stack3.take 2384
  let e3 := (stack3.drop (2384 + 512 * r.val)).take 512
  let tail3 := stack3.drop 2384
  have hLow3Len : low3.length = 2384 := by simp [low3, hLen3]
  have hE3Len : e3.length = 512 := by simp [e3, hLen3]; have := r.isLt; omega
  have hC3d0_3 : (low3.drop 1648).take 16 = leBytes128 0x03020302030203020100010001000100#128 := by
    have hSub : (low3.drop 1648).take 16 = (stack3.drop 1648).take 16 := by
      dsimp only [low3]; rw [List.drop_take, List.take_take, Nat.min_eq_left (by decide)]
    rw [hSub, drop_take_eq_of_getElem? (ys := stack0) fun k hk =>
      (hPres3 (1648 + k) (by omega) (Or.inl (by omega))).trans
        (hPres2 (1648 + k) (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (by omega))]
    exact hCsts0 (0x670, 0x03020302030203020100010001000100#128) (by decide)
  have hScr3Low : ∀ p ∈ b195ScrCache (hwFwdStage1 (Vec32.ofFn inVecs)),
      (low3.drop p.1).take 16 = Val.encodeLE .w128 (.v128 p.2) := by
    intro p hp
    have ⟨_, hHi⟩ := b195ScrCache_keys_written _ p hp
    have hSub : (low3.drop p.1).take 16 = (stack3.drop p.1).take 16 := by
      dsimp only [low3]; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    rw [hSub]; exact hScr3 p hp
  have hB195Eval :
      (b195SArgs r1 shaR eHatR16 zetaPtr (ab0 + 25504#64) (ab0 + 21072#64) rVal
        (hwFwdStage1 (Vec32.ofFn inVecs)) (hwFwdStage2 (hwFwdStage1 (Vec32.ofFn inVecs)))).map
          (SymVal.eval (fun _ => ab0)) =
      (b195SArgs r1 shaR eHatR16 zetaPtr (ab0 + 25504#64) (ab0 + 21072#64) rVal
        (hwFwdStage1 (Vec32.ofFn inVecs)) (hwFwdStage2 (hwFwdStage1 (Vec32.ofFn inVecs)))).map
          (SymVal.eval (bases2 ab0 ePtr)) := rfl
  rw [hB195Eval]
  let FNtt : SepProp :=
    ptsTo (ab0 + 2384#64) .full (tail3.take (512 * r.val)) ∗
    ptsTo (ab0 + 2384#64 + BitVec.ofNat 64 (512 * r.val + 512)) .full (tail3.drop (512 * r.val + 512)) ∗
    ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ F
  have hSplitNtt := ptsTo_split2_ntt (ab0 := ab0) (stack := stack3) r hLen3
  refine Entails.trans (by
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hSplitNtt)) ?_
    simp only [interpBufMem_cons_init, interpBufMem_nil, low3, e3, ePtr, tail3, FNtt]
    sep_perm :
    ((ptsTo ab0 .full stack3 ∗ emp) ∗ (ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ F)) ⊢
      (interpBufMem arm64V4Arch.logic [.init ab0 .full low3, .init ePtr .full e3] ∗ FNtt)) ?_
  -- b195..b205 -> b206
  have hReach195 :
      BufReaches (promoteFn mlkemV5KyberKg_l1 .empty) envCtx.symAddr ab cfg.tlsBase
        (fun out m' => ∃ low4 e4 : List (BitVec 8),
          out = .jump 206 ((b206SArgs r1 shaR eHatR16 (ab0 + 25504#64) (ab0 + 21072#64) ePtr 0).map
            (SymVal.eval (bases2 ePtr zetaPtr))) regs ∧
          m' = [.init ab0 .full low4, .init ePtr .full e4] ∧
          low4.length = 2384 ∧
          (∀ idx, idx < 2384 → (idx < 1776 ∨ 2032 ≤ idx) → low4[idx]? = low3[idx]?) ∧
          e4.length = 512 ∧
          (∀ k : Fin 32, (e4.drop (16 * k.val)).take 16 =
            Val.encodeLE .w128 (.v128 (hwFwdStages1To5Vecs inVecs k))))
        195 ((b195SArgs r1 shaR eHatR16 zetaPtr (ab0 + 25504#64) (ab0 + 21072#64) rVal
          (hwFwdStage1 (Vec32.ofFn inVecs)) (hwFwdStage2 (hwFwdStage1 (Vec32.ofFn inVecs)))).map
            (SymVal.eval (bases2 ab0 ePtr))) regs
        [.init ab0 .full low3, .init ePtr .full e3] arm64BufRawSem :=
    kyberKgV5_b195_to_b206_bufReaches r rfl hLow3Len hC3d0_3 hScr3Low hE3Len
      fun low4 e4 hLow4Len hLow4Pres hE4Len hE4Out =>
        BufReaches.done _ _ _ _ ⟨low4, e4, rfl, rfl, hLow4Len, hLow4Pres, hE4Len, hE4Out⟩
  refine wp_of_bufReaches_kyberKg hReach195 ?_ (fun _ _ _ ⟨_, _, h, _⟩ => nomatch h)
  intro nb4 nvs4 nrs4 m4 ⟨low4, e4, hJ4, hm4, hLow4Len, hLow4Pres, hE4Len, hE4Out⟩
  cases hJ4; subst hm4
  -- b206 -> b207
  let F206 : SepProp :=
    ptsTo ab0 .full low4 ∗
    ptsTo (ab0 + 2384#64) .full (tail3.take (512 * r.val)) ∗
    ptsTo (ab0 + 2384#64 + BitVec.ofNat 64 (512 * r.val + 512)) .full (tail3.drop (512 * r.val + 512)) ∗ F
  have hReach206 :
      BufReaches (promoteFn mlkemV5KyberKg_l1 .empty) envCtx.symAddr ab cfg.tlsBase
        (fun out m' => ∃ (v6 : Fin 32 → BitVec 128) (e5 : List (BitVec 8)),
          out = .jump 207 (b207ArgsVal r1 shaR eHatR16 zetaPtr (ab0 + 25504#64) (ab0 + 21072#64) ePtr) regs ∧
          m' = [.init ePtr .full e5, .init zetaPtr dqZeta zetaAtom.bytes] ∧
          e5.length = 512 ∧
          (∀ k : Fin 32, (e5.drop (16 * k.val)).take 16 = Val.encodeLE .w128 (.v128 (v6 k))) ∧
          (∀ (c : Nat) (hc : c < 16),
            (v6 ⟨2 * c, by omega⟩, v6 ⟨2 * c + 1, by omega⟩) =
              hwFwdLayer4Pair (hwFwdStages1To5Vecs inVecs ⟨2 * c, by omega⟩)
                (hwFwdStages1To5Vecs inVecs ⟨2 * c + 1, by omega⟩) (hwZetaTblFwd4 c)))
        206 ((b206SArgs r1 shaR eHatR16 (ab0 + 25504#64) (ab0 + 21072#64) ePtr 0).map
          (SymVal.eval (bases2 ePtr zetaPtr))) regs
        [.init ePtr .full e4, .init zetaPtr dqZeta zetaAtom.bytes] arm64BufRawSem :=
    kyberKgV5_b206_bufReaches hE4Len hE4Out fun v6 e5 hE5Len hE5Ch hV6 =>
      BufReaches.done _ _ _ _ ⟨v6, e5, rfl, rfl, hE5Len, hE5Ch, hV6⟩
  refine Entails.trans (by
    simp only [interpBufMem_cons_init, interpBufMem_nil, FNtt, F206]; sep_perm :
    (interpBufMem arm64V4Arch.logic [.init ab0 .full low4, .init ePtr .full e4] ∗ FNtt) ⊢
      (interpBufMem arm64V4Arch.logic [.init ePtr .full e4, .init zetaPtr dqZeta zetaAtom.bytes] ∗ F206)) ?_
  refine wp_of_bufReaches_kyberKg hReach206 ?_ (fun _ _ _ ⟨_, _, h, _⟩ => nomatch h)
  intro nb5 nvs5 nrs5 m5 ⟨v6, e5, hJ5, hm5, hE5Len, hE5Ch, hV6⟩
  cases hJ5; subst hm5
  -- b207 -> b208 (reads 0x660 from low4, read-only)
  let fLow4 : Nat → BitVec 128 := fun k => word128OfBytesLE low4 (16 * k)
  have hC3e0_4 : fLow4 102 = 0x07060706030203020504050401000100#128 := by
    have hSl : (low4.drop 1632).take 16 = leBytes128 0x07060706030203020504050401000100#128 := by
      have hSub : (low3.drop 1632).take 16 = (stack3.drop 1632).take 16 := by
        dsimp only [low3]; rw [List.drop_take, List.take_take, Nat.min_eq_left (by decide)]
      rw [drop_take_eq_of_getElem? (ys := low3) fun k hk => hLow4Pres (1632 + k) (by omega) (Or.inl (by omega)),
          hSub, drop_take_eq_of_getElem? (ys := stack0) fun k hk =>
            (hPres3 (1632 + k) (by omega) (Or.inl (by omega))).trans
              (hPres2 (1632 + k) (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (by omega))]
      exact hCsts0 (0x660, 0x07060706030203020504050401000100#128) (by decide)
    have hW := word128OfBytesLE_eq_of_slice_eq (xs := low4) (ys := leBytes128 0x07060706030203020504050401000100#128)
      (a := 1632) (b := 0)
      (by rw [List.drop_zero, List.take_of_length_le (Nat.le_of_eq (AtomSep.Pure.leBytes128_length _))]; exact hSl)
    dsimp only [fLow4]
    rw [hW, AtomSep.Pure.word128OfBytesLE_leBytes128]
  have hReach207 :
      BufReaches (promoteFn mlkemV5KyberKg_l1 .empty) envCtx.symAddr ab cfg.tlsBase
        (fun out m' =>
          out = .jump 208 ((b208SArgs r1 shaR eHatR16 (ab0 + 25504#64) (ab0 + 21072#64) ePtr 0).map
            (SymVal.eval (bases2 ePtr zetaPtr))) regs ∧
          m' = [.init ab0 .full low4])
        207 (b207ArgsVal r1 shaR eHatR16 zetaPtr (ab0 + 25504#64) (ab0 + 21072#64) ePtr) regs
        [.init ab0 .full low4] arm64BufRawSem := by
    have hMap207 : b207ArgsVal r1 shaR eHatR16 zetaPtr (ab0 + 25504#64) (ab0 + 21072#64) ePtr =
        ((b207ArgsVal r1 shaR eHatR16 zetaPtr (ab0 + 25504#64) (ab0 + 21072#64) ePtr).map SymVal.val).map
          (SymVal.eval (fun _ => ab0)) := by
      rw [List.map_map]; exact (List.map_id _).symm
    rw [hMap207]
    rcases step_b207_exact ab0 r1 shaR eHatR16 zetaPtr (ab0 + 25504#64) (ab0 + 21072#64) ePtr fLow4 with
      ⟨senv207, hStep207, hExit207⟩
    have hM207 : SymBufsMatch [{ base := ab0, len := 2384, dq := .full, chunk16 := some fLow4 }]
        [.init ab0 .full low4] :=
      symBufsMatch_cons (symBuf_chunk16_matches_init ab0 .full 149 low4 hLow4Len (by decide))
        symBufsMatch_nil
    refine bufReaches_br_of_stepMlKemOpsFast (bases := fun _ => ab0) (symMap := fun _ => none)
      (allocaMap := p1AllocaMap) blk207_eq blk207_term
      (fun i sb hi => by cases i with | zero => cases hi; rfl | succ _ => cases hi)
      (fun _ _ h => nomatch h) hAlloca1 hStep207 hM207 ?_
    intro m207 hM207'
    rw [hExit207]
    rcases symBufsMatch_cons_elim hM207' with ⟨cL, restL, hm207, hMcL, hMrL⟩
    have hrestL : restL = [] := MlKemV5BufSim.symBufsMatch_nil_elim hMrL
    rcases hMcL with ⟨low4', hcL, hLow4Len', _, _, _, _, hLow4Chk'⟩
    subst hrestL; subst hcL; subst hm207
    have hLow4Same : low4' = low4 := by
      refine list_eq_of_chunks16 (n := 149) (by omega) (by omega) fun j hj => ?_
      have h1 := hLow4Chk' fLow4 j rfl rfl (by dsimp only; omega)
      have h2 := (word128OfBytesLE_encodeLE_seg (bs := low4) (off := 16 * j) (by omega)).symm
      exact h1.trans h2.symm
    subst hLow4Same
    have hE16 : ePtr + 16#64 = eHatR16 := by
      dsimp only [ePtr, eHatR16]
      rw [BitVec.add_assoc, show (BitVec.ofNat 64 (2384 + 512 * r.val) + 16#64) =
        BitVec.ofNat 64 (2400 + 512 * r.val) by
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)]
    have hB208Eq :
        [ .int .w64 r1, .int .w64 shaR, .int .w64 eHatR16, .int .w64 zetaPtr,
          .int .w64 18426#64, .int .w64 37463#64, .int .w64 24313#64, .int .w64 732#64, .int .w64 608#64,
          .int .w64 (ab0 + 25504#64), .v128 (dup8x16 62209#16), .int .w64 0#64,
          .int .w64 1017#64, .int .w64 55004#64, .int .w64 8800#64, .int .w64 (ab0 + 21072#64),
          .v128 (dup8x16 3329#16), .v128 (fLow4 102),
          .int .w64 411#64, .int .w64 8859#64, .int .w64 26675#64, .int .w64 63965#64,
          .int .w64 49373#64, .int .w64 62209#64, .int .w64 ePtr, .int .w64 20159#64,
          .int .w64 eHatR16,
          .int .w64 64434#64, .int .w64 63934#64, .int .w64 21438#64, .int .w64 39294#64,
          .int .w64 64855#64, .int .w64 63994#64 ] =
        (b208SArgs r1 shaR eHatR16 (ab0 + 25504#64) (ab0 + 21072#64) ePtr 0).map
          (SymVal.eval (bases2 ePtr zetaPtr)) := by
      rw [hC3e0_4]
      simp only [b208SArgs, List.map, SymVal.eval, bases2, Nat.mul_zero, Nat.add_zero, hE16]
    rw [hB208Eq]
    exact BufReaches.done _ _ _ _ ⟨rfl, rfl⟩
  let F207 : SepProp :=
    ptsTo ePtr .full e5 ∗ ptsTo zetaPtr dqZeta zetaAtom.bytes ∗
    ptsTo (ab0 + 2384#64) .full (tail3.take (512 * r.val)) ∗
    ptsTo (ab0 + 2384#64 + BitVec.ofNat 64 (512 * r.val + 512)) .full (tail3.drop (512 * r.val + 512)) ∗ F
  refine Entails.trans (by
    simp only [interpBufMem_cons_init, interpBufMem_nil, F206, F207]; sep_perm :
    (interpBufMem arm64V4Arch.logic [.init ePtr .full e5, .init zetaPtr dqZeta zetaAtom.bytes] ∗ F206) ⊢
      (interpBufMem arm64V4Arch.logic [.init ab0 .full low4] ∗ F207)) ?_
  refine wp_of_bufReaches_kyberKg hReach207 ?_ (fun _ _ _ ⟨h, _⟩ => nomatch h)
  intro nb6 nvs6 nrs6 m6 ⟨hJ6, hm6⟩
  cases hJ6; subst hm6
  -- b208 -> b209
  have hReach208 :
      BufReaches (promoteFn mlkemV5KyberKg_l1 .empty) envCtx.symAddr ab cfg.tlsBase
        (fun out m' => ∃ (v7 : Fin 32 → BitVec 128) (e6 : List (BitVec 8)),
          out = .jump 209 (b209ArgsVal (BitVec.ofNat 64 (r.val + 1)) shaR eHatR16 zetaPtr
            (ab0 + 25504#64) (ab0 + 21072#64) ePtr) regs ∧
          m' = [.init ePtr .full e6, .init zetaPtr dqZeta zetaAtom.bytes] ∧
          e6.length = 512 ∧
          (∀ k : Fin 32, (e6.drop (16 * k.val)).take 16 = Val.encodeLE .w128 (.v128 (v7 k))) ∧
          (∀ (c : Nat) (hc : c < 16),
            (v7 ⟨2 * c, by omega⟩, v7 ⟨2 * c + 1, by omega⟩) =
              hwFwdLayer2Pair (v6 ⟨2 * c, by omega⟩) (v6 ⟨2 * c + 1, by omega⟩) (hwZetaTblFwd2 c)))
        208 ((b208SArgs r1 shaR eHatR16 (ab0 + 25504#64) (ab0 + 21072#64) ePtr 0).map
          (SymVal.eval (bases2 ePtr zetaPtr))) regs
        [.init ePtr .full e5, .init zetaPtr dqZeta zetaAtom.bytes] arm64BufRawSem :=
    kyberKgV5_b208_bufReaches hE5Len hE5Ch fun v7 e6 hE6Len hE6Ch hV7 => by
      rw [hR1Eq]
      exact BufReaches.done _ _ _ _ ⟨v7, e6, rfl, rfl, hE6Len, hE6Ch, hV7⟩
  refine Entails.trans (by
    simp only [interpBufMem_cons_init, interpBufMem_nil, F207, F206]; sep_perm :
    (interpBufMem arm64V4Arch.logic [.init ab0 .full low4] ∗ F207) ⊢
      (interpBufMem arm64V4Arch.logic [.init ePtr .full e5, .init zetaPtr dqZeta zetaAtom.bytes] ∗ F206)) ?_
  refine wp_of_bufReaches_kyberKg hReach208 ?_ (fun _ _ _ ⟨_, _, h, _⟩ => nomatch h)
  intro nb7 nvs7 nrs7 m7 ⟨v7, e6, hJ7, hm7, hE6Len, hE6Ch, hV7⟩
  cases hJ7; subst hm7
  -- b209..b211 -> b186 (r+1) / b212 []
  let F209 : SepProp :=
    ptsTo ab0 .full low4 ∗
    ptsTo (ab0 + 2384#64) .full (tail3.take (512 * r.val)) ∗
    ptsTo (ab0 + 2384#64 + BitVec.ofNat 64 (512 * r.val + 512)) .full (tail3.drop (512 * r.val + 512)) ∗
    ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ F
  have hReach209 :
      BufReaches (promoteFn mlkemV5KyberKg_l1 .empty) envCtx.symAddr ab cfg.tlsBase
        (fun out m' => ∃ e7 : List (BitVec 8),
          e7 = poly32Bytes (hwStage8Barrett (Vec32.ofFn v7)).get ∧
          m' = [.init ePtr .full e7] ∧
          out = (if r.val < 3 then .jump 186 (b186ArgsVal ab0 zetaPtr (r.val + 1)) regs
                 else .jump 212 [] regs))
        209 (b209ArgsVal (BitVec.ofNat 64 (r.val + 1)) shaR eHatR16 zetaPtr
          (ab0 + 25504#64) (ab0 + 21072#64) ePtr) regs
        [.init ePtr .full e6] arm64BufRawSem :=
    kyberKgV5_b209_to_exit_bufReaches r hE6Len hE6Ch fun e7 hE7 => by
      split_ifs with hr
      · exact BufReaches.done _ _ _ _ ⟨e7, hE7, rfl, by simp⟩
      · exact BufReaches.done _ _ _ _ ⟨e7, hE7, rfl, by simp⟩
  refine Entails.trans (by
    simp only [interpBufMem_cons_init, interpBufMem_nil, F206, F209]; sep_perm :
    (interpBufMem arm64V4Arch.logic [.init ePtr .full e6, .init zetaPtr dqZeta zetaAtom.bytes] ∗ F206) ⊢
      (interpBufMem arm64V4Arch.logic [.init ePtr .full e6] ∗ F209)) ?_
  refine wp_of_bufReaches_kyberKg hReach209 ?_ (fun _ _ _ ⟨_, _, _, h⟩ => by split_ifs at h)
  intro nb8 nvs8 nrs8 m8 ⟨e7, hE7, hm8, hJ8⟩
  subst hm8
  have hFullE7 : e7 = poly32Bytes (PolyVec128 (kyberKgEHat16 sigma r)) := by
    rw [hE7, Decaps768ReencNoiseNttPure.hwFwdNttBinomialFull_polyVec128
      (FromSeedCbdPure.neonCbd2Poly16_size shaBs) hV6 hV7]
    rfl
  have hE7Len : e7.length = 512 := by rw [hFullE7]; exact poly32Bytes_length _
  obtain ⟨stack4, hEq4⟩ : ∃ s, s = nttJoin stack3 r low4 e7 := ⟨_, rfl⟩
  have hLen4 : stack4.length = 25440 := by rw [hEq4]; exact nttJoin_length hLen3 hLow4Len hE7Len
  have hPres4 : ∀ idx, idx < 25440 →
      (idx < 1664 ∨ 2032 ≤ idx) → (idx < 21072 ∨ 21584 ≤ idx) → idx < 25432 →
      (idx < 2384 + 512 * r.val ∨ 2384 + 512 * r.val + 512 ≤ idx) →
      stack4[idx]? = stack0[idx]? := by
    intro idx hLt hScr hOut hSp hNoE
    rw [hEq4]; unfold nttJoin
    by_cases h2384 : idx < 2384
    · rw [List.getElem?_append_left (by omega), hLow4Pres idx h2384 (by omega)]
      have hL3 : low3[idx]? = stack3[idx]? := by dsimp only [low3]; rw [List.getElem?_take_of_lt h2384]
      rw [hL3, hPres3 idx hLt (by omega), hPres2 idx hLt hScr hOut hSp]
    · rw [List.getElem?_append_right (by omega), hLow4Len,
          updateBytes_getElem?_outside (by simp [hLen3, hE7Len]; have := r.isLt; omega) (by omega),
          List.getElem?_drop, show 2384 + (idx - 2384) = idx by omega,
          hPres3 idx hLt (Or.inr (by omega)), hPres2 idx hLt hScr hOut hSp]
  have hEHat4 : (stack4.drop (2384 + 512 * r.val)).take 512 =
      poly32Bytes (PolyVec128 (kyberKgEHat16 sigma r)) := by
    rw [← hFullE7, hEq4]; unfold nttJoin
    have hD : (low4 ++ updateBytes (stack3.drop 2384) (512 * r.val) e7).drop (2384 + 512 * r.val) =
        (updateBytes (stack3.drop 2384) (512 * r.val) e7).drop (512 * r.val) := by
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hLow4Len,
          show 2384 + 512 * r.val - 2384 = 512 * r.val by omega]
    rw [hD]
    simpa [hE7Len] using updateBytes_drop_take_self (bs := stack3.drop 2384) (patch := e7)
      (off := 512 * r.val) (by simp [hLen3, hE7Len]; have := r.isLt; omega)
  have hJoinNtt := ptsTo_join2_ntt (ab0 := ab0) (stack := stack3) (low' := low4) (e' := e7)
    r hLen3 hLow4Len hE7Len
  rw [← hEq4] at hJoinNtt
  have hRejoin :
      (interpBufMem arm64V4Arch.logic [.init ePtr .full e7] ∗ F209) ⊢
        (ptsTo ab0 .full stack4 ∗ ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ F) := by
    refine Entails.trans (by
      simp only [interpBufMem_cons_init, interpBufMem_nil, ePtr, tail3, F209]; sep_perm : _ ⊢
        ((ptsTo ab0 .full low4 ∗ ptsTo (ab0 + BitVec.ofNat 64 (2384 + 512 * r.val)) .full e7 ∗
          ptsTo (ab0 + 2384#64) .full (tail3.take (512 * r.val)) ∗
          ptsTo (ab0 + 2384#64 + BitVec.ofNat 64 (512 * r.val + 512)) .full (tail3.drop (512 * r.val + 512))) ∗
         (ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ F))) ?_
    exact sepConj_mono_left _ hJoinNtt
  have hCont' := hCont stack4 hLen4 hPres4 hEHat4
  by_cases hr : r.val < 3
  · simp only [hr, ↓reduceIte] at hJ8 hCont'
    cases hJ8
    exact Entails.trans hRejoin hCont'
  · simp only [hr, ↓reduceIte] at hJ8 hCont'
    cases hJ8
    exact Entails.trans hRejoin hCont'

/-- End-to-end Part 2 (`b186..b211` → `b212`): runs all 4 outer iterations (`r = 0, 1, 2, 3`),
    populating `eHat[0..3]` at `[2384..4432)` while preserving every byte outside
    `kyberKgNoiseEWritten`. -/
private theorem kyberKgV5_b186_to_b212_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetaPtr : BitVec 64} {dqZeta : Dfrac} {sigma stack0 : List (BitVec 8)}
    {regs : RegEnv} {F : SepProp}
    (hLen0 : stack0.length = 25440)
    (hCsts0 : kyberKgCbd2CstSlotsInStack stack0)
    (hSha : ∀ r : Fin 4, (stack0.drop (23504 + 128 * r.val)).take 128 =
      shake256List 128 (sigma ++ [BitVec.ofNat 8 (4 + r.val)]))
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 25440 →
      (∀ idx, idx < 25440 → ¬ kyberKgNoiseEWritten idx → stack'[idx]? = stack0[idx]?) →
      (∀ i : Fin 4, (stack'.drop (2384 + 512 * i.val)).take 512 =
        poly32Bytes (PolyVec128 (kyberKgEHat16 sigma i))) →
      (ptsTo (ab 0) .full stack' ∗ ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
          post tailPost 212 [] regs) :
    (ptsTo (ab 0) .full stack0 ∗ ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
        post tailPost 186 (b186ArgsVal (ab 0) zetaPtr 0) regs := by
  have hStepW : ∀ {s s' : List (BitVec 8)} {r : Fin 4},
      (∀ idx, idx < 25440 →
        (idx < 1664 ∨ 2032 ≤ idx) → (idx < 21072 ∨ 21584 ≤ idx) → idx < 25432 →
        (idx < 2384 + 512 * r.val ∨ 2384 + 512 * r.val + 512 ≤ idx) → s'[idx]? = s[idx]?) →
      ∀ idx, idx < 25440 → ¬ kyberKgNoiseEWritten idx → s'[idx]? = s[idx]? := by
    intro s s' r hP idx hLt hNW
    apply hP idx hLt <;> (unfold kyberKgNoiseEWritten at hNW; have := r.isLt; omega)
  have hShaStep : ∀ {s s' : List (BitVec 8)} {r j : Fin 4},
      (∀ idx, idx < 25440 →
        (idx < 1664 ∨ 2032 ≤ idx) → (idx < 21072 ∨ 21584 ≤ idx) → idx < 25432 →
        (idx < 2384 + 512 * r.val ∨ 2384 + 512 * r.val + 512 ≤ idx) → s'[idx]? = s[idx]?) →
      (s.drop (23504 + 128 * j.val)).take 128 = shake256List 128 (sigma ++ [BitVec.ofNat 8 (4 + j.val)]) →
      (s'.drop (23504 + 128 * j.val)).take 128 = shake256List 128 (sigma ++ [BitVec.ofNat 8 (4 + j.val)]) := by
    intro s s' r j hP hJ
    rw [drop_take_eq_of_getElem? (ys := s) fun k hk =>
      hP (23504 + 128 * j.val + k) (by have := j.isLt; omega) (Or.inr (by omega))
        (Or.inr (by omega)) (by have := j.isLt; omega) (Or.inr (by have := r.isLt; omega))]
    exact hJ
  have hEKeep : ∀ {s s' : List (BitVec 8)} {r i : Fin 4}, i.val < r.val →
      (∀ idx, idx < 25440 →
        (idx < 1664 ∨ 2032 ≤ idx) → (idx < 21072 ∨ 21584 ≤ idx) → idx < 25432 →
        (idx < 2384 + 512 * r.val ∨ 2384 + 512 * r.val + 512 ≤ idx) → s'[idx]? = s[idx]?) →
      (s'.drop (2384 + 512 * i.val)).take 512 = (s.drop (2384 + 512 * i.val)).take 512 := by
    intro s s' r i hLt hP
    exact drop_take_eq_of_getElem? fun k hk =>
      hP (2384 + 512 * i.val + k) (by have := i.isLt; omega) (Or.inr (by omega))
        (Or.inl (by have := i.isLt; omega)) (by have := i.isLt; omega) (Or.inl (by omega))
  -- r = 0
  refine kyberKgV5_outer_iter_ok ⟨0, by decide⟩ hLen0 hCsts0 (hSha ⟨0, by decide⟩)
    fun s1 hL1 hP1 hE0_1 => ?_
  simp only [show (0 : Nat) < 3 by decide, ↓reduceIte]
  have hW1 := hStepW hP1
  -- r = 1
  refine kyberKgV5_outer_iter_ok ⟨1, by decide⟩ hL1 (csts_preserved hCsts0 hW1)
    (hShaStep hP1 (hSha ⟨1, by decide⟩)) fun s2 hL2 hP2 hE1_2 => ?_
  simp only [show (1 : Nat) < 3 by decide, ↓reduceIte]
  have hW2 := hStepW hP2
  -- r = 2
  refine kyberKgV5_outer_iter_ok ⟨2, by decide⟩ hL2 (csts_preserved (csts_preserved hCsts0 hW1) hW2)
    (hShaStep hP2 (hShaStep hP1 (hSha ⟨2, by decide⟩))) fun s3 hL3 hP3 hE2_3 => ?_
  simp only [show (2 : Nat) < 3 by decide, ↓reduceIte]
  have hW3 := hStepW hP3
  -- r = 3
  refine kyberKgV5_outer_iter_ok ⟨3, by decide⟩ hL3
    (csts_preserved (csts_preserved (csts_preserved hCsts0 hW1) hW2) hW3)
    (hShaStep hP3 (hShaStep hP2 (hShaStep hP1 (hSha ⟨3, by decide⟩)))) fun s4 hL4 hP4 hE3_4 => ?_
  simp only [show ¬ ((3 : Nat) < 3) by decide, ↓reduceIte]
  have hW4 := hStepW hP4
  refine hCont s4 hL4 (fun idx hLt hNW =>
    (hW4 idx hLt hNW).trans ((hW3 idx hLt hNW).trans ((hW2 idx hLt hNW).trans (hW1 idx hLt hNW))))
    fun i => ?_
  fin_cases i
  · rw [hEKeep (r := ⟨3, by decide⟩) (i := ⟨0, by decide⟩) (by decide) hP4,
        hEKeep (r := ⟨2, by decide⟩) (i := ⟨0, by decide⟩) (by decide) hP3,
        hEKeep (r := ⟨1, by decide⟩) (i := ⟨0, by decide⟩) (by decide) hP2]
    exact hE0_1
  · rw [hEKeep (r := ⟨3, by decide⟩) (i := ⟨1, by decide⟩) (by decide) hP4,
        hEKeep (r := ⟨2, by decide⟩) (i := ⟨1, by decide⟩) (by decide) hP3]
    exact hE1_2
  · rw [hEKeep (r := ⟨3, by decide⟩) (i := ⟨2, by decide⟩) (by decide) hP4]
    exact hE2_3
  · exact hE3_4

/-- End-to-end ProofLib V5 correctness of `kyber_generate_keypair` Wave 4B Phase 3
    (`b183..b211` → `b212`) under `keptAllocaPlan 25440`:
    - `b183`: zeroes `eHat` (`memset(0, 2048)`), packs `sigma‖4..7` from `[21008..21040)` into
      `[25040..25172)`.
    - `b184..b185`: invokes `2× keccak2<136, 0x1f>` (`SHAKE256` on `sigma‖4,5` and `sigma‖6,7`)
      and copies the `4 × 128` B outputs into `[23504..24016)`.
    - `b186..b211`: runs the 4-polynomial CBD2 + Forward NTT + Barrett loop into `eHat[0..3]` at
      `[2384..4432)` (`0x0950..0x1150`), exiting at `b212` with `[] regs` (matching
      `KyberKgV5DotSer.kyberKgV5_dotSer_ok` verbatim when `regs := []`). -/
public theorem kyberKgV5_noiseE_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {zetaPtr : BitVec 64} {dqZeta : Dfrac} {sigma stack0 : List (BitVec 8)}
    {regs : RegEnv} {F : SepProp}
    (hMemset : KyberKgMemset2048Ok envCtx)
    (hKeccak : KyberKgKeccak136_1fOk envCtx)
    (hAb : (ab 0).toNat + 25440 ≤ 2 ^ 64)
    (hLen0 : stack0.length = 25440)
    (hSigLen : sigma.length = 32)
    (hSig : (stack0.drop 21008).take 32 = sigma)
    (hCsts : kyberKgCbd2CstSlotsInStack stack0)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 25440 →
      (∀ idx, idx < 25440 → ¬ kyberKgNoiseEWritten idx → stack'[idx]? = stack0[idx]?) →
      (∀ i : Fin 4, (stack'.drop (2384 + 512 * i.val)).take 512 =
        poly32Bytes (PolyVec128 (kyberKgEHat16 sigma i))) →
      Vec4Represents 1664 (kyberKgEHat16 sigma) ((sampleVecCbd2 4 sigma 4).map polyNtt) →
      (ptsTo (ab 0) .full stack' ∗ ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
          post tailPost 212 [] regs) :
    (ptsTo (ab 0) .full stack0 ∗ ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
        post tailPost 183
        [.int .w64 zetaPtr, .int .w64 (ab 0 + 25040#64), .int .w64 (ab 0 + 25504#64)] regs :=
  kyberKgV5_b183_to_b186_ok hMemset hKeccak hAb hLen0 hSigLen hSig
    (F := ptsTo zetaPtr dqZeta zetaAtom.bytes ∗ F)
    fun _stackP hLenP hPresP hShaP =>
      kyberKgV5_b186_to_b212_ok hLenP (csts_preserved hCsts hPresP) hShaP
        fun stack' hLen' hPres' hEHat' =>
          hCont stack' hLen'
            (fun idx hLt hNW => (hPres' idx hLt hNW).trans (hPresP idx hLt hNW))
            hEHat' (kyberKgEHat16_spec hSigLen)

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKgV5NoiseE
