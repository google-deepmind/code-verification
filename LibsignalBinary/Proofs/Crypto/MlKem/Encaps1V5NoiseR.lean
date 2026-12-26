/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import GeneratedLean.VDec.MlKemV5Encaps1DecompShards.Meta -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Hash.Keccak
public import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
import ProofLib.Arm64.Sep.Tactics
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdPure
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1V5Prologue
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs

/-!
# ProofLib V5 Phase 3 for `mlkem768::incremental::encapsulate1_serialized` (`b143..b172` -> `b173`)

Steps `mlkemV5Encaps1_l1` under `keptAllocaPlan 16896` from block `143` (entry param
`[.int .w64 (ab 0 + 16960#64)]`) to block `173` (exit param `[.int .w64 (envCtx.symAddr 30)]`):
- `b143`: zeroes `ct1` (`[0x2cd0..0x3090)`, `960` B) and `rHat[0..2]` (`[0x30c0..0x36c0)`,
  `1536` B) via external `memset` (`sym 1, ccId 1`), spills `coins` to `[0x3090..0x30b0)`, builds
  `coins‖0`, `coins‖1`, `coins‖2` at `[0x3f70..0x3fd3)`, and begins zeroing PRF output buffers.
- `b144`: finishes zeroing PRF outputs, runs `2× keccak2<136, 0x1f>` (`sym 7, ccId 2`) for
  `SHAKE-256(coins‖0, coins‖1)` and `SHAKE-256(coins‖2, coins‖2)`, then begins copying PRF outputs
  and `.rodata` shuffle constants onto the stack.
- `b145..b146`: finishes copying `prf0 ++ prf1 ++ prf2` to `[0x8b0..0xa30)`, `cbd2CstSlots` to
  `[0x750..0x8b0)`, and stage-4/2 zeta shuffle masks to `[0x5a0..0x5c0)`.
- `b147..b172`: pure Tier-1 `BufReaches` 3-polynomial loop (`i = 0, 1, 2`):
  - `b147..b153`: 2-half `CBD2` sampling (`neonCbd2Poly16 (prf i)`) into `[0x10d0..0x12d0)`.
  - `b154..b166`: Forward NTT binomial layer 7 + layers 6..3 (`hwFwdStages1To5Vecs`).
  - `b167..b168`: Forward NTT layer 4 loop (`16` iterations, `hwFwdLayer4Pair`).
  - `b169`: Forward NTT layer 2 loop (`16` iterations, `hwFwdLayer2Pair`).
  - `b170..b172`: Barrett reduction (`hwStage8Barrett`) and store into `rHat[i]` at
    `[0x30c0 + 512*i .. 0x30c0 + 512*(i+1))`, exiting to `b173 [.int .w64 (envCtx.symAddr 30)]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1V5NoiseR

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AsmCore (word32OfBytesLE word64OfBytesLE word128OfBytesLE)
open AtomSep (Dfrac SepProp Entails emp ptsTo ptsTo_append ptsToUninit ptsToUninit_split)
open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open CryptoGames.SHA3 (shake256List)
open GeneratedLean.VDec.MlKemV5Encaps1Decomp (mlkemV5Encaps1_l1)
open LibsignalBinary.Generated.Crypto (
  libcrux_ml_kem_cst16_off30Atom libcrux_ml_kem_cst16_off40Atom libcrux_ml_kem_cst16_off50Atom
  libcrux_ml_kem_cst16_off60Atom libcrux_ml_kem_cst16_off70Atom libcrux_ml_kem_cst16_off80Atom
  libcrux_ml_kem_cst16_off90Atom libcrux_ml_kem_cst16_offa0Atom libcrux_ml_kem_cst16_offb0Atom
  libcrux_ml_kem_cst16_offc0Atom libcrux_ml_kem_cst16_offd0Atom libcrux_ml_kem_cst16_offe0Atom
  libcrux_ml_kem_cst16_offf0Atom libcrux_ml_kem_cst16_off100Atom libcrux_ml_kem_cst16_off110Atom
  libcrux_ml_kem_cst16_off120Atom libcrux_ml_kem_cst16_off130Atom libcrux_ml_kem_cst16_off140Atom
  libcrux_ml_kem_cst16_off150Atom libcrux_ml_kem_cst16_off160Atom libcrux_ml_kem_cst16_off170Atom
  libcrux_ml_kem_cst16_off180Atom libcrux_ml_kem_cst16_off190Atom libcrux_ml_kem_cst16_off1a0Atom
  libcrux_ml_kem_cst16_off3d0Atom libcrux_ml_kem_cst16_off3e0Atom
  libcrux_ml_kem_cst16_off460Atom libcrux_ml_kem_cst16_off470Atom libcrux_ml_kem_cst16_off480Atom
  libcrux_ml_kem_cst16_off490Atom libcrux_ml_kem_cst16_off4a0Atom libcrux_ml_kem_cst16_off4b0Atom
  libcrux_ml_kem_cst16_off4c0Atom libcrux_ml_kem_cst16_off4d0Atom libcrux_ml_kem_cst16_off4e0Atom
  libcrux_ml_kem_cst16_off4f0Atom libcrux_ml_kem_cst16_off500Atom libcrux_ml_kem_cst16_off510Atom
  libcrux_ml_kem_cst16_off520Atom libcrux_ml_kem_cst16_off530Atom libcrux_ml_kem_cst16_off540Atom
  libcrux_ml_kem_cst16_off550Atom libcrux_ml_kem_cst16_off560Atom libcrux_ml_kem_cst16_off570Atom
  libcrux_ml_kem_cst16_off580Atom libcrux_ml_kem_cst16_off590Atom libcrux_ml_kem_cst16_off5a0Atom
  libcrux_ml_kem_cst16_off5b0Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (
  SymVal SymBuf SymBuf.Matches SymBufsMatch
  symBufsMatch_nil symBufsMatch_cons symBufsMatch_cons_elim symBases symBases_agree
  lookupNat symEnvGet stepMlKemOpsFast stepBlockBrFast runBrChain
  keptAllocaPlan bufReaches_keptAllocaPlan
  bufFuncMReaches_of_stepMlKemOpsFast envGetList_map_symVal
  bufReaches_br_of_stepMlKemOpsFast bufReaches_condBr_of_stepMlKemOpsFast
  bufReaches_runBrChain arm64WpFuncM_of_stepMlKemOpsFast
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (poly16VecBytes vecs128Bytes zetaAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase (dfracHalve ptsTo_dfracHalve)
open CryptoGames.MLKEM (Poly zeroPoly polyNtt samplePolyCbd2 sampleVecCbd2)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (Poly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  PolyVec128 dup8x16 lane32 lane64
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdMla8h simdSqdmulh8h simdSshr8h simdUshr8h
  simdZip1_8h simdZip2_8h simdTrn1_8h simdTrn2_8h simdUzp1_8h simdUzp2_8h
  simdTbl16b
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  simdAdd4s simdShl4s simdUshr4s
  simdTbl2_16b simdAddhn4h simdAddhn2_8h simdIns32 simdIns64
)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4 (simdDeinterleave4_16b)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (
  neonPolyNttBinomial16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (shake256List_length)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdPure (
  binomNtt_cbd2_spec sampleVecCbd2_sHat_getD
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure (
  hwGatherU32x4 hwCbd2PartA hwCbd2PartA_eq hwCbd2Row hwTranspose8x8 hwCbd2PartB
  hwCbd2OutVec hwCbd2OutVec_eq hwCbd2Full_eq_polyVec128
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure (
  Vec32 hwMontMulTwisted8h hwBarrett8h hwBarrett8h_eq hwStage8Barrett
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure (
  hwMontMulFwd8h hwMontMulFwd8h_eq
  hwZetaTblFwd4 hwFwdLayer4Pair hwFwdLayer4Pair_eq
  hwZetaTblFwd2 hwFwdLayer2Pair hwFwdLayer2Pair_eq
  hwFwdStage1 hwFwdStage2 hwFwdStage3 hwFwdStage4 hwFwdStage5 hwFwdStages1To5Vecs
  hwFwdNttBinomialFull_polyVec128 neonPolyNttBinomial16_cbd2_spec
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure (
  simdBarrett_mla_lit_eq
)

/-! ## 1. Public External Call Contracts, Rodata Context, & Pure Mathematical Spec -/

/-- External `memset` contract at `(sym := 1, ccId := 1)` for 960-byte full-ownership zeroing
    of `ct1` at `ab 0 + 0x2cd0`. -/
@[expose] def Encaps1Memset960Ok (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (oldBs : List (BitVec 8)),
    oldBs.length = 960 →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 1 1 spec ∧
      (∀ dst : BitVec 64,
        dst.toNat + 960 ≤ 2 ^ 64 →
        ptsTo dst .full oldBs ⊢
          spec.pre [.int .w64 dst, .int .w64 0#64, .int .w64 960#64]) ∧
      (∀ dst : BitVec 64, ∀ rets : List Val,
        spec.post [.int .w64 dst, .int .w64 0#64, .int .w64 960#64] rets ⊢
          ptsTo dst .full (List.replicate 960 0#8) ∗ ⌜∃ rv, rets = [rv]⌝)

/-- External `memset` contract at `(sym := 1, ccId := 1)` for 1536-byte full-ownership zeroing
    of `rHat[0..2]` at `ab 0 + 0x30c0`. -/
@[expose] def Encaps1Memset1536Ok (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (oldBs : List (BitVec 8)),
    oldBs.length = 1536 →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 1 1 spec ∧
      (∀ dst : BitVec 64,
        dst.toNat + 1536 ≤ 2 ^ 64 →
        ptsTo dst .full oldBs ⊢
          spec.pre [.int .w64 dst, .int .w64 0#64, .int .w64 1536#64]) ∧
      (∀ dst : BitVec 64, ∀ rets : List Val,
        spec.post [.int .w64 dst, .int .w64 0#64, .int .w64 1536#64] rets ⊢
          ptsTo dst .full (List.replicate 1536 0#8) ∗ ⌜∃ rv, rets = [rv]⌝)

/-- External `keccak2<136, 0x1f>` (`SHAKE-256`) two-lane contract at `(sym := 7, ccId := 2)`
    for 33-byte PRF inputs and initialized 128-byte output buffers, parameterized by input
    fractions `dq0 dq1` so it covers both distinct (`coins‖0, coins‖1` at `.full`) and aliased
    (`coins‖2, coins‖2` via `dfracHalve .full`) calls (matching `Encaps1V5NoiseE.Encaps1Keccak136_1fOk`). -/
@[expose] def Encaps1Keccak136_1fOk (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (dq0 dq1 : Dfrac) (p0 p1 : BitVec 64) (msg0 msg1 oldOut0 oldOut1 : List (BitVec 8)),
    msg0.length = 33 → msg1.length = 33 →
    oldOut0.length = 128 → oldOut1.length = 128 →
    p0.toNat + 33 ≤ 2 ^ 64 → p1.toNat + 33 ≤ 2 ^ 64 →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 7 2 spec ∧
      (∀ descPtr out0Ptr out1Ptr : BitVec 64,
        descPtr.toNat + 32 ≤ 2 ^ 64 →
        out0Ptr.toNat + 128 ≤ 2 ^ 64 →
        out1Ptr.toNat + 128 ≤ 2 ^ 64 →
        (ptsTo descPtr .full (leBytes64 p0 ++ leBytes64 33#64 ++ leBytes64 p1 ++ leBytes64 33#64) ∗
          ptsTo p0 dq0 msg0 ∗
          ptsTo p1 dq1 msg1 ∗
          ptsTo out0Ptr .full oldOut0 ∗
          ptsTo out1Ptr .full oldOut1) ⊢
          spec.pre [.int .w64 descPtr, .int .w64 out0Ptr, .int .w64 128#64,
            .int .w64 out1Ptr, .int .w64 128#64]) ∧
      (∀ descPtr out0Ptr out1Ptr : BitVec 64, ∀ rets : List Val,
        spec.post [.int .w64 descPtr, .int .w64 out0Ptr, .int .w64 128#64,
            .int .w64 out1Ptr, .int .w64 128#64] rets ⊢
          ptsTo descPtr .full (leBytes64 p0 ++ leBytes64 33#64 ++ leBytes64 p1 ++ leBytes64 33#64) ∗
          ptsTo p0 dq0 msg0 ∗
          ptsTo p1 dq1 msg1 ∗
          ptsTo out0Ptr .full (shake256List 128 msg0) ∗
          ptsTo out1Ptr .full (shake256List 128 msg1) ∗
          ⌜∃ rv, rets = [rv]⌝)

/-- Persistent `.rodata` atoms (`sym 8..32`: `cst16_off30..off1a0` and `zetaAtom`) read during
    Phase 3 (`b144..b172`). -/
@[expose] def Encaps1Phase3RoCtx (envCtx : Arm64EnvCtx) : SepProp :=
  ptsTo (envCtx.symAddr 8) .discarded libcrux_ml_kem_cst16_off70Atom.bytes ∗
  ptsTo (envCtx.symAddr 9) .discarded libcrux_ml_kem_cst16_offc0Atom.bytes ∗
  ptsTo (envCtx.symAddr 10) .discarded libcrux_ml_kem_cst16_offe0Atom.bytes ∗
  ptsTo (envCtx.symAddr 11) .discarded libcrux_ml_kem_cst16_offf0Atom.bytes ∗
  ptsTo (envCtx.symAddr 12) .discarded libcrux_ml_kem_cst16_off100Atom.bytes ∗
  ptsTo (envCtx.symAddr 13) .discarded libcrux_ml_kem_cst16_off110Atom.bytes ∗
  ptsTo (envCtx.symAddr 14) .discarded libcrux_ml_kem_cst16_off120Atom.bytes ∗
  ptsTo (envCtx.symAddr 15) .discarded libcrux_ml_kem_cst16_off130Atom.bytes ∗
  ptsTo (envCtx.symAddr 16) .discarded libcrux_ml_kem_cst16_off140Atom.bytes ∗
  ptsTo (envCtx.symAddr 17) .discarded libcrux_ml_kem_cst16_off150Atom.bytes ∗
  ptsTo (envCtx.symAddr 18) .discarded libcrux_ml_kem_cst16_off30Atom.bytes ∗
  ptsTo (envCtx.symAddr 19) .discarded libcrux_ml_kem_cst16_off160Atom.bytes ∗
  ptsTo (envCtx.symAddr 20) .discarded libcrux_ml_kem_cst16_off40Atom.bytes ∗
  ptsTo (envCtx.symAddr 21) .discarded libcrux_ml_kem_cst16_off170Atom.bytes ∗
  ptsTo (envCtx.symAddr 22) .discarded libcrux_ml_kem_cst16_off50Atom.bytes ∗
  ptsTo (envCtx.symAddr 23) .discarded libcrux_ml_kem_cst16_off180Atom.bytes ∗
  ptsTo (envCtx.symAddr 24) .discarded libcrux_ml_kem_cst16_off60Atom.bytes ∗
  ptsTo (envCtx.symAddr 25) .discarded libcrux_ml_kem_cst16_off80Atom.bytes ∗
  ptsTo (envCtx.symAddr 26) .discarded libcrux_ml_kem_cst16_off90Atom.bytes ∗
  ptsTo (envCtx.symAddr 27) .discarded libcrux_ml_kem_cst16_offa0Atom.bytes ∗
  ptsTo (envCtx.symAddr 28) .discarded libcrux_ml_kem_cst16_offb0Atom.bytes ∗
  ptsTo (envCtx.symAddr 29) .discarded libcrux_ml_kem_cst16_offd0Atom.bytes ∗
  ptsTo (envCtx.symAddr 30) .discarded zetaAtom.bytes ∗
  ptsTo (envCtx.symAddr 31) .discarded libcrux_ml_kem_cst16_off190Atom.bytes ∗
  ptsTo (envCtx.symAddr 32) .discarded libcrux_ml_kem_cst16_off1a0Atom.bytes

/-- Exact 352-byte payload of the 22 `.rodata` CBD2 shuffle constants spilled to
    `alloca 0 + [0x750..0x8b0)` during Phase 3 and reused by Phase 4 (`e1`, `e2`). -/
@[expose] def cbd2CstSlotsBytes : List (BitVec 8) :=
  libcrux_ml_kem_cst16_off180Atom.bytes ++
  libcrux_ml_kem_cst16_off170Atom.bytes ++
  libcrux_ml_kem_cst16_off160Atom.bytes ++
  libcrux_ml_kem_cst16_off150Atom.bytes ++
  libcrux_ml_kem_cst16_off140Atom.bytes ++
  libcrux_ml_kem_cst16_off130Atom.bytes ++
  libcrux_ml_kem_cst16_off120Atom.bytes ++
  libcrux_ml_kem_cst16_off110Atom.bytes ++
  libcrux_ml_kem_cst16_off100Atom.bytes ++
  libcrux_ml_kem_cst16_offf0Atom.bytes ++
  libcrux_ml_kem_cst16_offe0Atom.bytes ++
  libcrux_ml_kem_cst16_offd0Atom.bytes ++
  libcrux_ml_kem_cst16_offc0Atom.bytes ++
  libcrux_ml_kem_cst16_offb0Atom.bytes ++
  libcrux_ml_kem_cst16_offa0Atom.bytes ++
  libcrux_ml_kem_cst16_off70Atom.bytes ++
  libcrux_ml_kem_cst16_off60Atom.bytes ++
  libcrux_ml_kem_cst16_off50Atom.bytes ++
  libcrux_ml_kem_cst16_off40Atom.bytes ++
  libcrux_ml_kem_cst16_off30Atom.bytes ++
  libcrux_ml_kem_cst16_off90Atom.bytes ++
  libcrux_ml_kem_cst16_off80Atom.bytes

/-- Pure `Poly16` computed by Phase 3 for polynomial `i : Fin 3` of `rHat = NTT(CBD2(PRF(coins, i)))`. -/
@[expose] def encaps1Phase3RHat (coins : List (BitVec 8)) (i : Fin 3) : Poly16 :=
  neonPolyNttBinomial16 (neonCbd2Poly16 (shake256List 128 (coins ++ [BitVec.ofNat 8 i.val])))

/-- Functional correctness and `[-1664, 1664]` bound for `encaps1Phase3RHat coins i`. -/
theorem encaps1Phase3RHat_spec {coins : List (BitVec 8)} (hCoins : coins.length = 32) (i : Fin 3) :
    (encaps1Phase3RHat coins i).size = 256 ∧
    PolyBounded16 1664 (encaps1Phase3RHat coins i) ∧
    PolyRepresents (encaps1Phase3RHat coins i)
      (((sampleVecCbd2 3 coins 0).map polyNtt).getD i.val zeroPoly) := by
  have hS := sampleVecCbd2_sHat_getD hCoins
  have hLen : (shake256List 128 (coins ++ [BitVec.ofNat 8 i.val])).length = 128 :=
    shake256List_length 128 _
  have hSpec := binomNtt_cbd2_spec hLen
  fin_cases i
  · dsimp only [encaps1Phase3RHat] at hSpec ⊢
    rw [hS.1]
    exact ⟨by simp [FromSeedCbdPure.neonCbd2Poly16_size, FromSeedCbdPure.neonPolyNttBinomial16_size],
      hSpec.1, hSpec.2⟩
  · dsimp only [encaps1Phase3RHat] at hSpec ⊢
    rw [hS.2.1]
    exact ⟨by simp [FromSeedCbdPure.neonCbd2Poly16_size, FromSeedCbdPure.neonPolyNttBinomial16_size],
      hSpec.1, hSpec.2⟩
  · dsimp only [encaps1Phase3RHat] at hSpec ⊢
    rw [hS.2.2]
    exact ⟨by simp [FromSeedCbdPure.neonCbd2Poly16_size, FromSeedCbdPure.neonPolyNttBinomial16_size],
      hSpec.1, hSpec.2⟩

/-! ## 2. Rodata Constant Alignment with `Decaps768ReencNoise{Cbd,Ntt}Pure` -/

private theorem ro_eq_3d0 : libcrux_ml_kem_cst16_off190Atom.bytes = libcrux_ml_kem_cst16_off3d0Atom.bytes := by decide
private theorem ro_eq_3e0 : libcrux_ml_kem_cst16_off1a0Atom.bytes = libcrux_ml_kem_cst16_off3e0Atom.bytes := by decide
private theorem ro_eq_460 : libcrux_ml_kem_cst16_off30Atom.bytes = libcrux_ml_kem_cst16_off460Atom.bytes := by decide
private theorem ro_eq_470 : libcrux_ml_kem_cst16_off40Atom.bytes = libcrux_ml_kem_cst16_off470Atom.bytes := by decide
private theorem ro_eq_480 : libcrux_ml_kem_cst16_off50Atom.bytes = libcrux_ml_kem_cst16_off480Atom.bytes := by decide
private theorem ro_eq_490 : libcrux_ml_kem_cst16_off60Atom.bytes = libcrux_ml_kem_cst16_off490Atom.bytes := by decide
private theorem ro_eq_4a0 : libcrux_ml_kem_cst16_off70Atom.bytes = libcrux_ml_kem_cst16_off4a0Atom.bytes := by decide
private theorem ro_eq_4b0 : libcrux_ml_kem_cst16_off80Atom.bytes = libcrux_ml_kem_cst16_off4b0Atom.bytes := by decide
private theorem ro_eq_4c0 : libcrux_ml_kem_cst16_off90Atom.bytes = libcrux_ml_kem_cst16_off4c0Atom.bytes := by decide
private theorem ro_eq_4d0 : libcrux_ml_kem_cst16_offa0Atom.bytes = libcrux_ml_kem_cst16_off4d0Atom.bytes := by decide
private theorem ro_eq_4e0 : libcrux_ml_kem_cst16_offb0Atom.bytes = libcrux_ml_kem_cst16_off4e0Atom.bytes := by decide
private theorem ro_eq_4f0 : libcrux_ml_kem_cst16_offc0Atom.bytes = libcrux_ml_kem_cst16_off4f0Atom.bytes := by decide
private theorem ro_eq_500 : libcrux_ml_kem_cst16_offd0Atom.bytes = libcrux_ml_kem_cst16_off500Atom.bytes := by decide
private theorem ro_eq_510 : libcrux_ml_kem_cst16_offe0Atom.bytes = libcrux_ml_kem_cst16_off510Atom.bytes := by decide
private theorem ro_eq_520 : libcrux_ml_kem_cst16_offf0Atom.bytes = libcrux_ml_kem_cst16_off520Atom.bytes := by decide
private theorem ro_eq_530 : libcrux_ml_kem_cst16_off100Atom.bytes = libcrux_ml_kem_cst16_off530Atom.bytes := by decide
private theorem ro_eq_540 : libcrux_ml_kem_cst16_off110Atom.bytes = libcrux_ml_kem_cst16_off540Atom.bytes := by decide
private theorem ro_eq_550 : libcrux_ml_kem_cst16_off120Atom.bytes = libcrux_ml_kem_cst16_off550Atom.bytes := by decide
private theorem ro_eq_560 : libcrux_ml_kem_cst16_off130Atom.bytes = libcrux_ml_kem_cst16_off560Atom.bytes := by decide
private theorem ro_eq_570 : libcrux_ml_kem_cst16_off140Atom.bytes = libcrux_ml_kem_cst16_off570Atom.bytes := by decide
private theorem ro_eq_580 : libcrux_ml_kem_cst16_off150Atom.bytes = libcrux_ml_kem_cst16_off580Atom.bytes := by decide
private theorem ro_eq_590 : libcrux_ml_kem_cst16_off160Atom.bytes = libcrux_ml_kem_cst16_off590Atom.bytes := by decide
private theorem ro_eq_5a0 : libcrux_ml_kem_cst16_off170Atom.bytes = libcrux_ml_kem_cst16_off5a0Atom.bytes := by decide
private theorem ro_eq_5b0 : libcrux_ml_kem_cst16_off180Atom.bytes = libcrux_ml_kem_cst16_off5b0Atom.bytes := by decide

/-! ## 3. `SymBuf` Cache-Flush & Chunk Helpers -/

private def mergeCache16 (f : Nat → BitVec 128) (cache : List (Nat × BitVec 128)) (k : Nat) :
    BitVec 128 :=
  match lookupNat cache (16 * k) with
  | some v => v
  | none => f k

private theorem SymBuf.Matches.flushCache16
    {base : BitVec 64} {len : Nat} {dq : Dfrac} {f : Nat → BitVec 128}
    {cache : List (Nat × BitVec 128)} {c : BufCell}
    (h : SymBuf.Matches { base := base, len := len, dq := dq, chunk16 := some f, cache16 := cache } c) :
    SymBuf.Matches { base := base, len := len, dq := dq, chunk16 := some (mergeCache16 f cache) } c := by
  dsimp only [SymBuf.Matches] at h ⊢
  rcases h with ⟨bs, hCell, hLen, hBnd, _, hC16, _, hChunk⟩
  refine ⟨bs, hCell, hLen, hBnd, fun _ h => (by cases h), fun _ _ h => (by cases h),
    fun _ _ h => (by cases h), ?_⟩
  intro f' k hEq _ hLt
  cases hEq
  dsimp only [mergeCache16]
  cases hLk : lookupNat cache (16 * k) with
  | none => exact hChunk f k rfl hLk hLt
  | some v => exact (hC16 (16 * k) v hLk).2.2

private theorem SymBuf.Matches.rechunk16
    {base : BitVec 64} {len : Nat} {dq : Dfrac} {f g : Nat → BitVec 128} {c : BufCell}
    (h : SymBuf.Matches { base := base, len := len, dq := dq, chunk16 := some f } c)
    (hEq : ∀ k, 16 * k + 16 ≤ len → g k = f k) :
    SymBuf.Matches { base := base, len := len, dq := dq, chunk16 := some g } c := by
  dsimp only [SymBuf.Matches] at h ⊢
  rcases h with ⟨bs, hCell, hLen, hBnd, _, _, _, hChunk⟩
  refine ⟨bs, hCell, hLen, hBnd, fun _ h => (by cases h), fun _ _ h => (by cases h),
    fun _ _ h => (by cases h), ?_⟩
  intro g' k hG _ hLt
  cases hG
  rw [hEq k hLt]
  exact hChunk f k rfl rfl hLt

private theorem SymBuf.Matches.drop_cache8
    {base : BitVec 64} {len : Nat} {dq : Dfrac} {c8 : List (Nat × BitVec 64)} {c : BufCell}
    (h : SymBuf.Matches { base := base, len := len, dq := dq, cache8 := c8 } c) :
    SymBuf.Matches { base := base, len := len, dq := dq } c := by
  dsimp only [SymBuf.Matches] at h ⊢
  rcases h with ⟨bs, hCell, hLen, hBnd, _, _, _, _⟩
  exact ⟨bs, hCell, hLen, hBnd, fun _ h => (by cases h), fun _ _ h => (by cases h),
    fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩

private def loopSymMap (s : SymId) : Option SymVal :=
  if s == 30 then some (.ptr 2 0) else none

private def loopAllocaMap (slot : AllocaId) : Option SymVal :=
  if slot == 0 then some (.ptr 0 0) else none

private def loopBases (ab0 zetasPtr rHatPtr : BitVec 64) : Nat → BitVec 64
  | 0 => ab0
  | 1 => ab0 + 16888#64
  | 2 => zetasPtr
  | 3 => rHatPtr
  | _ => 0#64

private def mkLoopSbufs (ab0 zetasPtr rHatPtr : BitVec 64)
    (fWork fRHat : Nat → BitVec 128) : List SymBuf :=
  [ { base := ab0, len := 4816, dq := .full, chunk16 := some fWork },
    { base := ab0 + 16888#64, len := 8, dq := .full },
    { base := zetasPtr, len := 256, dq := .discarded, constBytes := some zetaAtom.bytes },
    { base := rHatPtr, len := 512, dq := .full, chunk16 := some fRHat } ]

private theorem mkLoopSbufs_bases (ab0 zetasPtr rHatPtr : BitVec 64)
    (fWork fRHat : Nat → BitVec 128) :
    ∀ idx sb, (mkLoopSbufs ab0 zetasPtr rHatPtr fWork fRHat)[idx]? = some sb →
      sb.base = loopBases ab0 zetasPtr rHatPtr idx := by
  intro idx sb h
  match idx with
  | 0 => simp [mkLoopSbufs] at h; rw [← h]; rfl
  | 1 => simp [mkLoopSbufs] at h; rw [← h]; rfl
  | 2 => simp [mkLoopSbufs] at h; rw [← h]; rfl
  | 3 => simp [mkLoopSbufs] at h; rw [← h]; rfl
  | n + 4 => simp [mkLoopSbufs] at h

private theorem loopBases_4_agree {ab0 zetasPtr rHatPtr : BitVec 64} {sb0 sb1 sb2 sb3 : SymBuf}
    (h0 : sb0.base = ab0) (h1 : sb1.base = ab0 + 16888#64)
    (h2 : sb2.base = zetasPtr) (h3 : sb3.base = rHatPtr) :
    ∀ idx sb, ([sb0, sb1, sb2, sb3] : List SymBuf)[idx]? = some sb →
      sb.base = loopBases ab0 zetasPtr rHatPtr idx := by
  intro idx sb h
  match idx with
  | 0 => simp at h; rw [← h, h0]; rfl
  | 1 => simp at h; rw [← h, h1]; rfl
  | 2 => simp at h; rw [← h, h2]; rfl
  | 3 => simp at h; rw [← h, h3]; rfl
  | n + 4 => simp at h

private theorem loopSymMap_ok (ab0 zetasPtr rHatPtr : BitVec 64) (symAddr : SymId → BitVec 64)
    (hSym30 : symAddr 30 = zetasPtr) :
    ∀ s sv, loopSymMap s = some sv →
      sv.eval (loopBases ab0 zetasPtr rHatPtr) = .int .w64 (symAddr s) := by
  intro s sv h
  unfold loopSymMap at h
  split at h
  · rename_i hs
    have hEq : s = 30 := beq_iff_eq.mp hs
    subst hEq; cases h; simp [SymVal.eval, loopBases, hSym30]
  · cases h

private theorem loopAllocaMap_ok (ab0 zetasPtr rHatPtr : BitVec 64) (ab : AllocaId → BitVec 64)
    (hAb0 : ab 0 = ab0) :
    ∀ slot sv, loopAllocaMap slot = some sv →
      sv.eval (loopBases ab0 zetasPtr rHatPtr) = .int .w64 (ab slot) := by
  intro slot sv h
  unfold loopAllocaMap at h
  split at h
  · rename_i hs
    have hEq : slot = 0 := beq_iff_eq.mp hs
    subst hEq; cases h; simp [SymVal.eval, loopBases, hAb0]
  · cases h

/-- Standard outer-loop `b147` symbolic arguments for polynomial `i : Nat`. -/
private def b147SArgs (prfPtr rHatPtr : BitVec 64) (i : Nat) : List SymVal :=
  [ .val (.int .w64 prfPtr), .val (.int .w64 64434#64), .val (.int .w64 63934#64),
    .val (.int .w64 21438#64), .val (.int .w64 39294#64), .ptr 1 72, .val (.int .w64 18426#64),
    .ptr 0 4304, .val (.int .w64 37463#64), .val (.int .w64 1017#64), .val (.int .w64 24313#64),
    .val (.int .w64 732#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64),
    .val (.int .w64 (rHatPtr + 16#64)), .ptr 2 0, .val (.int .w64 608#64),
    .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
    .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
    .val (.int .w64 20159#64), .val (.int .w64 (BitVec.ofNat 64 i)),
    .val (.int .w64 64855#64), .val (.int .w64 63994#64) ]

private def b167SArgs (prfPtr rHatPtr : BitVec 64) (i c : Nat) : List SymVal :=
  [ .val (.int .w64 (BitVec.ofNat 64 (4 * c))),
    .val (.int .w64 prfPtr), .val (.int .w64 64434#64), .val (.int .w64 63934#64),
    .val (.int .w64 21438#64), .val (.int .w64 39294#64), .ptr 1 72, .val (.int .w64 18426#64),
    .ptr 0 4304, .val (.int .w64 37463#64), .val (.int .w64 1017#64), .val (.int .w64 24313#64),
    .val (.int .w64 732#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64),
    .val (.int .w64 (rHatPtr + 16#64)), .ptr 2 0, .val (.int .w64 608#64),
    .val (.v128 (word128OfBytesLE libcrux_ml_kem_cst16_off190Atom.bytes 0)),
    .val (.v128 (dup8x16 0x0d01#16)), .ptr 3 (16 + 32 * c),
    .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
    .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
    .val (.int .w64 20159#64), .val (.int .w64 (BitVec.ofNat 64 (i + 1))),
    .ptr 3 0, .val (.int .w64 64855#64), .val (.int .w64 63994#64) ]

private def b168SArgs (prfPtr rHatPtr : BitVec 64) (i : Nat) : List SymVal :=
  [ .val (.int .w64 prfPtr), .val (.int .w64 64434#64), .val (.int .w64 63934#64),
    .val (.int .w64 21438#64), .val (.int .w64 39294#64), .ptr 1 72, .val (.int .w64 18426#64),
    .ptr 0 4304, .val (.int .w64 37463#64), .val (.int .w64 1017#64), .val (.int .w64 24313#64),
    .val (.int .w64 732#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64),
    .val (.int .w64 (rHatPtr + 16#64)), .ptr 2 0, .val (.int .w64 608#64),
    .val (.v128 (dup8x16 0x0d01#16)), .val (.v128 (dup8x16 62209#16)),
    .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
    .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
    .val (.int .w64 20159#64), .val (.int .w64 (BitVec.ofNat 64 (i + 1))),
    .ptr 3 0, .val (.int .w64 64855#64), .val (.int .w64 63994#64) ]

private def b169SArgs (prfPtr rHatPtr : BitVec 64) (i c : Nat) : List SymVal :=
  [ .ptr 3 (16 + 32 * c),
    .val (.int .w64 prfPtr), .val (.int .w64 64434#64), .val (.int .w64 63934#64),
    .val (.int .w64 21438#64), .val (.int .w64 39294#64), .ptr 1 72, .val (.int .w64 18426#64),
    .ptr 0 4304, .val (.int .w64 37463#64), .val (.int .w64 1017#64), .val (.int .w64 24313#64),
    .val (.int .w64 732#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64),
    .val (.int .w64 (rHatPtr + 16#64)), .ptr 2 0, .val (.int .w64 608#64),
    .val (.v128 (dup8x16 0x0d01#16)), .val (.int .w64 (BitVec.ofNat 64 (8 * c))),
    .val (.v128 (dup8x16 62209#16)),
    .val (.v128 (word128OfBytesLE libcrux_ml_kem_cst16_off1a0Atom.bytes 0)),
    .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
    .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
    .val (.int .w64 20159#64), .val (.int .w64 (BitVec.ofNat 64 (i + 1))),
    .ptr 3 0, .val (.int .w64 64855#64), .val (.int .w64 63994#64) ]

private def b170SArgs (prfPtr rHatPtr : BitVec 64) (i : Nat) : List SymVal :=
  [ .val (.int .w64 prfPtr), .val (.int .w64 64434#64), .val (.int .w64 63934#64),
    .val (.int .w64 21438#64), .val (.int .w64 39294#64), .ptr 1 72, .val (.int .w64 18426#64),
    .ptr 0 4304, .val (.int .w64 37463#64), .val (.int .w64 1017#64), .val (.int .w64 24313#64),
    .val (.int .w64 732#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64),
    .val (.int .w64 (rHatPtr + 16#64)), .ptr 2 0, .val (.int .w64 608#64),
    .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
    .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
    .val (.int .w64 20159#64), .val (.int .w64 (BitVec.ofNat 64 (i + 1))),
    .ptr 3 0, .val (.int .w64 64855#64), .val (.int .w64 63994#64) ]

/-! ## 4. Piece A (`b170..b172`): Barrett Reduction & Outer-Loop Branch (Single `i`-Generic Proof!) -/

private def setVec32 (f : Nat → BitVec 128) (baseK : Nat) (v : Fin 32 → BitVec 128) (k : Nat) :
    BitVec 128 :=
  if h : baseK ≤ k ∧ k < baseK + 32 then v ⟨k - baseK, by omega⟩ else f k

private def setPair16 (f : Nat → BitVec 128) (k0 : Nat) (vLo vHi : BitVec 128) (k : Nat) :
    BitVec 128 :=
  if k == k0 then vLo else if k == k0 + 1 then vHi else f k

private theorem symBufsMatch_flush3
    {ab0 zetasPtr rHatPtr : BitVec 64} {fWork fRHat gRHat : Nat → BitVec 128}
    {cache : List (Nat × BitVec 128)} {m : BufMem}
    (h : SymBufsMatch
      [ { base := ab0, len := 4816, dq := .full, chunk16 := some fWork },
        { base := ab0 + 16888#64, len := 8, dq := .full },
        { base := zetasPtr, len := 256, dq := .discarded, constBytes := some zetaAtom.bytes },
        { base := rHatPtr, len := 512, dq := .full, chunk16 := some fRHat, cache16 := cache } ] m)
    (hEq : ∀ k, 16 * k + 16 ≤ 512 → gRHat k = mergeCache16 fRHat cache k) :
    SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr fWork gRHat) m := by
  rcases symBufsMatch_cons_elim h with ⟨c0, m1, rfl, h0, h1⟩
  rcases symBufsMatch_cons_elim h1 with ⟨c1, m2, rfl, h1', h2⟩
  rcases symBufsMatch_cons_elim h2 with ⟨c2, m3, rfl, h2', h3⟩
  rcases symBufsMatch_cons_elim h3 with ⟨c3, m4, rfl, h3', h4⟩
  exact symBufsMatch_cons h0 (symBufsMatch_cons h1' (symBufsMatch_cons h2'
    (symBufsMatch_cons (SymBuf.Matches.rechunk16 (SymBuf.Matches.flushCache16 h3') hEq) h4)))

private theorem symBufsMatch_flush0
    {ab0 zetasPtr rHatPtr : BitVec 64} {fWork gWork fRHat : Nat → BitVec 128}
    {cache : List (Nat × BitVec 128)} {m : BufMem}
    (h : SymBufsMatch
      [ { base := ab0, len := 4816, dq := .full, chunk16 := some fWork, cache16 := cache },
        { base := ab0 + 16888#64, len := 8, dq := .full },
        { base := zetasPtr, len := 256, dq := .discarded, constBytes := some zetaAtom.bytes },
        { base := rHatPtr, len := 512, dq := .full, chunk16 := some fRHat } ] m)
    (hEq : ∀ k, 16 * k + 16 ≤ 4816 → gWork k = mergeCache16 fWork cache k) :
    SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr gWork fRHat) m := by
  rcases symBufsMatch_cons_elim h with ⟨c0, m1, rfl, h0, hRest⟩
  exact symBufsMatch_cons (SymBuf.Matches.rechunk16 (SymBuf.Matches.flushCache16 h0) hEq) hRest

private abbrev hwBarrett8hRaw (v : BitVec 128) : BitVec 128 :=
  simdMla8h v
    (simdSshr8h
      (simdAdd8h
        (simdSqdmulh8h v (dup8x16 20159#16))
        0x04000400040004000400040004000400#128) 11)
    0xf2fff2fff2fff2fff2fff2fff2fff2ff#128

private theorem hwBarrett8hRaw_eq (v : BitVec 128) : hwBarrett8hRaw v = hwBarrett8h v := by
  dsimp only [hwBarrett8hRaw]; rw [simdBarrett_mla_lit_eq, hwBarrett8h_eq]

private theorem hwStage8Barrett_get (v : Fin 32 → BitVec 128) (j : Fin 32) :
    (hwStage8Barrett (Vec32.ofFn v)).get j = hwBarrett8h (v j) := by
  fin_cases j <;> rfl

private def barrettCache16Aux (f : Nat → BitVec 128) : Nat → List (Nat × BitVec 128)
  | 0 => []
  | n + 1 => (16 * n, hwBarrett8hRaw (f n)) :: barrettCache16Aux f n

private theorem lookupNat_barrettCache16Aux (f : Nat → BitVec 128) (n k : Nat) :
    lookupNat (barrettCache16Aux f n) (16 * k) =
      if k < n then some (hwBarrett8hRaw (f k)) else none := by
  induction n with
  | zero => simp [barrettCache16Aux, lookupNat]
  | succ m ih =>
    dsimp only [barrettCache16Aux, lookupNat]
    by_cases hEq : m = k
    · subst hEq; simp
    · have hbf : Nat.beq (16 * m) (16 * k) = false := by
        cases hb : Nat.beq (16 * m) (16 * k)
        · rfl
        · have := Nat.eq_of_beq_eq_true hb; omega
      rw [hbf, ih]
      by_cases hLt : k < m
      · have hLt' : k < m + 1 := by omega
        simp [hLt, hLt']
      · have hGe' : ¬(k < m + 1) := by omega
        simp [hLt, hGe']

private theorem mergeCache16_barrett32 (f : Nat → BitVec 128) (k : Nat) (hk : 16 * k + 16 ≤ 512) :
    (hwStage8Barrett (Vec32.ofFn (fun j => f j.val))).get ⟨k % 32, Nat.mod_lt _ (by decide)⟩ =
      mergeCache16 f (barrettCache16Aux f 32) k := by
  dsimp only [mergeCache16]
  rw [lookupNat_barrettCache16Aux]
  have hLt : k < 32 := by omega
  rw [ite_eq_left hLt]
  let j : Fin 32 := ⟨k % 32, Nat.mod_lt _ (by decide)⟩
  have hMod : j.val = k := Nat.mod_eq_of_lt hLt
  rw [hwStage8Barrett_get (fun t : Fin 32 => f t.val) j, hMod, hwBarrett8hRaw_eq]

private theorem b172_cond_eq {i : Nat} (hi : i < 3) :
    (!(BitVec.ofNat 64 (i + 1) - 3#64 == 0#64)) = decide (i < 2) := by
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

private theorem bufReaches_args_eq
    {pfn : PromotedFn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop} {b : BlockId}
    {vs1 vs2 : List Val} {rs : RegEnv} {m : BufMem} {raw : BufRawSem}
    (hEq : vs1 = vs2) (h : BufReaches pfn symAddr ab tls Stop b vs2 rs m raw) :
    BufReaches pfn symAddr ab tls Stop b vs1 rs m raw :=
  hEq ▸ h

/-- Generic `b170..b172` Barrett reduction + store into `rHat[i]` (`buf 3`), proved ONCE for
    arbitrary `prfPtr`, `rHatPtr`, and `i < 3`. -/
private theorem b170_to_exit
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls ab0 zetasPtr prfPtr rHatPtr : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {m : BufMem}
    (hSym30 : symAddr 30 = zetasPtr) (hAb0 : ab 0 = ab0)
    (i : Nat) (hi : i < 3) (fWork fRHat : Nat → BitVec 128)
    (hMatch : SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr fWork fRHat) m)
    (hNext : ∀ m',
      SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr fWork
        (fun k => (hwStage8Barrett (Vec32.ofFn (fun j => fRHat j.val))).get
          ⟨k % 32, Nat.mod_lt _ (by decide)⟩)) m' →
      if i < 2 then
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 147
          ((b147SArgs (prfPtr + 128#64) (rHatPtr + 512#64) (i + 1)).map
            (SymVal.eval (loopBases ab0 zetasPtr rHatPtr))) rs m' arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 173
          ([.int .w64 zetasPtr]) rs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 170
      ((b170SArgs prfPtr rHatPtr i).map (SymVal.eval (loopBases ab0 zetasPtr rHatPtr)))
      rs m arm64BufRawSem := by
  refine bufReaches_runBrChain (bases := loopBases ab0 zetasPtr rHatPtr) (symMap := loopSymMap)
    (allocaMap := loopAllocaMap) 2
    (sbufsEnd :=
      [ { base := ab0, len := 4816, dq := .full, chunk16 := some fWork },
        { base := ab0 + 16888#64, len := 8, dq := .full },
        { base := zetasPtr, len := 256, dq := .discarded, constBytes := some zetaAtom.bytes },
        { base := rHatPtr, len := 512, dq := .full, chunk16 := some fRHat,
          cache16 := barrettCache16Aux fRHat 22 } ])
    (mkLoopSbufs_bases ab0 zetasPtr rHatPtr fWork fRHat)
    (loopSymMap_ok ab0 zetasPtr rHatPtr symAddr hSym30)
    (loopAllocaMap_ok ab0 zetasPtr rHatPtr ab hAb0)
    rfl hMatch ?_
  intro m1 hM1
  refine bufReaches_condBr_of_stepMlKemOpsFast (bases := loopBases ab0 zetasPtr rHatPtr)
    (symMap := loopSymMap) (allocaMap := loopAllocaMap) (cond := decide (i < 2))
    (sbufs' :=
      [ { base := ab0, len := 4816, dq := .full, chunk16 := some fWork },
        { base := ab0 + 16888#64, len := 8, dq := .full },
        { base := zetasPtr, len := 256, dq := .discarded, constBytes := some zetaAtom.bytes },
        { base := rHatPtr, len := 512, dq := .full, chunk16 := some fRHat,
          cache16 := barrettCache16Aux fRHat 32 } ])
    rfl rfl (loopBases_4_agree rfl rfl rfl rfl)
    (loopSymMap_ok ab0 zetasPtr rHatPtr symAddr hSym30)
    (loopAllocaMap_ok ab0 zetasPtr rHatPtr ab hAb0)
    rfl (by dsimp only [SymVal.eval]; exact congrArg Val.bool (b172_cond_eq hi)) hM1 ?_
  intro m2 hM2
  have hM2' := symBufsMatch_flush3 hM2 fun k hk => mergeCache16_barrett32 fRHat k hk
  have hN := hNext m2 hM2'
  by_cases hLt : i < 2
  · simp only [hLt, ite_true] at hN
    rw [decide_eq_true hLt]; dsimp only [ite_true]
    refine bufReaches_args_eq ?_ hN
    have hR : rHatPtr + 16#64 + 512#64 = rHatPtr + 512#64 + 16#64 := by bv_solve
    simp only [b147SArgs, List.map, List.cons.injEq, and_true]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      congrArg (Val.int .w64) hR,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      congrArg (Val.int .w64) BitVec.zero_or,
      rfl, rfl⟩
  · simp only [hLt, ite_false] at hN
    rw [decide_eq_false hLt]; dsimp only [ite_false]
    exact hN

/-! ## 5. Pieces B & C (`b167..b169`: Forward NTT Layers 4 & 2) -/

private theorem mergeCache16_pair (f : Nat → BitVec 128) (c : Nat) (vLo vHi : BitVec 128) (k : Nat) :
    setPair16 f (2 * c) vLo vHi k =
      mergeCache16 f [(32 * c + 16, vHi), (32 * c, vLo)] k := by
  dsimp only [setPair16, mergeCache16, lookupNat]
  by_cases h1 : k = 2 * c
  · subst h1
    have hne : Nat.beq (32 * c + 16) (16 * (2 * c)) = false := by
      cases hb : Nat.beq (32 * c + 16) (16 * (2 * c))
      · rfl
      · have := Nat.eq_of_beq_eq_true hb; omega
    have heq : Nat.beq (32 * c) (16 * (2 * c)) = true := by
      rw [show 16 * (2 * c) = 32 * c by omega]; exact Nat.beq_refl _
    simp [hne, heq]
  · by_cases h2 : k = 2 * c + 1
    · subst h2
      have hne1 : (2 * c + 1 == 2 * c) = false := by
        cases hb : (2 * c + 1 == 2 * c)
        · rfl
        · have := beq_iff_eq.mp hb; omega
      have heq : Nat.beq (32 * c + 16) (16 * (2 * c + 1)) = true := by
        rw [show 16 * (2 * c + 1) = 32 * c + 16 by omega]; exact Nat.beq_refl _
      simp [hne1, heq]
    · have hne1 : (k == 2 * c) = false := beq_false_of_ne h1
      have hne2 : (k == 2 * c + 1) = false := beq_false_of_ne h2
      have hb1 : Nat.beq (32 * c + 16) (16 * k) = false := by
        cases hb : Nat.beq (32 * c + 16) (16 * k)
        · rfl
        · have := Nat.eq_of_beq_eq_true hb; omega
      have hb2 : Nat.beq (32 * c) (16 * k) = false := by
        cases hb : Nat.beq (32 * c) (16 * k)
        · rfl
        · have := Nat.eq_of_beq_eq_true hb; omega
      simp [hne1, hne2, hb1, hb2]

private theorem bvInsertBits_64_64_or_self (a b : BitVec 128) :
    bvInsertBits 64 64 (a ||| a) b =
      LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns64 a 1
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 b 0) := by
  unfold bvInsertBits LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns64
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64
  bv_solve

private abbrev hwFwdLayer4PairRaw (vLo vHi zTbl : BitVec 128) : BitVec 128 × BitVec 128 :=
  let a := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdZip1_2d vLo vHi
  let b := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdZip2_2d vLo vHi
  let t := hwMontMulFwd8h b zTbl
  let a' := simdAdd8h t a
  let b' := simdSub8h a t
  (bvInsertBits 64 64 (a' ||| a') b',
   LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdZip2_2d a' b')

private theorem hwFwdLayer4PairRaw_eq (vLo vHi zTbl : BitVec 128) :
    hwFwdLayer4PairRaw vLo vHi zTbl = hwFwdLayer4Pair vLo vHi zTbl := by
  dsimp only [hwFwdLayer4PairRaw, hwFwdLayer4Pair]
  rw [bvInsertBits_64_64_or_self]

private theorem b169_step
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls ab0 zetasPtr prfPtr rHatPtr : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {m : BufMem}
    (hSym30 : symAddr 30 = zetasPtr) (hAb0 : ab 0 = ab0)
    (i c : Nat) (hc : c < 16) (fWork fRHat : Nat → BitVec 128)
    (hMatch : SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr fWork fRHat) m)
    (hNext : ∀ m',
      let pair := hwFwdLayer2Pair (fRHat (2 * c)) (fRHat (2 * c + 1)) (hwZetaTblFwd2 c)
      SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr fWork
        (setPair16 fRHat (2 * c) pair.1 pair.2)) m' →
      if c + 1 < 16 then
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 169
          ((b169SArgs prfPtr rHatPtr i (c + 1)).map (SymVal.eval (loopBases ab0 zetasPtr rHatPtr)))
          rs m' arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 170
          ((b170SArgs prfPtr rHatPtr i).map (SymVal.eval (loopBases ab0 zetasPtr rHatPtr)))
          rs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 169
      ((b169SArgs prfPtr rHatPtr i c).map (SymVal.eval (loopBases ab0 zetasPtr rHatPtr)))
      rs m arm64BufRawSem := by
  have hMain : ∀ (k : Fin 16),
      (∀ m',
        let pair := hwFwdLayer2Pair (fRHat (2 * k.val)) (fRHat (2 * k.val + 1)) (hwZetaTblFwd2 k.val)
        SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr fWork
          (setPair16 fRHat (2 * k.val) pair.1 pair.2)) m' →
        if k.val + 1 < 16 then
          BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 169
            ((b169SArgs prfPtr rHatPtr i (k.val + 1)).map (SymVal.eval (loopBases ab0 zetasPtr rHatPtr)))
            rs m' arm64BufRawSem
        else
          BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 170
            ((b170SArgs prfPtr rHatPtr i).map (SymVal.eval (loopBases ab0 zetasPtr rHatPtr)))
            rs m' arm64BufRawSem) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 169
        ((b169SArgs prfPtr rHatPtr i k.val).map (SymVal.eval (loopBases ab0 zetasPtr rHatPtr)))
        rs m arm64BufRawSem := by
    intro k hN0
    fin_cases k <;> (
      refine bufReaches_condBr_of_stepMlKemOpsFast (bases := loopBases ab0 zetasPtr rHatPtr)
        (symMap := loopSymMap) (allocaMap := loopAllocaMap)
        rfl rfl (mkLoopSbufs_bases ab0 zetasPtr rHatPtr fWork fRHat)
        (loopSymMap_ok ab0 zetasPtr rHatPtr symAddr hSym30)
        (loopAllocaMap_ok ab0 zetasPtr rHatPtr ab hAb0) rfl rfl hMatch ?_
      intro m1 hM1
      exact hN0 m1 (symBufsMatch_flush3 hM1 fun t _ => mergeCache16_pair fRHat _ _ _ t))
  exact hMain ⟨c, hc⟩ hNext

private theorem b169_loop
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls ab0 zetasPtr prfPtr rHatPtr : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    (hSym30 : symAddr 30 = zetasPtr) (hAb0 : ab 0 = ab0)
    (i : Nat) (fWork : Nat → BitVec 128) :
    ∀ (rem c : Nat) (_hrc : c + rem = 16) (_hpos : 0 < rem)
      (fRHat : Nat → BitVec 128) (m : BufMem),
      SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr fWork fRHat) m →
      (∀ (fOut : Nat → BitVec 128) (m' : BufMem),
        (∀ j, j < 2 * c → fOut j = fRHat j) →
        (∀ d, c ≤ d → d < 16 →
          (fOut (2 * d), fOut (2 * d + 1)) =
            hwFwdLayer2Pair (fRHat (2 * d)) (fRHat (2 * d + 1)) (hwZetaTblFwd2 d)) →
        SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr fWork fOut) m' →
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 170
          ((b170SArgs prfPtr rHatPtr i).map (SymVal.eval (loopBases ab0 zetasPtr rHatPtr)))
          rs m' arm64BufRawSem) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 169
        ((b169SArgs prfPtr rHatPtr i c).map (SymVal.eval (loopBases ab0 zetasPtr rHatPtr)))
        rs m arm64BufRawSem
  | 0, _, _, hpos, _, _, _, _ => absurd hpos (by omega)
  | 1, c, hrc, _, fRHat, m, hM, hNext => by
    have hc : c < 16 := by omega
    refine b169_step hSym30 hAb0 i c hc fWork fRHat hM fun m1 hM1 => ?_
    have hGe : ¬(c + 1 < 16) := by omega
    rw [ite_eq_right hGe]
    refine hNext _ m1 ?_ ?_ hM1
    · intro j hj
      dsimp only [setPair16]
      have h1 : (j == 2 * c) = false := beq_false_of_ne (by omega)
      have h2 : (j == 2 * c + 1) = false := beq_false_of_ne (by omega)
      simp [h1, h2]
    · intro d hd1 hd2
      have hd : d = c := by omega
      subst hd
      dsimp only [setPair16]
      have h2 : (2 * d + 1 == 2 * d) = false := beq_false_of_ne (by omega)
      simp [h2]
  | rem + 2, c, hrc, _, fRHat, m, hM, hNext => by
    have hc : c < 16 := by omega
    refine b169_step hSym30 hAb0 i c hc fWork fRHat hM fun m1 hM1 => ?_
    have hLt : c + 1 < 16 := by omega
    rw [ite_eq_left hLt]
    refine b169_loop hSym30 hAb0 i fWork (rem + 1) (c + 1) (by omega) (by omega) _ m1 hM1 ?_
    intro fOut m2 hLow hHigh hM2
    refine hNext fOut m2 ?_ ?_ hM2
    · intro j hj
      rw [hLow j (by omega)]
      dsimp only [setPair16]
      have h1 : (j == 2 * c) = false := beq_false_of_ne (by omega)
      have h2 : (j == 2 * c + 1) = false := beq_false_of_ne (by omega)
      simp [h1, h2]
    · intro d hd1 hd2
      by_cases hEq : d = c
      · subst hEq
        rw [hLow (2 * d) (by omega), hLow (2 * d + 1) (by omega)]
        dsimp only [setPair16]
        have h2 : (2 * d + 1 == 2 * d) = false := beq_false_of_ne (by omega)
        simp [h2]
      · have hgt : c + 1 ≤ d := by omega
        have hP := hHigh d hgt hd2
        dsimp only [setPair16] at hP
        have h1 : (2 * d == 2 * c) = false := beq_false_of_ne (by omega)
        have h2 : (2 * d == 2 * c + 1) = false := beq_false_of_ne (by omega)
        have h3 : (2 * d + 1 == 2 * c) = false := beq_false_of_ne (by omega)
        have h4 : (2 * d + 1 == 2 * c + 1) = false := beq_false_of_ne (by omega)
        simp only [h1, h2, h3, h4, Bool.false_eq_true, ite_false] at hP
        exact hP

private theorem b168_step
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls ab0 zetasPtr prfPtr rHatPtr : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {m : BufMem}
    (hSym30 : symAddr 30 = zetasPtr) (hAb0 : ab 0 = ab0)
    (i : Nat) (fWork fRHat : Nat → BitVec 128)
    (hRo1a0 : fWork 90 = word128OfBytesLE libcrux_ml_kem_cst16_off1a0Atom.bytes 0)
    (hMatch : SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr fWork fRHat) m)
    (hNext : ∀ m',
      SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr fWork fRHat) m' →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 169
        ((b169SArgs prfPtr rHatPtr i 0).map (SymVal.eval (loopBases ab0 zetasPtr rHatPtr)))
        rs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 168
      ((b168SArgs prfPtr rHatPtr i).map (SymVal.eval (loopBases ab0 zetasPtr rHatPtr)))
      rs m arm64BufRawSem := by
  refine bufReaches_br_of_stepMlKemOpsFast (bases := loopBases ab0 zetasPtr rHatPtr)
    (symMap := loopSymMap) (allocaMap := loopAllocaMap)
    rfl rfl (mkLoopSbufs_bases ab0 zetasPtr rHatPtr fWork fRHat)
    (loopSymMap_ok ab0 zetasPtr rHatPtr symAddr hSym30)
    (loopAllocaMap_ok ab0 zetasPtr rHatPtr ab hAb0) rfl hMatch ?_
  intro m1 hM1
  refine bufReaches_args_eq ?_ (hNext m1 hM1)
  simp only [b169SArgs, List.map, List.cons.injEq, and_true]
  refine ⟨congrArg (Val.int .w64) BitVec.zero_or,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    congrArg Val.v128 hRo1a0,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem b167_step
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls ab0 zetasPtr prfPtr rHatPtr : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {m : BufMem}
    (hSym30 : symAddr 30 = zetasPtr) (hAb0 : ab 0 = ab0)
    (i c : Nat) (hc : c < 16) (fWork fRHat : Nat → BitVec 128)
    (hMatch : SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr fWork fRHat) m)
    (hNext : ∀ m',
      let pair := hwFwdLayer4Pair (fRHat (2 * c)) (fRHat (2 * c + 1)) (hwZetaTblFwd4 c)
      SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr fWork
        (setPair16 fRHat (2 * c) pair.1 pair.2)) m' →
      if c + 1 < 16 then
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 167
          ((b167SArgs prfPtr rHatPtr i (c + 1)).map (SymVal.eval (loopBases ab0 zetasPtr rHatPtr)))
          rs m' arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 168
          ((b168SArgs prfPtr rHatPtr i).map (SymVal.eval (loopBases ab0 zetasPtr rHatPtr)))
          rs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 167
      ((b167SArgs prfPtr rHatPtr i c).map (SymVal.eval (loopBases ab0 zetasPtr rHatPtr)))
      rs m arm64BufRawSem := by
  have hMain : ∀ (k : Fin 16),
      (∀ m',
        let pair := hwFwdLayer4Pair (fRHat (2 * k.val)) (fRHat (2 * k.val + 1)) (hwZetaTblFwd4 k.val)
        SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr fWork
          (setPair16 fRHat (2 * k.val) pair.1 pair.2)) m' →
        if k.val + 1 < 16 then
          BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 167
            ((b167SArgs prfPtr rHatPtr i (k.val + 1)).map (SymVal.eval (loopBases ab0 zetasPtr rHatPtr)))
            rs m' arm64BufRawSem
        else
          BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 168
            ((b168SArgs prfPtr rHatPtr i).map (SymVal.eval (loopBases ab0 zetasPtr rHatPtr)))
            rs m' arm64BufRawSem) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 167
        ((b167SArgs prfPtr rHatPtr i k.val).map (SymVal.eval (loopBases ab0 zetasPtr rHatPtr)))
        rs m arm64BufRawSem := by
    intro k hN0
    fin_cases k <;> (
      refine bufReaches_condBr_of_stepMlKemOpsFast (bases := loopBases ab0 zetasPtr rHatPtr)
        (symMap := loopSymMap) (allocaMap := loopAllocaMap)
        rfl rfl (mkLoopSbufs_bases ab0 zetasPtr rHatPtr fWork fRHat)
        (loopSymMap_ok ab0 zetasPtr rHatPtr symAddr hSym30)
        (loopAllocaMap_ok ab0 zetasPtr rHatPtr ab hAb0) rfl rfl hMatch ?_
      intro m1 hM1
      exact hN0 m1 (symBufsMatch_flush3 hM1 fun t _ => by
        rw [← hwFwdLayer4PairRaw_eq]; exact mergeCache16_pair fRHat _ _ _ t))
  exact hMain ⟨c, hc⟩ hNext

private theorem b167_loop
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls ab0 zetasPtr prfPtr rHatPtr : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    (hSym30 : symAddr 30 = zetasPtr) (hAb0 : ab 0 = ab0)
    (i : Nat) (fWork : Nat → BitVec 128) :
    ∀ (rem c : Nat) (_hrc : c + rem = 16) (_hpos : 0 < rem)
      (fRHat : Nat → BitVec 128) (m : BufMem),
      SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr fWork fRHat) m →
      (∀ (fOut : Nat → BitVec 128) (m' : BufMem),
        (∀ j, j < 2 * c → fOut j = fRHat j) →
        (∀ d, c ≤ d → d < 16 →
          (fOut (2 * d), fOut (2 * d + 1)) =
            hwFwdLayer4Pair (fRHat (2 * d)) (fRHat (2 * d + 1)) (hwZetaTblFwd4 d)) →
        SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr fWork fOut) m' →
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 168
          ((b168SArgs prfPtr rHatPtr i).map (SymVal.eval (loopBases ab0 zetasPtr rHatPtr)))
          rs m' arm64BufRawSem) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 167
        ((b167SArgs prfPtr rHatPtr i c).map (SymVal.eval (loopBases ab0 zetasPtr rHatPtr)))
        rs m arm64BufRawSem
  | 0, _, _, hpos, _, _, _, _ => absurd hpos (by omega)
  | 1, c, hrc, _, fRHat, m, hM, hNext => by
    have hc : c < 16 := by omega
    refine b167_step hSym30 hAb0 i c hc fWork fRHat hM fun m1 hM1 => ?_
    have hGe : ¬(c + 1 < 16) := by omega
    rw [ite_eq_right hGe]
    refine hNext _ m1 ?_ ?_ hM1
    · intro j hj
      dsimp only [setPair16]
      have h1 : (j == 2 * c) = false := beq_false_of_ne (by omega)
      have h2 : (j == 2 * c + 1) = false := beq_false_of_ne (by omega)
      simp [h1, h2]
    · intro d hd1 hd2
      have hd : d = c := by omega
      subst hd
      dsimp only [setPair16]
      have h2 : (2 * d + 1 == 2 * d) = false := beq_false_of_ne (by omega)
      simp [h2]
  | rem + 2, c, hrc, _, fRHat, m, hM, hNext => by
    have hc : c < 16 := by omega
    refine b167_step hSym30 hAb0 i c hc fWork fRHat hM fun m1 hM1 => ?_
    have hLt : c + 1 < 16 := by omega
    rw [ite_eq_left hLt]
    refine b167_loop hSym30 hAb0 i fWork (rem + 1) (c + 1) (by omega) (by omega) _ m1 hM1 ?_
    intro fOut m2 hLow hHigh hM2
    refine hNext fOut m2 ?_ ?_ hM2
    · intro j hj
      rw [hLow j (by omega)]
      dsimp only [setPair16]
      have h1 : (j == 2 * c) = false := beq_false_of_ne (by omega)
      have h2 : (j == 2 * c + 1) = false := beq_false_of_ne (by omega)
      simp [h1, h2]
    · intro d hd1 hd2
      by_cases hEq : d = c
      · subst hEq
        rw [hLow (2 * d) (by omega), hLow (2 * d + 1) (by omega)]
        dsimp only [setPair16]
        have h2 : (2 * d + 1 == 2 * d) = false := beq_false_of_ne (by omega)
        simp [h2]
      · have hgt : c + 1 ≤ d := by omega
        have hP := hHigh d hgt hd2
        dsimp only [setPair16] at hP
        have h1 : (2 * d == 2 * c) = false := beq_false_of_ne (by omega)
        have h2 : (2 * d == 2 * c + 1) = false := beq_false_of_ne (by omega)
        have h3 : (2 * d + 1 == 2 * c) = false := beq_false_of_ne (by omega)
        have h4 : (2 * d + 1 == 2 * c + 1) = false := beq_false_of_ne (by omega)
        simp only [h1, h2, h3, h4, Bool.false_eq_true, ite_false] at hP
        exact hP

/-! ## 6. Piece D (`b154..b166` → `b167` → `b147`/`b173`): Forward NTT Layers 1..5 -/

private theorem bufReaches_br_split
    {fn : V4Fn} {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal}
    {allocaMap : AllocaId → Option SymVal} {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    {b nextBlk : BlockId} {blk : V4Block} {nextArgs : List VarId}
    {ops1 ops2 : List Op} {sargs senv1 senv1' senv2 : List SymVal}
    {sbufs sbufs1 sbufs2 : List SymBuf} {rs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[b]? = some blk)
    (hTerm : blk.term = .br nextBlk nextArgs)
    (hSplit : blk.ops = ops1 ++ ops2)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep1 : stepMlKemOpsFast symMap allocaMap ops1 sargs.reverse sbufs = some (senv1, sbufs1))
    (hRetag : senv1.map (SymVal.eval bases) = senv1'.map (SymVal.eval bases))
    (hStep2 : stepMlKemOpsFast symMap allocaMap ops2 senv1' sbufs1 = some (senv2, sbufs2))
    (hMatch : SymBufsMatch sbufs m)
    (hNext : ∀ m', SymBufsMatch sbufs2 m' →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop nextBlk
        ((nextArgs.map (symEnvGet senv2)).map (SymVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b
      (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem := by
  refine BufReaches.step_blk_eq hBlk
    (by rw [promoteBlock_ops_empty Mem2RegPlan.empty b blk rfl rfl, hSplit, List.map_append]) ?_
  have hRev : (sargs.map (SymVal.eval bases)).reverse = sargs.reverse.map (SymVal.eval bases) :=
    (List.map_reverse).symm
  rw [hRev]
  refine bufFuncMReaches_of_stepMlKemOpsFast hBases hSym hAlloca hStep1 hMatch ?_
  intro m1 hM1
  rw [hRetag]
  have hBases1 := MlKemV5BufSim.stepMlKemOpsFast_preserves_bases hStep1 hBases
  have hApp : ops2.map PromotedOp.orig = ops2.map PromotedOp.orig ++ [] := (List.append_nil _).symm
  rw [hApp]
  refine bufFuncMReaches_of_stepMlKemOpsFast hBases1 hSym hAlloca hStep2 hM1 ?_
  intro m2 hM2
  simp only [evalPromotedOps, hTerm, evalPromotedTerm, envGetList_map_symVal]
  exact BufFuncMReaches.ret (hNext m2 hM2)

private theorem bufReaches_br_split_retag_head
    {fn : V4Fn} {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal}
    {allocaMap : AllocaId → Option SymVal} {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    {b nextBlk : BlockId} {blk : V4Block} {nextArgs : List VarId}
    {ops1 ops2 : List Op} {sargs senvTail senv2 : List SymVal}
    {svOld svNew : SymVal} {sbufs sbufs1 sbufs2 : List SymBuf} {rs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[b]? = some blk)
    (hTerm : blk.term = .br nextBlk nextArgs)
    (hSplit : blk.ops = ops1 ++ ops2)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep1 : stepMlKemOpsFast symMap allocaMap ops1 sargs.reverse sbufs =
      some (svOld :: senvTail, sbufs1))
    (hHead : svOld.eval bases = svNew.eval bases)
    (hStep2 : stepMlKemOpsFast symMap allocaMap ops2 (svNew :: senvTail) sbufs1 =
      some (senv2, sbufs2))
    (hMatch : SymBufsMatch sbufs m)
    (hNext : ∀ m', SymBufsMatch sbufs2 m' →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop nextBlk
        ((nextArgs.map (symEnvGet senv2)).map (SymVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b
      (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem := by
  refine bufReaches_br_split hBlk hTerm hSplit hBases hSym hAlloca hStep1 ?_ hStep2 hMatch hNext
  simp only [List.map_cons, hHead]

private def b154SArgs (prfPtr rHatPtr : BitVec 64) (i : Nat) : List SymVal :=
  [ .val (.int .w64 prfPtr), .val (.int .w64 64434#64), .val (.int .w64 63934#64),
    .val (.int .w64 21438#64), .val (.int .w64 39294#64), .ptr 1 72, .val (.int .w64 18426#64),
    .ptr 0 4304, .val (.int .w64 37463#64), .val (.int .w64 1017#64), .val (.int .w64 24313#64),
    .val (.int .w64 732#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64),
    .val (.int .w64 (rHatPtr + 16#64)), .ptr 2 0, .val (.int .w64 608#64),
    .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
    .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
    .val (.int .w64 20159#64), .val (.int .w64 (BitVec.ofNat 64 (i + 1))),
    .val (.int .w64 (BitVec.ofNat 64 i)), .val (.int .w64 64855#64), .val (.int .w64 63994#64) ]

private def b159SArgs (prfPtr rHatPtr : BitVec 64) (i : Nat) (s2 s3 : Vec32) : List SymVal :=
  [ .val (.int .w64 0#64),
    .val (.int .w64 prfPtr), .val (.int .w64 64434#64), .val (.int .w64 63934#64),
    .val (.int .w64 21438#64), .val (.int .w64 39294#64), .ptr 1 72, .val (.int .w64 18426#64),
    .ptr 0 4304, .val (.int .w64 37463#64), .val (.int .w64 1017#64), .val (.int .w64 24313#64),
    .val (.int .w64 732#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64),
    .val (.v128 (hwMontMulTwisted8h s2.v12 5)),
    .val (.int .w64 (rHatPtr + 16#64)), .ptr 2 0, .val (.int .w64 608#64),
    .val (.v128 (simdSqdmulh8h (simdMul8h s2.v14 (dup8x16 53134#16)) (dup8x16 3329#16))),
    .val (.v128 (simdSshr8h (simdSqdmulh8h s2.v14 (dup8x16 1422#16)) 1)),
    .val (.v128 (hwMontMulTwisted8h s2.v13 5)),
    .val (.v128 s2.v16), .val (.v128 s2.v23),
    .val (.v128 (simdSqdmulh8h s2.v21 (dup8x16 287#16))),
    .val (.v128 s2.v17), .val (.v128 s3.v5),
    .val (.v128 (simdSqdmulh8h s2.v20 (dup8x16 287#16))),
    .val (.v128 (dup8x16 3329#16)), .val (.v128 s3.v0),
    .val (.v128 (simdSqdmulh8h (simdMul8h s2.v20 (dup8x16 28191#16)) (dup8x16 3329#16))),
    .val (.v128 s2.v22), .val (.v128 s3.v2), .val (.v128 s3.v7), .val (.v128 s3.v1),
    .val (.v128 s2.v31), .val (.v128 s2.v29),
    .val (.v128 (simdSqdmulh8h s2.v15 (dup8x16 1422#16))), .val (.int .w64 44629#64),
    .val (.v128 (simdMul8h s2.v21 (dup8x16 28191#16))), .val (.v128 s2.v8),
    .val (.v128 (simdSqdmulh8h (simdMul8h s2.v15 (dup8x16 53134#16)) (dup8x16 3329#16))),
    .val (.v128 s3.v12), .val (.v128 s3.v6), .val (.v128 s3.v4), .val (.v128 s3.v3),
    .val (.v128 s2.v28), .val (.v128 (dup8x16 287#16)), .val (.v128 (dup8x16 28191#16)),
    .val (.v128 s2.v19),
    .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
    .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
    .val (.int .w64 20159#64), .val (.int .w64 (BitVec.ofNat 64 (i + 1))),
    .val (.int .w64 (BitVec.ofNat 64 i)), .val (.int .w64 64855#64), .val (.int .w64 63994#64) ]

private def b160SArgs (prfPtr rHatPtr : BitVec 64) (i : Nat) (s2 s3 : Vec32) : List SymVal :=
  [ .val (.int .w64 0#64),
    .val (.int .w64 prfPtr), .val (.int .w64 64434#64), .val (.int .w64 63934#64),
    .val (.int .w64 21438#64), .val (.int .w64 39294#64), .ptr 1 72, .val (.int .w64 18426#64),
    .ptr 0 4304, .val (.int .w64 37463#64), .val (.int .w64 1017#64), .val (.int .w64 24313#64),
    .val (.int .w64 732#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64),
    .val (.int .w64 (rHatPtr + 16#64)), .ptr 2 0, .val (.int .w64 608#64),
    .val (.v128 s3.v10), .val (.v128 s3.v11), .val (.v128 s3.v9), .val (.v128 s3.v18),
    .val (.v128 s3.v15), .val (.v128 s3.v17), .val (.v128 s3.v5), .val (.v128 s3.v8),
    .val (.v128 (dup8x16 3329#16)), .val (.v128 s3.v0), .val (.v128 s3.v14),
    .val (.v128 (dup8x16 27758#16)), .val (.v128 s3.v21), .val (.v128 s3.v7),
    .val (.v128 s3.v1), .val (.v128 s2.v31), .val (.v128 s2.v29),
    .val (.v128 (hwMontMulTwisted8h s2.v23 6)), .val (.int .w64 622#64),
    .val (.v128 (dup8x16 48842#16)),
    .val (.v128 (simdSqdmulh8h s3.v3 (dup8x16 65365#16))),
    .val (.v128 (simdSshr8h (simdSqdmulh8h (simdMul8h s3.v2 (dup8x16 44629#16)) (dup8x16 3329#16)) 1)),
    .val (.v128 s3.v6), .val (.v128 s3.v4),
    .val (.v128 (simdSqdmulh8h (simdMul8h s3.v3 (dup8x16 44629#16)) (dup8x16 3329#16))),
    .val (.v128 s2.v28), .val (.v128 s3.v22),
    .val (.v128 (simdSshr8h (simdSqdmulh8h s3.v2 (dup8x16 65365#16)) 1)),
    .val (.v128 s2.v19),
    .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
    .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
    .val (.int .w64 20159#64), .val (.int .w64 (BitVec.ofNat 64 (i + 1))),
    .ptr 3 0, .val (.int .w64 64855#64), .val (.int .w64 63994#64) ]

private def b164SArgs (prfPtr rHatPtr : BitVec 64) (i : Nat) (s4 : Vec32) : List SymVal :=
  [ .val (.int .w64 0#64),
    .val (.int .w64 prfPtr), .val (.int .w64 64434#64), .val (.int .w64 63934#64),
    .val (.int .w64 21438#64), .val (.int .w64 39294#64), .ptr 1 72, .val (.int .w64 18426#64),
    .ptr 0 4304, .val (.int .w64 37463#64), .val (.int .w64 1017#64), .val (.int .w64 24313#64),
    .val (.int .w64 732#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64),
    .val (.v128 (hwFwdStage5 s4).v1),
    .val (.int .w64 (rHatPtr + 16#64)), .ptr 2 0, .val (.int .w64 608#64),
    .val (.v128 (simdSqdmulh8h s4.v7 (dup8x16 383#16))), .val (.v128 s4.v2),
    .val (.v128 (word128OfBytesLE libcrux_ml_kem_cst16_off190Atom.bytes 0)),
    .val (.v128 s4.v8), .val (.v128 (dup8x16 3329#16)), .val (.v128 s4.v4),
    .val (.v128 (dup8x16 63965#16)), .val (.v128 (dup8x16 65331#16)),
    .val (.int .w64 64707#64), .val (.v128 (hwMontMulTwisted8h s4.v5 18)),
    .val (.v128 (dup8x16 5571#16)),
    .val (.v128 (simdSqdmulh8h (simdMul8h s4.v7 (dup8x16 36479#16)) (dup8x16 3329#16))),
    .val (.v128 (hwMontMulTwisted8h s4.v3 17)), .val (.v128 s4.v17),
    .val (.v128 s4.v9), .val (.v128 s4.v6), .val (.v128 (hwFwdStage5 s4).v0),
    .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
    .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
    .val (.int .w64 20159#64), .val (.int .w64 (BitVec.ofNat 64 (i + 1))),
    .ptr 3 0, .val (.int .w64 64855#64), .val (.int .w64 63994#64) ]

private def vec32Fn (v : Vec32) (k : Nat) : BitVec 128 :=
  v.get ⟨k % 32, Nat.mod_lt _ (by decide)⟩

private def mkS3Eff (s2 s3 : Vec32) : Vec32 :=
  let h := hwFwdStage3 s2
  Vec32.mk s3.v0 s3.v1 s3.v2 s3.v3 s3.v4 s3.v5 s3.v6 s3.v7
    s3.v8 s3.v9 s3.v10 s3.v11 s3.v12 s3.v13 s3.v14 s3.v15
    s3.v16 s3.v17 s3.v18 h.v19 s3.v20 s3.v21 s3.v22 h.v23
    h.v24 h.v25 h.v26 h.v27 h.v28 h.v29 h.v30 h.v31

private def b160Work (f : Nat → BitVec 128) (s2 s3 : Vec32) (k : Nat) : BitVec 128 :=
  match k with
  | 91 => word128OfBytesLE libcrux_ml_kem_cst16_off190Atom.bytes 0
  | 105 => s2.v30 | 108 => s3.v13 | 109 => s3.v12 | 111 => s3.v20
  | 113 => s2.v27 | 114 => s2.v26 | 115 => s2.v24 | 116 => s2.v25
  | _ => f k

private def b160RHat (f : Nat → BitVec 128) (s3 : Vec32) (k : Nat) : BitVec 128 :=
  match k with | 16 => s3.v16 | 17 => s3.v17 | _ => f k

private def vec32Cache16Aux (v : Vec32) : Nat → List (Nat × BitVec 128)
  | 0 => []
  | n + 1 => (16 * n, vec32Fn v n) :: vec32Cache16Aux v n

private theorem lookupNat_vec32Cache16Aux (v : Vec32) (n k : Nat) :
    lookupNat (vec32Cache16Aux v n) (16 * k) = if k < n then some (vec32Fn v k) else none := by
  induction n with
  | zero => simp [vec32Cache16Aux, lookupNat]
  | succ m ih =>
    dsimp only [vec32Cache16Aux, lookupNat]
    by_cases hEq : m = k
    · subst hEq; simp
    · have hbf : Nat.beq (16 * m) (16 * k) = false := by
        cases hb : Nat.beq (16 * m) (16 * k)
        · rfl
        · have := Nat.eq_of_beq_eq_true hb; omega
      rw [hbf, ih]
      by_cases hLt : k < m
      · have hLt' : k < m + 1 := by omega
        simp [hLt, hLt']
      · have hGe' : ¬(k < m + 1) := by omega
        simp [hLt, hGe']

private def b163Cache16 (v : Vec32) : List (Nat × BitVec 128) :=
  [ (496, v.v31), (480, v.v30), (464, v.v29), (448, v.v28), (432, v.v27), (416, v.v26),
    (400, v.v25), (384, v.v24), (368, v.v23), (352, v.v22), (336, v.v21), (320, v.v20),
    (256, v.v16), (304, v.v19), (288, v.v18), (240, v.v15), (224, v.v14), (272, v.v17),
    (208, v.v13), (192, v.v12), (176, v.v11), (160, v.v10), (144, v.v9), (128, v.v8),
    (112, v.v7), (96, v.v6), (80, v.v5), (64, v.v4), (48, v.v3), (32, v.v2),
    (16, v.v1), (0, v.v0) ]

private def b167SArgsFromB166 (prfPtr rHatPtr : BitVec 64) (i : Nat) : List SymVal :=
  [ .val (.int .w64 0#64),
    .val (.int .w64 prfPtr), .val (.int .w64 64434#64), .val (.int .w64 63934#64),
    .val (.int .w64 21438#64), .val (.int .w64 39294#64), .ptr 1 72, .val (.int .w64 18426#64),
    .ptr 0 4304, .val (.int .w64 37463#64), .val (.int .w64 1017#64), .val (.int .w64 24313#64),
    .val (.int .w64 732#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64),
    .val (.int .w64 (rHatPtr + 16#64)), .ptr 2 0, .val (.int .w64 608#64),
    .val (.v128 (word128OfBytesLE libcrux_ml_kem_cst16_off190Atom.bytes 0)),
    .val (.v128 (dup8x16 0x0d01#16)), .val (.int .w64 (0#64 ||| (rHatPtr + 16#64))),
    .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
    .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
    .val (.int .w64 20159#64), .val (.int .w64 (BitVec.ofNat 64 (i + 1))),
    .ptr 3 0, .val (.int .w64 64855#64), .val (.int .w64 63994#64) ]

private theorem b164_to_b167
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls ab0 zetasPtr prfPtr rHatPtr : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {m : BufMem}
    (hSym30 : symAddr 30 = zetasPtr) (hAb0 : ab 0 = ab0)
    (i : Nat) (fWork : Nat → BitVec 128) (s4 : Vec32)
    (hMatch : SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr fWork (vec32Fn s4)) m)
    (hNext : ∀ m',
      SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr fWork (vec32Fn (hwFwdStage5 s4))) m' →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 167
        ((b167SArgs prfPtr rHatPtr i 0).map (SymVal.eval (loopBases ab0 zetasPtr rHatPtr)))
        rs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 164
      ((b164SArgs prfPtr rHatPtr i s4).map (SymVal.eval (loopBases ab0 zetasPtr rHatPtr)))
      rs m arm64BufRawSem := by
  refine bufReaches_runBrChain (bases := loopBases ab0 zetasPtr rHatPtr) (symMap := loopSymMap)
    (allocaMap := loopAllocaMap) 3
    (sargsEnd := b167SArgsFromB166 prfPtr rHatPtr i)
    (sbufsEnd :=
      [ { base := ab0, len := 4816, dq := .full, chunk16 := some fWork },
        { base := ab0 + 16888#64, len := 8, dq := .full },
        { base := zetasPtr, len := 256, dq := .discarded, constBytes := some zetaAtom.bytes },
        { base := rHatPtr, len := 512, dq := .full, chunk16 := some (vec32Fn s4),
          cache16 := vec32Cache16Aux (hwFwdStage5 s4) 32 } ])
    (mkLoopSbufs_bases ab0 zetasPtr rHatPtr fWork (vec32Fn s4))
    (loopSymMap_ok ab0 zetasPtr rHatPtr symAddr hSym30)
    (loopAllocaMap_ok ab0 zetasPtr rHatPtr ab hAb0) rfl hMatch ?_
  intro m1 hM1
  refine bufReaches_args_eq ?_ (hNext m1 (symBufsMatch_flush3 hM1 fun k hk => ?_))
  · simp only [b167SArgsFromB166, b167SArgs, List.map, SymVal.eval, loopBases, BitVec.zero_or]
  · dsimp only [mergeCache16]
    rw [lookupNat_vec32Cache16Aux]
    have hk32 : k < 32 := by omega
    rw [ite_eq_left hk32]

set_option maxHeartbeats 600000 in
private theorem b160_to_b164
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls ab0 zetasPtr prfPtr rHatPtr : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {m : BufMem}
    (hSym30 : symAddr 30 = zetasPtr) (hAb0 : ab 0 = ab0)
    (i : Nat) (fWork fRHat : Nat → BitVec 128) (s2 s3 : Vec32)
    (hMatch : SymBufsMatch
      (mkLoopSbufs ab0 zetasPtr rHatPtr (b160Work fWork s2 s3) (b160RHat fRHat s3)) m)
    (hNext : ∀ m',
      SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr (b160Work fWork s2 s3)
        (vec32Fn (hwFwdStage4 (mkS3Eff s2 s3)))) m' →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 164
        ((b164SArgs prfPtr rHatPtr i (hwFwdStage4 (mkS3Eff s2 s3))).map
          (SymVal.eval (loopBases ab0 zetasPtr rHatPtr)))
        rs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 160
      ((b160SArgs prfPtr rHatPtr i s2 s3).map (SymVal.eval (loopBases ab0 zetasPtr rHatPtr)))
      rs m arm64BufRawSem := by
  let s4 := hwFwdStage4 (mkS3Eff s2 s3)
  refine bufReaches_runBrChain (bases := loopBases ab0 zetasPtr rHatPtr) (symMap := loopSymMap)
    (allocaMap := loopAllocaMap) 4
    (sargsEnd := b164SArgs prfPtr rHatPtr i s4)
    (sbufsEnd :=
      [ { base := ab0, len := 4816, dq := .full, chunk16 := some (b160Work fWork s2 s3) },
        { base := ab0 + 16888#64, len := 8, dq := .full },
        { base := zetasPtr, len := 256, dq := .discarded, constBytes := some zetaAtom.bytes },
        { base := rHatPtr, len := 512, dq := .full, chunk16 := some (b160RHat fRHat s3),
          cache16 := b163Cache16 s4 } ])
    (mkLoopSbufs_bases ab0 zetasPtr rHatPtr (b160Work fWork s2 s3) (b160RHat fRHat s3))
    (loopSymMap_ok ab0 zetasPtr rHatPtr symAddr hSym30)
    (loopAllocaMap_ok ab0 zetasPtr rHatPtr ab hAb0) rfl hMatch ?_
  intro m1 hM1
  refine hNext m1 (symBufsMatch_flush3 hM1 fun k hk => ?_)
  have hk32 : k < 32 := by omega
  match k, hk32 with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _
  | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _
  | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ => rfl
  | _ + 32, hk => omega

private theorem lookupNat_none_of_all_ne {α : Type} (l : List (Nat × α)) (key : Nat)
    (h : ∀ p ∈ l, p.1 ≠ key) : lookupNat l key = none := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    dsimp only [lookupNat]
    have hne : Nat.beq p.1 key = false := by
      cases hb : Nat.beq p.1 key
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) (h p List.mem_cons_self)
    rw [hne]; exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem symBufsMatch_flush03
    {ab0 zetasPtr rHatPtr : BitVec 64} {fWork gWork fRHat gRHat : Nat → BitVec 128}
    {c0 c3 : List (Nat × BitVec 128)} {m : BufMem}
    (h : SymBufsMatch
      [ { base := ab0, len := 4816, dq := .full, chunk16 := some fWork, cache16 := c0 },
        { base := ab0 + 16888#64, len := 8, dq := .full },
        { base := zetasPtr, len := 256, dq := .discarded, constBytes := some zetaAtom.bytes },
        { base := rHatPtr, len := 512, dq := .full, chunk16 := some fRHat, cache16 := c3 } ] m)
    (hEq0 : ∀ k, 16 * k + 16 ≤ 4816 → gWork k = mergeCache16 fWork c0 k)
    (hEq3 : ∀ k, 16 * k + 16 ≤ 512 → gRHat k = mergeCache16 fRHat c3 k) :
    SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr gWork gRHat) m := by
  rcases symBufsMatch_cons_elim h with ⟨b0, m1, rfl, h0, h1⟩
  rcases symBufsMatch_cons_elim h1 with ⟨b1, m2, rfl, h1', h2⟩
  rcases symBufsMatch_cons_elim h2 with ⟨b2, m3, rfl, h2', h3⟩
  rcases symBufsMatch_cons_elim h3 with ⟨b3, m4, rfl, h3', h4⟩
  exact symBufsMatch_cons (SymBuf.Matches.rechunk16 (SymBuf.Matches.flushCache16 h0) hEq0)
    (symBufsMatch_cons h1' (symBufsMatch_cons h2'
      (symBufsMatch_cons (SymBuf.Matches.rechunk16 (SymBuf.Matches.flushCache16 h3') hEq3) h4)))

private def mkS3_159 (s2 s3 : Vec32) : Vec32 :=
  let h := hwFwdStage3 s2
  Vec32.mk s3.v0 s3.v1 s3.v2 s3.v3 s3.v4 s3.v5 s3.v6 s3.v7
    h.v8 h.v9 h.v10 h.v11 s3.v12 h.v13 h.v14 h.v15
    h.v16 h.v17 h.v18 h.v19 h.v20 h.v21 h.v22 h.v23
    h.v24 h.v25 h.v26 h.v27 h.v28 h.v29 h.v30 h.v31

private def b159Work (f : Nat → BitVec 128) (s2 : Vec32) (k : Nat) : BitVec 128 :=
  match k with
  | 91 => word128OfBytesLE libcrux_ml_kem_cst16_off190Atom.bytes 0
  | 101 => s2.v18 | 104 => s2.v9 | 105 => s2.v30 | 106 => s2.v11 | 111 => s2.v10
  | 113 => s2.v27 | 114 => s2.v26 | 115 => s2.v24 | 116 => s2.v25
  | _ => f k

private def b158Cache16 (s1 s2 : Vec32) : List (Nat × BitVec 128) :=
  [ (1680, s2.v30), (1808, s2.v27), (1616, s2.v18), (1824, s2.v26), (1856, s2.v25),
    (1840, s2.v24), (1664, s2.v9), (1696, s2.v11), (1776, s2.v10), (1632, s2.v8),
    (1744, s1.v23), (1712, s1.v22), (1728, s1.v21), (1648, s1.v19) ]

private theorem b159_to_b160
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls ab0 zetasPtr prfPtr rHatPtr : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {m : BufMem}
    (hSym30 : symAddr 30 = zetasPtr) (hAb0 : ab 0 = ab0)
    (i : Nat) (hi : i < 3)
    (hRHatPtr : rHatPtr = ab0 + 12480#64 + BitVec.ofNat 64 (512 * i))
    (fWork fRHat : Nat → BitVec 128) (s2 s3 : Vec32)
    (hRo190 : fWork 91 = word128OfBytesLE libcrux_ml_kem_cst16_off190Atom.bytes 0)
    (hMatch : SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr (b159Work fWork s2) fRHat) m)
    (hNext : ∀ (fWork' : Nat → BitVec 128) (m' : BufMem),
      (∀ k, k < 101 ∨ 117 ≤ k → fWork' k = fWork k) →
      let s3' := mkS3_159 s2 s3
      SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr (b160Work fWork' s2 s3') (b160RHat fRHat s3')) m' →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 160
        ((b160SArgs prfPtr rHatPtr i s2 s3').map (SymVal.eval (loopBases ab0 zetasPtr rHatPtr)))
        rs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 159
      ((b159SArgs prfPtr rHatPtr i s2 s3).map (SymVal.eval (loopBases ab0 zetasPtr rHatPtr)))
      rs m arm64BufRawSem := by
  let s3' := mkS3_159 s2 s3
  let c0_1 : List (Nat × BitVec 128) := [(1728, s3'.v13), (1744, s3.v12)]
  let c0_2 : List (Nat × BitVec 128) := [(1776, s3'.v20), (1728, s3'.v13), (1744, s3.v12)]
  let c3_2 : List (Nat × BitVec 128) := [(272, s3'.v17), (256, s3'.v16)]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> (
    refine bufReaches_br_split_retag_head (bases := loopBases ab0 zetasPtr rHatPtr)
      (symMap := loopSymMap) (allocaMap := loopAllocaMap) (b := 159)
      (ops1 := (mlkemV5Encaps1_l1.blocks[159]!).ops.take 31)
      (ops2 := (mlkemV5Encaps1_l1.blocks[159]!).ops.drop 31)
      (svNew := .ptr 3 0)
      (sbufs1 :=
        [ { base := ab0, len := 4816, dq := .full, chunk16 := some (b159Work fWork s2), cache16 := c0_1 },
          { base := ab0 + 16888#64, len := 8, dq := .full },
          { base := zetasPtr, len := 256, dq := .discarded, constBytes := some zetaAtom.bytes },
          { base := rHatPtr, len := 512, dq := .full, chunk16 := some fRHat } ])
      (sbufs2 :=
        [ { base := ab0, len := 4816, dq := .full, chunk16 := some (b159Work fWork s2), cache16 := c0_2 },
          { base := ab0 + 16888#64, len := 8, dq := .full },
          { base := zetasPtr, len := 256, dq := .discarded, constBytes := some zetaAtom.bytes },
          { base := rHatPtr, len := 512, dq := .full, chunk16 := some fRHat, cache16 := c3_2 } ])
      rfl rfl rfl (mkLoopSbufs_bases ab0 zetasPtr rHatPtr (b159Work fWork s2) fRHat)
      (loopSymMap_ok ab0 zetasPtr rHatPtr symAddr hSym30)
      (loopAllocaMap_ok ab0 zetasPtr rHatPtr ab hAb0) rfl
      (by dsimp only [SymVal.eval, loopBases]; exact congrArg (Val.int .w64) (by rw [hRHatPtr]; bv_solve))
      rfl hMatch ?_
    intro m2 hM2
    refine hNext (mergeCache16 (b159Work fWork s2) c0_2) m2 ?_ ?_
    · intro k hk
      dsimp only [mergeCache16]
      rw [lookupNat_none_of_all_ne c0_2 (16 * k) (by
        intro p hp
        simp only [c0_2, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> omega)]
      dsimp only [b159Work]
      split <;> first | exact hRo190.symm | omega | rfl
    · refine symBufsMatch_flush03 hM2 ?_ ?_
      · intro k _
        dsimp only [b160Work]
        split <;> rfl
      · intro k _
        by_cases h16 : k = 16
        · subst h16; rfl
        · by_cases h17 : k = 17
          · subst h17; rfl
          · dsimp only [b160RHat, mergeCache16]
            rw [lookupNat_none_of_all_ne c3_2 (16 * k) (by
              intro p hp
              simp only [c3_2, List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl <;> omega)]
            split <;> first | omega | rfl)

private def b157SArgs (prfPtr rHatPtr : BitVec 64) (i : Nat) (s1 s2 : Vec32) : List SymVal :=
  [ .val (.int .w64 0#64),
    .val (.int .w64 prfPtr), .val (.int .w64 64434#64), .val (.int .w64 63934#64),
    .val (.int .w64 21438#64), .val (.int .w64 39294#64), .ptr 1 72, .val (.int .w64 18426#64),
    .ptr 0 4304, .val (.int .w64 37463#64), .val (.int .w64 1017#64), .val (.int .w64 24313#64),
    .val (.int .w64 732#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64),
    .val (.v128 (hwMontMulTwisted8h s1.v24 3)),
    .val (.int .w64 (rHatPtr + 16#64)), .ptr 2 0, .val (.int .w64 608#64),
    .val (.v128 s2.v6), .val (.v128 (dup8x16 787#16)), .val (.v128 s2.v1),
    .val (.v128 s1.v28), .val (.v128 s2.v7), .val (.v128 s1.v29), .val (.v128 s2.v0),
    .val (.v128 (simdSshr8h (simdSqdmulh8h s1.v25 (dup8x16 64019#16)) 1)),
    .val (.v128 (dup8x16 64019#16)), .val (.v128 (dup8x16 3329#16)),
    .val (.v128 s2.v12), .val (.v128 s2.v3),
    .val (.v128 (simdSshr8h (simdSqdmulh8h (simdMul8h s1.v26 (dup8x16 787#16)) (dup8x16 3329#16)) 1)),
    .val (.v128 s2.v13), .val (.v128 s2.v14),
    .val (.v128 (simdSqdmulh8h (simdMul8h s1.v27 (dup8x16 787#16)) (dup8x16 3329#16))),
    .val (.v128 (simdSshr8h (simdSqdmulh8h s1.v26 (dup8x16 64019#16)) 1)),
    .val (.v128 s2.v2), .val (.int .w64 13525#64),
    .val (.v128 (simdSshr8h (simdSqdmulh8h (simdMul8h s1.v25 (dup8x16 787#16)) (dup8x16 3329#16)) 1)),
    .val (.v128 s2.v5), .val (.v128 s2.v4), .val (.v128 s1.v16), .val (.v128 s1.v31),
    .val (.v128 (simdSqdmulh8h s1.v27 (dup8x16 64019#16))),
    .val (.v128 s2.v15), .val (.v128 s1.v30),
    .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
    .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
    .val (.int .w64 20159#64), .val (.int .w64 (BitVec.ofNat 64 (i + 1))),
    .val (.int .w64 (BitVec.ofNat 64 i)), .val (.int .w64 64855#64), .val (.int .w64 63994#64) ]

private def mkS2_157 (s1 s2 : Vec32) : Vec32 :=
  let h := hwFwdStage2 s1
  Vec32.mk s2.v0 s2.v1 s2.v2 s2.v3 s2.v4 s2.v5 s2.v6 s2.v7
    s2.v8 s2.v9 s2.v10 s2.v11 s2.v12 s2.v13 s2.v14 s2.v15
    h.v16 h.v17 h.v18 h.v19 h.v20 h.v21 h.v22 h.v23
    h.v24 h.v25 h.v26 h.v27 h.v28 h.v29 h.v30 h.v31

private def b157Work (f : Nat → BitVec 128) (s1 s2 : Vec32) (k : Nat) : BitVec 128 :=
  match k with
  | 91 => word128OfBytesLE libcrux_ml_kem_cst16_off190Atom.bytes 0
  | 102 => s2.v8 | 103 => s1.v19 | 104 => s2.v9 | 105 => s1.v20
  | 106 => s2.v11 | 107 => s1.v22 | 108 => s1.v21 | 109 => s1.v23
  | 111 => s2.v10 | 113 => s1.v18 | 114 => s1.v17 | 115 => s1.v6 | 116 => s1.v16
  | _ => f k

private def b156Cache16 (s1 s2 : Vec32) : List (Nat × BitVec 128) :=
  [ (1664, s2.v9), (1696, s2.v11), (1776, s2.v10), (1632, s2.v8), (1744, s1.v23),
    (1712, s1.v22), (1840, s1.v6), (1728, s1.v21), (1680, s1.v20), (1824, s1.v17),
    (1648, s1.v19), (1856, s1.v16), (1808, s1.v18) ]

private def b158OnlyCache16 (s2 : Vec32) : List (Nat × BitVec 128) :=
  [ (1680, s2.v30), (1808, s2.v27), (1616, s2.v18), (1824, s2.v26),
    (1856, s2.v25), (1840, s2.v24) ]

private theorem b157_to_b159
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls ab0 zetasPtr prfPtr rHatPtr : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {m : BufMem}
    (hSym30 : symAddr 30 = zetasPtr) (hAb0 : ab 0 = ab0)
    (i : Nat) (fWork fRHat : Nat → BitVec 128) (s1 s2 : Vec32)
    (hRo190 : fWork 91 = word128OfBytesLE libcrux_ml_kem_cst16_off190Atom.bytes 0)
    (hMatch : SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr (b157Work fWork s1 s2) fRHat) m)
    (hNext : ∀ (fWork' : Nat → BitVec 128) (m' : BufMem),
      (∀ k, k < 101 ∨ 117 ≤ k → fWork' k = fWork k) →
      SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr (b159Work fWork' (mkS2_157 s1 s2)) fRHat) m' →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 159
        ((b159SArgs prfPtr rHatPtr i (mkS2_157 s1 s2) (hwFwdStage3 (mkS2_157 s1 s2))).map
          (SymVal.eval (loopBases ab0 zetasPtr rHatPtr))) rs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 157
      ((b157SArgs prfPtr rHatPtr i s1 s2).map (SymVal.eval (loopBases ab0 zetasPtr rHatPtr)))
      rs m arm64BufRawSem := by
  let s2' := mkS2_157 s1 s2
  let c0 := b158OnlyCache16 s2'
  refine bufReaches_runBrChain (bases := loopBases ab0 zetasPtr rHatPtr) (symMap := loopSymMap)
    (allocaMap := loopAllocaMap) 2
    (sargsEnd := b159SArgs prfPtr rHatPtr i s2' (hwFwdStage3 s2'))
    (sbufsEnd :=
      [ { base := ab0, len := 4816, dq := .full, chunk16 := some (b157Work fWork s1 s2), cache16 := c0 },
        { base := ab0 + 16888#64, len := 8, dq := .full },
        { base := zetasPtr, len := 256, dq := .discarded, constBytes := some zetaAtom.bytes },
        { base := rHatPtr, len := 512, dq := .full, chunk16 := some fRHat } ])
    (mkLoopSbufs_bases ab0 zetasPtr rHatPtr (b157Work fWork s1 s2) fRHat)
    (loopSymMap_ok ab0 zetasPtr rHatPtr symAddr hSym30)
    (loopAllocaMap_ok ab0 zetasPtr rHatPtr ab hAb0) rfl hMatch ?_
  intro m1 hM1
  refine hNext (mergeCache16 (b157Work fWork s1 s2) c0) m1 ?_ ?_
  · intro k hk
    dsimp only [mergeCache16]
    rw [lookupNat_none_of_all_ne c0 (16 * k) (by
      intro p hp
      simp only [c0, b158OnlyCache16, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)]
    dsimp only [b157Work]
    split <;> first | exact hRo190.symm | omega | rfl
  · refine symBufsMatch_flush0 hM1 ?_
    intro k _
    dsimp only [b159Work]
    split <;> rfl

set_option maxHeartbeats 600000 in
private theorem b154_to_b157
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls ab0 zetasPtr prfPtr rHatPtr : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {m : BufMem}
    (hSym30 : symAddr 30 = zetasPtr) (hAb0 : ab 0 = ab0)
    (i : Nat) (fWork fRHat : Nat → BitVec 128)
    (hRo190 : fWork 91 = word128OfBytesLE libcrux_ml_kem_cst16_off190Atom.bytes 0)
    (hMatch : SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr fWork fRHat) m)
    (hNext : ∀ (fWork' : Nat → BitVec 128) (m' : BufMem),
      (∀ k, k < 101 ∨ 117 ≤ k → fWork' k = fWork k) →
      SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr
        (b157Work fWork' (hwFwdStage1 (Vec32.ofFn (fun j => fWork (269 + j.val))))
          (hwFwdStage2 (hwFwdStage1 (Vec32.ofFn (fun j => fWork (269 + j.val)))))) fRHat) m' →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 157
        ((b157SArgs prfPtr rHatPtr i
          (hwFwdStage1 (Vec32.ofFn (fun j => fWork (269 + j.val))))
          (hwFwdStage2 (hwFwdStage1 (Vec32.ofFn (fun j => fWork (269 + j.val)))))).map
          (SymVal.eval (loopBases ab0 zetasPtr rHatPtr))) rs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 154
      ((b154SArgs prfPtr rHatPtr i).map (SymVal.eval (loopBases ab0 zetasPtr rHatPtr)))
      rs m arm64BufRawSem := by
  let s0 := Vec32.ofFn (fun j => fWork (269 + j.val))
  let s1 := hwFwdStage1 s0
  let s2 := hwFwdStage2 s1
  let c0 := b156Cache16 s1 s2
  refine bufReaches_runBrChain (bases := loopBases ab0 zetasPtr rHatPtr) (symMap := loopSymMap)
    (allocaMap := loopAllocaMap) 3
    (sargsEnd := b157SArgs prfPtr rHatPtr i s1 s2)
    (sbufsEnd :=
      [ { base := ab0, len := 4816, dq := .full, chunk16 := some fWork, cache16 := c0 },
        { base := ab0 + 16888#64, len := 8, dq := .full },
        { base := zetasPtr, len := 256, dq := .discarded, constBytes := some zetaAtom.bytes },
        { base := rHatPtr, len := 512, dq := .full, chunk16 := some fRHat } ])
    (mkLoopSbufs_bases ab0 zetasPtr rHatPtr fWork fRHat)
    (loopSymMap_ok ab0 zetasPtr rHatPtr symAddr hSym30)
    (loopAllocaMap_ok ab0 zetasPtr rHatPtr ab hAb0) rfl hMatch ?_
  intro m1 hM1
  refine hNext (mergeCache16 fWork c0) m1 ?_ ?_
  · intro k hk
    dsimp only [mergeCache16]
    rw [lookupNat_none_of_all_ne c0 (16 * k) (by
      intro p hp
      simp only [c0, b156Cache16, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)]
  · refine symBufsMatch_flush0 hM1 ?_
    intro k _
    dsimp only [b157Work]
    split <;> first | rfl | exact hRo190.symm

/-- Full Forward NTT + Barrett reduction (`b154..b172` → `b147`/`b173`): starting from
    `PolyVec128 p0` in `cbdTemp` (`fWork (269 + j)`), writes `PolyVec128 (neonPolyNttBinomial16 p0)`
    into `rHat[i]` (`buf 3`), preserving `fWork` outside scratch slots `101..116`. -/
private theorem b154_to_exit
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls ab0 zetasPtr prfPtr rHatPtr : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {m : BufMem}
    (hSym30 : symAddr 30 = zetasPtr) (hAb0 : ab 0 = ab0)
    (i : Nat) (hi : i < 3)
    (hRHatPtr : rHatPtr = ab0 + 12480#64 + BitVec.ofNat 64 (512 * i))
    (fWork fRHat : Nat → BitVec 128) (p0 : Poly16) (hp0 : p0.size = 256)
    (hRo1a0 : fWork 90 = word128OfBytesLE libcrux_ml_kem_cst16_off1a0Atom.bytes 0)
    (hRo190 : fWork 91 = word128OfBytesLE libcrux_ml_kem_cst16_off190Atom.bytes 0)
    (hIn : ∀ j : Fin 32, fWork (269 + j.val) = PolyVec128 p0 j)
    (hMatch : SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr fWork fRHat) m)
    (hNext : ∀ (fWorkOut : Nat → BitVec 128) (m' : BufMem),
      (∀ k, k < 101 ∨ 117 ≤ k → fWorkOut k = fWork k) →
      SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr fWorkOut
        (fun k => PolyVec128 (neonPolyNttBinomial16 p0) ⟨k % 32, Nat.mod_lt _ (by decide)⟩)) m' →
      if i < 2 then
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 147
          ((b147SArgs (prfPtr + 128#64) (rHatPtr + 512#64) (i + 1)).map
            (SymVal.eval (loopBases ab0 zetasPtr rHatPtr))) rs m' arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 173
          ([.int .w64 zetasPtr]) rs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 154
      ((b154SArgs prfPtr rHatPtr i).map (SymVal.eval (loopBases ab0 zetasPtr rHatPtr)))
      rs m arm64BufRawSem := by
  refine b154_to_b157 hSym30 hAb0 i fWork fRHat hRo190 hMatch ?_
  intro fWork0 m0 hPres0 hM0
  have hRo190_0 : fWork0 91 = word128OfBytesLE libcrux_ml_kem_cst16_off190Atom.bytes 0 := by
    rw [hPres0 91 (by omega), hRo190]
  refine b157_to_b159 hSym30 hAb0 i fWork0 fRHat _ _ hRo190_0 hM0 ?_
  intro fWork1 m1 hPres1 hM1
  have hRo190_1 : fWork1 91 = word128OfBytesLE libcrux_ml_kem_cst16_off190Atom.bytes 0 := by
    rw [hPres1 91 (by omega), hRo190_0]
  refine b159_to_b160 hSym30 hAb0 i hi hRHatPtr fWork1 fRHat _ _ hRo190_1 hM1 ?_
  intro fWork2 m2 hPres2; dsimp only; intro hM2
  refine b160_to_b164 hSym30 hAb0 i fWork2 fRHat _ _ hM2 ?_
  intro m3 hM3
  refine b164_to_b167 hSym30 hAb0 i _ _ hM3 ?_
  intro m4 hM4
  let s0 := Vec32.ofFn (fun j => fWork (269 + j.val))
  let s1 := hwFwdStage1 s0
  let s2 := hwFwdStage2 s1
  let s3 := hwFwdStage3 s2
  have hS2_157 : mkS2_157 s1 s2 = s2 := by rfl
  have hS3_159 : mkS3_159 (mkS2_157 s1 s2) (hwFwdStage3 (mkS2_157 s1 s2)) = s3 := by rfl
  have hS3_eff : mkS3Eff (mkS2_157 s1 s2) (mkS3_159 (mkS2_157 s1 s2) (hwFwdStage3 (mkS2_157 s1 s2))) = s3 := by rfl
  let fWorkOut := b160Work fWork2 (mkS2_157 s1 s2) (mkS3_159 (mkS2_157 s1 s2) (hwFwdStage3 (mkS2_157 s1 s2)))
  have hPresOut : ∀ k, k < 101 ∨ 117 ≤ k → fWorkOut k = fWork k := by
    intro k hk
    dsimp only [fWorkOut, b160Work]
    split
    · exact hRo190.symm
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rw [hPres2 k hk, hPres1 k hk, hPres0 k hk]
  have hRo1a0Out : fWorkOut 90 = word128OfBytesLE libcrux_ml_kem_cst16_off1a0Atom.bytes 0 := by
    rw [hPresOut 90 (by omega), hRo1a0]
  refine b167_loop hSym30 hAb0 i fWorkOut 16 0 rfl (by decide) _ m4 hM4 ?_
  intro f6 m5 _ hL4 hM5
  refine b168_step hSym30 hAb0 i fWorkOut f6 hRo1a0Out hM5 ?_
  intro m6 hM6
  refine b169_loop hSym30 hAb0 i fWorkOut 16 0 rfl (by decide) f6 m6 hM6 ?_
  intro f7 m7 _ hL2 hM7
  refine b170_to_exit hSym30 hAb0 i hi fWorkOut f7 hM7 ?_
  intro m8 hM8
  have hS0Eq : (fun j : Fin 32 => fWork (269 + j.val)) = PolyVec128 p0 := funext hIn
  have hStage5 : ∀ j : Fin 32,
      vec32Fn (hwFwdStage5 (hwFwdStage4 (mkS3Eff (mkS2_157 s1 s2)
        (mkS3_159 (mkS2_157 s1 s2) (hwFwdStage3 (mkS2_157 s1 s2)))))) j.val =
        hwFwdStages1To5Vecs (PolyVec128 p0) j := by
    intro j
    dsimp only [vec32Fn, hwFwdStages1To5Vecs]
    rw [hS3_eff, ← hS0Eq]
    have hMod : (⟨j.val % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = j :=
      Fin.ext (Nat.mod_eq_of_lt j.isLt)
    rw [hMod]
  have hFull := hwFwdNttBinomialFull_polyVec128 hp0
    (v6 := fun j : Fin 32 => f6 j.val)
    (v7 := fun j : Fin 32 => f7 j.val)
    (fun c hc => by
      have h := hL4 c (Nat.zero_le c) hc
      rw [hStage5 ⟨2 * c, by omega⟩, hStage5 ⟨2 * c + 1, by omega⟩] at h
      exact h)
    (fun c hc => hL2 c (Nat.zero_le c) hc)
  have hM8' : SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr fWorkOut
      (fun k => PolyVec128 (neonPolyNttBinomial16 p0) ⟨k % 32, Nat.mod_lt _ (by decide)⟩)) m8 := by
    rcases symBufsMatch_cons_elim hM8 with ⟨c0, t1, rfl, h0, h1⟩
    rcases symBufsMatch_cons_elim h1 with ⟨c1, t2, rfl, h1', h2⟩
    rcases symBufsMatch_cons_elim h2 with ⟨c2, t3, rfl, h2', h3⟩
    rcases symBufsMatch_cons_elim h3 with ⟨c3, t4, rfl, h3', h4⟩
    refine symBufsMatch_cons h0 (symBufsMatch_cons h1' (symBufsMatch_cons h2'
      (symBufsMatch_cons (SymBuf.Matches.rechunk16 h3' fun k _ => ?_) h4)))
    exact (congrFun hFull ⟨k % 32, Nat.mod_lt _ (by decide)⟩).symm
  exact hNext fWorkOut m8 hPresOut hM8'

/-! ## 7. Piece E (`b147..b153` → `b154` → `b147`/`b173`): CBD2 2-Half Loop & Full Poly Step -/

private theorem simdDeinterleave4_16b_eq (sIdx : Fin 4) (c0 c1 c2 c3 : BitVec 128) :
    simdDeinterleave4_16b sIdx c0 c1 c2 c3 =
      AsmCore.simdDeinterleaveReg true 0#2 4 sIdx.val c0 c1 c2 c3 := by
  have hRel := arm64RawSimdRel_simdDeinterleave4 true 0#2 (BitVec.ofNat 2 sIdx.val)
    (by fin_cases sIdx <;> rfl) c0 c1 c2 c3
  have hEv : MlKemV5BufSim.evalMlKemRaw (0x0b48 + sIdx.val) [.v128 c0, .v128 c1, .v128 c2, .v128 c3] =
      some [.v128 (simdDeinterleave4_16b sIdx c0 c1 c2 c3)] := by
    fin_cases sIdx <;> rfl
  rcases MlKemV5BufSim.evalMlKemRaw_sound _ _ _ hEv with ⟨_, _, _, _, hFun⟩
  have hSound := hFun default
    [.v128 (AsmCore.simdDeinterleaveReg true 0#2 4 sIdx.val c0 c1 c2 c3)]
    ((arm64RawRel_of_ge_0x100 default (r := 0x0b48 + sIdx.val)
      (by fin_cases sIdx <;> decide) _ _).2 (by
      fin_cases sIdx <;> exact hRel))
  injection hSound with h1; injection h1 with h2
  exact h2.symm

private def hwCbd2PartARaw (c0 c1 c2 c3 : BitVec 128) :
    BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 :=
  let t1 := simdDeinterleave4_16b 0 c0 c1 c2 c3
  let t2 := simdDeinterleave4_16b 1 c0 c1 c2 c3
  let t3 := simdDeinterleave4_16b 2 c0 c1 c2 c3
  let t4 := simdDeinterleave4_16b 3 c0 c1 c2 c3
  let w4_7 := hwGatherU32x4 t1 t2 t3 t4 (word128OfBytesLE libcrux_ml_kem_cst16_off480Atom.bytes 0)
  let w0_3 := hwGatherU32x4 t1 t2 t3 t4 (word128OfBytesLE libcrux_ml_kem_cst16_off490Atom.bytes 0)
  let w12_15 := hwGatherU32x4 t1 t2 t3 t4 (word128OfBytesLE libcrux_ml_kem_cst16_off460Atom.bytes 0)
  let w8_11 := hwGatherU32x4 t1 t2 t3 t4 (word128OfBytesLE libcrux_ml_kem_cst16_off470Atom.bytes 0)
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
  (simdUzp1_8h s0 s1, simdUzp2_8h s0 s1, simdAddhn2_8h (simdAddhn4h e0 o0) e1 o1,
   simdUzp1_8h s2 s3, simdUzp2_8h s2 s3, simdAddhn2_8h (simdAddhn4h e2 o2) e3 o3)

private theorem hwCbd2PartARaw_eq (bs64 : List (BitVec 8)) :
    hwCbd2PartARaw (word128OfBytesLE bs64 0) (word128OfBytesLE bs64 16)
      (word128OfBytesLE bs64 32) (word128OfBytesLE bs64 48) = hwCbd2PartA bs64 := by
  dsimp only [hwCbd2PartARaw, hwCbd2PartA]
  rw [simdDeinterleave4_16b_eq 0, simdDeinterleave4_16b_eq 1,
      simdDeinterleave4_16b_eq 2, simdDeinterleave4_16b_eq 3]
  rfl

private abbrev ro_off460 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off460Atom.bytes 0
private abbrev ro_off470 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off470Atom.bytes 0
private abbrev ro_off480 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off480Atom.bytes 0
private abbrev ro_off490 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off490Atom.bytes 0
private abbrev ro_off4a0 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off4a0Atom.bytes 0
private abbrev ro_off4b0 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off4b0Atom.bytes 0
private abbrev ro_off4c0 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off4c0Atom.bytes 0
private abbrev ro_off4d0 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off4d0Atom.bytes 0
private abbrev ro_off4e0 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off4e0Atom.bytes 0
private abbrev ro_off4f0 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off4f0Atom.bytes 0
private abbrev ro_off500 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off500Atom.bytes 0
private abbrev ro_off510 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off510Atom.bytes 0
private abbrev ro_off520 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off520Atom.bytes 0
private abbrev ro_off530 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off530Atom.bytes 0
private abbrev ro_off540 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off540Atom.bytes 0
private abbrev ro_off550 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off550Atom.bytes 0
private abbrev ro_off560 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off560Atom.bytes 0
private abbrev ro_off570 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off570Atom.bytes 0
private abbrev ro_off580 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off580Atom.bytes 0
private abbrev ro_off590 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off590Atom.bytes 0
private abbrev ro_off5a0 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off5a0Atom.bytes 0
private abbrev ro_off5b0 : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off5b0Atom.bytes 0

private def cbd2CstWork (f : Nat → BitVec 128) (k : Nat) : BitVec 128 :=
  match k with
  | 117 => ro_off5b0 | 118 => ro_off5a0 | 119 => ro_off590 | 120 => ro_off580
  | 121 => ro_off570 | 122 => ro_off560 | 123 => ro_off550 | 124 => ro_off540
  | 125 => ro_off530 | 126 => ro_off520 | 127 => ro_off510 | 128 => ro_off500
  | 129 => ro_off4f0 | 130 => ro_off4e0 | 131 => ro_off4d0 | 132 => ro_off4a0
  | 133 => ro_off490 | 134 => ro_off480 | 135 => ro_off470 | 136 => ro_off460
  | 137 => ro_off4c0 | 138 => ro_off4b0
  | _ => f k

private def hwCbd2RowRaw (lo hi ah : BitVec 128) : Fin 8 → BitVec 128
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

private theorem hwCbd2RowRaw_eq (lo hi ah : BitVec 128) :
    hwCbd2RowRaw lo hi ah = hwCbd2Row lo hi ah := by
  funext c
  have h1 : dup8x16 0xff03#16 = 0xff03ff03ff03ff03ff03ff03ff03ff03#128 := by decide
  have h2 : dup8x16 0xffc3#16 = 0xffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3#128 := by decide
  have h3 : dup8x16 0xfff3#16 = 0xfff3fff3fff3fff3fff3fff3fff3fff3#128 := by decide
  fin_cases c <;> simp [hwCbd2RowRaw, hwCbd2Row, h1, h2, h3]

private def zeroTempCache16Aux : Nat → List (Nat × BitVec 128)
  | 0 => []
  | n + 1 => (4800 - 16 * n, 0#128) :: zeroTempCache16Aux n

private theorem lookupNat_zeroTempCache16Aux (n k : Nat) (hn : n ≤ 32) :
    lookupNat (zeroTempCache16Aux n) (16 * k) =
      if 300 < k + n ∧ k ≤ 300 then some 0#128 else none := by
  induction n with
  | zero => simp [zeroTempCache16Aux, lookupNat]
  | succ m ih =>
    dsimp only [zeroTempCache16Aux, lookupNat]
    have hEq : 4800 - 16 * m = 16 * (300 - m) := by omega
    by_cases hkm : k = 300 - m
    · subst hkm
      have hbt : Nat.beq (4800 - 16 * m) (16 * (300 - m)) = true := by rw [hEq]; exact Nat.beq_refl _
      rw [hbt]; simp; omega
    · have hbf : Nat.beq (4800 - 16 * m) (16 * k) = false := by
        cases hb : Nat.beq (4800 - 16 * m) (16 * k)
        · rfl
        · have := Nat.eq_of_beq_eq_true hb; omega
      rw [hbf, ih (by omega)]
      by_cases h1 : 300 < k + m ∧ k ≤ 300
      · have h2 : 300 < k + (m + 1) ∧ k ≤ 300 := by omega
        simp [h1, h2]
      · have h2 : ¬(300 < k + (m + 1) ∧ k ≤ 300) := by omega
        simp [h1, h2]

private def b148SArgs (prfPtr rHatPtr : BitVec 64) (i half prfOff : Nat) : List SymVal :=
  [ .val (.int .w64 (BitVec.ofNat 64 (256 * half))),
    .val (.int .w64 prfPtr), .val (.int .w64 64434#64), .val (.int .w64 63934#64),
    .val (.int .w64 21438#64), .val (.int .w64 39294#64), .ptr 1 72, .val (.int .w64 18426#64),
    .ptr 0 4304, .val (.int .w64 37463#64), .val (.int .w64 1017#64), .val (.int .w64 24313#64),
    .val (.int .w64 732#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64),
    .val (.int .w64 (rHatPtr + 16#64)), .ptr 2 0, .val (.int .w64 608#64),
    .ptr 0 prfOff,
    .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
    .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
    .val (.int .w64 20159#64), .val (.int .w64 (BitVec.ofNat 64 (i + 1))),
    .val (.int .w64 (BitVec.ofNat 64 i)), .val (.int .w64 64855#64), .val (.int .w64 63994#64) ]

private def b148SArgsFromB147 (prfPtr rHatPtr : BitVec 64) (i : Nat) : List SymVal :=
  [ .val (.int .w64 0#64),
    .val (.int .w64 prfPtr), .val (.int .w64 64434#64), .val (.int .w64 63934#64),
    .val (.int .w64 21438#64), .val (.int .w64 39294#64), .ptr 1 72, .val (.int .w64 18426#64),
    .ptr 0 4304, .val (.int .w64 37463#64), .val (.int .w64 1017#64), .val (.int .w64 24313#64),
    .val (.int .w64 732#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64),
    .val (.int .w64 (rHatPtr + 16#64)), .ptr 2 0, .val (.int .w64 608#64),
    .val (.int .w64 (0#64 ||| prfPtr)),
    .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
    .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
    .val (.int .w64 20159#64), .val (.int .w64 (BitVec.ofNat 64 i + 1#64)),
    .val (.int .w64 (BitVec.ofNat 64 i)), .val (.int .w64 64855#64), .val (.int .w64 63994#64) ]

private theorem b147_step
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls ab0 zetasPtr prfPtr rHatPtr : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {m : BufMem}
    (hSym30 : symAddr 30 = zetasPtr) (hAb0 : ab 0 = ab0)
    (i : Nat) (hi : i < 3)
    (hPrfPtr : prfPtr = ab0 + BitVec.ofNat 64 (2224 + 128 * i))
    (fWork fRHat : Nat → BitVec 128)
    (hMatch : SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr fWork fRHat) m)
    (hNext : ∀ m',
      SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr
        (fun k => if 269 ≤ k ∧ k < 301 then 0#128 else fWork k) fRHat) m' →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 148
        ((b148SArgs prfPtr rHatPtr i 0 (2224 + 128 * i)).map
          (SymVal.eval (loopBases ab0 zetasPtr rHatPtr))) rs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 147
      ((b147SArgs prfPtr rHatPtr i).map (SymVal.eval (loopBases ab0 zetasPtr rHatPtr)))
      rs m arm64BufRawSem := by
  refine bufReaches_runBrChain (bases := loopBases ab0 zetasPtr rHatPtr) (symMap := loopSymMap)
    (allocaMap := loopAllocaMap) 1
    (sargsEnd := b148SArgsFromB147 prfPtr rHatPtr i)
    (sbufsEnd :=
      [ { base := ab0, len := 4816, dq := .full, chunk16 := some fWork,
          cache16 := zeroTempCache16Aux 32 },
        { base := ab0 + 16888#64, len := 8, dq := .full },
        { base := zetasPtr, len := 256, dq := .discarded, constBytes := some zetaAtom.bytes },
        { base := rHatPtr, len := 512, dq := .full, chunk16 := some fRHat } ])
    (mkLoopSbufs_bases ab0 zetasPtr rHatPtr fWork fRHat)
    (loopSymMap_ok ab0 zetasPtr rHatPtr symAddr hSym30)
    (loopAllocaMap_ok ab0 zetasPtr rHatPtr ab hAb0) rfl hMatch ?_
  intro m1 hM1
  have hI1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
    match i, hi with | 0, _ | 1, _ | 2, _ => rfl
  refine bufReaches_args_eq ?_ (hNext m1 (symBufsMatch_flush0 hM1 fun k _ => ?_))
  · match i, hi with
    | 0, _ | 1, _ | 2, _ =>
      simp only [b148SArgsFromB147, b148SArgs, List.map, SymVal.eval, loopBases,
        BitVec.zero_or, hPrfPtr, hI1]
  · dsimp only [mergeCache16]
    rw [lookupNat_zeroTempCache16Aux 32 k (by omega)]
    by_cases hR : 269 ≤ k ∧ k < 301
    · have hR' : 300 < k + 32 ∧ k ≤ 300 := by omega
      simp [hR, hR']
    · have hR' : ¬(300 < k + 32 ∧ k ≤ 300) := by omega
      simp [hR, hR']

private def b150SArgs (prfPtr : BitVec 64) (i half prfOff : Nat)
    (lo0 hi0 ah0 lo1 hi1 ah1 : BitVec 128) : List SymVal :=
  let r0 := hwCbd2RowRaw lo0 hi0 ah0
  let r1 := hwCbd2RowRaw lo1 hi1 ah1
  [ .val (.int .w64 (BitVec.ofNat 64 (256 * half))),
    .val (.int .w64 prfPtr), .ptr 0 1776,
    .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
    .val (.int .w64 39294#64), .ptr 1 72, .val (.int .w64 18426#64), .ptr 0 4304,
    .val (.int .w64 37463#64), .val (.int .w64 1017#64), .val (.int .w64 24313#64),
    .val (.int .w64 732#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64),
    .val (.v128 (simdUshr8h hi0 4 &&& 0x00030003000300030003000300030003#128)),
    .ptr 0 1744, .ptr 2 0, .val (.int .w64 608#64),
    .val (.v128 (simdUshr8h hi1 4 &&& 0x00030003000300030003000300030003#128)),
    .val (.v128 hi1), .val (.v128 (r0 0)),
    .val (.v128 (simdUshr8h hi1 2 &&& 0x00030003000300030003000300030003#128)),
    .val (.v128 (simdUshr8h lo1 2 &&& 0x00030003000300030003000300030003#128)),
    .val (.v128 (lo1 &&& 0x00030003000300030003000300030003#128)),
    .val (.v128 ro_off520), .val (.v128 hi0),
    .val (.v128 0x00030003000300030003000300030003#128),
    .val (.v128 (simdUshr8h hi0 6 &&& 0x00030003000300030003000300030003#128)),
    .val (.v128 (r1 1)), .val (.v128 (simdUshr8h hi1 12 &&& dup8x16 0xfff3#16)),
    .val (.v128 (simdUshr8h lo0 8 &&& dup8x16 0xff03#16)),
    .val (.v128 (r1 2)), .val (.v128 (r1 3)),
    .val (.v128 (simdUshr8h hi0 2)),
    .val (.v128 (ah1 &&& 0x00030003000300030003000300030003#128)),
    .val (.v128 (simdUshr8h hi0 12)), .ptr 0 (prfOff + 64), .val (.v128 ah0),
    .val (.v128 (simdUshr8h lo0 10 &&& dup8x16 0xffc3#16)),
    .val (.v128 (simdUshr8h hi1 6 &&& 0x00030003000300030003000300030003#128)),
    .val (.v128 (r0 1)), .val (.v128 (r0 3)),
    .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
    .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
    .val (.int .w64 20159#64), .val (.int .w64 (BitVec.ofNat 64 (i + 1))),
    .val (.int .w64 (BitVec.ofNat 64 i)), .val (.int .w64 64855#64), .val (.int .w64 63994#64) ]

private def b152SArgsRaw (prfPtr : BitVec 64) (i half prfOff : Nat)
    (r0 r1 : Fin 8 → BitVec 128) (useOr : Bool) : List SymVal :=
  let r1_4 := match useOr with | true => r1 4 ||| r1 4 | false => r1 4
  let r1_5 := match useOr with | true => r1 5 ||| r1 5 | false => r1 5
  [ .val (.int .w64 (BitVec.ofNat 64 (256 * (half + 1)))),
    .val (.int .w64 prfPtr), .ptr 0 (4304 + 256 * half),
    .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
    .val (.int .w64 39294#64), .ptr 1 72, .val (.int .w64 18426#64), .ptr 0 4304,
    .val (.int .w64 37463#64), .val (.int .w64 1017#64), .val (.int .w64 24313#64),
    .val (.int .w64 732#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64),
    .val (.v128 (simdTbl2_16b (r1 0) (r1 1) ro_off580)),
    .ptr 0 1744, .ptr 2 0, .val (.int .w64 608#64),
    .val (.v128 (simdIns32 (simdZip2_8h (r1 0) (r1 1)) 1 (lane32 (simdTbl2_16b (r1 2) (r1 3) ro_off530) 1))),
    .val (.v128 (simdZip2_8h (r1 2) (r1 3))), .val (.v128 ro_off5b0),
    .val (.v128 (simdTbl2_16b (r1 6) (r1 7) ro_off500)),
    .val (.v128 ro_off4e0), .val (.v128 ro_off520),
    .val (.v128 (simdTbl2_16b r1_4 r1_5 ro_off520)),
    .val (.v128 ro_off500), .val (.v128 ro_off560), .val (.v128 ro_off4d0),
    .val (.v128 (simdTrn2_8h (r1 0) (r1 1))),
    .val (.v128 (simdTbl2_16b (r1 0) (r1 1) ro_off4f0)),
    .val (.v128 (simdZip1_8h (r1 6) (r1 7))),
    .val (.v128 (simdTbl2_16b r1_4 r1_5 ro_off4e0)), .val (.v128 ro_off540),
    .ptr 0 (prfOff + 64),
    .val (.v128 (simdIns32 (simdTbl2_16b (r1 4) (r1 5) ro_off5b0) 3 (lane32 (simdZip2_8h (r1 6) (r1 7)) 3))),
    .val (.v128 (simdTrn2_8h r1_4 r1_5)),
    .val (.v128 (simdTbl2_16b (r1 0) (r1 1) ro_off550)),
    .val (.v128 (simdIns32 (simdTrn1_8h r1_4 r1_5) 3 (lane32 (simdTbl2_16b (r1 6) (r1 7) ro_off540) 3))),
    .val (.v128 (simdTbl2_16b (r1 0) (r1 1) ro_off510)),
    .val (.v128 (simdTbl2_16b (r1 6) (r1 7) ro_off4d0)),
    .val (.v128 (simdZip1_8h r1_4 r1_5)),
    .val (.v128 (simdIns32 (simdZip2_8h r1_4 r1_5) 3 (lane32 (simdTrn1_8h (r1 6) (r1 7)) 3))),
    .val (.v128 (simdIns32 (simdTbl2_16b (r1 0) (r1 1) ro_off5a0) 1 (lane32 (simdTbl2_16b (r1 2) (r1 3) ro_off590) 1))),
    .val (.v128 (simdTbl2_16b (r1 6) (r1 7) ro_off560)),
    .val (.bool (decide (half == 1))),
    .val (.v128 (simdTbl2_16b (r0 0) (r0 1) ro_off5a0)),
    .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
    .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
    .val (.int .w64 20159#64), .val (.int .w64 (BitVec.ofNat 64 (i + 1))),
    .val (.int .w64 (BitVec.ofNat 64 i)), .val (.int .w64 64855#64), .val (.int .w64 63994#64) ]

private def b151SpillsCache16 (r0 r1 : Fin 8 → BitVec 128) : List (Nat × BitVec 128) :=
  [ (1472, simdTbl2_16b (r1 2) (r1 3) ro_off570),
    (1648, simdTbl2_16b (r0 0) (r0 1) ro_off510),
    (1600, simdTbl2_16b (r0 2) (r0 3) ro_off590),
    (1488, simdZip2_8h (r1 2) (r1 3)),
    (1504, simdTbl2_16b (r1 2) (r1 3) ro_off530),
    (1616, simdTbl2_16b (r0 2) (r0 3) ro_off530),
    (1664, simdTrn2_8h (r0 2) (r0 3)),
    (1680, simdIns32 (simdTbl2_16b (r0 0) (r0 1) ro_off580) 1 (lane32 (simdTbl2_16b (r0 2) (r0 3) ro_off570) 1)),
    (1520, simdTrn2_8h (r1 2) (r1 3)),
    (1568, simdIns32 (simdTbl2_16b (r1 4) (r1 5) ro_off4c0) 3 (lane32 (simdTbl2_16b (r1 6) (r1 7) ro_off4b0) 3)),
    (1696, simdTbl2_16b (r0 0) (r0 1) ro_off4f0),
    (1536, simdTrn1_8h (r1 2) (r1 3)),
    (1632, simdZip2_8h (r0 0) (r0 1)),
    (1712, simdIns32 (simdTbl2_16b (r0 0) (r0 1) ro_off550) 1 (lane32 (simdZip2_8h (r0 2) (r0 3)) 1)),
    (1808, simdTrn2_8h (r0 0) (r0 1)),
    (1552, simdZip1_8h (r1 2) (r1 3)),
    (1584, simdIns32 (simdZip1_8h (r1 0) (r1 1)) 1 (lane32 (simdTbl2_16b (r1 2) (r1 3) ro_off4a0) 1)),
    (1824, simdZip1_8h (r0 2) (r0 3)),
    (1728, simdTrn1_8h (r0 2) (r0 3)),
    (1760, r0 7), (1744, r0 6),
    (1840, simdTbl2_16b (r0 2) (r0 3) ro_off4a0),
    (1856, simdZip1_8h (r0 0) (r0 1)),
    (1792, r0 5), (1776, r0 4) ]

private def b152Work (f : Nat → BitVec 128) (r0 r1 : Fin 8 → BitVec 128) (k : Nat) : BitVec 128 :=
  mergeCache16 (cbd2CstWork f) (b151SpillsCache16 r0 r1) k

private def b153OutCache16 (half : Nat) (r0 r1 : Fin 8 → BitVec 128) : List (Nat × BitVec 128) :=
  let t0 := hwTranspose8x8 (r0 0) (r0 1) (r0 2) (r0 3) (r0 4) (r0 5) (r0 6) (r0 7)
  let t1 := hwTranspose8x8 (r1 0) (r1 1) (r1 2) (r1 3) (r1 4) (r1 5) (r1 6) (r1 7)
  let b := 4304 + 256 * half
  [ (b + 16, t0 1), (b + 0, t0 0), (b + 48, t0 3), (b + 32, t0 2),
    (b + 80, t0 5), (b + 64, t0 4), (b + 112, t0 7), (b + 96, t0 6),
    (b + 176, t1 3), (b + 160, t1 2), (b + 144, t1 1), (b + 128, t1 0),
    (b + 240, t1 7), (b + 224, t1 6), (b + 208, t1 5), (b + 192, t1 4) ]

private def b152HalfCache16 (half : Nat) (r1 : Fin 8 → BitVec 128) : List (Nat × BitVec 128) :=
  let t1 := hwTranspose8x8 (r1 0) (r1 1) (r1 2) (r1 3) (r1 4) (r1 5) (r1 6) (r1 7)
  let b := 4304 + 256 * half
  [ (b + 176, t1 3), (b + 160, t1 2), (b + 144, t1 1), (b + 128, t1 0),
    (b + 240, t1 7), (b + 224, t1 6), (b + 208, t1 5), (b + 192, t1 4) ]

private def b153SArgs (prfPtr rHatPtr : BitVec 64) (i half prfOff : Nat)
    (r0 : Fin 8 → BitVec 128) : List SymVal :=
  [ .val (.int .w64 (BitVec.ofNat 64 (256 * (half + 1)))),
    .val (.int .w64 prfPtr), .ptr 0 (4304 + 256 * half),
    .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
    .val (.int .w64 39294#64), .ptr 1 72, .val (.int .w64 18426#64), .ptr 0 4304,
    .val (.int .w64 37463#64), .val (.int .w64 1017#64), .val (.int .w64 24313#64),
    .val (.int .w64 732#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64),
    .val (.int .w64 (rHatPtr + 16#64)), .ptr 2 0, .val (.int .w64 608#64),
    .val (.v128 (simdIns32 (simdTrn2_8h (r0 4) (r0 5)) 3 (lane32 (simdTbl2_16b (r0 6) (r0 7) ro_off560) 3))),
    .val (.v128 (simdIns32 (simdTbl2_16b (r0 4) (r0 5) ro_off520) 3 (lane32 (simdZip1_8h (r0 6) (r0 7)) 3))),
    .val (.v128 (simdTbl2_16b (r0 0) (r0 1) ro_off4f0)),
    .val (.v128 (simdTbl2_16b (r0 4) (r0 5) ro_off4e0)),
    .val (.v128 (simdIns32 (simdZip1_8h (r0 4) (r0 5)) 3 (lane32 (simdTbl2_16b (r0 6) (r0 7) ro_off500) 3))),
    .val (.v128 (simdTbl2_16b (r0 4) (r0 5) ro_off4c0)),
    .ptr 0 (prfOff + 64),
    .val (.v128 (simdTbl2_16b (r0 6) (r0 7) ro_off4b0)),
    .val (.v128 (simdTbl2_16b (r0 6) (r0 7) ro_off4d0)),
    .val (.v128 (simdIns32 (simdZip2_8h (r0 4) (r0 5)) 3 (lane32 (simdTrn1_8h (r0 6) (r0 7)) 3))),
    .val (.v128 (simdIns32 (simdTrn1_8h (r0 4) (r0 5)) 3 (lane32 (simdTbl2_16b (r0 6) (r0 7) ro_off540) 3))),
    .val (.v128 (simdTrn2_8h (r0 2) (r0 3))),
    .val (.v128 (simdTbl2_16b (r0 0) (r0 1) ro_off510)),
    .val (.v128 (simdIns32 (simdZip2_8h (r0 0) (r0 1)) 1 (lane32 (simdTbl2_16b (r0 2) (r0 3) ro_off530) 1))),
    .val (.bool (decide (half == 1))),
    .val (.v128 (simdIns64
      (simdIns32 (simdTbl2_16b (r0 0) (r0 1) ro_off5a0) 1 (lane32 (simdTbl2_16b (r0 2) (r0 3) ro_off590) 1))
      1 (lane64 (simdIns32 (simdTbl2_16b (r0 4) (r0 5) ro_off5b0) 3 (lane32 (simdZip2_8h (r0 6) (r0 7)) 3)) 1))),
    .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
    .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
    .val (.int .w64 20159#64), .val (.int .w64 (BitVec.ofNat 64 (i + 1))),
    .val (.int .w64 (BitVec.ofNat 64 i)), .val (.int .w64 64855#64), .val (.int .w64 63994#64) ]

private theorem b152_to_next_case
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls ab0 zetasPtr prfPtr rHatPtr : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {m : BufMem}
    (hSym30 : symAddr 30 = zetasPtr) (hAb0 : ab 0 = ab0)
    (i half prfOff : Nat)
    (fWork fRHat : Nat → BitVec 128) (r0 r1 : Fin 8 → BitVec 128)
    {senv153 : List SymVal}
    (hStep152 : runBrChain mlkemV5Encaps1_l1 loopSymMap loopAllocaMap 1 152
      (b152SArgsRaw prfPtr i half prfOff r0 r1 false)
      [ { base := ab0, len := 4816, dq := .full, chunk16 := some (b152Work fWork r0 r1) },
        { base := ab0 + 16888#64, len := 8, dq := .full, cache8 := [(0, rHatPtr + 16#64)] },
        { base := zetasPtr, len := 256, dq := .discarded, constBytes := some zetaAtom.bytes },
        { base := rHatPtr, len := 512, dq := .full, chunk16 := some fRHat } ] =
      some (153, b153SArgs prfPtr rHatPtr i half prfOff r0,
        [ { base := ab0, len := 4816, dq := .full, chunk16 := some (b152Work fWork r0 r1),
            cache16 := b152HalfCache16 half r1 },
          { base := ab0 + 16888#64, len := 8, dq := .full, cache8 := [(0, rHatPtr + 16#64)] },
          { base := zetasPtr, len := 256, dq := .discarded, constBytes := some zetaAtom.bytes },
          { base := rHatPtr, len := 512, dq := .full, chunk16 := some fRHat } ]))
    (hStep153 : stepMlKemOpsFast loopSymMap loopAllocaMap (mlkemV5Encaps1_l1.blocks[153]!).ops
      (b153SArgs prfPtr rHatPtr i half prfOff r0).reverse
      [ { base := ab0, len := 4816, dq := .full, chunk16 := some (b152Work fWork r0 r1),
          cache16 := b152HalfCache16 half r1 },
        { base := ab0 + 16888#64, len := 8, dq := .full, cache8 := [(0, rHatPtr + 16#64)] },
        { base := zetasPtr, len := 256, dq := .discarded, constBytes := some zetaAtom.bytes },
        { base := rHatPtr, len := 512, dq := .full, chunk16 := some fRHat } ] =
      some (senv153,
        [ { base := ab0, len := 4816, dq := .full, chunk16 := some (b152Work fWork r0 r1),
            cache16 := b153OutCache16 half r0 r1 },
          { base := ab0 + 16888#64, len := 8, dq := .full, cache8 := [(0, rHatPtr + 16#64)] },
          { base := zetasPtr, len := 256, dq := .discarded, constBytes := some zetaAtom.bytes },
          { base := rHatPtr, len := 512, dq := .full, chunk16 := some fRHat } ]))
    (hCond : (symEnvGet senv153 0).eval (loopBases ab0 zetasPtr rHatPtr) = .bool (decide (half = 0)))
    (hMatch : SymBufsMatch
      [ { base := ab0, len := 4816, dq := .full, chunk16 := some (b152Work fWork r0 r1) },
        { base := ab0 + 16888#64, len := 8, dq := .full, cache8 := [(0, rHatPtr + 16#64)] },
        { base := zetasPtr, len := 256, dq := .discarded, constBytes := some zetaAtom.bytes },
        { base := rHatPtr, len := 512, dq := .full, chunk16 := some fRHat } ] m)
    (hNext : ∀ m',
      SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr
        (mergeCache16 (b152Work fWork r0 r1) (b153OutCache16 half r0 r1)) fRHat) m' →
      if decide (half = 0) then
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 148
          (((match (mlkemV5Encaps1_l1.blocks[153]!).term with | .condBr _ _ ta _ _ => ta | _ => []).map
            (symEnvGet senv153)).map (SymVal.eval (loopBases ab0 zetasPtr rHatPtr))) rs m' arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 154
          (((match (mlkemV5Encaps1_l1.blocks[153]!).term with | .condBr _ _ _ _ ea => ea | _ => []).map
            (symEnvGet senv153)).map (SymVal.eval (loopBases ab0 zetasPtr rHatPtr))) rs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 152
      ((b152SArgsRaw prfPtr i half prfOff r0 r1 false).map
        (SymVal.eval (loopBases ab0 zetasPtr rHatPtr))) rs m arm64BufRawSem := by
  refine bufReaches_runBrChain (bases := loopBases ab0 zetasPtr rHatPtr) (symMap := loopSymMap)
    (allocaMap := loopAllocaMap) 1
    (loopBases_4_agree rfl rfl rfl rfl)
    (loopSymMap_ok ab0 zetasPtr rHatPtr symAddr hSym30)
    (loopAllocaMap_ok ab0 zetasPtr rHatPtr ab hAb0) hStep152 hMatch ?_
  intro m1 hM1
  refine bufReaches_condBr_of_stepMlKemOpsFast (bases := loopBases ab0 zetasPtr rHatPtr)
    (symMap := loopSymMap) (allocaMap := loopAllocaMap)
    rfl rfl (loopBases_4_agree rfl rfl rfl rfl)
    (loopSymMap_ok ab0 zetasPtr rHatPtr symAddr hSym30)
    (loopAllocaMap_ok ab0 zetasPtr rHatPtr ab hAb0) hStep153 hCond hM1 ?_
  intro m2 hM2
  have hM2' : SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr
      (mergeCache16 (b152Work fWork r0 r1) (b153OutCache16 half r0 r1)) fRHat) m2 := by
    rcases symBufsMatch_cons_elim hM2 with ⟨c0, t1, rfl, h0, h1⟩
    rcases symBufsMatch_cons_elim h1 with ⟨c1, t2, rfl, h1', hRest⟩
    exact symBufsMatch_cons (SymBuf.Matches.flushCache16 h0)
      (symBufsMatch_cons (SymBuf.Matches.drop_cache8 h1') hRest)
  exact hNext m2 hM2'

private theorem b152_to_next
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls ab0 zetasPtr prfPtr rHatPtr : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {m : BufMem}
    (hSym30 : symAddr 30 = zetasPtr) (hAb0 : ab 0 = ab0)
    (i half prfOff : Nat) (hh : half < 2)
    (fWork fRHat : Nat → BitVec 128) (r0 r1 : Fin 8 → BitVec 128)
    (hMatch : SymBufsMatch
      [ { base := ab0, len := 4816, dq := .full, chunk16 := some (b152Work fWork r0 r1) },
        { base := ab0 + 16888#64, len := 8, dq := .full, cache8 := [(0, rHatPtr + 16#64)] },
        { base := zetasPtr, len := 256, dq := .discarded, constBytes := some zetaAtom.bytes },
        { base := rHatPtr, len := 512, dq := .full, chunk16 := some fRHat } ] m)
    (hNext : ∀ m',
      SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr
        (mergeCache16 (b152Work fWork r0 r1) (b153OutCache16 half r0 r1)) fRHat) m' →
      if half = 0 then
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 148
          ((b148SArgs prfPtr rHatPtr i 1 (prfOff + 64)).map
            (SymVal.eval (loopBases ab0 zetasPtr rHatPtr))) rs m' arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 154
          ((b154SArgs prfPtr rHatPtr i).map
            (SymVal.eval (loopBases ab0 zetasPtr rHatPtr))) rs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 152
      ((b152SArgsRaw prfPtr i half prfOff r0 r1 false).map
        (SymVal.eval (loopBases ab0 zetasPtr rHatPtr))) rs m arm64BufRawSem := by
  match half, hh with
  | 0, _ =>
    exact b152_to_next_case hSym30 hAb0 i 0 prfOff fWork fRHat r0 r1 rfl rfl rfl hMatch
      (fun m' hM' => hNext m' hM')
  | 1, _ =>
    exact b152_to_next_case hSym30 hAb0 i 1 prfOff fWork fRHat r0 r1 rfl rfl rfl hMatch
      (fun m' hM' => hNext m' hM')

set_option maxHeartbeats 400000 in
private theorem b150_to_b152
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls ab0 zetasPtr prfPtr rHatPtr : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {m : BufMem}
    (hSym30 : symAddr 30 = zetasPtr) (hAb0 : ab 0 = ab0)
    (i half prfOff : Nat) (hh : half < 2)
    (fWork fRHat : Nat → BitVec 128) (lo0 hi0 ah0 lo1 hi1 ah1 : BitVec 128)
    (hMatch : SymBufsMatch
      [ { base := ab0, len := 4816, dq := .full, chunk16 := some (cbd2CstWork fWork),
          cache16 := [(1840, simdUshr8h hi1 14), (1856, simdUshr8h hi0 14)] },
        { base := ab0 + 16888#64, len := 8, dq := .full, cache8 := [(0, rHatPtr + 16#64)] },
        { base := zetasPtr, len := 256, dq := .discarded, constBytes := some zetaAtom.bytes },
        { base := rHatPtr, len := 512, dq := .full, chunk16 := some fRHat } ] m)
    (hNext : ∀ m',
      let r0 := hwCbd2RowRaw lo0 hi0 ah0
      let r1 := hwCbd2RowRaw lo1 hi1 ah1
      SymBufsMatch
        [ { base := ab0, len := 4816, dq := .full, chunk16 := some (b152Work fWork r0 r1) },
          { base := ab0 + 16888#64, len := 8, dq := .full, cache8 := [(0, rHatPtr + 16#64)] },
          { base := zetasPtr, len := 256, dq := .discarded, constBytes := some zetaAtom.bytes },
          { base := rHatPtr, len := 512, dq := .full, chunk16 := some fRHat } ] m' →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 152
        ((b152SArgsRaw prfPtr i half prfOff r0 r1 false).map
          (SymVal.eval (loopBases ab0 zetasPtr rHatPtr))) rs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 150
      ((b150SArgs prfPtr i half prfOff lo0 hi0 ah0 lo1 hi1 ah1).map
        (SymVal.eval (loopBases ab0 zetasPtr rHatPtr))) rs m arm64BufRawSem := by
  let r0 := hwCbd2RowRaw lo0 hi0 ah0
  let r1 := hwCbd2RowRaw lo1 hi1 ah1
  have hStep : runBrChain mlkemV5Encaps1_l1 loopSymMap loopAllocaMap 2 150
      (b150SArgs prfPtr i half prfOff lo0 hi0 ah0 lo1 hi1 ah1)
      [ { base := ab0, len := 4816, dq := .full, chunk16 := some (cbd2CstWork fWork),
          cache16 := [(1840, simdUshr8h hi1 14), (1856, simdUshr8h hi0 14)] },
        { base := ab0 + 16888#64, len := 8, dq := .full, cache8 := [(0, rHatPtr + 16#64)] },
        { base := zetasPtr, len := 256, dq := .discarded, constBytes := some zetaAtom.bytes },
        { base := rHatPtr, len := 512, dq := .full, chunk16 := some fRHat } ] =
      some (152, b152SArgsRaw prfPtr i half prfOff r0 r1 true,
        [ { base := ab0, len := 4816, dq := .full, chunk16 := some (cbd2CstWork fWork),
            cache16 := b151SpillsCache16 r0 r1 },
          { base := ab0 + 16888#64, len := 8, dq := .full, cache8 := [(0, rHatPtr + 16#64)] },
          { base := zetasPtr, len := 256, dq := .discarded, constBytes := some zetaAtom.bytes },
          { base := rHatPtr, len := 512, dq := .full, chunk16 := some fRHat } ]) := by
    match half, hh with
    | 0, _ => rfl
    | 1, _ => rfl
  refine bufReaches_runBrChain (bases := loopBases ab0 zetasPtr rHatPtr) (symMap := loopSymMap)
    (allocaMap := loopAllocaMap) 2
    (loopBases_4_agree rfl rfl rfl rfl)
    (loopSymMap_ok ab0 zetasPtr rHatPtr symAddr hSym30)
    (loopAllocaMap_ok ab0 zetasPtr rHatPtr ab hAb0) hStep hMatch ?_
  intro m1 hM1
  refine bufReaches_args_eq ?_ (hNext m1 ?_)
  · simp only [b152SArgsRaw, List.map, r0, r1, BitVec.or_self]
  · rcases symBufsMatch_cons_elim hM1 with ⟨c0, t1, rfl, h0, hRest⟩
    exact symBufsMatch_cons (SymBuf.Matches.flushCache16 h0) hRest

private def b148Senv10 (prfPtr rHatPtr : BitVec 64) (i half prfOff : Nat)
    (c0 c1 c2 c3 : BitVec 128) : List SymVal :=
  [ .val (.v128 c3), .ptr 0 (prfOff + 48), .val (.int .w64 48#64),
    .val (.v128 c2), .ptr 0 (prfOff + 32), .val (.int .w64 32#64),
    .val (.v128 c1), .ptr 0 (prfOff + 16), .val (.int .w64 16#64),
    .val (.v128 c0) ] ++ (b148SArgs prfPtr rHatPtr i half prfOff).reverse

private theorem b148_drop10_and_b149 (ab0 zetasPtr prfPtr rHatPtr : BitVec 64)
    (i half prfOff : Nat) (fWork fRHat : Nat → BitVec 128) (c0 c1 c2 c3 : BitVec 128) :
    let sbufs0 := mkLoopSbufs ab0 zetasPtr rHatPtr (cbd2CstWork fWork) fRHat
    let (lo0, hi0, ah0, lo1, hi1, ah1) := hwCbd2PartARaw c0 c1 c2 c3
    ((stepMlKemOpsFast loopSymMap loopAllocaMap ((mlkemV5Encaps1_l1.blocks[148]!).ops.drop 10)
        (b148Senv10 prfPtr rHatPtr i half prfOff c0 c1 c2 c3) sbufs0).bind
      fun p =>
        let vs := match (mlkemV5Encaps1_l1.blocks[148]!).term with | .br _ vs => vs | _ => []
        stepBlockBrFast mlkemV5Encaps1_l1 loopSymMap loopAllocaMap 149
          (vs.map (symEnvGet p.1)) p.2) =
      some (150,
        b150SArgs prfPtr i half prfOff lo0 hi0 ah0 lo1 hi1 ah1,
        [ { base := ab0, len := 4816, dq := .full, chunk16 := some (cbd2CstWork fWork),
            cache16 := [(1840, simdUshr8h hi1 14), (1856, simdUshr8h hi0 14)] },
          { base := ab0 + 16888#64, len := 8, dq := .full, cache8 := [(0, rHatPtr + 16#64)] },
          { base := zetasPtr, len := 256, dq := .discarded, constBytes := some zetaAtom.bytes },
          { base := rHatPtr, len := 512, dq := .full, chunk16 := some fRHat } ]) :=
  rfl

private theorem b148_take10_eq (ab0 zetasPtr prfPtr rHatPtr : BitVec 64)
    (i half : Nat) (hi : i < 3) (hh : half < 2) (fWork fRHat : Nat → BitVec 128) :
    let idx := 139 + 8 * i + 4 * half
    let prfOff := 2224 + 128 * i + 64 * half
    let sbufs0 := mkLoopSbufs ab0 zetasPtr rHatPtr (cbd2CstWork fWork) fRHat
    stepMlKemOpsFast loopSymMap loopAllocaMap ((mlkemV5Encaps1_l1.blocks[148]!).ops.take 10)
      (b148SArgs prfPtr rHatPtr i half prfOff).reverse sbufs0 =
      some (b148Senv10 prfPtr rHatPtr i half prfOff
        (fWork idx) (fWork (idx + 1)) (fWork (idx + 2)) (fWork (idx + 3)), sbufs0) := by
  match i, hi, half, hh with
  | 0, _, 0, _ | 0, _, 1, _ | 1, _, 0, _ | 1, _, 1, _ | 2, _, 0, _ | 2, _, 1, _ => rfl

private theorem bufReaches_br_split_then_br
    {fn : V4Fn} {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal}
    {allocaMap : AllocaId → Option SymVal} {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    {b nextBlk b2 : BlockId} {blk : V4Block} {nextArgs : List VarId}
    {k : Nat} {sargs senv1 sargs2 : List SymVal}
    {sbufs sbufs1 sbufs2 : List SymBuf} {rs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[b]? = some blk)
    (hTerm : blk.term = .br nextBlk nextArgs)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep1 : stepMlKemOpsFast symMap allocaMap (blk.ops.take k) sargs.reverse sbufs =
      some (senv1, sbufs1))
    (hStep2AndNext :
      ((stepMlKemOpsFast symMap allocaMap (blk.ops.drop k) senv1 sbufs1).bind fun p =>
        stepBlockBrFast fn symMap allocaMap nextBlk (nextArgs.map (symEnvGet p.1)) p.2) =
      some (b2, sargs2, sbufs2))
    (hMatch : SymBufsMatch sbufs m)
    (hNext : ∀ m', SymBufsMatch sbufs2 m' →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b2
        (sargs2.map (SymVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b
      (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem := by
  rw [Option.bind_eq_some_iff] at hStep2AndNext
  rcases hStep2AndNext with ⟨⟨senv2, sbufsMid⟩, hDrop, hNextStep⟩
  refine bufReaches_br_split hBlk hTerm (List.take_append_drop k blk.ops).symm
    hBases hSym hAlloca hStep1 rfl hDrop hMatch ?_
  intro m1 hM1
  have hBases1 := MlKemV5BufSim.stepMlKemOpsFast_preserves_bases hStep1 hBases
  have hBases2 := MlKemV5BufSim.stepMlKemOpsFast_preserves_bases hDrop hBases1
  have hRun : runBrChain fn symMap allocaMap 1 nextBlk (nextArgs.map (symEnvGet senv2)) sbufsMid =
      some (b2, sargs2, sbufs2) := by
    simp only [runBrChain, Option.bind_eq_some_iff]
    exact ⟨_, hNextStep, rfl⟩
  exact bufReaches_runBrChain (bases := bases) (symMap := symMap) (allocaMap := allocaMap)
    1 hBases2 hSym hAlloca hRun hM1 hNext

private theorem b148_blk_eq :
    mlkemV5Encaps1_l1.blocks[148]? = some (mlkemV5Encaps1_l1.blocks[148]!) :=
  rfl

private theorem b148_term_eq :
    (mlkemV5Encaps1_l1.blocks[148]!).term =
      .br 149 (match (mlkemV5Encaps1_l1.blocks[148]!).term with | .br _ vs => vs | _ => []) :=
  rfl

private theorem b148_to_b150
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls ab0 zetasPtr prfPtr rHatPtr : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {m : BufMem}
    (hSym30 : symAddr 30 = zetasPtr) (hAb0 : ab 0 = ab0)
    (i half : Nat) (hi : i < 3) (hh : half < 2)
    (fWork fRHat : Nat → BitVec 128)
    (hMatch : SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr (cbd2CstWork fWork) fRHat) m)
    (hNext : ∀ m',
      let idx := 139 + 8 * i + 4 * half
      let (lo0, hi0, ah0, lo1, hi1, ah1) :=
        hwCbd2PartARaw (fWork idx) (fWork (idx + 1)) (fWork (idx + 2)) (fWork (idx + 3))
      SymBufsMatch
        [ { base := ab0, len := 4816, dq := .full, chunk16 := some (cbd2CstWork fWork),
            cache16 := [(1840, simdUshr8h hi1 14), (1856, simdUshr8h hi0 14)] },
          { base := ab0 + 16888#64, len := 8, dq := .full, cache8 := [(0, rHatPtr + 16#64)] },
          { base := zetasPtr, len := 256, dq := .discarded, constBytes := some zetaAtom.bytes },
          { base := rHatPtr, len := 512, dq := .full, chunk16 := some fRHat } ] m' →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 150
        ((b150SArgs prfPtr i half (2224 + 128 * i + 64 * half)
          lo0 hi0 ah0 lo1 hi1 ah1).map (SymVal.eval (loopBases ab0 zetasPtr rHatPtr)))
        rs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 148
      ((b148SArgs prfPtr rHatPtr i half (2224 + 128 * i + 64 * half)).map
        (SymVal.eval (loopBases ab0 zetasPtr rHatPtr))) rs m arm64BufRawSem :=
  bufReaches_br_split_then_br (k := 10)
    b148_blk_eq b148_term_eq
    (mkLoopSbufs_bases ab0 zetasPtr rHatPtr (cbd2CstWork fWork) fRHat)
    (loopSymMap_ok ab0 zetasPtr rHatPtr symAddr hSym30)
    (loopAllocaMap_ok ab0 zetasPtr rHatPtr ab hAb0)
    (b148_take10_eq ab0 zetasPtr prfPtr rHatPtr i half hi hh fWork fRHat)
    (b148_drop10_and_b149 ab0 zetasPtr prfPtr rHatPtr i half (2224 + 128 * i + 64 * half)
      fWork fRHat (fWork (139 + 8 * i + 4 * half)) (fWork (139 + 8 * i + 4 * half + 1))
      (fWork (139 + 8 * i + 4 * half + 2)) (fWork (139 + 8 * i + 4 * half + 3)))
    hMatch hNext

private theorem word128OfBytesLE_take64 (bs : List (BitVec 8)) (off : Nat) (h : off + 16 ≤ 64) :
    word128OfBytesLE (bs.take 64) off = word128OfBytesLE bs off := by
  have hElem : ∀ d < 16, (bs.take 64).getD (off + d) 0#8 = bs.getD (off + d) 0#8 := by
    intro d hd
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
    rw [ite_eq_left (by omega)]
  simp only [word128OfBytesLE, word64OfBytesLE, word32OfBytesLE]
  have h0 := hElem 0 (by omega); have h1 := hElem 1 (by omega)
  have h2 := hElem 2 (by omega); have h3 := hElem 3 (by omega)
  have h4 := hElem 4 (by omega); have h5 := hElem 5 (by omega)
  have h6 := hElem 6 (by omega); have h7 := hElem 7 (by omega)
  have h8 := hElem 8 (by omega); have h9 := hElem 9 (by omega)
  have h10 := hElem 10 (by omega); have h11 := hElem 11 (by omega)
  have h12 := hElem 12 (by omega); have h13 := hElem 13 (by omega)
  have h14 := hElem 14 (by omega); have h15 := hElem 15 (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

private theorem word128OfBytesLE_drop64 (bs : List (BitVec 8)) (off : Nat) :
    word128OfBytesLE (bs.drop 64) off = word128OfBytesLE bs (64 + off) := by
  have hElem : ∀ d : Nat, (bs.drop 64).getD (off + d) 0#8 = bs.getD (64 + off + d) 0#8 := by
    intro d
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc]
  simp only [word128OfBytesLE, word64OfBytesLE, word32OfBytesLE]
  have h0 := hElem 0; have h1 := hElem 1; have h2 := hElem 2; have h3 := hElem 3
  have h4 := hElem 4; have h5 := hElem 5; have h6 := hElem 6; have h7 := hElem 7
  have h8 := hElem 8; have h9 := hElem 9; have h10 := hElem 10; have h11 := hElem 11
  have h12 := hElem 12; have h13 := hElem 13; have h14 := hElem 14; have h15 := hElem 15
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

private theorem lookupNat_b151SpillsCache16_outside (r0 r1 : Fin 8 → BitVec 128) (k : Nat)
    (hk : k < 92 ∨ 117 ≤ k) :
    lookupNat (b151SpillsCache16 r0 r1) (16 * k) = none := by
  dsimp only [b151SpillsCache16]
  refine lookupNat_none_of_all_ne _ (16 * k) fun p hp => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

private theorem lookupNat_b153OutCache16_outside (half : Nat) (r0 r1 : Fin 8 → BitVec 128) (k : Nat)
    (hk : k < 269 + 16 * half ∨ 285 + 16 * half ≤ k) :
    lookupNat (b153OutCache16 half r0 r1) (16 * k) = none := by
  dsimp only [b153OutCache16]
  refine lookupNat_none_of_all_ne _ (16 * k) fun p hp => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

private theorem lookupNat_out16_hit (b : Nat) (t0 t1 : Fin 8 → BitVec 128) (m : Fin 16) :
    lookupNat
      [ (b + 16, t0 1), (b + 0, t0 0), (b + 48, t0 3), (b + 32, t0 2),
        (b + 80, t0 5), (b + 64, t0 4), (b + 112, t0 7), (b + 96, t0 6),
        (b + 176, t1 3), (b + 160, t1 2), (b + 144, t1 1), (b + 128, t1 0),
        (b + 240, t1 7), (b + 224, t1 6), (b + 208, t1 5), (b + 192, t1 4) ]
      (b + 16 * m.val) =
    some (if h : m.val < 8 then t0 ⟨m.val, h⟩ else t1 ⟨m.val - 8, by omega⟩) := by
  fin_cases m <;>
  · dsimp only [lookupNat]
    simp only [Nat.beq_eq, ↓reduceIte]
    repeat rw [ite_eq_right (by omega)]
    split <;> first | rfl | omega

private theorem mergeCache16_b153OutCache16_hit (f : Nat → BitVec 128) (half : Nat)
    (lo0 hi0 ah0 lo1 hi1 ah1 : BitVec 128) (m : Fin 16) :
    mergeCache16 f (b153OutCache16 half (hwCbd2RowRaw lo0 hi0 ah0) (hwCbd2RowRaw lo1 hi1 ah1))
      (269 + 16 * half + m.val) = hwCbd2PartB lo0 hi0 ah0 lo1 hi1 ah1 m := by
  have hOff : 16 * (269 + 16 * half + m.val) = (4304 + 256 * half) + 16 * m.val := by omega
  dsimp only [mergeCache16, b153OutCache16, hwCbd2PartB]
  rw [hOff, hwCbd2RowRaw_eq lo0 hi0 ah0, hwCbd2RowRaw_eq lo1 hi1 ah1, lookupNat_out16_hit]

private theorem cbd2CstWork_eq_self {f : Nat → BitVec 128}
    (hCst : ∀ k, 117 ≤ k → k < 139 → f k = cbd2CstWork f k) :
    cbd2CstWork f = f := by
  funext k
  by_cases h1 : 117 ≤ k ∧ k < 139
  · exact (hCst k h1.1 h1.2).symm
  · dsimp only [cbd2CstWork]
    split <;> first | rfl | omega

/-- One 64-byte CBD2 half (`b148..b153`, `half ∈ {0, 1}`): composes `b148_to_b150`, `b150_to_b152`,
    and `b152_to_next`, writing `hwCbd2OutVec prf64` into `[269 + 16*half .. +16)` and preserving
    all work-buffer chunks outside `[92..117)` and `[269 + 16*half .. +16)`. -/
private theorem b147_half_step
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls ab0 zetasPtr prfPtr rHatPtr : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {m : BufMem}
    (hSym30 : symAddr 30 = zetasPtr) (hAb0 : ab 0 = ab0)
    (i half : Nat) (hi : i < 3) (hHalf : half < 2)
    (prf64 : List (BitVec 8))
    (fWork fRHat : Nat → BitVec 128)
    (hCst : ∀ k, 117 ≤ k → k < 139 → fWork k = cbd2CstWork fWork k)
    (hPrf64 : ∀ t < 4, fWork (139 + 8 * i + 4 * half + t) = word128OfBytesLE prf64 (16 * t))
    (hMatch : SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr fWork fRHat) m)
    (hNext : ∀ fOut m',
      (∀ k, k < 92 ∨ (117 ≤ k ∧ k < 269) ∨ (269 ≤ k ∧ k < 269 + 16 * half) → fOut k = fWork k) →
      (∀ j : Fin 16, fOut (269 + 16 * half + j.val) = hwCbd2OutVec prf64 j) →
      SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr fOut fRHat) m' →
      if half = 0 then
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 148
          ((b148SArgs prfPtr rHatPtr i 1 (2224 + 128 * i + 64 * half + 64)).map
            (SymVal.eval (loopBases ab0 zetasPtr rHatPtr))) rs m' arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 154
          ((b154SArgs prfPtr rHatPtr i).map
            (SymVal.eval (loopBases ab0 zetasPtr rHatPtr))) rs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 148
      ((b148SArgs prfPtr rHatPtr i half (2224 + 128 * i + 64 * half)).map
        (SymVal.eval (loopBases ab0 zetasPtr rHatPtr))) rs m arm64BufRawSem := by
  have hCstSelf : cbd2CstWork fWork = fWork := cbd2CstWork_eq_self hCst
  have hM' : SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr (cbd2CstWork fWork) fRHat) m := by
    rw [hCstSelf]; exact hMatch
  refine b148_to_b150 hSym30 hAb0 i half hi hHalf fWork fRHat hM' ?_
  intro m2
  dsimp only
  intro hM2
  generalize hp : hwCbd2PartARaw (fWork (139 + 8 * i + 4 * half)) (fWork (139 + 8 * i + 4 * half + 1))
    (fWork (139 + 8 * i + 4 * half + 2)) (fWork (139 + 8 * i + 4 * half + 3)) = p at hM2 ⊢
  refine b150_to_b152 hSym30 hAb0 i half (2224 + 128 * i + 64 * half) hHalf fWork fRHat
    p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 hM2 ?_
  intro m3
  dsimp only
  intro hM3
  refine b152_to_next hSym30 hAb0 i half (2224 + 128 * i + 64 * half) hHalf fWork fRHat
    (hwCbd2RowRaw p.1 p.2.1 p.2.2.1) (hwCbd2RowRaw p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) hM3 ?_
  intro m4 hM4
  refine hNext (mergeCache16 (b152Work fWork (hwCbd2RowRaw p.1 p.2.1 p.2.2.1) (hwCbd2RowRaw p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2))
      (b153OutCache16 half (hwCbd2RowRaw p.1 p.2.1 p.2.2.1) (hwCbd2RowRaw p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2))) m4 ?_ ?_ hM4
  · intro k hk
    dsimp only [mergeCache16, b152Work]
    rw [lookupNat_b153OutCache16_outside half _ _ k (by omega),
        lookupNat_b151SpillsCache16_outside _ _ k (by omega), hCstSelf]
  · intro j
    rcases p with ⟨lo0, hi0, ah0, lo1, hi1, ah1⟩
    have hpEq : (lo0, hi0, ah0, lo1, hi1, ah1) = hwCbd2PartA prf64 := by
      rw [← hp, show 139 + 8 * i + 4 * half = 139 + 8 * i + 4 * half + 0 by omega,
          hPrf64 0 (by omega), hPrf64 1 (by omega), hPrf64 2 (by omega), hPrf64 3 (by omega),
          hwCbd2PartARaw_eq]
    rw [mergeCache16_b153OutCache16_hit _ half lo0 hi0 ah0 lo1 hi1 ah1 j]
    dsimp only [hwCbd2OutVec]
    rw [← hpEq]

/-- Complete Tier-1 `BufReaches` step for one full polynomial iteration (`b147..b172`):
    zeroes `[0x10d0..0x12d0)`, runs 2-half `CBD2` on `prfBs` (`128` B at `fWork (139+8*i..+7)`),
    runs full Forward NTT + Barrett into `rHat[i]` (`buf 3`), preserves `fWork` on
    `k < 92 ∨ (117 ≤ k ∧ k < 269)`, and exits to `b147` (`i + 1`) or `b173 [.int .w64 zetasPtr]`. -/
private theorem b147_to_exit
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls ab0 zetasPtr prfPtr rHatPtr : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {m : BufMem}
    (hSym30 : symAddr 30 = zetasPtr) (hAb0 : ab 0 = ab0)
    (i : Nat) (hi : i < 3)
    (hPrfPtr : prfPtr = ab0 + BitVec.ofNat 64 (2224 + 128 * i))
    (hRHatPtr : rHatPtr = ab0 + 12480#64 + BitVec.ofNat 64 (512 * i))
    (prfBs : List (BitVec 8))
    (fWork fRHat : Nat → BitVec 128)
    (hRo1a0 : fWork 90 = word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0)
    (hRo190 : fWork 91 = word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0)
    (hCst : ∀ k, 117 ≤ k → k < 139 → fWork k = cbd2CstWork fWork k)
    (hPrf : ∀ t < 8, fWork (139 + 8 * i + t) = word128OfBytesLE prfBs (16 * t))
    (hMatch : SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr fWork fRHat) m)
    (hNext : ∀ fWorkOut m',
      (∀ k, k < 92 ∨ (117 ≤ k ∧ k < 269) → fWorkOut k = fWork k) →
      SymBufsMatch (mkLoopSbufs ab0 zetasPtr rHatPtr fWorkOut
        (fun k => PolyVec128 (neonPolyNttBinomial16 (neonCbd2Poly16 prfBs))
          ⟨k % 32, Nat.mod_lt _ (by decide)⟩)) m' →
      if i < 2 then
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 147
          ((b147SArgs (prfPtr + 128#64) (rHatPtr + 512#64) (i + 1)).map
            (SymVal.eval (loopBases ab0 zetasPtr rHatPtr))) rs m' arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 173
          ([.int .w64 zetasPtr]) rs m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 147
      ((b147SArgs prfPtr rHatPtr i).map (SymVal.eval (loopBases ab0 zetasPtr rHatPtr)))
      rs m arm64BufRawSem := by
  refine b147_step hSym30 hAb0 i hi hPrfPtr fWork fRHat hMatch ?_
  intro m1 hM1
  let f1 : Nat → BitVec 128 := fun k => if 269 ≤ k ∧ k < 301 then 0#128 else fWork k
  have hf1_eq : ∀ k, k < 269 → f1 k = fWork k := fun k hk => by
    dsimp only [f1]; rw [ite_eq_right (by omega)]
  have hf1_cst : ∀ k, 117 ≤ k → k < 139 → f1 k = cbd2CstWork f1 k := fun k h1 h2 => by
    have hEq := hf1_eq k (by omega)
    rw [hEq, hCst k h1 h2]
    dsimp only [cbd2CstWork]; split <;> first | rfl | exact hEq.symm
  have hArg0 : 2224 + 128 * i + 64 * 0 = 2224 + 128 * i := by omega
  rw [← hArg0]
  refine b147_half_step hSym30 hAb0 i 0 hi (by omega) (prfBs.take 64) f1 fRHat hf1_cst
    (fun t ht => by
      rw [hf1_eq _ (by omega), show 139 + 8 * i + 4 * 0 + t = 139 + 8 * i + t by omega,
          hPrf t (by omega), word128OfBytesLE_take64 prfBs (16 * t) (by omega)])
    hM1 ?_
  intro f2 m2 hf2_pres hf2_out hM2
  rw [ite_eq_left rfl, show 2224 + 128 * i + 64 * 0 + 64 = 2224 + 128 * i + 64 * 1 by omega]
  have hf2_work : ∀ k, k < 92 ∨ (117 ≤ k ∧ k < 269) → f2 k = fWork k := fun k hk => by
    rw [hf2_pres k (by omega), hf1_eq k (by omega)]
  have hf2_cst : ∀ k, 117 ≤ k → k < 139 → f2 k = cbd2CstWork f2 k := fun k h1 h2 => by
    have hEq := hf2_work k (Or.inr ⟨h1, by omega⟩)
    rw [hEq, hCst k h1 h2]
    dsimp only [cbd2CstWork]; split <;> first | rfl | exact hEq.symm
  refine b147_half_step hSym30 hAb0 i 1 hi (by omega) (prfBs.drop 64) f2 fRHat hf2_cst
    (fun t ht => by
      rw [hf2_work _ (Or.inr ⟨by omega, by omega⟩),
          show 139 + 8 * i + 4 * 1 + t = 139 + 8 * i + (4 + t) by omega,
          hPrf (4 + t) (by omega), word128OfBytesLE_drop64 prfBs (16 * t),
          show 64 + 16 * t = 16 * (4 + t) by omega])
    hM2 ?_
  intro f3 m3 hf3_pres hf3_out hM3
  rw [ite_eq_right (by omega)]
  have hf3_work : ∀ k, k < 92 ∨ (117 ≤ k ∧ k < 269) → f3 k = fWork k := fun k hk => by
    rw [hf3_pres k (by omega), hf2_work k hk]
  have hf3_poly : ∀ j : Fin 32, f3 (269 + j.val) = PolyVec128 (neonCbd2Poly16 prfBs) j := by
    intro j
    rw [← hwCbd2Full_eq_polyVec128 prfBs j]
    by_cases hj : j.val < 16
    · rw [dite_eq_left hj, hf3_pres (269 + j.val) (Or.inr (Or.inr (by omega)))]
      simpa only [Nat.mul_zero, Nat.add_zero] using hf2_out ⟨j.val, hj⟩
    · rw [dite_eq_right hj, show 269 + j.val = 269 + 16 * 1 + (j.val - 16) by omega]
      exact hf3_out ⟨j.val - 16, by omega⟩
  refine b154_to_exit hSym30 hAb0 i hi hRHatPtr f3 fRHat (neonCbd2Poly16 prfBs)
    (FromSeedCbdPure.neonCbd2Poly16_size prfBs)
    (by rw [hf3_work 90 (Or.inl (by omega)), hRo1a0, ← ro_eq_3e0])
    (by rw [hf3_work 91 (Or.inl (by omega)), hRo190, ← ro_eq_3d0])
    hf3_poly hM3 ?_
  intro fWorkOut m4 hPresOut hM4
  exact hNext fWorkOut m4 (fun k hk => by rw [hPresOut k (by omega), hf3_work k hk]) hM4

/-! ## 8. Piece F (`b147..b172` → `b173`): Outer 3-Polynomial Loop in `arm64WpPromotedBlock` -/

private theorem encodeLE_w128_eq_leBytes128 (v : BitVec 128) :
    Val.encodeLE .w128 (.v128 v) = leBytes128 v := by
  rfl

private theorem bytes_drop_eq_vecs128BytesFrom {bs : List (BitVec 8)} {vecs : Fin 32 → BitVec 128}
    (n : Nat) : ∀ k, k + n = 32 → bs.length = 512 →
    (∀ j < 32, (bs.drop (16 * j)).take 16 =
      leBytes128 (vecs ⟨j % 32, Nat.mod_lt _ (by decide)⟩)) →
    bs.drop (16 * k) = Encaps1Defs.vecs128BytesFrom vecs k n := by
  induction n with
  | zero =>
    intro k hk hLen _
    have hGe : bs.length ≤ 16 * k := by omega
    rw [List.drop_eq_nil_of_le hGe]; rfl
  | succ m ih =>
    intro k hk hLen hChunk
    dsimp only [Encaps1Defs.vecs128BytesFrom]
    rw [← List.take_append_drop 16 (bs.drop (16 * k)), List.drop_drop,
        show 16 * k + 16 = 16 * (k + 1) by omega]
    rw [hChunk k (by omega), ih (k + 1) (by omega) hLen hChunk]

private theorem bytes_eq_poly16VecBytes {bs : List (BitVec 8)} {p : Poly16}
    (hLen : bs.length = 512)
    (hChunk : ∀ k < 32, (bs.drop (16 * k)).take 16 =
      leBytes128 (PolyVec128 p ⟨k % 32, Nat.mod_lt _ (by decide)⟩)) :
    bs = poly16VecBytes p := by
  dsimp only [poly16VecBytes, vecs128Bytes]
  have h0 := bytes_drop_eq_vecs128BytesFrom (bs := bs) (vecs := PolyVec128 p) 32 0 rfl hLen hChunk
  simpa only [Nat.mul_zero, List.drop_zero] using h0

private theorem symBuf_matches_chunk16_of_fn {base : BitVec 64} {dq : Dfrac} {len : Nat}
    {bs : List (BitVec 8)} {f : Nat → BitVec 128}
    (hLen : bs.length = len) (hB : len ≤ 2 ^ 64)
    (hC : ∀ k, 16 * k + 16 ≤ len → (bs.drop (16 * k)).take 16 = leBytes128 (f k)) :
    SymBuf.Matches { base := base, len := len, dq := dq, chunk16 := some f } (.init base dq bs) :=
  ⟨bs, rfl, hLen, hB, fun _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h),
    fun _ k h _ hLt => by cases h; rw [encodeLE_w128_eq_leBytes128]; exact hC k hLt⟩

private theorem symBuf_matches_init_chunk16_of_bytes {base : BitVec 64} {len : Nat}
    {bs : List (BitVec 8)} (hLen : bs.length = len) (hB : len ≤ 2 ^ 64) :
    SymBuf.Matches
      { base := base, len := len, dq := .full,
        chunk16 := some (fun k => word128OfBytesLE bs (16 * k)) } (.init base .full bs) :=
  symBuf_matches_chunk16_of_fn hLen hB fun k hk =>
    (AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)).symm

private theorem symBuf_matches_scratch_len {base : BitVec 64} {len : Nat}
    {bs : List (BitVec 8)} (hLen : bs.length = len) (hB : len ≤ 2 ^ 64) :
    SymBuf.Matches { base := base, len := len, dq := .full } (.init base .full bs) :=
  ⟨bs, rfl, hLen, hB, fun _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h),
    fun _ _ h => (by cases h)⟩

private theorem symBuf_matches_elim_chunk16 {base : BitVec 64} {len : Nat}
    {f : Nat → BitVec 128} {c : BufCell}
    (hM : SymBuf.Matches { base := base, len := len, dq := .full, chunk16 := some f } c) :
    ∃ bs : List (BitVec 8), c = .init base .full bs ∧ bs.length = len ∧
      ∀ k, 16 * k + 16 ≤ len → (bs.drop (16 * k)).take 16 = leBytes128 (f k) := by
  rcases hM with ⟨bs, rfl, hLen, _, _, _, _, hCh⟩
  refine ⟨bs, rfl, hLen, fun k hk => ?_⟩
  have hC := hCh f k rfl rfl hk
  rwa [encodeLE_w128_eq_leBytes128] at hC

private theorem symBuf_matches_elim_scratch {base : BitVec 64} {len : Nat} {c : BufCell}
    (hM : SymBuf.Matches { base := base, len := len, dq := .full } c) :
    ∃ bs : List (BitVec 8), c = .init base .full bs ∧ bs.length = len := by
  rcases hM with ⟨bs, rfl, hLen, _⟩
  exact ⟨bs, rfl, hLen⟩

private theorem symBuf_matches_elim_const {base : BitVec 64} {cb : List (BitVec 8)} {c : BufCell}
    (hM : SymBuf.Matches { base := base, len := cb.length, dq := .discarded, constBytes := some cb } c) :
    c = .init base .discarded cb := by
  rcases hM with ⟨bs, rfl, _, _, hCb, _, _, _⟩
  rw [hCb cb rfl]

/-- Lift one polynomial iteration `b147_to_exit` from Tier-1 `BufReaches` into
    `arm64WpPromotedBlock` under `keptAllocaPlan 16896`. -/
private theorem b147_iter_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {prfPtr rHatPtr : BitVec 64}
    (i : Nat) (hi : i < 3)
    (hPrfPtr : prfPtr = ab 0 + BitVec.ofNat 64 (2224 + 128 * i))
    (hRHatPtr : rHatPtr = ab 0 + 12480#64 + BitVec.ofNat 64 (512 * i))
    (prfBs workBytes spill8 rHatBytes : List (BitVec 8))
    (fWork : Nat → BitVec 128)
    (hWorkLen : workBytes.length = 4816)
    (hSpillLen : spill8.length = 8)
    (hRHatLen : rHatBytes.length = 512)
    (hWorkChunk : ∀ k, 16 * k + 16 ≤ 4816 → (workBytes.drop (16 * k)).take 16 = leBytes128 (fWork k))
    (hRo1a0 : fWork 90 = word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0)
    (hRo190 : fWork 91 = word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0)
    (hCst : ∀ k, 117 ≤ k → k < 139 → fWork k = cbd2CstWork fWork k)
    (hPrf : ∀ t < 8, fWork (139 + 8 * i + t) = word128OfBytesLE prfBs (16 * t))
    (hCont : ∀ workBytes' spill8' (fWorkOut : Nat → BitVec 128),
      workBytes'.length = 4816 →
      spill8'.length = 8 →
      (∀ k, 16 * k + 16 ≤ 4816 → (workBytes'.drop (16 * k)).take 16 = leBytes128 (fWorkOut k)) →
      (∀ k, k < 92 ∨ (117 ≤ k ∧ k < 269) → fWorkOut k = fWork k) →
      (ptsTo (ab 0) .full workBytes' ∗
       ptsTo (ab 0 + 16888#64) .full spill8' ∗
       ptsTo (envCtx.symAddr 30) .discarded zetaAtom.bytes ∗
       ptsTo rHatPtr .full (poly16VecBytes (neonPolyNttBinomial16 (neonCbd2Poly16 prfBs))) ∗
       F) ⊢
        if i < 2 then
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
            post tailPost 147
            ((b147SArgs (prfPtr + 128#64) (rHatPtr + 512#64) (i + 1)).map
              (SymVal.eval (loopBases (ab 0) (envCtx.symAddr 30) rHatPtr))) []
        else
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
            post tailPost 173 [.int .w64 (envCtx.symAddr 30)] []) :
    (ptsTo (ab 0) .full workBytes ∗
     ptsTo (ab 0 + 16888#64) .full spill8 ∗
     ptsTo (envCtx.symAddr 30) .discarded zetaAtom.bytes ∗
     ptsTo rHatPtr .full rHatBytes ∗
     F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
        post tailPost 147
        ((b147SArgs prfPtr rHatPtr i).map
          (SymVal.eval (loopBases (ab 0) (envCtx.symAddr 30) rHatPtr))) [] := by
  let zetasPtr := envCtx.symAddr 30
  let pOut := neonPolyNttBinomial16 (neonCbd2Poly16 prfBs)
  let fRHat0 : Nat → BitVec 128 := fun k => word128OfBytesLE rHatBytes (16 * k)
  let m0 : BufMem :=
    [ .init (ab 0) .full workBytes,
      .init (ab 0 + 16888#64) .full spill8,
      .init zetasPtr .discarded zetaAtom.bytes,
      .init rHatPtr .full rHatBytes ]
  have hM0 : SymBufsMatch (mkLoopSbufs (ab 0) zetasPtr rHatPtr fWork fRHat0) m0 := by
    dsimp only [mkLoopSbufs, m0]
    refine symBufsMatch_cons
      (symBuf_matches_chunk16_of_fn hWorkLen (by omega) hWorkChunk)
      (symBufsMatch_cons (symBuf_matches_scratch_len hSpillLen (by omega))
      (symBufsMatch_cons ?_
      (symBufsMatch_cons (symBuf_matches_init_chunk16_of_bytes hRHatLen (by omega))
        symBufsMatch_nil)))
    have h2 := MlKemV5BufSim.SymBuf.Matches.init_constBytes (base := zetasPtr)
      (dq := .discarded) (bs := zetaAtom.bytes) (by decide)
    exact (show zetaAtom.bytes.length = 256 by decide) ▸ h2
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    match out with
    | .jump nb nvs nrs =>
      nrs = [] ∧
      (if i < 2 then
        nb = 147 ∧ nvs = (b147SArgs (prfPtr + 128#64) (rHatPtr + 512#64) (i + 1)).map
          (SymVal.eval (loopBases (ab 0) zetasPtr rHatPtr))
      else
        nb = 173 ∧ nvs = [.int .w64 zetasPtr]) ∧
      ∃ fWorkOut,
        (∀ k, k < 92 ∨ (117 ≤ k ∧ k < 269) → fWorkOut k = fWork k) ∧
        SymBufsMatch (mkLoopSbufs (ab 0) zetasPtr rHatPtr fWorkOut
          (fun k => PolyVec128 pOut ⟨k % 32, Nat.mod_lt _ (by decide)⟩)) m'
    | .ret _ _ => False
  have hReach : BufReaches (promoteFn mlkemV5Encaps1_l1 (keptAllocaPlan 16896))
      envCtx.symAddr ab cfg.tlsBase Stop 147
      ((b147SArgs prfPtr rHatPtr i).map (SymVal.eval (loopBases (ab 0) zetasPtr rHatPtr)))
      [] m0 arm64BufRawSem := by
    refine bufReaches_keptAllocaPlan ?_
    refine b147_to_exit rfl rfl i hi hPrfPtr hRHatPtr prfBs fWork fRHat0 hRo1a0 hRo190 hCst hPrf hM0 ?_
    intro fWorkOut m' hPres hM'
    by_cases hi2 : i < 2
    · rw [ite_eq_left hi2]
      exact BufReachesAux.done _ _ _ _ (by dsimp only [Stop]; rw [ite_eq_left hi2]; exact ⟨rfl, ⟨rfl, rfl⟩, fWorkOut, hPres, hM'⟩)
    · rw [ite_eq_right hi2]
      exact BufReachesAux.done _ _ _ _ (by dsimp only [Stop]; rw [ite_eq_right hi2]; exact ⟨rfl, ⟨rfl, rfl⟩, fWorkOut, hPres, hM'⟩)
  have hWp := arm64WpPromotedBlock_of_bufReaches (fn := mlkemV5Encaps1_l1)
    (plan := keptAllocaPlan 16896) Encaps1V5Prologue.encaps1V5_keptPlan_valid
    (post := post) (tailPost := tailPost) (F := F) hReach
    (fun nb nvs nrs m' hStop => by
      rcases hStop with ⟨rfl, hTarget, fWorkOut, hPres, hM'⟩
      rcases symBufsMatch_cons_elim hM' with ⟨c0, t1, rfl, h0, h1⟩
      rcases symBufsMatch_cons_elim h1 with ⟨c1, t2, rfl, h1', h2⟩
      rcases symBufsMatch_cons_elim h2 with ⟨c2, t3, rfl, h2', h3⟩
      rcases symBufsMatch_cons_elim h3 with ⟨c3, t4, rfl, h3', h4⟩
      rw [MlKemV5BufSim.symBufsMatch_nil_elim h4]
      rcases symBuf_matches_elim_chunk16 h0 with ⟨workBytes', rfl, hWLen', hWCh'⟩
      rcases symBuf_matches_elim_scratch h1' with ⟨spill8', rfl, hSLen'⟩
      have hC2 := symBuf_matches_elim_const
        ((show zetaAtom.bytes.length = 256 by decide).symm ▸ h2')
      subst hC2
      rcases symBuf_matches_elim_chunk16 h3' with ⟨rHatBytes', rfl, hRLen', hRCh'⟩
      have hRHatEq : rHatBytes' = poly16VecBytes pOut :=
        bytes_eq_poly16VecBytes hRLen' fun k hk => hRCh' k (by omega)
      subst hRHatEq
      have hK := hCont workBytes' spill8' fWorkOut hWLen' hSLen' hWCh' hPres
      by_cases hi2 : i < 2
      · rw [ite_eq_left hi2] at hTarget hK
        rcases hTarget with ⟨rfl, rfl⟩
        exact (by simp only [interpBufMem, interpBufCell, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo, arm64V4Arch_logic_emp, zetasPtr, pOut]; sep_perm : _ ⊢ _).trans hK
      · rw [ite_eq_right hi2] at hTarget hK
        rcases hTarget with ⟨rfl, rfl⟩
        exact (by simp only [interpBufMem, interpBufCell, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo, arm64V4Arch_logic_emp, zetasPtr, pOut]; sep_perm : _ ⊢ _).trans hK)
    (fun _ _ _ hFalse => False.elim hFalse)
  exact (by simp only [m0, interpBufMem, interpBufCell, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo, arm64V4Arch_logic_emp, zetasPtr]; sep_perm : _ ⊢ _).trans hWp

/-- Complete outer 3-polynomial loop (`b147..b172` → `b173`) in `arm64WpPromotedBlock`:
    computes all three `rHat[0..2]` at `ab 0 + 0x30c0`, preserves `workBytes` on
    `k < 92 ∨ (117 ≤ k ∧ k < 269)`, and hands off to `b173 [.int .w64 (envCtx.symAddr 30)] []`. -/
private theorem b147_loop_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp}
    (prfBs : Fin 3 → List (BitVec 8))
    (workBytes spill8 rHat0 rHat1 rHat2 : List (BitVec 8))
    (fWork : Nat → BitVec 128)
    (hWorkLen : workBytes.length = 4816)
    (hSpillLen : spill8.length = 8)
    (hR0Len : rHat0.length = 512) (hR1Len : rHat1.length = 512) (hR2Len : rHat2.length = 512)
    (hWorkChunk : ∀ k, 16 * k + 16 ≤ 4816 → (workBytes.drop (16 * k)).take 16 = leBytes128 (fWork k))
    (hRo1a0 : fWork 90 = word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0)
    (hRo190 : fWork 91 = word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0)
    (hCst : ∀ k, 117 ≤ k → k < 139 → fWork k = cbd2CstWork fWork k)
    (hPrf : ∀ i : Fin 3, ∀ t < 8, fWork (139 + 8 * i.val + t) = word128OfBytesLE (prfBs i) (16 * t))
    (hCont : ∀ workBytes' spill8' (fWorkOut : Nat → BitVec 128),
      workBytes'.length = 4816 →
      spill8'.length = 8 →
      (∀ k, 16 * k + 16 ≤ 4816 → (workBytes'.drop (16 * k)).take 16 = leBytes128 (fWorkOut k)) →
      (∀ k, k < 92 ∨ (117 ≤ k ∧ k < 269) → fWorkOut k = fWork k) →
      (ptsTo (ab 0) .full workBytes' ∗
       ptsTo (ab 0 + 16888#64) .full spill8' ∗
       ptsTo (envCtx.symAddr 30) .discarded zetaAtom.bytes ∗
       ptsTo (ab 0 + 12480#64) .full (poly16VecBytes (neonPolyNttBinomial16 (neonCbd2Poly16 (prfBs 0)))) ∗
       ptsTo (ab 0 + 12992#64) .full (poly16VecBytes (neonPolyNttBinomial16 (neonCbd2Poly16 (prfBs 1)))) ∗
       ptsTo (ab 0 + 13504#64) .full (poly16VecBytes (neonPolyNttBinomial16 (neonCbd2Poly16 (prfBs 2)))) ∗
       F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
          post tailPost 173 [.int .w64 (envCtx.symAddr 30)] []) :
    (ptsTo (ab 0) .full workBytes ∗
     ptsTo (ab 0 + 16888#64) .full spill8 ∗
     ptsTo (envCtx.symAddr 30) .discarded zetaAtom.bytes ∗
     ptsTo (ab 0 + 12480#64) .full rHat0 ∗
     ptsTo (ab 0 + 12992#64) .full rHat1 ∗
     ptsTo (ab 0 + 13504#64) .full rHat2 ∗
     F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
        post tailPost 147
        ((b147SArgs (ab 0 + 2224#64) (ab 0 + 12480#64) 0).map
          (SymVal.eval (loopBases (ab 0) (envCtx.symAddr 30) (ab 0 + 12480#64)))) [] := by
  -- Iteration i = 0
  have hStep0 := b147_iter_wp (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
    (post := post) (tailPost := tailPost)
    (F := ptsTo (ab 0 + 12992#64) .full rHat1 ∗ ptsTo (ab 0 + 13504#64) .full rHat2 ∗ F)
    (prfPtr := ab 0 + 2224#64) (rHatPtr := ab 0 + 12480#64)
    0 (by omega) (by rfl) (by simp) (prfBs 0) workBytes spill8 rHat0 fWork
    hWorkLen hSpillLen hR0Len hWorkChunk hRo1a0 hRo190 hCst (hPrf 0) ?_
  · exact (by sep_perm : _ ⊢ _).trans hStep0
  intro w1 s1 f1 hW1Len hS1Len hW1Ch hPres1
  rw [ite_eq_left (by omega)]
  have hArgs01 :
      (b147SArgs (ab 0 + 2224#64 + 128#64) (ab 0 + 12480#64 + 512#64) 1).map
        (SymVal.eval (loopBases (ab 0) (envCtx.symAddr 30) (ab 0 + 12480#64))) =
      (b147SArgs (ab 0 + 2352#64) (ab 0 + 12992#64) 1).map
        (SymVal.eval (loopBases (ab 0) (envCtx.symAddr 30) (ab 0 + 12992#64))) := by
    simp only [b147SArgs, List.map, SymVal.eval, loopBases, BitVec.add_assoc]
    rfl
  rw [hArgs01]
  -- Iteration i = 1
  have hCst1 : ∀ k, 117 ≤ k → k < 139 → f1 k = cbd2CstWork f1 k := fun k h1 h2 => by
    have hEq := hPres1 k (Or.inr ⟨h1, by omega⟩)
    rw [hEq, hCst k h1 h2]
    dsimp only [cbd2CstWork]; split <;> first | rfl | exact hEq.symm
  have hStep1 := b147_iter_wp (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
    (post := post) (tailPost := tailPost)
    (F := ptsTo (ab 0 + 12480#64) .full
        (poly16VecBytes (neonPolyNttBinomial16 (neonCbd2Poly16 (prfBs 0)))) ∗
      ptsTo (ab 0 + 13504#64) .full rHat2 ∗ F)
    (prfPtr := ab 0 + 2352#64) (rHatPtr := ab 0 + 12992#64)
    1 (by omega) (by rfl) (by rw [BitVec.add_assoc]; rfl) (prfBs 1) w1 s1 rHat1 f1
    hW1Len hS1Len hR1Len hW1Ch
    (by rw [hPres1 90 (Or.inl (by omega))]; exact hRo1a0)
    (by rw [hPres1 91 (Or.inl (by omega))]; exact hRo190)
    hCst1
    (fun t ht => by rw [hPres1 _ (Or.inr ⟨by omega, by omega⟩)]; exact hPrf 1 t ht) ?_
  · exact (by sep_perm : _ ⊢ _).trans hStep1
  intro w2 s2 f2 hW2Len hS2Len hW2Ch hPres2
  rw [ite_eq_left (by omega)]
  have hArgs12 :
      (b147SArgs (ab 0 + 2352#64 + 128#64) (ab 0 + 12992#64 + 512#64) 2).map
        (SymVal.eval (loopBases (ab 0) (envCtx.symAddr 30) (ab 0 + 12992#64))) =
      (b147SArgs (ab 0 + 2480#64) (ab 0 + 13504#64) 2).map
        (SymVal.eval (loopBases (ab 0) (envCtx.symAddr 30) (ab 0 + 13504#64))) := by
    simp only [b147SArgs, List.map, SymVal.eval, loopBases, BitVec.add_assoc]
    rfl
  rw [hArgs12]
  -- Iteration i = 2
  have hPres12 : ∀ k, k < 92 ∨ (117 ≤ k ∧ k < 269) → f2 k = fWork k := fun k hk => by
    rw [hPres2 k hk, hPres1 k hk]
  have hCst2 : ∀ k, 117 ≤ k → k < 139 → f2 k = cbd2CstWork f2 k := fun k h1 h2 => by
    have hEq := hPres12 k (Or.inr ⟨h1, by omega⟩)
    rw [hEq, hCst k h1 h2]
    dsimp only [cbd2CstWork]; split <;> first | rfl | exact hEq.symm
  have hStep2 := b147_iter_wp (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
    (post := post) (tailPost := tailPost)
    (F := ptsTo (ab 0 + 12480#64) .full
        (poly16VecBytes (neonPolyNttBinomial16 (neonCbd2Poly16 (prfBs 0)))) ∗
      ptsTo (ab 0 + 12992#64) .full
        (poly16VecBytes (neonPolyNttBinomial16 (neonCbd2Poly16 (prfBs 1)))) ∗ F)
    (prfPtr := ab 0 + 2480#64) (rHatPtr := ab 0 + 13504#64)
    2 (by omega) (by rfl) (by rw [BitVec.add_assoc]; rfl) (prfBs 2) w2 s2 rHat2 f2
    hW2Len hS2Len hR2Len hW2Ch
    (by rw [hPres12 90 (Or.inl (by omega))]; exact hRo1a0)
    (by rw [hPres12 91 (Or.inl (by omega))]; exact hRo190)
    hCst2
    (fun t ht => by rw [hPres12 _ (Or.inr ⟨by omega, by omega⟩)]; exact hPrf 2 t ht) ?_
  · exact (by sep_perm : _ ⊢ _).trans hStep2
  intro w3 s3 f3 hW3Len hS3Len hW3Ch hPres3
  rw [ite_eq_right (by omega)]
  have hPresAll : ∀ k, k < 92 ∨ (117 ≤ k ∧ k < 269) → f3 k = fWork k := fun k hk => by
    rw [hPres3 k hk, hPres12 k hk]
  exact (by sep_perm : _ ⊢ _).trans (hCont w3 s3 f3 hW3Len hS3Len hW3Ch hPresAll)

/-! ## 9. Piece G (`b144` ops `51..138` + `b145` + `b146` → `b147`): Rodata & PRF Copy Setup -/

private def setupBases (envCtx : Arm64EnvCtx) (ab0 : BitVec 64) (idx : Nat) : BitVec 64 :=
  if idx == 0 then ab0
  else if idx ≤ 22 then envCtx.symAddr (idx + 7)
  else if idx == 23 then envCtx.symAddr 31
  else if idx == 24 then envCtx.symAddr 32
  else envCtx.symAddr 30

private def setupSymMap (s : SymId) : Option SymVal :=
  if s == 30 then some (.ptr 25 0)
  else if s == 31 then some (.ptr 23 0)
  else if s == 32 then some (.ptr 24 0)
  else if 8 ≤ s && s ≤ 29 then some (.ptr (s - 7) 0)
  else none

private def setupAllocaMap (slot : AllocaId) : Option SymVal :=
  if slot == 0 then some (.ptr 0 0) else none

private def setupRoAtomBytes (idx : Nat) : List (BitVec 8) :=
  match idx with
  | 1  => libcrux_ml_kem_cst16_off70Atom.bytes
  | 2  => libcrux_ml_kem_cst16_offc0Atom.bytes
  | 3  => libcrux_ml_kem_cst16_offe0Atom.bytes
  | 4  => libcrux_ml_kem_cst16_offf0Atom.bytes
  | 5  => libcrux_ml_kem_cst16_off100Atom.bytes
  | 6  => libcrux_ml_kem_cst16_off110Atom.bytes
  | 7  => libcrux_ml_kem_cst16_off120Atom.bytes
  | 8  => libcrux_ml_kem_cst16_off130Atom.bytes
  | 9  => libcrux_ml_kem_cst16_off140Atom.bytes
  | 10 => libcrux_ml_kem_cst16_off150Atom.bytes
  | 11 => libcrux_ml_kem_cst16_off30Atom.bytes
  | 12 => libcrux_ml_kem_cst16_off160Atom.bytes
  | 13 => libcrux_ml_kem_cst16_off40Atom.bytes
  | 14 => libcrux_ml_kem_cst16_off170Atom.bytes
  | 15 => libcrux_ml_kem_cst16_off50Atom.bytes
  | 16 => libcrux_ml_kem_cst16_off180Atom.bytes
  | 17 => libcrux_ml_kem_cst16_off60Atom.bytes
  | 18 => libcrux_ml_kem_cst16_off80Atom.bytes
  | 19 => libcrux_ml_kem_cst16_off90Atom.bytes
  | 20 => libcrux_ml_kem_cst16_offa0Atom.bytes
  | 21 => libcrux_ml_kem_cst16_offb0Atom.bytes
  | 22 => libcrux_ml_kem_cst16_offd0Atom.bytes
  | 23 => libcrux_ml_kem_cst16_off190Atom.bytes
  | 24 => libcrux_ml_kem_cst16_off1a0Atom.bytes
  | _  => []

private def mkSetupRoSymBuf (envCtx : Arm64EnvCtx) (ab0 : BitVec 64) (idx : Nat) : SymBuf :=
  { base := setupBases envCtx ab0 idx, len := 16, dq := .discarded,
    chunk16 := some (fun _ => word128OfBytesLE (setupRoAtomBytes idx) 0) }

private def mkSetupRoSymBufs (envCtx : Arm64EnvCtx) (ab0 : BitVec 64) : List SymBuf :=
  [ mkSetupRoSymBuf envCtx ab0 1,  mkSetupRoSymBuf envCtx ab0 2,
    mkSetupRoSymBuf envCtx ab0 3,  mkSetupRoSymBuf envCtx ab0 4,
    mkSetupRoSymBuf envCtx ab0 5,  mkSetupRoSymBuf envCtx ab0 6,
    mkSetupRoSymBuf envCtx ab0 7,  mkSetupRoSymBuf envCtx ab0 8,
    mkSetupRoSymBuf envCtx ab0 9,  mkSetupRoSymBuf envCtx ab0 10,
    mkSetupRoSymBuf envCtx ab0 11, mkSetupRoSymBuf envCtx ab0 12,
    mkSetupRoSymBuf envCtx ab0 13, mkSetupRoSymBuf envCtx ab0 14,
    mkSetupRoSymBuf envCtx ab0 15, mkSetupRoSymBuf envCtx ab0 16,
    mkSetupRoSymBuf envCtx ab0 17, mkSetupRoSymBuf envCtx ab0 18,
    mkSetupRoSymBuf envCtx ab0 19, mkSetupRoSymBuf envCtx ab0 20,
    mkSetupRoSymBuf envCtx ab0 21, mkSetupRoSymBuf envCtx ab0 22,
    mkSetupRoSymBuf envCtx ab0 23, mkSetupRoSymBuf envCtx ab0 24 ]

private def mkSetupSbufs (envCtx : Arm64EnvCtx) (ab0 : BitVec 64)
    (fStack : Nat → BitVec 128) (c0 : List (Nat × BitVec 128)) : List SymBuf :=
  { base := ab0, len := 16896, dq := .full, chunk16 := some fStack, cache16 := c0 } ::
    mkSetupRoSymBufs envCtx ab0

private theorem mkSetupSbufs_bases (envCtx : Arm64EnvCtx) (ab0 : BitVec 64)
    (fStack : Nat → BitVec 128) (c0 : List (Nat × BitVec 128)) :
    ∀ idx sb, (mkSetupSbufs envCtx ab0 fStack c0)[idx]? = some sb →
      sb.base = setupBases envCtx ab0 idx := by
  intro idx sb h
  match idx with
  | 0 =>
    simp only [mkSetupSbufs, List.getElem?_cons_zero, Option.some.injEq] at h
    rw [← h]; rfl
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12
  | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 =>
    simp only [mkSetupSbufs, mkSetupRoSymBufs, mkSetupRoSymBuf, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.some.injEq] at h
    rw [← h]
  | n + 25 =>
    simp only [mkSetupSbufs, mkSetupRoSymBufs, List.getElem?_cons_succ, List.getElem?_nil] at h
    cases h

private theorem setupSymMap_ok (envCtx : Arm64EnvCtx) (ab0 : BitVec 64) :
    ∀ s sv, setupSymMap s = some sv →
      sv.eval (setupBases envCtx ab0) = .int .w64 (envCtx.symAddr s) := by
  intro s sv h
  unfold setupSymMap at h
  split at h
  · rename_i hs; have hEq : s = 30 := beq_iff_eq.mp hs
    subst hEq; cases h; rfl
  · split at h
    · rename_i hs; have hEq : s = 31 := beq_iff_eq.mp hs
      subst hEq; cases h; rfl
    · split at h
      · rename_i hs; have hEq : s = 32 := beq_iff_eq.mp hs
        subst hEq; cases h; rfl
      · split at h
        · rename_i hs
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
          cases h
          rcases hs with ⟨hs1, hs2⟩
          have h1 : (s - 7 == 0) = false := beq_false_of_ne (by dsimp only [SymId] at *; omega)
          have h2 : s - 7 ≤ 22 := by dsimp only [SymId] at *; omega
          have h3 : s - 7 + 7 = s := by dsimp only [SymId] at *; omega
          simp only [SymVal.eval, setupBases, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
        · cases h

private theorem setupAllocaMap_ok (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64) :
    ∀ slot sv, setupAllocaMap slot = some sv →
      sv.eval (setupBases envCtx (ab 0)) = .int .w64 (ab slot) := by
  intro slot sv h
  unfold setupAllocaMap at h
  split at h
  · rename_i hs; have hEq : slot = 0 := beq_iff_eq.mp hs
    subst hEq; cases h; rfl
  · cases h

private def mkSetupRoCells (envCtx : Arm64EnvCtx) (ab0 : BitVec 64) : BufMem :=
  [ .init (setupBases envCtx ab0 1)  .discarded (setupRoAtomBytes 1),
    .init (setupBases envCtx ab0 2)  .discarded (setupRoAtomBytes 2),
    .init (setupBases envCtx ab0 3)  .discarded (setupRoAtomBytes 3),
    .init (setupBases envCtx ab0 4)  .discarded (setupRoAtomBytes 4),
    .init (setupBases envCtx ab0 5)  .discarded (setupRoAtomBytes 5),
    .init (setupBases envCtx ab0 6)  .discarded (setupRoAtomBytes 6),
    .init (setupBases envCtx ab0 7)  .discarded (setupRoAtomBytes 7),
    .init (setupBases envCtx ab0 8)  .discarded (setupRoAtomBytes 8),
    .init (setupBases envCtx ab0 9)  .discarded (setupRoAtomBytes 9),
    .init (setupBases envCtx ab0 10) .discarded (setupRoAtomBytes 10),
    .init (setupBases envCtx ab0 11) .discarded (setupRoAtomBytes 11),
    .init (setupBases envCtx ab0 12) .discarded (setupRoAtomBytes 12),
    .init (setupBases envCtx ab0 13) .discarded (setupRoAtomBytes 13),
    .init (setupBases envCtx ab0 14) .discarded (setupRoAtomBytes 14),
    .init (setupBases envCtx ab0 15) .discarded (setupRoAtomBytes 15),
    .init (setupBases envCtx ab0 16) .discarded (setupRoAtomBytes 16),
    .init (setupBases envCtx ab0 17) .discarded (setupRoAtomBytes 17),
    .init (setupBases envCtx ab0 18) .discarded (setupRoAtomBytes 18),
    .init (setupBases envCtx ab0 19) .discarded (setupRoAtomBytes 19),
    .init (setupBases envCtx ab0 20) .discarded (setupRoAtomBytes 20),
    .init (setupBases envCtx ab0 21) .discarded (setupRoAtomBytes 21),
    .init (setupBases envCtx ab0 22) .discarded (setupRoAtomBytes 22),
    .init (setupBases envCtx ab0 23) .discarded (setupRoAtomBytes 23),
    .init (setupBases envCtx ab0 24) .discarded (setupRoAtomBytes 24) ]

private theorem symBuf_matches_ro16 (base : BitVec 64) (bs : List (BitVec 8)) (hLen : bs.length = 16) :
    SymBuf.Matches
      { base := base, len := 16, dq := .discarded,
        chunk16 := some (fun _ => word128OfBytesLE bs 0) }
      (.init base .discarded bs) :=
  symBuf_matches_chunk16_of_fn hLen (by decide) fun k hk => by
    have hk0 : k = 0 := by omega
    subst hk0
    exact (AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)).symm

private theorem symBufsMatch_ro24 (envCtx : Arm64EnvCtx) (ab0 : BitVec 64) :
    SymBufsMatch (mkSetupRoSymBufs envCtx ab0) (mkSetupRoCells envCtx ab0) := by
  dsimp only [mkSetupRoSymBufs, mkSetupRoCells, mkSetupRoSymBuf]
  repeat' (refine symBufsMatch_cons (symBuf_matches_ro16 _ _ (by decide)) ?_)
  exact symBufsMatch_nil

private theorem symBuf_matches_ro16_elim {base : BitVec 64} {cb : List (BitVec 8)} {c : BufCell}
    (hLen : cb.length = 16)
    (hM : SymBuf.Matches
      { base := base, len := 16, dq := .discarded,
        chunk16 := some (fun _ => word128OfBytesLE cb 0) } c) :
    c = .init base .discarded cb := by
  rcases hM with ⟨bs, rfl, hBsLen, _, _, _, _, hCh⟩
  dsimp only at hBsLen hCh ⊢
  have h0 := hCh (fun _ => word128OfBytesLE cb 0) 0 rfl rfl (by decide)
  rw [encodeLE_w128_eq_leBytes128, Nat.mul_zero, List.drop_zero,
      List.take_of_length_le (by omega)] at h0
  have hCb : leBytes128 (word128OfBytesLE cb 0) = cb := by
    have h := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := cb) (off := 0) (by omega)
    rw [List.drop_zero, List.take_of_length_le (by omega)] at h
    exact h
  rw [h0, hCb]

private theorem symBufsMatch_roList_elim (envCtx : Arm64EnvCtx) (ab0 : BitVec 64) :
    ∀ (idxs : List Nat) (rest : BufMem),
      (∀ idx ∈ idxs, (setupRoAtomBytes idx).length = 16) →
      SymBufsMatch (idxs.map (mkSetupRoSymBuf envCtx ab0)) rest →
      rest = idxs.map (fun idx => .init (setupBases envCtx ab0 idx) .discarded (setupRoAtomBytes idx))
  | [], rest, _, h => MlKemV5BufSim.symBufsMatch_nil_elim h
  | idx :: idxs, rest, hLens, h => by
      rcases symBufsMatch_cons_elim h with ⟨c, rest', rfl, hc, hRest⟩
      have hcEq := symBuf_matches_ro16_elim (hLens idx (List.mem_cons_self ..)) hc
      rw [hcEq, symBufsMatch_roList_elim envCtx ab0 idxs rest'
        (fun j hj => hLens j (List.mem_cons_of_mem _ hj)) hRest]
      rfl

private theorem symBufsMatch_ro24_elim {envCtx : Arm64EnvCtx} {ab0 : BitVec 64} {rest : BufMem}
    (h : SymBufsMatch (mkSetupRoSymBufs envCtx ab0) rest) :
    rest = mkSetupRoCells envCtx ab0 :=
  symBufsMatch_roList_elim envCtx ab0
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]
    rest (by decide) h

private theorem setupRo_to_roCtx (envCtx : Arm64EnvCtx) (ab0 : BitVec 64) :
    (interpBufMem arm64V4Arch.logic (mkSetupRoCells envCtx ab0) ∗
      ptsTo (envCtx.symAddr 30) .discarded zetaAtom.bytes) =
    Encaps1Phase3RoCtx envCtx := by
  have hCells : mkSetupRoCells envCtx ab0 =
      [ .init (envCtx.symAddr 8)  .discarded libcrux_ml_kem_cst16_off70Atom.bytes,
        .init (envCtx.symAddr 9)  .discarded libcrux_ml_kem_cst16_offc0Atom.bytes,
        .init (envCtx.symAddr 10) .discarded libcrux_ml_kem_cst16_offe0Atom.bytes,
        .init (envCtx.symAddr 11) .discarded libcrux_ml_kem_cst16_offf0Atom.bytes,
        .init (envCtx.symAddr 12) .discarded libcrux_ml_kem_cst16_off100Atom.bytes,
        .init (envCtx.symAddr 13) .discarded libcrux_ml_kem_cst16_off110Atom.bytes,
        .init (envCtx.symAddr 14) .discarded libcrux_ml_kem_cst16_off120Atom.bytes,
        .init (envCtx.symAddr 15) .discarded libcrux_ml_kem_cst16_off130Atom.bytes,
        .init (envCtx.symAddr 16) .discarded libcrux_ml_kem_cst16_off140Atom.bytes,
        .init (envCtx.symAddr 17) .discarded libcrux_ml_kem_cst16_off150Atom.bytes,
        .init (envCtx.symAddr 18) .discarded libcrux_ml_kem_cst16_off30Atom.bytes,
        .init (envCtx.symAddr 19) .discarded libcrux_ml_kem_cst16_off160Atom.bytes,
        .init (envCtx.symAddr 20) .discarded libcrux_ml_kem_cst16_off40Atom.bytes,
        .init (envCtx.symAddr 21) .discarded libcrux_ml_kem_cst16_off170Atom.bytes,
        .init (envCtx.symAddr 22) .discarded libcrux_ml_kem_cst16_off50Atom.bytes,
        .init (envCtx.symAddr 23) .discarded libcrux_ml_kem_cst16_off180Atom.bytes,
        .init (envCtx.symAddr 24) .discarded libcrux_ml_kem_cst16_off60Atom.bytes,
        .init (envCtx.symAddr 25) .discarded libcrux_ml_kem_cst16_off80Atom.bytes,
        .init (envCtx.symAddr 26) .discarded libcrux_ml_kem_cst16_off90Atom.bytes,
        .init (envCtx.symAddr 27) .discarded libcrux_ml_kem_cst16_offa0Atom.bytes,
        .init (envCtx.symAddr 28) .discarded libcrux_ml_kem_cst16_offb0Atom.bytes,
        .init (envCtx.symAddr 29) .discarded libcrux_ml_kem_cst16_offd0Atom.bytes,
        .init (envCtx.symAddr 31) .discarded libcrux_ml_kem_cst16_off190Atom.bytes,
        .init (envCtx.symAddr 32) .discarded libcrux_ml_kem_cst16_off1a0Atom.bytes ] := rfl
  rw [hCells]
  simp only [interpBufMem, interpBufCell,
    arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo, arm64V4Arch_logic_emp,
    Encaps1Phase3RoCtx]
  apply AtomSep.Entails.antisymm <;> sep_perm

private def b144TailSenv (v : Nat → Val) : List SymVal :=
  [ .val (v 0),  .val (v 1),  .val (v 2),  .val (v 3),  .val (v 4),
    .val (v 5),  .val (v 6),  .val (v 7),  .val (v 8),  .val (v 9),
    .val (v 10), .val (v 11), .val (v 12), .val (v 13), .val (v 14),
    .val (v 15), .val (v 16), .val (v 17), .val (v 18), .val (v 19),
    .val (v 20), .val (v 21), .val (v 22), .val (v 23), .val (v 24),
    .val (v 25), .val (v 26), .val (v 27), .val (v 28), .val (v 29),
    .val (v 30), .val (v 31), .val (v 32), .val (v 33), .val (v 34),
    .ptr 0 12480, .val (v 36), .ptr 0 4304, .val (v 38), .ptr 0 16960,
    .val (v 40), .val (v 41), .val (v 42), .val (v 43), .val (v 44) ]

private def b144TailCache16 (fStack : Nat → BitVec 128) : List (Nat × BitVec 128) :=
  [ (2368, fStack 983), (2416, fStack 986), (2464, fStack 989),
    (2256, fStack 1037), (2432, fStack 987), (2224, fStack 1035),
    (2336, fStack 1042), (2320, fStack 1041), (2288, fStack 1039) ]

private def b145SArgs (fStack : Nat → BitVec 128) : List SymVal :=
  [ .ptrPage 2 0, .ptrPage 3 0, .ptrPage 4 0, .ptrPage 5 0, .ptrPage 6 0,
    .ptr 0 16960, .ptrPage 8 0, .ptr 0 4304, .ptrPage 9 0, .ptrPage 10 0,
    .val (.v128 (fStack 988)), .ptr 0 12496,
    .val (.v128 (word128OfBytesLE (setupRoAtomBytes 11) 0)),
    .ptrPage 12 0, .val (.v128 (fStack 1040)), .val (.v128 (fStack 985)),
    .ptrPage 13 0, .ptrPage 1 0, .ptrPage 7 0 ]

private def b147SetupSArgs : List SymVal :=
  [ .ptr 0 2224, .val (.int .w64 64434#64), .val (.int .w64 63934#64),
    .val (.int .w64 21438#64), .val (.int .w64 39294#64), .ptr 0 16960, .val (.int .w64 18426#64),
    .ptr 0 4304, .val (.int .w64 37463#64), .val (.int .w64 1017#64), .val (.int .w64 24313#64),
    .val (.int .w64 732#64), .val (.int .w64 55004#64), .val (.int .w64 8800#64),
    .ptr 0 12496, .ptr 25 0, .val (.int .w64 608#64),
    .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
    .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
    .val (.int .w64 20159#64), .val (.int .w64 0#64), .val (.int .w64 64855#64),
    .val (.int .w64 63994#64) ]

private def b146EndCache16 (fStack : Nat → BitVec 128) : List (Nat × BitVec 128) :=
  [ (1456, word128OfBytesLE (setupRoAtomBytes 23) 0),
    (2048, word128OfBytesLE (setupRoAtomBytes 22) 0),
    (2080, word128OfBytesLE (setupRoAtomBytes 21) 0),
    (2096, word128OfBytesLE (setupRoAtomBytes 20) 0),
    (2192, word128OfBytesLE (setupRoAtomBytes 19) 0),
    (2208, word128OfBytesLE (setupRoAtomBytes 18) 0),
    (2128, word128OfBytesLE (setupRoAtomBytes 17) 0),
    (2144, word128OfBytesLE (setupRoAtomBytes 15) 0),
    (1440, word128OfBytesLE (setupRoAtomBytes 24) 0),
    (2160, word128OfBytesLE (setupRoAtomBytes 13) 0),
    (1872, word128OfBytesLE (setupRoAtomBytes 16) 0),
    (2176, word128OfBytesLE (setupRoAtomBytes 11) 0),
    (1888, word128OfBytesLE (setupRoAtomBytes 14) 0),
    (2560, fStack 881),
    (1904, word128OfBytesLE (setupRoAtomBytes 12) 0),
    (2592, fStack 883),
    (1920, word128OfBytesLE (setupRoAtomBytes 10) 0),
    (1936, word128OfBytesLE (setupRoAtomBytes 9) 0),
    (1952, word128OfBytesLE (setupRoAtomBytes 8) 0),
    (1968, word128OfBytesLE (setupRoAtomBytes 7) 0),
    (1984, word128OfBytesLE (setupRoAtomBytes 6) 0),
    (2000, word128OfBytesLE (setupRoAtomBytes 5) 0),
    (2544, fStack 880),
    (2016, word128OfBytesLE (setupRoAtomBytes 4) 0),
    (2496, fStack 877),
    (2032, word128OfBytesLE (setupRoAtomBytes 3) 0),
    (2528, fStack 879),
    (2064, word128OfBytesLE (setupRoAtomBytes 2) 0),
    (2272, fStack 1038),
    (2112, word128OfBytesLE (setupRoAtomBytes 1) 0),
    (2480, fStack 876),
    (2576, fStack 882),
    (2512, fStack 878),
    (2240, fStack 1036),
    (2384, fStack 984),
    (2400, fStack 985),
    (2352, fStack 982),
    (2304, fStack 1040),
    (2448, fStack 988),
    (2368, fStack 983),
    (2416, fStack 986),
    (2464, fStack 989),
    (2256, fStack 1037),
    (2432, fStack 987),
    (2224, fStack 1035),
    (2336, fStack 1042),
    (2320, fStack 1041),
    (2288, fStack 1039) ]

private theorem b144_tail_step_eq (envCtx : Arm64EnvCtx) (ab0 : BitVec 64)
    (v : Nat → Val) (fStack : Nat → BitVec 128) :
    ((stepMlKemOpsFast setupSymMap setupAllocaMap
        ((mlkemV5Encaps1_l1.blocks[144]!).ops.drop 51)
        (b144TailSenv v) (mkSetupSbufs envCtx ab0 fStack [])).map
      fun p =>
        let vs := match (mlkemV5Encaps1_l1.blocks[144]!).term with | .br _ vs => vs | _ => []
        (vs.map (symEnvGet p.1), p.2)) =
      some (b145SArgs fStack, mkSetupSbufs envCtx ab0 fStack (b144TailCache16 fStack)) :=
  rfl

set_option maxHeartbeats 400000 in
private theorem b145_b146_run_eq (envCtx : Arm64EnvCtx) (ab0 : BitVec 64)
    (fStack : Nat → BitVec 128) :
    runBrChain mlkemV5Encaps1_l1 setupSymMap setupAllocaMap 2 145
      (b145SArgs fStack) (mkSetupSbufs envCtx ab0 fStack (b144TailCache16 fStack)) =
      some (147, b147SetupSArgs,
        mkSetupSbufs envCtx ab0 fStack (b146EndCache16 fStack)) :=
  rfl

private theorem b144_term_eq :
    (mlkemV5Encaps1_l1.blocks[144]!).term =
      .br 145 (match (mlkemV5Encaps1_l1.blocks[144]!).term with | .br _ vs => vs | _ => []) :=
  rfl

private theorem b147SetupSArgs_eval_eq (envCtx : Arm64EnvCtx) (ab0 : BitVec 64) :
    b147SetupSArgs.map (SymVal.eval (setupBases envCtx ab0)) =
      (b147SArgs (ab0 + 2224#64) (ab0 + 12480#64) 0).map
        (SymVal.eval (loopBases ab0 (envCtx.symAddr 30) (ab0 + 12480#64))) := by
  simp only [b147SetupSArgs, b147SArgs, List.map, SymVal.eval, setupBases, loopBases,
    BitVec.add_assoc]
  rfl

private theorem lookupNat_b146EndCache16_outside (fStack : Nat → BitVec 128) (k : Nat)
    (hk : k < 90 ∨ (92 ≤ k ∧ k < 117) ∨ 163 ≤ k) :
    lookupNat (b146EndCache16 fStack) (16 * k) = none := by
  dsimp only [b146EndCache16]
  refine lookupNat_none_of_all_ne _ (16 * k) fun p hp => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

private theorem mergeCache16_b146EndCache16_ro90 (fStack : Nat → BitVec 128) :
    mergeCache16 fStack (b146EndCache16 fStack) 90 =
      word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0 :=
  congrArg (fun bs => word128OfBytesLE bs 0) ro_eq_3e0

private theorem mergeCache16_b146EndCache16_ro91 (fStack : Nat → BitVec 128) :
    mergeCache16 fStack (b146EndCache16 fStack) 91 =
      word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0 :=
  congrArg (fun bs => word128OfBytesLE bs 0) ro_eq_3d0

private theorem mergeCache16_b146EndCache16_prf (fStack : Nat → BitVec 128)
    (i : Fin 3) (t : Nat) (ht : t < 8) :
    mergeCache16 fStack (b146EndCache16 fStack) (139 + 8 * i.val + t) =
      fStack (match i.val with | 0 => 1035 + t | 1 => 982 + t | _ => 876 + t) := by
  fin_cases i <;>
  · match t, ht with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    | _ + 8, h => omega

private theorem mergeCache16_b146EndCache16_cst (fStack : Nat → BitVec 128) :
    ∀ k, 117 ≤ k → k < 139 →
      mergeCache16 fStack (b146EndCache16 fStack) k =
        cbd2CstWork (mergeCache16 fStack (b146EndCache16 fStack)) k := by
  intro k hk1 hk2
  have hJ : k - 117 < 22 := by omega
  have hK : k = 117 + (k - 117) := by omega
  generalize k - 117 = j at hJ hK; subst hK
  match j, hJ with
  | 0, _ => exact congrArg (fun bs => word128OfBytesLE bs 0) ro_eq_5b0
  | 1, _ => exact congrArg (fun bs => word128OfBytesLE bs 0) ro_eq_5a0
  | 2, _ => exact congrArg (fun bs => word128OfBytesLE bs 0) ro_eq_590
  | 3, _ => exact congrArg (fun bs => word128OfBytesLE bs 0) ro_eq_580
  | 4, _ => exact congrArg (fun bs => word128OfBytesLE bs 0) ro_eq_570
  | 5, _ => exact congrArg (fun bs => word128OfBytesLE bs 0) ro_eq_560
  | 6, _ => exact congrArg (fun bs => word128OfBytesLE bs 0) ro_eq_550
  | 7, _ => exact congrArg (fun bs => word128OfBytesLE bs 0) ro_eq_540
  | 8, _ => exact congrArg (fun bs => word128OfBytesLE bs 0) ro_eq_530
  | 9, _ => exact congrArg (fun bs => word128OfBytesLE bs 0) ro_eq_520
  | 10, _ => exact congrArg (fun bs => word128OfBytesLE bs 0) ro_eq_510
  | 11, _ => exact congrArg (fun bs => word128OfBytesLE bs 0) ro_eq_500
  | 12, _ => exact congrArg (fun bs => word128OfBytesLE bs 0) ro_eq_4f0
  | 13, _ => exact congrArg (fun bs => word128OfBytesLE bs 0) ro_eq_4e0
  | 14, _ => exact congrArg (fun bs => word128OfBytesLE bs 0) ro_eq_4d0
  | 15, _ => exact congrArg (fun bs => word128OfBytesLE bs 0) ro_eq_4a0
  | 16, _ => exact congrArg (fun bs => word128OfBytesLE bs 0) ro_eq_490
  | 17, _ => exact congrArg (fun bs => word128OfBytesLE bs 0) ro_eq_480
  | 18, _ => exact congrArg (fun bs => word128OfBytesLE bs 0) ro_eq_470
  | 19, _ => exact congrArg (fun bs => word128OfBytesLE bs 0) ro_eq_460
  | 20, _ => exact congrArg (fun bs => word128OfBytesLE bs 0) ro_eq_4c0
  | 21, _ => exact congrArg (fun bs => word128OfBytesLE bs 0) ro_eq_4b0
  | _ + 22, h => omega

/-- Complete Piece G (`b144` ops `51..138` + `b145` + `b146` → `b147`) in `arm64WpFuncM` /
    `arm64WpPromotedBlock`: copies `prf0`, `prf1`, `prf2`, the 22 CBD2 shuffle constants,
    and the 2 NTT shuffle masks into `[0x5a0..0x5c0)` and `[0x750..0xa30)` of the 16,896-byte
    stack, preserving every other 16-byte chunk untouched. -/
private theorem b144_tail_to_b147_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {stack : List (BitVec 8)} {env51 : List Val}
    (hStackLen : stack.length = 16896)
    (hEnvLen : env51.length = 45)
    (hEnv35 : env51[35]? = some (.int .w64 (ab 0 + 12480#64)))
    (hEnv37 : env51[37]? = some (.int .w64 (ab 0 + 4304#64)))
    (hEnv39 : env51[39]? = some (.int .w64 (ab 0 + 16960#64)))
    (hCont : ∀ stack1 : List (BitVec 8),
      let fStack : Nat → BitVec 128 := fun k => word128OfBytesLE stack (16 * k)
      let fStack1 : Nat → BitVec 128 := mergeCache16 fStack (b146EndCache16 fStack)
      stack1.length = 16896 →
      (∀ k, 16 * k + 16 ≤ 16896 → (stack1.drop (16 * k)).take 16 = leBytes128 (fStack1 k)) →
      (ptsTo (ab 0) .full stack1 ∗ Encaps1Phase3RoCtx envCtx ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
          post tailPost 147
          ((b147SArgs (ab 0 + 2224#64) (ab 0 + 12480#64) 0).map
            (SymVal.eval (loopBases (ab 0) (envCtx.symAddr 30) (ab 0 + 12480#64)))) []) :
    (ptsTo (ab 0) .full stack ∗ Encaps1Phase3RoCtx envCtx ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit
        (fun out => match out with
          | .jump nb nvs nrs =>
              arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
                post tailPost nb nvs nrs
          | .ret vals _nrs =>
              |==> (planKeptRes arm64V4Arch.logic mlkemV5Encaps1_l1.allocas (keptAllocaPlan 16896) ab ∗ post vals))
        (fun vals => |==> (planKeptRes arm64V4Arch.logic mlkemV5Encaps1_l1.allocas (keptAllocaPlan 16896) ab ∗ tailPost vals))
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase
          (((mlkemV5Encaps1_l1.blocks[144]!).ops.drop 51).map .orig) env51 []
          (fun env' regs' => evalPromotedTerm (mlkemV5Encaps1_l1.blocks[144]!).term env' regs')) := by
  let fStack : Nat → BitVec 128 := fun k => word128OfBytesLE stack (16 * k)
  let vFn : Nat → Val := fun j => env51.getD j (.int .w64 0#64)
  have hEnvEq : (b144TailSenv vFn).map (SymVal.eval (setupBases envCtx (ab 0))) = env51 := by
    apply List.ext_getElem (by simp [b144TailSenv, hEnvLen])
    intro j hj1 hj2
    have h45 : j < 45 := by omega
    have hGet : env51[j] = env51.getD j (.int .w64 0#64) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2]
    match j, h45 with
    | 35, _ =>
      have hEq : env51[35] = .int .w64 (ab 0 + 12480#64) := by
        have := List.getElem?_eq_getElem hj2; rw [hEnv35] at this; exact Option.some.inj this.symm
      rw [hEq]; rfl
    | 37, _ =>
      have hEq : env51[37] = .int .w64 (ab 0 + 4304#64) := by
        have := List.getElem?_eq_getElem hj2; rw [hEnv37] at this; exact Option.some.inj this.symm
      rw [hEq]; rfl
    | 39, _ =>
      have hEq : env51[39] = .int .w64 (ab 0 + 16960#64) := by
        have := List.getElem?_eq_getElem hj2; rw [hEnv39] at this; exact Option.some.inj this.symm
      rw [hEq]; rfl
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
    | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
    | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _
    | 30, _ | 31, _ | 32, _ | 33, _ | 34, _ | 36, _ | 38, _
    | 40, _ | 41, _ | 42, _ | 43, _ | 44, _ =>
      exact hGet.symm
    | _ + 45, h => omega
  rw [← hEnvEq]
  have hStep144 := b144_tail_step_eq envCtx (ab 0) vFn fStack
  rw [Option.map_eq_some_iff] at hStep144
  rcases hStep144 with ⟨⟨senv144, sbufs144⟩, hOps144, hPair⟩
  injection hPair with hArgs145 hSbufs145
  subst hSbufs145
  let m0 : BufMem := .init (ab 0) .full stack :: mkSetupRoCells envCtx (ab 0)
  have hM0 : SymBufsMatch (mkSetupSbufs envCtx (ab 0) fStack []) m0 :=
    symBufsMatch_cons (symBuf_matches_init_chunk16_of_bytes hStackLen (by omega))
      (symBufsMatch_ro24 envCtx (ab 0))
  have hApp : ((mlkemV5Encaps1_l1.blocks[144]!).ops.drop 51).map PromotedOp.orig =
      ((mlkemV5Encaps1_l1.blocks[144]!).ops.drop 51).map PromotedOp.orig ++ [] := (List.append_nil _).symm
  rw [hApp]
  have hPre : (ptsTo (ab 0) .full stack ∗ Encaps1Phase3RoCtx envCtx ∗ F) ⊢
      (interpBufMem arm64V4Arch.logic m0 ∗
        (ptsTo (envCtx.symAddr 30) .discarded zetaAtom.bytes ∗ F)) := by
    rw [← setupRo_to_roCtx envCtx (ab 0)]
    simp only [m0, interpBufMem, interpBufCell,
      arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo]
    sep_perm
  refine hPre.trans (arm64WpFuncM_of_stepMlKemOpsFast
    (bases := setupBases envCtx (ab 0))
    (symMap := setupSymMap)
    (allocaMap := setupAllocaMap)
    (F := ptsTo (envCtx.symAddr 30) .discarded zetaAtom.bytes ∗ F)
    (mkSetupSbufs_bases envCtx (ab 0) fStack [])
    (setupSymMap_ok envCtx (ab 0))
    (setupAllocaMap_ok envCtx ab)
    hOps144 hM0 ?_)
  intro m1 hM1
  dsimp only [evalPromotedOps]
  rw [b144_term_eq]
  simp only [evalPromotedTerm, envGetList_map_symVal, arm64WpFuncM_ret]
  rw [hArgs145]
  -- Step b145 + b146 → b147 via Tier-1 BufReaches
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    match out with
    | .jump nb nvs nrs =>
      nb = 147 ∧ nrs = [] ∧
      nvs = b147SetupSArgs.map (SymVal.eval (setupBases envCtx (ab 0))) ∧
      SymBufsMatch (mkSetupSbufs envCtx (ab 0) fStack (b146EndCache16 fStack)) m'
    | .ret _ _ => False
  have hReach : BufReaches (promoteFn mlkemV5Encaps1_l1 (keptAllocaPlan 16896))
      envCtx.symAddr ab cfg.tlsBase Stop 145
      ((b145SArgs fStack).map (SymVal.eval (setupBases envCtx (ab 0))))
      [] m1 arm64BufRawSem := by
    refine bufReaches_keptAllocaPlan ?_
    refine bufReaches_runBrChain (bases := setupBases envCtx (ab 0))
      (symMap := setupSymMap) (allocaMap := setupAllocaMap) 2
      (mkSetupSbufs_bases envCtx (ab 0) fStack (b144TailCache16 fStack))
      (setupSymMap_ok envCtx (ab 0)) (setupAllocaMap_ok envCtx ab)
      (b145_b146_run_eq envCtx (ab 0) fStack) hM1 ?_
    intro m2 hM2
    exact BufReachesAux.done _ _ _ _ ⟨rfl, rfl, rfl, hM2⟩
  refine arm64WpPromotedBlock_of_bufReaches (fn := mlkemV5Encaps1_l1)
    (plan := keptAllocaPlan 16896) Encaps1V5Prologue.encaps1V5_keptPlan_valid
    (post := post) (tailPost := tailPost)
    (F := ptsTo (envCtx.symAddr 30) .discarded zetaAtom.bytes ∗ F) hReach
    (fun nb nvs nrs m2 hStop => by
      rcases hStop with ⟨rfl, rfl, rfl, hM2⟩
      rw [b147SetupSArgs_eval_eq envCtx (ab 0)]
      rcases symBufsMatch_cons_elim hM2 with ⟨c0, rest, rfl, h0, hRest⟩
      have h0Flush := SymBuf.Matches.flushCache16 h0
      rcases symBuf_matches_elim_chunk16 h0Flush with ⟨stack1, rfl, hS1Len, hS1Ch⟩
      have hRestEq : rest = mkSetupRoCells envCtx (ab 0) :=
        symBufsMatch_ro24_elim hRest
      subst hRestEq
      have hPost : (interpBufMem arm64V4Arch.logic (.init (ab 0) .full stack1 :: mkSetupRoCells envCtx (ab 0)) ∗
          (ptsTo (envCtx.symAddr 30) .discarded zetaAtom.bytes ∗ F)) ⊢
          (ptsTo (ab 0) .full stack1 ∗ Encaps1Phase3RoCtx envCtx ∗ F) := by
        rw [← setupRo_to_roCtx envCtx (ab 0)]
        simp only [interpBufMem, interpBufCell,
          arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo]
        sep_perm
      exact hPost.trans (hCont stack1 hS1Len hS1Ch))
    (fun _ _ _ hFalse => False.elim hFalse)

/-! ## 10. Piece H (`b143..b144[0..50]`) & Public Phase 3 Theorem (`encaps1V5_phase3_ok`) -/

private def pureAllocaMap (slot : AllocaId) : Option SymVal :=
  if slot == 0 then some (.ptr 0 0) else none

private theorem pureAllocaMap_ok (ab : AllocaId → BitVec 64) :
    ∀ slot sv, pureAllocaMap slot = some sv →
      sv.eval (fun _ => ab 0) = .int .w64 (ab slot) := by
  intro slot sv h
  unfold pureAllocaMap at h
  split at h
  · rename_i hs; have hEq : slot = 0 := beq_iff_eq.mp hs
    subst hEq; cases h; rfl
  · cases h

private theorem wpFuncM_step_pure_drop
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {blk : V4Block} {a n : Nat} {senv senv' : List SymVal}
    {P : SepProp} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    (hStep : stepMlKemOpsFast (fun _ => none) pureAllocaMap ((blk.ops.drop a).take n) senv [] =
      some (senv', []))
    (hCont : P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase ((blk.ops.drop (a + n)).map .orig)
        (senv'.map (SymVal.eval (fun _ => ab 0))) regs k)) :
    P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase ((blk.ops.drop a).map .orig)
        (senv.map (SymVal.eval (fun _ => ab 0))) regs k) := by
  have hSplit : blk.ops.drop a = (blk.ops.drop a).take n ++ blk.ops.drop (a + n) := by
    rw [← List.drop_drop, List.take_append_drop]
  rw [hSplit, List.map_append]
  have hWp := arm64WpFuncM_of_stepMlKemOpsFast
    (bases := fun _ => ab 0) (symMap := fun _ => none) (allocaMap := pureAllocaMap)
    (F := P) (by intro _ _ h; cases h) (by intro _ _ h; cases h) (pureAllocaMap_ok ab)
    hStep symBufsMatch_nil (fun m' hM' => by
      rw [MlKemV5BufSim.symBufsMatch_nil_elim hM']
      exact (by simp only [interpBufMem_arm64_nil]; sep_perm : _ ⊢ _).trans hCont)
  exact (by simp only [interpBufMem_arm64_nil]; sep_perm : _ ⊢ _).trans hWp

private theorem val_decodeLE_w128_eq (bs : List (BitVec 8)) (hLen : bs.length = 16) :
    Val.decodeLE .w128 bs = .v128 (word128OfBytesLE bs 0) := by
  have h := ProofLib.Core.V5.val_decodeLE_w128_slice bs 0
  rw [List.drop_zero, List.take_of_length_le (by omega)] at h
  exact h

private theorem wpFuncM_step_load128_drop
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {blk : V4Block} {a : Nat} {addrVar : VarId} {senv : List SymVal}
    {addr : BitVec 64} {bs : List (BitVec 8)} {P : SepProp} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α}
    (hAt : blk.ops[a]? = some (.load .w128 addrVar))
    (hAddr : ((symEnvGet senv addrVar).eval (fun _ => ab 0)).as64 = addr)
    (hLen : bs.length = 16)
    (hCont : (P ∗ ptsTo addr .full bs) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase ((blk.ops.drop (a + 1)).map .orig)
        ((.val (.v128 (word128OfBytesLE bs 0)) :: senv).map (SymVal.eval (fun _ => ab 0))) regs k)) :
    (ptsTo addr .full bs ∗ P) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase ((blk.ops.drop a).map .orig)
        (senv.map (SymVal.eval (fun _ => ab 0))) regs k) := by
  have hLt : a < blk.ops.length := by
    cases h : decide (a < blk.ops.length) with
    | true => exact of_decide_eq_true h
    | false =>
      have hGe : blk.ops.length ≤ a := by have := of_decide_eq_false h; omega
      rw [List.getElem?_eq_none hGe] at hAt; cases hAt
  have hEl : blk.ops[a] = .load .w128 addrVar := by
    rw [List.getElem?_eq_getElem hLt] at hAt; exact Option.some.inj hAt
  rw [List.drop_eq_getElem_cons hLt, hEl, List.map_cons]
  dsimp only [evalPromotedOps]
  rw [MlKemV5BufSim.envGet_map_symVal, hAddr]
  refine wpFuncM_load_ptsTo arm64V4Arch envCtx cfg (fun o _ => onExit o) hLen ?_
  rw [val_decodeLE_w128_eq bs hLen]
  exact hCont

private theorem wpFuncM_step_store_drop
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {blk : V4Block} {a : Nat} {w : MemW} {addrVar valVar : VarId} {senv : List SymVal}
    {addr : BitVec 64} {v : Val} {oldBs : List (BitVec 8)} {P : SepProp} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α}
    (hAt : blk.ops[a]? = some (.store w addrVar valVar))
    (hAddr : ((symEnvGet senv addrVar).eval (fun _ => ab 0)).as64 = addr)
    (hVal : (symEnvGet senv valVar).eval (fun _ => ab 0) = v)
    (hLen : oldBs.length = w.bytes)
    (hCont : (P ∗ ptsTo addr .full (Val.encodeLE w v)) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase ((blk.ops.drop (a + 1)).map .orig)
        (senv.map (SymVal.eval (fun _ => ab 0))) regs k)) :
    (ptsTo addr .full oldBs ∗ P) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase ((blk.ops.drop a).map .orig)
        (senv.map (SymVal.eval (fun _ => ab 0))) regs k) := by
  have hLt : a < blk.ops.length := by
    cases h : decide (a < blk.ops.length) with
    | true => exact of_decide_eq_true h
    | false =>
      have hGe : blk.ops.length ≤ a := by have := of_decide_eq_false h; omega
      rw [List.getElem?_eq_none hGe] at hAt; cases hAt
  have hEl : blk.ops[a] = .store w addrVar valVar := by
    rw [List.getElem?_eq_getElem hLt] at hAt; exact Option.some.inj hAt
  rw [List.drop_eq_getElem_cons hLt, hEl, List.map_cons]
  dsimp only [evalPromotedOps]
  rw [MlKemV5BufSim.envGet_map_symVal, MlKemV5BufSim.envGet_map_symVal, hAddr, hVal]
  exact wpFuncM_store_full arm64V4Arch envCtx cfg (fun o _ => onExit o) hLen hCont

private theorem wpFuncM_step_call_drop
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {blk : V4Block} {a : Nat} {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {senv : List SymVal} {args : List Val} (spec : V4CallSpec SepProp) {P F : SepProp}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    (hAt : blk.ops[a]? = some (.call sym cc argVars))
    (hArgs : (argVars.map (symEnvGet senv)).map (SymVal.eval (fun _ => ab 0)) = args)
    (hCall : envCtx.calls sym cc spec)
    (hPre : P ⊢ spec.pre args ∗ F)
    (hCont : ∀ rets, (F ∗ spec.post args rets) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase ((blk.ops.drop (a + 1)).map .orig)
        (rets.reverse ++ senv.map (SymVal.eval (fun _ => ab 0))) regs k)) :
    P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase ((blk.ops.drop a).map .orig)
        (senv.map (SymVal.eval (fun _ => ab 0))) regs k) := by
  have hLt : a < blk.ops.length := by
    cases h : decide (a < blk.ops.length) with
    | true => exact of_decide_eq_true h
    | false =>
      have hGe : blk.ops.length ≤ a := by have := of_decide_eq_false h; omega
      rw [List.getElem?_eq_none hGe] at hAt; cases hAt
  have hEl : blk.ops[a] = .call sym cc argVars := by
    rw [List.getElem?_eq_getElem hLt] at hAt; exact Option.some.inj hAt
  rw [List.drop_eq_getElem_cons hLt, hEl, List.map_cons]
  dsimp only [evalPromotedOps]
  rw [envGetList_map_symVal, hArgs]
  exact arm64WpFuncM_call spec hCall hPre hCont

private def zero128Push (baseOff : Nat) : Nat → List SymVal → List SymVal
  | 0, senv => senv
  | m + 1, senv => zero128Push baseOff m (.ptr 0 (baseOff + 16 * m) :: senv)

private theorem leBytes128_zero : leBytes128 0#128 = List.replicate 16 0#8 := by decide

private theorem wpFuncM_step_zero128_desc
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {blk : V4Block} {regs : RegEnv} {k : List Val → RegEnv → FuncM α} :
    ∀ (n a baseOff v0 : Nat) (senv : List SymVal) (oldBs : List (BitVec 8)) (P : SepProp),
      oldBs.length = 16 * n →
      16 * n ≤ 2 ^ 64 →
      symEnvGet senv v0 = .val (.v128 0#128) →
      (∀ j < n,
        blk.ops[a + 2 * j]? = some (.pure (.allocaAddr 0 ((baseOff + 16 * (n - 1 - j) : Nat) : Int)) []) ∧
        blk.ops[a + 2 * j + 1]? = some (.store .w128 0 (v0 + j + 1))) →
      ((ptsTo (ab 0 + BitVec.ofNat 64 baseOff) .full (List.replicate (16 * n) 0#8) ∗ P) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase ((blk.ops.drop (a + 2 * n)).map .orig)
            ((zero128Push baseOff n senv).map (SymVal.eval (fun _ => ab 0))) regs k)) →
      (ptsTo (ab 0 + BitVec.ofNat 64 baseOff) .full oldBs ∗ P) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase ((blk.ops.drop a).map .orig)
            (senv.map (SymVal.eval (fun _ => ab 0))) regs k)
  | 0, a, baseOff, _, senv, oldBs, P, hLen, _, _, _, hCont => by
    have hNil : oldBs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hNil; simpa only [Nat.mul_zero, Nat.add_zero, List.replicate_zero, zero128Push] using hCont
  | m + 1, a, baseOff, v0, senv, oldBs, P, hLen, hBnd, hVal, hOps, hCont => by
    have hPair0 := hOps 0 (by omega)
    have hSub0 : m + 1 - 1 - 0 = m := by omega
    simp only [Nat.mul_zero, Nat.add_zero, hSub0] at hPair0
    have hLtA : a < blk.ops.length := by
      cases h : decide (a < blk.ops.length) with
      | true => exact of_decide_eq_true h
      | false =>
        have hGe : blk.ops.length ≤ a := by have := of_decide_eq_false h; omega
        rw [List.getElem?_eq_none hGe] at hPair0; cases hPair0.1
    have hElA : blk.ops[a] = .pure (.allocaAddr 0 ((baseOff + 16 * m : Nat) : Int)) [] := by
      rw [List.getElem?_eq_getElem hLtA] at hPair0; exact Option.some.inj hPair0.1
    rw [AtomSep.ptsTo_split_at (n := 16 * m) (by omega) (by omega)]
    have hAddrEq : ab 0 + BitVec.ofNat 64 baseOff + BitVec.ofNat 64 (16 * m) =
        ab 0 + BitVec.ofNat 64 (baseOff + 16 * m) := by
      rw [BitVec.add_assoc]; congr 1; bv_solve
    rw [hAddrEq]
    rw [List.drop_eq_getElem_cons hLtA, hElA, List.map_cons]
    dsimp only [evalPromotedOps, evalCorePureOp, envGetList]
    have hPushEq : Val.int .w64 (ab 0 + BitVec.ofInt 64 ((baseOff + 16 * m : Nat) : Int)) ::
        senv.map (SymVal.eval (fun _ => ab 0)) =
        (.ptr 0 (baseOff + 16 * m) :: senv).map (SymVal.eval (fun _ => ab 0)) := by
      simp only [List.map_cons, SymVal.eval]
      cases hOff : baseOff + 16 * m with
      | zero => simp
      | succ k =>
        exact congrArg (fun x => Val.int .w64 (ab 0 + x) :: _) (AtomSep.BV.bv_ofInt_ofNat (k + 1))
    rw [hPushEq]
    have hPrePerm : ((ptsTo (ab 0 + BitVec.ofNat 64 baseOff) .full (oldBs.take (16 * m)) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (baseOff + 16 * m)) .full (oldBs.drop (16 * m))) ∗ P) ⊢
        (ptsTo (ab 0 + BitVec.ofNat 64 (baseOff + 16 * m)) .full (oldBs.drop (16 * m)) ∗
          (ptsTo (ab 0 + BitVec.ofNat 64 baseOff) .full (oldBs.take (16 * m)) ∗ P)) := by sep_perm
    refine hPrePerm.trans (wpFuncM_step_store_drop (v := .v128 0#128) hPair0.2 ?_ ?_ (by simp [MemW.bytes]; omega) ?_)
    · dsimp only [symEnvGet, SymVal.eval]
      cases hOff : baseOff + 16 * m with
      | zero => simp [Val.as64]
      | succ k => simp [Val.as64]
    · have hGet : symEnvGet (.ptr 0 (baseOff + 16 * m) :: senv) (v0 + 1) = symEnvGet senv v0 := rfl
      rw [hGet, hVal]; rfl
    rw [encodeLE_w128_eq_leBytes128, leBytes128_zero]
    have hMidPerm : ((ptsTo (ab 0 + BitVec.ofNat 64 baseOff) .full (oldBs.take (16 * m)) ∗ P) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (baseOff + 16 * m)) .full (List.replicate 16 0#8)) ⊢
        (ptsTo (ab 0 + BitVec.ofNat 64 baseOff) .full (oldBs.take (16 * m)) ∗
          (ptsTo (ab 0 + BitVec.ofNat 64 (baseOff + 16 * m)) .full (List.replicate 16 0#8) ∗ P)) := by
      sep_perm
    refine hMidPerm.trans (wpFuncM_step_zero128_desc m (a + 2) baseOff (v0 + 1)
      (.ptr 0 (baseOff + 16 * m) :: senv) (oldBs.take (16 * m))
      (ptsTo (ab 0 + BitVec.ofNat 64 (baseOff + 16 * m)) .full (List.replicate 16 0#8) ∗ P)
      (by simp; omega) (by omega) hVal
      (fun j hj => by
        have hJ := hOps (j + 1) (by omega)
        have hIdx1 : a + 2 * (j + 1) = a + 2 + 2 * j := by omega
        have hSub : m + 1 - 1 - (j + 1) = m - 1 - j := by omega
        have hV : v0 + (j + 1) + 1 = v0 + 1 + j + 1 := by omega
        rw [hIdx1, hSub, hV] at hJ
        exact hJ) ?_)
    have hDoneIdx : a + 2 + 2 * m = a + 2 * (m + 1) := by omega
    rw [hDoneIdx]
    have hPostPerm : (ptsTo (ab 0 + BitVec.ofNat 64 baseOff) .full (List.replicate (16 * m) 0#8) ∗
        (ptsTo (ab 0 + BitVec.ofNat 64 (baseOff + 16 * m)) .full (List.replicate 16 0#8) ∗ P)) ⊢
        (ptsTo (ab 0 + BitVec.ofNat 64 baseOff) .full (List.replicate (16 * (m + 1)) 0#8) ∗ P) := by
      have hRep : List.replicate (16 * (m + 1)) 0#8 =
          List.replicate (16 * m) 0#8 ++ List.replicate 16 0#8 := by
        rw [show 16 * (m + 1) = 16 * m + 16 by omega, List.replicate_add]
      rw [hRep, ptsTo_append (by simp; omega), List.length_replicate, hAddrEq]
      sep_perm
    exact hPostPerm.trans hCont

private theorem ipm_sepConj_eq (P Q : SepProp) :
    AtomSep.IPM.instIpmLogicAtomSep.sepConj P Q = (P ∗ Q) := rfl

private theorem wpFuncM_step_desc4x64
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {blk : V4Block} {a baseOff : Nat} {v0 v1 v2 v3 : VarId} {w0 w1 w2 w3 : BitVec 64}
    {senv : List SymVal} {old32 : List (BitVec 8)} {P : SepProp} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α}
    (hLen : old32.length = 32)
    (h0a : blk.ops[a]? = some (.pure (.allocaAddr 0 (baseOff : Int)) []))
    (h0s : blk.ops[a + 1]? = some (.store .w64 0 v0))
    (h1a : blk.ops[a + 2]? = some (.pure (.allocaAddr 0 ((baseOff + 8 : Nat) : Int)) []))
    (h1s : blk.ops[a + 3]? = some (.store .w64 0 v1))
    (h2a : blk.ops[a + 4]? = some (.pure (.allocaAddr 0 ((baseOff + 16 : Nat) : Int)) []))
    (h2s : blk.ops[a + 5]? = some (.store .w64 0 v2))
    (h3a : blk.ops[a + 6]? = some (.pure (.allocaAddr 0 ((baseOff + 24 : Nat) : Int)) []))
    (h3s : blk.ops[a + 7]? = some (.store .w64 0 v3))
    (hv0 : (symEnvGet (.ptr 0 baseOff :: senv) v0).eval (fun _ => ab 0) = .int .w64 w0)
    (hv1 : (symEnvGet (.ptr 0 (baseOff + 8) :: .ptr 0 baseOff :: senv) v1).eval (fun _ => ab 0) = .int .w64 w1)
    (hv2 : (symEnvGet (.ptr 0 (baseOff + 16) :: .ptr 0 (baseOff + 8) :: .ptr 0 baseOff :: senv) v2).eval (fun _ => ab 0) = .int .w64 w2)
    (hv3 : (symEnvGet (.ptr 0 (baseOff + 24) :: .ptr 0 (baseOff + 16) :: .ptr 0 (baseOff + 8) :: .ptr 0 baseOff :: senv) v3).eval (fun _ => ab 0) = .int .w64 w3)
    (hCont : (ptsTo (ab 0 + BitVec.ofNat 64 baseOff) .full
        (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3) ∗ P) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase ((blk.ops.drop (a + 8)).map .orig)
          ((.ptr 0 (baseOff + 24) :: .ptr 0 (baseOff + 16) :: .ptr 0 (baseOff + 8) ::
            .ptr 0 baseOff :: senv).map (SymVal.eval (fun _ => ab 0))) regs k)) :
    (ptsTo (ab 0 + BitVec.ofNat 64 baseOff) .full old32 ∗ P) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase ((blk.ops.drop a).map .orig)
          (senv.map (SymVal.eval (fun _ => ab 0))) regs k) := by
  have hStepAlloca : ∀ {idx off : Nat} {se : List SymVal},
      blk.ops[idx]? = some (.pure (.allocaAddr 0 off) []) →
      evalPromotedOps envCtx.symAddr ab cfg.tlsBase ((blk.ops.drop idx).map .orig)
        (se.map (SymVal.eval (fun _ => ab 0))) regs k =
      evalPromotedOps envCtx.symAddr ab cfg.tlsBase ((blk.ops.drop (idx + 1)).map .orig)
        ((.ptr 0 off :: se).map (SymVal.eval (fun _ => ab 0))) regs k := by
    intro idx off se hAt
    have hLt : idx < blk.ops.length := by
      cases h : decide (idx < blk.ops.length) with
      | true => exact of_decide_eq_true h
      | false =>
        have hGe : blk.ops.length ≤ idx := by have := of_decide_eq_false h; omega
        rw [List.getElem?_eq_none hGe] at hAt; cases hAt
    have hEl : blk.ops[idx] = .pure (.allocaAddr 0 off) [] := by
      rw [List.getElem?_eq_getElem hLt] at hAt; exact Option.some.inj hAt
    rw [List.drop_eq_getElem_cons hLt, hEl, List.map_cons]
    dsimp only [evalPromotedOps, evalCorePureOp, envGetList]
    congr 1; simp only [List.map_cons, SymVal.eval]
    cases off with
    | zero => simp
    | succ m =>
      exact congrArg (fun x => Val.int .w64 (ab 0 + x) :: _) (AtomSep.BV.bv_ofInt_ofNat (m + 1))
  have hEnc64 : ∀ w : BitVec 64, Val.encodeLE .w64 (.int .w64 w) = leBytes64 w := fun _ => rfl
  have hA8 : ab 0 + BitVec.ofNat 64 baseOff + 8#64 = ab 0 + BitVec.ofNat 64 (baseOff + 8) := by
    rw [BitVec.add_assoc]; congr 1; bv_solve
  have hA16 : ab 0 + BitVec.ofNat 64 (baseOff + 8) + 8#64 = ab 0 + BitVec.ofNat 64 (baseOff + 16) := by
    rw [BitVec.add_assoc]; congr 1; bv_solve
  have hA24 : ab 0 + BitVec.ofNat 64 (baseOff + 16) + 8#64 = ab 0 + BitVec.ofNat 64 (baseOff + 24) := by
    rw [BitVec.add_assoc]; congr 1; bv_solve
  rw [AtomSep.ptsTo_split_at (n := 8) (by omega) (by omega), hA8,
      AtomSep.ptsTo_split_at (n := 8) (bs := old32.drop 8) (by simp; omega) (by simp; omega), hA16,
      AtomSep.ptsTo_split_at (n := 8) (bs := (old32.drop 8).drop 8) (by simp; omega) (by simp; omega), hA24]
  have hAddr0 : ((symEnvGet (.ptr 0 baseOff :: senv) 0).eval (fun _ => ab 0)).as64 =
      ab 0 + BitVec.ofNat 64 baseOff := by
    dsimp only [symEnvGet, SymVal.eval]; cases baseOff with | zero => simp [Val.as64] | succ _ => simp [Val.as64]
  have hAddr1 : ((symEnvGet (.ptr 0 (baseOff + 8) :: .ptr 0 baseOff :: senv) 0).eval (fun _ => ab 0)).as64 =
      ab 0 + BitVec.ofNat 64 (baseOff + 8) := by
    dsimp only [symEnvGet, SymVal.eval]; simp [Val.as64]
  have hAddr2 : ((symEnvGet (.ptr 0 (baseOff + 16) :: .ptr 0 (baseOff + 8) :: .ptr 0 baseOff :: senv) 0).eval (fun _ => ab 0)).as64 =
      ab 0 + BitVec.ofNat 64 (baseOff + 16) := by
    dsimp only [symEnvGet, SymVal.eval]; simp [Val.as64]
  have hAddr3 : ((symEnvGet (.ptr 0 (baseOff + 24) :: .ptr 0 (baseOff + 16) :: .ptr 0 (baseOff + 8) :: .ptr 0 baseOff :: senv) 0).eval (fun _ => ab 0)).as64 =
      ab 0 + BitVec.ofNat 64 (baseOff + 24) := by
    dsimp only [symEnvGet, SymVal.eval]; simp [Val.as64]
  rw [hStepAlloca h0a]
  sep_pick ptsTo (ab 0 + BitVec.ofNat 64 baseOff) .full (old32.take 8)
  refine wpFuncM_step_store_drop h0s hAddr0 hv0 (by simp [MemW.bytes]; omega) ?_
  rw [hEnc64, hStepAlloca h1a]
  sep_pick ptsTo (ab 0 + BitVec.ofNat 64 (baseOff + 8)) .full ((old32.drop 8).take 8)
  refine wpFuncM_step_store_drop h1s hAddr1 hv1 (by simp [MemW.bytes]; omega) ?_
  rw [hEnc64, hStepAlloca h2a]
  sep_pick ptsTo (ab 0 + BitVec.ofNat 64 (baseOff + 16)) .full (((old32.drop 8).drop 8).take 8)
  refine wpFuncM_step_store_drop h2s hAddr2 hv2 (by simp [MemW.bytes]; omega) ?_
  rw [hEnc64, hStepAlloca h3a]
  sep_pick ptsTo (ab 0 + BitVec.ofNat 64 (baseOff + 24)) .full (((old32.drop 8).drop 8).drop 8)
  refine wpFuncM_step_store_drop h3s hAddr3 hv3 (by simp [MemW.bytes]; omega) ?_
  rw [hEnc64]
  refine (?_ : _ ⊢ (ptsTo (ab 0 + BitVec.ofNat 64 baseOff) .full
      (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3) ∗ P)).trans hCont
  have hL64 : ∀ w : BitVec 64, (leBytes64 w).length = 8 := fun _ => by simp [leBytes64]
  rw [ptsTo_append (by simp [hL64]), ptsTo_append (by simp [hL64]),
      ptsTo_append (by simp [hL64])]
  simp only [List.length_append, hL64]
  have h16 : ab 0 + BitVec.ofNat 64 baseOff + 16#64 = ab 0 + BitVec.ofNat 64 (baseOff + 16) := by
    rw [BitVec.add_assoc]; congr 1; bv_solve
  have h24 : ab 0 + BitVec.ofNat 64 baseOff + 24#64 = ab 0 + BitVec.ofNat 64 (baseOff + 24) := by
    rw [BitVec.add_assoc]; congr 1; bv_solve
  rw [hA8, h16, h24]
  simp only [ipm_sepConj_eq]
  sep_perm

private theorem bytes_eq_of_chunk16_eq {bs1 bs2 : List (BitVec 8)} :
    ∀ (n lo : Nat),
      16 * (lo + n) ≤ bs1.length → 16 * (lo + n) ≤ bs2.length →
      (∀ k, lo ≤ k → k < lo + n →
        (bs1.drop (16 * k)).take 16 = (bs2.drop (16 * k)).take 16) →
      (bs1.drop (16 * lo)).take (16 * n) = (bs2.drop (16 * lo)).take (16 * n)
  | 0, _, _, _, _ => by simp
  | m + 1, lo, h1, h2, hCh => by
    have hSplit : ∀ bs : List (BitVec 8),
        (bs.drop (16 * lo)).take (16 * (m + 1)) =
          (bs.drop (16 * lo)).take 16 ++ (bs.drop (16 * (lo + 1))).take (16 * m) := by
      intro bs
      rw [show 16 * (m + 1) = 16 + 16 * m by omega, List.take_add, List.drop_drop,
          show 16 * lo + 16 = 16 * (lo + 1) by omega]
    rw [hSplit bs1, hSplit bs2, hCh lo (by omega) (by omega),
        bytes_eq_of_chunk16_eq m (lo + 1) (by omega) (by omega) (fun k hk1 hk2 => hCh k (by omega) (by omega))]

private theorem cbd2CstSlotsBytes_chunk16 (k : Nat) (hk1 : 117 ≤ k) (hk2 : k < 139) :
    (cbd2CstSlotsBytes.drop (16 * (k - 117))).take 16 = leBytes128 (cbd2CstWork (fun _ => 0#128) k) := by
  have hIdx : k - 117 < 22 := by omega
  have hK : k = 117 + (k - 117) := by omega
  generalize k - 117 = j at hIdx hK
  subst hK
  match j, hIdx with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _
  | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ =>
    decide
  | _ + 22, h => omega

private theorem cbd2CstSlotsBytes_length : cbd2CstSlotsBytes.length = 352 := by decide

private theorem b143_blk_eq :
    mlkemV5Encaps1_l1.blocks[143]? = some (mlkemV5Encaps1_l1.blocks[143]!) := rfl

private theorem b144_blk_eq :
    mlkemV5Encaps1_l1.blocks[144]? = some (mlkemV5Encaps1_l1.blocks[144]!) := rfl

private theorem b143_promote_ops_eq :
    (promoteBlock (keptAllocaPlan 16896) 143 (mlkemV5Encaps1_l1.blocks[143]!)).ops =
      (mlkemV5Encaps1_l1.blocks[143]!).ops.map .orig :=
  promoteBlock_ops_empty (keptAllocaPlan 16896) 143 _ rfl rfl

private theorem b144_promote_ops_eq :
    (promoteBlock (keptAllocaPlan 16896) 144 (mlkemV5Encaps1_l1.blocks[144]!)).ops =
      (mlkemV5Encaps1_l1.blocks[144]!).ops.map .orig :=
  promoteBlock_ops_empty (keptAllocaPlan 16896) 144 _ rfl rfl

/-- Step `b143` (ops `0..135` → `b144`): zeroes `ct1` (`960` B) and `rHat` (`1536` B) via external
    `memset`, copies `coins` to `[0x3090..0x30b0)` and builds `coins‖0, coins‖1, coins‖2` at
    `[0x3f70..0x3fd3)`, zeroes `prf0` (`128` B) and the top `80` B of `prf1`, and jumps to `b144`. -/
private theorem b143_to_b144_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {coins ct1Old coinsSpillOld b12464Old rHatOld msgOld prf1HiOld prf0Old : List (BitVec 8)}
    (hAb : (ab 0).toNat + 16896 ≤ 2 ^ 64)
    (hMemset960 : Encaps1Memset960Ok envCtx)
    (hMemset1536 : Encaps1Memset1536Ok envCtx)
    (hCoinsLen : coins.length = 32)
    (hCt1Len : ct1Old.length = 960)
    (hSpillLen : coinsSpillOld.length = 32)
    (hB12464Len : b12464Old.length = 1)
    (hRHatLen : rHatOld.length = 1536)
    (hMsgLen : msgOld.length = 99)
    (hPrf1HiLen : prf1HiOld.length = 80)
    (hPrf0Len : prf0Old.length = 128)
    (hCont :
      (ptsTo (ab 0 + 6832#64) .full coins ∗
       ptsTo (ab 0 + 11472#64) .full (List.replicate 960 0#8) ∗
       ptsTo (ab 0 + 12432#64) .full coins ∗
       ptsTo (ab 0 + 12464#64) .full [0#8] ∗
       ptsTo (ab 0 + 12480#64) .full (List.replicate 1536 0#8) ∗
       ptsTo (ab 0 + 15760#64) .full (List.replicate 80 0#8) ∗
       ptsTo (ab 0 + 16240#64) .full (coins ++ [0#8]) ∗
       ptsTo (ab 0 + 16273#64) .full (coins ++ [1#8]) ∗
       ptsTo (ab 0 + 16306#64) .full (coins ++ [2#8]) ∗
       ptsTo (ab 0 + 16560#64) .full (List.replicate 128 0#8) ∗
       F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
        post tailPost 144
        [ .int .w64 (ab 0 + 4304#64), .int .w64 (ab 0 + 16560#64), .int .w64 128#64,
          .int .w64 (ab 0 + 15712#64), .int .w64 128#64, .int .w64 (ab 0 + 16960#64),
          .int .w64 33#64, .int .w64 (ab 0 + 4304#64), .int .w64 (ab 0 + 16306#64),
          .int .w64 (ab 0 + 12480#64), .v128 0#128, .int .w64 (ab 0 + 16240#64),
          .int .w64 (ab 0 + 16273#64) ] []) :
    (ptsTo (ab 0 + 6832#64) .full coins ∗
     ptsTo (ab 0 + 11472#64) .full ct1Old ∗
     ptsTo (ab 0 + 12432#64) .full coinsSpillOld ∗
     ptsTo (ab 0 + 12464#64) .full b12464Old ∗
     ptsTo (ab 0 + 12480#64) .full rHatOld ∗
     ptsTo (ab 0 + 15760#64) .full prf1HiOld ∗
     ptsTo (ab 0 + 16240#64) .full msgOld ∗
     ptsTo (ab 0 + 16560#64) .full prf0Old ∗
     F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
        post tailPost 143 [.int .w64 (ab 0 + 16960#64)] [] := by
  refine AtomSep.Entails.trans ?_
    (wpPromotedBlock_step_blk_eq arm64V4Arch envCtx cfg ab (fun o _ => onExit o)
      (arm64WpSyscall_frame_l .erased cfg _) mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
      Encaps1V5Prologue.encaps1V5_keptPlan_valid post tailPost 143 b143_blk_eq
      b143_promote_ops_eq [.int .w64 (ab 0 + 16960#64)] [])
  change _ ⊢ arm64WpFuncM envCtx cfg onExit _ _
    (evalPromotedOps envCtx.symAddr ab cfg.tlsBase
      (((mlkemV5Encaps1_l1.blocks[143]!).ops.drop 0).map .orig)
      (([.ptr 0 16960] : List SymVal).map (SymVal.eval (fun _ => ab 0))) [] _)
  -- ops 0..8 (pure)
  refine wpFuncM_step_pure_drop (n := 9) rfl ?_
  -- op 9: memset(ct1, 0, 960)
  rcases hMemset960 ct1Old hCt1Len with ⟨spec960, hCall960, hPre960, hPost960⟩
  have hBndCt1 : (ab 0 + 11472#64).toNat + 960 ≤ 2 ^ 64 := by
    have : (ab 0 + 11472#64).toNat = (ab 0).toNat + 11472 := by bv_solve
    omega
  sep_pick ptsTo (ab 0 + 11472#64) .full ct1Old
  refine wpFuncM_step_call_drop spec960 rfl rfl hCall960
    (AtomSep.sepConj_mono_left _ (hPre960 _ hBndCt1)) ?_
  intro rets9
  refine (AtomSep.sepConj_mono_right _ (hPost960 _ rets9)).trans ?_
  rw [← AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_right ?_
  rintro ⟨rv9, rfl⟩
  change _ ⊢ arm64WpFuncM envCtx cfg onExit _ _
    (evalPromotedOps envCtx.symAddr ab cfg.tlsBase _ ((SymVal.val rv9 :: _).map (SymVal.eval (fun _ => ab 0))) [] _)
  -- ops 10..23 (pure)
  refine wpFuncM_step_pure_drop (n := 14) rfl ?_
  -- Split coins into 16 + 16 for loads at ops 24, 27
  have hCoinsSplit : ptsTo (ab 0 + 6832#64) .full coins =
      (ptsTo (ab 0 + 6832#64) .full (coins.take 16) ∗ ptsTo (ab 0 + 6848#64) .full (coins.drop 16)) := by
    rw [AtomSep.ptsTo_split_at (n := 16) (by omega) (by omega),
        show ab 0 + 6832#64 + 16#64 = ab 0 + 6848#64 by rw [BitVec.add_assoc]; rfl]
  have hCLoLen : (coins.take 16).length = 16 := by simp [hCoinsLen]
  have hCHiLen : (coins.drop 16).length = 16 := by simp [hCoinsLen]
  have hEncCLo : leBytes128 (word128OfBytesLE (coins.take 16) 0) = coins.take 16 := by
    have h := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := coins.take 16) (off := 0) (by omega)
    rw [List.drop_zero, List.take_take, Nat.min_self] at h
    exact h
  have hEncCHi : leBytes128 (word128OfBytesLE (coins.drop 16) 0) = coins.drop 16 := by
    have h := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := coins.drop 16) (off := 0) (by omega)
    have hLe : (coins.drop 16).length ≤ 16 := by omega
    rw [List.drop_zero, List.take_of_length_le hLe] at h
    exact h
  rw [hCoinsSplit]
  -- op 24: load coins_lo
  sep_pick ptsTo (ab 0 + 6832#64) .full (coins.take 16)
  refine wpFuncM_step_load128_drop rfl rfl hCLoLen ?_
  -- ops 25..26 (pure)
  refine wpFuncM_step_pure_drop (n := 2) rfl ?_
  -- op 27: load coins_hi
  sep_pick ptsTo (ab 0 + 6848#64) .full (coins.drop 16)
  refine wpFuncM_step_load128_drop rfl rfl hCHiLen ?_
  -- ops 28..35 (pure)
  refine wpFuncM_step_pure_drop (n := 8) rfl ?_
  -- op 36: store .w8 0#8 @ 12464
  sep_pick ptsTo (ab 0 + 12464#64) .full b12464Old
  refine wpFuncM_step_store_drop (v := .int .w8 0#8) rfl rfl rfl hB12464Len ?_
  rw [ProofLib.V4.Tactics.val_encodeLE_w8]
  -- ops 37..39 (pure)
  refine wpFuncM_step_pure_drop (n := 3) rfl ?_
  -- Split coinsSpillOld into 16 + 16 for stores at ops 40, 42
  rw [AtomSep.ptsTo_split_at (n := 16) (bs := coinsSpillOld) (by omega) (by omega)]
  have hA12448 : ab 0 + 12432#64 + 16#64 = ab 0 + 12448#64 := by rw [BitVec.add_assoc]; rfl
  rw [hA12448]
  -- op 40: store coins_lo @ 12432
  sep_pick ptsTo (ab 0 + 12432#64) .full (coinsSpillOld.take 16)
  refine wpFuncM_step_store_drop (v := .v128 (word128OfBytesLE (coins.take 16) 0))
    rfl rfl rfl (by simp [MemW.bytes]; omega) ?_
  rw [encodeLE_w128_eq_leBytes128, hEncCLo]
  -- op 41 (pure)
  refine wpFuncM_step_pure_drop (n := 1) rfl ?_
  -- op 42: store coins_hi @ 12448
  sep_pick ptsTo (ab 0 + 12448#64) .full (coinsSpillOld.drop 16)
  refine wpFuncM_step_store_drop (v := .v128 (word128OfBytesLE (coins.drop 16) 0))
    rfl rfl rfl (by simp [MemW.bytes]; omega) ?_
  rw [encodeLE_w128_eq_leBytes128, hEncCHi]
  -- op 43: memset(rHat, 0, 1536)
  rcases hMemset1536 rHatOld hRHatLen with ⟨spec1536, hCall1536, hPre1536, hPost1536⟩
  have hBndRHat : (ab 0 + 12480#64).toNat + 1536 ≤ 2 ^ 64 := by
    have : (ab 0 + 12480#64).toNat = (ab 0).toNat + 12480 := by bv_solve
    omega
  sep_pick ptsTo (ab 0 + 12480#64) .full rHatOld
  refine wpFuncM_step_call_drop spec1536 rfl rfl hCall1536
    (AtomSep.sepConj_mono_left _ (hPre1536 _ hBndRHat)) ?_
  intro rets43
  refine (AtomSep.sepConj_mono_right _ (hPost1536 _ rets43)).trans ?_
  rw [← AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_right ?_
  rintro ⟨rv43, rfl⟩
  change _ ⊢ arm64WpFuncM envCtx cfg onExit _ _
    (evalPromotedOps envCtx.symAddr ab cfg.tlsBase _ ((SymVal.val rv43 :: _).map (SymVal.eval (fun _ => ab 0))) [] _)
  -- op 44 (pure), op 45: load coins_lo @ 12432
  refine wpFuncM_step_pure_drop (n := 1) rfl ?_
  sep_pick ptsTo (ab 0 + 12432#64) .full (coins.take 16)
  refine wpFuncM_step_load128_drop rfl rfl hCLoLen ?_
  -- ops 46..51 (pure), op 52: load coins_hi @ 12448
  refine wpFuncM_step_pure_drop (n := 6) rfl ?_
  sep_pick ptsTo (ab 0 + 12448#64) .full (coins.drop 16)
  refine wpFuncM_step_load128_drop rfl rfl hCHiLen ?_
  -- Split msgOld (99 B at 16240) into 9 exact slices: 16, 16, 1, 16, 16, 1, 16, 16, 1
  rw [AtomSep.ptsTo_split_at (n := 16) (bs := msgOld) (by omega) (by omega),
      AtomSep.ptsTo_split_at (n := 16) (bs := msgOld.drop 16) (by simp; omega) (by simp; omega),
      AtomSep.ptsTo_split_at (n := 1) (bs := (msgOld.drop 16).drop 16) (by simp; omega) (by simp; omega),
      AtomSep.ptsTo_split_at (n := 16) (bs := ((msgOld.drop 16).drop 16).drop 1) (by simp; omega) (by simp; omega),
      AtomSep.ptsTo_split_at (n := 16) (bs := (((msgOld.drop 16).drop 16).drop 1).drop 16) (by simp; omega) (by simp; omega),
      AtomSep.ptsTo_split_at (n := 1) (bs := ((((msgOld.drop 16).drop 16).drop 1).drop 16).drop 16) (by simp; omega) (by simp; omega),
      AtomSep.ptsTo_split_at (n := 16) (bs := (((((msgOld.drop 16).drop 16).drop 1).drop 16).drop 16).drop 1) (by simp; omega) (by simp; omega),
      AtomSep.ptsTo_split_at (n := 16) (bs := ((((((msgOld.drop 16).drop 16).drop 1).drop 16).drop 16).drop 1).drop 16) (by simp; omega) (by simp; omega)]
  have hM16256 : ab 0 + 16240#64 + 16#64 = ab 0 + 16256#64 := by rw [BitVec.add_assoc]; rfl
  have hM16272 : ab 0 + 16256#64 + 16#64 = ab 0 + 16272#64 := by rw [BitVec.add_assoc]; rfl
  have hM16273 : ab 0 + 16272#64 + 1#64  = ab 0 + 16273#64 := by rw [BitVec.add_assoc]; rfl
  have hM16289 : ab 0 + 16273#64 + 16#64 = ab 0 + 16289#64 := by rw [BitVec.add_assoc]; rfl
  have hM16305 : ab 0 + 16289#64 + 16#64 = ab 0 + 16305#64 := by rw [BitVec.add_assoc]; rfl
  have hM16306 : ab 0 + 16305#64 + 1#64  = ab 0 + 16306#64 := by rw [BitVec.add_assoc]; rfl
  have hM16322 : ab 0 + 16306#64 + 16#64 = ab 0 + 16322#64 := by rw [BitVec.add_assoc]; rfl
  have hM16338 : ab 0 + 16322#64 + 16#64 = ab 0 + 16338#64 := by rw [BitVec.add_assoc]; rfl
  rw [hM16256, hM16272, hM16273, hM16289, hM16305, hM16306, hM16322, hM16338]
  -- ops 53..55: store cLo @ 16240
  refine wpFuncM_step_pure_drop (n := 2) rfl ?_
  sep_pick ptsTo (ab 0 + 16240#64) .full (msgOld.take 16)
  refine wpFuncM_step_store_drop (v := .v128 (word128OfBytesLE (coins.take 16) 0))
    rfl rfl rfl (by simp [MemW.bytes]; omega) ?_
  rw [encodeLE_w128_eq_leBytes128, hEncCLo]
  -- ops 56..60: store cLo @ 16273
  refine wpFuncM_step_pure_drop (n := 4) rfl ?_
  sep_pick ptsTo (ab 0 + 16273#64) .full ((((msgOld.drop 16).drop 16).drop 1).take 16)
  refine wpFuncM_step_store_drop (v := .v128 (word128OfBytesLE (coins.take 16) 0))
    rfl rfl rfl (by simp [MemW.bytes]; omega) ?_
  rw [encodeLE_w128_eq_leBytes128, hEncCLo]
  -- ops 61..67: store cLo @ 16306
  refine wpFuncM_step_pure_drop (n := 6) rfl ?_
  sep_pick ptsTo (ab 0 + 16306#64) .full (((((((msgOld.drop 16).drop 16).drop 1).drop 16).drop 16).drop 1).take 16)
  refine wpFuncM_step_store_drop (v := .v128 (word128OfBytesLE (coins.take 16) 0))
    rfl rfl rfl (by simp [MemW.bytes]; omega) ?_
  rw [encodeLE_w128_eq_leBytes128, hEncCLo]
  -- ops 68..74: store 1#8 @ 16305
  refine wpFuncM_step_pure_drop (n := 6) rfl ?_
  sep_pick ptsTo (ab 0 + 16305#64) .full ((((((msgOld.drop 16).drop 16).drop 1).drop 16).drop 16).take 1)
  refine wpFuncM_step_store_drop (v := .int .w8 1#8) rfl rfl rfl (by simp [MemW.bytes]; omega) ?_
  rw [ProofLib.V4.Tactics.val_encodeLE_w8]
  -- ops 75..82: store 2#8 @ 16338
  refine wpFuncM_step_pure_drop (n := 7) rfl ?_
  sep_pick ptsTo (ab 0 + 16338#64) .full ((((((((msgOld.drop 16).drop 16).drop 1).drop 16).drop 16).drop 1).drop 16).drop 16)
  refine wpFuncM_step_store_drop (v := .int .w8 2#8) rfl rfl rfl (by simp [MemW.bytes]; omega) ?_
  rw [ProofLib.V4.Tactics.val_encodeLE_w8]
  -- ops 83..90: store cHi @ 16289
  refine wpFuncM_step_pure_drop (n := 7) rfl ?_
  sep_pick ptsTo (ab 0 + 16289#64) .full (((((msgOld.drop 16).drop 16).drop 1).drop 16).take 16)
  refine wpFuncM_step_store_drop (v := .v128 (word128OfBytesLE (coins.drop 16) 0))
    rfl rfl rfl (by simp [MemW.bytes]; omega) ?_
  rw [encodeLE_w128_eq_leBytes128, hEncCHi]
  -- ops 91..95: store cHi @ 16322
  refine wpFuncM_step_pure_drop (n := 4) rfl ?_
  sep_pick ptsTo (ab 0 + 16322#64) .full ((((((((msgOld.drop 16).drop 16).drop 1).drop 16).drop 16).drop 1).drop 16).take 16)
  refine wpFuncM_step_store_drop (v := .v128 (word128OfBytesLE (coins.drop 16) 0))
    rfl rfl rfl (by simp [MemW.bytes]; omega) ?_
  rw [encodeLE_w128_eq_leBytes128, hEncCHi]
  -- ops 96..103: store 0#8 @ 16272
  refine wpFuncM_step_pure_drop (n := 7) rfl ?_
  sep_pick ptsTo (ab 0 + 16272#64) .full (((msgOld.drop 16).drop 16).take 1)
  refine wpFuncM_step_store_drop (v := .int .w8 0#8) rfl rfl rfl (by simp [MemW.bytes]; omega) ?_
  rw [ProofLib.V4.Tactics.val_encodeLE_w8]
  -- ops 104..109: store cHi @ 16256
  refine wpFuncM_step_pure_drop (n := 5) rfl ?_
  sep_pick ptsTo (ab 0 + 16256#64) .full ((msgOld.drop 16).take 16)
  refine wpFuncM_step_store_drop (v := .v128 (word128OfBytesLE (coins.drop 16) 0))
    rfl rfl rfl (by simp [MemW.bytes]; omega) ?_
  rw [encodeLE_w128_eq_leBytes128, hEncCHi]
  -- ops 110..125: zero prf0 (128 B @ 16560)
  sep_pick ptsTo (ab 0 + 16560#64) .full prf0Old
  refine wpFuncM_step_zero128_desc 8 110 16560 35 _ prf0Old _ hPrf0Len (by decide) rfl
    (fun j hj => by
      match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => exact ⟨rfl, rfl⟩
      | _ + 8, h => omega) ?_
  -- ops 126..135: zero prf1_hi (80 B @ 15760)
  sep_pick ptsTo (ab 0 + 15760#64) .full prf1HiOld
  refine wpFuncM_step_zero128_desc 5 126 15760 43 _ prf1HiOld _ hPrf1HiLen (by decide) rfl
    (fun j hj => by
      match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => exact ⟨rfl, rfl⟩
      | _ + 5, h => omega) ?_
  -- End of b143 → Term.br 144
  have hDropNil : (mlkemV5Encaps1_l1.blocks[143]!).ops.drop 136 = [] := rfl
  rw [hDropNil, List.map_nil]
  have hTerm143 : (mlkemV5Encaps1_l1.blocks[143]!).term =
      .br 144 [51, 46, 33, 39, 27, 111, 53, 14, 22, 73, 48, 31, 16] := rfl
  simp only [evalPromotedOps, hTerm143, evalPromotedTerm, envGetList_map_symVal, arm64WpFuncM_ret]
  -- Recombine coins, coinsSpill, msg0, msg1, msg2
  have hRecomb : ∀ (base : BitVec 64) (tag : BitVec 8),
      (ptsTo base .full (coins.take 16) ∗ ptsTo (base + 16#64) .full (coins.drop 16) ∗
        ptsTo (base + 32#64) .full [tag]) =
        ptsTo base .full (coins ++ [tag]) := by
    intro base tag
    have hCEq : coins.take 16 ++ coins.drop 16 = coins := List.take_append_drop 16 coins
    conv_rhs =>
      rw [← hCEq]
      rw [ptsTo_append (by simp only [List.length_append, List.length_cons, List.length_nil, hCLoLen, hCHiLen]; omega)]
      rw [ptsTo_append (by simp only [hCLoLen, hCHiLen]; omega)]
      rw [List.length_append, hCLoLen, hCHiLen,
          show BitVec.ofNat 64 (16 + 16) = 32#64 from rfl]
    apply AtomSep.Entails.antisymm <;> sep_perm
  have hC1 : (ptsTo (ab 0 + 12432#64) .full (coins.take 16) ∗
      ptsTo (ab 0 + 12448#64) .full (coins.drop 16)) =
      ptsTo (ab 0 + 12432#64) .full coins := by
    conv_rhs =>
      rw [← List.take_append_drop 16 coins]
      rw [ptsTo_append (by simp only [hCLoLen, hCHiLen]; omega)]
      rw [hCLoLen, hA12448]
  have hM0Eq : (ptsTo (ab 0 + 16240#64) .full (coins.take 16) ∗ ptsTo (ab 0 + 16256#64) .full (coins.drop 16) ∗
      ptsTo (ab 0 + 16272#64) .full [0#8]) = ptsTo (ab 0 + 16240#64) .full (coins ++ [0#8]) := by
    have := hRecomb (ab 0 + 16240#64) 0#8
    rw [hM16256, show ab 0 + 16240#64 + 32#64 = ab 0 + 16272#64 by rw [BitVec.add_assoc]; rfl] at this
    exact this
  have hM1Eq : (ptsTo (ab 0 + 16273#64) .full (coins.take 16) ∗ ptsTo (ab 0 + 16289#64) .full (coins.drop 16) ∗
      ptsTo (ab 0 + 16305#64) .full [1#8]) = ptsTo (ab 0 + 16273#64) .full (coins ++ [1#8]) := by
    have := hRecomb (ab 0 + 16273#64) 1#8
    rw [hM16289, show ab 0 + 16273#64 + 32#64 = ab 0 + 16305#64 by rw [BitVec.add_assoc]; rfl] at this
    exact this
  have hM2Eq : (ptsTo (ab 0 + 16306#64) .full (coins.take 16) ∗ ptsTo (ab 0 + 16322#64) .full (coins.drop 16) ∗
      ptsTo (ab 0 + 16338#64) .full [2#8]) = ptsTo (ab 0 + 16306#64) .full (coins ++ [2#8]) := by
    have := hRecomb (ab 0 + 16306#64) 2#8
    rw [hM16322, show ab 0 + 16306#64 + 32#64 = ab 0 + 16338#64 by rw [BitVec.add_assoc]; rfl] at this
    exact this
  refine (?_ : _ ⊢ _).trans hCont
  simp only [ipm_sepConj_eq, Nat.reduceMul]
  rw [hCoinsSplit, ← hC1, ← hM0Eq, ← hM1Eq, ← hM2Eq]
  sep_perm

/-- Step `b144` ops `0..50`: zeroes `prf1_lo` (`48` B) and `prf2` (`128` B), runs `keccak2` #1
    (`coins‖0, coins‖1` → `prf0, prf1`) and `keccak2` #2 (`coins‖2, coins‖2` → `prf2, out1`),
    and hands off at op `51` (`env51.length = 45`, `env51[35,37,39]` exact) to Piece G. -/
private theorem b144_head_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {coins desc1Old desc0Old out1TailOld prf2Old prf1LoOld : List (BitVec 8)}
    (hAb : (ab 0).toNat + 16896 ≤ 2 ^ 64)
    (hKeccak : Encaps1Keccak136_1fOk envCtx)
    (hCoinsLen : coins.length = 32)
    (hDesc1Len : desc1Old.length = 32)
    (hDesc0Len : desc0Old.length = 32)
    (hOut1TailLen : out1TailOld.length = 96)
    (hPrf2Len : prf2Old.length = 128)
    (hPrf1LoLen : prf1LoOld.length = 48)
    (hCont : ∀ env51 : List Val,
      env51.length = 45 →
      env51[35]? = some (.int .w64 (ab 0 + 12480#64)) →
      env51[37]? = some (.int .w64 (ab 0 + 4304#64)) →
      env51[39]? = some (.int .w64 (ab 0 + 16960#64)) →
      (ptsTo (ab 0 + 2224#64) .full
          (leBytes64 (ab 0 + 16306#64) ++ leBytes64 33#64 ++
           leBytes64 (ab 0 + 16306#64) ++ leBytes64 33#64) ∗
       ptsTo (ab 0 + 4304#64) .full (shake256List 128 (coins ++ [2#8])) ∗
       ptsTo (ab 0 + 14016#64) .full (shake256List 128 (coins ++ [2#8])) ∗
       ptsTo (ab 0 + 15712#64) .full (shake256List 128 (coins ++ [1#8])) ∗
       ptsTo (ab 0 + 16240#64) .full (coins ++ [0#8]) ∗
       ptsTo (ab 0 + 16273#64) .full (coins ++ [1#8]) ∗
       ptsTo (ab 0 + 16306#64) .full (coins ++ [2#8]) ∗
       ptsTo (ab 0 + 16560#64) .full (shake256List 128 (coins ++ [0#8])) ∗
       F) ⊢
      arm64WpFuncM envCtx cfg onExit
        (fun out => match out with
          | .jump nb nvs nrs =>
              arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
                post tailPost nb nvs nrs
          | .ret vals _nrs =>
              |==> (planKeptRes arm64V4Arch.logic mlkemV5Encaps1_l1.allocas (keptAllocaPlan 16896) ab ∗ post vals))
        (fun vals => |==> (planKeptRes arm64V4Arch.logic mlkemV5Encaps1_l1.allocas (keptAllocaPlan 16896) ab ∗ tailPost vals))
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase
          (((mlkemV5Encaps1_l1.blocks[144]!).ops.drop 51).map .orig) env51 []
          (fun env' regs' => evalPromotedTerm (mlkemV5Encaps1_l1.blocks[144]!).term env' regs'))) :
    (ptsTo (ab 0 + 2224#64) .full desc1Old ∗
     ptsTo (ab 0 + 4304#64) .full desc0Old ∗
     ptsTo (ab 0 + 4336#64) .full out1TailOld ∗
     ptsTo (ab 0 + 14016#64) .full prf2Old ∗
     ptsTo (ab 0 + 15712#64) .full prf1LoOld ∗
     ptsTo (ab 0 + 15760#64) .full (List.replicate 80 0#8) ∗
     ptsTo (ab 0 + 16240#64) .full (coins ++ [0#8]) ∗
     ptsTo (ab 0 + 16273#64) .full (coins ++ [1#8]) ∗
     ptsTo (ab 0 + 16306#64) .full (coins ++ [2#8]) ∗
     ptsTo (ab 0 + 16560#64) .full (List.replicate 128 0#8) ∗
     F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
        post tailPost 144
        [ .int .w64 (ab 0 + 4304#64), .int .w64 (ab 0 + 16560#64), .int .w64 128#64,
          .int .w64 (ab 0 + 15712#64), .int .w64 128#64, .int .w64 (ab 0 + 16960#64),
          .int .w64 33#64, .int .w64 (ab 0 + 4304#64), .int .w64 (ab 0 + 16306#64),
          .int .w64 (ab 0 + 12480#64), .v128 0#128, .int .w64 (ab 0 + 16240#64),
          .int .w64 (ab 0 + 16273#64) ] [] := by
  refine AtomSep.Entails.trans ?_
    (wpPromotedBlock_step_blk_eq arm64V4Arch envCtx cfg ab (fun o _ => onExit o)
      (arm64WpSyscall_frame_l .erased cfg _) mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
      Encaps1V5Prologue.encaps1V5_keptPlan_valid post tailPost 144 b144_blk_eq
      b144_promote_ops_eq _ [])
  let senv0 : List SymVal :=
    [ .ptr 0 16273, .ptr 0 16240, .val (.v128 0#128), .ptr 0 12480, .ptr 0 16306,
      .ptr 0 4304, .val (.int .w64 33#64), .ptr 0 16960, .val (.int .w64 128#64),
      .ptr 0 15712, .val (.int .w64 128#64), .ptr 0 16560, .ptr 0 4304 ]
  change _ ⊢ arm64WpFuncM envCtx cfg onExit _ _
    (evalPromotedOps envCtx.symAddr ab cfg.tlsBase
      (((mlkemV5Encaps1_l1.blocks[144]!).ops.drop 0).map .orig)
      (senv0.map (SymVal.eval (fun _ => ab 0))) [] _)
  -- ops 0..5: zero prf1_lo (48 B @ 15712)
  sep_pick ptsTo (ab 0 + 15712#64) .full prf1LoOld
  refine wpFuncM_step_zero128_desc 3 0 15712 2 senv0 prf1LoOld _ hPrf1LoLen (by decide) rfl
    (fun j hj => by match j, hj with | 0, _ | 1, _ | 2, _ => exact ⟨rfl, rfl⟩) ?_
  -- ops 6..21: zero prf2 (128 B @ 14016)
  sep_pick ptsTo (ab 0 + 14016#64) .full prf2Old
  refine wpFuncM_step_zero128_desc 8 6 14016 5 _ prf2Old _ hPrf2Len (by decide) rfl
    (fun j hj => by match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => exact ⟨rfl, rfl⟩) ?_
  -- ops 22..29: store desc0 @ 4304
  sep_pick ptsTo (ab 0 + 4304#64) .full desc0Old
  refine wpFuncM_step_desc4x64 (a := 22) (baseOff := 4304)
    (w0 := ab 0 + 16240#64) (w1 := 33#64) (w2 := ab 0 + 16273#64) (w3 := 33#64)
    hDesc0Len rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  -- Combine prf1_lo (48 B @ 15712) + prf1_hi (80 B @ 15760) = 128 B @ 15712
  have hPrf1Join : (ptsTo (ab 0 + 15712#64) .full (List.replicate 48 0#8) ∗
      ptsTo (ab 0 + 15760#64) .full (List.replicate 80 0#8)) =
      ptsTo (ab 0 + 15712#64) .full (List.replicate 128 0#8) := by
    rw [show List.replicate 128 0#8 = List.replicate 48 0#8 ++ List.replicate 80 0#8 by
          rw [show (128 : Nat) = 48 + 80 by omega, List.replicate_add],
        ptsTo_append (by decide), List.length_replicate,
        show ab 0 + 15712#64 + 48#64 = ab 0 + 15760#64 by rw [BitVec.add_assoc]; rfl]
  -- op 30: keccak2 #1 (coins‖0, coins‖1 → prf0 @ 16560, prf1 @ 15712)
  have hBnd : ∀ off len : Nat, 0 < len → off + len ≤ 16896 → (ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
    intro off len hPos h
    have hTo : (ab 0 + BitVec.ofNat 64 off).toNat = (ab 0).toNat + off := by
      have h1 : (BitVec.ofNat 64 off).toNat = off := by rw [BitVec.toNat_ofNat]; omega
      rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
    omega
  rcases hKeccak .full .full (ab 0 + 16240#64) (ab 0 + 16273#64)
    (coins ++ [0#8]) (coins ++ [1#8]) (List.replicate 128 0#8) (List.replicate 128 0#8)
    (by simp [hCoinsLen]) (by simp [hCoinsLen]) (by simp) (by simp)
    (hBnd 16240 33 (by omega) (by omega)) (hBnd 16273 33 (by omega) (by omega)) with
    ⟨specK1, hCallK1, hPreK1, hPostK1⟩
  refine (?_ : _ ⊢ _).trans (wpFuncM_step_call_drop specK1 rfl rfl hCallK1
    (AtomSep.sepConj_mono_left
      (ptsTo (ab 0 + 2224#64) .full desc1Old ∗
       ptsTo (ab 0 + 4336#64) .full out1TailOld ∗
       ptsTo (ab 0 + 14016#64) .full (List.replicate 128 0#8) ∗
       ptsTo (ab 0 + 16306#64) .full (coins ++ [2#8]) ∗ F)
      (hPreK1 _ _ _ (hBnd 4304 32 (by omega) (by omega))
        (hBnd 16560 128 (by omega) (by omega)) (hBnd 15712 128 (by omega) (by omega)))) ?_)
  · simp only [ipm_sepConj_eq, Nat.reduceMul]
    rw [← hPrf1Join]
    sep_perm
  intro rets30
  refine (AtomSep.sepConj_mono_right _ (hPostK1 _ _ _ rets30)).trans ?_
  repeat rw [← AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_right ?_
  rintro ⟨rv30, rfl⟩
  change _ ⊢ arm64WpFuncM envCtx cfg onExit _ _
    (evalPromotedOps envCtx.symAddr ab cfg.tlsBase _ ((SymVal.val rv30 :: _).map (SymVal.eval (fun _ => ab 0))) [] _)
  -- ops 31..41 (pure)
  refine wpFuncM_step_pure_drop (n := 11) rfl ?_
  -- ops 42..49: store desc1 @ 2224
  sep_pick ptsTo (ab 0 + 2224#64) .full desc1Old
  refine wpFuncM_step_desc4x64 (a := 42) (baseOff := 2224)
    (w0 := ab 0 + 16306#64) (w1 := 33#64) (w2 := ab 0 + 16306#64) (w3 := 33#64)
    hDesc1Len rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  -- Combine desc0 (32 B @ 4304) + out1TailOld (96 B @ 4336) = 128 B @ 4304
  let oldOut1 := (leBytes64 (ab 0 + 16240#64) ++ leBytes64 33#64 ++
      leBytes64 (ab 0 + 16273#64) ++ leBytes64 33#64) ++ out1TailOld
  have hOut1Join : (ptsTo (ab 0 + 4304#64) .full
      (leBytes64 (ab 0 + 16240#64) ++ leBytes64 33#64 ++
       leBytes64 (ab 0 + 16273#64) ++ leBytes64 33#64) ∗
      ptsTo (ab 0 + 4336#64) .full out1TailOld) =
      ptsTo (ab 0 + 4304#64) .full oldOut1 := by
    have hDLen : (leBytes64 (ab 0 + 16240#64) ++ leBytes64 33#64 ++
        leBytes64 (ab 0 + 16273#64) ++ leBytes64 33#64).length = 32 := by simp [leBytes64]
    conv_rhs =>
      dsimp only [oldOut1]
      rw [ptsTo_append (by omega), hDLen,
          show ab 0 + 4304#64 + 32#64 = ab 0 + 4336#64 by rw [BitVec.add_assoc]; rfl]
  -- op 50: keccak2 #2 (coins‖2, coins‖2 → prf2 @ 14016, out1 @ 4304) using ptsTo_dfracHalve
  rcases hKeccak (dfracHalve .full) (dfracHalve .full) (ab 0 + 16306#64) (ab 0 + 16306#64)
    (coins ++ [2#8]) (coins ++ [2#8]) (List.replicate 128 0#8) oldOut1
    (by simp [hCoinsLen]) (by simp [hCoinsLen]) (by simp)
    (by simp [oldOut1, leBytes64, hOut1TailLen])
    (hBnd 16306 33 (by omega) (by omega)) (hBnd 16306 33 (by omega) (by omega)) with
    ⟨specK2, hCallK2, hPreK2, hPostK2⟩
  refine (?_ : _ ⊢ _).trans (wpFuncM_step_call_drop specK2 rfl rfl hCallK2
    (AtomSep.sepConj_mono_left
      (ptsTo (ab 0 + 16560#64) .full (shake256List 128 (coins ++ [0#8])) ∗
       ptsTo (ab 0 + 15712#64) .full (shake256List 128 (coins ++ [1#8])) ∗
       ptsTo (ab 0 + 16240#64) .full (coins ++ [0#8]) ∗
       ptsTo (ab 0 + 16273#64) .full (coins ++ [1#8]) ∗ F)
      (hPreK2 _ _ _ (hBnd 2224 32 (by omega) (by omega))
        (hBnd 14016 128 (by omega) (by omega)) (hBnd 4304 128 (by omega) (by omega)))) ?_)
  · simp only [ipm_sepConj_eq, BitVec.toNat_ofNat, Nat.zero_add]
    rw [← hOut1Join, ptsTo_dfracHalve (ab 0 + 16306#64) .full (coins ++ [2#8])]
    sep_perm
  intro rets50
  refine (AtomSep.sepConj_mono_right _ (hPostK2 _ _ _ rets50)).trans ?_
  repeat rw [← AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_right ?_
  rintro ⟨rv50, rfl⟩
  refine (?_ : _ ⊢ _).trans (hCont _ (by rfl) (by rfl) (by rfl) (by rfl))
  simp only [BitVec.toNat_ofNat, Nat.zero_add]
  rw [ptsTo_dfracHalve (ab 0 + 16306#64) .full (coins ++ [2#8])]
  sep_perm

private theorem list_drop_take_append_left {α : Type} {xs ys : List α} {off len : Nat}
    (h : off + len ≤ xs.length) :
    ((xs ++ ys).drop off).take len = (xs.drop off).take len := by
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

private theorem list_drop_take_append_ge {α : Type} {xs ys : List α} {off len : Nat}
    (h : xs.length ≤ off) :
    ((xs ++ ys).drop off).take len = (ys.drop (off - xs.length)).take len := by
  rw [List.drop_append, List.drop_eq_nil_of_le h, List.nil_append]

private theorem list_drop_take_mid {α : Type} {a b c : List α} {off len : Nat}
    (ha : a.length = off) (hb : b.length = len) :
    (((a ++ b) ++ c).drop off).take len = b := by
  rw [List.append_assoc, list_drop_take_append_ge (by omega), ha, Nat.sub_self, List.drop_zero,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

set_option maxHeartbeats 600000 in
/-- **Phase 3 (`b143..b172` → `b173`) of `mlkem768::incremental::encapsulate1_serialized`** under
    `keptAllocaPlan 16896`:
    - Entry `b143` takes 1 argument `[.int .w64 (ab 0 + 16960#64)]`.
    - Zeroes `ct1` (`[0x2cd0..0x3090)`, `960` B) and `rHat[0..2]` (`[0x30c0..0x36c0)`, `1536` B)
      via external `memset`, spills `coins` to `[0x3090..0x30b0)`, runs `2× keccak2<136, 0x1f>`
      for `SHAKE-256(coins‖0, 1, 2)`, spills the 22 CBD2 constants (`cbd2CstSlotsBytes`) to
      `[0x750..0x8b0)`, computes `rHat[0..2] = NTT(CBD2(PRF(coins, 0..2)))` into `[0x30c0..0x36c0)`
      with `PolyBounded16 1664` and `PolyRepresents` matching `(sampleVecCbd2 3 coins 0).map polyNtt`,
      preserves `[0x0000..0x05a0)` (saved args), `[0x0a30..0x10d0)`, and `[0x12d0..0x2cd0)` (`ss`,
      `coins`, `A^T[0..2]`), and exits to `b173 [.int .w64 (envCtx.symAddr 30)] []`. -/
theorem encaps1V5_phase3_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {stack coins : List (BitVec 8)}
    (hAb : (ab 0).toNat + 16896 ≤ 2 ^ 64)
    (hMemset960 : Encaps1Memset960Ok envCtx)
    (hMemset1536 : Encaps1Memset1536Ok envCtx)
    (hKeccak : Encaps1Keccak136_1fOk envCtx)
    (hStackLen : stack.length = 16896)
    (hCoinsLen : coins.length = 32)
    (hCoins : (stack.drop 0x1ab0).take 32 = coins)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 16896 →
      (∀ i : Fin 3,
        (stack'.drop (0x30c0 + 512 * i.val)).take 512 =
          poly16VecBytes (encaps1Phase3RHat coins i)) →
      (∀ i : Fin 3,
        PolyBounded16 1664 (encaps1Phase3RHat coins i) ∧
        PolyRepresents (encaps1Phase3RHat coins i)
          (((sampleVecCbd2 3 coins 0).map polyNtt).getD i.val zeroPoly)) →
      (stack'.drop 0x2cd0).take 960 = List.replicate 960 0#8 →
      (stack'.drop 0x3090).take 32 = coins →
      (stack'.drop 0x750).take 352 = cbd2CstSlotsBytes →
      stack'.take 0x5a0 = stack.take 0x5a0 →
      (stack'.drop 0xa30).take 0x6a0 = (stack.drop 0xa30).take 0x6a0 →
      (stack'.drop 0x12d0).take 0x1a00 = (stack.drop 0x12d0).take 0x1a00 →
      (ptsTo (ab 0) .full stack' ∗ Encaps1Phase3RoCtx envCtx ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
          post tailPost 173 [.int .w64 (envCtx.symAddr 30)] []) :
    (ptsTo (ab 0) .full stack ∗ Encaps1Phase3RoCtx envCtx ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
        post tailPost 143 [.int .w64 (ab 0 + 16960#64)] [] := by
  -- 1. Partition stack (16896 B) into contiguous regions for b143..b144[0..50]
  let p0  := stack.take 2224
  let p1  := (stack.drop 2224).take 32
  let p2  := (stack.drop 2256).take 2048
  let p3  := (stack.drop 4304).take 32
  let p4  := (stack.drop 4336).take 96
  let p5  := (stack.drop 4432).take 2400
  let p7  := (stack.drop 6864).take 4608
  let p8  := (stack.drop 11472).take 960
  let p9  := (stack.drop 12432).take 32
  let p10 := (stack.drop 12464).take 1
  let p11 := (stack.drop 12465).take 15
  let p12 := (stack.drop 12480).take 1536
  let p13 := (stack.drop 14016).take 128
  let p14 := (stack.drop 14144).take 1568
  let p15a := (stack.drop 15712).take 48
  let p15b := (stack.drop 15760).take 80
  let p16 := (stack.drop 15840).take 400
  let p17 := (stack.drop 16240).take 99
  let p18 := (stack.drop 16339).take 221
  let p19 := (stack.drop 16560).take 128
  let p20 := stack.drop 16688
  have hStackDecomp : stack =
      p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ coins ++ p7 ++ p8 ++ p9 ++ p10 ++ p11 ++
      p12 ++ p13 ++ p14 ++ p15a ++ p15b ++ p16 ++ p17 ++ p18 ++ p19 ++ p20 := by
    have hCut : ∀ (a b : Nat), a ≤ b → b ≤ stack.length →
        stack.drop a = (stack.drop a).take (b - a) ++ stack.drop b := by
      intro a b hab hbl
      conv_lhs =>
        rw [← List.take_append_drop (b - a) (stack.drop a), List.drop_drop,
            show a + (b - a) = b by omega]
    have h0 := (List.take_append_drop 2224 stack).symm
    rw [hCut 2224 2256 (by omega) (by omega), hCut 2256 4304 (by omega) (by omega),
        hCut 4304 4336 (by omega) (by omega), hCut 4336 4432 (by omega) (by omega),
        hCut 4432 6832 (by omega) (by omega), hCut 6832 6864 (by omega) (by omega),
        hCut 6864 11472 (by omega) (by omega), hCut 11472 12432 (by omega) (by omega),
        hCut 12432 12464 (by omega) (by omega), hCut 12464 12465 (by omega) (by omega),
        hCut 12465 12480 (by omega) (by omega), hCut 12480 14016 (by omega) (by omega),
        hCut 14016 14144 (by omega) (by omega), hCut 14144 15712 (by omega) (by omega),
        hCut 15712 15760 (by omega) (by omega), hCut 15760 15840 (by omega) (by omega),
        hCut 15840 16240 (by omega) (by omega), hCut 16240 16339 (by omega) (by omega),
        hCut 16339 16560 (by omega) (by omega), hCut 16560 16688 (by omega) (by omega)] at h0
    simp only [hCoins, List.append_assoc] at h0 ⊢
    exact h0
  have hLens : p0.length = 2224 ∧ p1.length = 32 ∧ p2.length = 2048 ∧ p3.length = 32 ∧
      p4.length = 96 ∧ p5.length = 2400 ∧ p7.length = 4608 ∧ p8.length = 960 ∧
      p9.length = 32 ∧ p10.length = 1 ∧ p11.length = 15 ∧ p12.length = 1536 ∧
      p13.length = 128 ∧ p14.length = 1568 ∧ p15a.length = 48 ∧ p15b.length = 80 ∧
      p16.length = 400 ∧ p17.length = 99 ∧ p18.length = 221 ∧ p19.length = 128 ∧
      p20.length = 208 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [p0, p1, p2, p3, p4, p5, p7, p8, p9, p10, p11, p12, p13, p14, p15a, p15b,
        p16, p17, p18, p19, p20, hStackLen]
  have hStackPts : ptsTo (ab 0) .full stack =
      (ptsTo (ab 0) .full p0 ∗ ptsTo (ab 0 + 2224#64) .full p1 ∗
       ptsTo (ab 0 + 2256#64) .full p2 ∗ ptsTo (ab 0 + 4304#64) .full p3 ∗
       ptsTo (ab 0 + 4336#64) .full p4 ∗ ptsTo (ab 0 + 4432#64) .full p5 ∗
       ptsTo (ab 0 + 6832#64) .full coins ∗ ptsTo (ab 0 + 6864#64) .full p7 ∗
       ptsTo (ab 0 + 11472#64) .full p8 ∗ ptsTo (ab 0 + 12432#64) .full p9 ∗
       ptsTo (ab 0 + 12464#64) .full p10 ∗ ptsTo (ab 0 + 12465#64) .full p11 ∗
       ptsTo (ab 0 + 12480#64) .full p12 ∗ ptsTo (ab 0 + 14016#64) .full p13 ∗
       ptsTo (ab 0 + 14144#64) .full p14 ∗ ptsTo (ab 0 + 15712#64) .full p15a ∗
       ptsTo (ab 0 + 15760#64) .full p15b ∗ ptsTo (ab 0 + 15840#64) .full p16 ∗
       ptsTo (ab 0 + 16240#64) .full p17 ∗ ptsTo (ab 0 + 16339#64) .full p18 ∗
       ptsTo (ab 0 + 16560#64) .full p19 ∗ ptsTo (ab 0 + 16688#64) .full p20) := by
    conv_lhs => rw [hStackDecomp]
    repeat rw [ptsTo_append (by simp only [List.length_append, hLens, hCoinsLen]; omega)]
    simp only [List.length_append, hLens, hCoinsLen]
    apply AtomSep.Entails.antisymm <;> sep_perm
  -- 2. Step b143 → b144
  let Frest :=
    ptsTo (ab 0) .full p0 ∗ ptsTo (ab 0 + 2256#64) .full p2 ∗
    ptsTo (ab 0 + 4432#64) .full p5 ∗ ptsTo (ab 0 + 6864#64) .full p7 ∗
    ptsTo (ab 0 + 12465#64) .full p11 ∗ ptsTo (ab 0 + 14144#64) .full p14 ∗
    ptsTo (ab 0 + 15840#64) .full p16 ∗ ptsTo (ab 0 + 16339#64) .full p18 ∗
    ptsTo (ab 0 + 16688#64) .full p20 ∗ Encaps1Phase3RoCtx envCtx ∗ F
  have hStep143 := b143_to_b144_wp (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
    (post := post) (tailPost := tailPost)
    (F := ptsTo (ab 0 + 2224#64) .full p1 ∗ ptsTo (ab 0 + 4304#64) .full p3 ∗
      ptsTo (ab 0 + 4336#64) .full p4 ∗ ptsTo (ab 0 + 14016#64) .full p13 ∗
      ptsTo (ab 0 + 15712#64) .full p15a ∗ Frest)
    (ct1Old := p8) (coinsSpillOld := p9) (b12464Old := p10) (rHatOld := p12)
    (msgOld := p17) (prf1HiOld := p15b) (prf0Old := p19)
    hAb hMemset960 hMemset1536 hCoinsLen
    hLens.2.2.2.2.2.2.2.1 hLens.2.2.2.2.2.2.2.2.1 hLens.2.2.2.2.2.2.2.2.2.1
    hLens.2.2.2.2.2.2.2.2.2.2.2.1 hLens.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hLens.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hLens.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
  · rw [hStackPts]
    exact (by dsimp only [Frest]; sep_perm : _ ⊢ _).trans hStep143
  -- 3. Step b144 ops 0..50 (keccak2 #1 & #2)
  have hStep144 := b144_head_wp (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
    (post := post) (tailPost := tailPost)
    (F := ptsTo (ab 0 + 6832#64) .full coins ∗
      ptsTo (ab 0 + 11472#64) .full (List.replicate 960 0#8) ∗
      ptsTo (ab 0 + 12432#64) .full coins ∗
      ptsTo (ab 0 + 12464#64) .full [0#8] ∗
      ptsTo (ab 0 + 12480#64) .full (List.replicate 1536 0#8) ∗ Frest)
    (desc1Old := p1) (desc0Old := p3) (out1TailOld := p4) (prf2Old := p13) (prf1LoOld := p15a)
    hAb hKeccak hCoinsLen
    hLens.2.1 hLens.2.2.2.1 hLens.2.2.2.2.1
    hLens.2.2.2.2.2.2.2.2.2.2.2.2.1 hLens.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
  · exact (by sep_perm : _ ⊢ _).trans hStep144
  -- 4. Recombine stack9 (16896 B) and run Piece G (b144_tail + b145 + b146 → b147)
  intro env51 hEnvLen hEnv35 hEnv37 hEnv39
  let desc1 := leBytes64 (ab 0 + 16306#64) ++ leBytes64 33#64 ++
    leBytes64 (ab 0 + 16306#64) ++ leBytes64 33#64
  let prf0 := shake256List 128 (coins ++ [0#8])
  let prf1 := shake256List 128 (coins ++ [1#8])
  let prf2 := shake256List 128 (coins ++ [2#8])
  let m0 := coins ++ [0#8]
  let m1 := coins ++ [1#8]
  let m2 := coins ++ [2#8]
  have hDesc1L : desc1.length = 32 := by simp [desc1, leBytes64]
  have hP0L : prf0.length = 128 := shake256List_length 128 _
  have hP1L : prf1.length = 128 := shake256List_length 128 _
  have hP2L : prf2.length = 128 := shake256List_length 128 _
  have hM0L : m0.length = 33 := by simp [m0, hCoinsLen]
  have hM1L : m1.length = 33 := by simp [m1, hCoinsLen]
  have hM2L : m2.length = 33 := by simp [m2, hCoinsLen]
  let stack9 :=
    p0 ++ desc1 ++ p2 ++ prf2 ++ p5 ++ coins ++ p7 ++ List.replicate 960 0#8 ++
    coins ++ [0#8] ++ p11 ++ List.replicate 1536 0#8 ++ prf2 ++ p14 ++ prf1 ++
    p16 ++ m0 ++ m1 ++ m2 ++ p18 ++ prf0 ++ p20
  have hS9Len : stack9.length = 16896 := by
    simp only [stack9, List.length_append, List.length_replicate, List.length_cons, List.length_nil,
      hLens, hDesc1L, hCoinsLen, hP0L, hP1L, hP2L, hM0L, hM1L, hM2L]
  have hS9Pts : ptsTo (ab 0) .full stack9 =
      (ptsTo (ab 0) .full p0 ∗ ptsTo (ab 0 + 2224#64) .full desc1 ∗
       ptsTo (ab 0 + 2256#64) .full p2 ∗ ptsTo (ab 0 + 4304#64) .full prf2 ∗
       ptsTo (ab 0 + 4432#64) .full p5 ∗ ptsTo (ab 0 + 6832#64) .full coins ∗
       ptsTo (ab 0 + 6864#64) .full p7 ∗ ptsTo (ab 0 + 11472#64) .full (List.replicate 960 0#8) ∗
       ptsTo (ab 0 + 12432#64) .full coins ∗ ptsTo (ab 0 + 12464#64) .full [0#8] ∗
       ptsTo (ab 0 + 12465#64) .full p11 ∗ ptsTo (ab 0 + 12480#64) .full (List.replicate 1536 0#8) ∗
       ptsTo (ab 0 + 14016#64) .full prf2 ∗ ptsTo (ab 0 + 14144#64) .full p14 ∗
       ptsTo (ab 0 + 15712#64) .full prf1 ∗ ptsTo (ab 0 + 15840#64) .full p16 ∗
       ptsTo (ab 0 + 16240#64) .full m0 ∗ ptsTo (ab 0 + 16273#64) .full m1 ∗
       ptsTo (ab 0 + 16306#64) .full m2 ∗ ptsTo (ab 0 + 16339#64) .full p18 ∗
       ptsTo (ab 0 + 16560#64) .full prf0 ∗ ptsTo (ab 0 + 16688#64) .full p20) := by
    dsimp only [stack9]
    repeat
      rw [ptsTo_append (by
        simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
          hLens, hDesc1L, hCoinsLen, hP0L, hP1L, hP2L, hM0L, hM1L, hM2L]
        omega)]
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
      hLens, hDesc1L, hCoinsLen, hP0L, hP1L, hP2L, hM0L, hM1L, hM2L]
    apply AtomSep.Entails.antisymm <;> sep_perm
  have hStepG := b144_tail_to_b147_wp (envCtx := envCtx) (cfg := cfg) (ab := ab)
    (onExit := onExit) (post := post) (tailPost := tailPost) (F := F)
    (stack := stack9) (env51 := env51) hS9Len hEnvLen hEnv35 hEnv37 hEnv39 ?_
  · exact (by rw [hS9Pts]; dsimp only [Frest, desc1, prf0, prf1, prf2, m0, m1, m2]; sep_perm : _ ⊢ _).trans hStepG
  -- 5. Extract Piece G postconditions and run Piece F (b147_loop_wp)
  intro stack10 fStack9 fStack10 hS10Len hS10Ch
  -- Key slice facts on stack9
  have hS9_pref0 : stack9.take 2224 = stack.take 2224 := by
    dsimp only [stack9, p0]
    simp only [List.append_assoc]
    rw [List.take_append_of_le_length (by simp [hStackLen]), List.take_take, Nat.min_self]
  have hS9_p2 : (stack9.drop 2256).take 2048 = (stack.drop 2256).take 2048 := by
    have hPreLen : (p0 ++ desc1).length = 2256 := by
      simp only [List.length_append, hLens, hDesc1L]
    have hEq : stack9 = ((p0 ++ desc1) ++ p2) ++ (prf2 ++ p5 ++ coins ++ p7 ++
        List.replicate 960 0#8 ++ coins ++ [0#8] ++ p11 ++ List.replicate 1536 0#8 ++ prf2 ++
        p14 ++ prf1 ++ p16 ++ m0 ++ m1 ++ m2 ++ p18 ++ prf0 ++ p20) := by
      dsimp only [stack9]; simp only [List.append_assoc]
    rw [hEq]; exact list_drop_take_mid hPreLen hLens.2.2.1
  have hS9_mid : (stack9.drop 4432).take 7040 = (stack.drop 4432).take 7040 := by
    have hPreLen : (p0 ++ desc1 ++ p2 ++ prf2).length = 4432 := by
      simp only [List.length_append, hLens, hDesc1L, hP2L]
    have hMidEq : p5 ++ coins ++ p7 = (stack.drop 4432).take 7040 := by
      dsimp only [p5, p7]
      rw [← hCoins]
      have h1 := (List.take_append_drop 2400 ((stack.drop 4432).take 7040)).symm
      rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.drop_drop] at h1
      have h2 := (List.take_append_drop 32 ((stack.drop (4432 + 2400)).take (7040 - 2400))).symm
      rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.drop_drop] at h2
      rw [h2] at h1
      simpa only [List.append_assoc] using h1.symm
    have hMidLen : (p5 ++ coins ++ p7).length = 7040 := by
      simp only [List.length_append, hLens, hCoinsLen]
    have hEq : stack9 = ((p0 ++ desc1 ++ p2 ++ prf2) ++ (p5 ++ coins ++ p7)) ++
        (List.replicate 960 0#8 ++ coins ++ [0#8] ++ p11 ++ List.replicate 1536 0#8 ++ prf2 ++
        p14 ++ prf1 ++ p16 ++ m0 ++ m1 ++ m2 ++ p18 ++ prf0 ++ p20) := by
      dsimp only [stack9]; simp only [List.append_assoc]
    rw [hEq, list_drop_take_mid hPreLen hMidLen, hMidEq]
  have hS9_ct1 : (stack9.drop 11472).take 960 = List.replicate 960 0#8 := by
    have hPreLen : (p0 ++ desc1 ++ p2 ++ prf2 ++ p5 ++ coins ++ p7).length = 11472 := by
      simp only [List.length_append, hLens, hDesc1L, hCoinsLen, hP2L]
    have hEq : stack9 = ((p0 ++ desc1 ++ p2 ++ prf2 ++ p5 ++ coins ++ p7) ++
        List.replicate 960 0#8) ++ (coins ++ [0#8] ++ p11 ++ List.replicate 1536 0#8 ++ prf2 ++
        p14 ++ prf1 ++ p16 ++ m0 ++ m1 ++ m2 ++ p18 ++ prf0 ++ p20) := by
      dsimp only [stack9]; simp only [List.append_assoc]
    rw [hEq]; exact list_drop_take_mid hPreLen (List.length_replicate)
  have hS9_cSpill : (stack9.drop 12432).take 32 = coins := by
    have hPreLen : (p0 ++ desc1 ++ p2 ++ prf2 ++ p5 ++ coins ++ p7 ++ List.replicate 960 0#8).length = 12432 := by
      simp only [List.length_append, List.length_replicate, hLens, hDesc1L, hCoinsLen, hP2L]
    have hEq : stack9 = ((p0 ++ desc1 ++ p2 ++ prf2 ++ p5 ++ coins ++ p7 ++ List.replicate 960 0#8) ++
        coins) ++ ([0#8] ++ p11 ++ List.replicate 1536 0#8 ++ prf2 ++ p14 ++ prf1 ++ p16 ++
        m0 ++ m1 ++ m2 ++ p18 ++ prf0 ++ p20) := by
      dsimp only [stack9]; simp only [List.append_assoc]
    rw [hEq]; exact list_drop_take_mid hPreLen hCoinsLen
  have hS9_prf2 : (stack9.drop 14016).take 128 = prf2 := by
    have hPreLen : (p0 ++ desc1 ++ p2 ++ prf2 ++ p5 ++ coins ++ p7 ++ List.replicate 960 0#8 ++
        coins ++ [0#8] ++ p11 ++ List.replicate 1536 0#8).length = 14016 := by
      simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
        hLens, hDesc1L, hCoinsLen, hP2L]
    have hEq : stack9 = ((p0 ++ desc1 ++ p2 ++ prf2 ++ p5 ++ coins ++ p7 ++ List.replicate 960 0#8 ++
        coins ++ [0#8] ++ p11 ++ List.replicate 1536 0#8) ++ prf2) ++
        (p14 ++ prf1 ++ p16 ++ m0 ++ m1 ++ m2 ++ p18 ++ prf0 ++ p20) := by
      dsimp only [stack9]; simp only [List.append_assoc]
    rw [hEq]; exact list_drop_take_mid hPreLen hP2L
  have hS9_prf1 : (stack9.drop 15712).take 128 = prf1 := by
    have hPreLen : (p0 ++ desc1 ++ p2 ++ prf2 ++ p5 ++ coins ++ p7 ++ List.replicate 960 0#8 ++
        coins ++ [0#8] ++ p11 ++ List.replicate 1536 0#8 ++ prf2 ++ p14).length = 15712 := by
      simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
        hLens, hDesc1L, hCoinsLen, hP2L]
    have hEq : stack9 = ((p0 ++ desc1 ++ p2 ++ prf2 ++ p5 ++ coins ++ p7 ++ List.replicate 960 0#8 ++
        coins ++ [0#8] ++ p11 ++ List.replicate 1536 0#8 ++ prf2 ++ p14) ++ prf1) ++
        (p16 ++ m0 ++ m1 ++ m2 ++ p18 ++ prf0 ++ p20) := by
      dsimp only [stack9]; simp only [List.append_assoc]
    rw [hEq]; exact list_drop_take_mid hPreLen hP1L
  have hS9_prf0 : (stack9.drop 16560).take 128 = prf0 := by
    have hPreLen : (p0 ++ desc1 ++ p2 ++ prf2 ++ p5 ++ coins ++ p7 ++ List.replicate 960 0#8 ++
        coins ++ [0#8] ++ p11 ++ List.replicate 1536 0#8 ++ prf2 ++ p14 ++ prf1 ++
        p16 ++ m0 ++ m1 ++ m2 ++ p18).length = 16560 := by
      simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
        hLens, hDesc1L, hCoinsLen, hP1L, hP2L, hM0L, hM1L, hM2L]
    have hEq : stack9 = ((p0 ++ desc1 ++ p2 ++ prf2 ++ p5 ++ coins ++ p7 ++ List.replicate 960 0#8 ++
        coins ++ [0#8] ++ p11 ++ List.replicate 1536 0#8 ++ prf2 ++ p14 ++ prf1 ++
        p16 ++ m0 ++ m1 ++ m2 ++ p18) ++ prf0) ++ p20 := rfl
    rw [hEq]; exact list_drop_take_mid hPreLen hP0L
  -- Split stack10 for Piece F (b147_loop_wp)
  let work10 := stack10.take 4816
  let mid10  := (stack10.drop 4816).take 7664
  let rHat0_10 := (stack10.drop 12480).take 512
  let rHat1_10 := (stack10.drop 12992).take 512
  let rHat2_10 := (stack10.drop 13504).take 512
  let hi10   := (stack10.drop 14016).take 2872
  let spill8_10 := stack10.drop 16888
  have hLens10 : work10.length = 4816 ∧ mid10.length = 7664 ∧ rHat0_10.length = 512 ∧
      rHat1_10.length = 512 ∧ rHat2_10.length = 512 ∧ hi10.length = 2872 ∧
      spill8_10.length = 8 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [work10, mid10, rHat0_10, rHat1_10, rHat2_10, hi10, spill8_10, hS10Len]
  have hS10Decomp : stack10 = work10 ++ mid10 ++ rHat0_10 ++ rHat1_10 ++ rHat2_10 ++ hi10 ++ spill8_10 := by
    have hCut : ∀ (a b : Nat), a ≤ b → b ≤ stack10.length →
        stack10.drop a = (stack10.drop a).take (b - a) ++ stack10.drop b := by
      intro a b hab hbl
      conv_lhs =>
        rw [← List.take_append_drop (b - a) (stack10.drop a), List.drop_drop,
            show a + (b - a) = b by omega]
    have h0 := (List.take_append_drop 4816 stack10).symm
    rw [hCut 4816 12480 (by omega) (by omega), hCut 12480 12992 (by omega) (by omega),
        hCut 12992 13504 (by omega) (by omega), hCut 13504 14016 (by omega) (by omega),
        hCut 14016 16888 (by omega) (by omega)] at h0
    simpa only [List.append_assoc] using h0
  have hS10Pts : ptsTo (ab 0) .full stack10 =
      (ptsTo (ab 0) .full work10 ∗ ptsTo (ab 0 + 4816#64) .full mid10 ∗
       ptsTo (ab 0 + 12480#64) .full rHat0_10 ∗ ptsTo (ab 0 + 12992#64) .full rHat1_10 ∗
       ptsTo (ab 0 + 13504#64) .full rHat2_10 ∗ ptsTo (ab 0 + 14016#64) .full hi10 ∗
       ptsTo (ab 0 + 16888#64) .full spill8_10) := by
    conv_lhs => rw [hS10Decomp]
    repeat rw [ptsTo_append (by simp only [List.length_append, hLens10]; omega)]
    simp only [List.length_append, hLens10]
    apply AtomSep.Entails.antisymm <;> sep_perm
  -- Helper: word128OfBytesLE on a 128-byte slice of stack9
  have hWord128Slice : ∀ (baseOff t : Nat) (tgt : List (BitVec 8)),
      t < 8 → baseOff + 128 ≤ 16896 → (stack9.drop baseOff).take 128 = tgt →
      word128OfBytesLE stack9 (baseOff + 16 * t) = word128OfBytesLE tgt (16 * t) := by
    intro baseOff t tgt ht hBnd hSlice
    have hTgtLen : tgt.length = 128 := by rw [← hSlice]; simp [hS9Len]; omega
    have h1 := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := stack9) (off := baseOff + 16 * t) (by omega)
    have h2 := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := tgt) (off := 16 * t) (by omega)
    have hSl : (stack9.drop (baseOff + 16 * t)).take 16 = (tgt.drop (16 * t)).take 16 := by
      rw [← hSlice, List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
    have hEqL : leBytes128 (word128OfBytesLE stack9 (baseOff + 16 * t)) =
        leBytes128 (word128OfBytesLE tgt (16 * t)) := by rw [h1, h2, hSl]
    have hW1 := AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE stack9 (baseOff + 16 * t))
    have hW2 := AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE tgt (16 * t))
    rw [← hW1, ← hW2, hEqL]
  let prfBs : Fin 3 → List (BitVec 8) := fun i => shake256List 128 (coins ++ [BitVec.ofNat 8 i.val])
  have hPrf10 : ∀ i : Fin 3, ∀ t < 8,
      fStack10 (139 + 8 * i.val + t) = word128OfBytesLE (prfBs i) (16 * t) := by
    intro i t ht
    dsimp only [fStack10]
    rw [mergeCache16_b146EndCache16_prf fStack9 i t ht]
    fin_cases i
    · change word128OfBytesLE stack9 (16 * (1035 + t)) = word128OfBytesLE prf0 (16 * t)
      rw [show 16 * (1035 + t) = 16560 + 16 * t by omega]
      exact hWord128Slice 16560 t prf0 ht (by omega) hS9_prf0
    · change word128OfBytesLE stack9 (16 * (982 + t)) = word128OfBytesLE prf1 (16 * t)
      rw [show 16 * (982 + t) = 15712 + 16 * t by omega]
      exact hWord128Slice 15712 t prf1 ht (by omega) hS9_prf1
    · change word128OfBytesLE stack9 (16 * (876 + t)) = word128OfBytesLE prf2 (16 * t)
      rw [show 16 * (876 + t) = 14016 + 16 * t by omega]
      exact hWord128Slice 14016 t prf2 ht (by omega) hS9_prf2
  have hCst10 : ∀ k, 117 ≤ k → k < 139 → fStack10 k = cbd2CstWork fStack10 k :=
    mergeCache16_b146EndCache16_cst fStack9
  -- Split out zetaAtom from Encaps1Phase3RoCtx for b147_loop_wp
  have hRoSplit : Encaps1Phase3RoCtx envCtx =
      (ptsTo (envCtx.symAddr 30) .discarded zetaAtom.bytes ∗
        interpBufMem arm64V4Arch.logic (mkSetupRoCells envCtx (ab 0))) := by
    rw [← setupRo_to_roCtx envCtx (ab 0)]
    apply AtomSep.Entails.antisymm <;> sep_perm
  have hStepF := b147_loop_wp (envCtx := envCtx) (cfg := cfg) (ab := ab)
    (onExit := onExit) (post := post) (tailPost := tailPost)
    (F := ptsTo (ab 0 + 4816#64) .full mid10 ∗ ptsTo (ab 0 + 14016#64) .full hi10 ∗
      interpBufMem arm64V4Arch.logic (mkSetupRoCells envCtx (ab 0)) ∗ F)
    prfBs work10 spill8_10 rHat0_10 rHat1_10 rHat2_10 fStack10
    hLens10.1 hLens10.2.2.2.2.2.2 hLens10.2.2.1 hLens10.2.2.2.1 hLens10.2.2.2.2.1
    (fun k hk => by
      have hW : (work10.drop (16 * k)).take 16 = (stack10.drop (16 * k)).take 16 := by
        dsimp only [work10]; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
      rw [hW]; exact hS10Ch k (by omega))
    (mergeCache16_b146EndCache16_ro90 fStack9)
    (mergeCache16_b146EndCache16_ro91 fStack9)
    hCst10 hPrf10 ?_
  · rw [hS10Pts, hRoSplit]
    exact (by sep_perm : _ ⊢ _).trans hStepF
  -- 6. Recombine final stack' (16896 B) and prove all postconditions!
  intro workOut spillOut fWorkOut hWOutLen hSOutLen hWOutCh hWPres
  let r0B := poly16VecBytes (encaps1Phase3RHat coins ⟨0, by decide⟩)
  let r1B := poly16VecBytes (encaps1Phase3RHat coins ⟨1, by decide⟩)
  let r2B := poly16VecBytes (encaps1Phase3RHat coins ⟨2, by decide⟩)
  have hR0BL : r0B.length = 512 := Encaps1Defs.poly16VecBytes_length _
  have hR1BL : r1B.length = 512 := Encaps1Defs.poly16VecBytes_length _
  have hR2BL : r2B.length = 512 := Encaps1Defs.poly16VecBytes_length _
  let stack' := workOut ++ mid10 ++ r0B ++ r1B ++ r2B ++ hi10 ++ spillOut
  have hS'Len : stack'.length = 16896 := by
    simp only [stack', List.length_append, hWOutLen, hLens10, hR0BL, hR1BL, hR2BL, hSOutLen]
  have hS'Pts : ptsTo (ab 0) .full stack' =
      (ptsTo (ab 0) .full workOut ∗ ptsTo (ab 0 + 4816#64) .full mid10 ∗
       ptsTo (ab 0 + 12480#64) .full r0B ∗ ptsTo (ab 0 + 12992#64) .full r1B ∗
       ptsTo (ab 0 + 13504#64) .full r2B ∗ ptsTo (ab 0 + 14016#64) .full hi10 ∗
       ptsTo (ab 0 + 16888#64) .full spillOut) := by
    dsimp only [stack']
    repeat rw [ptsTo_append (by simp only [List.length_append, hWOutLen, hLens10, hR0BL, hR1BL, hR2BL, hSOutLen]; omega)]
    simp only [List.length_append, hWOutLen, hLens10, hR0BL, hR1BL, hR2BL]
    apply AtomSep.Entails.antisymm <;> sep_perm
  -- mid10 = (stack9.drop 4816).take 7664 (unchanged by Piece G!)
  have hMid10Eq : mid10 = (stack9.drop 4816).take 7664 := by
    dsimp only [mid10]
    have hCh := bytes_eq_of_chunk16_eq (bs1 := stack10) (bs2 := stack9) 479 301 (by omega) (by omega)
      fun k hk1 hk2 => by
        rw [hS10Ch k (by omega)]
        dsimp only [fStack10, mergeCache16]
        rw [lookupNat_b146EndCache16_outside fStack9 k (Or.inr (Or.inr (by omega)))]
        exact AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)
    exact hCh
  -- Slice helper for stack' chunks in [0..4816)
  have hWorkChEq : ∀ k, k < 301 → (stack'.drop (16 * k)).take 16 = leBytes128 (fWorkOut k) := by
    intro k hk
    have hPre : stack' = workOut ++ (mid10 ++ r0B ++ r1B ++ r2B ++ hi10 ++ spillOut) := by
      simp [stack', List.append_assoc]
    rw [hPre, list_drop_take_append_left (by omega)]
    exact hWOutCh k (by omega)
  -- Postcondition 1: rHat[0..2]
  have hRHatOut : ∀ i : Fin 3,
      (stack'.drop (0x30c0 + 512 * i.val)).take 512 = poly16VecBytes (encaps1Phase3RHat coins i) := by
    intro i
    fin_cases i
    · have hP : (workOut ++ mid10).length = 12480 := by
        simp only [List.length_append, hWOutLen, hLens10]
      have hE : stack' = ((workOut ++ mid10) ++ r0B) ++ (r1B ++ r2B ++ hi10 ++ spillOut) := by
        dsimp only [stack']; simp only [List.append_assoc]
      rw [hE]; exact list_drop_take_mid hP hR0BL
    · have hP : (workOut ++ mid10 ++ r0B).length = 12992 := by
        simp only [List.length_append, hWOutLen, hLens10, hR0BL]
      have hE : stack' = ((workOut ++ mid10 ++ r0B) ++ r1B) ++ (r2B ++ hi10 ++ spillOut) := by
        dsimp only [stack']; simp only [List.append_assoc]
      rw [hE]; exact list_drop_take_mid hP hR1BL
    · have hP : (workOut ++ mid10 ++ r0B ++ r1B).length = 13504 := by
        simp only [List.length_append, hWOutLen, hLens10, hR0BL, hR1BL]
      have hE : stack' = ((workOut ++ mid10 ++ r0B ++ r1B) ++ r2B) ++ (hi10 ++ spillOut) := by
        dsimp only [stack']; simp only [List.append_assoc]
      rw [hE]; exact list_drop_take_mid hP hR2BL
  -- Postcondition 2: stack'[4816..12480) = mid10 = (stack9.drop 4816).take 7664
  have hS'_mid : (stack'.drop 4816).take 7664 = (stack9.drop 4816).take 7664 := by
    have hE : stack' = (workOut ++ mid10) ++ (r0B ++ r1B ++ r2B ++ hi10 ++ spillOut) := by
      dsimp only [stack']; simp only [List.append_assoc]
    rw [hE, list_drop_take_mid hWOutLen hLens10.2.1, hMid10Eq]
  have hSubMid : ∀ (off len : Nat), 4816 ≤ off → off + len ≤ 12480 →
      (stack'.drop off).take len = (stack9.drop off).take len := by
    intro off len h1 h2
    have hSub : ∀ bs : List (BitVec 8),
        (((bs.drop 4816).take 7664).drop (off - 4816)).take len = (bs.drop off).take len := by
      intro bs
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop,
          show 4816 + (off - 4816) = off by omega]
    rw [← hSub stack', ← hSub stack9, hS'_mid]
  have hCt1Out : (stack'.drop 0x2cd0).take 960 = List.replicate 960 0#8 := by
    rw [hSubMid 11472 960 (by omega) (by omega)]; exact hS9_ct1
  have hCoinsOut : (stack'.drop 0x3090).take 32 = coins := by
    rw [hSubMid 12432 32 (by omega) (by omega)]; exact hS9_cSpill
  have hMidPres : (stack'.drop 0x12d0).take 0x1a00 = (stack.drop 0x12d0).take 0x1a00 := by
    rw [hSubMid 4816 6656 (by omega) (by omega)]
    have hSub : ∀ bs : List (BitVec 8),
        (((bs.drop 4432).take 7040).drop 384).take 6656 = (bs.drop 4816).take 6656 := by
      intro bs
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
    rw [← hSub stack9, ← hSub stack, hS9_mid]
  -- Postcondition 3: cbd2CstSlotsBytes at 0x750..0x8b0
  have hCbdOut : (stack'.drop 0x750).take 352 = cbd2CstSlotsBytes := by
    have hEq := bytes_eq_of_chunk16_eq (bs1 := stack') (bs2 := List.replicate 1872 0#8 ++ cbd2CstSlotsBytes)
      22 117 (by omega) (by simp [cbd2CstSlotsBytes_length]) fun k hk1 hk2 => by
        rw [hWorkChEq k (by omega), hWPres k (Or.inr ⟨hk1, by omega⟩), hCst10 k hk1 hk2]
        have hCstEq : cbd2CstWork fStack10 k = cbd2CstWork (fun _ => 0#128) k := by
          have hJ : k - 117 < 22 := by omega
          have hK : k = 117 + (k - 117) := by omega
          generalize k - 117 = j at hJ hK; subst hK
          match j, hJ with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
          | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
          | 20, _ | 21, _ => rfl
          | _ + 22, h => omega
        rw [hCstEq, ← cbd2CstSlotsBytes_chunk16 k hk1 hk2]
        have hRepL : (List.replicate 1872 (0#8 : BitVec 8)).length = 1872 := List.length_replicate
        rw [list_drop_take_append_ge (xs := List.replicate 1872 0#8) (off := 16 * k) (by omega),
            hRepL, show 16 * k - 1872 = 16 * (k - 117) by omega]
    have hRepL : (List.replicate 1872 (0#8 : BitVec 8)).length = 1872 := List.length_replicate
    have hCbdL : cbd2CstSlotsBytes.length = 352 := cbd2CstSlotsBytes_length
    rw [list_drop_take_append_ge (xs := List.replicate 1872 0#8) (off := 16 * 117) (by omega),
        hRepL, show 16 * 117 - 1872 = 0 by omega, List.drop_zero] at hEq
    rw [List.take_of_length_le (l := cbd2CstSlotsBytes) (by omega)] at hEq
    exact hEq
  -- Postcondition 4: stack'.take 0x5a0 = stack.take 0x5a0
  have hPrefPres : stack'.take 0x5a0 = stack.take 0x5a0 := by
    have hEq := bytes_eq_of_chunk16_eq (bs1 := stack') (bs2 := stack) 90 0 (by omega) (by omega)
      fun k _ hk2 => by
        rw [hWorkChEq k (by omega), hWPres k (Or.inl (by omega))]
        dsimp only [fStack10, mergeCache16]
        rw [lookupNat_b146EndCache16_outside fStack9 k (Or.inl (by omega))]
        rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
        have hS9Sub : (stack9.drop (16 * k)).take 16 = (stack.drop (16 * k)).take 16 := by
          have hSub : ∀ bs : List (BitVec 8),
              ((bs.take 2224).drop (16 * k)).take 16 = (bs.drop (16 * k)).take 16 := by
            intro bs; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
          rw [← hSub stack9, ← hSub stack, hS9_pref0]
        exact hS9Sub
    simpa only [Nat.mul_zero, List.drop_zero] using hEq
  -- Postcondition 5: (stack'.drop 0xa30).take 0x6a0 = (stack.drop 0xa30).take 0x6a0
  have hA30Pres : (stack'.drop 0xa30).take 0x6a0 = (stack.drop 0xa30).take 0x6a0 := by
    exact bytes_eq_of_chunk16_eq (bs1 := stack') (bs2 := stack) 106 163 (by omega) (by omega)
      fun k hk1 hk2 => by
        rw [hWorkChEq k (by omega), hWPres k (Or.inr ⟨by omega, by omega⟩)]
        dsimp only [fStack10, mergeCache16]
        rw [lookupNat_b146EndCache16_outside fStack9 k (Or.inr (Or.inr (by omega)))]
        rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
        have hSub : ∀ bs : List (BitVec 8),
            (((bs.drop 2256).take 2048).drop (16 * k - 2256)).take 16 = (bs.drop (16 * k)).take 16 := by
          intro bs
          rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop,
              show 2256 + (16 * k - 2256) = 16 * k by omega]
        rw [← hSub stack9, ← hSub stack, hS9_p2]
  refine (?_ : _ ⊢ (ptsTo (ab 0) .full stack' ∗ Encaps1Phase3RoCtx envCtx ∗ F)).trans
    (hCont stack' hS'Len hRHatOut
      (fun i => let h := encaps1Phase3RHat_spec hCoinsLen i; ⟨h.2.1, h.2.2⟩)
      hCt1Out hCoinsOut hCbdOut hPrefPres hA30Pres hMidPres)
  rw [hS'Pts, hRoSplit]
  dsimp only [r0B, r1B, r2B, encaps1Phase3RHat, prfBs]
  sep_perm

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1V5NoiseR
