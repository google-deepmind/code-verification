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
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdPure
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import ProofLib.Arm64.Sep.Tactics

/-!
# ProofLib V5 Wave 4B Phase 2 (`b146..b175 -> b176`) for `generate_keypair_compressed`

Verifies:
- **Part A (`b146..b147`)**: Copies `sigma` (`[0x7310..0x7330)`) to `[0x7330..0x7350)` (consumed by
  Phase 3 `eHat` at `b176`), constructs `sigma ‖ 0`, `sigma ‖ 1`, `sigma ‖ 2`, calls
  `2× keccak2<136, 0x1f>` (`sym 8, ccId 2`) to compute `shake256List 128 (sigma ++ [c#8])` for
  `c = 0, 1, 2`, and begins copying the outputs + `.rodata` shuffle constants (`sym 9..30, 33, 34`).
- **Part B (`b148..b175 -> b176`)**: Pure Tier-1 `BufReaches` (zero external calls) completing the
  copy of `3 × 128` B SHAKE256 outputs to `[0x2730..0x28b0)` and the 24 `cbd2CstSlots` shuffle
  constants to `[0x5e0..0x600)` and `[0x770..0x8d0)`, then looping `c = 0, 1, 2` over CBD2
  (`b150..b156`), Forward NTT (`b157..b172`), and Barrett reduction + store (`b173..b175`) to write
  `sHat[0..2]` at `[0x2110..0x2710)` matching `Vec3Represents 1664 sHat ((sampleVecCbd2 3 sigma 0).map polyNtt)`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Crypto.MlKem.GenKpV5NoiseS

public section

open Arm64 (leBytes16 leBytes32 leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp Entails emp ptsTo ptsToUninit)
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open CryptoGames.MLKEM (
  Poly Poly16 sampleVecCbd2 samplePolyCbd2 polyNtt zeroPoly
)
open CryptoGames.SHA3 (shake256List)
open GeneratedLean.VDec.MlKemV5GenKpDecomp (mlkemV5GenKp_l1)
open LibsignalBinary.Generated.Crypto (
  cst16_offc20Atom cst16_offc30Atom cst16_offc40Atom cst16_offc50Atom
  cst16_offc60Atom cst16_offc70Atom cst16_offc80Atom cst16_offc90Atom
  cst16_offca0Atom cst16_offcb0Atom cst16_offcc0Atom cst16_offcd0Atom
  cst16_offce0Atom cst16_offcf0Atom cst16_offd00Atom cst16_offd10Atom
  cst16_offd20Atom cst16_offd30Atom cst16_offd40Atom cst16_offd50Atom
  cst16_offd60Atom cst16_offd70Atom cst16_offd80Atom cst16_offd90Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (
  evalMlKemRaw evalMlKemRaw_sound SymVal SymBuf SymBufsMatch symBases symBases_agree
  lookupNat symEnvGet extractVals addPtrInt addPtrU64 symBufLoad symBufStore stepMlKemPure
  stepMlKemOp stepMlKemOps stepMlKemOpsFast keptAllocaPlan
  bufReaches_br_of_stepMlKemOpsFast bufReaches_condBr_of_stepMlKemOpsFast
  bufFuncMReaches_of_stepMlKemOpsFast bufReaches_keptAllocaPlan
  evalPromotedOps_append_bind arm64WpFuncM_of_stepMlKemOpsFast
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  zetaAtom poly16VecBytes poly16VecBytes_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTrackSpecs (Vec3Represents)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (keccakSlicePairBytes)

/-! ## 1. External Callee V4 Contracts (`keccak2_136_1f`), Rodata Context, & Invariants -/

/-- V5 `V4CallSpec` for two-buffer `keccak2<136, 0x1f>` (`SHAKE-256`, `outLen ∈ {32, 128}`)
    overwriting two initialized `outLen`-byte output buffers. -/
@[expose] def keccak2_136_1fFullV4Spec (ccId : ProofLib.V4.CallConvId) (outLen : Nat)
    (dqDesc dq0 dq1 : Dfrac) (p0 p1 : BitVec 64)
    (msg0 msg1 old0 old1 : List (BitVec 8)) : V4CallSpec SepProp where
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

/-- V5 `V4CallSpec` for single-buffer (`p0 = p1`) `keccak2<136, 0x1f>` (`SHAKE-256`)
    overwriting two initialized `outLen`-byte output buffers. -/
@[expose] def keccak2_136_1fSingleFullV4Spec (ccId : ProofLib.V4.CallConvId) (outLen : Nat)
    (dqDesc dq : Dfrac) (p : BitVec 64)
    (msg old0 old1 : List (BitVec 8)) : V4CallSpec SepProp where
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

/-- Abstract external-callee contract bundle required by `b146..b147` (`sym 8, ccId 2`). -/
structure GenKpNoiseSCallsOk (envCtx : Arm64EnvCtx) : Prop where
  keccak1f_ok : ∀ (outLen : Nat) (p0 p1 : BitVec 64) (msg0 msg1 old0 old1 : List (BitVec 8)),
    envCtx.calls 8 2 (keccak2_136_1fFullV4Spec 2 outLen .full .full .full p0 p1 msg0 msg1 old0 old1)
  keccak1fSingle_ok : ∀ (outLen : Nat) (p : BitVec 64) (msg old0 old1 : List (BitVec 8)),
    envCtx.calls 8 2 (keccak2_136_1fSingleFullV4Spec 2 outLen .full .full p msg old0 old1)

/-- The 24 `.rodata` 16-byte shuffle constants read in `b147..b149` (`sym 9..30, 33, 34`),
    matching `FromSeedCbdRoCtxA` and `FromSeedCbdRoCtxB`. -/
@[expose] def genKpNoiseSRodataSep (envCtx : Arm64EnvCtx) : SepProp :=
  ptsTo (envCtx.symAddr 9) .discarded cst16_offc60Atom.bytes ∗
  ptsTo (envCtx.symAddr 10) .discarded cst16_offca0Atom.bytes ∗
  ptsTo (envCtx.symAddr 11) .discarded cst16_offcb0Atom.bytes ∗
  ptsTo (envCtx.symAddr 12) .discarded cst16_offcc0Atom.bytes ∗
  ptsTo (envCtx.symAddr 13) .discarded cst16_offcd0Atom.bytes ∗
  ptsTo (envCtx.symAddr 14) .discarded cst16_offce0Atom.bytes ∗
  ptsTo (envCtx.symAddr 15) .discarded cst16_offcf0Atom.bytes ∗
  ptsTo (envCtx.symAddr 16) .discarded cst16_offd00Atom.bytes ∗
  ptsTo (envCtx.symAddr 17) .discarded cst16_offd10Atom.bytes ∗
  ptsTo (envCtx.symAddr 18) .discarded cst16_offd20Atom.bytes ∗
  ptsTo (envCtx.symAddr 19) .discarded cst16_offc20Atom.bytes ∗
  ptsTo (envCtx.symAddr 20) .discarded cst16_offc30Atom.bytes ∗
  ptsTo (envCtx.symAddr 21) .discarded cst16_offd30Atom.bytes ∗
  ptsTo (envCtx.symAddr 22) .discarded cst16_offd40Atom.bytes ∗
  ptsTo (envCtx.symAddr 23) .discarded cst16_offc40Atom.bytes ∗
  ptsTo (envCtx.symAddr 24) .discarded cst16_offd50Atom.bytes ∗
  ptsTo (envCtx.symAddr 25) .discarded cst16_offc50Atom.bytes ∗
  ptsTo (envCtx.symAddr 26) .discarded cst16_offd60Atom.bytes ∗
  ptsTo (envCtx.symAddr 27) .discarded cst16_offc70Atom.bytes ∗
  ptsTo (envCtx.symAddr 28) .discarded cst16_offc80Atom.bytes ∗
  ptsTo (envCtx.symAddr 29) .discarded cst16_offc90Atom.bytes ∗
  ptsTo (envCtx.symAddr 30) .discarded cst16_offd70Atom.bytes ∗
  ptsTo (envCtx.symAddr 33) .discarded cst16_offd80Atom.bytes ∗
  ptsTo (envCtx.symAddr 34) .discarded cst16_offd90Atom.bytes

/-- All 24 CBD2/NTT shuffle constants spilled to `[0x5e0..0x600)` and `[0x770..0x8d0)` by `b147..b149`,
    persisted across `b150..b175` and reused by Phase 3 (`eHat`, `b176..b204`). -/
@[expose] def cbd2CstTable : List (Nat × BitVec 128) := [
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

/-- Stack-slice predicate asserting all 24 `cbd2CstTable` entries are stored in `s`. -/
@[expose] def cbd2CstSlotsInStack (s : List (BitVec 8)) : Prop :=
  ∀ p ∈ cbd2CstTable, (s.drop p.1).take 16 = leBytes128 p.2

/-- Byte offsets within `alloca 0` (`29968` B) potentially written by `b146..b175`.
    Every byte outside `noiseSWritten` (including `[0..32)` `rho`, `[40..64)` `seedPtr`/`outPtr`/`&A`,
    `[168..176)` `&sHat`, `[0x0ed0..0x20d0)` `A`, and `[0x7310..0x7330)` `sigma`) is preserved
    byte-for-byte from `b146` to `b176`. -/
@[expose] def noiseSWritten (idx : Nat) : Prop :=
  (0x05e0 ≤ idx ∧ idx < 0x08d0) ∨
  (0x2110 ≤ idx ∧ idx < 0x2710) ∨
  (0x2730 ≤ idx ∧ idx < 0x28b0) ∨
  (0x4410 ≤ idx ∧ idx < 0x4610) ∨
  (0x6cf0 ≤ idx ∧ idx < 0x6d70) ∨
  (0x7190 ≤ idx ∧ idx < 0x7210) ∨
  (0x7330 ≤ idx ∧ idx < 0x7350) ∨
  (0x73e0 ≤ idx ∧ idx < 0x7443) ∨
  (0x7460 ≤ idx ∧ idx < 0x74e0) ∨
  (29960 ≤ idx ∧ idx < 29968)

/-- O(1) `checkMem2Reg` certificate for `keptAllocaPlan 29968` on `mlkemV5GenKp_l1`. -/
theorem checkMem2Reg_genKp_noiseS :
    checkMem2Reg mlkemV5GenKp_l1 (keptAllocaPlan 29968) = true := by
  have hAllocas : mlkemV5GenKp_l1.allocas = [{ size := 29968, align := 16 }] := rfl
  simp only [checkMem2Reg, checkPlanValid, checkPlanLayout, checkEntryAbs, keptAllocaPlan,
    hAllocas, List.isEmpty_nil, ↓reduceIte, Bool.and_true, List.all_nil, List.zipIdx_nil]
  decide

/-! ## 2. Pure Byte-Slice, `updateBytes`, Patch-Chain, & `BufMem` Helpers -/

private theorem sep_pure_intro_l {φ : Prop} {P : SepProp} (h : φ) : P ⊢ ⌜φ⌝ ∗ P := by
  conv_lhs => rw [← AtomSep.emp_sepConj P]
  exact AtomSep.sepConj_mono_left P (AtomSep.pure_intro h)

private theorem sep_pure_elim_l {φ : Prop} {P Q : SepProp} (h : φ → P ⊢ Q) : (⌜φ⌝ ∗ P) ⊢ Q :=
  Entails.trans (AtomSep.sepConj_mono_left P (AtomSep.pure_elim fun hφ =>
    AtomSep.sepImp_intro (by rw [AtomSep.emp_sepConj]; exact h hφ))) (AtomSep.sepImp_mp P Q)

private theorem sep_pure_elim_r {φ : Prop} {P Q : SepProp} (h : φ → P ⊢ Q) : (P ∗ ⌜φ⌝) ⊢ Q :=
  Entails.trans (by rw [AtomSep.sepConj_comm]; exact Entails.refl _) (sep_pure_elim_l h)

private theorem updateBytes_length (bs patch : List (BitVec 8)) (off : Nat)
    (h : off + patch.length ≤ bs.length) : (updateBytes bs off patch).length = bs.length := by
  simp [updateBytes]; omega

private theorem updateBytes_getElem?_inside {bs patch : List (BitVec 8)} {off i : Nat}
    (h : off + patch.length ≤ bs.length) (hLo : off ≤ i) (hHi : i < off + patch.length) :
    (updateBytes bs off patch)[i]? = patch[i - off]? := by
  simp only [updateBytes, List.getElem?_append, List.length_append, List.length_take]
  have h1 : i < min off bs.length + patch.length := by omega
  have h2 : ¬ i < min off bs.length := by omega
  simp only [h1, h2, ↓reduceIte]
  congr 1; omega

private theorem updateBytes_getElem?_outside {bs patch : List (BitVec 8)} {off i : Nat}
    (h : off + patch.length ≤ bs.length) (hOut : i < off ∨ off + patch.length ≤ i) :
    (updateBytes bs off patch)[i]? = bs[i]? := by
  simp only [updateBytes, List.getElem?_append, List.length_append, List.length_take]
  rcases hOut with hLt | hGe
  · have h1 : i < min off bs.length + patch.length := by omega
    have h2 : i < min off bs.length := by omega
    simp only [h1, h2, ↓reduceIte, List.getElem?_take_of_lt hLt]
  · have h1 : ¬ i < min off bs.length + patch.length := by omega
    simp only [h1, ↓reduceIte, List.getElem?_drop]
    congr 1; omega

private theorem updateBytes_drop_take_self {bs patch : List (BitVec 8)} {off : Nat}
    (h : off + patch.length ≤ bs.length) :
    ((updateBytes bs off patch).drop off).take patch.length = patch := by
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_take, List.getElem?_drop]
  by_cases hk : k < patch.length
  · simp only [hk, ↓reduceIte]
    rw [updateBytes_getElem?_inside (i := off + k) h (by omega) (by omega)]
    congr 1; omega
  · simp only [hk, ↓reduceIte]
    exact (List.getElem?_eq_none (by omega)).symm

private theorem updateBytes_drop_take_disjoint {bs patch : List (BitVec 8)} {off a len : Nat}
    (h : off + patch.length ≤ bs.length) (hDisj : a + len ≤ off ∨ off + patch.length ≤ a) :
    ((updateBytes bs off patch).drop a).take len = (bs.drop a).take len := by
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_take, List.getElem?_take]
  by_cases hk : k < len
  · simp only [hk, ↓reduceIte, List.getElem?_drop]
    exact updateBytes_getElem?_outside h (by omega)
  · simp only [hk, ↓reduceIte]

private theorem drop_take_append {bs : List (BitVec 8)} {a n m : Nat} :
    (bs.drop a).take (n + m) = (bs.drop a).take n ++ (bs.drop (a + n)).take m := by
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_take, List.getElem?_append, List.length_take, List.length_drop]
  by_cases hkn : k < n
  · by_cases hlt : a + k < bs.length
    · have h1 : k < min n (bs.length - a) := by omega
      simp only [show k < n + m by omega, h1, hkn, ↓reduceIte, List.getElem?_take, List.getElem?_drop]
    · have h1 : ¬ k < min n (bs.length - a) := by omega
      simp only [show k < n + m by omega, h1, ↓reduceIte, List.getElem?_drop, List.getElem?_take]
      rw [List.getElem?_eq_none (by omega)]
      split
      · exact (List.getElem?_eq_none (by omega)).symm
      · rfl
  · have h1 : ¬ k < min n (bs.length - a) := by omega
    simp only [h1, ↓reduceIte, List.getElem?_take, List.getElem?_drop]
    by_cases hkm : k < n + m
    · simp only [hkm, ↓reduceIte]
      by_cases hlen : n ≤ bs.length - a
      · have hmin : min n (bs.length - a) = n := Nat.min_eq_left hlen
        simp only [hmin, show k - n < m by omega, ↓reduceIte]; congr 1; omega
      · have hmin : min n (bs.length - a) = bs.length - a := Nat.min_eq_right (by omega)
        rw [hmin, List.getElem?_eq_none (by omega)]
        split
        · exact (List.getElem?_eq_none (by omega)).symm
        · rfl
    · simp only [hkm, ↓reduceIte]
      split
      · exact (List.getElem?_eq_none (by omega)).symm
      · rfl

private theorem drop_take_subslice {bs : List (BitVec 8)} {a len sub n : Nat}
    {target : List (BitVec 8)} (h : (bs.drop a).take len = target) (hSub : sub + n ≤ len) :
    (bs.drop (a + sub)).take n = (target.drop sub).take n := by
  rw [← h, List.drop_take, List.take_take, List.drop_drop, show min n (len - sub) = n by omega]

private theorem val_encodeLE_w128 (v : BitVec 128) :
    Val.encodeLE .w128 (.v128 v) = leBytes128 v := rfl

private theorem val_encodeLE_w64 (v : BitVec 64) :
    Val.encodeLE .w64 (.int .w64 v) = leBytes64 v := rfl

private theorem val_encodeLE_w8 (v : BitVec 8) :
    Val.encodeLE .w8 (.int .w8 v) = [v] := rfl

private theorem leBytes128_eq_drop_take_word128 {bs : List (BitVec 8)} {off : Nat}
    (h : off + 16 ≤ bs.length) :
    leBytes128 (AsmCore.word128OfBytesLE bs off) = (bs.drop off).take 16 :=
  AtomSep.Pure.leBytes128_word128OfBytesLE h

/-- Split `ptsTo base .full bs` around an arbitrary interior range `[off, off + len)` into
    `ptsTo (base + off) .full ((bs.drop off).take len)` and the two flanking slices. -/
private theorem ptsTo_focus_range {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off len : Nat} (hB : bs.length ≤ 2 ^ 64) (hR : off + len ≤ bs.length) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take off) ∗
       ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) ∗
       ptsTo (base + BitVec.ofNat 64 (off + len)) dq (bs.drop (off + len))) := by
  have hEq : bs = bs.take off ++ ((bs.drop off).take len ++ bs.drop (off + len)) := by
    have h1 : bs = bs.take off ++ bs.drop off := (List.take_append_drop off bs).symm
    have h2 : bs.drop off = (bs.drop off).take len ++ (bs.drop off).drop len :=
      (List.take_append_drop len (bs.drop off)).symm
    rw [List.drop_drop] at h2
    rw [h2] at h1; exact h1
  have hL1 : (bs.take off).length = off := by rw [List.length_take]; omega
  have hL2 : ((bs.drop off).take len).length = len := by rw [List.length_take, List.length_drop]; omega
  have hL3 : (bs.drop (off + len)).length = bs.length - (off + len) := List.length_drop
  conv_lhs => rw [hEq]
  rw [AtomSep.ptsTo_append (by rw [hL1, List.length_append, hL2, hL3]; omega)]
  rw [hL1, AtomSep.ptsTo_append (by rw [hL2, hL3]; omega), hL2, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Reassemble `ptsTo base .full (updateBytes bs off patch)` from the split pieces after overwriting
    `[off, off + patch.length)` with `patch`. -/
private theorem ptsTo_unfocus_range {base : BitVec 64} {bs patch : List (BitVec 8)} {off : Nat}
    (hB : bs.length ≤ 2 ^ 64) (hR : off + patch.length ≤ bs.length) :
    (ptsTo base .full (bs.take off) ∗
     ptsTo (base + BitVec.ofNat 64 off) .full patch ∗
     ptsTo (base + BitVec.ofNat 64 (off + patch.length)) .full (bs.drop (off + patch.length))) =
      ptsTo base .full (updateBytes bs off patch) := by
  have hL1 : (bs.take off).length = off := by rw [List.length_take]; omega
  have hL2 : (bs.drop (off + patch.length)).length = bs.length - (off + patch.length) := List.length_drop
  simp only [updateBytes]
  rw [List.append_assoc, AtomSep.ptsTo_append (by rw [hL1, List.length_append, hL2]; omega), hL1]
  rw [AtomSep.ptsTo_append (by rw [hL2]; omega), BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Apply a list of `(off, patch)` writes sequentially via `updateBytes`. -/
private def applyPatches (bs : List (BitVec 8)) : List (Nat × List (BitVec 8)) → List (BitVec 8)
  | [] => bs
  | (off, patch) :: rest => applyPatches (updateBytes bs off patch) rest

private def patchesInBounds (len : Nat) : List (Nat × List (BitVec 8)) → Bool
  | [] => true
  | (off, patch) :: rest => Nat.ble (off + patch.length) len && patchesInBounds len rest

private theorem applyPatches_length (bs : List (BitVec 8)) (ps : List (Nat × List (BitVec 8)))
    (hIn : patchesInBounds bs.length ps = true) : (applyPatches bs ps).length = bs.length := by
  induction ps generalizing bs with
  | nil => rfl
  | cons p rest ih =>
      simp only [patchesInBounds, Bool.and_eq_true, Nat.ble_eq] at hIn
      simp only [applyPatches]
      have hL : (updateBytes bs p.1 p.2).length = bs.length := updateBytes_length bs p.2 p.1 hIn.1
      rw [ih _ (by rw [hL]; exact hIn.2), hL]

private theorem applyPatches_getElem?_outside (bs : List (BitVec 8)) (ps : List (Nat × List (BitVec 8)))
    (i : Nat) (hIn : patchesInBounds bs.length ps = true)
    (hOut : ∀ p ∈ ps, i < p.1 ∨ p.1 + p.2.length ≤ i) :
    (applyPatches bs ps)[i]? = bs[i]? := by
  induction ps generalizing bs with
  | nil => rfl
  | cons p rest ih =>
      simp only [patchesInBounds, Bool.and_eq_true, Nat.ble_eq] at hIn
      simp only [applyPatches]
      have hL : (updateBytes bs p.1 p.2).length = bs.length := updateBytes_length bs p.2 p.1 hIn.1
      rw [ih _ (by rw [hL]; exact hIn.2) (fun q hq => hOut q (List.mem_cons_of_mem p hq))]
      exact updateBytes_getElem?_outside hIn.1 (hOut p (List.mem_cons_self ..))

private theorem applyPatches_append (bs : List (BitVec 8)) (ps1 ps2 : List (Nat × List (BitVec 8))) :
    applyPatches bs (ps1 ++ ps2) = applyPatches (applyPatches bs ps1) ps2 := by
  induction ps1 generalizing bs with
  | nil => rfl
  | cons p rest ih => exact ih (updateBytes bs p.1 p.2)

private def patchesDisjointFrom (a len : Nat) : List (Nat × List (BitVec 8)) → Bool
  | [] => true
  | (off, patch) :: rest =>
      (Nat.ble (a + len) off || Nat.ble (off + patch.length) a) && patchesDisjointFrom a len rest

private theorem applyPatches_drop_take_disjoint (bs : List (BitVec 8))
    (ps : List (Nat × List (BitVec 8))) (a len : Nat)
    (hIn : patchesInBounds bs.length ps = true) (hDisj : patchesDisjointFrom a len ps = true) :
    ((applyPatches bs ps).drop a).take len = (bs.drop a).take len := by
  induction ps generalizing bs with
  | nil => rfl
  | cons p rest ih =>
      simp only [patchesInBounds, patchesDisjointFrom, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hIn hDisj
      simp only [applyPatches]
      have hL : (updateBytes bs p.1 p.2).length = bs.length := updateBytes_length bs p.2 p.1 hIn.1
      rw [ih _ (by rw [hL]; exact hIn.2) hDisj.2]
      exact updateBytes_drop_take_disjoint hIn.1 hDisj.1

private theorem applyPatches_drop_take_at (bs : List (BitVec 8))
    (pre post : List (Nat × List (BitVec 8))) (off : Nat) (patch : List (BitVec 8))
    (hPre : patchesInBounds bs.length pre = true)
    (hOff : off + patch.length ≤ bs.length)
    (hPost : patchesInBounds bs.length post = true)
    (hDisj : patchesDisjointFrom off patch.length post = true) :
    ((applyPatches bs (pre ++ (off, patch) :: post)).drop off).take patch.length = patch := by
  rw [applyPatches_append]
  have hL1 : (applyPatches bs pre).length = bs.length := applyPatches_length bs pre hPre
  simp only [applyPatches]
  have hL2 : (updateBytes (applyPatches bs pre) off patch).length = bs.length := by
    rw [updateBytes_length _ _ _ (by rw [hL1]; exact hOff), hL1]
  rw [applyPatches_drop_take_disjoint _ post off patch.length (by rw [hL2]; exact hPost) hDisj]
  exact updateBytes_drop_take_self (by rw [hL1]; exact hOff)

private theorem ptsTo_split_at {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {k : Nat}
    (hB : bs.length ≤ 2 ^ 64) (hk : k ≤ bs.length) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take k) ∗ ptsTo (base + BitVec.ofNat 64 k) dq (bs.drop k)) := by
  have hEq : bs = bs.take k ++ bs.drop k := (List.take_append_drop k bs).symm
  have hLk : (bs.take k).length = k := by rw [List.length_take]; omega
  conv_lhs => rw [hEq]
  rw [AtomSep.ptsTo_append (by rw [List.length_take, List.length_drop]; omega), hLk]

/-- Lightweight byte-patch symbolic stepper for straight-line non-SIMD prefixes with unaligned
    `.w128`/`.w8`/`.w64` stores (used for `b146` ops `0..132` and `b147` ops `0..9`). -/
private def stepPatchOps (allocaMap : AllocaId → Option SymVal) (bases : Nat → BitVec 64)
    (len : Nat) (rd16 : Nat → Option (BitVec 128)) (rdStart rdLen : Nat) :
    List Op → List SymVal → Option (List SymVal × List (Nat × List (BitVec 8)))
  | [], senv => some (senv, [])
  | op :: rest, senv =>
      match op with
      | .pure p argVars =>
          (stepMlKemPure (fun _ => none) allocaMap p (argVars.map (symEnvGet senv))).bind fun sv =>
            stepPatchOps allocaMap bases len rd16 rdStart rdLen rest (sv :: senv)
      | .load .w128 addrVar =>
          match symEnvGet senv addrVar with
          | .ptr 0 off =>
              if Nat.ble (off + 16) len then
                (rd16 off).bind fun v =>
                  stepPatchOps allocaMap bases len rd16 rdStart rdLen rest (.val (.v128 v) :: senv)
              else none
          | _ => none
      | .store w addrVar valVar =>
          match symEnvGet senv addrVar with
          | .ptr 0 off =>
              if Nat.ble (off + w.bytes) len &&
                 (Nat.ble (off + w.bytes) rdStart || Nat.ble (rdStart + rdLen) off) then
                let patch := Val.encodeLE w ((symEnvGet senv valVar).eval bases)
                (stepPatchOps allocaMap bases len rd16 rdStart rdLen rest senv).map fun (e', ps) =>
                  (e', (off, patch) :: ps)
              else none
          | _ => none
      | _ => none

private theorem stepPatchOps_sound {α : Type} {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64} {allocaMap : AllocaId → Option SymVal}
    {bases : Nat → BitVec 64} {base : BitVec 64} {len rdStart rdLen : Nat}
    {rd16 : Nat → Option (BitVec 128)} {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List SymVal} {ps : List (Nat × List (BitVec 8))}
    {bs : List (BitVec 8)} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    {Q : α → BufMem → Prop}
    (hBase0 : bases 0 = base)
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hLen : bs.length = len) (hBnd : len ≤ 2 ^ 64)
    (hRd : ∀ off v, rd16 off = some v →
      rdStart ≤ off ∧ off + 16 ≤ rdStart + rdLen ∧
      (bs.drop off).take 16 = leBytes128 v)
    (hStep : stepPatchOps allocaMap bases len rd16 rdStart rdLen ops senv = some (senv', ps))
    (hCont : BufFuncMReaches [.init base .full (applyPatches bs ps)]
      (evalPromotedOps symAddr ab tls rest (senv'.map (SymVal.eval bases)) regs k) Q arm64BufRawSem) :
    BufFuncMReaches [.init base .full bs]
      (evalPromotedOps symAddr ab tls (ops.map .orig ++ rest) (senv.map (SymVal.eval bases)) regs k) Q arm64BufRawSem := by
  induction ops generalizing senv senv' ps bs with
  | nil =>
      cases hStep; exact hCont
  | cons op tl ih =>
      cases op with
      | pure p argVars =>
          simp only [List.map_cons, List.cons_append, evalPromotedOps]
          dsimp only [stepPatchOps] at hStep
          cases hP : stepMlKemPure (fun _ => none) allocaMap p (argVars.map (symEnvGet senv)) with
          | none => simp [hP] at hStep
          | some sv =>
              simp only [hP, Option.bind_some] at hStep
              have hEv : evalCorePureOp symAddr ab tls p (envGetList (senv.map (SymVal.eval bases)) argVars) = sv.eval bases := by
                have hOp : stepMlKemOps (fun _ => none) allocaMap [.pure p argVars] senv [] = some (sv :: senv, []) := by
                  simp [stepMlKemOps, stepMlKemOp, hP]
                have hR := MlKemV5BufSim.bufFuncMReaches_of_stepMlKemOps (ops := [.pure p argVars]) (rest := [])
                  (symAddr := symAddr) (ab := ab) (tls := tls) (bases := bases) (regs := regs)
                  (k := fun e _ => .ret e) (Q := fun e _ => e = (sv :: senv).map (SymVal.eval bases))
                  (fun _ _ h => by simp at h) (fun _ _ h => by cases h) hAlloca hOp MlKemV5BufSim.symBufsMatch_nil
                  (fun _ _ => BufFuncMReachesAux.ret rfl)
                change BufFuncMReaches [] (.ret (evalCorePureOp symAddr ab tls p (envGetList (senv.map (SymVal.eval bases)) argVars) :: senv.map (SymVal.eval bases))) _ _ at hR
                cases hR with
                | ret hEq => exact (List.cons.inj hEq).1
              rw [hEv]
              exact ih hLen hRd hStep hCont
      | load w addrVar =>
          simp only [List.map_cons, List.cons_append, evalPromotedOps]
          cases w with
          | w128 =>
              dsimp only [stepPatchOps] at hStep
              cases hA : symEnvGet senv addrVar with
              | ptr bi off =>
                  cases bi with
                  | zero =>
                      simp only [hA] at hStep
                      split at hStep
                      · rename_i hBle
                        cases hRdV : rd16 off with
                        | none => simp [hRdV] at hStep
                        | some v =>
                            simp only [hRdV, Option.bind_some] at hStep
                            have hOffLe : off + 16 ≤ bs.length := by rw [hLen]; exact Nat.ble_eq.mp hBle
                            have hAddr : (envGet (senv.map (SymVal.eval bases)) addrVar).as64 = base + BitVec.ofNat 64 off := by
                              rw [MlKemV5BufSim.envGet_map_symVal, hA, ← hBase0]
                              cases off with | zero => simp [SymVal.eval] | succ _ => rfl
                            have hRead : (BufCell.init base .full bs).read (envGet (senv.map (SymVal.eval bases)) addrVar).as64 .w128 =
                                some (.v128 v) := by
                              rw [hAddr, BufCell.read_init_at base .full bs off .w128 (by omega) (by simpa [MemW.bytes] using hOffLe)]
                              have ⟨_, _, hSlice⟩ := hRd off v hRdV
                              rw [hSlice, ProofLib.Core.V5.val_decodeLE_leBytes128]
                            exact BufFuncMReachesAux.load_at (idx := 0) rfl hRead (ih hLen hRd hStep hCont)
                      · cases hStep
                  | succ _ => simp [hA] at hStep
              | _ => simp [hA] at hStep
          | _ => simp [stepPatchOps] at hStep
      | store w addrVar valVar =>
          simp only [List.map_cons, List.cons_append, evalPromotedOps]
          dsimp only [stepPatchOps] at hStep
          cases hA : symEnvGet senv addrVar with
          | ptr bi off =>
              cases bi with
              | zero =>
                  simp only [hA] at hStep
                  split at hStep
                  · rename_i hCond
                    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hCond
                    rcases hCond with ⟨hOffLe, hDisj⟩
                    cases hRest : stepPatchOps allocaMap bases len rd16 rdStart rdLen tl senv with
                    | none => simp [hRest] at hStep
                    | some pair =>
                        simp only [hRest, Option.map_some, Option.some.injEq] at hStep
                        rcases hStep with ⟨rfl, rfl⟩
                        have hOffBs : off + w.bytes ≤ bs.length := by rw [hLen]; exact hOffLe
                        have hAddr : (envGet (senv.map (SymVal.eval bases)) addrVar).as64 = base + BitVec.ofNat 64 off := by
                          rw [MlKemV5BufSim.envGet_map_symVal, hA, ← hBase0]
                          cases off with | zero => simp [SymVal.eval] | succ _ => rfl
                        have hVal : envGet (senv.map (SymVal.eval bases)) valVar = (symEnvGet senv valVar).eval bases :=
                          MlKemV5BufSim.envGet_map_symVal bases senv valVar
                        have hWrite : (BufCell.init base .full bs).write
                            (envGet (senv.map (SymVal.eval bases)) addrVar).as64 w
                            (envGet (senv.map (SymVal.eval bases)) valVar) =
                            some [.init base .full (updateBytes bs off (Val.encodeLE w ((symEnvGet senv valVar).eval bases)))] := by
                          rw [hAddr, hVal]
                          exact BufCell.write_init_at base bs off w _ (by omega) hOffBs
                        have hPatchLen : (Val.encodeLE w ((symEnvGet senv valVar).eval bases)).length = w.bytes :=
                          Val.encodeLE_length w _
                        have hLen' : (updateBytes bs off (Val.encodeLE w ((symEnvGet senv valVar).eval bases))).length = len := by
                          rw [updateBytes_length bs _ off (by rw [hPatchLen]; exact hOffBs), hLen]
                        have hRd' : ∀ off' v', rd16 off' = some v' →
                            rdStart ≤ off' ∧ off' + 16 ≤ rdStart + rdLen ∧
                            ((updateBytes bs off (Val.encodeLE w ((symEnvGet senv valVar).eval bases))).drop off').take 16 = leBytes128 v' := by
                          intro off' v' hV
                          have ⟨h1, h2, h3⟩ := hRd off' v' hV
                          refine ⟨h1, h2, ?_⟩
                          rw [updateBytes_drop_take_disjoint (by rw [hPatchLen]; exact hOffBs)
                            (by rw [hPatchLen]; omega)]
                          exact h3
                        exact BufFuncMReachesAux.store_at (idx := 0) rfl hWrite
                          (ih hLen' hRd' hRest hCont)
                  · cases hStep
              | succ _ => simp [hA] at hStep
          | _ => simp [hA] at hStep
      | _ => simp [stepPatchOps] at hStep

private theorem arm64WpFuncM_of_stepPatchOps {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {Q : α → SepProp} {Qtail : List Val → SepProp}
    {allocaMap : AllocaId → Option SymVal} {bases : Nat → BitVec 64} {base : BitVec 64}
    {len rdStart rdLen : Nat} {rd16 : Nat → Option (BitVec 128)}
    {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List SymVal} {ps : List (Nat × List (BitVec 8))}
    {bs : List (BitVec 8)} {F : SepProp} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    (hBase0 : bases 0 = base)
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hLen : bs.length = len) (hBnd : len ≤ 2 ^ 64)
    (hRd : ∀ off v, rd16 off = some v →
      rdStart ≤ off ∧ off + 16 ≤ rdStart + rdLen ∧
      (bs.drop off).take 16 = leBytes128 v)
    (hStep : stepPatchOps allocaMap bases len rd16 rdStart rdLen ops senv = some (senv', ps))
    (hCont : (ptsTo base .full (applyPatches bs ps) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (senv'.map (SymVal.eval bases)) regs k)) :
    (ptsTo base .full bs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest) (senv.map (SymVal.eval bases)) regs k) := by
  rw [evalPromotedOps_append_bind]; dsimp only [arm64WpFuncM]
  rw [wpFuncM_bind arm64V4Arch envCtx cfg (fun o _ => onExit o)]
  have hReach : BufFuncMReaches [.init base .full bs]
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ []) (senv.map (SymVal.eval bases)) regs (fun e r => .ret (e, r)))
      (fun p m' => p = (senv'.map (SymVal.eval bases), regs) ∧ m' = [.init base .full (applyPatches bs ps)]) arm64BufRawSem :=
    stepPatchOps_sound hBase0 hAlloca hLen hBnd hRd hStep (BufFuncMReachesAux.ret ⟨rfl, rfl⟩)
  rw [List.append_nil] at hReach
  have hPre : (ptsTo base .full bs ∗ F) ⊢ (interpBufMem arm64V4Arch.logic [.init base .full bs] ∗ F) := by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, AtomSep.sepConj_emp]; exact Entails.refl _
  refine Entails.trans hPre (wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o) hReach ?_)
  intro _ m' ⟨hp, hm'⟩; subst hp; subst hm'
  simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, AtomSep.sepConj_emp]
  exact hCont

private theorem extractCallOutSlots_go_nil (env : List AbsPtr) (acc : List (Nat × PromotedField))
    (args : List VarId) : extractCallOutSlots.go [] env acc args = acc := by
  induction args generalizing acc with
  | nil => rfl
  | cons a tl ih =>
      simp only [extractCallOutSlots.go]
      cases absEnvGet env a with
      | alloca s off =>
          simp only [findPromotedFieldAt]
          exact ih acc
      | _ => exact ih acc

private theorem extractCallOutSlots_nil (env : List AbsPtr) (args : List VarId) :
    extractCallOutSlots [] env args = [] :=
  extractCallOutSlots_go_nil env [] args

private theorem promoteOps_nil_eq_map_orig (ops : List Op) (env : List AbsPtr) :
    promoteOps [] [] env ops = ops.map PromotedOp.orig := by
  induction ops generalizing env with
  | nil => rfl
  | cons op tl ih =>
      cases op <;>
        simp only [promoteOps, findPromotedField, lookupRetArity, extractCallOutSlots_nil,
          List.isEmpty_nil, ↓reduceIte, List.find?_nil, Option.map_none,
          List.map_cons, List.cons.injEq, true_and] <;>
        try (split <;> exact ⟨rfl, ih _⟩)
      all_goals exact ih _

private theorem evalPromotedBlockStep_of_kept {fn : V4Fn} {sz : Nat}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {b : BlockId} {blk : V4Block} {args : List Val} {regs : RegEnv}
    (hBlk : fn.blocks[b]? = some blk) :
    evalPromotedBlockStep (promoteFn fn (keptAllocaPlan sz)) symAddr ab tls b args regs =
      evalPromotedOps symAddr ab tls (blk.ops.map .orig) args.reverse regs
        (fun env' regs' => evalPromotedTerm blk.term env' regs') := by
  rw [ProofLib.Core.V5.evalPromotedBlockStep_of_eq fn (keptAllocaPlan sz) symAddr ab tls b hBlk args regs]
  simp only [promoteBlock, keptAllocaPlan, promoteOps_nil_eq_map_orig]

/-! ## 3. Part A: `b146` & `b147` (`2× keccak2<136, 0x1f>` + Setup Start) -/

private def noiseSAllocaMap : AllocaId → Option SymVal
  | 0 => some (.ptr 0 0)
  | _ => none

private def noiseSRd16 (sig0 sig1 : BitVec 128) : Nat → Option (BitVec 128)
  | 0x7310 => some sig0
  | 0x7320 => some sig1
  | _ => none

private def b146Ops : List Op := (mlkemV5GenKp_l1.blocks[146]?.getD default).ops
private def b147Ops : List Op := (mlkemV5GenKp_l1.blocks[147]?.getD default).ops

private def b146PrefixRes (base : BitVec 64) (sig0 sig1 : BitVec 128) :
    Option (List SymVal × List (Nat × List (BitVec 8))) :=
  stepPatchOps noiseSAllocaMap (fun _ => base) 29968 (noiseSRd16 sig0 sig1) 0x7310 32
    (b146Ops.take 133) [.ptr 0 0x2110, .ptr 0 30032]

private def b146PrefixPatches (base : BitVec 64) (sig0 sig1 : BitVec 128) :
    List (Nat × List (BitVec 8)) :=
  (b146PrefixRes base sig0 sig1).map Prod.snd |>.getD []

private theorem b146PrefixRes_isSome (base : BitVec 64) (sig0 sig1 : BitVec 128) :
    (b146PrefixRes base sig0 sig1).isSome = true := by
  rfl

/-- Concrete `senv` at `b146` op `133` (right before Call 1) and `patches` written by `b146` ops `0..132`. -/
private def b146PrefixSenv (base : BitVec 64) (sig0 sig1 : BitVec 128) : List SymVal :=
  (b146PrefixRes base sig0 sig1).map Prod.fst |>.getD []

private theorem b146PrefixRes_eq (base : BitVec 64) (sig0 sig1 : BitVec 128) :
    b146PrefixRes base sig0 sig1 = some (b146PrefixSenv base sig0 sig1, b146PrefixPatches base sig0 sig1) := by
  rfl

private theorem b146PrefixPatches_inBounds (base : BitVec 64) (sig0 sig1 : BitVec 128) :
    patchesInBounds 29968 (b146PrefixPatches base sig0 sig1) = true := by
  rfl

/-- Rodata + zeta `SymBuf` list (buffers `1..25`) parameterized by opaque `roVal : SymId → BitVec 128`
    so `stepMlKemOpsFast` never decodes `.rodata` bytes during symbolic execution. -/
private def noiseSRoSymBufs (envCtx : Arm64EnvCtx) (zetaBase : BitVec 64)
    (roVal : SymId → BitVec 128) : List SymBuf := [
  { base := envCtx.symAddr 9,  len := 16, dq := .discarded, cache16 := [(0, roVal 9)] },
  { base := envCtx.symAddr 10, len := 16, dq := .discarded, cache16 := [(0, roVal 10)] },
  { base := envCtx.symAddr 11, len := 16, dq := .discarded, cache16 := [(0, roVal 11)] },
  { base := envCtx.symAddr 12, len := 16, dq := .discarded, cache16 := [(0, roVal 12)] },
  { base := envCtx.symAddr 13, len := 16, dq := .discarded, cache16 := [(0, roVal 13)] },
  { base := envCtx.symAddr 14, len := 16, dq := .discarded, cache16 := [(0, roVal 14)] },
  { base := envCtx.symAddr 15, len := 16, dq := .discarded, cache16 := [(0, roVal 15)] },
  { base := envCtx.symAddr 16, len := 16, dq := .discarded, cache16 := [(0, roVal 16)] },
  { base := envCtx.symAddr 17, len := 16, dq := .discarded, cache16 := [(0, roVal 17)] },
  { base := envCtx.symAddr 18, len := 16, dq := .discarded, cache16 := [(0, roVal 18)] },
  { base := envCtx.symAddr 19, len := 16, dq := .discarded, cache16 := [(0, roVal 19)] },
  { base := envCtx.symAddr 20, len := 16, dq := .discarded, cache16 := [(0, roVal 20)] },
  { base := envCtx.symAddr 21, len := 16, dq := .discarded, cache16 := [(0, roVal 21)] },
  { base := envCtx.symAddr 22, len := 16, dq := .discarded, cache16 := [(0, roVal 22)] },
  { base := envCtx.symAddr 23, len := 16, dq := .discarded, cache16 := [(0, roVal 23)] },
  { base := envCtx.symAddr 24, len := 16, dq := .discarded, cache16 := [(0, roVal 24)] },
  { base := envCtx.symAddr 25, len := 16, dq := .discarded, cache16 := [(0, roVal 25)] },
  { base := envCtx.symAddr 26, len := 16, dq := .discarded, cache16 := [(0, roVal 26)] },
  { base := envCtx.symAddr 27, len := 16, dq := .discarded, cache16 := [(0, roVal 27)] },
  { base := envCtx.symAddr 28, len := 16, dq := .discarded, cache16 := [(0, roVal 28)] },
  { base := envCtx.symAddr 29, len := 16, dq := .discarded, cache16 := [(0, roVal 29)] },
  { base := envCtx.symAddr 30, len := 16, dq := .discarded, cache16 := [(0, roVal 30)] },
  { base := envCtx.symAddr 33, len := 16, dq := .discarded, cache16 := [(0, roVal 33)] },
  { base := envCtx.symAddr 34, len := 16, dq := .discarded, cache16 := [(0, roVal 34)] },
  { base := zetaBase,          len := 256, dq := .discarded, constBytes := some zetaAtom.bytes }
]

private def noiseSRoSymMap : SymId → Option SymVal
  | 9  => some (.ptr 1 0)  | 10 => some (.ptr 2 0)  | 11 => some (.ptr 3 0)  | 12 => some (.ptr 4 0)
  | 13 => some (.ptr 5 0)  | 14 => some (.ptr 6 0)  | 15 => some (.ptr 7 0)  | 16 => some (.ptr 8 0)
  | 17 => some (.ptr 9 0)  | 18 => some (.ptr 10 0) | 19 => some (.ptr 11 0) | 20 => some (.ptr 12 0)
  | 21 => some (.ptr 13 0) | 22 => some (.ptr 14 0) | 23 => some (.ptr 15 0) | 24 => some (.ptr 16 0)
  | 25 => some (.ptr 17 0) | 26 => some (.ptr 18 0) | 27 => some (.ptr 19 0) | 28 => some (.ptr 20 0)
  | 29 => some (.ptr 21 0) | 30 => some (.ptr 22 0) | 33 => some (.ptr 23 0) | 34 => some (.ptr 24 0)
  | 31 => some (.ptr 25 0) | 32 => some (.ptr 25 128)
  | _ => none

private def b147SufArgs (ret147 : Val) : List SymVal :=
  [.val ret147, .ptr 0 10056, .ptr 0 10048, .ptr 0 10040, .ptr 0 10032, .val (.int .w64 128#64), .val (.int .w32 128#32),
   .ptr 0 17424, .ptr 0 0x2110, .ptr 0 29730, .ptr 0 30032, .val (.int .w64 33#64), .ptr 0 17424,
   .val (.int .w64 128#64), .ptr 0 27888, .ptr 0 10032]

/-- Concrete 128-bit values of the 24 `.rodata` shuffle constants (`sym 9..30, 33, 34`). -/
private def noiseSRoVal : SymId → BitVec 128
  | 9  => 0xfffefffefffefffe11100100fffefffe#128
  | 10 => 0xfffefffe13120302fffefffefffefffe#128
  | 11 => 0xfffefffefffefffefffefffe15140504#128
  | 12 => 0x15140504fffefffefffefffefffefffe#128
  | 13 => 0xfffefffefffefffefffefffe17160706#128
  | 14 => 0xfffefffe17160706fffefffefffefffe#128
  | 15 => 0xfffefffefffefffe19180908fffefffe#128
  | 16 => 0x19180908fffefffefffefffefffefffe#128
  | 17 => 0xfffefffefffefffefffefffe1b1a0b0a#128
  | 18 => 0x1b1a0b0afffefffefffefffefffefffe#128
  | 19 => 0xffffff0fffffff0effffff0dffffff0c#128
  | 20 => 0xffffff0bffffff0affffff09ffffff08#128
  | 21 => 0xfffefffefffefffe1d1c0d0cfffefffe#128
  | 22 => 0xfffefffefffefffefffefffe1d1c0d0c#128
  | 23 => 0xffffff07ffffff06ffffff05ffffff04#128
  | 24 => 0xfffefffefffefffe1f1e0f0efffefffe#128
  | 25 => 0xffffff03ffffff02ffffff01ffffff00#128
  | 26 => 0xfffefffefffefffefffefffe1f1e0f0e#128
  | 27 => 0x11100100fffefffefffefffefffefffe#128
  | 28 => 0xfffefffe11100100fffefffefffefffe#128
  | 29 => 0x13120302fffefffefffefffefffefffe#128
  | 30 => 0xfffefffe1f1e0f0efffefffefffefffe#128
  | 33 => 0x03020302030203020100010001000100#128
  | 34 => 0x07060706030203020504050401000100#128
  | _  => 0#128

private theorem symBuf_matches_ro16 {a : BitVec 64} {bs : List (BitVec 8)} {v : BitVec 128}
    (hEq : bs = leBytes128 v) :
    SymBuf.Matches { base := a, len := 16, dq := .discarded, cache16 := [(0, v)] } (.init a .discarded bs) := by
  subst hEq
  refine ⟨leBytes128 v, rfl, ProofLib.Core.V5.leBytes128_len_eq v, by dsimp; omega,
    fun _ h => (by cases h), ?_, fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
  intro off w hLk
  simp only [lookupNat] at hLk
  by_cases h0 : Nat.beq 0 off = true
  · have hoff : off = 0 := (Nat.beq_eq.mp h0).symm
    subst hoff; simp only [Nat.beq_refl, ↓reduceIte, Option.some.injEq] at hLk; subst hLk
    exact ⟨rfl, by dsimp; omega, by rw [List.drop_zero, List.take_of_length_le (by rw [ProofLib.Core.V5.leBytes128_len_eq])]; rfl⟩
  · simp [h0] at hLk

private def noiseSRoCells (envCtx : Arm64EnvCtx) (zetaBase : BitVec 64) : BufMem := [
  .init (envCtx.symAddr 9)  .discarded cst16_offc60Atom.bytes,
  .init (envCtx.symAddr 10) .discarded cst16_offca0Atom.bytes,
  .init (envCtx.symAddr 11) .discarded cst16_offcb0Atom.bytes,
  .init (envCtx.symAddr 12) .discarded cst16_offcc0Atom.bytes,
  .init (envCtx.symAddr 13) .discarded cst16_offcd0Atom.bytes,
  .init (envCtx.symAddr 14) .discarded cst16_offce0Atom.bytes,
  .init (envCtx.symAddr 15) .discarded cst16_offcf0Atom.bytes,
  .init (envCtx.symAddr 16) .discarded cst16_offd00Atom.bytes,
  .init (envCtx.symAddr 17) .discarded cst16_offd10Atom.bytes,
  .init (envCtx.symAddr 18) .discarded cst16_offd20Atom.bytes,
  .init (envCtx.symAddr 19) .discarded cst16_offc20Atom.bytes,
  .init (envCtx.symAddr 20) .discarded cst16_offc30Atom.bytes,
  .init (envCtx.symAddr 21) .discarded cst16_offd30Atom.bytes,
  .init (envCtx.symAddr 22) .discarded cst16_offd40Atom.bytes,
  .init (envCtx.symAddr 23) .discarded cst16_offc40Atom.bytes,
  .init (envCtx.symAddr 24) .discarded cst16_offd50Atom.bytes,
  .init (envCtx.symAddr 25) .discarded cst16_offc50Atom.bytes,
  .init (envCtx.symAddr 26) .discarded cst16_offd60Atom.bytes,
  .init (envCtx.symAddr 27) .discarded cst16_offc70Atom.bytes,
  .init (envCtx.symAddr 28) .discarded cst16_offc80Atom.bytes,
  .init (envCtx.symAddr 29) .discarded cst16_offc90Atom.bytes,
  .init (envCtx.symAddr 30) .discarded cst16_offd70Atom.bytes,
  .init (envCtx.symAddr 33) .discarded cst16_offd80Atom.bytes,
  .init (envCtx.symAddr 34) .discarded cst16_offd90Atom.bytes,
  .init zetaBase            .discarded zetaAtom.bytes
]

private theorem interpBufMem_noiseSRoCells (envCtx : Arm64EnvCtx) (zetaBase : BitVec 64) :
    interpBufMem arm64V4Arch.logic (noiseSRoCells envCtx zetaBase) =
      (genKpNoiseSRodataSep envCtx ∗ ptsTo zetaBase .discarded zetaAtom.bytes) := by
  simp only [noiseSRoCells, genKpNoiseSRodataSep, interpBufMem_arm64_init, interpBufMem_arm64_nil,
    AtomSep.sepConj_emp, AtomSep.sepConj_assoc]

private theorem symBufsMatch_noiseSRo (envCtx : Arm64EnvCtx) (zetaBase : BitVec 64) :
    SymBufsMatch (noiseSRoSymBufs envCtx zetaBase noiseSRoVal) (noiseSRoCells envCtx zetaBase) := by
  refine MlKemV5BufSim.symBufsMatch_cons (symBuf_matches_ro16 (by decide)) <|
    MlKemV5BufSim.symBufsMatch_cons (symBuf_matches_ro16 (by decide)) <|
    MlKemV5BufSim.symBufsMatch_cons (symBuf_matches_ro16 (by decide)) <|
    MlKemV5BufSim.symBufsMatch_cons (symBuf_matches_ro16 (by decide)) <|
    MlKemV5BufSim.symBufsMatch_cons (symBuf_matches_ro16 (by decide)) <|
    MlKemV5BufSim.symBufsMatch_cons (symBuf_matches_ro16 (by decide)) <|
    MlKemV5BufSim.symBufsMatch_cons (symBuf_matches_ro16 (by decide)) <|
    MlKemV5BufSim.symBufsMatch_cons (symBuf_matches_ro16 (by decide)) <|
    MlKemV5BufSim.symBufsMatch_cons (symBuf_matches_ro16 (by decide)) <|
    MlKemV5BufSim.symBufsMatch_cons (symBuf_matches_ro16 (by decide)) <|
    MlKemV5BufSim.symBufsMatch_cons (symBuf_matches_ro16 (by decide)) <|
    MlKemV5BufSim.symBufsMatch_cons (symBuf_matches_ro16 (by decide)) <|
    MlKemV5BufSim.symBufsMatch_cons (symBuf_matches_ro16 (by decide)) <|
    MlKemV5BufSim.symBufsMatch_cons (symBuf_matches_ro16 (by decide)) <|
    MlKemV5BufSim.symBufsMatch_cons (symBuf_matches_ro16 (by decide)) <|
    MlKemV5BufSim.symBufsMatch_cons (symBuf_matches_ro16 (by decide)) <|
    MlKemV5BufSim.symBufsMatch_cons (symBuf_matches_ro16 (by decide)) <|
    MlKemV5BufSim.symBufsMatch_cons (symBuf_matches_ro16 (by decide)) <|
    MlKemV5BufSim.symBufsMatch_cons (symBuf_matches_ro16 (by decide)) <|
    MlKemV5BufSim.symBufsMatch_cons (symBuf_matches_ro16 (by decide)) <|
    MlKemV5BufSim.symBufsMatch_cons (symBuf_matches_ro16 (by decide)) <|
    MlKemV5BufSim.symBufsMatch_cons (symBuf_matches_ro16 (by decide)) <|
    MlKemV5BufSim.symBufsMatch_cons (symBuf_matches_ro16 (by decide)) <|
    MlKemV5BufSim.symBufsMatch_cons (symBuf_matches_ro16 (by decide)) <|
    MlKemV5BufSim.symBufsMatch_cons
      ⟨zetaAtom.bytes, rfl, FromSeedDefs.zetaAtom_bytes_len, by dsimp; omega,
        fun cb h => by cases h; rfl, fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
      MlKemV5BufSim.symBufsMatch_nil

private theorem symBuf_matches_ro16_elim {a : BitVec 64} {v : BitVec 128} (bs0 : List (BitVec 8))
    {c : BufCell} (hEq : bs0 = leBytes128 v)
    (hM : SymBuf.Matches { base := a, len := 16, dq := .discarded, cache16 := [(0, v)] } c) :
    c = .init a .discarded bs0 := by
  obtain ⟨bs, rfl, hL, _, _, hC16, _, _⟩ := hM
  dsimp only at hL
  have ⟨_, _, hSl⟩ := hC16 0 v rfl
  simp only [List.drop_zero, List.take_of_length_le (by omega : bs.length ≤ 16)] at hSl
  rw [hEq]; exact congrArg (BufCell.init a .discarded) hSl

private theorem symBufsMatch_noiseSRo_elim {envCtx : Arm64EnvCtx} {zetaBase : BitVec 64} {m : BufMem}
    (hM : SymBufsMatch (noiseSRoSymBufs envCtx zetaBase noiseSRoVal) m) :
    m = noiseSRoCells envCtx zetaBase := by
  rcases MlKemV5BufSim.symBufsMatch_cons_elim hM with ⟨c1, m, rfl, h1, hM⟩
  rcases MlKemV5BufSim.symBufsMatch_cons_elim hM with ⟨c2, m, rfl, h2, hM⟩
  rcases MlKemV5BufSim.symBufsMatch_cons_elim hM with ⟨c3, m, rfl, h3, hM⟩
  rcases MlKemV5BufSim.symBufsMatch_cons_elim hM with ⟨c4, m, rfl, h4, hM⟩
  rcases MlKemV5BufSim.symBufsMatch_cons_elim hM with ⟨c5, m, rfl, h5, hM⟩
  rcases MlKemV5BufSim.symBufsMatch_cons_elim hM with ⟨c6, m, rfl, h6, hM⟩
  rcases MlKemV5BufSim.symBufsMatch_cons_elim hM with ⟨c7, m, rfl, h7, hM⟩
  rcases MlKemV5BufSim.symBufsMatch_cons_elim hM with ⟨c8, m, rfl, h8, hM⟩
  rcases MlKemV5BufSim.symBufsMatch_cons_elim hM with ⟨c9, m, rfl, h9, hM⟩
  rcases MlKemV5BufSim.symBufsMatch_cons_elim hM with ⟨c10, m, rfl, h10, hM⟩
  rcases MlKemV5BufSim.symBufsMatch_cons_elim hM with ⟨c11, m, rfl, h11, hM⟩
  rcases MlKemV5BufSim.symBufsMatch_cons_elim hM with ⟨c12, m, rfl, h12, hM⟩
  rcases MlKemV5BufSim.symBufsMatch_cons_elim hM with ⟨c13, m, rfl, h13, hM⟩
  rcases MlKemV5BufSim.symBufsMatch_cons_elim hM with ⟨c14, m, rfl, h14, hM⟩
  rcases MlKemV5BufSim.symBufsMatch_cons_elim hM with ⟨c15, m, rfl, h15, hM⟩
  rcases MlKemV5BufSim.symBufsMatch_cons_elim hM with ⟨c16, m, rfl, h16, hM⟩
  rcases MlKemV5BufSim.symBufsMatch_cons_elim hM with ⟨c17, m, rfl, h17, hM⟩
  rcases MlKemV5BufSim.symBufsMatch_cons_elim hM with ⟨c18, m, rfl, h18, hM⟩
  rcases MlKemV5BufSim.symBufsMatch_cons_elim hM with ⟨c19, m, rfl, h19, hM⟩
  rcases MlKemV5BufSim.symBufsMatch_cons_elim hM with ⟨c20, m, rfl, h20, hM⟩
  rcases MlKemV5BufSim.symBufsMatch_cons_elim hM with ⟨c21, m, rfl, h21, hM⟩
  rcases MlKemV5BufSim.symBufsMatch_cons_elim hM with ⟨c22, m, rfl, h22, hM⟩
  rcases MlKemV5BufSim.symBufsMatch_cons_elim hM with ⟨c23, m, rfl, h23, hM⟩
  rcases MlKemV5BufSim.symBufsMatch_cons_elim hM with ⟨c24, m, rfl, h24, hM⟩
  rcases MlKemV5BufSim.symBufsMatch_cons_elim hM with ⟨c25, m, rfl, h25, hM⟩
  have hNil := MlKemV5BufSim.symBufsMatch_nil_elim hM; subst hNil
  have h25Eq : c25 = .init zetaBase .discarded zetaAtom.bytes := by
    obtain ⟨bs, rfl, _, _, hCb, _, _, _⟩ := h25
    rw [hCb zetaAtom.bytes rfl]
  simp only [noiseSRoCells,
    symBuf_matches_ro16_elim cst16_offc60Atom.bytes (by decide) h1,
    symBuf_matches_ro16_elim cst16_offca0Atom.bytes (by decide) h2,
    symBuf_matches_ro16_elim cst16_offcb0Atom.bytes (by decide) h3,
    symBuf_matches_ro16_elim cst16_offcc0Atom.bytes (by decide) h4,
    symBuf_matches_ro16_elim cst16_offcd0Atom.bytes (by decide) h5,
    symBuf_matches_ro16_elim cst16_offce0Atom.bytes (by decide) h6,
    symBuf_matches_ro16_elim cst16_offcf0Atom.bytes (by decide) h7,
    symBuf_matches_ro16_elim cst16_offd00Atom.bytes (by decide) h8,
    symBuf_matches_ro16_elim cst16_offd10Atom.bytes (by decide) h9,
    symBuf_matches_ro16_elim cst16_offd20Atom.bytes (by decide) h10,
    symBuf_matches_ro16_elim cst16_offc20Atom.bytes (by decide) h11,
    symBuf_matches_ro16_elim cst16_offc30Atom.bytes (by decide) h12,
    symBuf_matches_ro16_elim cst16_offd30Atom.bytes (by decide) h13,
    symBuf_matches_ro16_elim cst16_offd40Atom.bytes (by decide) h14,
    symBuf_matches_ro16_elim cst16_offc40Atom.bytes (by decide) h15,
    symBuf_matches_ro16_elim cst16_offd50Atom.bytes (by decide) h16,
    symBuf_matches_ro16_elim cst16_offc50Atom.bytes (by decide) h17,
    symBuf_matches_ro16_elim cst16_offd60Atom.bytes (by decide) h18,
    symBuf_matches_ro16_elim cst16_offc70Atom.bytes (by decide) h19,
    symBuf_matches_ro16_elim cst16_offc80Atom.bytes (by decide) h20,
    symBuf_matches_ro16_elim cst16_offc90Atom.bytes (by decide) h21,
    symBuf_matches_ro16_elim cst16_offd70Atom.bytes (by decide) h22,
    symBuf_matches_ro16_elim cst16_offd80Atom.bytes (by decide) h23,
    symBuf_matches_ro16_elim cst16_offd90Atom.bytes (by decide) h24, h25Eq]

private def b148Ops : List Op := (mlkemV5GenKp_l1.blocks[148]?.getD default).ops
private def b149Ops : List Op := (mlkemV5GenKp_l1.blocks[149]?.getD default).ops

private def b148InArgs (chunk0 : Nat → BitVec 128) (roVal : SymId → BitVec 128) : List SymVal :=
  [.ptrPage 4 0, .ptrPage 5 0, .ptr 0 8480, .ptr 0 17424, .ptrPage 10 0, .ptr 0 30032,
   .val (.v128 (chunk0 1820)), .ptr 0 8464, .val (.v128 (roVal 23)), .val (.v128 (roVal 25)),
   .val (.v128 (roVal 19)), .val (.v128 (roVal 20)), .ptrPage 13 0, .val (.v128 (chunk0 1817)),
   .val (.v128 (chunk0 1745)), .val (.v128 (chunk0 1746)), .val (.v128 (chunk0 1744)),
   .ptrPage 14 0, .ptrPage 16 0, .ptrPage 18 0, .ptrPage 1 0, .ptrPage 19 0, .ptrPage 20 0,
   .ptrPage 2 0, .ptrPage 21 0, .ptrPage 3 0, .ptrPage 6 0, .ptr 0 8192, .ptrPage 7 0,
   .ptrPage 8 0, .ptrPage 9 0]

private def b147OutCache16 (chunk0 : Nat → BitVec 128) : List (Nat × BitVec 128) :=
  [(10256, chunk0 1823), (10176, chunk0 1818), (10192, chunk0 1819), (10272, chunk0 1824),
   (10224, chunk0 1821), (10240, chunk0 1822), (10064, chunk0 1864), (10080, chunk0 1865),
   (10144, chunk0 1869), (10048, chunk0 1863), (10032, chunk0 1862), (10128, chunk0 1868),
   (10112, chunk0 1867), (10096, chunk0 1866)]

private def b148OutCache16 (chunk0 : Nat → BitVec 128) (roVal : SymId → BitVec 128) : List (Nat × BitVec 128) :=
  [(2160, roVal 23), (1984, roVal 18), (2176, roVal 20), (2000, roVal 17), (2192, roVal 19),
   (2016, roVal 16), (10368, chunk0 1748), (2032, roVal 15), (10384, chunk0 1749),
   (2048, roVal 14), (10400, chunk0 1750), (2064, roVal 13), (10160, chunk0 1817),
   (2080, roVal 12), (2096, roVal 11), (2208, roVal 10), (2128, roVal 9),
   (10304, chunk0 1744), (10352, chunk0 1747), (10320, chunk0 1745), (10288, chunk0 1743),
   (10336, chunk0 1746), (10208, chunk0 1820)] ++ b147OutCache16 chunk0

private def b149OutCache16 (chunk0 : Nat → BitVec 128) (roVal : SymId → BitVec 128) : List (Nat × BitVec 128) :=
  [(1504, roVal 34), (1520, roVal 33), (1904, roVal 30), (2112, roVal 29), (1920, roVal 26),
   (2224, roVal 28), (1936, roVal 24), (2240, roVal 27), (1952, roVal 22), (2144, roVal 25),
   (1968, roVal 21)] ++ b148OutCache16 chunk0 roVal

private def b149InArgs (roVal : SymId → BitVec 128) : List SymVal :=
  [.val (.int .w64 20159#64), .val (.int .w64 0#64), .ptr 0 8480, .ptr 0 17424,
   .val (.int .w64 64855#64), .val (.int .w64 1017#64), .val (.int .w64 732#64),
   .val (.int .w64 55004#64), .ptr 0 30032, .val (.v128 (roVal 21)), .val (.int .w64 37463#64),
   .ptr 25 0, .val (.int .w64 24313#64), .ptr 0 8464, .val (.int .w64 608#64),
   .val (.v128 (roVal 25)), .val (.v128 (roVal 27)), .val (.v128 (roVal 28)),
   .val (.v128 (roVal 29)), .ptrPage 23 0, .ptrPage 14 0, .ptrPage 16 0, .ptrPage 18 0,
   .ptrPage 22 0, .val (.int .w64 26675#64), .val (.int .w64 63965#64), .val (.int .w64 62209#64),
   .val (.int .w64 49373#64), .ptr 25 128, .ptr 0 10032, .val (.int .w64 21438#64),
   .val (.int .w64 39294#64), .val (.int .w64 8800#64)]

private def b150InitArgs : List SymVal :=
  [.val (.int .w64 20159#64), .val (.int .w64 0#64), .ptr 0 8480, .ptr 0 17424,
   .val (.int .w64 64855#64), .val (.int .w64 1017#64), .val (.int .w64 732#64),
   .val (.int .w64 55004#64), .ptr 0 30032, .val (.int .w64 37463#64), .ptr 25 0,
   .val (.int .w64 24313#64), .ptr 0 8464, .val (.int .w64 608#64), .val (.int .w64 63994#64),
   .val (.int .w64 18426#64), .val (.int .w64 411#64), .val (.int .w64 8859#64),
   .val (.int .w64 26675#64), .val (.int .w64 63965#64), .val (.int .w64 62209#64),
   .val (.int .w64 49373#64), .ptr 25 128, .ptr 0 10032, .val (.int .w64 21438#64),
   .val (.int .w64 39294#64), .val (.int .w64 8800#64)]

set_option maxRecDepth 4096 in
private theorem b147Suf_step_ok (envCtx : Arm64EnvCtx) (base zetaBase : BitVec 64)
    (chunk0 : Nat → BitVec 128) (roVal : SymId → BitVec 128) (ret147 : Val) :
    let sb0 : SymBuf := { base := base, len := 29968, chunk16 := some chunk0 }
    let ro := noiseSRoSymBufs envCtx zetaBase roVal
    ∃ e147,
      stepMlKemOpsFast noiseSRoSymMap noiseSAllocaMap (b147Ops.drop 11) (b147SufArgs ret147) (sb0 :: ro) =
        some (e147, { sb0 with cache16 := b147OutCache16 chunk0 } :: ro) ∧
      (match (mlkemV5GenKp_l1.blocks[147]?.getD default).term with
        | .br _ vs => vs.map (symEnvGet e147) | _ => []) = b148InArgs chunk0 roVal := by
  exact ⟨_, rfl, rfl⟩

set_option maxRecDepth 8192 in
private theorem b148_step_ok (envCtx : Arm64EnvCtx) (base zetaBase : BitVec 64)
    (chunk0 : Nat → BitVec 128) (roVal : SymId → BitVec 128) :
    let sb0 : SymBuf := { base := base, len := 29968, chunk16 := some chunk0, cache16 := b147OutCache16 chunk0 }
    let ro := noiseSRoSymBufs envCtx zetaBase roVal
    ∃ e148,
      stepMlKemOpsFast noiseSRoSymMap noiseSAllocaMap b148Ops (b148InArgs chunk0 roVal).reverse (sb0 :: ro) =
        some (e148, { sb0 with cache16 := b148OutCache16 chunk0 roVal } :: ro) ∧
      (match (mlkemV5GenKp_l1.blocks[148]?.getD default).term with
        | .br _ vs => vs.map (symEnvGet e148) | _ => []) = b149InArgs roVal := by
  exact ⟨_, rfl, rfl⟩

set_option maxRecDepth 4096 in
private theorem b149_step_ok (envCtx : Arm64EnvCtx) (base zetaBase : BitVec 64)
    (chunk0 : Nat → BitVec 128) (roVal : SymId → BitVec 128) :
    let sb0 : SymBuf := { base := base, len := 29968, chunk16 := some chunk0, cache16 := b148OutCache16 chunk0 roVal }
    let ro := noiseSRoSymBufs envCtx zetaBase roVal
    ∃ e149,
      stepMlKemOpsFast noiseSRoSymMap noiseSAllocaMap b149Ops (b149InArgs roVal).reverse (sb0 :: ro) =
        some (e149, { sb0 with cache16 := b149OutCache16 chunk0 roVal } :: ro) ∧
      (match (mlkemV5GenKp_l1.blocks[149]?.getD default).term with
        | .br _ vs => vs.map (symEnvGet e149) | _ => []) = b150InitArgs := by
  exact ⟨_, rfl, rfl⟩

private theorem applyPatches_drop_take_idx (bs : List (BitVec 8))
    (ps : List (Nat × List (BitVec 8))) (k : Nat) (off : Nat) (patch : List (BitVec 8))
    (hAt : ps[k]? = some (off, patch))
    (hPre : patchesInBounds bs.length (ps.take k) = true)
    (hOff : off + patch.length ≤ bs.length)
    (hPost : patchesInBounds bs.length (ps.drop (k + 1)) = true)
    (hDisj : patchesDisjointFrom off patch.length (ps.drop (k + 1)) = true) :
    ((applyPatches bs ps).drop off).take patch.length = patch := by
  have hSplit : ps = ps.take k ++ (off, patch) :: ps.drop (k + 1) := by
    have hLt : k < ps.length := by
      by_contra hGe
      rw [List.getElem?_eq_none (by omega)] at hAt; cases hAt
    have hEq : ps[k]'hLt = (off, patch) := by
      rw [List.getElem?_eq_getElem hLt] at hAt; exact Option.some.inj hAt
    conv_lhs => rw [← List.take_append_drop k ps]
    rw [List.drop_eq_getElem_cons hLt, hEq]
  rw [hSplit]
  exact applyPatches_drop_take_at bs (ps.take k) (ps.drop (k + 1)) off patch hPre hOff hPost hDisj

private def patchInNoiseSWritten (off len : Nat) : Bool :=
  (Nat.ble 0x05e0 off && Nat.ble (off + len) 0x08d0) ||
  (Nat.ble 0x2110 off && Nat.ble (off + len) 0x2710) ||
  (Nat.ble 0x2730 off && Nat.ble (off + len) 0x28b0) ||
  (Nat.ble 0x4410 off && Nat.ble (off + len) 0x4610) ||
  (Nat.ble 0x6cf0 off && Nat.ble (off + len) 0x6d70) ||
  (Nat.ble 0x7190 off && Nat.ble (off + len) 0x7210) ||
  (Nat.ble 0x7330 off && Nat.ble (off + len) 0x7350) ||
  (Nat.ble 0x73e0 off && Nat.ble (off + len) 0x7443) ||
  (Nat.ble 0x7460 off && Nat.ble (off + len) 0x74e0) ||
  (Nat.ble 29960 off && Nat.ble (off + len) 29968)

private theorem patchInNoiseSWritten_sound {off len idx : Nat}
    (h : patchInNoiseSWritten off len = true) (hOut : ¬ noiseSWritten idx) :
    idx < off ∨ off + len ≤ idx := by
  simp only [patchInNoiseSWritten, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  simp only [noiseSWritten, not_or, not_and, not_lt] at hOut
  omega

private theorem applyPatches_outside_noiseSWritten {bs : List (BitVec 8)}
    {ps : List (Nat × List (BitVec 8))}
    (hIn : patchesInBounds bs.length ps = true)
    (hSub : ps.all (fun p => patchInNoiseSWritten p.1 p.2.length) = true)
    {idx : Nat} (hOut : ¬ noiseSWritten idx) :
    (applyPatches bs ps)[idx]? = bs[idx]? := by
  refine applyPatches_getElem?_outside bs ps idx hIn ?_
  intro p hp
  have hP := List.all_eq_true.mp hSub p hp
  exact patchInNoiseSWritten_sound hP hOut

private def b146PatchesExplicit (base : BitVec 64) (sig0 sig1 : BitVec 128) :
    List (Nat × List (BitVec 8)) := [
  (29488, leBytes128 sig0), (29664, leBytes128 sig0), (29697, leBytes128 sig0),
  (29730, leBytes128 sig0), (29729, [1#8]), (29762, [2#8]),
  (29713, leBytes128 sig1), (29746, leBytes128 sig1), (29696, [0#8]),
  (29504, leBytes128 sig1), (29680, leBytes128 sig1),
  (29792, leBytes128 0#128), (29808, leBytes128 0#128), (29824, leBytes128 0#128),
  (29840, leBytes128 0#128), (29856, leBytes128 0#128), (29872, leBytes128 0#128),
  (29888, leBytes128 0#128), (29904, leBytes128 0#128),
  (29184, leBytes128 0#128), (29168, leBytes128 0#128), (29152, leBytes128 0#128),
  (29136, leBytes128 0#128), (29120, leBytes128 0#128), (29104, leBytes128 0#128),
  (29088, leBytes128 0#128), (29072, leBytes128 0#128),
  (28000, leBytes128 0#128), (27984, leBytes128 0#128), (27968, leBytes128 0#128),
  (27952, leBytes128 0#128), (27936, leBytes128 0#128), (27920, leBytes128 0#128),
  (27904, leBytes128 0#128), (27888, leBytes128 0#128),
  (17424, leBytes64 (base + 29664#64)), (17432, leBytes64 33#64),
  (17440, leBytes64 (base + 29697#64)), (17448, leBytes64 33#64)
]

private theorem b146PrefixPatches_eq (base : BitVec 64) (sig0 sig1 : BitVec 128) :
    b146PrefixPatches base sig0 sig1 = b146PatchesExplicit base sig0 sig1 := rfl

private theorem b146Prefix_facts {base : BitVec 64} {stack0 sigma : List (BitVec 8)}
    (hLen0 : stack0.length = 29968) (hSigLen : sigma.length = 32) :
    let sig0 := AsmCore.word128OfBytesLE sigma 0
    let sig1 := AsmCore.word128OfBytesLE sigma 16
    let s1 := applyPatches stack0 (b146PrefixPatches base sig0 sig1)
    s1.length = 29968 ∧
    (s1.drop 29488).take 32 = sigma ∧
    (s1.drop 29664).take 33 = sigma ++ [0#8] ∧
    (s1.drop 29697).take 33 = sigma ++ [1#8] ∧
    (s1.drop 29730).take 33 = sigma ++ [2#8] ∧
    (s1.drop 17424).take 32 = keccakSlicePairBytes (base + 29664#64) 33 (base + 29697#64) 33 ∧
    (∀ idx, ¬ noiseSWritten idx → s1[idx]? = stack0[idx]?) := by
  intro sig0 sig1 s1
  have hs1Eq : s1 = applyPatches stack0 (b146PatchesExplicit base sig0 sig1) := by
    dsimp only [s1]; rw [b146PrefixPatches_eq]
  rw [hs1Eq]
  have hSigPair : leBytes128 sig0 ++ leBytes128 sig1 = sigma := by
    have h0 : leBytes128 sig0 = (sigma.drop 0).take 16 := leBytes128_eq_drop_take_word128 (by omega)
    have h1 : leBytes128 sig1 = (sigma.drop 16).take 16 := leBytes128_eq_drop_take_word128 (by omega)
    rw [h0, h1, ← drop_take_append (a := 0) (n := 16) (m := 16), List.drop_zero,
      List.take_of_length_le (by omega)]
  have hLen1 : (applyPatches stack0 (b146PatchesExplicit base sig0 sig1)).length = 29968 := by
    rw [applyPatches_length stack0 _ (by rw [hLen0]; rfl), hLen0]
  have hAt : ∀ (k off : Nat) (patch : List (BitVec 8)),
      (b146PatchesExplicit base sig0 sig1)[k]? = some (off, patch) →
      patchesInBounds 29968 ((b146PatchesExplicit base sig0 sig1).take k) = true →
      off + patch.length ≤ 29968 →
      patchesInBounds 29968 ((b146PatchesExplicit base sig0 sig1).drop (k + 1)) = true →
      patchesDisjointFrom off patch.length ((b146PatchesExplicit base sig0 sig1).drop (k + 1)) = true →
      ((applyPatches stack0 (b146PatchesExplicit base sig0 sig1)).drop off).take patch.length = patch :=
    fun k off patch h1 h2 h3 h4 h5 =>
      applyPatches_drop_take_idx stack0 _ k off patch h1 (by rw [hLen0]; exact h2) (by omega)
        (by rw [hLen0]; exact h4) h5
  have hL16 : ∀ v : BitVec 128, (leBytes128 v).length = 16 := ProofLib.Core.V5.leBytes128_len_eq
  have hL8 : ∀ v : BitVec 64, (leBytes64 v).length = 8 := ProofLib.Core.V5.leBytes64_len_eq
  have h29488 : ((applyPatches stack0 (b146PatchesExplicit base sig0 sig1)).drop 29488).take 16 = leBytes128 sig0 := by
    simpa [hL16] using hAt 0 29488 (leBytes128 sig0) rfl rfl (by rw [hL16]; omega) rfl rfl
  have h29504 : ((applyPatches stack0 (b146PatchesExplicit base sig0 sig1)).drop 29504).take 16 = leBytes128 sig1 := by
    simpa [hL16] using hAt 9 29504 (leBytes128 sig1) rfl rfl (by rw [hL16]; omega) rfl rfl
  have h29664 : ((applyPatches stack0 (b146PatchesExplicit base sig0 sig1)).drop 29664).take 16 = leBytes128 sig0 := by
    simpa [hL16] using hAt 1 29664 (leBytes128 sig0) rfl rfl (by rw [hL16]; omega) rfl rfl
  have h29680 : ((applyPatches stack0 (b146PatchesExplicit base sig0 sig1)).drop 29680).take 16 = leBytes128 sig1 := by
    simpa [hL16] using hAt 10 29680 (leBytes128 sig1) rfl rfl (by rw [hL16]; omega) rfl rfl
  have h29696 : ((applyPatches stack0 (b146PatchesExplicit base sig0 sig1)).drop 29696).take 1 = [0#8] :=
    hAt 8 29696 [0#8] rfl rfl (by decide) rfl rfl
  have h29697 : ((applyPatches stack0 (b146PatchesExplicit base sig0 sig1)).drop 29697).take 16 = leBytes128 sig0 := by
    simpa [hL16] using hAt 2 29697 (leBytes128 sig0) rfl rfl (by rw [hL16]; omega) rfl rfl
  have h29713 : ((applyPatches stack0 (b146PatchesExplicit base sig0 sig1)).drop 29713).take 16 = leBytes128 sig1 := by
    simpa [hL16] using hAt 6 29713 (leBytes128 sig1) rfl rfl (by rw [hL16]; omega) rfl rfl
  have h29729 : ((applyPatches stack0 (b146PatchesExplicit base sig0 sig1)).drop 29729).take 1 = [1#8] :=
    hAt 4 29729 [1#8] rfl rfl (by decide) rfl rfl
  have h29730 : ((applyPatches stack0 (b146PatchesExplicit base sig0 sig1)).drop 29730).take 16 = leBytes128 sig0 := by
    simpa [hL16] using hAt 3 29730 (leBytes128 sig0) rfl rfl (by rw [hL16]; omega) rfl rfl
  have h29746 : ((applyPatches stack0 (b146PatchesExplicit base sig0 sig1)).drop 29746).take 16 = leBytes128 sig1 := by
    simpa [hL16] using hAt 7 29746 (leBytes128 sig1) rfl rfl (by rw [hL16]; omega) rfl rfl
  have h29762 : ((applyPatches stack0 (b146PatchesExplicit base sig0 sig1)).drop 29762).take 1 = [2#8] :=
    hAt 5 29762 [2#8] rfl rfl (by decide) rfl rfl
  have h17424 : ((applyPatches stack0 (b146PatchesExplicit base sig0 sig1)).drop 17424).take 8 = leBytes64 (base + 29664#64) := by
    simpa [hL8] using hAt 35 17424 (leBytes64 (base + 29664#64)) rfl rfl (by rw [hL8]; omega) rfl rfl
  have h17432 : ((applyPatches stack0 (b146PatchesExplicit base sig0 sig1)).drop 17432).take 8 = leBytes64 33#64 := by
    simpa [hL8] using hAt 36 17432 (leBytes64 33#64) rfl rfl (by rw [hL8]; omega) rfl rfl
  have h17440 : ((applyPatches stack0 (b146PatchesExplicit base sig0 sig1)).drop 17440).take 8 = leBytes64 (base + 29697#64) := by
    simpa [hL8] using hAt 37 17440 (leBytes64 (base + 29697#64)) rfl rfl (by rw [hL8]; omega) rfl rfl
  have h17448 : ((applyPatches stack0 (b146PatchesExplicit base sig0 sig1)).drop 17448).take 8 = leBytes64 33#64 := by
    simpa [hL8] using hAt 38 17448 (leBytes64 33#64) rfl rfl (by rw [hL8]; omega) rfl rfl
  refine ⟨hLen1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (32 : Nat) = 16 + 16 by rfl, drop_take_append, h29488, h29504, hSigPair]
  · rw [show (33 : Nat) = (16 + 16) + 1 by rfl, drop_take_append, drop_take_append, h29664, h29680, h29696, hSigPair]
  · rw [show (33 : Nat) = (16 + 16) + 1 by rfl, drop_take_append, drop_take_append, h29697, h29713, h29729, hSigPair]
  · rw [show (33 : Nat) = (16 + 16) + 1 by rfl, drop_take_append, drop_take_append, h29730, h29746, h29762, hSigPair]
  · simp only [keccakSlicePairBytes]
    rw [show (32 : Nat) = (8 + 8) + (8 + 8) by rfl, drop_take_append, drop_take_append, drop_take_append,
      h17424, h17432, h17440, h17448]
    simp only [List.append_assoc]
  · intro idx hOut
    exact applyPatches_outside_noiseSWritten (by rw [hLen0]; rfl) rfl hOut

/-- Helper to split `ptsTo base .full s` at 5 strictly ascending disjoint slices for Call 1 (`b146`),
    and reassemble after overwriting `out1` (`29072`, 128 B) and `out0` (`29792`, 128 B). -/
private theorem ptsTo_call1_split {base : BitVec 64} {s : List (BitVec 8)} (hL : s.length = 29968) :
    ptsTo base .full s =
      (ptsTo base .full (s.take 17424) ∗
       ptsTo (base + 17424#64) .full ((s.drop 17424).take 32) ∗
       ptsTo (base + 17456#64) .full ((s.drop 17456).take 11616) ∗
       ptsTo (base + 29072#64) .full ((s.drop 29072).take 128) ∗
       ptsTo (base + 29200#64) .full ((s.drop 29200).take 464) ∗
       ptsTo (base + 29664#64) .full ((s.drop 29664).take 33) ∗
       ptsTo (base + 29697#64) .full ((s.drop 29697).take 33) ∗
       ptsTo (base + 29730#64) .full ((s.drop 29730).take 62) ∗
       ptsTo (base + 29792#64) .full ((s.drop 29792).take 128) ∗
       ptsTo (base + 29920#64) .full (s.drop 29920)) := by
  have hB : s.length ≤ 2 ^ 64 := by omega
  have hStep : ∀ (a n : Nat), a + n ≤ s.length →
      ptsTo (base + BitVec.ofNat 64 a) .full (s.drop a) =
        (ptsTo (base + BitVec.ofNat 64 a) .full ((s.drop a).take n) ∗
         ptsTo (base + BitVec.ofNat 64 (a + n)) .full (s.drop (a + n))) := fun a n h => by
    rw [ptsTo_split_at (k := n) (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)]
    rw [List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ptsTo_split_at (k := 17424) hB (by omega)]
  rw [hStep 17424 32 (by omega), hStep 17456 11616 (by omega), hStep 29072 128 (by omega),
      hStep 29200 464 (by omega), hStep 29664 33 (by omega), hStep 29697 33 (by omega),
      hStep 29730 62 (by omega), hStep 29792 128 (by omega)]

private theorem ptsTo_call1_join {base : BitVec 64} {s sha0 sha1 : List (BitVec 8)}
    (hL : s.length = 29968) (h0 : sha0.length = 128) (h1 : sha1.length = 128) :
    let s2 := updateBytes (updateBytes s 29792 sha0) 29072 sha1
    (ptsTo base .full (s.take 17424) ∗
     ptsTo (base + 17424#64) .full ((s.drop 17424).take 32) ∗
     ptsTo (base + 17456#64) .full ((s.drop 17456).take 11616) ∗
     ptsTo (base + 29072#64) .full sha1 ∗
     ptsTo (base + 29200#64) .full ((s.drop 29200).take 464) ∗
     ptsTo (base + 29664#64) .full ((s.drop 29664).take 33) ∗
     ptsTo (base + 29697#64) .full ((s.drop 29697).take 33) ∗
     ptsTo (base + 29730#64) .full ((s.drop 29730).take 62) ∗
     ptsTo (base + 29792#64) .full sha0 ∗
     ptsTo (base + 29920#64) .full (s.drop 29920)) = ptsTo base .full s2 := by
  intro s2
  have hL1 : (updateBytes s 29792 sha0).length = 29968 := by rw [updateBytes_length s sha0 29792 (by omega), hL]
  have hL2 : s2.length = 29968 := by rw [updateBytes_length _ sha1 29072 (by omega), hL1]
  rw [ptsTo_call1_split hL2]
  have hEq : ∀ a n, (a + n ≤ 29072 ∨ (29200 ≤ a ∧ a + n ≤ 29792) ∨ 29920 ≤ a) →
      (s2.drop a).take n = (s.drop a).take n := fun a n h => by
    dsimp only [s2]
    rw [updateBytes_drop_take_disjoint (by omega) (by omega)]
    rw [updateBytes_drop_take_disjoint (by omega) (by omega)]
  have hTk : s2.take 17424 = s.take 17424 := by
    have := hEq 0 17424 (Or.inl (by decide)); simpa using this
  have hDr : s2.drop 29920 = s.drop 29920 := by
    have := hEq 29920 48 (Or.inr (Or.inr (by decide)))
    rwa [List.take_of_length_le (by rw [List.length_drop]; omega),
         List.take_of_length_le (by rw [List.length_drop]; omega)] at this
  have hOut1 : (s2.drop 29072).take 128 = sha1 := by
    simpa [h1] using updateBytes_drop_take_self (bs := updateBytes s 29792 sha0) (patch := sha1) (off := 29072) (by omega)
  have hOut0 : (s2.drop 29792).take 128 = sha0 := by
    dsimp only [s2]
    rw [updateBytes_drop_take_disjoint (by omega) (Or.inr (by omega))]
    simpa [h0] using updateBytes_drop_take_self (bs := s) (patch := sha0) (off := 29792) (by omega)
  rw [hTk, hDr, hOut1, hOut0,
      hEq 17424 32 (Or.inl (by decide)), hEq 17456 11616 (Or.inl (by decide)),
      hEq 29200 464 (Or.inr (Or.inl (by decide))), hEq 29664 33 (Or.inr (Or.inl (by decide))),
      hEq 29697 33 (Or.inr (Or.inl (by decide))), hEq 29730 62 (Or.inr (Or.inl (by decide)))]

/-- Helper to split `ptsTo base .full s` at 4 strictly ascending disjoint slices for Call 2 (`b147`),
    and reassemble after overwriting `out1` (`17424`, 128 B) and `out0` (`27888`, 128 B). -/
private theorem ptsTo_call2_split {base : BitVec 64} {s : List (BitVec 8)} (hL : s.length = 29968) :
    ptsTo base .full s =
      (ptsTo base .full (s.take 10032) ∗
       ptsTo (base + 10032#64) .full ((s.drop 10032).take 32) ∗
       ptsTo (base + 10064#64) .full ((s.drop 10064).take 7360) ∗
       ptsTo (base + 17424#64) .full ((s.drop 17424).take 128) ∗
       ptsTo (base + 17552#64) .full ((s.drop 17552).take 10336) ∗
       ptsTo (base + 27888#64) .full ((s.drop 27888).take 128) ∗
       ptsTo (base + 28016#64) .full ((s.drop 28016).take 1714) ∗
       ptsTo (base + 29730#64) .full ((s.drop 29730).take 33) ∗
       ptsTo (base + 29763#64) .full (s.drop 29763)) := by
  have hB : s.length ≤ 2 ^ 64 := by omega
  have hStep : ∀ (a n : Nat), a + n ≤ s.length →
      ptsTo (base + BitVec.ofNat 64 a) .full (s.drop a) =
        (ptsTo (base + BitVec.ofNat 64 a) .full ((s.drop a).take n) ∗
         ptsTo (base + BitVec.ofNat 64 (a + n)) .full (s.drop (a + n))) := fun a n h => by
    rw [ptsTo_split_at (k := n) (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)]
    rw [List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ptsTo_split_at (k := 10032) hB (by omega)]
  rw [hStep 10032 32 (by omega), hStep 10064 7360 (by omega), hStep 17424 128 (by omega),
      hStep 17552 10336 (by omega), hStep 27888 128 (by omega), hStep 28016 1714 (by omega),
      hStep 29730 33 (by omega)]

private theorem ptsTo_call2_join {base : BitVec 64} {s sha2 : List (BitVec 8)}
    (hL : s.length = 29968) (h2 : sha2.length = 128) :
    let s4 := updateBytes (updateBytes s 27888 sha2) 17424 sha2
    (ptsTo base .full (s.take 10032) ∗
     ptsTo (base + 10032#64) .full ((s.drop 10032).take 32) ∗
     ptsTo (base + 10064#64) .full ((s.drop 10064).take 7360) ∗
     ptsTo (base + 17424#64) .full sha2 ∗
     ptsTo (base + 17552#64) .full ((s.drop 17552).take 10336) ∗
     ptsTo (base + 27888#64) .full sha2 ∗
     ptsTo (base + 28016#64) .full ((s.drop 28016).take 1714) ∗
     ptsTo (base + 29730#64) .full ((s.drop 29730).take 33) ∗
     ptsTo (base + 29763#64) .full (s.drop 29763)) = ptsTo base .full s4 := by
  intro s4
  have hL1 : (updateBytes s 27888 sha2).length = 29968 := by rw [updateBytes_length s sha2 27888 (by omega), hL]
  have hL2 : s4.length = 29968 := by rw [updateBytes_length _ sha2 17424 (by omega), hL1]
  rw [ptsTo_call2_split hL2]
  have hEq : ∀ a n, (a + n ≤ 17424 ∨ (17552 ≤ a ∧ a + n ≤ 27888) ∨ 28016 ≤ a) →
      (s4.drop a).take n = (s.drop a).take n := fun a n h => by
    dsimp only [s4]
    rw [updateBytes_drop_take_disjoint (by omega) (by omega)]
    rw [updateBytes_drop_take_disjoint (by omega) (by omega)]
  have hTk : s4.take 10032 = s.take 10032 := by
    have := hEq 0 10032 (Or.inl (by decide)); simpa using this
  have hDr : s4.drop 29763 = s.drop 29763 := by
    have := hEq 29763 205 (Or.inr (Or.inr (by decide)))
    rwa [List.take_of_length_le (by rw [List.length_drop]; omega),
         List.take_of_length_le (by rw [List.length_drop]; omega)] at this
  have hOut1 : (s4.drop 17424).take 128 = sha2 := by
    simpa [h2] using updateBytes_drop_take_self (bs := updateBytes s 27888 sha2) (patch := sha2) (off := 17424) (by omega)
  have hOut0 : (s4.drop 27888).take 128 = sha2 := by
    dsimp only [s4]
    rw [updateBytes_drop_take_disjoint (by omega) (Or.inr (by omega))]
    simpa [h2] using updateBytes_drop_take_self (bs := s) (patch := sha2) (off := 27888) (by omega)
  rw [hTk, hDr, hOut1, hOut0,
      hEq 10032 32 (Or.inl (by decide)), hEq 10064 7360 (Or.inl (by decide)),
      hEq 17552 10336 (Or.inr (Or.inl (by decide))), hEq 28016 1714 (Or.inr (Or.inr (by decide))),
      hEq 29730 33 (Or.inr (Or.inr (by decide)))]

private def b147InSymArgs : List SymVal :=
  [.ptr 0 10032, .ptr 0 27888, .val (.int .w64 128#64), .ptr 0 17424, .val (.int .w64 33#64),
   .ptr 0 30032, .ptr 0 29730, .ptr 0 0x2110, .ptr 0 17424]

private def b147PrefixRes (base : BitVec 64) :
    Option (List SymVal × List (Nat × List (BitVec 8))) :=
  stepPatchOps noiseSAllocaMap (fun _ => base) 29968 (fun _ => none) 0 0
    (b147Ops.take 10) b147InSymArgs.reverse

private def b147PrefixPatches (base : BitVec 64) : List (Nat × List (BitVec 8)) :=
  (b147PrefixRes base).map Prod.snd |>.getD []

private def b147PrefixSenv (base : BitVec 64) : List SymVal :=
  (b147PrefixRes base).map Prod.fst |>.getD []

private theorem b147PrefixRes_eq (base : BitVec 64) :
    b147PrefixRes base = some (b147PrefixSenv base, b147PrefixPatches base) := rfl

private theorem b146_to_b147 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp}
    {base : BitVec 64} {sigma stack0 : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hCalls : GenKpNoiseSCallsOk envCtx)
    (hAb0 : ab 0 = base)
    (hBase : base.toNat + 29968 ≤ 2 ^ 64)
    (hLen0 : stack0.length = 29968)
    (hSigLen : sigma.length = 32)
    (hSig0 : (stack0.drop 0x7310).take 32 = sigma)
    (hCont : ∀ s2 : List (BitVec 8),
      s2.length = 29968 →
      (s2.drop 0x7330).take 32 = sigma →
      (s2.drop 29730).take 33 = sigma ++ [2#8] →
      (s2.drop 29792).take 128 = shake256List 128 (sigma ++ [0#8]) →
      (s2.drop 29072).take 128 = shake256List 128 (sigma ++ [1#8]) →
      (∀ idx, ¬ noiseSWritten idx → s2[idx]? = stack0[idx]?) →
      (ptsTo base .full s2 ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968)
          post tailPost 147 (b147InSymArgs.map (SymVal.eval (fun _ => base))) regs) :
    (ptsTo base .full stack0 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968)
        post tailPost 146 [.int .w64 (base + 30032#64), .int .w64 (base + 0x2110#64)] regs := by
  let sig0 := AsmCore.word128OfBytesLE sigma 0
  let sig1 := AsmCore.word128OfBytesLE sigma 16
  let s1 := applyPatches stack0 (b146PrefixPatches base sig0 sig1)
  have ⟨hL1, h1_sigCopy, h1_m0, h1_m1, h1_m2, h1_desc, h1_pres⟩ := b146Prefix_facts (base := base) hLen0 hSigLen
  have hBlk : mlkemV5GenKp_l1.blocks[146]? = some (mlkemV5GenKp_l1.blocks[146]?.getD default) := rfl
  refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_genKp_noiseS)
  rw [evalPromotedBlockStep_of_kept hBlk]
  have hSplitOps : (mlkemV5GenKp_l1.blocks[146]?.getD default).ops.map PromotedOp.orig =
      (b146Ops.take 133).map .orig ++
        (.orig (.call 8 2 [77, 75, 69, 71, 64]) :: (b146Ops.drop 134).map .orig) := rfl
  rw [hSplitOps]
  have hInitEnv : ([.int .w64 (base + 30032#64), .int .w64 (base + 0x2110#64)] : List Val).reverse =
      ([.ptr 0 0x2110, .ptr 0 30032] : List SymVal).map (SymVal.eval (fun _ => base)) := rfl
  rw [hInitEnv]
  have hAlloca : ∀ slot sv, noiseSAllocaMap slot = some sv → sv.eval (fun _ => base) = .int .w64 (ab slot) := by
    intro slot sv hS; cases slot with
    | zero => simp [noiseSAllocaMap] at hS; subst hS; simp [SymVal.eval, hAb0]
    | succ _ => simp [noiseSAllocaMap] at hS
  have hRd : ∀ off v, noiseSRd16 sig0 sig1 off = some v →
      0x7310 ≤ off ∧ off + 16 ≤ 0x7310 + 32 ∧ (stack0.drop off).take 16 = leBytes128 v := by
    intro off v hR
    unfold noiseSRd16 at hR
    split at hR
    · cases hR; refine ⟨by decide, by decide, ?_⟩
      rw [drop_take_subslice (a := 0x7310) (len := 32) (sub := 0) (n := 16) hSig0 (by decide)]
      exact (leBytes128_eq_drop_take_word128 (bs := sigma) (off := 0) (by omega)).symm
    · cases hR; refine ⟨by decide, by decide, ?_⟩
      rw [drop_take_subslice (a := 0x7310) (len := 32) (sub := 16) (n := 16) hSig0 (by decide)]
      exact (leBytes128_eq_drop_take_word128 (bs := sigma) (off := 16) (by omega)).symm
    · cases hR
  refine arm64WpFuncM_of_stepPatchOps rfl hAlloca hLen0 (by decide) hRd (b146PrefixRes_eq base sig0 sig1) ?_
  dsimp only [evalPromotedOps]
  have hCallArgs : envGetList ((b146PrefixSenv base sig0 sig1).map (SymVal.eval (fun _ => base))) [77, 75, 69, 71, 64] =
      [.int .w64 (base + 17424#64), .int .w64 (base + 29792#64), .int .w64 128#64,
       .int .w64 (base + 29072#64), .int .w64 128#64] := by
    rw [MlKemV5BufSim.envGetList_map_symVal]; rfl
  rw [hCallArgs]
  let sha0 := shake256List 128 (sigma ++ [0#8])
  let sha1 := shake256List 128 (sigma ++ [1#8])
  let old0 := (s1.drop 29792).take 128
  let old1 := (s1.drop 29072).take 128
  have hOld0Len : old0.length = 128 := by rw [List.length_take, List.length_drop, hL1]; decide
  have hOld1Len : old1.length = 128 := by rw [List.length_take, List.length_drop, hL1]; decide
  have hM0Len : (sigma ++ [0#8]).length = 33 := by simp [hSigLen]
  have hM1Len : (sigma ++ [1#8]).length = 33 := by simp [hSigLen]
  have hBnd0 : (base + 29664#64).toNat + (sigma ++ [0#8]).length ≤ 2 ^ 64 := by
    have : (base + 29664#64).toNat = base.toNat + 29664 := by rw [BitVec.toNat_add]; simp; omega
    omega
  have hBnd1 : (base + 29697#64).toNat + (sigma ++ [1#8]).length ≤ 2 ^ 64 := by
    have : (base + 29697#64).toNat = base.toNat + 29697 := by rw [BitVec.toNat_add]; simp; omega
    omega
  refine arm64WpFuncM_call
    (keccak2_136_1fFullV4Spec 2 128 .full .full .full (base + 29664#64) (base + 29697#64)
      (sigma ++ [0#8]) (sigma ++ [1#8]) old0 old1)
    (hCalls.keccak1f_ok 128 (base + 29664#64) (base + 29697#64) (sigma ++ [0#8]) (sigma ++ [1#8]) old0 old1)
    (F := ptsTo base .full (s1.take 17424) ∗
          ptsTo (base + 17456#64) .full ((s1.drop 17456).take 11616) ∗
          ptsTo (base + 29200#64) .full ((s1.drop 29200).take 464) ∗
          ptsTo (base + 29730#64) .full ((s1.drop 29730).take 62) ∗
          ptsTo (base + 29920#64) .full (s1.drop 29920) ∗ F) ?_ ?_
  · dsimp only [keccak2_136_1fFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.as64]
    rw [ptsTo_call1_split hL1, h1_desc, h1_m0, h1_m1, hM0Len, hM1Len]
    have hPure : (128 = 32 ∨ 128 = 128) ∧
        128#64 = BitVec.ofNat 64 128 ∧ 128#64 = BitVec.ofNat 64 128 ∧
        (33 : Nat) = 33 ∧ (33 : Nat) < 2 ^ 32 ∧
        (base + 29664#64).toNat + 33 ≤ 2 ^ 64 ∧
        (base + 29697#64).toNat + 33 ≤ 2 ^ 64 ∧
        old0.length = 128 ∧ old1.length = 128 :=
      ⟨Or.inr rfl, rfl, rfl, rfl, by decide, by omega, by omega, hOld0Len, hOld1Len⟩
    refine Entails.trans (sep_pure_intro_l hPure) ?_
    sep_perm
  · intro rets
    dsimp only [keccak2_136_1fFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.as64]
    simp only [← AtomSep.sepConj_assoc]
    refine sep_pure_elim_r fun hRetLen => ?_
    cases rets with
    | nil => simp at hRetLen
    | cons r0 tl =>
        cases tl with
        | cons _ _ => simp at hRetLen
        | nil =>
            have hSha0Len : sha0.length = 128 :=
              LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs.shake256List_length 128 _
            have hSha1Len : sha1.length = 128 :=
              LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs.shake256List_length 128 _
            let s2 := updateBytes (updateBytes s1 29792 sha0) 29072 sha1
            have hRejoin : (ptsTo base .full (s1.take 17424) ∗
                ptsTo (base + 17456#64) .full ((s1.drop 17456).take 11616) ∗
                ptsTo (base + 29200#64) .full ((s1.drop 29200).take 464) ∗
                ptsTo (base + 29730#64) .full ((s1.drop 29730).take 62) ∗
                ptsTo (base + 29920#64) .full (s1.drop 29920) ∗ F ∗
                ptsTo (base + 17424#64) .full (keccakSlicePairBytes (base + 29664#64) (sigma ++ [0#8]).length (base + 29697#64) (sigma ++ [1#8]).length) ∗
                ptsTo (base + 29664#64) .full (sigma ++ [0#8]) ∗
                ptsTo (base + 29697#64) .full (sigma ++ [1#8]) ∗
                ptsTo (base + 29792#64) .full sha0 ∗
                ptsTo (base + 29072#64) .full sha1) ⊢ (ptsTo base .full s2 ∗ F) := by
              rw [hM0Len, hM1Len, ← h1_desc, ← h1_m0, ← h1_m1, ← ptsTo_call1_join hL1 hSha0Len hSha1Len]
              sep_perm
            refine Entails.trans (by sep_perm) (Entails.trans hRejoin ?_)
            have hSufEq : ([r0].reverse ++ (b146PrefixSenv base sig0 sig1).map (SymVal.eval (fun _ => base))) =
                (.val r0 :: b146PrefixSenv base sig0 sig1).map (SymVal.eval (fun _ => base)) := rfl
            rw [hSufEq]
            have hSufStep : stepPatchOps noiseSAllocaMap (fun _ => base) 29968 (fun _ => none) 0 0
                (b146Ops.drop 134) (.val r0 :: b146PrefixSenv base sig0 sig1) =
                some (
                  ((stepPatchOps noiseSAllocaMap (fun _ => base) 29968 (fun _ => none) 0 0
                    (b146Ops.drop 134) (.val r0 :: b146PrefixSenv base sig0 sig1)).map Prod.fst |>.getD []),
                  []) := rfl
            have hL1' : s1.length = 29968 := hL1
            have hL1a : (updateBytes s1 29792 sha0).length = 29968 := by
              rw [updateBytes_length s1 sha0 29792 (by omega), hL1']
            have hL2 : s2.length = 29968 := by
              rw [updateBytes_length _ sha1 29072 (by omega), hL1a]
            have hSufEmpty : (b146Ops.drop 134).map PromotedOp.orig = (b146Ops.drop 134).map PromotedOp.orig ++ [] := rfl
            rw [hSufEmpty]
            refine arm64WpFuncM_of_stepPatchOps rfl hAlloca hL2 (by decide) (fun _ _ h => by cases h) hSufStep ?_
            simp only [applyPatches, evalPromotedOps]
            have hTerm : evalPromotedTerm (mlkemV5GenKp_l1.blocks[146]?.getD default).term
                (((stepPatchOps noiseSAllocaMap (fun _ => base) 29968 (fun _ => none) 0 0
                  (b146Ops.drop 134) (.val r0 :: b146PrefixSenv base sig0 sig1)).map Prod.fst |>.getD []).map
                  (SymVal.eval (fun _ => base))) regs =
                .ret (StepOutcome.jump 147 (b147InSymArgs.map (SymVal.eval (fun _ => base))) regs) := by
              change FuncM.ret (StepOutcome.jump 147 (envGetList _ [6, 4, 0, 64, 92, 107, 56, 106, 2]) regs) = _
              rw [MlKemV5BufSim.envGetList_map_symVal]; rfl
            rw [hTerm]
            dsimp only [arm64WpFuncM, wpFuncM]
            refine hCont s2 hL2 ?_ ?_ ?_ ?_ ?_
            · dsimp only [s2]
              rw [updateBytes_drop_take_disjoint (by omega) (Or.inr (by omega)),
                  updateBytes_drop_take_disjoint (by omega) (Or.inl (by omega))]
              exact h1_sigCopy
            · dsimp only [s2]
              rw [updateBytes_drop_take_disjoint (by omega) (Or.inr (by omega)),
                  updateBytes_drop_take_disjoint (by omega) (Or.inl (by omega))]
              exact h1_m2
            · dsimp only [s2]
              rw [updateBytes_drop_take_disjoint (by omega) (Or.inr (by omega))]
              simpa [hSha0Len] using updateBytes_drop_take_self (bs := s1) (patch := sha0) (off := 29792) (by omega)
            · simpa [hSha1Len] using updateBytes_drop_take_self (bs := updateBytes s1 29792 sha0) (patch := sha1) (off := 29072) (by omega)
            · intro idx hOut
              dsimp only [s2]
              have hN1 : idx < 29072 ∨ 29072 + sha1.length ≤ idx := by
                simp only [noiseSWritten, not_or, not_and, not_lt] at hOut; omega
              have hN0 : idx < 29792 ∨ 29792 + sha0.length ≤ idx := by
                simp only [noiseSWritten, not_or, not_and, not_lt] at hOut; omega
              rw [updateBytes_getElem?_outside (by omega) hN1,
                  updateBytes_getElem?_outside (by omega) hN0]
              exact h1_pres idx hOut

/-! ### `b147 -> b148 -> b149 -> b150` (Call 2 `keccak2<136, 0x1f>` + Shuffle/SHA Copy) -/

private def b147PatchesExplicit (base : BitVec 64) : List (Nat × List (BitVec 8)) := [
  (10032, leBytes64 (base + 29730#64)), (10040, leBytes64 33#64),
  (10048, leBytes64 (base + 29730#64)), (10056, leBytes64 33#64)
]

private theorem b147PrefixPatches_eq (base : BitVec 64) :
    b147PrefixPatches base = b147PatchesExplicit base := rfl

private theorem b147Prefix_facts {base : BitVec 64} {s2 : List (BitVec 8)} (hL2 : s2.length = 29968) :
    let s3 := applyPatches s2 (b147PrefixPatches base)
    s3.length = 29968 ∧
    (s3.drop 10032).take 32 = keccakSlicePairBytes (base + 29730#64) 33 (base + 29730#64) 33 ∧
    (∀ a len, (a + len ≤ 10032 ∨ 10064 ≤ a) → (s3.drop a).take len = (s2.drop a).take len) ∧
    (∀ idx, ¬ noiseSWritten idx → s3[idx]? = s2[idx]?) := by
  intro s3
  have hs3Eq : s3 = applyPatches s2 (b147PatchesExplicit base) := by dsimp only [s3]; rw [b147PrefixPatches_eq]
  rw [hs3Eq]
  have hL3 : (applyPatches s2 (b147PatchesExplicit base)).length = 29968 := by
    rw [applyPatches_length s2 _ (by rw [hL2]; rfl), hL2]
  have hL8 : ∀ v : BitVec 64, (leBytes64 v).length = 8 := ProofLib.Core.V5.leBytes64_len_eq
  have hAt : ∀ (k off : Nat) (patch : List (BitVec 8)),
      (b147PatchesExplicit base)[k]? = some (off, patch) →
      patchesInBounds 29968 ((b147PatchesExplicit base).take k) = true →
      off + patch.length ≤ 29968 →
      patchesInBounds 29968 ((b147PatchesExplicit base).drop (k + 1)) = true →
      patchesDisjointFrom off patch.length ((b147PatchesExplicit base).drop (k + 1)) = true →
      ((applyPatches s2 (b147PatchesExplicit base)).drop off).take patch.length = patch :=
    fun k off patch h1 h2 h3 h4 h5 =>
      applyPatches_drop_take_idx s2 _ k off patch h1 (by rw [hL2]; exact h2) (by omega)
        (by rw [hL2]; exact h4) h5
  have h0 : ((applyPatches s2 (b147PatchesExplicit base)).drop 10032).take 8 = leBytes64 (base + 29730#64) := by
    simpa [hL8] using hAt 0 10032 (leBytes64 (base + 29730#64)) rfl rfl (by rw [hL8]; omega) rfl rfl
  have h1 : ((applyPatches s2 (b147PatchesExplicit base)).drop 10040).take 8 = leBytes64 33#64 := by
    simpa [hL8] using hAt 1 10040 (leBytes64 33#64) rfl rfl (by rw [hL8]; omega) rfl rfl
  have h2 : ((applyPatches s2 (b147PatchesExplicit base)).drop 10048).take 8 = leBytes64 (base + 29730#64) := by
    simpa [hL8] using hAt 2 10048 (leBytes64 (base + 29730#64)) rfl rfl (by rw [hL8]; omega) rfl rfl
  have h3 : ((applyPatches s2 (b147PatchesExplicit base)).drop 10056).take 8 = leBytes64 33#64 := by
    simpa [hL8] using hAt 3 10056 (leBytes64 33#64) rfl rfl (by rw [hL8]; omega) rfl rfl
  refine ⟨hL3, ?_, ?_, ?_⟩
  · simp only [keccakSlicePairBytes]
    rw [show (32 : Nat) = (8 + 8) + (8 + 8) by rfl, drop_take_append, drop_take_append, drop_take_append,
      h0, h1, h2, h3]
    simp only [List.append_assoc]
  · intro a len hDisj
    refine applyPatches_drop_take_disjoint s2 _ a len (by rw [hL2]; rfl) ?_
    simp only [b147PatchesExplicit, patchesDisjointFrom, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, hL8, and_true]
    omega
  · intro idx hOut
    exact applyPatches_outside_noiseSWritten (by rw [hL2]; rfl) rfl hOut

private theorem noiseSRoSymMap_sound {envCtx : Arm64EnvCtx} {zetaBase : BitVec 64}
    {sb0 : SymBuf} (hSym31 : envCtx.symAddr 31 = zetaBase) (hSym32 : envCtx.symAddr 32 = zetaBase + 128#64)
    (s : SymId) (sv : SymVal) (h : noiseSRoSymMap s = some sv) :
    sv.eval (symBases (sb0 :: noiseSRoSymBufs envCtx zetaBase noiseSRoVal)) = .int .w64 (envCtx.symAddr s) := by
  unfold noiseSRoSymMap at h
  split at h <;> cases h <;>
    simp [SymVal.eval, symBases, noiseSRoSymBufs, hSym31, hSym32]

private theorem b149OutCache16_miss_outside {chunk0 : Nat → BitVec 128} {roVal : SymId → BitVec 128}
    {k : Nat} (h1 : 16 * k + 16 ≤ 0x05e0 ∨ 0x08d0 ≤ 16 * k)
    (h2 : 16 * k + 16 ≤ 0x2730 ∨ 0x28b0 ≤ 16 * k) :
    lookupNat (b149OutCache16 chunk0 roVal) (16 * k) = none := by
  have hNe : ∀ p ∈ b149OutCache16 chunk0 roVal, Nat.beq p.1 (16 * k) = false := by
    intro p hp
    simp only [b149OutCache16, b148OutCache16, b147OutCache16, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, or_assoc] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega)
  suffices ∀ (xs : List (Nat × BitVec 128)), (∀ p ∈ xs, Nat.beq p.1 (16 * k) = false) →
      lookupNat xs (16 * k) = none from this _ hNe
  intro xs hAll
  induction xs with
  | nil => rfl
  | cons p tl ih =>
      simp only [lookupNat, hAll p (List.mem_cons_self ..)]
      exact ih (fun q hq => hAll q (List.mem_cons_of_mem p hq))

private theorem getElem?_eq_of_chunk16_eq {s1 s2 : List (BitVec 8)} {idx : Nat}
    (hL1 : s1.length = 29968) (hL2 : s2.length = 29968)
    (hCh : (s1.drop (16 * (idx / 16))).take 16 = (s2.drop (16 * (idx / 16))).take 16) :
    s1[idx]? = s2[idx]? := by
  by_cases hLt : idx < 29968
  · have hEq := congrArg (fun l => l[idx % 16]?) hCh
    simp only [List.getElem?_take_of_lt (Nat.mod_lt idx (by decide : 0 < 16)), List.getElem?_drop] at hEq
    have hDiv : 16 * (idx / 16) + idx % 16 = idx := Nat.div_add_mod idx 16
    rwa [hDiv] at hEq
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

set_option maxRecDepth 4096 in
private theorem b147_to_b150 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp}
    {base zetaBase : BitVec 64} {sigma s2 stack0 : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hCalls : GenKpNoiseSCallsOk envCtx)
    (hAb0 : ab 0 = base)
    (hBase : base.toNat + 29968 ≤ 2 ^ 64)
    (hSym31 : envCtx.symAddr 31 = zetaBase)
    (hSym32 : envCtx.symAddr 32 = zetaBase + 128#64)
    (hL2 : s2.length = 29968) (hLen0 : stack0.length = 29968)
    (hSigLen : sigma.length = 32)
    (h2_sigCopy : (s2.drop 0x7330).take 32 = sigma)
    (h2_m2 : (s2.drop 29730).take 33 = sigma ++ [2#8])
    (h2_sha0 : (s2.drop 29792).take 128 = shake256List 128 (sigma ++ [0#8]))
    (h2_sha1 : (s2.drop 29072).take 128 = shake256List 128 (sigma ++ [1#8]))
    (h2_pres : ∀ idx, ¬ noiseSWritten idx → s2[idx]? = stack0[idx]?)
    (hCont : ∀ s5 : List (BitVec 8),
      s5.length = 29968 →
      cbd2CstSlotsInStack s5 →
      (∀ c : Fin 3, (s5.drop (0x2730 + 128 * c.1)).take 128 =
        shake256List 128 (sigma ++ [BitVec.ofNat 8 c.1])) →
      (s5.drop 0x7330).take 32 = sigma →
      (∀ idx, ¬ noiseSWritten idx → s5[idx]? = stack0[idx]?) →
      (ptsTo base .full s5 ∗ genKpNoiseSRodataSep envCtx ∗
       ptsTo zetaBase .discarded zetaAtom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968)
          post tailPost 150
          (b150InitArgs.map (SymVal.eval (symBases ({ base := base, len := 29968 } :: noiseSRoSymBufs envCtx zetaBase noiseSRoVal)))) regs) :
    (ptsTo base .full s2 ∗ genKpNoiseSRodataSep envCtx ∗
     ptsTo zetaBase .discarded zetaAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968)
        post tailPost 147 (b147InSymArgs.map (SymVal.eval (fun _ => base))) regs := by
  let s3 := applyPatches s2 (b147PrefixPatches base)
  have ⟨hL3, h3_desc, h3_disj, h3_pres⟩ := b147Prefix_facts (base := base) hL2
  have hBlk147 : mlkemV5GenKp_l1.blocks[147]? = some (mlkemV5GenKp_l1.blocks[147]?.getD default) := rfl
  refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_genKp_noiseS)
  rw [evalPromotedBlockStep_of_kept hBlk147]
  have hSplitOps : (mlkemV5GenKp_l1.blocks[147]?.getD default).ops.map PromotedOp.orig =
      (b147Ops.take 10).map .orig ++
        (.orig (.call 8 2 [14, 13, 12, 6, 4]) :: (b147Ops.drop 11).map .orig) := rfl
  rw [hSplitOps, ← List.map_reverse]
  have hAlloca0 : ∀ slot sv, noiseSAllocaMap slot = some sv → sv.eval (fun _ => base) = .int .w64 (ab slot) := by
    intro slot sv hS; cases slot with
    | zero => simp [noiseSAllocaMap] at hS; subst hS; simp [SymVal.eval, hAb0]
    | succ _ => simp [noiseSAllocaMap] at hS
  refine arm64WpFuncM_of_stepPatchOps (F := genKpNoiseSRodataSep envCtx ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ F)
    rfl hAlloca0 hL2 (by decide) (fun _ _ h => by cases h) (b147PrefixRes_eq base) ?_
  dsimp only [evalPromotedOps]
  have hCallArgs : envGetList ((b147PrefixSenv base).map (SymVal.eval (fun _ => base))) [14, 13, 12, 6, 4] =
      [.int .w64 (base + 10032#64), .int .w64 (base + 27888#64), .int .w64 128#64,
       .int .w64 (base + 17424#64), .int .w64 128#64] := by
    rw [MlKemV5BufSim.envGetList_map_symVal]; rfl
  rw [hCallArgs]
  let sha2 := shake256List 128 (sigma ++ [2#8])
  let old0 := (s3.drop 27888).take 128
  let old1 := (s3.drop 17424).take 128
  have hOld0Len : old0.length = 128 := by rw [List.length_take, List.length_drop, hL3]; decide
  have hOld1Len : old1.length = 128 := by rw [List.length_take, List.length_drop, hL3]; decide
  have hM2Len : (sigma ++ [2#8]).length = 33 := by simp [hSigLen]
  have h3_m2 : (s3.drop 29730).take 33 = sigma ++ [2#8] :=
    (h3_disj 29730 33 (Or.inr (by decide))).trans h2_m2
  have hBnd2 : (base + 29730#64).toNat + 33 ≤ 2 ^ 64 := by
    have : (base + 29730#64).toNat = base.toNat + 29730 := by rw [BitVec.toNat_add]; simp; omega
    omega
  refine arm64WpFuncM_call
    (keccak2_136_1fSingleFullV4Spec 2 128 .full .full (base + 29730#64) (sigma ++ [2#8]) old0 old1)
    (hCalls.keccak1fSingle_ok 128 (base + 29730#64) (sigma ++ [2#8]) old0 old1)
    (F := ptsTo base .full (s3.take 10032) ∗
          ptsTo (base + 10064#64) .full ((s3.drop 10064).take 7360) ∗
          ptsTo (base + 17552#64) .full ((s3.drop 17552).take 10336) ∗
          ptsTo (base + 28016#64) .full ((s3.drop 28016).take 1714) ∗
          ptsTo (base + 29763#64) .full (s3.drop 29763) ∗
          genKpNoiseSRodataSep envCtx ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ F) ?_ ?_
  · dsimp only [keccak2_136_1fSingleFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.as64]
    rw [ptsTo_call2_split hL3, h3_desc, h3_m2, hM2Len]
    have hPure : (128 = 32 ∨ 128 = 128) ∧
        128#64 = BitVec.ofNat 64 128 ∧ 128#64 = BitVec.ofNat 64 128 ∧
        (33 : Nat) < 2 ^ 32 ∧ (base + 29730#64).toNat + 33 ≤ 2 ^ 64 ∧
        old0.length = 128 ∧ old1.length = 128 :=
      ⟨Or.inr rfl, rfl, rfl, by decide, hBnd2, hOld0Len, hOld1Len⟩
    refine Entails.trans (sep_pure_intro_l hPure) ?_
    sep_perm
  · intro rets
    dsimp only [keccak2_136_1fSingleFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.as64]
    simp only [← AtomSep.sepConj_assoc]
    refine sep_pure_elim_r fun hRetLen => ?_
    cases rets with
    | nil => simp at hRetLen
    | cons r0 tl =>
        cases tl with
        | cons _ _ => simp at hRetLen
        | nil =>
            have hSha2Len : sha2.length = 128 :=
              LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs.shake256List_length 128 _
            let s4 := updateBytes (updateBytes s3 27888 sha2) 17424 sha2
            have hL3' : s3.length = 29968 := hL3
            have hL3a : (updateBytes s3 27888 sha2).length = 29968 := by
              rw [updateBytes_length s3 sha2 27888 (by omega), hL3']
            have hL4 : s4.length = 29968 := by
              rw [updateBytes_length _ sha2 17424 (by omega), hL3a]
            have h4_sigCopy : (s4.drop 0x7330).take 32 = sigma := by
              dsimp only [s4]
              rw [updateBytes_drop_take_disjoint (by omega) (Or.inr (by omega)),
                  updateBytes_drop_take_disjoint (by omega) (Or.inr (by omega))]
              exact (h3_disj 0x7330 32 (Or.inr (by decide))).trans h2_sigCopy
            have h4_sha0 : (s4.drop 29792).take 128 = shake256List 128 (sigma ++ [0#8]) := by
              dsimp only [s4]
              rw [updateBytes_drop_take_disjoint (by omega) (Or.inr (by omega)),
                  updateBytes_drop_take_disjoint (by omega) (Or.inr (by omega))]
              exact (h3_disj 29792 128 (Or.inr (by decide))).trans h2_sha0
            have h4_sha1 : (s4.drop 29072).take 128 = shake256List 128 (sigma ++ [1#8]) := by
              dsimp only [s4]
              rw [updateBytes_drop_take_disjoint (by omega) (Or.inr (by omega)),
                  updateBytes_drop_take_disjoint (by omega) (Or.inr (by omega))]
              exact (h3_disj 29072 128 (Or.inr (by decide))).trans h2_sha1
            have h4_sha2 : (s4.drop 27888).take 128 = sha2 := by
              dsimp only [s4]
              rw [updateBytes_drop_take_disjoint (by omega) (Or.inr (by omega))]
              simpa [hSha2Len] using updateBytes_drop_take_self (bs := s3) (patch := sha2) (off := 27888) (by omega)
            have h4_pres : ∀ idx, ¬ noiseSWritten idx → s4[idx]? = stack0[idx]? := by
              intro idx hOut
              dsimp only [s4]
              have hN1 : idx < 17424 ∨ 17424 + sha2.length ≤ idx := by
                simp only [noiseSWritten, not_or, not_and, not_lt] at hOut; omega
              have hN0 : idx < 27888 ∨ 27888 + sha2.length ≤ idx := by
                simp only [noiseSWritten, not_or, not_and, not_lt] at hOut; omega
              rw [updateBytes_getElem?_outside (by omega) hN1,
                  updateBytes_getElem?_outside (by omega) hN0, h3_pres idx hOut, h2_pres idx hOut]
            let chunk0 : Nat → BitVec 128 := fun k => AsmCore.word128OfBytesLE s4 (16 * k)
            let sb0 : SymBuf := { base := base, len := 29968, chunk16 := some chunk0 }
            let ro := noiseSRoSymBufs envCtx zetaBase noiseSRoVal
            let bases := symBases (sb0 :: ro)
            have hRejoin : (ptsTo base .full (s3.take 10032) ∗
                ptsTo (base + 10064#64) .full ((s3.drop 10064).take 7360) ∗
                ptsTo (base + 17552#64) .full ((s3.drop 17552).take 10336) ∗
                ptsTo (base + 28016#64) .full ((s3.drop 28016).take 1714) ∗
                ptsTo (base + 29763#64) .full (s3.drop 29763) ∗
                genKpNoiseSRodataSep envCtx ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ F ∗
                ptsTo (base + 10032#64) .full (keccakSlicePairBytes (base + 29730#64) (sigma ++ [2#8]).length (base + 29730#64) (sigma ++ [2#8]).length) ∗
                ptsTo (base + 29730#64) .full (sigma ++ [2#8]) ∗
                ptsTo (base + 27888#64) .full sha2 ∗
                ptsTo (base + 17424#64) .full sha2) ⊢
                (interpBufMem arm64V4Arch.logic (.init base .full s4 :: noiseSRoCells envCtx zetaBase) ∗ F) := by
              rw [hM2Len, ← h3_desc, ← h3_m2, interpBufMem_arm64_init, interpBufMem_noiseSRoCells,
                ← ptsTo_call2_join hL3' hSha2Len]
              sep_perm
            refine Entails.trans (by sep_perm) (Entails.trans hRejoin ?_)
            have hSufEnv : ([r0].reverse ++ (b147PrefixSenv base).map (SymVal.eval (fun _ => base))) =
                (b147SufArgs r0).map (SymVal.eval bases) := rfl
            rw [hSufEnv]
            have hSufEmpty : (b147Ops.drop 11).map PromotedOp.orig = (b147Ops.drop 11).map PromotedOp.orig ++ [] := rfl
            rw [hSufEmpty]
            have hMatch0 : SymBufsMatch (sb0 :: ro) (.init base .full s4 :: noiseSRoCells envCtx zetaBase) :=
              MlKemV5BufSim.symBufsMatch_cons
                (by
                  refine ⟨s4, rfl, hL4, by dsimp [sb0]; omega, fun _ h => (by cases h),
                    fun _ _ h => (by cases h), fun _ _ h => (by cases h), ?_⟩
                  intro f k hCh _ hLt
                  cases hCh
                  dsimp only [sb0] at hLt
                  exact (leBytes128_eq_drop_take_word128 (bs := s4) (off := 16 * k) (by omega)).symm)
                (symBufsMatch_noiseSRo envCtx zetaBase)
            have hAllocaB : ∀ slot sv, noiseSAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
              intro slot sv hS; cases slot with
              | zero => simp [noiseSAllocaMap] at hS; subst hS; simp [SymVal.eval, bases, symBases, sb0, hAb0]
              | succ _ => simp [noiseSAllocaMap] at hS
            obtain ⟨e147, hStep147, hTerm147⟩ := b147Suf_step_ok envCtx base zetaBase chunk0 noiseSRoVal r0
            refine arm64WpFuncM_of_stepMlKemOpsFast (bases := bases) (symBases_agree _)
              (noiseSRoSymMap_sound hSym31 hSym32) hAllocaB hStep147 hMatch0 ?_
            intro m147 hMatch147
            simp only [evalPromotedOps]
            have hT147 : evalPromotedTerm (mlkemV5GenKp_l1.blocks[147]?.getD default).term
                (e147.map (SymVal.eval bases)) regs =
                .ret (.jump 148 ((b148InArgs chunk0 noiseSRoVal).map (SymVal.eval bases)) regs) := by
              have hTermEq : (mlkemV5GenKp_l1.blocks[147]?.getD default).term =
                  .br 148 [130, 127, 93, 160, 101, 158, 4, 156, 55, 44, 82, 74, 79, 0, 10, 30, 25,
                    70, 52, 41, 139, 19, 13, 136, 7, 133, 124, 3, 121, 110, 107] := rfl
              rw [hTermEq] at hTerm147 ⊢
              dsimp only [evalPromotedTerm] at hTerm147 ⊢
              rw [MlKemV5BufSim.envGetList_map_symVal, hTerm147]
            rw [hT147]; dsimp only [arm64WpFuncM, wpFuncM]
            -- Now b148 -> b149 -> b150 in pure Tier-1 BufReaches!
            have hBlk148 : mlkemV5GenKp_l1.blocks[148]? = some (mlkemV5GenKp_l1.blocks[148]?.getD default) := rfl
            have hBlk149 : mlkemV5GenKp_l1.blocks[149]? = some (mlkemV5GenKp_l1.blocks[149]?.getD default) := rfl
            obtain ⟨e148, hStep148, hTerm148⟩ := b148_step_ok envCtx base zetaBase chunk0 noiseSRoVal
            obtain ⟨e149, hStep149, hTerm149⟩ := b149_step_ok envCtx base zetaBase chunk0 noiseSRoVal
            have hReach : BufReaches (promoteFn mlkemV5GenKp_l1 (keptAllocaPlan 29968))
                envCtx.symAddr ab cfg.tlsBase
                (fun out m' => out = .jump 150 (b150InitArgs.map (SymVal.eval bases)) regs ∧
                  SymBufsMatch ({ sb0 with cache16 := b149OutCache16 chunk0 noiseSRoVal } :: ro) m')
                148 ((b148InArgs chunk0 noiseSRoVal).map (SymVal.eval bases)) regs m147 arm64BufRawSem := by
              refine bufReaches_keptAllocaPlan ?_
              have hT148 : (mlkemV5GenKp_l1.blocks[148]?.getD default).term =
                  .br 149 [52, 119, 174, 173, 11, 92, 88, 86, 171, 4, 100, 65, 90, 169, 78, 167,
                    141, 133, 125, 1, 159, 158, 157, 105, 74, 72, 61, 63, 54, 114, 29, 20, 76] := rfl
              have hT149 : (mlkemV5GenKp_l1.blocks[149]?.getD default).term =
                  .br 150 [84, 83, 82, 81, 80, 79, 78, 77, 76, 74, 73, 72, 71, 70, 44, 35, 26, 17,
                    60, 59, 58, 57, 56, 55, 54, 53, 52] := rfl
              have hBases147 : ∀ i sb, ({ sb0 with cache16 := b147OutCache16 chunk0 } :: ro)[i]? = some sb → sb.base = bases i := by
                intro i sb h; cases i with
                | zero => simp at h; subst h; rfl
                | succ n => exact symBases_agree (sb0 :: ro) (n + 1) sb h
              have hBases148 : ∀ i sb, ({ sb0 with cache16 := b148OutCache16 chunk0 noiseSRoVal } :: ro)[i]? = some sb → sb.base = bases i := by
                intro i sb h; cases i with
                | zero => simp at h; subst h; rfl
                | succ n => exact symBases_agree (sb0 :: ro) (n + 1) sb h
              refine bufReaches_br_of_stepMlKemOpsFast (bases := bases) hBlk148 hT148
                hBases147 (noiseSRoSymMap_sound hSym31 hSym32) hAllocaB hStep148 hMatch147 ?_
              rw [hT148] at hTerm148; dsimp only at hTerm148; rw [hTerm148]
              intro m148 hMatch148
              refine bufReaches_br_of_stepMlKemOpsFast (bases := bases) hBlk149 hT149
                hBases148 (noiseSRoSymMap_sound hSym31 hSym32) hAllocaB hStep149 hMatch148 ?_
              rw [hT149] at hTerm149; dsimp only at hTerm149; rw [hTerm149]
              intro m149 hMatch149
              exact .done _ _ _ _ ⟨rfl, hMatch149⟩
            refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_genKp_noiseS hReach ?_
              (fun _ _ _ hS => by cases hS.1)
            intro nb nvs nrs m5 ⟨hEq, hMatch5⟩; cases hEq
            obtain ⟨c0, rest5, rfl, hM0, hMRo⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hMatch5
            obtain ⟨s5, rfl, hL5, _, _, hC16, _, hCh16⟩ := hM0
            dsimp only [sb0] at hL5 hC16 hCh16
            have hRoCellsEq : rest5 = noiseSRoCells envCtx zetaBase :=
              symBufsMatch_noiseSRo_elim hMRo
            subst hRoCellsEq
            rw [interpBufMem_arm64_init, interpBufMem_noiseSRoCells, AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]
            have hCst5 : cbd2CstSlotsInStack s5 := by
              intro p hp
              simp only [cbd2CstTable, List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                exact (hC16 _ _ rfl).2.2
            have hChunkEq : ∀ (dstOff srcOff : Nat),
                lookupNat (b149OutCache16 chunk0 noiseSRoVal) dstOff = some (chunk0 (srcOff / 16)) →
                srcOff % 16 = 0 → srcOff + 16 ≤ 29968 →
                (s5.drop dstOff).take 16 = (s4.drop srcOff).take 16 := fun dstOff srcOff hLk hMod hLe => by
              have ⟨_, _, hSl⟩ := hC16 dstOff (chunk0 (srcOff / 16)) hLk
              rw [hSl, val_encodeLE_w128]
              have hMul : 16 * (srcOff / 16) = srcOff := by omega
              dsimp only [chunk0]; rw [hMul]
              exact leBytes128_eq_drop_take_word128 (by omega)
            have hCopy128 : ∀ (dstOff srcOff : Nat),
                srcOff % 16 = 0 → srcOff + 128 ≤ 29968 →
                (∀ j < 8, lookupNat (b149OutCache16 chunk0 noiseSRoVal) (dstOff + 16 * j) = some (chunk0 ((srcOff + 16 * j) / 16))) →
                (s5.drop dstOff).take 128 = (s4.drop srcOff).take 128 := fun dstOff srcOff hMod hLe hAll => by
              have hJ : ∀ j < 8, (s5.drop (dstOff + 16 * j)).take 16 = (s4.drop (srcOff + 16 * j)).take 16 :=
                fun j hj => hChunkEq _ _ (hAll j hj) (by omega) (by omega)
              have hStep : ∀ k ≤ 8, (s5.drop dstOff).take (16 * k) = (s4.drop srcOff).take (16 * k) := by
                intro k hk
                induction k with
                | zero => simp
                | succ n ih =>
                    rw [show 16 * (n + 1) = 16 * n + 16 by omega, drop_take_append, drop_take_append,
                      ih (by omega), hJ n (by omega)]
              exact hStep 8 (by decide)
            have hSha5 : ∀ c : Fin 3, (s5.drop (0x2730 + 128 * c.1)).take 128 =
                shake256List 128 (sigma ++ [BitVec.ofNat 8 c.1]) := by
              intro c; fin_cases c
              · rw [show 0x2730 + 128 * 0 = 10032 by decide]
                exact (hCopy128 10032 29792 (by decide) (by decide) (fun j hj => by
                  interval_cases j <;> rfl)).trans h4_sha0
              · rw [show 0x2730 + 128 * 1 = 10160 by decide]
                exact (hCopy128 10160 29072 (by decide) (by decide) (fun j hj => by
                  interval_cases j <;> rfl)).trans h4_sha1
              · rw [show 0x2730 + 128 * 2 = 10288 by decide]
                exact (hCopy128 10288 27888 (by decide) (by decide) (fun j hj => by
                  interval_cases j <;> rfl)).trans h4_sha2
            have hSigCopy5 : (s5.drop 0x7330).take 32 = sigma := by
              have hA : (s5.drop 0x7330).take 16 = (s4.drop 0x7330).take 16 := by
                have hM := hCh16 chunk0 1843 rfl (b149OutCache16_miss_outside (Or.inr (by decide)) (Or.inr (by decide))) (by decide)
                rw [hM, val_encodeLE_w128]; exact leBytes128_eq_drop_take_word128 (by omega)
              have hB : (s5.drop 0x7340).take 16 = (s4.drop 0x7340).take 16 := by
                have hM := hCh16 chunk0 1844 rfl (b149OutCache16_miss_outside (Or.inr (by decide)) (Or.inr (by decide))) (by decide)
                rw [hM, val_encodeLE_w128]; exact leBytes128_eq_drop_take_word128 (by omega)
              rw [show (32 : Nat) = 16 + 16 by rfl, drop_take_append, hA, hB, ← drop_take_append]
              exact h4_sigCopy
            have hPres5 : ∀ idx, ¬ noiseSWritten idx → s5[idx]? = stack0[idx]? := by
              intro idx hOut
              by_cases hLt : idx < 29968
              · have hMiss : lookupNat (b149OutCache16 chunk0 noiseSRoVal) (16 * (idx / 16)) = none := by
                  refine b149OutCache16_miss_outside ?_ ?_
                  · simp only [noiseSWritten, not_or, not_and, not_lt] at hOut; omega
                  · simp only [noiseSWritten, not_or, not_and, not_lt] at hOut; omega
                have hCh := hCh16 chunk0 (idx / 16) rfl hMiss (by omega)
                rw [val_encodeLE_w128, leBytes128_eq_drop_take_word128 (by omega)] at hCh
                exact (getElem?_eq_of_chunk16_eq hL5 hL4 hCh).trans (h4_pres idx hOut)
              · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
            have hBasesEq : bases = symBases ({ base := base, len := 29968 } :: noiseSRoSymBufs envCtx zetaBase noiseSRoVal) := by
              funext i; cases i <;> rfl
            rw [hBasesEq]
            exact hCont s5 hL5 hCst5 hSha5 hSigCopy5 hPres5

/-! ## 4. Part B1: Forward NTT Layer 4 (`b170`), Layer 2 (`b171..b172`), & Barrett (`b173..b175`) -/

private theorem vec128_buf_write_pair {bs : List (BitVec 8)}
    {v : Fin 32 → BitVec 128} {i : Nat} (hi : i < 16) {wLo wHi : BitVec 128}
    (hL : bs.length = 512)
    (hV : ∀ k : Fin 32, (bs.drop (16 * k.1)).take 16 = leBytes128 (v k)) :
    let bs' := updateBytes (updateBytes bs (32 * i) (leBytes128 wLo)) (32 * i + 16) (leBytes128 wHi)
    bs'.length = 512 ∧
    ∀ k : Fin 32, (bs'.drop (16 * k.1)).take 16 =
      leBytes128 (if k.1 = 2 * i then wLo else if k.1 = 2 * i + 1 then wHi else v k) := by
  intro bs'
  have hL16 : ∀ x : BitVec 128, (leBytes128 x).length = 16 := ProofLib.Core.V5.leBytes128_len_eq
  have hL1 : (updateBytes bs (32 * i) (leBytes128 wLo)).length = 512 := by
    rw [updateBytes_length bs _ (32 * i) (by rw [hL16]; omega), hL]
  have hL2 : bs'.length = 512 := by
    rw [updateBytes_length _ _ (32 * i + 16) (by rw [hL16]; omega), hL1]
  refine ⟨hL2, fun k => ?_⟩
  by_cases h0 : k.1 = 2 * i
  · simp only [h0, ↓reduceIte]
    dsimp only [bs']
    rw [show 16 * (2 * i) = 32 * i by omega,
        updateBytes_drop_take_disjoint (by rw [hL16]; omega) (Or.inl (by omega))]
    simpa [hL16] using updateBytes_drop_take_self (bs := bs) (patch := leBytes128 wLo) (off := 32 * i) (by rw [hL16]; omega)
  · by_cases h1 : k.1 = 2 * i + 1
    · simp only [h1, ↓reduceIte]
      dsimp only [bs']
      rw [show 16 * (2 * i + 1) = 32 * i + 16 by omega]
      simpa [hL16] using updateBytes_drop_take_self (bs := updateBytes bs (32 * i) (leBytes128 wLo))
        (patch := leBytes128 wHi) (off := 32 * i + 16) (by rw [hL16]; omega)
    · simp only [h0, h1, ↓reduceIte]
      dsimp only [bs']
      rw [updateBytes_drop_take_disjoint (by rw [hL16]; omega) (by rw [hL16]; omega),
          updateBytes_drop_take_disjoint (by rw [hL16]; omega) (by rw [hL16]; omega)]
      exact hV k

private def b170Ops : List Op := (mlkemV5GenKp_l1.blocks[170]?.getD default).ops
private def b171Ops : List Op := (mlkemV5GenKp_l1.blocks[171]?.getD default).ops
private def b172Ops : List Op := (mlkemV5GenKp_l1.blocks[172]?.getD default).ops
private def b173Ops : List Op := (mlkemV5GenKp_l1.blocks[173]?.getD default).ops
private def b174Ops : List Op := (mlkemV5GenKp_l1.blocks[174]?.getD default).ops
private def b175Ops : List Op := (mlkemV5GenKp_l1.blocks[175]?.getD default).ops

/-- Entry argument list to `b170` (`32` params) at Layer-4 iteration `i ∈ [0..15]`. -/
private def b170Args (base sHatC zetaBase shaC : BitVec 64) (cNext : BitVec 64) (i : Nat) : List Val :=
  [.int .w64 20159#64, .int .w64 sHatC, .int .w64 cNext, .int .w64 (sHatC + 16#64),
   .int .w64 (base + 17424#64), .int .w64 64855#64, .int .w64 1017#64, .int .w64 732#64,
   .int .w64 55004#64, .int .w64 (base + 30032#64), .int .w64 37463#64, .int .w64 zetaBase,
   .int .w64 24313#64, .int .w64 sHatC, .int .w64 608#64,
   .v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0x0d01#16),
   .int .w64 (sHatC + BitVec.ofNat 64 (32 * i + 16)),
   .v128 0x03020302030203020100010001000100#128,
   .int .w64 63994#64, .int .w64 18426#64, .int .w64 411#64, .int .w64 8859#64,
   .int .w64 26675#64, .int .w64 63965#64, .int .w64 62209#64, .int .w64 49373#64,
   .int .w64 (zetaBase + 128#64), .int .w64 (BitVec.ofNat 64 (4 * i)), .int .w64 shaC,
   .int .w64 21438#64, .int .w64 39294#64, .int .w64 8800#64]

private def b171Args (base sHatC zetaBase shaC : BitVec 64) (cNext : BitVec 64) : List Val :=
  [.int .w64 20159#64, .int .w64 sHatC, .int .w64 cNext, .int .w64 (sHatC + 16#64),
   .int .w64 (base + 17424#64), .int .w64 64855#64, .int .w64 1017#64, .int .w64 732#64,
   .int .w64 55004#64, .int .w64 (base + 30032#64),
   .v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xf301#16),
   .int .w64 37463#64, .int .w64 zetaBase, .int .w64 24313#64, .int .w64 sHatC, .int .w64 608#64,
   .v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0x0d01#16),
   .int .w64 63994#64, .int .w64 18426#64, .int .w64 411#64, .int .w64 8859#64,
   .int .w64 26675#64, .int .w64 63965#64, .int .w64 62209#64, .int .w64 49373#64,
   .int .w64 (zetaBase + 128#64), .int .w64 shaC,
   .int .w64 21438#64, .int .w64 39294#64, .int .w64 8800#64]

private def b172Args (base sHatC zetaBase shaC : BitVec 64) (cNext : BitVec 64) (i : Nat) : List Val :=
  [.int .w64 20159#64, .int .w64 sHatC, .int .w64 cNext, .int .w64 (sHatC + 16#64),
   .int .w64 (base + 17424#64), .int .w64 64855#64, .int .w64 1017#64, .int .w64 732#64,
   .int .w64 55004#64, .int .w64 (base + 30032#64),
   .v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xf301#16),
   .int .w64 37463#64, .int .w64 zetaBase, .int .w64 24313#64, .int .w64 sHatC, .int .w64 608#64,
   .v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0x0d01#16),
   .int .w64 (BitVec.ofNat 64 (32 * i)),
   .v128 0x07060706030203020504050401000100#128,
   .int .w64 63994#64, .int .w64 18426#64, .int .w64 411#64, .int .w64 8859#64,
   .int .w64 26675#64, .int .w64 63965#64, .int .w64 62209#64, .int .w64 49373#64,
   .int .w64 (zetaBase + 128#64), .int .w64 (zetaBase + BitVec.ofNat 64 (128 + 8 * i)),
   .int .w64 shaC, .int .w64 21438#64, .int .w64 39294#64, .int .w64 8800#64]

private def b173Args (base sHatC zetaBase shaC : BitVec 64) (cNext : BitVec 64) : List Val :=
  [.int .w64 20159#64, .int .w64 sHatC, .int .w64 cNext, .int .w64 (sHatC + 16#64),
   .int .w64 (base + 17424#64), .int .w64 64855#64, .int .w64 1017#64, .int .w64 732#64,
   .int .w64 55004#64, .int .w64 (base + 30032#64), .int .w64 37463#64, .int .w64 zetaBase,
   .int .w64 24313#64, .int .w64 sHatC, .int .w64 608#64,
   .int .w64 63994#64, .int .w64 18426#64, .int .w64 411#64, .int .w64 8859#64,
   .int .w64 26675#64, .int .w64 63965#64, .int .w64 62209#64, .int .w64 49373#64,
   .int .w64 (zetaBase + 128#64), .int .w64 shaC,
   .int .w64 21438#64, .int .w64 39294#64, .int .w64 8800#64]

private def b150ArgsVals (base sHatC zetaBase shaC : BitVec 64) (cVal : BitVec 64) : List Val :=
  [.int .w64 20159#64, .int .w64 cVal, .int .w64 (sHatC + 16#64), .int .w64 (base + 17424#64),
   .int .w64 64855#64, .int .w64 1017#64, .int .w64 732#64, .int .w64 55004#64,
   .int .w64 (base + 30032#64), .int .w64 37463#64, .int .w64 zetaBase, .int .w64 24313#64,
   .int .w64 sHatC, .int .w64 608#64, .int .w64 63994#64, .int .w64 18426#64, .int .w64 411#64,
   .int .w64 8859#64, .int .w64 26675#64, .int .w64 63965#64, .int .w64 62209#64,
   .int .w64 49373#64, .int .w64 (zetaBase + 128#64), .int .w64 shaC,
   .int .w64 21438#64, .int .w64 39294#64, .int .w64 8800#64]

private theorem bvInsertBits_64_64_eq_simdIns64 (a b : BitVec 128) :
    ProofLib.V4.bvInsertBits 64 64 a b =
      LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns64 a 1
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 b 0) := by
  simp only [ProofLib.V4.bvInsertBits, LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns64,
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64,
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64]
  bv_solve

/-- Pure `BufFuncMReaches` running on empty `BufMem` frames directly onto any `BufMem` `m0`
    and composes with `FuncM.bind`. -/
private theorem bufFuncMReaches_bind_from_nil {α β : Type} {raw : BufRawSem}
    {m0 : BufMem} {prog : FuncM α} {f : α → FuncM β} {Q : α → Prop} {R : β → BufMem → Prop}
    (h1 : BufFuncMReaches [] prog (fun a _ => Q a) raw)
    (h2 : ∀ a, Q a → BufFuncMReaches m0 (f a) R raw) :
    BufFuncMReaches m0 (prog.bind f) R raw := by
  generalize hm : ([] : BufMem) = m at h1
  generalize hQ0 : (fun a (_ : BufMem) => Q a) = Q0 at h1
  induction h1 with
  | ret hQ => subst hm; subst hQ0; exact h2 _ hQ
  | assert hC _ ih => exact .assert hC (ih hm hQ0)
  | undef _ ih => exact .undef (fun v hv => ih v hv hm hQ0)
  | isaRaw hTbl _ ih => exact .isaRaw hTbl (fun outs hR hLen => ih outs hR hLen hm hQ0)
  | load_at hGet _ _ => subst hm; simp at hGet
  | load_uninit_at hGet _ _ _ _ => subst hm; simp at hGet
  | store_at hGet _ _ => subst hm; simp at hGet

/-- Step a memory-free chunk of `ops` via `stepMlKemOpsFast ... [] = some (senv', [])`
    over ANY concrete `BufMem` `m`. -/
private theorem bufFuncMReaches_of_stepMlKemOpsFast_pure {α : Type}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {ops : List Op} {rest : List PromotedOp} {senv senv' : List SymVal}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop} {m : BufMem}
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepMlKemOpsFast symMap allocaMap ops senv [] = some (senv', []))
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (senv'.map (SymVal.eval bases)) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (ops.map .orig ++ rest) (senv.map (SymVal.eval bases)) regs k) Q arm64BufRawSem := by
  rw [MlKemV5BufSim.evalPromotedOps_append_bind]
  refine bufFuncMReaches_bind_from_nil
    (Q := fun p => p.1 = senv'.map (SymVal.eval bases) ∧ p.2 = regs) ?_
    (fun p ⟨h1, h2⟩ => by rw [h1, h2]; exact hCont)
  have hNil := MlKemV5BufSim.bufFuncMReaches_of_stepMlKemOpsFast (tls := tls) (m := []) (rest := [])
    (k := fun e r => .ret (e, r))
    (Q := fun p _ => p.1 = senv'.map (SymVal.eval bases) ∧ p.2 = regs)
    (bases := bases) (fun _ _ h => by simp at h) hSym hAlloca hStep MlKemV5BufSim.symBufsMatch_nil
    (fun _ _ => .ret ⟨rfl, rfl⟩)
  simpa only [List.append_nil] using hNil

private def b170MidStep (base sHatC zetaBase shaC cNext : BitVec 64) (i : Nat)
    (vLo vHi : BitVec 128) (z32 : BitVec 32) : Option (List SymVal × List SymBuf) :=
  let senvPre : List SymVal :=
    [.val (.int .w32 z32),
     .val (.int .w64 (zetaBase + BitVec.ofNat 64 (4 * i) + 64#64)),
     .val (.int .w64 64#64),
     .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xf301#16)),
     .val (.int .w64 (zetaBase + BitVec.ofNat 64 (4 * i))),
     .val (.v128 vHi),
     .val (.int .w64 (sHatC + BitVec.ofNat 64 (32 * i + 16) + 18446744073709551600#64 + 16#64)),
     .val (.int .w64 16#64),
     .val (.v128 vLo),
     .val (.int .w64 (sHatC + BitVec.ofNat 64 (32 * i + 16) + 18446744073709551600#64)),
     .val (.int .w64 18446744073709551600#64)] ++
    (b170Args base sHatC zetaBase shaC cNext i).reverse.map .val
  stepMlKemOpsFast (fun _ => none) (fun _ => none) ((b170Ops.drop 11).take 25) senvPre []

private theorem b170MidStep_ok (base sHatC zetaBase shaC cNext : BitVec 64) (i : Nat)
    (vLo vHi : BitVec 128) (z32 : BitVec 32) :
    let a := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdZip1_2d vLo vHi
    let bVec := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdZip2_2d vLo vHi
    let zVec := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTbl16b
      (z32.zeroExtend 128) 0x03020302030203020100010001000100#128
    let t := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h bVec zVec) 1)
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h
            (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h bVec
              (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xf301#16)) zVec)
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0x0d01#16)) 1)
    let a' := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h t a
    let b' := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h a t
    ∃ e, b170MidStep base sHatC zetaBase shaC cNext i vLo vHi z32 = some (e, []) ∧
      e.length = 68 ∧
      e[1]? = some (.val (.v128 (ProofLib.V4.bvInsertBits 64 64 (a' ||| a') b'))) ∧
      e[0]? = some (.val (.v128 (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdZip2_2d a' b'))) ∧
      e[17]? = some (.val (.bool ((BitVec.ofNat 64 (4 * i) + 4#64 - 64#64) == 0#64))) ∧
      e[22]? = some (.val (.int .w64 (BitVec.ofNat 64 (4 * i) + 4#64))) ∧
      e[28]? = some (.val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xf301#16))) ∧
      e.drop 36 = (b170Args base sHatC zetaBase shaC cNext i).reverse.map .val := by
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Pure NEON butterfly core of `b172` (`ops[7..21]`) for symbolic `vLo, vHi, z64`! -/
private def b172MidStep (base sHatC zetaBase shaC cNext : BitVec 64) (i : Nat)
    (vLo vHi : BitVec 128) (z64 : BitVec 64) : Option (List SymVal × List SymBuf) :=
  let senvPre : List SymVal :=
    [.val (.int .w64 z64),
     .val (.int .w64 (zetaBase + BitVec.ofNat 64 (128 + 8 * i) + 8#64)),
     .val (.int .w64 8#64),
     .val (.v128 vHi),
     .val (.int .w64 (sHatC + 16#64 + BitVec.ofNat 64 (32 * i))),
     .val (.v128 vLo),
     .val (.int .w64 (sHatC + BitVec.ofNat 64 (32 * i)))] ++
    (b172Args base sHatC zetaBase shaC cNext i).reverse.map .val
  stepMlKemOpsFast (fun _ => none) (fun _ => none) ((b172Ops.drop 7).take 15) senvPre []

private theorem b172MidStep_ok (base sHatC zetaBase shaC cNext : BitVec 64) (i : Nat)
    (vLo vHi : BitVec 128) (z64 : BitVec 64) :
    let a := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn1_4s vLo vHi
    let bVec := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn2_4s vLo vHi
    let zVec := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTbl16b
      (z64.zeroExtend 128) 0x07060706030203020504050401000100#128
    let t := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h bVec zVec) 1)
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h
            (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h bVec
              (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xf301#16)) zVec)
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0x0d01#16)) 1)
    let b' := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h a t
    let a' := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h t a
    ∃ e, b172MidStep base sHatC zetaBase shaC cNext i vLo vHi z64 = some (e, []) ∧
      e.length = 55 ∧
      e[1]? = some (.val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn1_4s a' b'))) ∧
      e[0]? = some (.val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn2_4s a' b'))) ∧
      e[16]? = some (.val (.int .w64 (zetaBase + BitVec.ofNat 64 (128 + 8 * i) + 8#64))) ∧
      e.drop 22 = (b172Args base sHatC zetaBase shaC cNext i).reverse.map .val := by
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem envGet_map_symEval {e : List SymVal} {bases : Nat → BitVec 64} {i : Nat} {sv : SymVal}
    (h : e[i]? = some sv) : envGet (e.map (SymVal.eval bases)) i = sv.eval bases := by
  simp [envGet, h]

private theorem envGet_drop_ge {e : List SymVal} {bases : Nat → BitVec 64} {d k : Nat} {tail : List Val}
    (hDrop : e.drop d = tail.map .val) (hk : d ≤ k) :
    envGet (e.map (SymVal.eval bases)) k = envGet tail (k - d) := by
  have hget : (e.map (SymVal.eval bases))[k]? = tail[k - d]? := by
    have hk' : d + (k - d) = k := by omega
    rw [← hk', ← List.getElem?_drop, ← List.map_drop, hDrop, List.map_map]
    simp [Function.comp_def, SymVal.eval]
  simp [envGet, hget]

private theorem bufMem_replaceAt_append_left (l1 l2 : BufMem) (idx : Nat) (cs : List BufCell)
    (hLt : idx < l1.length) :
    ProofLib.Core.V5.BufMem.replaceAt (l1 ++ l2) idx cs =
      ProofLib.Core.V5.BufMem.replaceAt l1 idx cs ++ l2 := by
  induction l1 generalizing idx with
  | nil => simp at hLt
  | cons a tl ih =>
      cases idx with
      | zero => simp [ProofLib.Core.V5.BufMem.replaceAt_zero, List.append_assoc]
      | succ n =>
          simp only [List.cons_append, ProofLib.Core.V5.BufMem.replaceAt_succ,
            ih n (by simp at hLt; omega)]

/-- Frame any trailing `BufMem` `fr` onto `BufFuncMReaches`. -/
private theorem bufFuncMReaches_frame_right {α : Type} {raw : BufRawSem}
    {m fr : BufMem} {prog : FuncM α} {Q : α → BufMem → Prop}
    (h : BufFuncMReaches m prog Q raw) :
    BufFuncMReaches (m ++ fr) prog (fun a m' => ∃ m1, m' = m1 ++ fr ∧ Q a m1) raw := by
  induction h with
  | ret hQ => exact .ret ⟨_, rfl, hQ⟩
  | assert hC _ ih => exact .assert hC ih
  | undef _ ih => exact .undef (fun v hv => ih v hv)
  | isaRaw hTbl _ ih => exact .isaRaw hTbl (fun outs hR hLen => ih outs hR hLen)
  | load_at hGet hRead _ ih =>
      have hLt := (List.getElem?_eq_some_iff.mp hGet).1
      exact .load_at (by rw [List.getElem?_append_left hLt]; exact hGet) hRead ih
  | load_uninit_at hGet hAddr hLen hRange _ ih =>
      have hLt := (List.getElem?_eq_some_iff.mp hGet).1
      refine .load_uninit_at (by rw [List.getElem?_append_left hLt]; exact hGet)
        hAddr hLen hRange (fun bs hBs => ?_)
      rw [bufMem_replaceAt_append_left _ fr _ _ hLt]
      exact ih bs hBs
  | store_at hGet hWrite _ ih =>
      have hLt := (List.getElem?_eq_some_iff.mp hGet).1
      refine .store_at (by rw [List.getElem?_append_left hLt]; exact hGet) hWrite ?_
      rw [bufMem_replaceAt_append_left _ fr _ _ hLt]
      exact ih

/-- Frame any trailing `BufMem` `fr` onto `BufReaches`. -/
private theorem bufReaches_frame_right {raw : BufRawSem} {pfn : PromotedFn}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {b : BlockId} {vs : List Val} {rs : RegEnv}
    {m fr : BufMem}
    (h : BufReaches pfn symAddr ab tls Stop b vs rs m raw) :
    BufReaches pfn symAddr ab tls (fun out m' => ∃ m1, m' = m1 ++ fr ∧ Stop out m1) b vs rs (m ++ fr) raw := by
  induction h with
  | done b vs rs m hStop => exact .done b vs rs (m ++ fr) ⟨m, rfl, hStop⟩
  | stepMid b vs rs m _ hStep hRet _ ih =>
      refine .stepMid b vs rs (m ++ fr) _ (bufFuncMReaches_frame_right hStep)
        (fun vals nrs m' h => by rcases h with ⟨m1, hm', hP⟩; subst hm'; exact ⟨m1, rfl, hRet vals nrs m1 hP⟩)
        (fun nb nvs nrs m' h => by rcases h with ⟨m1, hm', hP⟩; subst hm'; exact ih nb nvs nrs m1 hP)

/-- Sequential composition of `BufReaches` regions. -/
private theorem bufReaches_bind {raw : BufRawSem} {pfn : PromotedFn}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop₁ Stop₂ : StepOutcome → BufMem → Prop} {b : BlockId} {vs : List Val} {rs : RegEnv}
    {m : BufMem}
    (h1 : BufReaches pfn symAddr ab tls Stop₁ b vs rs m raw)
    (hJump : ∀ nb nvs nrs m', Stop₁ (.jump nb nvs nrs) m' →
      BufReaches pfn symAddr ab tls Stop₂ nb nvs nrs m' raw)
    (hRet : ∀ vals nrs m', Stop₁ (.ret vals nrs) m' → Stop₂ (.ret vals nrs) m') :
    BufReaches pfn symAddr ab tls Stop₂ b vs rs m raw := by
  induction h1 with
  | done b vs rs m hS => exact hJump b vs rs m hS
  | stepMid b vs rs m _ hStep hR _ ih =>
      exact .stepMid b vs rs m _ hStep (fun vals nrs m1 hP => hRet vals nrs m1 (hR vals nrs m1 hP)) ih

private theorem envGet_cons_zero (x : Val) (xs : List Val) : envGet (x :: xs) 0 = x := rfl
private theorem envGet_cons_succ (x : Val) (xs : List Val) (n : Nat) :
    envGet (x :: xs) (n + 1) = envGet xs n := rfl

private theorem lookupNat_none_of_lt {l : List (Nat × BitVec 128)} {bound x : Nat}
    (hAll : l.all (fun p => decide (p.1 < bound)) = true) (hx : bound ≤ x) :
    lookupNat l x = none := by
  induction l with
  | nil => rfl
  | cons p tl ih =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hAll
      have hne : p.1.beq x = false := by
        cases h : p.1.beq x
        · rfl
        · exfalso; have := Nat.eq_of_beq_eq_true h; omega
      simp only [lookupNat, hne, Bool.false_eq_true, ↓reduceIte]
      exact ih hAll.2

private theorem bv64_add_16_sub_16 (x : BitVec 64) (n : Nat) :
    x + BitVec.ofNat 64 (n + 16) + 18446744073709551600#64 = x + BitVec.ofNat 64 n := by
  have h16 : (BitVec.ofNat 64 16 : BitVec 64) + 18446744073709551600#64 = 0#64 := by decide
  rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc, h16, BitVec.add_zero]

private theorem bv64_add_16_32 (x : BitVec 64) (i : Nat) :
    x + BitVec.ofNat 64 (32 * i + 16) + 32#64 = x + BitVec.ofNat 64 (32 * (i + 1) + 16) := by
  rw [BitVec.add_assoc]; congr 1
  rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

private theorem bv64_4i_add_4 (i : Nat) :
    BitVec.ofNat 64 (4 * i) + 4#64 = BitVec.ofNat 64 (4 * (i + 1)) := by
  rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

private theorem bv64_32i_add_32 (i : Nat) :
    BitVec.ofNat 64 (32 * i) + 32#64 = BitVec.ofNat 64 (32 * (i + 1)) := by
  rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

private theorem bv64_128_8i_add_8 (x : BitVec 64) (i : Nat) :
    x + BitVec.ofNat 64 (128 + 8 * i) + 8#64 = x + BitVec.ofNat 64 (128 + 8 * (i + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

private theorem bv64_sub_64_eq_zero_iff {i : Nat} (hi : i < 16) :
    ((BitVec.ofNat 64 (4 * i) + 4#64 - 64#64) == 0#64) = (i == 15) := by
  rw [bv64_4i_add_4]
  have hMod : (BitVec.ofNat 64 (4 * (i + 1)) - 64#64 == 0#64) = (BitVec.ofNat 64 (4 * (i + 1)) == 64#64) := by
    bv_solve
  rw [hMod]
  by_cases h15 : i = 15
  · subst h15; decide
  · have hNe : (BitVec.ofNat 64 (4 * (i + 1)) == 64#64) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro hEq
      have hN := congrArg BitVec.toNat hEq
      simp only [BitVec.toNat_ofNat] at hN
      omega
    have hNe2 : (i == 15) = false := by simp [h15]
    rw [hNe, hNe2]

private theorem bv64_sub_512_eq_zero_iff {i : Nat} (hi : i < 16) :
    ((BitVec.ofNat 64 (32 * i) + 32#64 - 512#64) == 0#64) = (i == 15) := by
  rw [bv64_32i_add_32]
  have hMod : (BitVec.ofNat 64 (32 * (i + 1)) - 512#64 == 0#64) = (BitVec.ofNat 64 (32 * (i + 1)) == 512#64) := by
    bv_solve
  rw [hMod]
  by_cases h15 : i = 15
  · subst h15; decide
  · have hNe : (BitVec.ofNat 64 (32 * (i + 1)) == 512#64) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro hEq
      have hN := congrArg BitVec.toNat hEq
      simp only [BitVec.toNat_ofNat] at hN
      omega
    have hNe2 : (i == 15) = false := by simp [h15]
    rw [hNe, hNe2]

/-- Step all `16` iterations of `b170` (Layer 4 NTT) over `[sHatC (512 B), zetaAtom (256 B)]`,
    transforming `v` into `FromSeedPolyBase.vecStage4 v` and handing off to `b171`. -/
private theorem b170_loop_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base sHatC zetaBase shaC cNext : BitVec 64}
    {v0 : Fin 32 → BitVec 128} :
    ∀ (rem : Nat) (i : Nat) (hSum : i + rem = 16) (hPos : 0 < rem)
      (bs : List (BitVec 8)) (hL : bs.length = 512)
      (hV : ∀ k : Fin 32, (bs.drop (16 * k.1)).take 16 =
        leBytes128 (if k.1 < 2 * i then FromSeedPolyBase.vecStage4 v0 k else v0 k))
      (_hCont : ∀ bs', bs'.length = 512 →
        (∀ k : Fin 32, (bs'.drop (16 * k.1)).take 16 = leBytes128 (FromSeedPolyBase.vecStage4 v0 k)) →
        BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 171
          (b171Args base sHatC zetaBase shaC cNext) rs
          [.init sHatC .full bs', .init zetaBase .discarded zetaAtom.bytes] arm64BufRawSem),
      BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 170
        (b170Args base sHatC zetaBase shaC cNext i) rs
        [.init sHatC .full bs, .init zetaBase .discarded zetaAtom.bytes] arm64BufRawSem
  | 0, _, _, hPos, _, _, _, _ => by omega
  | rem + 1, i, hSum, _, bs, hL, hV, hCont => by
      have hi : i < 16 := by omega
      have hBlk170 : mlkemV5GenKp_l1.blocks[170]? = some (mlkemV5GenKp_l1.blocks[170]?.getD default) := rfl
      have hTerm170 : (mlkemV5GenKp_l1.blocks[170]?.getD default).term =
          .condBr 0 170 [74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 1,
            57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 29, 46, 45, 44, 43]
          171 [74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 35, 64, 63, 62, 61, 60, 59, 56, 55,
            54, 53, 52, 51, 50, 49, 48, 46, 45, 44, 43] := rfl
      let vLo := v0 ⟨2 * i, by omega⟩
      let vHi := v0 ⟨2 * i + 1, by omega⟩
      let z32 := AsmCore.word32OfBytesLE zetaAtom.bytes (64 + 4 * i)
      let wLo := FromSeedPolyBase.vecStage4 v0 ⟨2 * i, by omega⟩
      let wHi := FromSeedPolyBase.vecStage4 v0 ⟨2 * i + 1, by omega⟩
      let bs' := updateBytes (updateBytes bs (32 * i) (leBytes128 wLo)) (32 * i + 16) (leBytes128 wHi)
      have hStep : BufFuncMReaches [.init sHatC .full bs, .init zetaBase .discarded zetaAtom.bytes]
          (evalPromotedBlockStep (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls 170
            (b170Args base sHatC zetaBase shaC cNext i) rs)
          (fun out m' =>
            m' = [.init sHatC .full bs', .init zetaBase .discarded zetaAtom.bytes] ∧
            out = if rem == 0 then .jump 171 (b171Args base sHatC zetaBase shaC cNext) rs
                  else .jump 170 (b170Args base sHatC zetaBase shaC cNext (i + 1)) rs)
          arm64BufRawSem := by
        rw [ProofLib.Core.V5.evalPromotedBlockStep_of_eq mlkemV5GenKp_l1 Mem2RegPlan.empty symAddr ab tls 170 hBlk170]
        change BufFuncMReaches _ (evalPromotedOps symAddr ab tls (b170Ops.map .orig) _ rs _) _ _
        have hOpsSplit : b170Ops.map PromotedOp.orig =
            (b170Ops.take 2).map .orig ++ .orig (.load .w128 0) ::
            (b170Ops.drop 3 |>.take 2).map .orig ++ .orig (.load .w128 0) ::
            (b170Ops.drop 6 |>.take 4).map .orig ++ .orig (.load .w32 0) ::
            ((b170Ops.drop 11 |>.take 25).map .orig ++
             ((b170Ops.drop 36 |>.take 2).map .orig ++ .orig (.store .w128 0 3) ::
              (b170Ops.drop 39 |>.take 2).map .orig ++ .orig (.store .w128 0 4) ::
              (b170Ops.drop 42).map .orig)) := rfl
        rw [hOpsSplit]
        simp only [List.append_assoc, List.cons_append, b170Ops, b170Args, List.reverse]
        have hAddrLo : sHatC + BitVec.ofNat 64 (32 * i + 16) + 18446744073709551600#64 =
            sHatC + BitVec.ofNat 64 (32 * i) := bv64_add_16_sub_16 sHatC (32 * i)
        have hReadLo : (BufCell.init sHatC .full bs).read
            (sHatC + BitVec.ofNat 64 (32 * i + 16) + 18446744073709551600#64) .w128 = some (.v128 vLo) := by
          rw [hAddrLo, BufCell.read_init_at sHatC .full bs (32 * i) .w128 (by omega) (by simp [MemW.bytes]; omega)]
          have hv := hV ⟨2 * i, by omega⟩
          simp only [show ¬ (2 * i < 2 * i) by omega, ↓reduceIte, show 16 * (2 * i) = 32 * i by omega] at hv
          rw [hv, ProofLib.Core.V5.val_decodeLE_leBytes128]
        refine BufFuncMReachesAux.load_at (idx := 0) rfl hReadLo ?_
        have hAddrHi : sHatC + BitVec.ofNat 64 (32 * i + 16) + 18446744073709551600#64 + 16#64 =
            sHatC + BitVec.ofNat 64 (32 * i + 16) := by
          rw [hAddrLo, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hReadHi : (BufCell.init sHatC .full bs).read
            (sHatC + BitVec.ofNat 64 (32 * i + 16) + 18446744073709551600#64 + 16#64) .w128 = some (.v128 vHi) := by
          rw [hAddrHi, BufCell.read_init_at sHatC .full bs (32 * i + 16) .w128 (by omega) (by simp [MemW.bytes]; omega)]
          have hv := hV ⟨2 * i + 1, by omega⟩
          simp only [show ¬ (2 * i + 1 < 2 * i) by omega, ↓reduceIte, show 16 * (2 * i + 1) = 32 * i + 16 by omega] at hv
          rw [hv, ProofLib.Core.V5.val_decodeLE_leBytes128]
        refine BufFuncMReachesAux.load_at (idx := 0) rfl hReadHi ?_
        have hRaw5153 := evalMlKemRaw_sound 5153 [.int .w64 62209#64]
          [.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xf301#16)] rfl
        rcases hRaw5153 with ⟨eff, timing, retTys, hTbl, hRel⟩
        refine BufFuncMReachesAux.isaRaw hTbl (fun outs' hR _ => ?_)
        rcases hR with ⟨c, hRc⟩
        rw [hRel c outs' hRc]
        have hAddrZ : zetaBase + BitVec.ofNat 64 (4 * i) + 64#64 =
            zetaBase + BitVec.ofNat 64 (64 + 4 * i) := by
          rw [BitVec.add_assoc, show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl,
              BitVec.add_comm (BitVec.ofNat 64 (4 * i)), ← BitVec.ofNat_add]
        have hReadZ : (BufCell.init zetaBase .discarded zetaAtom.bytes).read
            (zetaBase + BitVec.ofNat 64 (4 * i) + 64#64) .w32 = some (.int .w32 z32) := by
          rw [hAddrZ]
          exact BufCell.read_init_w32 zetaBase .discarded zetaAtom.bytes (64 + 4 * i)
            (by rw [FromSeedDefs.zetaAtom_bytes_len]; decide)
            (by rw [FromSeedDefs.zetaAtom_bytes_len]; omega)
        refine BufFuncMReachesAux.load_at (idx := 1) rfl hReadZ ?_
        obtain ⟨eMid, hMid, _, hOutLo, hOutHi, hFlagZ, hI4Next, hDupF301, hDropMid⟩ :=
          b170MidStep_ok base sHatC zetaBase shaC cNext i vLo vHi z32
        have hPairEq :
            (let a := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdZip1_2d vLo vHi
             let bVec := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdZip2_2d vLo vHi
             let zVec := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTbl16b
               (z32.zeroExtend 128) 0x03020302030203020100010001000100#128
             let t := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h
               (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h
                 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h bVec zVec) 1)
               (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h
                 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
                   (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h
                     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h bVec
                       (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xf301#16)) zVec)
                   (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0x0d01#16)) 1)
             let a' := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h t a
             let b' := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h a t
             (ProofLib.V4.bvInsertBits 64 64 (a' ||| a') b',
              LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdZip2_2d a' b')) = (wLo, wHi) := by
          dsimp only
          rw [BitVec.or_self, bvInsertBits_64_64_eq_simdIns64]
          exact (FromSeedPolyBase.nttLayer4_neon_eq hi vLo vHi).trans (FromSeedNttPure.vecStage4_pair_eq v0 hi)
        have hWLo : eMid[1]? = some (.val (.v128 wLo)) := by
          have h1 : _ = wLo := congrArg Prod.fst hPairEq
          rw [hOutLo]; exact congrArg (fun x => some (SymVal.val (Val.v128 x))) h1
        have hWHi : eMid[0]? = some (.val (.v128 wHi)) := by
          have h2 : _ = wHi := congrArg Prod.snd hPairEq
          rw [hOutHi]; exact congrArg (fun x => some (SymVal.val (Val.v128 x))) h2
        refine bufFuncMReaches_of_stepMlKemOpsFast_pure (bases := fun _ => 0#64)
          (fun _ _ h => by cases h) (fun _ _ h => by cases h) hMid ?_
        let eM := eMid.map (SymVal.eval (fun _ => 0#64))
        have hEm0 : envGet eM 0 = .v128 wHi := envGet_map_symEval hWHi
        have hEm1 : envGet eM 1 = .v128 wLo := envGet_map_symEval hWLo
        have hEm17 : envGet eM 17 = .bool ((BitVec.ofNat 64 (4 * i) + 4#64 - 64#64) == 0#64) :=
          envGet_map_symEval hFlagZ
        have hEm22 : envGet eM 22 = .int .w64 (BitVec.ofNat 64 (4 * i) + 4#64) :=
          envGet_map_symEval hI4Next
        have hEm28 : envGet eM 28 = .v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xf301#16) :=
          envGet_map_symEval hDupF301
        have hEmDrop : ∀ k, 36 ≤ k → envGet eM k = envGet (b170Args base sHatC zetaBase shaC cNext i).reverse (k - 36) :=
          fun k hk => envGet_drop_ge hDropMid hk
        change BufFuncMReaches _ (evalPromotedOps symAddr ab tls
            [.orig (.pure (.const .w64 18446744073709551600#64) []),
             .orig (.pure (.bin .add .w64) [52, 0]), .orig (.store .w128 0 3),
             .orig (.pure (.const .w64 16#64) []), .orig (.pure (.bin .add .w64) [1, 0]),
             .orig (.store .w128 0 4), .orig (.pure (.const .w64 32#64) []),
             .orig (.pure (.bin .add .w64) [56, 0]), .orig (.pure .boolNot [23])] eM rs _) _ _
        simp only [evalPromotedOps, evalCorePureOp, envGetList, List.map, argAt,
          envGet_cons_zero, envGet_cons_succ, hEmDrop 51 (by decide), hEm1, hEm0, hEm17,
          b170Args, List.reverse, List.reverseAux, Val.asInt, ↓reduceDIte, evalBinOp, Val.asBool]
        have hWriteLo : (BufCell.init sHatC .full bs).write
            (sHatC + BitVec.ofNat 64 (32 * i + 16) + 18446744073709551600#64) .w128 (.v128 wLo) =
            some [.init sHatC .full (updateBytes bs (32 * i) (leBytes128 wLo))] := by
          rw [hAddrLo, BufCell.write_init_at sHatC bs (32 * i) .w128 (.v128 wLo)
            (by omega) (by simp [MemW.bytes]; omega)]
          simp [val_encodeLE_w128]
        refine BufFuncMReachesAux.store_at (idx := 0) rfl hWriteLo ?_
        dsimp only [ProofLib.Core.V5.BufMem.replaceAt_singleton_zero]
        have hLenLo : (updateBytes bs (32 * i) (leBytes128 wLo)).length = 512 := by
          rw [updateBytes_length _ _ _ (by rw [ProofLib.Core.V5.leBytes128_len_eq]; omega), hL]
        have hWriteHi : (BufCell.init sHatC .full (updateBytes bs (32 * i) (leBytes128 wLo))).write
            (sHatC + BitVec.ofNat 64 (32 * i + 16) + 18446744073709551600#64 + 16#64) .w128 (.v128 wHi) =
            some [.init sHatC .full bs'] := by
          rw [hAddrHi, BufCell.write_init_at sHatC _ (32 * i + 16) .w128 (.v128 wHi)
            (by omega) (by simp [MemW.bytes]; omega)]
          simp [val_encodeLE_w128, bs']
        refine BufFuncMReachesAux.store_at (idx := 0) rfl hWriteHi ?_
        dsimp only [ProofLib.Core.V5.BufMem.replaceAt_singleton_zero]
        rw [hTerm170]
        dsimp only [evalPromotedTerm, envGet_cons_zero, envGet_cons_succ, Val.asBool]
        rw [bv64_sub_64_eq_zero_iff hi]
        cases rem with
        | zero =>
            have h15 : i = 15 := by omega
            subst h15
            simp only [beq_self_eq_true, Bool.not_true, ↓reduceIte, envGetList, List.map,
              envGet_cons_zero, envGet_cons_succ, hEm28,
              hEmDrop 67 (by decide), hEmDrop 66 (by decide), hEmDrop 65 (by decide),
              hEmDrop 64 (by decide), hEmDrop 63 (by decide), hEmDrop 62 (by decide),
              hEmDrop 61 (by decide), hEmDrop 60 (by decide), hEmDrop 59 (by decide),
              hEmDrop 58 (by decide), hEmDrop 57 (by decide), hEmDrop 56 (by decide),
              hEmDrop 55 (by decide), hEmDrop 54 (by decide), hEmDrop 53 (by decide),
              hEmDrop 52 (by decide), hEmDrop 49 (by decide), hEmDrop 48 (by decide),
              hEmDrop 47 (by decide), hEmDrop 46 (by decide), hEmDrop 45 (by decide),
              hEmDrop 44 (by decide), hEmDrop 43 (by decide), hEmDrop 42 (by decide),
              hEmDrop 41 (by decide), hEmDrop 39 (by decide), hEmDrop 38 (by decide),
              hEmDrop 37 (by decide), hEmDrop 36 (by decide), b170Args, b171Args, List.reverse, List.reverseAux]
            exact .ret ⟨rfl, rfl⟩
        | succ rem' =>
            have hNe15 : (i == 15) = false := by simp [show i ≠ 15 by omega]
            rw [hNe15]
            simp only [Bool.not_false, ↓reduceIte, envGetList, List.map,
              envGet_cons_zero, envGet_cons_succ, hEm22,
              hEmDrop 67 (by decide), hEmDrop 66 (by decide), hEmDrop 65 (by decide),
              hEmDrop 64 (by decide), hEmDrop 63 (by decide), hEmDrop 62 (by decide),
              hEmDrop 61 (by decide), hEmDrop 60 (by decide), hEmDrop 59 (by decide),
              hEmDrop 58 (by decide), hEmDrop 57 (by decide), hEmDrop 56 (by decide),
              hEmDrop 55 (by decide), hEmDrop 54 (by decide), hEmDrop 53 (by decide),
              hEmDrop 52 (by decide), hEmDrop 50 (by decide), hEmDrop 49 (by decide),
              hEmDrop 48 (by decide), hEmDrop 47 (by decide), hEmDrop 46 (by decide),
              hEmDrop 45 (by decide), hEmDrop 44 (by decide), hEmDrop 43 (by decide),
              hEmDrop 42 (by decide), hEmDrop 41 (by decide), hEmDrop 39 (by decide),
              hEmDrop 38 (by decide), hEmDrop 37 (by decide), hEmDrop 36 (by decide),
              b170Args, List.reverse, List.reverseAux, bv64_add_16_32, bv64_4i_add_4]
            exact .ret ⟨rfl, rfl⟩
      exact BufReachesAux.stepMid 170 _ _ _ _ hStep
        (fun _ _ _ h => by have h2 := h.2; split at h2 <;> cases h2)
        (fun nb nvs nrs m' ⟨hm', hOut⟩ => by
          subst hm'
          cases rem with
          | zero =>
              have hT : ((0 : Nat) == 0) = true := rfl
              simp only [hT, ↓reduceIte] at hOut; cases hOut
              have ⟨hL', hV'⟩ := vec128_buf_write_pair hi hL hV (wLo := wLo) (wHi := wHi)
              refine hCont bs' hL' (fun k => ?_)
              rw [hV' k]
              by_cases h0 : k.1 = 2 * i
              · simp only [h0, ↓reduceIte]
                exact congrArg (fun j => leBytes128 (FromSeedPolyBase.vecStage4 v0 j)) (Fin.ext h0.symm)
              · by_cases h1 : k.1 = 2 * i + 1
                · simp only [h1, show ¬ (2 * i + 1 = 2 * i) by omega, ↓reduceIte]
                  exact congrArg (fun j => leBytes128 (FromSeedPolyBase.vecStage4 v0 j)) (Fin.ext h1.symm)
                · simp only [h0, h1, show k.1 < 2 * i by omega, ↓reduceIte]
          | succ rem' =>
              have hF : (rem' + 1 == 0) = false := rfl
              simp only [hF, Bool.false_eq_true, ↓reduceIte] at hOut; cases hOut
              have ⟨hL', hV'⟩ := vec128_buf_write_pair hi hL hV (wLo := wLo) (wHi := wHi)
              refine b170_loop_ok (rem' + 1) (i + 1) (by omega) (by omega) bs' hL' (fun k => ?_) hCont
              rw [hV' k]
              by_cases h0 : k.1 = 2 * i
              · simp only [h0, show 2 * i < 2 * (i + 1) by omega, ↓reduceIte]
                exact congrArg (fun j => leBytes128 (FromSeedPolyBase.vecStage4 v0 j)) (Fin.ext h0.symm)
              · by_cases h1 : k.1 = 2 * i + 1
                · simp only [h1, show ¬ (2 * i + 1 = 2 * i) by omega, show 2 * i + 1 < 2 * (i + 1) by omega, ↓reduceIte]
                  exact congrArg (fun j => leBytes128 (FromSeedPolyBase.vecStage4 v0 j)) (Fin.ext h1.symm)
                · have hIff : (k.1 < 2 * i) ↔ (k.1 < 2 * (i + 1)) := by omega
                  simp only [h0, h1, hIff, ↓reduceIte])

/-- Step `b171` (7 ops): loads the Layer-2 shuffle constant at `allocaAddr 0 1504` (`0x5e0`)
    from Buffer 2 (`preStack`) and jumps to `b172` with `i = 0`. -/
private theorem b171_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base sHatC zetaBase shaC cNext : BitVec 64}
    (hAb0 : ab 0 = base)
    {bs preStack : List (BitVec 8)} (hPreL : 1520 ≤ preStack.length) (hPreBnd : preStack.length ≤ 2 ^ 64)
    (hCst5e0 : (preStack.drop 1504).take 16 = leBytes128 0x07060706030203020504050401000100#128)
    (hCont : BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 172
      (b172Args base sHatC zetaBase shaC cNext 0) rs
      [.init sHatC .full bs, .init zetaBase .discarded zetaAtom.bytes, .init base .full preStack] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 171
      (b171Args base sHatC zetaBase shaC cNext) rs
      [.init sHatC .full bs, .init zetaBase .discarded zetaAtom.bytes, .init base .full preStack] arm64BufRawSem := by
  have hBlk171 : mlkemV5GenKp_l1.blocks[171]? = some (mlkemV5GenKp_l1.blocks[171]?.getD default) := rfl
  have hStep : BufFuncMReaches
      [.init sHatC .full bs, .init zetaBase .discarded zetaAtom.bytes, .init base .full preStack]
      (evalPromotedBlockStep (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls 171
        (b171Args base sHatC zetaBase shaC cNext) rs)
      (fun out m' =>
        m' = [.init sHatC .full bs, .init zetaBase .discarded zetaAtom.bytes, .init base .full preStack] ∧
        out = .jump 172 (b172Args base sHatC zetaBase shaC cNext 0) rs)
      arm64BufRawSem := by
    rw [ProofLib.Core.V5.evalPromotedBlockStep_of_eq mlkemV5GenKp_l1 Mem2RegPlan.empty symAddr ab tls 171 hBlk171]
    change BufFuncMReaches _ (evalPromotedOps symAddr ab tls
        [.orig (.pure (.allocaAddr 0 1504) []), .orig (.load .w128 0),
         .orig (.pure (.const .w64 0#64) []), .orig (.pure (.const .w64 0#64) []),
         .orig (.pure (.bin .or .w64) [1, 0]), .orig (.pure (.const .w64 0#64) []),
         .orig (.pure (.bin .or .w64) [0, 10])] _ rs _) _ _
    dsimp only [evalPromotedOps, evalCorePureOp, envGetList, envGet]
    rw [hAb0]
    have hRead5e0 : (BufCell.init base .full preStack).read (base + 1504#64) .w128 =
        some (.v128 0x07060706030203020504050401000100#128) := by
      rw [BufCell.read_init_at base .full preStack 1504 .w128 hPreBnd (by simp [MemW.bytes]; omega),
          hCst5e0, ProofLib.Core.V5.val_decodeLE_leBytes128]
    refine BufFuncMReachesAux.load_at (idx := 2) rfl hRead5e0 ?_
    have hTerm171 : (mlkemV5GenKp_l1.blocks[171]?.getD default).term =
        .br 172 [36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 2, 5, 19,
          18, 17, 16, 15, 14, 13, 12, 11, 0, 10, 9, 8, 7] := rfl
    rw [hTerm171]
    simp only [evalPromotedTerm, envGetList, b171Args, b172Args, List.reverse, List.reverseAux,
      List.map, envGet_cons_zero, envGet_cons_succ, argAt, Val.asInt, ↓reduceDIte, evalBinOp, BitVec.zero_or]
    exact .ret ⟨rfl, rfl⟩
  exact BufReachesAux.stepMid 171 _ _ _ _ hStep
    (fun _ _ _ h => by cases h.2)
    (fun _ _ _ _ ⟨hm', hOut⟩ => by subst hm'; cases hOut; exact hCont)

/-- Step all `16` iterations of `b172` (Layer 2 NTT) over `[sHatC (512 B), zetaAtom (256 B)]`,
    transforming `v` into `FromSeedPolyBase.vecStage2 v` and handing off to `b173`. -/
private theorem b172_loop_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base sHatC zetaBase shaC cNext : BitVec 64}
    {v0 : Fin 32 → BitVec 128} :
    ∀ (rem : Nat) (i : Nat) (hSum : i + rem = 16) (hPos : 0 < rem)
      (bs : List (BitVec 8)) (hL : bs.length = 512)
      (hV : ∀ k : Fin 32, (bs.drop (16 * k.1)).take 16 =
        leBytes128 (if k.1 < 2 * i then FromSeedPolyBase.vecStage2 v0 k else v0 k))
      (_hCont : ∀ bs', bs'.length = 512 →
        (∀ k : Fin 32, (bs'.drop (16 * k.1)).take 16 = leBytes128 (FromSeedPolyBase.vecStage2 v0 k)) →
        BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 173
          (b173Args base sHatC zetaBase shaC cNext) rs
          [.init sHatC .full bs', .init zetaBase .discarded zetaAtom.bytes] arm64BufRawSem),
      BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 172
        (b172Args base sHatC zetaBase shaC cNext i) rs
        [.init sHatC .full bs, .init zetaBase .discarded zetaAtom.bytes] arm64BufRawSem
  | 0, _, _, hPos, _, _, _, _ => by omega
  | rem + 1, i, hSum, _, bs, hL, hV, hCont => by
      have hi : i < 16 := by omega
      have hBlk172 : mlkemV5GenKp_l1.blocks[172]? = some (mlkemV5GenKp_l1.blocks[172]?.getD default) := rfl
      have hTerm172 : (mlkemV5GenKp_l1.blocks[172]?.getD default).term =
          .condBr 0 172 [66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 8,
            48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 28, 37, 36, 35, 34]
          173 [66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 55, 54, 53, 52, 51, 47, 46, 45, 44, 43,
            42, 41, 40, 39, 37, 36, 35, 34] := rfl
      let vLo := v0 ⟨2 * i, by omega⟩
      let vHi := v0 ⟨2 * i + 1, by omega⟩
      let z64 := AsmCore.word64OfBytesLE zetaAtom.bytes (128 + 8 * i)
      let wLo := FromSeedPolyBase.vecStage2 v0 ⟨2 * i, by omega⟩
      let wHi := FromSeedPolyBase.vecStage2 v0 ⟨2 * i + 1, by omega⟩
      let bs' := updateBytes (updateBytes bs (32 * i) (leBytes128 wLo)) (32 * i + 16) (leBytes128 wHi)
      have hStep : BufFuncMReaches [.init sHatC .full bs, .init zetaBase .discarded zetaAtom.bytes]
          (evalPromotedBlockStep (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls 172
            (b172Args base sHatC zetaBase shaC cNext i) rs)
          (fun out m' =>
            m' = [.init sHatC .full bs', .init zetaBase .discarded zetaAtom.bytes] ∧
            out = if rem == 0 then .jump 173 (b173Args base sHatC zetaBase shaC cNext) rs
                  else .jump 172 (b172Args base sHatC zetaBase shaC cNext (i + 1)) rs)
          arm64BufRawSem := by
        rw [ProofLib.Core.V5.evalPromotedBlockStep_of_eq mlkemV5GenKp_l1 Mem2RegPlan.empty symAddr ab tls 172 hBlk172]
        change BufFuncMReaches _ (evalPromotedOps symAddr ab tls (b172Ops.map .orig) _ rs _) _ _
        have hOpsSplit : b172Ops.map PromotedOp.orig =
            (b172Ops.take 1).map .orig ++ .orig (.load .w128 0) ::
            (b172Ops.drop 2 |>.take 1).map .orig ++ .orig (.load .w128 0) ::
            (b172Ops.drop 4 |>.take 2).map .orig ++ .orig (.load .w64 10) ::
            ((b172Ops.drop 7 |>.take 15).map .orig ++
             ((b172Ops.drop 22 |>.take 1).map .orig ++ .orig (.store .w128 0 2) ::
              (b172Ops.drop 24 |>.take 1).map .orig ++ .orig (.store .w128 0 2) ::
              (b172Ops.drop 26).map .orig)) := rfl
        rw [hOpsSplit]
        simp only [List.append_assoc, List.cons_append, b172Ops, b172Args, List.reverse]
        have hReadLo : (BufCell.init sHatC .full bs).read
            (sHatC + BitVec.ofNat 64 (32 * i)) .w128 = some (.v128 vLo) := by
          rw [BufCell.read_init_at sHatC .full bs (32 * i) .w128 (by omega) (by simp [MemW.bytes]; omega)]
          have hv := hV ⟨2 * i, by omega⟩
          simp only [show ¬ (2 * i < 2 * i) by omega, ↓reduceIte, show 16 * (2 * i) = 32 * i by omega] at hv
          rw [hv, ProofLib.Core.V5.val_decodeLE_leBytes128]
        refine BufFuncMReachesAux.load_at (idx := 0) rfl hReadLo ?_
        have hAddrHi : sHatC + 16#64 + BitVec.ofNat 64 (32 * i) =
            sHatC + BitVec.ofNat 64 (32 * i + 16) := by
          rw [BitVec.add_assoc]; congr 1; rw [BitVec.add_comm, ← BitVec.ofNat_add]
        have hReadHi : (BufCell.init sHatC .full bs).read
            (sHatC + 16#64 + BitVec.ofNat 64 (32 * i)) .w128 = some (.v128 vHi) := by
          rw [hAddrHi, BufCell.read_init_at sHatC .full bs (32 * i + 16) .w128 (by omega) (by simp [MemW.bytes]; omega)]
          have hv := hV ⟨2 * i + 1, by omega⟩
          simp only [show ¬ (2 * i + 1 < 2 * i) by omega, ↓reduceIte, show 16 * (2 * i + 1) = 32 * i + 16 by omega] at hv
          rw [hv, ProofLib.Core.V5.val_decodeLE_leBytes128]
        refine BufFuncMReachesAux.load_at (idx := 0) rfl hReadHi ?_
        have hReadZ : (BufCell.init zetaBase .discarded zetaAtom.bytes).read
            (zetaBase + BitVec.ofNat 64 (128 + 8 * i)) .w64 = some (.int .w64 z64) :=
          BufCell.read_init_w64 zetaBase .discarded zetaAtom.bytes (128 + 8 * i)
            (by rw [FromSeedDefs.zetaAtom_bytes_len]; decide)
            (by rw [FromSeedDefs.zetaAtom_bytes_len]; omega)
        refine BufFuncMReachesAux.load_at (idx := 1) rfl hReadZ ?_
        obtain ⟨eMid, hMid, _, hOutLo, hOutHi, hZNext, hDropMid⟩ :=
          b172MidStep_ok base sHatC zetaBase shaC cNext i vLo vHi z64
        have hPairEq := (FromSeedPolyBase.nttLayer2_neon_eq hi vLo vHi).trans (FromSeedNttPure.vecStage2_pair_eq v0 hi)
        have hWLo : eMid[1]? = some (.val (.v128 wLo)) := by
          have h1 : _ = wLo := congrArg Prod.fst hPairEq
          rw [hOutLo]; exact congrArg (fun x => some (SymVal.val (Val.v128 x))) h1
        have hWHi : eMid[0]? = some (.val (.v128 wHi)) := by
          have h2 : _ = wHi := congrArg Prod.snd hPairEq
          rw [hOutHi]; exact congrArg (fun x => some (SymVal.val (Val.v128 x))) h2
        refine bufFuncMReaches_of_stepMlKemOpsFast_pure (bases := fun _ => 0#64)
          (fun _ _ h => by cases h) (fun _ _ h => by cases h) hMid ?_
        let eM := eMid.map (SymVal.eval (fun _ => 0#64))
        have hEm0 : envGet eM 0 = .v128 wHi := envGet_map_symEval hWHi
        have hEm1 : envGet eM 1 = .v128 wLo := envGet_map_symEval hWLo
        have hEm16 : envGet eM 16 = .int .w64 (zetaBase + BitVec.ofNat 64 (128 + 8 * i) + 8#64) :=
          envGet_map_symEval hZNext
        have hEmDrop : ∀ k, 22 ≤ k → envGet eM k = envGet (b172Args base sHatC zetaBase shaC cNext i).reverse (k - 22) :=
          fun k hk => envGet_drop_ge hDropMid hk
        change BufFuncMReaches _ (evalPromotedOps symAddr ab tls
            [.orig (.pure (.bin .add .w64) [40, 37]), .orig (.store .w128 0 2),
             .orig (.pure (.bin .add .w64) [52, 38]), .orig (.store .w128 0 2),
             .orig (.pure (.const .w64 32#64) []), .orig (.pure (.bin .add .w64) [40, 0]),
             .orig (.pure (.const .w64 512#64) []), .orig (.pure (.bin .sub .w64) [1, 0]),
             .orig (.pure (.const .w64 0#64) []), .orig (.pure (.cmp .slt .w64) [1, 0]),
             .orig (.pure (.cmp .eq .w64) [2, 1]), .orig (.pure (.cmp .uge .w64) [5, 4]),
             .orig (.pure (.ovf .subS .w64) [6, 5]), .orig (.pure .boolNot [2])] eM rs _) _ _
        simp only [evalPromotedOps, evalCorePureOp, envGetList, List.map, argAt,
          envGet_cons_zero, envGet_cons_succ, hEmDrop 40 (by decide), hEmDrop 37 (by decide),
          hEmDrop 51 (by decide), hEm1, hEm0,
          b172Args, List.reverse, List.reverseAux, Val.asInt, ↓reduceDIte, evalBinOp, evalCmpPred, Val.asBool]
        have hWriteLo : (BufCell.init sHatC .full bs).write
            (sHatC + BitVec.ofNat 64 (32 * i)) .w128 (.v128 wLo) =
            some [.init sHatC .full (updateBytes bs (32 * i) (leBytes128 wLo))] := by
          rw [BufCell.write_init_at sHatC bs (32 * i) .w128 (.v128 wLo)
            (by omega) (by simp [MemW.bytes]; omega)]
          simp [val_encodeLE_w128]
        refine BufFuncMReachesAux.store_at (idx := 0) rfl hWriteLo ?_
        dsimp only [ProofLib.Core.V5.BufMem.replaceAt_singleton_zero]
        have hLenLo : (updateBytes bs (32 * i) (leBytes128 wLo)).length = 512 := by
          rw [updateBytes_length _ _ _ (by rw [ProofLib.Core.V5.leBytes128_len_eq]; omega), hL]
        have hWriteHi : (BufCell.init sHatC .full (updateBytes bs (32 * i) (leBytes128 wLo))).write
            (sHatC + 16#64 + BitVec.ofNat 64 (32 * i)) .w128 (.v128 wHi) =
            some [.init sHatC .full bs'] := by
          rw [hAddrHi, BufCell.write_init_at sHatC _ (32 * i + 16) .w128 (.v128 wHi)
            (by omega) (by simp [MemW.bytes]; omega)]
          simp [val_encodeLE_w128, bs']
        refine BufFuncMReachesAux.store_at (idx := 0) rfl hWriteHi ?_
        dsimp only [ProofLib.Core.V5.BufMem.replaceAt_singleton_zero]
        rw [hTerm172]
        dsimp only [evalPromotedTerm, envGet_cons_zero, envGet_cons_succ, Val.asBool]
        rw [bv64_sub_512_eq_zero_iff hi]
        cases rem with
        | zero =>
            have h15 : i = 15 := by omega
            subst h15
            simp only [beq_self_eq_true, Bool.not_true, ↓reduceIte, envGetList, List.map,
              envGet_cons_zero, envGet_cons_succ,
              hEmDrop 54 (by decide), hEmDrop 53 (by decide), hEmDrop 52 (by decide),
              hEmDrop 51 (by decide), hEmDrop 50 (by decide), hEmDrop 49 (by decide),
              hEmDrop 48 (by decide), hEmDrop 47 (by decide), hEmDrop 46 (by decide),
              hEmDrop 45 (by decide), hEmDrop 43 (by decide), hEmDrop 42 (by decide),
              hEmDrop 41 (by decide), hEmDrop 40 (by decide), hEmDrop 39 (by decide),
              hEmDrop 35 (by decide), hEmDrop 34 (by decide), hEmDrop 33 (by decide),
              hEmDrop 32 (by decide), hEmDrop 31 (by decide), hEmDrop 30 (by decide),
              hEmDrop 29 (by decide), hEmDrop 28 (by decide), hEmDrop 27 (by decide),
              hEmDrop 25 (by decide), hEmDrop 24 (by decide), hEmDrop 23 (by decide),
              hEmDrop 22 (by decide), b172Args, b173Args, List.reverse, List.reverseAux]
            exact .ret ⟨rfl, rfl⟩
        | succ rem' =>
            have hNe15 : (i == 15) = false := by simp [show i ≠ 15 by omega]
            rw [hNe15]
            simp only [Bool.not_false, ↓reduceIte, envGetList, List.map,
              envGet_cons_zero, envGet_cons_succ, hEm16,
              hEmDrop 54 (by decide), hEmDrop 53 (by decide), hEmDrop 52 (by decide),
              hEmDrop 51 (by decide), hEmDrop 50 (by decide), hEmDrop 49 (by decide),
              hEmDrop 48 (by decide), hEmDrop 47 (by decide), hEmDrop 46 (by decide),
              hEmDrop 45 (by decide), hEmDrop 44 (by decide), hEmDrop 43 (by decide),
              hEmDrop 42 (by decide), hEmDrop 41 (by decide), hEmDrop 40 (by decide),
              hEmDrop 39 (by decide), hEmDrop 38 (by decide), hEmDrop 36 (by decide),
              hEmDrop 35 (by decide), hEmDrop 34 (by decide), hEmDrop 33 (by decide),
              hEmDrop 32 (by decide), hEmDrop 31 (by decide), hEmDrop 30 (by decide),
              hEmDrop 29 (by decide), hEmDrop 28 (by decide), hEmDrop 27 (by decide),
              hEmDrop 25 (by decide), hEmDrop 24 (by decide), hEmDrop 23 (by decide),
              hEmDrop 22 (by decide), b172Args, List.reverse, List.reverseAux,
              bv64_32i_add_32, bv64_128_8i_add_8]
            exact .ret ⟨rfl, rfl⟩
      exact BufReachesAux.stepMid 172 _ _ _ _ hStep
        (fun _ _ _ h => by have h2 := h.2; split at h2 <;> cases h2)
        (fun nb nvs nrs m' ⟨hm', hOut⟩ => by
          subst hm'
          cases rem with
          | zero =>
              have hT : ((0 : Nat) == 0) = true := rfl
              simp only [hT, ↓reduceIte] at hOut; cases hOut
              have ⟨hL', hV'⟩ := vec128_buf_write_pair hi hL hV (wLo := wLo) (wHi := wHi)
              refine hCont bs' hL' (fun k => ?_)
              rw [hV' k]
              by_cases h0 : k.1 = 2 * i
              · simp only [h0, ↓reduceIte]
                exact congrArg (fun j => leBytes128 (FromSeedPolyBase.vecStage2 v0 j)) (Fin.ext h0.symm)
              · by_cases h1 : k.1 = 2 * i + 1
                · simp only [h1, show ¬ (2 * i + 1 = 2 * i) by omega, ↓reduceIte]
                  exact congrArg (fun j => leBytes128 (FromSeedPolyBase.vecStage2 v0 j)) (Fin.ext h1.symm)
                · simp only [h0, h1, show k.1 < 2 * i by omega, ↓reduceIte]
          | succ rem' =>
              have hF : (rem' + 1 == 0) = false := rfl
              simp only [hF, Bool.false_eq_true, ↓reduceIte] at hOut; cases hOut
              have ⟨hL', hV'⟩ := vec128_buf_write_pair hi hL hV (wLo := wLo) (wHi := wHi)
              refine b172_loop_ok (rem' + 1) (i + 1) (by omega) (by omega) bs' hL' (fun k => ?_) hCont
              rw [hV' k]
              by_cases h0 : k.1 = 2 * i
              · simp only [h0, show 2 * i < 2 * (i + 1) by omega, ↓reduceIte]
                exact congrArg (fun j => leBytes128 (FromSeedPolyBase.vecStage2 v0 j)) (Fin.ext h0.symm)
              · by_cases h1 : k.1 = 2 * i + 1
                · simp only [h1, show ¬ (2 * i + 1 = 2 * i) by omega, show 2 * i + 1 < 2 * (i + 1) by omega, ↓reduceIte]
                  exact congrArg (fun j => leBytes128 (FromSeedPolyBase.vecStage2 v0 j)) (Fin.ext h1.symm)
                · have hIff : (k.1 < 2 * i) ↔ (k.1 < 2 * (i + 1)) := by omega
                  simp only [h0, h1, hIff, ↓reduceIte])

/-- Exact NEON Barrett reduction expression emitted by `b173..b175` (equals `simdBarrett8h u`). -/
private def barrettExpr (u : BitVec 128) : BitVec 128 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdMla8h u
    (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h u
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0x4ebf#16))
        0x04000400040004000400040004000400#128) 11)
    0xf2fff2fff2fff2fff2fff2fff2fff2ff#128

private theorem barrettExpr_eq (u : BitVec 128) :
    barrettExpr u = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt.simdBarrett8h u :=
  FromSeedNttPure.simdBarrett_mla_lit_eq u

private def b173InSenv (base zetaBase shaC cNext : BitVec 64) : List SymVal :=
  [.val (.int .w64 20159#64), .ptr 0 0, .val (.int .w64 cNext), .ptr 0 16,
   .val (.int .w64 (base + 17424#64)), .val (.int .w64 64855#64), .val (.int .w64 1017#64),
   .val (.int .w64 732#64), .val (.int .w64 55004#64), .val (.int .w64 (base + 30032#64)),
   .val (.int .w64 37463#64), .val (.int .w64 zetaBase), .val (.int .w64 24313#64),
   .ptr 0 0, .val (.int .w64 608#64),
   .val (.int .w64 63994#64), .val (.int .w64 18426#64), .val (.int .w64 411#64),
   .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
   .val (.int .w64 62209#64), .val (.int .w64 49373#64), .val (.int .w64 (zetaBase + 128#64)),
   .val (.int .w64 shaC), .val (.int .w64 21438#64), .val (.int .w64 39294#64),
   .val (.int .w64 8800#64)]

private def b174InSenv (base zetaBase shaC cNext : BitVec 64) (v : Fin 32 → BitVec 128) : List SymVal :=
  let dup4ebf := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0x4ebf#16
  let c0400 : BitVec 128 := 0x04000400040004000400040004000400#128
  let cf2ff : BitVec 128 := 0xf2fff2fff2fff2fff2fff2fff2fff2ff#128
  [.val (.int .w64 20159#64), .ptr 0 0, .val (.int .w64 cNext), .ptr 0 528,
   .val (.int .w64 (base + 17424#64)), .val (.int .w64 64855#64), .val (.int .w64 1017#64),
   .val (.int .w64 732#64), .val (.int .w64 55004#64), .val (.int .w64 (base + 30032#64)),
   .val (.v128 (v ⟨12, by decide⟩)), .val (.int .w64 37463#64), .val (.int .w64 zetaBase),
   .val (.int .w64 24313#64), .ptr 0 512, .val (.int .w64 608#64),
   .val (.v128 (barrettExpr (v ⟨8, by decide⟩))),
   .val (.v128 c0400), .val (.v128 cf2ff), .val (.v128 dup4ebf),
   .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h
       (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
         (v ⟨10, by decide⟩) dup4ebf) c0400) 11)),
   .val (.v128 (v ⟨10, by decide⟩)), .val (.v128 (v ⟨11, by decide⟩)),
   .val (.v128 (barrettExpr (v ⟨9, by decide⟩))),
   .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
     (v ⟨12, by decide⟩) dup4ebf)),
   .val (.bool ((cNext - 3#64) == 0#64)),
   .val (.v128 (v ⟨13, by decide⟩)),
   .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
       (v ⟨11, by decide⟩) dup4ebf) c0400)),
   .val (.int .w64 63994#64), .val (.int .w64 18426#64), .val (.int .w64 411#64),
   .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
   .val (.int .w64 62209#64), .val (.int .w64 49373#64), .val (.int .w64 (zetaBase + 128#64)),
   .val (.int .w64 (shaC + 128#64)), .val (.int .w64 21438#64), .val (.int .w64 39294#64),
   .val (.int .w64 8800#64)]

private def b175InSenv (base zetaBase shaC cNext : BitVec 64) (v : Fin 32 → BitVec 128) : List SymVal :=
  let dup4ebf := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0x4ebf#16
  let c0400 : BitVec 128 := 0x04000400040004000400040004000400#128
  let cf2ff : BitVec 128 := 0xf2fff2fff2fff2fff2fff2fff2fff2ff#128
  [.val (.int .w64 20159#64), .ptr 0 0, .val (.int .w64 cNext), .ptr 0 528,
   .val (.int .w64 (base + 17424#64)), .val (.int .w64 64855#64), .val (.int .w64 1017#64),
   .val (.int .w64 732#64), .val (.int .w64 55004#64), .val (.int .w64 (base + 30032#64)),
   .val (.v128 (v ⟨22, by decide⟩)), .val (.int .w64 37463#64), .val (.int .w64 zetaBase),
   .val (.int .w64 24313#64), .ptr 0 512, .val (.int .w64 608#64),
   .val (.v128 (v ⟨26, by decide⟩)),
   .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
     (v ⟨23, by decide⟩) dup4ebf)),
   .val (.v128 c0400), .val (.v128 cf2ff), .val (.v128 dup4ebf),
   .val (.v128 (v ⟨28, by decide⟩)), .val (.v128 (v ⟨29, by decide⟩)),
   .val (.v128 (v ⟨30, by decide⟩)), .val (.v128 (v ⟨31, by decide⟩)),
   .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
     (v ⟨30, by decide⟩) dup4ebf)),
   .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
       (v ⟨22, by decide⟩) dup4ebf) c0400)),
   .val (.v128 (v ⟨23, by decide⟩)), .val (.v128 (v ⟨24, by decide⟩)),
   .val (.v128 (v ⟨27, by decide⟩)),
   .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
     (v ⟨24, by decide⟩) dup4ebf)),
   .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
     (v ⟨25, by decide⟩) dup4ebf)),
   .val (.bool ((cNext - 3#64) == 0#64)),
   .val (.v128 (v ⟨25, by decide⟩)),
   .val (.int .w64 63994#64), .val (.int .w64 18426#64), .val (.int .w64 411#64),
   .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
   .val (.int .w64 62209#64), .val (.int .w64 49373#64), .val (.int .w64 (zetaBase + 128#64)),
   .val (.int .w64 (shaC + 128#64)), .val (.int .w64 21438#64), .val (.int .w64 39294#64),
   .val (.int .w64 8800#64)]

private def sHatSymBufInit (sHatC : BitVec 64) (v : Fin 32 → BitVec 128) : SymBuf :=
  { base := sHatC, len := 512, dq := .full, constBytes := none,
    chunk16 := some (fun k => if h : k < 32 then v ⟨k, h⟩ else 0#128),
    cache16 := [], cache8 := [] }

set_option maxRecDepth 8192 in
private theorem b173_step_ok (base sHatC zetaBase shaC cNext : BitVec 64) (v : Fin 32 → BitVec 128) :
    let sb0 := sHatSymBufInit sHatC v
    ∃ e173 c173,
      stepMlKemOpsFast (fun _ => none) (fun _ => none) b173Ops
        (b173InSenv base zetaBase shaC cNext).reverse [sb0] = some (e173, [{ sb0 with cache16 := c173 }]) ∧
      ([143, 142, 141, 66, 139, 138, 137, 136, 135, 134, 21, 133, 132, 131, 59, 129, 7, 104,
        97, 115, 4, 42, 39, 6, 8, 86, 18, 5, 128, 127, 126, 125, 124, 123, 122, 121, 120, 93,
        118, 117, 116].map (symEnvGet e173)) = b174InSenv base zetaBase shaC cNext v ∧
      c173 = [(112, barrettExpr (v ⟨7, by decide⟩)), (96, barrettExpr (v ⟨6, by decide⟩)),
              (80, barrettExpr (v ⟨5, by decide⟩)), (64, barrettExpr (v ⟨4, by decide⟩)),
              (48, barrettExpr (v ⟨3, by decide⟩)), (32, barrettExpr (v ⟨2, by decide⟩)),
              (16, barrettExpr (v ⟨1, by decide⟩)), (0, barrettExpr (v ⟨0, by decide⟩))] := by
  exact ⟨_, _, rfl, rfl, rfl⟩

set_option maxRecDepth 8192 in
private theorem b174_step_ok (base sHatC zetaBase shaC cNext : BitVec 64) (v : Fin 32 → BitVec 128) :
    let sb0 := sHatSymBufInit sHatC v
    let c173 := [(112, barrettExpr (v ⟨7, by decide⟩)), (96, barrettExpr (v ⟨6, by decide⟩)),
                 (80, barrettExpr (v ⟨5, by decide⟩)), (64, barrettExpr (v ⟨4, by decide⟩)),
                 (48, barrettExpr (v ⟨3, by decide⟩)), (32, barrettExpr (v ⟨2, by decide⟩)),
                 (16, barrettExpr (v ⟨1, by decide⟩)), (0, barrettExpr (v ⟨0, by decide⟩))]
    ∃ e174 c174,
      stepMlKemOpsFast (fun _ => none) (fun _ => none) b174Ops
        (b174InSenv base zetaBase shaC cNext v).reverse [{ sb0 with cache16 := c173 }] =
          some (e174, [{ sb0 with cache16 := c174 }]) ∧
      ([170, 169, 168, 167, 166, 165, 164, 163, 162, 161, 56, 159, 158, 157, 156, 155, 5, 30,
        153, 152, 151, 15, 12, 44, 41, 25, 24, 53, 21, 2, 1, 0, 145, 18, 142, 141, 140, 139,
        138, 137, 136, 135, 134, 133, 132, 131, 130].map (symEnvGet e174)) =
        b175InSenv base zetaBase shaC cNext v ∧
      (∀ k : Fin 22, lookupNat c174 (16 * k.1) = some (barrettExpr (v ⟨k.1, by omega⟩))) ∧
      c174.all (fun p => decide (p.1 < 352)) = true := by
  refine ⟨_, _, rfl, rfl, fun k => by fin_cases k <;> rfl, rfl⟩

set_option maxRecDepth 8192 in
private theorem b175_step_ok (base sHatC zetaBase shaC cNext : BitVec 64) (v : Fin 32 → BitVec 128) :
    let sb0 := sHatSymBufInit sHatC v
    let c174 : List (Nat × BitVec 128) := (List.finRange 22).reverse.map fun k =>
      (16 * k.1, barrettExpr (v ⟨k.1, by omega⟩))
    ∃ e175 c175,
      stepMlKemOpsFast (fun _ => none) (fun _ => none) b175Ops
        (b175InSenv base zetaBase shaC cNext v).reverse [{ sb0 with cache16 := c174 }] =
          some (e175, [{ sb0 with cache16 := c175 }]) ∧
      symEnvGet e175 0 = .val (.bool (!((cNext - 3#64) == 0#64))) ∧
      ([103, 1, 100, 99, 98, 97, 96, 95, 94, 92, 91, 90, 89, 88, 69, 68, 67, 66, 65, 64, 63,
        62, 61, 60, 59, 58, 57].map (symEnvGet e175)) =
        [.val (.int .w64 20159#64), .val (.int .w64 (0#64 ||| cNext)), .ptr 0 528,
         .val (.int .w64 (base + 17424#64)), .val (.int .w64 64855#64), .val (.int .w64 1017#64),
         .val (.int .w64 732#64), .val (.int .w64 55004#64), .val (.int .w64 (base + 30032#64)),
         .val (.int .w64 37463#64), .val (.int .w64 zetaBase), .val (.int .w64 24313#64),
         .ptr 0 512, .val (.int .w64 608#64), .val (.int .w64 63994#64), .val (.int .w64 18426#64),
         .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
         .val (.int .w64 63965#64), .val (.int .w64 62209#64), .val (.int .w64 49373#64),
         .val (.int .w64 (zetaBase + 128#64)), .val (.int .w64 (shaC + 128#64)),
         .val (.int .w64 21438#64), .val (.int .w64 39294#64), .val (.int .w64 8800#64)] ∧
      ([94, 91].map (symEnvGet e175)) =
        [.val (.int .w64 (base + 30032#64)), .val (.int .w64 zetaBase)] ∧
      (∀ k : Fin 32, lookupNat c175 (16 * k.1) = some (barrettExpr (v k))) := by
  refine ⟨_, _, rfl, rfl, rfl, rfl, fun k => by fin_cases k <;> rfl⟩

/-- Step `b173 -> b174 -> b175` over the single 512-byte buffer `[sHatC]`, reducing every lane via
    `FromSeedPolyBase.vecBarrett` and branching either back to `b150` (`cNext ≠ 3#64`) or out to `b176` (`cNext = 3#64`). -/
private theorem b173_to_b175_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base sHatC zetaBase shaC cNext : BitVec 64}
    {v : Fin 32 → BitVec 128}
    {bs : List (BitVec 8)} (hL : bs.length = 512)
    (hV : ∀ k : Fin 32, (bs.drop (16 * k.1)).take 16 = leBytes128 (v k))
    (hCont : ∀ bs', bs'.length = 512 →
      (∀ k : Fin 32, (bs'.drop (16 * k.1)).take 16 = leBytes128 (FromSeedPolyBase.vecBarrett v k)) →
      (if cNext == 3#64 then
        BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 176
          [.int .w64 (base + 30032#64), .int .w64 zetaBase] rs [.init sHatC .full bs'] arm64BufRawSem
       else
        BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 150
          (b150ArgsVals base (sHatC + 512#64) zetaBase (shaC + 128#64) cNext) rs
          [.init sHatC .full bs'] arm64BufRawSem)) :
    BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 173
      (b173Args base sHatC zetaBase shaC cNext) rs
      [.init sHatC .full bs] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun _ => sHatC
  let sb0 := sHatSymBufInit sHatC v
  have hBlk173 : mlkemV5GenKp_l1.blocks[173]? = some (mlkemV5GenKp_l1.blocks[173]?.getD default) := rfl
  have hBlk174 : mlkemV5GenKp_l1.blocks[174]? = some (mlkemV5GenKp_l1.blocks[174]?.getD default) := rfl
  have hBlk175 : mlkemV5GenKp_l1.blocks[175]? = some (mlkemV5GenKp_l1.blocks[175]?.getD default) := rfl
  have hT173 : (mlkemV5GenKp_l1.blocks[173]?.getD default).term =
      .br 174 [143, 142, 141, 66, 139, 138, 137, 136, 135, 134, 21, 133, 132, 131, 59, 129, 7, 104,
        97, 115, 4, 42, 39, 6, 8, 86, 18, 5, 128, 127, 126, 125, 124, 123, 122, 121, 120, 93,
        118, 117, 116] := rfl
  have hT174 : (mlkemV5GenKp_l1.blocks[174]?.getD default).term =
      .br 175 [170, 169, 168, 167, 166, 165, 164, 163, 162, 161, 56, 159, 158, 157, 156, 155, 5, 30,
        153, 152, 151, 15, 12, 44, 41, 25, 24, 53, 21, 2, 1, 0, 145, 18, 142, 141, 140, 139,
        138, 137, 136, 135, 134, 133, 132, 131, 130] := rfl
  have hT175 : (mlkemV5GenKp_l1.blocks[175]?.getD default).term =
      .condBr 0 150 [103, 1, 100, 99, 98, 97, 96, 95, 94, 92, 91, 90, 89, 88, 69, 68, 67, 66, 65,
        64, 63, 62, 61, 60, 59, 58, 57] 176 [94, 91] := rfl
  have hMatch0 : SymBufsMatch [sb0] [.init sHatC .full bs] := by
    refine MlKemV5BufSim.symBufsMatch_cons ?_ MlKemV5BufSim.symBufsMatch_nil
    refine ⟨bs, rfl, hL, by dsimp only [sb0, sHatSymBufInit]; decide,
      fun _ h => by simp [sb0, sHatSymBufInit] at h,
      fun _ _ h => by simp [sb0, sHatSymBufInit, lookupNat] at h,
      fun _ _ h => by simp [sb0, sHatSymBufInit, lookupNat] at h,
      fun f k hf _ hBnd => ?_⟩
    simp only [sb0, sHatSymBufInit, Option.some.injEq] at hf hBnd; subst hf
    have hk : k < 32 := by omega
    simp only [hk, ↓reduceDIte, val_encodeLE_w128]
    exact hV ⟨k, hk⟩
  have hArgs173 : b173Args base sHatC zetaBase shaC cNext =
      (b173InSenv base zetaBase shaC cNext).map (SymVal.eval bases) := by
    simp [b173Args, b173InSenv, SymVal.eval, bases]
  rw [hArgs173]
  obtain ⟨e173, c173, hStep173, hOut173, hc173Eq⟩ := b173_step_ok base sHatC zetaBase shaC cNext v
  have hBases1 : ∀ c i sb, ([{ sb0 with cache16 := c }])[i]? = some sb → sb.base = bases i := by
    intro c i sb h; cases i with
    | zero => simp at h; subst h; rfl
    | succ _ => simp at h
  refine bufReaches_br_of_stepMlKemOpsFast (bases := bases) hBlk173 hT173
    (hBases1 []) (fun _ _ h => by cases h) (fun _ _ h => by cases h) hStep173 hMatch0 ?_
  intro m173 hMatch173
  rw [hOut173]
  rw [hc173Eq] at hMatch173
  obtain ⟨e174, c174, hStep174, hOut174, hLk174, hLt174⟩ := b174_step_ok base sHatC zetaBase shaC cNext v
  refine bufReaches_br_of_stepMlKemOpsFast (bases := bases) hBlk174 hT174
    (hBases1 _) (fun _ _ h => by cases h) (fun _ _ h => by cases h) hStep174 hMatch173 ?_
  intro m174 hMatch174
  rw [hOut174]
  let c174Can : List (Nat × BitVec 128) := (List.finRange 22).reverse.map fun k =>
    (16 * k.1, barrettExpr (v ⟨k.1, by omega⟩))
  have hMatch174' : SymBufsMatch [{ sb0 with cache16 := c174Can }] m174 := by
    obtain ⟨cell, rest, rfl, hM0, hNil⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hMatch174
    have hRest : rest = [] := MlKemV5BufSim.symBufsMatch_nil_elim hNil
    subst hRest
    obtain ⟨bs174, rfl, hL174, hBnd, hConst, hC16, hC8, hCh16⟩ := hM0
    refine MlKemV5BufSim.symBufsMatch_cons ⟨bs174, rfl, hL174, hBnd, hConst, ?_, hC8, ?_⟩
      MlKemV5BufSim.symBufsMatch_nil
    · intro off val hLk
      have hEx : ∃ k : Fin 22, off = 16 * k.1 ∧ val = barrettExpr (v ⟨k.1, by omega⟩) := by
        have hMem : (off, val) ∈ c174Can := by
          have : ∀ l : List (Nat × BitVec 128), lookupNat l off = some val → (off, val) ∈ l := by
            intro l; induction l with
            | nil => simp [lookupNat]
            | cons p tl ih =>
                simp only [lookupNat]; split
                · intro h; cases h
                  rename_i hEq
                  have hp : p.1 = off := by simpa [Nat.beq_eq] using hEq
                  rcases p with ⟨a, b⟩; dsimp only at hp; subst hp
                  exact List.mem_cons_self
                · intro h; exact List.mem_cons_of_mem _ (ih h)
          exact this c174Can hLk
        simp only [c174Can, List.mem_map, List.mem_reverse, List.mem_finRange, true_and] at hMem
        rcases hMem with ⟨k, hk⟩
        exact ⟨k, (Prod.mk.inj hk).1.symm, (Prod.mk.inj hk).2.symm⟩
      rcases hEx with ⟨k, rfl, rfl⟩
      exact hC16 _ _ (hLk174 k)
    · intro f k hf hMiss hBnd'
      have hGe22 : 22 ≤ k := by
        by_contra hLt
        have hk : k < 22 := by omega
        have hSome : lookupNat c174Can (16 * k) = some (barrettExpr (v ⟨k, by omega⟩)) := by
          interval_cases k <;> rfl
        rw [hSome] at hMiss; cases hMiss
      exact hCh16 f k hf (lookupNat_none_of_lt hLt174 (by omega)) hBnd'
  obtain ⟨e175, c175, hStep175, hCond175, hArgs150, hArgs176, hLk175⟩ :=
    b175_step_ok base sHatC zetaBase shaC cNext v
  have hStep175M : BufFuncMReaches m174
      (evalPromotedBlockStep (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls 175
        ((b175InSenv base zetaBase shaC cNext v).map (SymVal.eval bases)) rs)
      (fun out m' =>
        SymBufsMatch [{ sb0 with cache16 := c175 }] m' ∧
        out = if !((cNext - 3#64) == 0#64) then
                .jump 150 (b150ArgsVals base (sHatC + 512#64) zetaBase (shaC + 128#64) cNext) rs
              else
                .jump 176 [.int .w64 (base + 30032#64), .int .w64 zetaBase] rs)
      arm64BufRawSem := by
    rw [ProofLib.Core.V5.evalPromotedBlockStep_of_eq mlkemV5GenKp_l1 Mem2RegPlan.empty symAddr ab tls 175 hBlk175]
    change BufFuncMReaches _ (evalPromotedOps symAddr ab tls (b175Ops.map .orig ++ [])
      ((b175InSenv base zetaBase shaC cNext v).map (SymVal.eval bases)).reverse rs _) _ _
    rw [← List.map_reverse]
    refine MlKemV5BufSim.bufFuncMReaches_of_stepMlKemOpsFast (bases := bases)
      (hBases1 c174Can) (fun _ _ h => by cases h) (fun _ _ h => by cases h) hStep175 hMatch174' ?_
    intro m175 hMatch175
    dsimp only [evalPromotedOps]
    rw [hT175]
    dsimp only [evalPromotedTerm]
    have hC0 : envGet (e175.map (SymVal.eval bases)) 0 = .bool (!((cNext - 3#64) == 0#64)) := by
      rw [MlKemV5BufSim.envGet_map_symVal, hCond175]; rfl
    rw [hC0]
    cases hB : !((cNext - 3#64) == 0#64)
    · simp only [Val.asBool, Bool.false_eq_true, ↓reduceIte, MlKemV5BufSim.envGetList_map_symVal, hArgs176]
      exact .ret ⟨hMatch175, rfl⟩
    · simp only [Val.asBool, ↓reduceIte, MlKemV5BufSim.envGetList_map_symVal, hArgs150]
      refine .ret ⟨hMatch175, ?_⟩
      have h528 : sHatC + 528#64 = sHatC + 512#64 + 16#64 := by
        rw [BitVec.add_assoc, show (512#64 : BitVec 64) + 16#64 = 528#64 by decide]
      simp only [b150ArgsVals, List.map, SymVal.eval, bases, BitVec.zero_or, h528]
  exact BufReachesAux.stepMid 175 _ _ _ _ hStep175M
    (fun _ _ _ h => by have h2 := h.2; split at h2 <;> cases h2)
    (fun nb nvs nrs m' ⟨hMatch175, hOut⟩ => by
      obtain ⟨cell, rest, rfl, hM0, hNil⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hMatch175
      have hRest : rest = [] := MlKemV5BufSim.symBufsMatch_nil_elim hNil
      subst hRest
      obtain ⟨bs', rfl, hL', _, _, hC16, _, _⟩ := hM0
      have hV' : ∀ k : Fin 32, (bs'.drop (16 * k.1)).take 16 = leBytes128 (FromSeedPolyBase.vecBarrett v k) := by
        intro k
        have ⟨_, _, hSl⟩ := hC16 (16 * k.1) (barrettExpr (v k)) (hLk175 k)
        rw [hSl, val_encodeLE_w128, barrettExpr_eq]; rfl
      have hEq3 : ((cNext - 3#64) == 0#64) = (cNext == 3#64) := by bv_solve
      rw [hEq3] at hOut
      have hC := hCont bs' hL' hV'
      by_cases hc3 : cNext == 3#64
      · simp only [hc3, Bool.not_true, ↓reduceIte] at hOut hC
        cases hOut; exact hC
      · have hF : (cNext == 3#64) = false := Bool.eq_false_iff.mpr hc3
        simp only [hF, Bool.not_false, ↓reduceIte] at hOut hC
        cases hOut; exact hC)

/-- Combined `b170 -> b171 -> b172 -> b173 -> b174 -> b175` over
    `[sHatC (512 B), zetaAtom (256 B), preStack (≥ 1520 B)]`:
    applies Layer 4 + Layer 2 + Barrett reduction (`vecBarrett (vecStage2 (vecStage4 v0))`),
    preserving `preStack` untouched, and jumps to `b150` (`cNext ≠ 3#64`) or `b176` (`cNext = 3#64`). -/
private theorem b170_to_b175_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base sHatC zetaBase shaC cNext : BitVec 64}
    (hAb0 : ab 0 = base)
    {v0 : Fin 32 → BitVec 128}
    {bs preStack : List (BitVec 8)} (hL : bs.length = 512)
    (hPreL : 1520 ≤ preStack.length) (hPreBnd : preStack.length ≤ 2 ^ 64)
    (hCst5e0 : (preStack.drop 1504).take 16 = leBytes128 0x07060706030203020504050401000100#128)
    (hV : ∀ k : Fin 32, (bs.drop (16 * k.1)).take 16 = leBytes128 (v0 k))
    (hCont : ∀ bs', bs'.length = 512 →
      (∀ k : Fin 32, (bs'.drop (16 * k.1)).take 16 =
        leBytes128 (FromSeedPolyBase.vecBarrett (FromSeedPolyBase.vecStage2 (FromSeedPolyBase.vecStage4 v0)) k)) →
      (if cNext == 3#64 then
        BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 176
          [.int .w64 (base + 30032#64), .int .w64 zetaBase] rs
          [.init sHatC .full bs', .init zetaBase .discarded zetaAtom.bytes, .init base .full preStack] arm64BufRawSem
       else
        BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 150
          (b150ArgsVals base (sHatC + 512#64) zetaBase (shaC + 128#64) cNext) rs
          [.init sHatC .full bs', .init zetaBase .discarded zetaAtom.bytes, .init base .full preStack] arm64BufRawSem)) :
    BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 170
      (b170Args base sHatC zetaBase shaC cNext 0) rs
      [.init sHatC .full bs, .init zetaBase .discarded zetaAtom.bytes, .init base .full preStack] arm64BufRawSem := by
  have h170 : BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls
      (fun out m1 => ∃ bs4, bs4.length = 512 ∧
        (∀ k : Fin 32, (bs4.drop (16 * k.1)).take 16 = leBytes128 (FromSeedPolyBase.vecStage4 v0 k)) ∧
        m1 = [.init sHatC .full bs4, .init zetaBase .discarded zetaAtom.bytes] ∧
        out = .jump 171 (b171Args base sHatC zetaBase shaC cNext) rs)
      170 (b170Args base sHatC zetaBase shaC cNext 0) rs
      [.init sHatC .full bs, .init zetaBase .discarded zetaAtom.bytes] arm64BufRawSem :=
    b170_loop_ok 16 0 rfl (by decide) bs hL (fun k => by simpa using hV k)
      (fun bs4 hL4 hV4 => .done _ _ _ _ ⟨bs4, hL4, hV4, rfl, rfl⟩)
  have h170F := bufReaches_frame_right (fr := [.init base .full preStack]) h170
  refine bufReaches_bind h170F (fun _ _ _ m' h => ?_) (fun _ _ _ h => by rcases h with ⟨_, _, _, _, _, _, hOut⟩; cases hOut)
  rcases h with ⟨m1, hm', bs4, hL4, hV4, hm1, hout⟩
  subst hm'; subst hm1; cases hout
  refine b171_ok hAb0 hPreL hPreBnd hCst5e0 ?_
  have h172 : BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls
      (fun out m1 => ∃ bs2, bs2.length = 512 ∧
        (∀ k : Fin 32, (bs2.drop (16 * k.1)).take 16 =
          leBytes128 (FromSeedPolyBase.vecStage2 (FromSeedPolyBase.vecStage4 v0) k)) ∧
        m1 = [.init sHatC .full bs2, .init zetaBase .discarded zetaAtom.bytes] ∧
        out = .jump 173 (b173Args base sHatC zetaBase shaC cNext) rs)
      172 (b172Args base sHatC zetaBase shaC cNext 0) rs
      [.init sHatC .full bs4, .init zetaBase .discarded zetaAtom.bytes] arm64BufRawSem :=
    b172_loop_ok 16 0 rfl (by decide) bs4 hL4 (fun k => by simpa using hV4 k)
      (fun bs2 hL2 hV2 => .done _ _ _ _ ⟨bs2, hL2, hV2, rfl, rfl⟩)
  have h172F := bufReaches_frame_right (fr := [.init base .full preStack]) h172
  refine bufReaches_bind h172F (fun _ _ _ m' h => ?_) (fun _ _ _ h => by rcases h with ⟨_, _, _, _, _, _, hOut⟩; cases hOut)
  rcases h with ⟨m1, hm', bs2, hL2, hV2, hm1, hout⟩
  subst hm'; subst hm1; cases hout
  have h173 : BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls
      (fun out m1 => ∃ bs', bs'.length = 512 ∧
        (∀ k : Fin 32, (bs'.drop (16 * k.1)).take 16 =
          leBytes128 (FromSeedPolyBase.vecBarrett (FromSeedPolyBase.vecStage2 (FromSeedPolyBase.vecStage4 v0)) k)) ∧
        m1 = [.init sHatC .full bs'] ∧
        out = if cNext == 3#64 then
                .jump 176 [.int .w64 (base + 30032#64), .int .w64 zetaBase] rs
              else
                .jump 150 (b150ArgsVals base (sHatC + 512#64) zetaBase (shaC + 128#64) cNext) rs)
      173 (b173Args base sHatC zetaBase shaC cNext) rs
      [.init sHatC .full bs2] arm64BufRawSem :=
    b173_to_b175_ok hL2 hV2 (fun bs' hL' hV' => by
      by_cases hc3 : cNext == 3#64
      · simp only [hc3, ↓reduceIte]; exact .done _ _ _ _ ⟨bs', hL', hV', rfl, rfl⟩
      · have hF : (cNext == 3#64) = false := Bool.eq_false_iff.mpr hc3
        simp only [hF, Bool.false_eq_true, ↓reduceIte]
        exact .done _ _ _ _ ⟨bs', hL', hV', rfl, rfl⟩)
  have h173F := bufReaches_frame_right (fr := [.init zetaBase .discarded zetaAtom.bytes, .init base .full preStack]) h173
  refine bufReaches_bind h173F (fun _ _ _ m' h => ?_) (fun _ _ _ h => by rcases h with ⟨_, _, _, _, _, _, hOut⟩; split at hOut <;> cases hOut)
  rcases h with ⟨m1, hm', bs', hL', hV', hm1, hout⟩
  subst hm'; subst hm1
  have hC := hCont bs' hL' hV'
  by_cases hc3 : cNext == 3#64
  · simp only [hc3, ↓reduceIte] at hout hC; cases hout; exact hC
  · have hF : (cNext == 3#64) = false := Bool.eq_false_iff.mpr hc3
    simp only [hF, Bool.false_eq_true, ↓reduceIte] at hout hC; cases hout; exact hC

/-! ## Section 5: Pure Tier-1 `BufReaches` for CBD2 (`b150..b156 -> b157`) -/

private def b150Ops : List Op := (mlkemV5GenKp_l1.blocks[150]?.getD default).ops
private def b151Ops : List Op := (mlkemV5GenKp_l1.blocks[151]?.getD default).ops
private def b152Ops : List Op := (mlkemV5GenKp_l1.blocks[152]?.getD default).ops
private def b153Ops : List Op := (mlkemV5GenKp_l1.blocks[153]?.getD default).ops
private def b154Ops : List Op := (mlkemV5GenKp_l1.blocks[154]?.getD default).ops
private def b155Ops : List Op := (mlkemV5GenKp_l1.blocks[155]?.getD default).ops
private def b156Ops : List Op := (mlkemV5GenKp_l1.blocks[156]?.getD default).ops

/-- Exact 22 CBD2 `.rodata` shuffle constants at stack offsets `1904..2240` (`0x770..0x8c0`). -/
private def cbdCstVal (off : Nat) : BitVec 128 :=
  match off with
  | 1904 => 0xfffefffe1f1e0f0efffefffefffefffe#128
  | 1920 => 0xfffefffefffefffefffefffe1f1e0f0e#128
  | 1936 => 0xfffefffefffefffe1f1e0f0efffefffe#128
  | 1952 => 0xfffefffefffefffefffefffe1d1c0d0c#128
  | 1968 => 0xfffefffefffefffe1d1c0d0cfffefffe#128
  | 1984 => 0x1b1a0b0afffefffefffefffefffefffe#128
  | 2000 => 0xfffefffefffefffefffefffe1b1a0b0a#128
  | 2016 => 0x19180908fffefffefffefffefffefffe#128
  | 2032 => 0xfffefffefffefffe19180908fffefffe#128
  | 2048 => 0xfffefffe17160706fffefffefffefffe#128
  | 2064 => 0xfffefffefffefffefffefffe17160706#128
  | 2080 => 0x15140504fffefffefffefffefffefffe#128
  | 2096 => 0xfffefffefffefffefffefffe15140504#128
  | 2112 => 0x13120302fffefffefffefffefffefffe#128
  | 2128 => 0xfffefffefffefffe11100100fffefffe#128
  | 2144 => 0xffffff03ffffff02ffffff01ffffff00#128
  | 2160 => 0xffffff07ffffff06ffffff05ffffff04#128
  | 2176 => 0xffffff0bffffff0affffff09ffffff08#128
  | 2192 => 0xffffff0fffffff0effffff0dffffff0c#128
  | 2208 => 0xfffefffe13120302fffefffefffefffe#128
  | 2224 => 0xfffefffe11100100fffefffefffefffe#128
  | 2240 => 0x11100100fffefffefffefffefffefffe#128
  | _ => 0#128

private theorem word128OfBytesLE_leBytes128 (v : BitVec 128) :
    AsmCore.word128OfBytesLE (leBytes128 v) 0 = v := by
  rw [← AtomSep.Pure.ofLanes8_eq_word128OfBytesLE, AtomSep.Pure.leBytes128_eq_lanes8,
    AtomSep.Pure.ofLanes8_lanes8]

/-- `MlKemV5SimdBridgesWave4.simdDeinterleave4_16b` matches `Arm64.simdDeinterleaveReg`. -/
private theorem simdDeinterleave4_16b_eq_reg (sIdx : Fin 4) (c0 c1 c2 c3 : BitVec 128) :
    LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4.simdDeinterleave4_16b sIdx c0 c1 c2 c3 =
      Arm64.simdDeinterleaveReg true 0#2 4 sIdx.1 c0 c1 c2 c3 := by
  have h1 := LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4.arm64RawSimdEval_deinterleave4_16b sIdx c0 c1 c2 c3
  have h2 := ProofLib.Arm64.V4.arm64RawSimdRel_simdDeinterleave4 true 0#2 (BitVec.ofNat 2 sIdx.1)
    (by fin_cases sIdx <;> decide) c0 c1 c2 c3
  have hId : (ProofLib.Arm64.V4.SimdRawKey.simdDeinterleave true 0#2 2#2 (BitVec.ofNat 2 sIdx.1)).toRawId =
      0x0b48 + sIdx.1 := by fin_cases sIdx <;> decide
  rw [hId] at h2
  have hMod : (BitVec.ofNat 2 sIdx.1).toNat = sIdx.1 := by fin_cases sIdx <;> decide
  rw [hMod] at h2
  have hEq := ProofLib.Arm64.V4.arm64RawSimdRel_eq_of_eval h2 h1
  exact (Val.v128.inj (List.cons.inj hEq).1).symm

/-- Hardware CBD2 row expression emitted by `b152`/`b153` (uses `dup8x16` masks for `BIC.8H`). -/
private def cbdRowV5 (lo hi ah : BitVec 128) : Fin 8 → BitVec 128
  | ⟨0, _⟩ => LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h
      (lo &&& 0x00030003000300030003000300030003#128)
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h lo 2 &&&
        0x00030003000300030003000300030003#128)
  | ⟨1, _⟩ => LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h lo 4 &&&
        0x00030003000300030003000300030003#128)
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h lo 6 &&&
        0x00030003000300030003000300030003#128)
  | ⟨2, _⟩ => LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h lo 8 &&&
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xff03#16)
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h lo 10 &&&
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xffc3#16)
  | ⟨3, _⟩ => LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h lo 12 &&&
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xfff3#16)
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h lo 14)
  | ⟨4, _⟩ => LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h
      (ah &&& 0x00030003000300030003000300030003#128)
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h hi 2 &&&
        0x00030003000300030003000300030003#128)
  | ⟨5, _⟩ => LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h hi 4 &&&
        0x00030003000300030003000300030003#128)
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h hi 6 &&&
        0x00030003000300030003000300030003#128)
  | ⟨6, _⟩ => LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h hi 8 &&&
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xff03#16)
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h hi 10 &&&
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xffc3#16)
  | ⟨_ + 7, _⟩ => LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h hi 12 &&&
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xfff3#16)
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h hi 14)

private theorem cbdRowV5_eq (lo hi ah : BitVec 128) (k : Fin 8) :
    cbdRowV5 lo hi ah k = Decaps768ReencNoiseCbdPure.hwCbd2Row lo hi ah k := by
  have hff03 : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xff03#16 =
      0xff03ff03ff03ff03ff03ff03ff03ff03#128 := by decide
  have hffc3 : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xffc3#16 =
      0xffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3#128 := by decide
  have hfff3 : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xfff3#16 =
      0xfff3fff3fff3fff3fff3fff3fff3fff3#128 := by decide
  fin_cases k <;> simp only [cbdRowV5, Decaps768ReencNoiseCbdPure.hwCbd2Row, hff03, hffc3, hfff3]

/-- Hardware 8×8 transpose emitted by `b153..b156`, parameterized by opaque constant lookup `cst`. -/
private def cbdTransposeV5 (cst : Nat → BitVec 128) (r : Fin 8 → BitVec 128) : Fin 8 → BitVec 128
  | ⟨0, _⟩ => LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns64
      (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip1_8h (r 0) (r 1)) 1
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
          (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r 2) (r 3) (cst 2128)) 1)) 1
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64
        (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
          (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r 4) (r 5) (cst 2224)) 3
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
            (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r 6) (r 7) (cst 2240)) 3)) 1)
  | ⟨1, _⟩ => LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns64
      (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn2_8h (r 0) (r 1)) 1
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip1_8h (r 2) (r 3)) 1)) 1
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64
        (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
          (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r 4) (r 5) (cst 2208)) 3
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
            (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r 6) (r 7) (cst 2112)) 3)) 1)
  | ⟨2, _⟩ => LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns64
      (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
        (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r 0) (r 1) (cst 2096)) 1
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn1_8h (r 2) (r 3)) 1)) 1
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64
        (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip1_8h (r 4) (r 5)) 3
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
            (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r 6) (r 7) (cst 2080)) 3)) 1)
  | ⟨3, _⟩ => LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns64
      (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
        (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r 0) (r 1) (cst 2064)) 1
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn2_8h (r 2) (r 3)) 1)) 1
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64
        (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
          (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r 4) (r 5) (cst 2048)) 3
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
            (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip1_8h (r 6) (r 7)) 3)) 1)
  | ⟨4, _⟩ => LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns64
      (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip2_8h (r 0) (r 1)) 1
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
          (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r 2) (r 3) (cst 2032)) 1)) 1
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64
        (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn1_8h (r 4) (r 5)) 3
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
            (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r 6) (r 7) (cst 2016)) 3)) 1)
  | ⟨5, _⟩ => LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns64
      (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
        (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r 0) (r 1) (cst 2000)) 1
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip2_8h (r 2) (r 3)) 1)) 1
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64
        (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn2_8h (r 4) (r 5)) 3
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
            (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r 6) (r 7) (cst 1984)) 3)) 1)
  | ⟨6, _⟩ => LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns64
      (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
        (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r 0) (r 1) (cst 1952)) 1
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
          (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r 2) (r 3) (cst 1968)) 1)) 1
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64
        (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip2_8h (r 4) (r 5)) 3
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
            (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn1_8h (r 6) (r 7)) 3)) 1)
  | ⟨_ + 7, _⟩ => LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns64
      (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
        (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r 0) (r 1) (cst 1920)) 1
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
          (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r 2) (r 3) (cst 1936)) 1)) 1
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64
        (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
          (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r 4) (r 5) (cst 1904)) 3
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
            (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip2_8h (r 6) (r 7)) 3)) 1)

private theorem cbdTransposeV5_eq (r : Fin 8 → BitVec 128) (k : Fin 8) :
    cbdTransposeV5 cbdCstVal r k =
      Decaps768ReencNoiseCbdPure.hwTranspose8x8 (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7) k := by
  have h4a0 : AsmCore.word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4a0Atom.bytes 0 =
      0xfffefffefffefffe11100100fffefffe#128 := by decide
  have h4b0 : AsmCore.word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4b0Atom.bytes 0 =
      0x11100100fffefffefffefffefffefffe#128 := by decide
  have h4c0 : AsmCore.word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4c0Atom.bytes 0 =
      0xfffefffe11100100fffefffefffefffe#128 := by decide
  have h4d0 : AsmCore.word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4d0Atom.bytes 0 =
      0x13120302fffefffefffefffefffefffe#128 := by decide
  have h4e0 : AsmCore.word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4e0Atom.bytes 0 =
      0xfffefffe13120302fffefffefffefffe#128 := by decide
  have h4f0 : AsmCore.word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4f0Atom.bytes 0 =
      0xfffefffefffefffefffefffe15140504#128 := by decide
  have h500 : AsmCore.word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off500Atom.bytes 0 =
      0x15140504fffefffefffefffefffefffe#128 := by decide
  have h510 : AsmCore.word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off510Atom.bytes 0 =
      0xfffefffefffefffefffefffe17160706#128 := by decide
  have h520 : AsmCore.word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off520Atom.bytes 0 =
      0xfffefffe17160706fffefffefffefffe#128 := by decide
  have h530 : AsmCore.word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off530Atom.bytes 0 =
      0xfffefffefffefffe19180908fffefffe#128 := by decide
  have h540 : AsmCore.word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off540Atom.bytes 0 =
      0x19180908fffefffefffefffefffefffe#128 := by decide
  have h550 : AsmCore.word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off550Atom.bytes 0 =
      0xfffefffefffefffefffefffe1b1a0b0a#128 := by decide
  have h560 : AsmCore.word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off560Atom.bytes 0 =
      0x1b1a0b0afffefffefffefffefffefffe#128 := by decide
  have h570 : AsmCore.word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off570Atom.bytes 0 =
      0xfffefffefffefffe1d1c0d0cfffefffe#128 := by decide
  have h580 : AsmCore.word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off580Atom.bytes 0 =
      0xfffefffefffefffefffefffe1d1c0d0c#128 := by decide
  have h590 : AsmCore.word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off590Atom.bytes 0 =
      0xfffefffefffefffe1f1e0f0efffefffe#128 := by decide
  have h5a0 : AsmCore.word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off5a0Atom.bytes 0 =
      0xfffefffefffefffefffefffe1f1e0f0e#128 := by decide
  have h5b0 : AsmCore.word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off5b0Atom.bytes 0 =
      0xfffefffe1f1e0f0efffefffefffefffe#128 := by decide
  fin_cases k <;>
    simp only [cbdTransposeV5, Decaps768ReencNoiseCbdPure.hwTranspose8x8, cbdCstVal,
      h4a0, h4b0, h4c0, h4d0, h4e0, h4f0, h500, h510, h520, h530, h540, h550, h560, h570, h580, h590, h5a0, h5b0]

/-- Hardware Part A gather-and-SWAR helper matching `b151..b152`. -/
private def cbdPartAV5 (cst : Nat → BitVec 128) (w0 w1 w2 w3 : BitVec 128) :
    BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 :=
  let t1 := LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 0 w0 w1 w2 w3
  let t2 := LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 1 w0 w1 w2 w3
  let t3 := LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 2 w0 w1 w2 w3
  let t4 := LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 3 w0 w1 w2 w3
  let w0_3 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4 (cst 2144)
  let w4_7 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4 (cst 2160)
  let w8_11 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4 (cst 2176)
  let w12_15 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4 (cst 2192)
  let m55 : BitVec 128 := 0x55555555555555555555555555555555#128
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

private theorem cbdTransposeV5_congr {cst1 cst2 : Nat → BitVec 128}
    (h : ∀ k, 119 ≤ k → k < 141 → cst1 (16 * k) = cst2 (16 * k))
    (r : Fin 8 → BitVec 128) (k : Fin 8) :
    cbdTransposeV5 cst1 r k = cbdTransposeV5 cst2 r k := by
  fin_cases k <;>
    simp only [cbdTransposeV5,
      h 119 (by decide) (by decide), h 120 (by decide) (by decide), h 121 (by decide) (by decide),
      h 122 (by decide) (by decide), h 123 (by decide) (by decide), h 124 (by decide) (by decide),
      h 125 (by decide) (by decide), h 126 (by decide) (by decide), h 127 (by decide) (by decide),
      h 128 (by decide) (by decide), h 129 (by decide) (by decide), h 130 (by decide) (by decide),
      h 131 (by decide) (by decide), h 132 (by decide) (by decide), h 133 (by decide) (by decide),
      h 138 (by decide) (by decide), h 139 (by decide) (by decide), h 140 (by decide) (by decide)]

private theorem cbdPartAV5_congr {cst1 cst2 : Nat → BitVec 128}
    (h : ∀ k, 119 ≤ k → k < 141 → cst1 (16 * k) = cst2 (16 * k))
    (w0 w1 w2 w3 : BitVec 128) :
    cbdPartAV5 cst1 w0 w1 w2 w3 = cbdPartAV5 cst2 w0 w1 w2 w3 := by
  simp only [cbdPartAV5,
    h 134 (by decide) (by decide), h 135 (by decide) (by decide),
    h 136 (by decide) (by decide), h 137 (by decide) (by decide)]

private theorem cbdPartAV5_eq (bs64 : List (BitVec 8)) :
    cbdPartAV5 cbdCstVal
      (AsmCore.word128OfBytesLE bs64 0) (AsmCore.word128OfBytesLE bs64 16)
      (AsmCore.word128OfBytesLE bs64 32) (AsmCore.word128OfBytesLE bs64 48) =
    Decaps768ReencNoiseCbdPure.hwCbd2PartA bs64 := by
  have h460 : AsmCore.word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off460Atom.bytes 0 =
      0xffffff0fffffff0effffff0dffffff0c#128 := by decide
  have h470 : AsmCore.word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off470Atom.bytes 0 =
      0xffffff0bffffff0affffff09ffffff08#128 := by decide
  have h480 : AsmCore.word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off480Atom.bytes 0 =
      0xffffff07ffffff06ffffff05ffffff04#128 := by decide
  have h490 : AsmCore.word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off490Atom.bytes 0 =
      0xffffff03ffffff02ffffff01ffffff00#128 := by decide
  have hd0 := simdDeinterleave4_16b_eq_reg 0
    (AsmCore.word128OfBytesLE bs64 0) (AsmCore.word128OfBytesLE bs64 16)
    (AsmCore.word128OfBytesLE bs64 32) (AsmCore.word128OfBytesLE bs64 48)
  have hd1 := simdDeinterleave4_16b_eq_reg 1
    (AsmCore.word128OfBytesLE bs64 0) (AsmCore.word128OfBytesLE bs64 16)
    (AsmCore.word128OfBytesLE bs64 32) (AsmCore.word128OfBytesLE bs64 48)
  have hd2 := simdDeinterleave4_16b_eq_reg 2
    (AsmCore.word128OfBytesLE bs64 0) (AsmCore.word128OfBytesLE bs64 16)
    (AsmCore.word128OfBytesLE bs64 32) (AsmCore.word128OfBytesLE bs64 48)
  have hd3 := simdDeinterleave4_16b_eq_reg 3
    (AsmCore.word128OfBytesLE bs64 0) (AsmCore.word128OfBytesLE bs64 16)
    (AsmCore.word128OfBytesLE bs64 32) (AsmCore.word128OfBytesLE bs64 48)
  change _ = Arm64.simdDeinterleaveReg true 0#2 4 0 _ _ _ _ at hd0
  change _ = Arm64.simdDeinterleaveReg true 0#2 4 1 _ _ _ _ at hd1
  change _ = Arm64.simdDeinterleaveReg true 0#2 4 2 _ _ _ _ at hd2
  change _ = Arm64.simdDeinterleaveReg true 0#2 4 3 _ _ _ _ at hd3
  dsimp only [cbdPartAV5, Decaps768ReencNoiseCbdPure.hwCbd2PartA, cbdCstVal]
  rw [h460, h470, h480, h490, hd0, hd1, hd2, hd3]
  rfl

private theorem cbd_partB_out_eq (bs64 : List (BitVec 8)) (cstF : Nat → BitVec 128)
    (hCstF : ∀ k, 119 ≤ k → k < 141 → cstF (16 * k) = cbdCstVal (16 * k)) (m : Fin 16) :
    let partA := cbdPartAV5 cstF (AsmCore.word128OfBytesLE bs64 0) (AsmCore.word128OfBytesLE bs64 16)
      (AsmCore.word128OfBytesLE bs64 32) (AsmCore.word128OfBytesLE bs64 48)
    let r0 := cbdRowV5 partA.1 partA.2.1 partA.2.2.1
    let r1 := cbdRowV5 partA.2.2.2.1 partA.2.2.2.2.1 partA.2.2.2.2.2
    (if h : m.1 < 8 then cbdTransposeV5 cstF r0 ⟨m.1, h⟩
     else cbdTransposeV5 cstF r1 ⟨m.1 - 8, by omega⟩) =
    Decaps768ReencNoiseCbdPure.hwCbd2OutVec bs64 m := by
  dsimp only [Decaps768ReencNoiseCbdPure.hwCbd2OutVec]
  have hPA : cbdPartAV5 cstF (AsmCore.word128OfBytesLE bs64 0) (AsmCore.word128OfBytesLE bs64 16)
      (AsmCore.word128OfBytesLE bs64 32) (AsmCore.word128OfBytesLE bs64 48) =
      Decaps768ReencNoiseCbdPure.hwCbd2PartA bs64 :=
    (cbdPartAV5_congr hCstF _ _ _ _).trans (cbdPartAV5_eq bs64)
  rw [hPA]
  generalize Decaps768ReencNoiseCbdPure.hwCbd2PartA bs64 = tup
  rcases tup with ⟨lo0, hi0, ah0, lo1, hi1, ah1⟩
  dsimp only [Decaps768ReencNoiseCbdPure.hwCbd2PartB]
  by_cases hm : m.1 < 8
  · simp only [hm, ↓reduceDIte, cbdTransposeV5_congr hCstF, cbdTransposeV5_eq, cbdRowV5_eq]
  · simp only [hm, ↓reduceDIte, cbdTransposeV5_congr hCstF, cbdTransposeV5_eq, cbdRowV5_eq]

private def b151ArgsVals (base sHatC zetaBase shaC cVal : BitVec 64) (j : Fin 2) : List Val :=
  [.int .w64 20159#64, .int .w64 cVal, .int .w64 (cVal + 1#64), .int .w64 (sHatC + 16#64),
   .int .w64 (base + 17424#64), .int .w64 64855#64, .int .w64 1017#64, .int .w64 732#64,
   .int .w64 55004#64, .int .w64 (base + 30032#64), .int .w64 37463#64, .int .w64 zetaBase,
   .int .w64 24313#64, .int .w64 sHatC, .int .w64 608#64,
   .int .w64 (shaC + BitVec.ofNat 64 (64 * j.1)),
   .int .w64 63994#64, .int .w64 18426#64, .int .w64 411#64, .int .w64 8859#64,
   .int .w64 26675#64, .int .w64 63965#64, .int .w64 62209#64, .int .w64 49373#64,
   .int .w64 (zetaBase + 128#64), .int .w64 (BitVec.ofNat 64 (256 * j.1)), .int .w64 shaC,
   .int .w64 21438#64, .int .w64 39294#64, .int .w64 8800#64]

private def b157ArgsVals (base sHatC zetaBase shaC cVal : BitVec 64) : List Val :=
  [.int .w64 20159#64, .int .w64 cVal, .int .w64 (cVal + 1#64), .int .w64 (sHatC + 16#64),
   .int .w64 (base + 17424#64), .int .w64 64855#64, .int .w64 1017#64, .int .w64 732#64,
   .int .w64 55004#64, .int .w64 (base + 30032#64), .int .w64 37463#64, .int .w64 zetaBase,
   .int .w64 24313#64, .int .w64 sHatC, .int .w64 608#64,
   .int .w64 63994#64, .int .w64 18426#64, .int .w64 411#64, .int .w64 8859#64,
   .int .w64 26675#64, .int .w64 63965#64, .int .w64 62209#64, .int .w64 49373#64,
   .int .w64 (zetaBase + 128#64), .int .w64 shaC,
   .int .w64 21438#64, .int .w64 39294#64, .int .w64 8800#64]

/-- Step `b150` (`72` ops) on `[base (17936 B)]`: zeroes `[17424..17936)` (`0x4410..0x4610`),
    preserves `[0..17424)` byte-for-byte, and jumps to `b151` with `j = 0`. -/
private def b150InSenv (base sHatC zetaBase shaC cVal : BitVec 64) : List SymVal :=
  (b150ArgsVals base sHatC zetaBase shaC cVal).map .val

set_option maxRecDepth 8192 in
private theorem b150_step_ok (base sHatC zetaBase shaC cVal : BitVec 64) (ch : Nat → BitVec 128) :
    let sb0 : SymBuf := { base := base, len := 17936, dq := .full, constBytes := none,
                          chunk16 := some ch, cache16 := [], cache8 := [] }
    ∃ e150 c150,
      stepMlKemOpsFast (fun _ => none) noiseSAllocaMap b150Ops
        (b150InSenv base sHatC zetaBase shaC cVal).reverse [sb0] =
        some (e150, [{ sb0 with cache16 := c150 }]) ∧
      ([66, 65, 34, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 32, 52, 51, 50, 49, 48, 47,
        46, 45, 44, 36, 43, 42, 41, 40].map (symEnvGet e150)) =
        [.val (.int .w64 20159#64), .val (.int .w64 cVal), .val (.int .w64 (cVal + 1#64)),
         .val (.int .w64 (sHatC + 16#64)), .val (.int .w64 (base + 17424#64)),
         .val (.int .w64 64855#64), .val (.int .w64 1017#64), .val (.int .w64 732#64),
         .val (.int .w64 55004#64), .val (.int .w64 (base + 30032#64)),
         .val (.int .w64 37463#64), .val (.int .w64 zetaBase), .val (.int .w64 24313#64),
         .val (.int .w64 sHatC), .val (.int .w64 608#64), .val (.int .w64 (0#64 ||| shaC)),
         .val (.int .w64 63994#64), .val (.int .w64 18426#64), .val (.int .w64 411#64),
         .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
         .val (.int .w64 62209#64), .val (.int .w64 49373#64), .val (.int .w64 (zetaBase + 128#64)),
         .val (.int .w64 0#64), .val (.int .w64 shaC),
         .val (.int .w64 21438#64), .val (.int .w64 39294#64), .val (.int .w64 8800#64)] ∧
      (∀ k : Fin 32, lookupNat c150 (17424 + 16 * k.1) = some 0#128) ∧
      c150.all (fun p => decide (17424 ≤ p.1)) = true := by
  refine ⟨_, _, rfl, rfl, fun k => by fin_cases k <;> rfl, rfl⟩

private theorem lookupNat_none_of_ge {l : List (Nat × BitVec 128)} {bound x : Nat}
    (hAll : l.all (fun p => decide (bound ≤ p.1)) = true) (hx : x < bound) :
    lookupNat l x = none := by
  induction l with
  | nil => rfl
  | cons p tl ih =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hAll
      have hne : p.1.beq x = false := by
        cases h : p.1.beq x
        · rfl
        · exfalso; have := Nat.eq_of_beq_eq_true h; omega
      simp only [lookupNat, hne, Bool.false_eq_true, ↓reduceIte]
      exact ih hAll.2

private theorem b150_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base sHatC zetaBase shaC cVal : BitVec 64}
    (hAb0 : ab 0 = base)
    {bs : List (BitVec 8)} (hL : bs.length = 17936)
    (hCont : ∀ bs', bs'.length = 17936 →
      (∀ idx < 17424, bs'[idx]? = bs[idx]?) →
      (∀ k : Fin 32, (bs'.drop (17424 + 16 * k.1)).take 16 = leBytes128 0#128) →
      BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 151
        (b151ArgsVals base sHatC zetaBase shaC cVal 0) rs [.init base .full bs'] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 150
      (b150ArgsVals base sHatC zetaBase shaC cVal) rs [.init base .full bs] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun _ => base
  let ch : Nat → BitVec 128 := fun k => AsmCore.word128OfBytesLE bs (16 * k)
  let sb0 : SymBuf := { base := base, len := 17936, dq := .full, constBytes := none,
                        chunk16 := some ch, cache16 := [], cache8 := [] }
  have hBlk150 : mlkemV5GenKp_l1.blocks[150]? = some (mlkemV5GenKp_l1.blocks[150]?.getD default) := rfl
  have hT150 : (mlkemV5GenKp_l1.blocks[150]?.getD default).term =
      .br 151 [66, 65, 34, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 32, 52, 51, 50, 49,
        48, 47, 46, 45, 44, 36, 43, 42, 41, 40] := rfl
  have hMatch0 : SymBufsMatch [sb0] [.init base .full bs] := by
    refine MlKemV5BufSim.symBufsMatch_cons ?_ MlKemV5BufSim.symBufsMatch_nil
    refine ⟨bs, rfl, hL, by dsimp only [sb0]; decide,
      fun _ h => by simp [sb0] at h,
      fun _ _ h => by simp [sb0, lookupNat] at h,
      fun _ _ h => by simp [sb0, lookupNat] at h,
      fun f k hf _ hBnd => ?_⟩
    simp only [sb0, Option.some.injEq] at hf hBnd; subst hf
    rw [val_encodeLE_w128]
    exact (leBytes128_eq_drop_take_word128 (by omega)).symm
  have hAlloca0 : ∀ slot sv, noiseSAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv hS; cases slot with
    | zero => simp [noiseSAllocaMap] at hS; subst hS; simp [SymVal.eval, bases, hAb0]
    | succ _ => simp [noiseSAllocaMap] at hS
  have hBases0 : ∀ i sb, ([sb0])[i]? = some sb → sb.base = bases i := by
    intro i sb h; cases i with
    | zero => simp at h; subst h; rfl
    | succ _ => simp at h
  have hArgs150 : b150ArgsVals base sHatC zetaBase shaC cVal =
      (b150InSenv base sHatC zetaBase shaC cVal).map (SymVal.eval bases) := by
    simp [b150InSenv, List.map_map, Function.comp_def, SymVal.eval]
  rw [hArgs150]
  obtain ⟨e150, c150, hStep150, hOut150, hZero150, hGe150⟩ :=
    b150_step_ok base sHatC zetaBase shaC cVal ch
  refine bufReaches_br_of_stepMlKemOpsFast (bases := bases) hBlk150 hT150
    hBases0 (fun _ _ h => by cases h) hAlloca0 hStep150 hMatch0 ?_
  intro m150 hMatch150
  rw [hOut150]
  have hOutArgsEq :
      ([SymVal.val (.int .w64 20159#64), .val (.int .w64 cVal), .val (.int .w64 (cVal + 1#64)),
         .val (.int .w64 (sHatC + 16#64)), .val (.int .w64 (base + 17424#64)),
         .val (.int .w64 64855#64), .val (.int .w64 1017#64), .val (.int .w64 732#64),
         .val (.int .w64 55004#64), .val (.int .w64 (base + 30032#64)),
         .val (.int .w64 37463#64), .val (.int .w64 zetaBase), .val (.int .w64 24313#64),
         .val (.int .w64 sHatC), .val (.int .w64 608#64), .val (.int .w64 (0#64 ||| shaC)),
         .val (.int .w64 63994#64), .val (.int .w64 18426#64), .val (.int .w64 411#64),
         .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
         .val (.int .w64 62209#64), .val (.int .w64 49373#64), .val (.int .w64 (zetaBase + 128#64)),
         .val (.int .w64 0#64), .val (.int .w64 shaC),
         .val (.int .w64 21438#64), .val (.int .w64 39294#64), .val (.int .w64 8800#64)].map (SymVal.eval bases)) =
      b151ArgsVals base sHatC zetaBase shaC cVal 0 := by
    simp [b151ArgsVals, SymVal.eval, BitVec.zero_or]
  rw [hOutArgsEq]
  obtain ⟨cell, rest, rfl, hM0, hNil⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hMatch150
  have hRest : rest = [] := MlKemV5BufSim.symBufsMatch_nil_elim hNil
  subst hRest
  obtain ⟨bs', rfl, hL', _, _, hC16, _, hCh16⟩ := hM0
  dsimp only [sb0] at hL' hC16 hCh16
  refine hCont bs' hL' (fun idx hIdx => ?_) (fun k => ?_)
  · have hCh := hCh16 ch (idx / 16) rfl (lookupNat_none_of_ge hGe150 (by omega)) (by omega)
    rw [val_encodeLE_w128] at hCh
    have hSl : (bs'.drop (16 * (idx / 16))).take 16 = (bs.drop (16 * (idx / 16))).take 16 :=
      hCh.trans (leBytes128_eq_drop_take_word128 (by omega))
    have hElem := congrArg (fun l => l[idx % 16]?) hSl
    simp only [List.getElem?_take, show idx % 16 < 16 by omega, ↓reduceIte, List.getElem?_drop,
      show 16 * (idx / 16) + idx % 16 = idx by omega] at hElem
    exact hElem
  · have ⟨_, _, hSl⟩ := hC16 (17424 + 16 * k.1) 0#128 (hZero150 k)
    rw [hSl, val_encodeLE_w128]

/-- 4-buffer symbolic layout for `b151..b156`:
    - Buf 0: `[base, 2256)` (`0x000..0x8d0`: scratch `[1536..1904)` + read-only 24 `cbd2Cst` slots)
    - Buf 1: `[base + 29960#64, 8)` (`x29 - 72`: `.w64` spill slot for `sHatC + 16#64`)
    - Buf 2: `[shaC, 128)` (read-only 128 B SHAKE256 output for poly `c`)
    - Buf 3: `[base + 17424#64, 512)` (512 B CBD2 output poly buffer) -/
private def cbd4Bases (base shaC : BitVec 64) : Nat → BitVec 64
  | 0 => base
  | 1 => base + 29960#64
  | 2 => shaC
  | 3 => base + 17424#64
  | _ => 0#64

private def cbd4Bufs (base shaC : BitVec 64) (preCh shaCh polyCh : Nat → BitVec 128)
    (c0 : List (Nat × BitVec 128)) (c8_1 : List (Nat × BitVec 64)) (c3 : List (Nat × BitVec 128)) :
    List SymBuf :=
  [{ base := base, len := 2256, dq := .full, constBytes := none, chunk16 := some preCh, cache16 := c0, cache8 := [] },
   { base := base + 29960#64, len := 8, dq := .full, constBytes := none, chunk16 := none, cache16 := [], cache8 := c8_1 },
   { base := shaC, len := 128, dq := .full, constBytes := none, chunk16 := some shaCh, cache16 := [], cache8 := [] },
   { base := base + 17424#64, len := 512, dq := .full, constBytes := none, chunk16 := some polyCh, cache16 := c3, cache8 := [] }]

private def b151InSenv (sHatC zetaBase cVal : BitVec 64) (j : Fin 2) : List SymVal :=
  [.val (.int .w64 20159#64), .val (.int .w64 cVal), .val (.int .w64 (cVal + 1#64)),
   .val (.int .w64 (sHatC + 16#64)), .ptr 3 0, .val (.int .w64 64855#64),
   .val (.int .w64 1017#64), .val (.int .w64 732#64), .val (.int .w64 55004#64),
   .ptr 1 72, .val (.int .w64 37463#64), .val (.int .w64 zetaBase),
   .val (.int .w64 24313#64), .val (.int .w64 sHatC), .val (.int .w64 608#64),
   .ptr 2 (64 * j.1), .val (.int .w64 63994#64), .val (.int .w64 18426#64),
   .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
   .val (.int .w64 63965#64), .val (.int .w64 62209#64), .val (.int .w64 49373#64),
   .val (.int .w64 (zetaBase + 128#64)), .val (.int .w64 (BitVec.ofNat 64 (256 * j.1))),
   .ptr 2 0, .val (.int .w64 21438#64), .val (.int .w64 39294#64), .val (.int .w64 8800#64)]

private def b152InSenv (sHatC zetaBase cVal : BitVec 64) (j : Fin 2)
    (s0 s1 ah4_0 e1 o1 e2 o2 e3 o3 : BitVec 128) : List SymVal :=
  [.val (.int .w64 20159#64), .val (.int .w64 cVal), .val (.int .w64 (cVal + 1#64)),
   .ptr 0 1824, .ptr 3 0, .val (.int .w64 64855#64),
   .val (.int .w64 1017#64), .val (.int .w64 732#64), .val (.int .w64 55004#64),
   .ptr 1 72, .val (.int .w64 37463#64), .val (.int .w64 zetaBase),
   .val (.int .w64 24313#64), .val (.int .w64 sHatC), .val (.int .w64 608#64),
   .val (.v128 s1), .val (.v128 e3), .val (.v128 s0), .val (.v128 ah4_0), .val (.v128 e2),
   .ptr 2 (64 * j.1 + 64), .val (.v128 o1), .val (.v128 o3), .val (.v128 o2), .val (.v128 e1),
   .val (.int .w64 63994#64), .val (.int .w64 18426#64), .val (.int .w64 411#64),
   .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
   .val (.int .w64 62209#64), .val (.int .w64 49373#64), .val (.int .w64 (zetaBase + 128#64)),
   .val (.int .w64 (BitVec.ofNat 64 (256 * j.1))), .ptr 2 0, .ptr 0 1824,
   .val (.int .w64 21438#64), .val (.int .w64 39294#64), .val (.int .w64 8800#64)]

private def b153InSenv (sHatC zetaBase cVal : BitVec 64) (j : Fin 2)
    (cst : Nat → BitVec 128) (lo0 hi0 ah0 lo1 hi1 ah1 : BitVec 128) : List SymVal :=
  let m03 : BitVec 128 := 0x00030003000300030003000300030003#128
  [.val (.int .w64 20159#64), .val (.int .w64 cVal), .val (.int .w64 (cVal + 1#64)),
   .ptr 0 1824, .ptr 3 0, .val (.int .w64 64855#64),
   .val (.int .w64 1017#64), .val (.int .w64 732#64), .val (.int .w64 55004#64),
   .ptr 1 72,
   .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h hi0 14)),
   .val (.int .w64 37463#64), .val (.int .w64 zetaBase),
   .val (.int .w64 24313#64), .val (.int .w64 sHatC), .val (.int .w64 608#64),
   .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h hi1 10)),
   .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h hi1 4 &&& m03)),
   .val (.v128 (cst 1904)),
   .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h hi0 12 &&&
     LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xfff3#16)),
   .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h hi0 2 &&& m03)),
   .val (.v128 (cbdRowV5 lo0 hi0 ah0 3)),
   .val (.v128 hi0),
   .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h hi0 6 &&& m03)),
   .val (.v128 (cbdRowV5 lo1 hi1 ah1 0)),
   .val (.v128 (cbdRowV5 lo1 hi1 ah1 1)),
   .val (.v128 (ah1 &&& m03)),
   .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h lo0 8)),
   .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h hi1 2 &&& m03)),
   .val (.v128 (cbdRowV5 lo0 hi0 ah0 0)),
   .val (.v128 (cbdRowV5 lo0 hi0 ah0 1)),
   .ptr 2 (64 * j.1 + 64),
   .val (.v128 (ah0 &&& m03)),
   .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h lo0 10)),
   .val (.v128 (cbdRowV5 lo1 hi1 ah1 2)),
   .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h hi0 4 &&& m03)),
   .val (.v128 hi1),
   .val (.v128 (cbdRowV5 lo1 hi1 ah1 3)),
   .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h hi1 6 &&& m03)),
   .val (.int .w64 63994#64), .val (.int .w64 18426#64), .val (.int .w64 411#64),
   .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
   .val (.int .w64 62209#64), .val (.int .w64 49373#64), .val (.int .w64 (zetaBase + 128#64)),
   .val (.int .w64 (BitVec.ofNat 64 (256 * j.1))), .ptr 2 0, .ptr 0 1824,
   .val (.int .w64 21438#64), .val (.int .w64 39294#64), .val (.int .w64 8800#64)]

private def b154InSenv (sHatC zetaBase cVal : BitVec 64) (j : Fin 2)
    (cst : Nat → BitVec 128) (r0 r1 : Fin 8 → BitVec 128) : List SymVal :=
  [.val (.int .w64 20159#64), .val (.int .w64 cVal), .val (.int .w64 (cVal + 1#64)),
   .ptr 0 1824, .ptr 3 0, .val (.int .w64 64855#64),
   .val (.int .w64 1017#64), .val (.int .w64 732#64), .val (.int .w64 55004#64),
   .ptr 1 72,
   .val (.v128 (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r1 6) (r1 7) (cst 2240))),
   .val (.int .w64 37463#64), .val (.int .w64 zetaBase),
   .val (.int .w64 24313#64), .val (.int .w64 sHatC), .val (.int .w64 608#64),
   .val (.v128 (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r0 2) (r0 3) (cst 2032))),
   .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn2_8h (r0 2) (r0 3))),
   .val (.v128 (cst 1904)),
   .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip1_8h (r1 0) (r1 1))),
   .val (.v128 (cst 2048)),
   .val (.v128 (r0 2)), .val (.v128 (r0 3)), .val (.v128 (r0 6)), .val (.v128 (r0 7)),
   .val (.v128 (cst 1968)), .val (.v128 (cst 1920)),
   .val (.v128 (r1 0)), .val (.v128 (r1 1)),
   .val (.v128 (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r1 4) (r1 5) (cst 2224))),
   .val (.v128 (cst 1984)),
   .val (.v128 (r1 4)), .val (.v128 (r1 5)), .val (.v128 (r1 6)), .val (.v128 (r1 7)),
   .val (.v128 (r0 0)), .val (.v128 (r0 1)),
   .ptr 2 (64 * j.1 + 64),
   .val (.v128 (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r1 2) (r1 3) (cst 2128))),
   .val (.v128 (cst 2032)), .val (.v128 (r1 2)), .val (.v128 (cst 2096)), .val (.v128 (cst 2000)),
   .val (.bool (j.1 == 1)),
   .val (.v128 (r1 3)), .val (.v128 (cst 1952)),
   .val (.int .w64 63994#64), .val (.int .w64 18426#64), .val (.int .w64 411#64),
   .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
   .val (.int .w64 62209#64), .val (.int .w64 49373#64), .val (.int .w64 (zetaBase + 128#64)),
   .val (.int .w64 (BitVec.ofNat 64 (256 * j.1 + 256))), .ptr 2 0, .ptr 3 (256 * j.1),
   .val (.int .w64 21438#64), .val (.int .w64 39294#64), .val (.int .w64 8800#64)]

private def b153OutScratch (cst : Nat → BitVec 128) (r0 : Fin 8 → BitVec 128) :
    List (Nat × BitVec 128) :=
  [(1744, LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
     (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r0 0) (r0 1) (cst 1952)) 1
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
       (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r0 2) (r0 3) (cst 1968)) 1)),
   (1776, LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
     (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r0 0) (r0 1) (cst 2000)) 1
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
       (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip2_8h (r0 2) (r0 3)) 1)),
   (1760, LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r0 0) (r0 1) (cst 2096)),
   (1696, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip2_8h (r0 0) (r0 1)),
   (1856, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn2_8h (r0 0) (r0 1)),
   (1872, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip1_8h (r0 2) (r0 3)),
   (1792, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn1_8h (r0 2) (r0 3)),
   (1888, LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r0 2) (r0 3) (cst 2128)),
   (1840, r0 5),
   (1824, r0 4),
   (1808, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip1_8h (r0 0) (r0 1))]

private def b155InSenv (sHatC zetaBase cVal : BitVec 64) (j : Fin 2)
    (cst : Nat → BitVec 128) (r0 r1 : Fin 8 → BitVec 128) : List SymVal :=
  [.val (.int .w64 20159#64), .val (.int .w64 cVal), .val (.int .w64 (cVal + 1#64)),
   .ptr 0 1824, .ptr 3 0, .val (.int .w64 64855#64),
   .val (.int .w64 1017#64), .val (.int .w64 732#64), .val (.int .w64 55004#64),
   .ptr 1 72,
   .val (.v128 (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
     (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r1 0) (r1 1) (cst 1952)) 1
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
       (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r1 2) (r1 3) (cst 1968)) 1))),
   .val (.int .w64 37463#64), .val (.int .w64 zetaBase),
   .val (.int .w64 24313#64), .val (.int .w64 sHatC), .val (.int .w64 608#64),
   .val (.v128 (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn1_8h (r1 4) (r1 5)) 3
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
       (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r1 6) (r1 7) (cst 2016)) 3))),
   .val (.v128 (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r1 0) (r1 1) (cst 2064))),
   .val (.v128 (cst 1904)),
   .val (.v128 (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip1_8h (r1 0) (r1 1)) 1
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
       (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r1 2) (r1 3) (cst 2128)) 1))),
   .val (.v128 (cst 2048)),
   .val (.v128 (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r1 6) (r1 7) (cst 2112))),
   .val (.v128 (r0 6)), .val (.v128 (r0 7)),
   .val (.v128 (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r1 0) (r1 1) (cst 2096))),
   .val (.v128 (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
     (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r1 0) (r1 1) (cst 1920)) 1
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
       (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r1 2) (r1 3) (cst 1936)) 1))),
   .val (.v128 (cst 2112)), .val (.v128 (cst 2080)), .val (.v128 (cst 1984)),
   .val (.v128 (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r1 4) (r1 5) (cst 2048))),
   .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip1_8h (r1 6) (r1 7))),
   .val (.v128 (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r1 4) (r1 5) (cst 2208))),
   .val (.v128 (cst 2016)),
   .ptr 2 (64 * j.1 + 64),
   .val (.v128 (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
     (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r1 4) (r1 5) (cst 1904)) 3
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
       (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip2_8h (r1 6) (r1 7)) 3))),
   .val (.v128 (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn2_8h (r1 4) (r1 5)) 3
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
       (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r1 6) (r1 7) (cst 1984)) 3))),
   .val (.v128 (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip2_8h (r1 4) (r1 5)) 3
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
       (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn1_8h (r1 6) (r1 7)) 3))),
   .val (.v128 (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip2_8h (r1 0) (r1 1)) 1
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
       (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r1 2) (r1 3) (cst 2032)) 1))),
   .val (.v128 (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip1_8h (r1 4) (r1 5)) 3
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
       (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r1 6) (r1 7) (cst 2080)) 3))),
   .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn2_8h (r1 0) (r1 1))),
   .val (.bool (j.1 == 1)),
   .val (.v128 (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
     (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r1 0) (r1 1) (cst 2000)) 1
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
       (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip2_8h (r1 2) (r1 3)) 1))),
   .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip1_8h (r1 2) (r1 3))),
   .val (.int .w64 63994#64), .val (.int .w64 18426#64), .val (.int .w64 411#64),
   .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
   .val (.int .w64 62209#64), .val (.int .w64 49373#64), .val (.int .w64 (zetaBase + 128#64)),
   .val (.int .w64 (BitVec.ofNat 64 (256 * j.1 + 256))), .ptr 2 0, .ptr 3 (256 * j.1),
   .val (.int .w64 21438#64), .val (.int .w64 39294#64), .val (.int .w64 8800#64)]

private def b154OutScratch (cst : Nat → BitVec 128) (r0 r1 : Fin 8 → BitVec 128) :
    List (Nat × BitVec 128) :=
  [(1536, LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r1 2) (r1 3) (cst 1968)),
   (1552, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip2_8h (r1 2) (r1 3)),
   (1568, LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r1 2) (r1 3) (cst 2032)),
   (1584, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn2_8h (r1 2) (r1 3)),
   (1648, LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r0 0) (r0 1) (cst 1920)),
   (1600, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn1_8h (r1 2) (r1 3)),
   (1712, LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r0 0) (r0 1) (cst 2064)),
   (1632, LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
     (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r1 4) (r1 5) (cst 2224)) 3
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
       (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r1 6) (r1 7) (cst 2240)) 3)),
   (1664, LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r0 2) (r0 3) (cst 1936)),
   (1616, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip1_8h (r1 2) (r1 3)),
   (1728, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn2_8h (r0 2) (r0 3)),
   (1680, LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r0 2) (r0 3) (cst 2032))] ++
  b153OutScratch cst r0

private def b156InSenv (sHatC zetaBase cVal : BitVec 64) (j : Fin 2)
    (cst : Nat → BitVec 128) (r0 : Fin 8 → BitVec 128) : List SymVal :=
  [.val (.int .w64 20159#64), .val (.int .w64 cVal), .val (.int .w64 (cVal + 1#64)),
   .ptr 3 0, .val (.int .w64 64855#64),
   .val (.int .w64 1017#64), .val (.int .w64 732#64), .val (.int .w64 55004#64),
   .ptr 1 72,
   .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn2_8h (r0 0) (r0 1))),
   .val (.int .w64 37463#64), .val (.int .w64 zetaBase),
   .val (.int .w64 24313#64), .val (.int .w64 sHatC), .val (.int .w64 608#64),
   .val (.v128 (cbdTransposeV5 cst r0 6)),
   .val (.v128 (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn1_8h (r0 4) (r0 5)) 3
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
       (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r0 6) (r0 7) (cst 2016)) 3))),
   .val (.v128 (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip1_8h (r0 4) (r0 5)) 3
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
       (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r0 6) (r0 7) (cst 2080)) 3))),
   .val (.v128 (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r0 4) (r0 5) (cst 2224))),
   .val (.v128 (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
     (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r0 0) (r0 1) (cst 2064)) 1
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
       (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn2_8h (r0 2) (r0 3)) 1))),
   .val (.v128 (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip2_8h (r0 0) (r0 1)) 1
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
       (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r0 2) (r0 3) (cst 2032)) 1))),
   .val (.v128 (cbdTransposeV5 cst r0 7)),
   .ptr 2 (64 * j.1 + 64),
   .val (.v128 (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r0 6) (r0 7) (cst 2240))),
   .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip1_8h (r0 2) (r0 3))),
   .val (.v128 (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn2_8h (r0 4) (r0 5)) 3
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
       (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r0 6) (r0 7) (cst 1984)) 3))),
   .val (.v128 (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
     (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r0 4) (r0 5) (cst 2048)) 3
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
       (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip1_8h (r0 6) (r0 7)) 3))),
   .val (.v128 (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
     (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r0 4) (r0 5) (cst 2208)) 3
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
       (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r0 6) (r0 7) (cst 2112)) 3))),
   .val (.bool (j.1 == 1)),
   .val (.v128 (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
     (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b (r0 0) (r0 1) (cst 2096)) 1
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
       (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn1_8h (r0 2) (r0 3)) 1))),
   .val (.int .w64 63994#64), .val (.int .w64 18426#64), .val (.int .w64 411#64),
   .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
   .val (.int .w64 62209#64), .val (.int .w64 49373#64), .val (.int .w64 (zetaBase + 128#64)),
   .val (.int .w64 (BitVec.ofNat 64 (256 * j.1 + 256))), .ptr 2 0, .ptr 3 (256 * j.1),
   .val (.int .w64 21438#64), .val (.int .w64 39294#64), .val (.int .w64 8800#64)]

set_option maxRecDepth 8192 in
private theorem b151_step_ok (base sHatC zetaBase shaC cVal : BitVec 64) (j : Fin 2)
    (preCh shaCh polyCh : Nat → BitVec 128) :
    let cst : Nat → BitVec 128 := fun off => preCh (off / 16)
    let w0 := shaCh (4 * j.1)
    let w1 := shaCh (4 * j.1 + 1)
    let w2 := shaCh (4 * j.1 + 2)
    let w3 := shaCh (4 * j.1 + 3)
    let t1 := LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 0 w0 w1 w2 w3
    let t2 := LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 1 w0 w1 w2 w3
    let t3 := LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 2 w0 w1 w2 w3
    let t4 := LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 3 w0 w1 w2 w3
    let w0_3 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4 (cst 2144)
    let w4_7 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4 (cst 2160)
    let w8_11 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4 (cst 2176)
    let w12_15 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4 (cst 2192)
    let m55 : BitVec 128 := 0x55555555555555555555555555555555#128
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
    let ah4_0 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAddhn4h e0 o0
    ∃ e151,
      stepMlKemOpsFast (fun _ => none) noiseSAllocaMap b151Ops
        (b151InSenv sHatC zetaBase cVal j).reverse
        (cbd4Bufs base shaC preCh shaCh polyCh [] [] []) =
        some (e151, cbd4Bufs base shaC preCh shaCh polyCh [] [(0, sHatC + 16#64)] []) ∧
      ([113, 112, 111, 56, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 2, 4, 1, 0, 3,
        68, 11, 5, 8, 6, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 67, 86, 85, 84].map (symEnvGet e151)) =
        b152InSenv sHatC zetaBase cVal j s0 s1 ah4_0 e1 o1 e2 o2 e3 o3 := by
  fin_cases j <;> exact ⟨_, rfl, rfl⟩

set_option maxRecDepth 8192 in
private theorem b152_step_ok (base sHatC zetaBase shaC cVal : BitVec 64) (j : Fin 2)
    (preCh shaCh polyCh : Nat → BitVec 128)
    (s0 s1 ah4_0 e1 o1 e2 o2 e3 o3 : BitVec 128) :
    let cst : Nat → BitVec 128 := fun off => preCh (off / 16)
    let s2 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAdd4s e2 o2
    let s3 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAdd4s e3 o3
    let lo0 := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUzp1_8h s0 s1
    let hi0 := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUzp2_8h s0 s1
    let ah0 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAddhn2_8h ah4_0 e1 o1
    let lo1 := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUzp1_8h s2 s3
    let hi1 := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUzp2_8h s2 s3
    let ah1 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAddhn2_8h
      (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAddhn4h e2 o2) e3 o3
    ∃ e152,
      stepMlKemOpsFast (fun _ => none) noiseSAllocaMap b152Ops
        (b152InSenv sHatC zetaBase cVal j s0 s1 ah4_0 e1 o1 e2 o2 e3 o3).reverse
        (cbd4Bufs base shaC preCh shaCh polyCh [] [(0, sHatC + 16#64)] []) =
        some (e152, cbd4Bufs base shaC preCh shaCh polyCh
          [(1888, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h hi0 14)]
          [(0, sHatC + 16#64)] []) ∧
      ([105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 0, 95, 94, 93, 92, 91, 36, 7, 8, 11, 2,
        16, 61, 5, 18, 26, 6, 12, 3, 20, 23, 85, 21, 37, 17, 10, 58, 25, 4, 80, 79, 78, 77, 76,
        75, 74, 73, 72, 71, 70, 69, 68, 67, 66].map (symEnvGet e152)) =
        b153InSenv sHatC zetaBase cVal j cst lo0 hi0 ah0 lo1 hi1 ah1 := by
  fin_cases j <;> exact ⟨_, rfl, rfl⟩

set_option maxRecDepth 8192 in
private theorem b153_step_ok (base sHatC zetaBase shaC cVal : BitVec 64) (j : Fin 2)
    (preCh shaCh polyCh : Nat → BitVec 128)
    (lo0 hi0 ah0 lo1 hi1 ah1 : BitVec 128) :
    let cst : Nat → BitVec 128 := fun off => preCh (off / 16)
    let r0 := cbdRowV5 lo0 hi0 ah0
    let r1 := cbdRowV5 lo1 hi1 ah1
    ∃ e153 c153,
      stepMlKemOpsFast (fun _ => none) noiseSAllocaMap b153Ops
        (b153InSenv sHatC zetaBase cVal j cst lo0 hi0 ah0 lo1 hi1 ah1).reverse
        (cbd4Bufs base shaC preCh shaCh polyCh
          [(1888, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUshr8h hi0 14)]
          [(0, sHatC + 16#64)] []) =
        some (e153, cbd4Bufs base shaC preCh shaCh polyCh c153 [(0, sHatC + 16#64)] []) ∧
      ([136, 135, 134, 133, 132, 131, 130, 129, 128, 127, 5, 125, 124, 123, 122, 121, 7, 4, 118,
        31, 64, 72, 115, 28, 77, 26, 0, 112, 111, 37, 70, 59, 75, 47, 58, 107, 106, 105, 11, 13,
        102, 22, 45, 40, 99, 73, 97, 96, 95, 94, 93, 92, 91, 90, 89, 49, 87, 51, 85, 84, 83].map (symEnvGet e153)) =
        b154InSenv sHatC zetaBase cVal j cst r0 r1 ∧
      c153 = b153OutScratch cst r0 := by
  fin_cases j <;> exact ⟨_, _, rfl, rfl, rfl⟩

set_option maxRecDepth 8192 in
private theorem b154_step_ok (base sHatC zetaBase shaC cVal : BitVec 64) (j : Fin 2)
    (preCh shaCh polyCh : Nat → BitVec 128)
    (r0 r1 : Fin 8 → BitVec 128) :
    let cst : Nat → BitVec 128 := fun off => preCh (off / 16)
    ∃ e154 c154,
      stepMlKemOpsFast (fun _ => none) noiseSAllocaMap b154Ops
        (b154InSenv sHatC zetaBase cVal j cst r0 r1).reverse
        (cbd4Bufs base shaC preCh shaCh polyCh (b153OutScratch cst r0) [(0, sHatC + 16#64)] []) =
        some (e154, cbd4Bufs base shaC preCh shaCh polyCh c154 [(0, sHatC + 16#64)] []) ∧
      ([134, 133, 132, 131, 130, 129, 128, 127, 126, 125, 6, 123, 122, 121, 120, 119, 10, 59,
        116, 73, 114, 40, 111, 110, 31, 3, 46, 50, 104, 16, 19, 18, 53, 97, 13, 34, 1, 7, 0,
        41, 91, 2, 4, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74].map (symEnvGet e154)) =
        b155InSenv sHatC zetaBase cVal j cst r0 r1 ∧
      c154 = b154OutScratch cst r0 r1 := by
  fin_cases j <;> exact ⟨_, _, rfl, rfl, rfl⟩

set_option maxRecDepth 8192 in
private theorem b155_step_ok (base sHatC zetaBase shaC cVal : BitVec 64) (j : Fin 2)
    (preCh shaCh polyCh : Nat → BitVec 128)
    (r0 r1 : Fin 8 → BitVec 128) :
    let cst : Nat → BitVec 128 := fun off => preCh (off / 16)
    ∃ e155 c3_155,
      stepMlKemOpsFast (fun _ => none) noiseSAllocaMap b155Ops
        (b155InSenv sHatC zetaBase cVal j cst r0 r1).reverse
        (cbd4Bufs base shaC preCh shaCh polyCh (b154OutScratch cst r0 r1) [(0, sHatC + 16#64)] []) =
        some (e155, cbd4Bufs base shaC preCh shaCh polyCh (b154OutScratch cst r0 r1) [(0, sHatC + 16#64)] c3_155) ∧
      ([153, 152, 151, 149, 148, 147, 146, 145, 144, 2, 142, 141, 140, 139, 138, 0, 21, 7, 17,
        14, 24, 15, 120, 18, 5, 28, 16, 1, 113, 4, 110, 109, 108, 107, 106, 105, 104, 103, 102,
        101, 100, 99, 98, 97, 96].map (symEnvGet e155)) =
        b156InSenv sHatC zetaBase cVal j cst r0 ∧
      c3_155 =
        [(256 * j.1 + 144, cbdTransposeV5 cst r1 1), (256 * j.1 + 128, cbdTransposeV5 cst r1 0),
         (256 * j.1 + 176, cbdTransposeV5 cst r1 3), (256 * j.1 + 160, cbdTransposeV5 cst r1 2),
         (256 * j.1 + 240, cbdTransposeV5 cst r1 7), (256 * j.1 + 224, cbdTransposeV5 cst r1 6),
         (256 * j.1 + 208, cbdTransposeV5 cst r1 5), (256 * j.1 + 192, cbdTransposeV5 cst r1 4)] := by
  fin_cases j <;> exact ⟨_, _, rfl, rfl, rfl⟩

set_option maxRecDepth 8192 in
private theorem b156_step_ok (base sHatC zetaBase shaC cVal : BitVec 64) (j : Fin 2)
    (cst : Nat → BitVec 128) (preCh shaCh polyCh : Nat → BitVec 128)
    (r0 r1 : Fin 8 → BitVec 128) :
    let c3In :=
      [(256 * j.1 + 144, cbdTransposeV5 cst r1 1), (256 * j.1 + 128, cbdTransposeV5 cst r1 0),
       (256 * j.1 + 176, cbdTransposeV5 cst r1 3), (256 * j.1 + 160, cbdTransposeV5 cst r1 2),
       (256 * j.1 + 240, cbdTransposeV5 cst r1 7), (256 * j.1 + 224, cbdTransposeV5 cst r1 6),
       (256 * j.1 + 208, cbdTransposeV5 cst r1 5), (256 * j.1 + 192, cbdTransposeV5 cst r1 4)]
    ∃ e156 c3Out,
      stepMlKemOpsFast (fun _ => none) noiseSAllocaMap b156Ops
        (b156InSenv sHatC zetaBase cVal j cst r0).reverse
        (cbd4Bufs base shaC preCh shaCh polyCh (b154OutScratch cst r0 r1) [(0, sHatC + 16#64)] c3In) =
        some (e156, cbd4Bufs base shaC preCh shaCh polyCh (b154OutScratch cst r0 r1) [(0, sHatC + 16#64)] c3Out) ∧
      symEnvGet e156 0 = .val (.bool (!(j.1 == 1))) ∧
      (j.1 = 0 → ([77, 76, 75, 17, 74, 73, 72, 71, 70, 69, 67, 66, 65, 64, 63, 55, 47, 46, 45, 44, 43, 42,
        41, 40, 39, 38, 37, 35, 34, 33].map (symEnvGet e156)) =
        b151InSenv sHatC zetaBase cVal ⟨1, by decide⟩) ∧
      ([77, 76, 75, 17, 74, 73, 72, 71, 70, 69, 67, 66, 65, 64, 63, 47, 46, 45, 44, 43, 42, 41,
        40, 39, 37, 35, 34, 33].map (symEnvGet e156)) =
        [.val (.int .w64 20159#64), .val (.int .w64 cVal), .val (.int .w64 (cVal + 1#64)),
         .val (.int .w64 (sHatC + 16#64)), .ptr 3 0, .val (.int .w64 64855#64),
         .val (.int .w64 1017#64), .val (.int .w64 732#64), .val (.int .w64 55004#64),
         .ptr 1 72, .val (.int .w64 37463#64), .val (.int .w64 zetaBase),
         .val (.int .w64 24313#64), .val (.int .w64 sHatC), .val (.int .w64 608#64),
         .val (.int .w64 63994#64), .val (.int .w64 18426#64), .val (.int .w64 411#64),
         .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
         .val (.int .w64 62209#64), .val (.int .w64 49373#64), .val (.int .w64 (zetaBase + 128#64)),
         .ptr 2 0, .val (.int .w64 21438#64), .val (.int .w64 39294#64), .val (.int .w64 8800#64)] ∧
      (∀ m : Fin 16, lookupNat c3Out (256 * j.1 + 16 * m.1) =
        some (if h : m.1 < 8 then cbdTransposeV5 cst r0 ⟨m.1, h⟩
              else cbdTransposeV5 cst r1 ⟨m.1 - 8, by omega⟩)) ∧
      (∀ k : Fin 16, lookupNat c3Out (256 * (1 - j.1) + 16 * k.1) = none) := by
  fin_cases j
  · refine ⟨_, _, rfl, rfl, fun _ => rfl, rfl, ?_, ?_⟩
    · intro m; fin_cases m <;> rfl
    · intro k; fin_cases k <;> rfl
  · refine ⟨_, _, rfl, rfl, (fun h => by cases h), rfl, ?_, ?_⟩
    · intro m; fin_cases m <;> rfl
    · intro k; fin_cases k <;> rfl

/-- Step one CBD2 half-iteration `b151 -> b152 -> b153 -> b154 -> b155 -> b156` for `j : Fin 2`
    over the 4 disjoint buffers `[pre (2256 B), spill (8 B), sha (128 B), poly (512 B)]`. -/
private theorem cbd2_half_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base sHatC zetaBase shaC cVal : BitVec 64}
    (hAb0 : ab 0 = base) (j : Fin 2)
    {preBs spillBs shaBs polyBs : List (BitVec 8)}
    (hPreL : preBs.length = 2256) (hSpillL : spillBs.length = 8)
    (hShaL : shaBs.length = 128) (hPolyL : polyBs.length = 512)
    (hPreCst : ∀ k, 119 ≤ k → k < 141 → (preBs.drop (16 * k)).take 16 = leBytes128 (cbdCstVal (16 * k)))
    (hCont : ∀ preBs' spillBs' polyBs',
      preBs'.length = 2256 → spillBs'.length = 8 → polyBs'.length = 512 →
      (∀ idx, idx < 1536 ∨ (1904 ≤ idx ∧ idx < 2256) → preBs'[idx]? = preBs[idx]?) →
      (∀ m : Fin 16, (polyBs'.drop (256 * j.1 + 16 * m.1)).take 16 =
        leBytes128 (Decaps768ReencNoiseCbdPure.hwCbd2OutVec
          (if j.1 = 0 then shaBs.take 64 else shaBs.drop 64) m)) →
      (∀ k : Fin 16, (polyBs'.drop (256 * (1 - j.1) + 16 * k.1)).take 16 =
        (polyBs.drop (256 * (1 - j.1) + 16 * k.1)).take 16) →
      (if j.1 = 0 then
        BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 151
          (b151ArgsVals base sHatC zetaBase shaC cVal ⟨1, by decide⟩) rs
          [.init base .full preBs', .init (base + 29960#64) .full spillBs',
           .init shaC .full shaBs, .init (base + 17424#64) .full polyBs'] arm64BufRawSem
       else
        BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 157
          (b157ArgsVals base sHatC zetaBase shaC cVal) rs
          [.init base .full preBs', .init (base + 29960#64) .full spillBs',
           .init shaC .full shaBs, .init (base + 17424#64) .full polyBs'] arm64BufRawSem)) :
    BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 151
      (b151ArgsVals base sHatC zetaBase shaC cVal j) rs
      [.init base .full preBs, .init (base + 29960#64) .full spillBs,
       .init shaC .full shaBs, .init (base + 17424#64) .full polyBs] arm64BufRawSem := by
  let bases := cbd4Bases base shaC
  let preCh : Nat → BitVec 128 := fun k => AsmCore.word128OfBytesLE preBs (16 * k)
  let shaCh : Nat → BitVec 128 := fun k => AsmCore.word128OfBytesLE shaBs (16 * k)
  let polyCh : Nat → BitVec 128 := fun k => AsmCore.word128OfBytesLE polyBs (16 * k)
  have hPreChCst : ∀ k, 119 ≤ k → k < 141 → preCh k = cbdCstVal (16 * k) := by
    intro k hk1 hk2
    dsimp only [preCh]
    have hSl := hPreCst k hk1 hk2
    have hEq := leBytes128_eq_drop_take_word128 (bs := preBs) (off := 16 * k) (by omega)
    have hLanes : AtomSep.Pure.lanes8 (AsmCore.word128OfBytesLE preBs (16 * k)) =
        AtomSep.Pure.lanes8 (cbdCstVal (16 * k)) := by
      simpa only [← AtomSep.Pure.leBytes128_eq_lanes8] using hEq.trans hSl
    simpa only [AtomSep.Pure.ofLanes8_lanes8] using congrArg AtomSep.Pure.ofLanes8 hLanes
  have hAlloca0 : ∀ slot sv, noiseSAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv hS; cases slot with
    | zero => simp [noiseSAllocaMap] at hS; subst hS; simp [SymVal.eval, bases, cbd4Bases, hAb0]
    | succ _ => simp [noiseSAllocaMap] at hS
  have hBases4 : ∀ c0 c8_1 c3 i sb,
      (cbd4Bufs base shaC preCh shaCh polyCh c0 c8_1 c3)[i]? = some sb → sb.base = bases i := by
    intro c0 c8_1 c3 i sb h
    match i with
    | 0 => simp [cbd4Bufs] at h; subst h; rfl
    | 1 => simp [cbd4Bufs] at h; subst h; rfl
    | 2 => simp [cbd4Bufs] at h; subst h; rfl
    | 3 => simp [cbd4Bufs] at h; subst h; rfl
    | n + 4 => simp [cbd4Bufs] at h
  have hMatch0 : SymBufsMatch (cbd4Bufs base shaC preCh shaCh polyCh [] [] [])
      [.init base .full preBs, .init (base + 29960#64) .full spillBs,
       .init shaC .full shaBs, .init (base + 17424#64) .full polyBs] := by
    refine MlKemV5BufSim.symBufsMatch_cons ?_
      (MlKemV5BufSim.symBufsMatch_cons ?_
        (MlKemV5BufSim.symBufsMatch_cons ?_
          (MlKemV5BufSim.symBufsMatch_cons ?_ MlKemV5BufSim.symBufsMatch_nil)))
    · refine ⟨preBs, rfl, hPreL, (by show 2256 ≤ 2 ^ 64; decide), (fun _ h => by cases h),
        (fun _ _ h => by simp [lookupNat] at h), (fun _ _ h => by simp [lookupNat] at h), ?_⟩
      intro f k hf _ hBnd
      cases hf; dsimp only at hBnd; rw [val_encodeLE_w128]; exact (leBytes128_eq_drop_take_word128 (by omega)).symm
    · exact ⟨spillBs, rfl, hSpillL, (by show 8 ≤ 2 ^ 64; decide), (fun _ h => by cases h),
        (fun _ _ h => by simp [lookupNat] at h), (fun _ _ h => by simp [lookupNat] at h),
        (fun _ _ h => by cases h)⟩
    · refine ⟨shaBs, rfl, hShaL, (by show 128 ≤ 2 ^ 64; decide), (fun _ h => by cases h),
        (fun _ _ h => by simp [lookupNat] at h), (fun _ _ h => by simp [lookupNat] at h), ?_⟩
      intro f k hf _ hBnd
      cases hf; dsimp only at hBnd; rw [val_encodeLE_w128]; exact (leBytes128_eq_drop_take_word128 (by omega)).symm
    · refine ⟨polyBs, rfl, hPolyL, (by show 512 ≤ 2 ^ 64; decide), (fun _ h => by cases h),
        (fun _ _ h => by simp [lookupNat] at h), (fun _ _ h => by simp [lookupNat] at h), ?_⟩
      intro f k hf _ hBnd
      cases hf; dsimp only at hBnd; rw [val_encodeLE_w128]; exact (leBytes128_eq_drop_take_word128 (by omega)).symm
  have hArgs151 : b151ArgsVals base sHatC zetaBase shaC cVal j =
      (b151InSenv sHatC zetaBase cVal j).map (SymVal.eval bases) := by
    have h30032 : base + 29960#64 + 72#64 = base + 30032#64 := by
      rw [BitVec.add_assoc, show (29960#64 : BitVec 64) + 72#64 = 30032#64 by decide]
    fin_cases j <;> simp [b151ArgsVals, b151InSenv, SymVal.eval, bases, cbd4Bases, h30032]
  rw [hArgs151]
  have hBlk151 : mlkemV5GenKp_l1.blocks[151]? = some (mlkemV5GenKp_l1.blocks[151]?.getD default) := rfl
  have hBlk152 : mlkemV5GenKp_l1.blocks[152]? = some (mlkemV5GenKp_l1.blocks[152]?.getD default) := rfl
  have hBlk153 : mlkemV5GenKp_l1.blocks[153]? = some (mlkemV5GenKp_l1.blocks[153]?.getD default) := rfl
  have hBlk154 : mlkemV5GenKp_l1.blocks[154]? = some (mlkemV5GenKp_l1.blocks[154]?.getD default) := rfl
  have hBlk155 : mlkemV5GenKp_l1.blocks[155]? = some (mlkemV5GenKp_l1.blocks[155]?.getD default) := rfl
  have hBlk156 : mlkemV5GenKp_l1.blocks[156]? = some (mlkemV5GenKp_l1.blocks[156]?.getD default) := rfl
  have hT151 : (mlkemV5GenKp_l1.blocks[151]?.getD default).term =
      .br 152 [113, 112, 111, 56, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 2, 4, 1, 0, 3,
        68, 11, 5, 8, 6, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 67, 86, 85, 84] := rfl
  have hT152 : (mlkemV5GenKp_l1.blocks[152]?.getD default).term =
      .br 153 [105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 0, 95, 94, 93, 92, 91, 36, 7, 8, 11, 2,
        16, 61, 5, 18, 26, 6, 12, 3, 20, 23, 85, 21, 37, 17, 10, 58, 25, 4, 80, 79, 78, 77, 76,
        75, 74, 73, 72, 71, 70, 69, 68, 67, 66] := rfl
  have hT153 : (mlkemV5GenKp_l1.blocks[153]?.getD default).term =
      .br 154 [136, 135, 134, 133, 132, 131, 130, 129, 128, 127, 5, 125, 124, 123, 122, 121, 7, 4, 118,
        31, 64, 72, 115, 28, 77, 26, 0, 112, 111, 37, 70, 59, 75, 47, 58, 107, 106, 105, 11, 13,
        102, 22, 45, 40, 99, 73, 97, 96, 95, 94, 93, 92, 91, 90, 89, 49, 87, 51, 85, 84, 83] := rfl
  have hT154 : (mlkemV5GenKp_l1.blocks[154]?.getD default).term =
      .br 155 [134, 133, 132, 131, 130, 129, 128, 127, 126, 125, 6, 123, 122, 121, 120, 119, 10, 59,
        116, 73, 114, 40, 111, 110, 31, 3, 46, 50, 104, 16, 19, 18, 53, 97, 13, 34, 1, 7, 0,
        41, 91, 2, 4, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74] := rfl
  have hT155 : (mlkemV5GenKp_l1.blocks[155]?.getD default).term =
      .br 156 [153, 152, 151, 149, 148, 147, 146, 145, 144, 2, 142, 141, 140, 139, 138, 0, 21, 7, 17,
        14, 24, 15, 120, 18, 5, 28, 16, 1, 113, 4, 110, 109, 108, 107, 106, 105, 104, 103, 102,
        101, 100, 99, 98, 97, 96] := rfl
  have hT156 : (mlkemV5GenKp_l1.blocks[156]?.getD default).term =
      .condBr 0
        151 [77, 76, 75, 17, 74, 73, 72, 71, 70, 69, 67, 66, 65, 64, 63, 55, 47, 46, 45, 44, 43, 42,
          41, 40, 39, 38, 37, 35, 34, 33]
        157 [77, 76, 75, 17, 74, 73, 72, 71, 70, 69, 67, 66, 65, 64, 63, 47, 46, 45, 44, 43, 42, 41,
          40, 39, 37, 35, 34, 33] := rfl
  let cstF : Nat → BitVec 128 := fun off => preCh (off / 16)
  have hCstF : ∀ k, 119 ≤ k → k < 141 → cstF (16 * k) = cbdCstVal (16 * k) := by
    intro k hk1 hk2
    dsimp only [cstF]
    rw [Nat.mul_div_right k (by decide : 0 < 16)]
    exact hPreChCst k hk1 hk2
  -- Step b151
  obtain ⟨e151, hStep151, hOut151⟩ :=
    b151_step_ok base sHatC zetaBase shaC cVal j preCh shaCh polyCh
  refine bufReaches_br_of_stepMlKemOpsFast (bases := bases) hBlk151 hT151
    (hBases4 _ _ _) (fun _ _ h => by cases h) hAlloca0 hStep151 hMatch0 ?_
  intro m151 hMatch151
  rw [hOut151]
  -- Step b152
  obtain ⟨e152, hStep152, hOut152⟩ :=
    b152_step_ok base sHatC zetaBase shaC cVal j preCh shaCh polyCh _ _ _ _ _ _ _ _ _
  refine bufReaches_br_of_stepMlKemOpsFast (bases := bases) hBlk152 hT152
    (hBases4 _ _ _) (fun _ _ h => by cases h) hAlloca0 hStep152 hMatch151 ?_
  intro m152 hMatch152
  rw [hOut152]
  -- Step b153
  obtain ⟨e153, c153, hStep153, hOut153, hc153Eq⟩ :=
    b153_step_ok base sHatC zetaBase shaC cVal j preCh shaCh polyCh _ _ _ _ _ _
  refine bufReaches_br_of_stepMlKemOpsFast (bases := bases) hBlk153 hT153
    (hBases4 _ _ _) (fun _ _ h => by cases h) hAlloca0 hStep153 hMatch152 ?_
  intro m153 hMatch153
  rw [hOut153]
  rw [hc153Eq] at hMatch153
  -- Step b154
  obtain ⟨e154, c154, hStep154, hOut154, hc154Eq⟩ :=
    b154_step_ok base sHatC zetaBase shaC cVal j preCh shaCh polyCh _ _
  refine bufReaches_br_of_stepMlKemOpsFast (bases := bases) hBlk154 hT154
    (hBases4 _ _ _) (fun _ _ h => by cases h) hAlloca0 hStep154 hMatch153 ?_
  intro m154 hMatch154
  rw [hOut154]
  rw [hc154Eq] at hMatch154
  -- Step b155
  obtain ⟨e155, c3_155, hStep155, hOut155, hc3Eq⟩ :=
    b155_step_ok base sHatC zetaBase shaC cVal j preCh shaCh polyCh _ _
  refine bufReaches_br_of_stepMlKemOpsFast (bases := bases) hBlk155 hT155
    (hBases4 _ _ _) (fun _ _ h => by cases h) hAlloca0 hStep155 hMatch154 ?_
  intro m155 hMatch155
  rw [hOut155]
  rw [hc3Eq] at hMatch155
  -- Step b156
  let partA := cbdPartAV5 cstF (shaCh (4 * j.1)) (shaCh (4 * j.1 + 1)) (shaCh (4 * j.1 + 2)) (shaCh (4 * j.1 + 3))
  let r0 := cbdRowV5 partA.1 partA.2.1 partA.2.2.1
  let r1 := cbdRowV5 partA.2.2.2.1 partA.2.2.2.2.1 partA.2.2.2.2.2
  obtain ⟨e156, c3Out, hStep156, hCond156, hArgs151Next, hArgs157, hOutPoly, hMissOther⟩ :=
    b156_step_ok base sHatC zetaBase shaC cVal j cstF preCh shaCh polyCh r0 r1
  have hStep156M : BufFuncMReaches m155
      (evalPromotedBlockStep (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls 156
        ((b156InSenv sHatC zetaBase cVal j cstF r0).map (SymVal.eval bases)) rs)
      (fun out m' =>
        SymBufsMatch (cbd4Bufs base shaC preCh shaCh polyCh (b154OutScratch cstF r0 r1) [(0, sHatC + 16#64)] c3Out) m' ∧
        out = if !(j.1 == 1) then
                .jump 151 (b151ArgsVals base sHatC zetaBase shaC cVal ⟨1, by decide⟩) rs
              else
                .jump 157 (b157ArgsVals base sHatC zetaBase shaC cVal) rs)
      arm64BufRawSem := by
    rw [ProofLib.Core.V5.evalPromotedBlockStep_of_eq mlkemV5GenKp_l1 Mem2RegPlan.empty symAddr ab tls 156 hBlk156]
    change BufFuncMReaches _ (evalPromotedOps symAddr ab tls (b156Ops.map .orig ++ [])
      ((b156InSenv sHatC zetaBase cVal j cstF r0).map (SymVal.eval bases)).reverse rs _) _ _
    rw [← List.map_reverse]
    refine MlKemV5BufSim.bufFuncMReaches_of_stepMlKemOpsFast (bases := bases)
      (hBases4 _ _ _) (fun _ _ h => by cases h) hAlloca0 hStep156 hMatch155 ?_
    intro m156 hMatch156
    dsimp only [evalPromotedOps]
    rw [hT156]
    dsimp only [evalPromotedTerm]
    have hC0 : envGet (e156.map (SymVal.eval bases)) 0 = .bool (!(j.1 == 1)) := by
      rw [MlKemV5BufSim.envGet_map_symVal, hCond156]; rfl
    rw [hC0]
    have h30032 : base + 29960#64 + 72#64 = base + 30032#64 := by
      rw [BitVec.add_assoc, show (29960#64 : BitVec 64) + 72#64 = 30032#64 by decide]
    fin_cases j
    · simp only [Val.asBool, MlKemV5BufSim.envGetList_map_symVal, hArgs151Next rfl]
      refine .ret ⟨hMatch156, ?_⟩
      simp [b151ArgsVals, b151InSenv, SymVal.eval, bases, cbd4Bases, h30032]
    · simp only [Val.asBool, MlKemV5BufSim.envGetList_map_symVal, hArgs157]
      refine .ret ⟨hMatch156, ?_⟩
      simp [b157ArgsVals, SymVal.eval, bases, cbd4Bases, h30032]
  exact BufReachesAux.stepMid 156 _ _ _ _ hStep156M
    (fun _ _ _ h => by have h2 := h.2; split at h2 <;> cases h2)
    (fun nb nvs nrs m' ⟨hMatch156, hOut⟩ => by
      obtain ⟨c0, r1', rfl, hM0, hMr1⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hMatch156
      obtain ⟨c1, r2', rfl, hM1, hMr2⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hMr1
      obtain ⟨c2, r3', rfl, hM2, hMr3⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hMr2
      obtain ⟨c3, r4', rfl, hM3, hNil⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hMr3
      have hR4 : r4' = [] := MlKemV5BufSim.symBufsMatch_nil_elim hNil
      subst hR4
      obtain ⟨preBs', rfl, hPreL', _, _, _, _, hPreCh'⟩ := hM0
      obtain ⟨spillBs', rfl, hSpillL', _, _, _, _, _⟩ := hM1
      obtain ⟨shaBs', rfl, hShaL', _, _, _, _, hShaCh'⟩ := hM2
      obtain ⟨polyBs', rfl, hPolyL', _, _, hPolyC16, _, hPolyCh'⟩ := hM3
      dsimp only [cbd4Bufs] at hPreL' hSpillL' hShaL' hPolyL' hPreCh' hShaCh' hPolyC16 hPolyCh'
      -- Recover shaBs' = shaBs since Buffer 2 has cache16 = []
      have hShaEq : shaBs' = shaBs := by
        apply List.ext_getElem (by omega)
        intro idx hIdx1 hIdx2
        have hCh := hShaCh' shaCh (idx / 16) rfl (by rfl) (by omega)
        rw [val_encodeLE_w128] at hCh
        have hSl := hCh.trans (leBytes128_eq_drop_take_word128 (bs := shaBs) (by omega))
        have hEl := congrArg (fun l => l[idx % 16]?) hSl
        simp only [List.getElem?_take, show idx % 16 < 16 by omega, ↓reduceIte, List.getElem?_drop,
          show 16 * (idx / 16) + idx % 16 = idx by omega,
          List.getElem?_eq_getElem hIdx1, List.getElem?_eq_getElem hIdx2, Option.some.injEq] at hEl
        exact hEl
      subst shaBs'
      -- Scratch buffer 0 preserves outside [1536..1904)
      have hScrInRange : ∀ p ∈ b154OutScratch cstF r0 r1,
          1536 ≤ p.1 ∧ p.1 < 1904 := by
        intro p hp
        simp only [b154OutScratch, b153OutScratch, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)
      have hPrePres : ∀ idx, idx < 1536 ∨ (1904 ≤ idx ∧ idx < 2256) → preBs'[idx]? = preBs[idx]? := by
        intro idx hIdx
        have hMiss : lookupNat (b154OutScratch cstF r0 r1) (16 * (idx / 16)) = none := by
          have hAll : ∀ l : List (Nat × BitVec 128), (∀ p ∈ l, 1536 ≤ p.1 ∧ p.1 < 1904) →
              lookupNat l (16 * (idx / 16)) = none := by
            intro l hl; induction l with
            | nil => rfl
            | cons p tl ih =>
                have hp := hl p List.mem_cons_self
                have hne : p.1.beq (16 * (idx / 16)) = false := by
                  cases h : p.1.beq (16 * (idx / 16))
                  · rfl
                  · exfalso; have := Nat.eq_of_beq_eq_true h; omega
                simp only [lookupNat, hne, Bool.false_eq_true, ↓reduceIte]
                exact ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
          exact hAll _ hScrInRange
        have hCh := hPreCh' preCh (idx / 16) rfl hMiss (by omega)
        rw [val_encodeLE_w128] at hCh
        have hSl := hCh.trans (leBytes128_eq_drop_take_word128 (bs := preBs) (by omega))
        have hEl := congrArg (fun l => l[idx % 16]?) hSl
        simp only [List.getElem?_take, show idx % 16 < 16 by omega, ↓reduceIte, List.getElem?_drop,
          show 16 * (idx / 16) + idx % 16 = idx by omega] at hEl
        exact hEl
      -- Connect Part A inputs to `shaBs.take 64` (j=0) / `shaBs.drop 64` (j=1)!
      let bs64 := if j.1 = 0 then shaBs.take 64 else shaBs.drop 64
      have hW_eq : ∀ q : Fin 4, shaCh (4 * j.1 + q.1) = AsmCore.word128OfBytesLE bs64 (16 * q.1) := by
        intro q
        have hDrop : (bs64.drop (16 * q.1)).take 16 = (shaBs.drop (16 * (4 * j.1 + q.1))).take 16 := by
          fin_cases j
          · simp only [bs64, ↓reduceIte, List.drop_take, List.take_take]
            rw [Nat.min_eq_left (by omega)]
            simp only [Nat.mul_zero, Nat.zero_add]
          · simp only [bs64, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, List.drop_drop]
            rw [show 64 + 16 * q.1 = 16 * (4 * 1 + q.1) by omega]
        have hDec := congrArg (fun l => AsmCore.word128OfBytesLE l 0) hDrop
        have h1 : AsmCore.word128OfBytesLE ((bs64.drop (16 * q.1)).take 16) 0 =
            AsmCore.word128OfBytesLE bs64 (16 * q.1) := by
          have hL64 : bs64.length = 64 := by
            fin_cases j <;> simp [bs64, hShaL]
          rw [← leBytes128_eq_drop_take_word128 (by omega), word128OfBytesLE_leBytes128]
        have h2 : AsmCore.word128OfBytesLE ((shaBs.drop (16 * (4 * j.1 + q.1))).take 16) 0 =
            AsmCore.word128OfBytesLE shaBs (16 * (4 * j.1 + q.1)) := by
          rw [← leBytes128_eq_drop_take_word128 (by omega), word128OfBytesLE_leBytes128]
        rw [h1, h2] at hDec
        exact hDec.symm
      have hPolyOut : ∀ m : Fin 16, (polyBs'.drop (256 * j.1 + 16 * m.1)).take 16 =
          leBytes128 (Decaps768ReencNoiseCbdPure.hwCbd2OutVec bs64 m) := by
        intro m
        have ⟨_, _, hSl⟩ := hPolyC16 (256 * j.1 + 16 * m.1) _ (hOutPoly m)
        rw [hSl, val_encodeLE_w128]
        apply congrArg leBytes128
        have hW0 := hW_eq ⟨0, by decide⟩
        have hW1 := hW_eq ⟨1, by decide⟩
        have hW2 := hW_eq ⟨2, by decide⟩
        have hW3 := hW_eq ⟨3, by decide⟩
        simp only [Nat.add_zero] at hW0
        have hPAeq : partA = cbdPartAV5 cstF (AsmCore.word128OfBytesLE bs64 0)
            (AsmCore.word128OfBytesLE bs64 16) (AsmCore.word128OfBytesLE bs64 32)
            (AsmCore.word128OfBytesLE bs64 48) := by
          dsimp only [partA]; rw [hW0, hW1, hW2, hW3]; rfl
        change (if h : m.1 < 8 then cbdTransposeV5 cstF (cbdRowV5 partA.1 partA.2.1 partA.2.2.1) ⟨m.1, h⟩
          else cbdTransposeV5 cstF (cbdRowV5 partA.2.2.2.1 partA.2.2.2.2.1 partA.2.2.2.2.2) ⟨m.1 - 8, by omega⟩) = _
        rw [hPAeq]
        exact cbd_partB_out_eq bs64 cstF hCstF m
      have hPolyOther : ∀ k : Fin 16, (polyBs'.drop (256 * (1 - j.1) + 16 * k.1)).take 16 =
          (polyBs.drop (256 * (1 - j.1) + 16 * k.1)).take 16 := by
        intro k
        have hCh := hPolyCh' polyCh (16 * (1 - j.1) + k.1) rfl
          (by simpa [show 16 * (16 * (1 - j.1) + k.1) = 256 * (1 - j.1) + 16 * k.1 by omega] using hMissOther k)
          (by omega)
        rw [val_encodeLE_w128] at hCh
        have hSl := hCh.trans (leBytes128_eq_drop_take_word128 (bs := polyBs) (by omega))
        simpa [show 16 * (16 * (1 - j.1) + k.1) = 256 * (1 - j.1) + 16 * k.1 by omega] using hSl
      have hC := hCont preBs' spillBs' polyBs' hPreL' hSpillL' hPolyL' hPrePres hPolyOut hPolyOther
      fin_cases j
      · simp only [↓reduceIte] at hOut hC; cases hOut; exact hC
      · simp only [show (1 : Nat) ≠ 0 by decide, beq_self_eq_true, Bool.not_true, ↓reduceIte] at hOut hC
        cases hOut; exact hC)

/-- Full 2-half CBD2 (`b151..b156` × 2 -> `b157`): transforms `[base + 17424, 512)` into
    `PolyVec128 (neonCbd2Poly16 shaBs)`, preserves `[0..1536)` and `[1904..2256)` byte-for-byte,
    and hands off to `b157`. -/
private theorem cbd2_full_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base sHatC zetaBase shaC cVal : BitVec 64}
    (hAb0 : ab 0 = base)
    {preBs spillBs shaBs polyBs : List (BitVec 8)}
    (hPreL : preBs.length = 2256) (hSpillL : spillBs.length = 8)
    (hShaL : shaBs.length = 128) (hPolyL : polyBs.length = 512)
    (hPreCst : ∀ k, 119 ≤ k → k < 141 → (preBs.drop (16 * k)).take 16 = leBytes128 (cbdCstVal (16 * k)))
    (hCont : ∀ preBs' spillBs' polyBs',
      preBs'.length = 2256 → spillBs'.length = 8 → polyBs'.length = 512 →
      (∀ idx, idx < 1536 ∨ (1904 ≤ idx ∧ idx < 2256) → preBs'[idx]? = preBs[idx]?) →
      (∀ k : Fin 32, (polyBs'.drop (16 * k.1)).take 16 =
        leBytes128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd.neonCbd2Poly16 shaBs) k)) →
      BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 157
        (b157ArgsVals base sHatC zetaBase shaC cVal) rs
        [.init base .full preBs', .init (base + 29960#64) .full spillBs',
         .init shaC .full shaBs, .init (base + 17424#64) .full polyBs'] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 151
      (b151ArgsVals base sHatC zetaBase shaC cVal 0) rs
      [.init base .full preBs, .init (base + 29960#64) .full spillBs,
       .init shaC .full shaBs, .init (base + 17424#64) .full polyBs] arm64BufRawSem := by
  refine cbd2_half_ok hAb0 0 hPreL hSpillL hShaL hPolyL hPreCst
    (fun pre1 spill1 poly1 hPre1L hSpill1L hPoly1L hPre1Pres hPoly1Out _ => ?_)
  simp only [Fin.val_zero, ↓reduceIte]
  have hPre1Cst : ∀ k, 119 ≤ k → k < 141 → (pre1.drop (16 * k)).take 16 = leBytes128 (cbdCstVal (16 * k)) := by
    intro k hk1 hk2
    have hEqSl : (pre1.drop (16 * k)).take 16 = (preBs.drop (16 * k)).take 16 := by
      apply List.ext_getElem (by simp [hPre1L, hPreL])
      intro r hr1 hr2
      have hElem := hPre1Pres (16 * k + r) (Or.inr ⟨by omega, by simp [hPre1L] at hr1; omega⟩)
      simp only [List.getElem?_eq_getElem (show 16 * k + r < pre1.length by simp [hPre1L] at hr1 ⊢; omega),
        List.getElem?_eq_getElem (show 16 * k + r < preBs.length by simp [hPre1L] at hr1; omega),
        Option.some.injEq] at hElem
      simpa [List.getElem_take, List.getElem_drop] using hElem
    exact hEqSl.trans (hPreCst k hk1 hk2)
  refine cbd2_half_ok hAb0 ⟨1, by decide⟩ hPre1L hSpill1L hShaL hPoly1L hPre1Cst
    (fun pre2 spill2 poly2 hPre2L hSpill2L hPoly2L hPre2Pres hPoly2Out hPoly2Other => ?_)
  simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
  refine hCont pre2 spill2 poly2 hPre2L hSpill2L hPoly2L
    (fun idx hIdx => (hPre2Pres idx hIdx).trans (hPre1Pres idx hIdx)) (fun k => ?_)
  rw [← Decaps768ReencNoiseCbdPure.hwCbd2Full_eq_polyVec128 shaBs k]
  by_cases hk : k.1 < 16
  · simp only [hk, ↓reduceDIte]
    have h1 := hPoly2Other ⟨k.1, hk⟩
    have h0 := hPoly1Out ⟨k.1, hk⟩
    simp only [Fin.val_zero, Nat.sub_self, Nat.mul_zero, Nat.zero_add, ↓reduceIte] at h1 h0
    exact h1.trans h0
  · simp only [hk, ↓reduceDIte]
    have h2 := hPoly2Out ⟨k.1 - 16, by omega⟩
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, show 256 * 1 + 16 * (k.1 - 16) = 16 * k.1 by omega] at h2
    exact h2


/-! ## 6. Part B3 (`b157..b169 -> b170`): Forward NTT Layers 1–5

Split cleanly into two stages:
- **Stage 3a (`b157..b158 -> b159`)** on single buffer `[base, 17936)`: reads the 32 CBD2
  vectors at `[base + 17424, 512)`, computes `s1 = vecBinomLayer7 s0`, and writes 10 scratch
  slots inside `[1664..1888]`.
- **Stage 3b (`b159..b169 -> b170`)** on 2 disjoint buffers `[base (2256 B), sHatC (512 B)]`:
  computes `s2 -> s3 -> s4 -> s5 = vecBinomAfter8 s0`, writes all 32 vectors of `s5` into
  `[sHatC, 512)` (promoting `(load .w64 (base + 168)) + (cVal <<< 9)` to `.ptr 1 0` mid-`b162`),
  writes only scratch inside `[1648..1888]` on Buffer 0, and jumps to `b170` with
  `b170Args base sHatC zetaBase shaC (cVal + 1#64) 0`.
-/

private def b157Ops : List Op := (mlkemV5GenKp_l1.blocks[157]?.getD default).ops
private def b158Ops : List Op := (mlkemV5GenKp_l1.blocks[158]?.getD default).ops
private def b159Ops : List Op := (mlkemV5GenKp_l1.blocks[159]?.getD default).ops
private def b160Ops : List Op := (mlkemV5GenKp_l1.blocks[160]?.getD default).ops
private def b161Ops : List Op := (mlkemV5GenKp_l1.blocks[161]?.getD default).ops
private def b162Ops : List Op := (mlkemV5GenKp_l1.blocks[162]?.getD default).ops
private def b163Ops : List Op := (mlkemV5GenKp_l1.blocks[163]?.getD default).ops
private def b164Ops : List Op := (mlkemV5GenKp_l1.blocks[164]?.getD default).ops
private def b165Ops : List Op := (mlkemV5GenKp_l1.blocks[165]?.getD default).ops
private def b166Ops : List Op := (mlkemV5GenKp_l1.blocks[166]?.getD default).ops
private def b167Ops : List Op := (mlkemV5GenKp_l1.blocks[167]?.getD default).ops
private def b168Ops : List Op := (mlkemV5GenKp_l1.blocks[168]?.getD default).ops
private def b169Ops : List Op := (mlkemV5GenKp_l1.blocks[169]?.getD default).ops

private abbrev nttDup (x : BitVec 16) : BitVec 128 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 x
private abbrev nttAdd (a b : BitVec 128) : BitVec 128 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h a b
private abbrev nttSub (a b : BitVec 128) : BitVec 128 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h a b
private abbrev nttMul (a b : BitVec 128) : BitVec 128 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h a b
private abbrev nttSqdmulh (a b : BitVec 128) : BitVec 128 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h a b
private abbrev nttSshr1 (a : BitVec 128) : BitVec 128 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h a 1
private abbrev nttM1 (x : BitVec 128) : BitVec 128 := nttMul x (nttDup 0xf9c0#16)
private abbrev nttMpre (x : BitVec 128) (zp : BitVec 16) : BitVec 128 := nttMul x (nttDup zp)
private abbrev nttSqz (x : BitVec 128) (z : BitVec 16) : BitVec 128 := nttSqdmulh x (nttDup z)
private abbrev nttShz (x : BitVec 128) (z : BitVec 16) : BitVec 128 := nttSshr1 (nttSqz x z)
private abbrev nttSqq (x : BitVec 128) (zp : BitVec 16) : BitVec 128 := nttSqdmulh (nttMpre x zp) (nttDup 0x0d01#16)
private abbrev nttShq (x : BitVec 128) (zp : BitVec 16) : BitVec 128 := nttSshr1 (nttSqq x zp)
private abbrev nttMont (x : BitVec 128) (z : BitVec 16) : BitVec 128 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt.simdMontMul8h x (nttDup z)

private def ntt1Bases (base : BitVec 64) : Nat → BitVec 64
  | 0 => base
  | _ => 0#64

private def ntt1Bufs (base : BitVec 64) (ch0 : Nat → BitVec 128) (c0 : List (Nat × BitVec 128)) : List SymBuf :=
  [{ base := base, len := 17936, chunk16 := some ch0, cache16 := c0 }]

private def ntt2Bases (base sHatC : BitVec 64) : Nat → BitVec 64
  | 0 => base
  | 1 => sHatC
  | _ => 0#64

private def ntt2Bufs (base sHatC : BitVec 64) (preCh sHatCh : Nat → BitVec 128)
    (c0 c1 : List (Nat × BitVec 128)) : List SymBuf :=
  [{ base := base, len := 2256, chunk16 := some preCh, cache16 := c0, cache8 := [(168, base + 0x2110#64)] },
   { base := sHatC, len := 512, chunk16 := some sHatCh, cache16 := c1 }]

private def b157InSenv (base sHatC zetaBase shaC cVal : BitVec 64)
    (_s0 _s1 _s2 _s3 _s4 _s5 : Fin 32 → BitVec 128) : List SymVal :=
  [.val (.int .w64 20159#64), .val (.int .w64 cVal), .val (.int .w64 (cVal + 1#64)),
   .val (.int .w64 (sHatC + 16#64)), .ptr 0 17424, .val (.int .w64 64855#64),
   .val (.int .w64 1017#64), .val (.int .w64 732#64), .val (.int .w64 55004#64),
   .val (.int .w64 (base + 30032#64)), .val (.int .w64 37463#64), .val (.int .w64 zetaBase),
   .val (.int .w64 24313#64), .val (.int .w64 sHatC), .val (.int .w64 608#64),
   .val (.int .w64 63994#64), .val (.int .w64 18426#64), .val (.int .w64 411#64),
   .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
   .val (.int .w64 62209#64), .val (.int .w64 49373#64), .val (.int .w64 (zetaBase + 128#64)),
   .val (.int .w64 shaC), .val (.int .w64 21438#64), .val (.int .w64 39294#64),
   .val (.int .w64 8800#64)]

private def b158InSenv (base sHatC zetaBase shaC cVal : BitVec 64)
    (s0 s1 _s2 _s3 _s4 _s5 : Fin 32 → BitVec 128) : List SymVal :=
  [.val (.int .w64 20159#64), .val (.int .w64 cVal), .val (.int .w64 (cVal + 1#64)),
   .val (.int .w64 (sHatC + 16#64)), .ptr 0 17424, .val (.int .w64 64855#64),
   .val (.int .w64 1017#64), .val (.int .w64 732#64), .val (.int .w64 55004#64),
   .val (.int .w64 (base + 30032#64)), .val (.int .w64 37463#64), .val (.int .w64 zetaBase),
   .val (.int .w64 24313#64), .val (.int .w64 sHatC), .val (.int .w64 608#64),
   .val (.v128 (nttM1 (s0 25))), .val (.v128 (nttM1 (s0 24))), .val (.v128 (s0 11)),
   .val (.v128 (nttM1 (s0 29))), .val (.v128 (s1 28)), .val (.v128 (s1 4)),
   .val (.v128 (s0 31)), .val (.v128 (s1 5)), .val (.v128 (s0 7)),
   .val (.v128 (s0 8)), .val (.v128 (s1 12)), .val (.v128 (s1 0)),
   .val (.v128 (s1 1)), .val (.v128 (s0 27)), .val (.v128 (s1 2)),
   .val (.v128 (s1 3)), .val (.int .w64 14745#64), .val (.v128 (s1 6)),
   .val (.v128 (s0 9)), .val (.v128 (s1 21)), .val (.v128 (nttM1 (s0 23))),
   .val (.v128 (nttDup 0xf9c0#16)), .val (.int .w64 63994#64), .val (.int .w64 18426#64),
   .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
   .val (.int .w64 63965#64), .val (.int .w64 62209#64), .val (.int .w64 49373#64),
   .val (.int .w64 (zetaBase + 128#64)), .val (.int .w64 0#64), .val (.int .w64 shaC),
   .val (.int .w64 21438#64), .val (.int .w64 39294#64), .val (.int .w64 8800#64)]

private def b159InSenv (base sHatC zetaBase shaC cVal : BitVec 64)
    (_s0 s1 s2 _s3 _s4 _s5 : Fin 32 → BitVec 128) : List SymVal :=
  [.val (.int .w64 20159#64), .val (.int .w64 cVal), .val (.int .w64 (cVal + 1#64)),
   .val (.int .w64 (sHatC + 16#64)), .val (.int .w64 (base + 17424#64)), .val (.int .w64 64855#64),
   .val (.int .w64 1017#64), .val (.int .w64 732#64), .val (.int .w64 55004#64),
   .val (.int .w64 (base + 30032#64)), .val (.v128 (nttShz (s1 11) 0xfe99#16)), .val (.int .w64 37463#64),
   .val (.int .w64 zetaBase), .val (.int .w64 24313#64), .val (.int .w64 sHatC),
   .val (.int .w64 608#64), .val (.v128 (nttSqz (s1 13) 0xfe99#16)), .val (.v128 (nttSqz (s1 12) 0xfe99#16)),
   .val (.v128 (s1 27)), .val (.v128 (s1 31)), .val (.v128 (s1 30)),
   .val (.v128 (s1 28)), .val (.v128 (s1 4)), .val (.v128 (s2 0)),
   .val (.v128 (s1 24)), .val (.v128 (s1 5)), .val (.v128 (nttDup 0x0d01#16)),
   .val (.v128 (s1 25)), .val (.v128 (nttMont (s1 9) 0xfe99#16)), .val (.v128 (s1 26)),
   .val (.v128 (s1 1)), .val (.v128 (nttDup 0xfe99#16)), .val (.v128 (s1 2)),
   .val (.v128 (s2 8)), .val (.v128 (s1 3)), .val (.v128 (s1 29)),
   .val (.int .w64 787#64), .val (.v128 (nttDup 0x3999#16)), .val (.v128 (nttShz (s1 10) 0xfe99#16)),
   .val (.v128 (s1 15)), .val (.v128 (nttShq (s1 11) 0x3999#16)), .val (.v128 (nttMpre (s1 13) 0x3999#16)),
   .val (.v128 (nttMpre (s1 12) 0x3999#16)), .val (.v128 (nttShq (s1 10) 0x3999#16)), .val (.v128 (s1 14)),
   .val (.int .w64 63994#64), .val (.int .w64 18426#64), .val (.int .w64 411#64),
   .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
   .val (.int .w64 62209#64), .val (.int .w64 49373#64), .val (.int .w64 (zetaBase + 128#64)),
   .val (.int .w64 0#64), .val (.int .w64 shaC), .val (.int .w64 21438#64),
   .val (.int .w64 39294#64), .val (.int .w64 8800#64)]

private def b160InSenv (base sHatC zetaBase shaC cVal : BitVec 64)
    (_s0 s1 s2 _s3 _s4 _s5 : Fin 32 → BitVec 128) : List SymVal :=
  [.val (.int .w64 20159#64), .val (.int .w64 cVal), .val (.int .w64 (cVal + 1#64)),
   .val (.int .w64 (sHatC + 16#64)), .val (.int .w64 (base + 17424#64)), .val (.int .w64 64855#64),
   .val (.int .w64 1017#64), .val (.int .w64 732#64), .val (.int .w64 55004#64),
   .val (.int .w64 (base + 30032#64)), .val (.v128 (nttDup 0x0313#16)), .val (.int .w64 37463#64),
   .val (.int .w64 zetaBase), .val (.int .w64 24313#64), .val (.int .w64 sHatC),
   .val (.int .w64 608#64), .val (.v128 (nttDup 0xfa13#16)), .val (.v128 (nttShq (s1 26) 0x0313#16)),
   .val (.v128 (s1 31)), .val (.v128 (s1 30)), .val (.v128 (s1 28)),
   .val (.v128 (s2 0)), .val (.v128 (nttDup 0x0d01#16)), .val (.v128 (nttShz (s1 25) 0xfa13#16)),
   .val (.v128 (s2 12)), .val (.v128 (nttShz (s1 24) 0xfa13#16)), .val (.v128 (nttShz (s1 26) 0xfa13#16)),
   .val (.v128 (nttShq (s1 25) 0x0313#16)), .val (.v128 (nttSqz (s1 27) 0xfa13#16)), .val (.v128 (s2 13)),
   .val (.v128 (nttSqq (s1 27) 0x0313#16)), .val (.v128 (s2 1)), .val (.v128 (s2 3)),
   .val (.v128 (s1 29)), .val (.int .w64 13525#64), .val (.v128 (s1 7)),
   .val (.v128 (s1 16)), .val (.v128 (s2 5)), .val (.v128 (nttShq (s1 24) 0x0313#16)),
   .val (.v128 (s2 4)), .val (.v128 (s2 14)), .val (.v128 (s2 6)),
   .val (.v128 (nttMont (s1 15) 0xfe99#16)), .val (.int .w64 63994#64), .val (.int .w64 18426#64),
   .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
   .val (.int .w64 63965#64), .val (.int .w64 62209#64), .val (.int .w64 49373#64),
   .val (.int .w64 (zetaBase + 128#64)), .val (.int .w64 0#64), .val (.int .w64 shaC),
   .val (.int .w64 21438#64), .val (.int .w64 39294#64), .val (.int .w64 8800#64)]

private def b161InSenv (base sHatC zetaBase shaC cVal : BitVec 64)
    (_s0 s1 s2 _s3 _s4 _s5 : Fin 32 → BitVec 128) : List SymVal :=
  [.val (.int .w64 20159#64), .val (.int .w64 cVal), .val (.int .w64 (cVal + 1#64)),
   .val (.int .w64 (sHatC + 16#64)), .val (.int .w64 (base + 17424#64)), .val (.int .w64 64855#64),
   .val (.int .w64 1017#64), .val (.int .w64 732#64), .val (.int .w64 55004#64),
   .val (.int .w64 (base + 30032#64)), .val (.v128 (nttMont (s1 30) 0xfa13#16)), .val (.int .w64 37463#64),
   .val (.int .w64 zetaBase), .val (.int .w64 24313#64), .val (.int .w64 sHatC),
   .val (.int .w64 608#64), .val (.v128 (s2 7)), .val (.v128 (s2 17)),
   .val (.v128 (nttShq (s1 31) 0x0313#16)), .val (.v128 (nttDup 0x05d5#16)), .val (.v128 (s2 19)),
   .val (.v128 (s2 0)), .val (.v128 (s2 16)), .val (.v128 (s2 28)),
   .val (.v128 (nttDup 0x0d01#16)), .val (.v128 (s2 12)), .val (.v128 (nttMpre (s2 7) 0x34d5#16)),
   .val (.v128 (nttDup 0xcf8e#16)), .val (.v128 (nttShz (s1 31) 0xfa13#16)), .val (.v128 (nttMpre (s2 6) 0x34d5#16)),
   .val (.v128 (s2 13)), .val (.v128 (nttMont (s1 29) 0xfa13#16)), .val (.v128 (s2 1)),
   .val (.v128 (s2 15)), .val (.v128 (s2 3)), .val (.v128 (nttSqq (s2 5) 0x34d5#16)),
   .val (.int .w64 1422#64), .val (.v128 (nttSqq (s2 4) 0x34d5#16)), .val (.v128 (nttSqz (s2 5) 0x05d5#16)),
   .val (.v128 (s2 20)), .val (.v128 (nttSqz (s2 4) 0x05d5#16)), .val (.v128 (s2 14)),
   .val (.v128 (s2 6)), .val (.int .w64 63994#64), .val (.int .w64 18426#64),
   .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
   .val (.int .w64 63965#64), .val (.int .w64 62209#64), .val (.int .w64 49373#64),
   .val (.int .w64 (zetaBase + 128#64)), .val (.int .w64 0#64), .val (.int .w64 shaC),
   .val (.int .w64 21438#64), .val (.int .w64 39294#64), .val (.int .w64 8800#64)]

private def b162InSenv (base sHatC zetaBase shaC cVal : BitVec 64)
    (_s0 _s1 s2 s3 _s4 _s5 : Fin 32 → BitVec 128) : List SymVal :=
  [.val (.int .w64 20159#64), .val (.int .w64 cVal), .val (.int .w64 (cVal + 1#64)),
   .val (.int .w64 (sHatC + 16#64)), .val (.int .w64 (base + 17424#64)), .val (.int .w64 64855#64),
   .val (.int .w64 1017#64), .val (.int .w64 732#64), .val (.int .w64 55004#64),
   .val (.int .w64 (base + 30032#64)), .val (.v128 (nttMpre (s2 21) 0x6e1f#16)), .val (.int .w64 37463#64),
   .val (.int .w64 zetaBase), .val (.int .w64 24313#64), .val (.int .w64 sHatC),
   .val (.int .w64 608#64), .val (.v128 (nttDup 0x011f#16)), .val (.v128 (s2 17)),
   .val (.v128 (s3 4)), .val (.v128 (s2 29)), .val (.v128 (s2 19)),
   .val (.v128 (s3 5)), .val (.v128 (s2 16)), .val (.v128 (s2 28)),
   .val (.v128 (nttDup 0x0d01#16)), .val (.v128 (s3 0)), .val (.v128 (s3 2)),
   .val (.v128 (s2 23)), .val (.v128 (s3 6)), .val (.v128 (s3 7)),
   .val (.v128 (nttDup 0x6e1f#16)), .val (.v128 (s3 3)), .val (.v128 (s2 21)),
   .val (.v128 (nttSqq (s2 14) 0xcf8e#16)), .val (.v128 (nttShq (s2 13) 0xcf8e#16)), .val (.v128 (nttSqz (s2 20) 0x011f#16)),
   .val (.v128 (s3 1)), .val (.int .w64 44629#64), .val (.v128 (nttSqq (s2 15) 0xcf8e#16)),
   .val (.v128 (nttMont (s2 12) 0x058e#16)), .val (.v128 (nttMpre (s2 20) 0x6e1f#16)), .val (.v128 (s2 8)),
   .val (.v128 (nttSqz (s2 14) 0x058e#16)), .val (.v128 (nttShz (s2 13) 0x058e#16)), .val (.v128 (nttSqz (s2 15) 0x058e#16)),
   .val (.v128 (s2 22)), .val (.int .w64 63994#64), .val (.int .w64 18426#64),
   .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
   .val (.int .w64 63965#64), .val (.int .w64 62209#64), .val (.int .w64 49373#64),
   .val (.int .w64 (zetaBase + 128#64)), .val (.int .w64 0#64), .val (.int .w64 shaC),
   .val (.int .w64 21438#64), .val (.int .w64 39294#64), .val (.int .w64 8800#64)]

private def b163InSenv (base sHatC zetaBase shaC cVal : BitVec 64)
    (_s0 _s1 s2 s3 _s4 _s5 : Fin 32 → BitVec 128) : List SymVal :=
  [.val (.int .w64 20159#64), .ptr 1 0, .val (.int .w64 (cVal + 1#64)),
   .val (.int .w64 (sHatC + 16#64)), .val (.int .w64 (base + 17424#64)), .val (.int .w64 64855#64),
   .val (.int .w64 1017#64), .val (.int .w64 732#64), .val (.int .w64 55004#64),
   .val (.int .w64 (base + 30032#64)), .val (.int .w64 37463#64), .val (.int .w64 zetaBase),
   .val (.int .w64 24313#64), .val (.int .w64 sHatC), .val (.int .w64 608#64),
   .val (.v128 (nttShz (s3 2) 0xff55#16)), .val (.v128 (s3 11)), .val (.v128 (s3 14)),
   .val (.v128 (s3 4)), .val (.v128 (s2 29)), .val (.v128 (s2 19)),
   .val (.v128 (s3 5)), .val (.v128 (s3 17)), .val (.v128 (s2 28)),
   .val (.v128 (nttDup 0x0d01#16)), .val (.v128 (s3 0)), .val (.v128 (s3 6)),
   .val (.v128 (s3 7)), .val (.v128 (nttSqz (s3 3) 0xff55#16)), .val (.v128 (nttSqq (s3 3) 0xae55#16)),
   .val (.v128 (s3 9)), .val (.v128 (s3 8)), .val (.v128 (s3 10)),
   .val (.v128 (s3 1)), .val (.int .w64 48842#64), .val (.v128 (s2 18)),
   .val (.v128 (nttSqq (s3 2) 0xae55#16)), .val (.v128 (nttMont (s2 23) 0x011f#16)), .val (.v128 (nttMont (s2 22) 0x011f#16)),
   .val (.v128 (s2 31)), .val (.v128 (s3 15)), .val (.v128 (nttDup 0x6c6e#16)),
   .val (.int .w64 63994#64), .val (.int .w64 18426#64), .val (.int .w64 411#64),
   .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
   .val (.int .w64 62209#64), .val (.int .w64 49373#64), .val (.int .w64 (zetaBase + 128#64)),
   .val (.int .w64 0#64), .val (.int .w64 shaC), .val (.int .w64 21438#64),
   .val (.int .w64 39294#64), .val (.int .w64 8800#64)]

private def b164InSenv (base sHatC zetaBase shaC cVal : BitVec 64)
    (_s0 _s1 s2 s3 _s4 _s5 : Fin 32 → BitVec 128) : List SymVal :=
  [.val (.int .w64 20159#64), .ptr 1 0, .val (.int .w64 (cVal + 1#64)),
   .val (.int .w64 (sHatC + 16#64)), .val (.int .w64 (base + 17424#64)), .val (.int .w64 64855#64),
   .val (.int .w64 1017#64), .val (.int .w64 732#64), .val (.int .w64 55004#64),
   .val (.int .w64 (base + 30032#64)), .val (.v128 (nttSqq (s3 10) 0xf129#16)), .val (.int .w64 37463#64),
   .val (.int .w64 zetaBase), .val (.int .w64 24313#64), .val (.int .w64 sHatC),
   .val (.int .w64 608#64), .val (.v128 (s2 30)), .val (.v128 (s3 18)),
   .val (.v128 (s3 14)), .val (.v128 (s3 4)), .val (.v128 (s2 27)),
   .val (.v128 (s3 5)), .val (.v128 (s3 17)), .val (.v128 (nttDup 0x0d01#16)),
   .val (.v128 (nttDup 0xbeca#16)), .val (.v128 (s3 22)), .val (.v128 (nttMont (s3 6) 0x026e#16)),
   .val (.v128 (nttShq (s3 11) 0xf129#16)), .val (.v128 (nttMont (s2 29) 0x00ca#16)), .val (.v128 (nttMont (s2 28) 0x00ca#16)),
   .val (.v128 (s3 9)), .val (.v128 (nttDup 0xc2b6#16)), .val (.v128 (s3 8)),
   .val (.v128 (nttSqz (s3 10) 0x0629#16)), .val (.int .w64 10690#64), .val (.v128 (nttSqz (s3 11) 0x0629#16)),
   .val (.v128 (nttMont (s3 7) 0x026e#16)), .val (.v128 (nttDup 0x00ca#16)), .val (.v128 (nttMpre (s2 30) 0xbeca#16)),
   .val (.v128 (s2 31)), .val (.v128 (s3 15)), .val (.v128 (s3 19)),
   .val (.v128 (s3 23)), .val (.int .w64 63994#64), .val (.int .w64 18426#64),
   .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
   .val (.int .w64 63965#64), .val (.int .w64 62209#64), .val (.int .w64 49373#64),
   .val (.int .w64 (zetaBase + 128#64)), .val (.int .w64 0#64), .val (.int .w64 shaC),
   .val (.int .w64 21438#64), .val (.int .w64 39294#64), .val (.int .w64 8800#64)]

private def b165InSenv (base sHatC zetaBase shaC cVal : BitVec 64)
    (_s0 _s1 s2 s3 s4 _s5 : Fin 32 → BitVec 128) : List SymVal :=
  [.val (.int .w64 20159#64), .ptr 1 0, .val (.int .w64 (cVal + 1#64)),
   .val (.int .w64 (sHatC + 16#64)), .val (.int .w64 (base + 17424#64)), .val (.int .w64 64855#64),
   .val (.int .w64 1017#64), .val (.int .w64 732#64), .val (.int .w64 55004#64),
   .val (.int .w64 (base + 30032#64)), .val (.v128 (nttShz (s3 18) 0x03c2#16)), .val (.int .w64 37463#64),
   .val (.int .w64 zetaBase), .val (.int .w64 24313#64), .val (.int .w64 sHatC),
   .val (.int .w64 608#64), .val (.v128 (nttMont (s2 31) 0x00ca#16)), .val (.v128 (nttDup 0xfb4e#16)),
   .val (.v128 (s2 27)), .val (.v128 (s3 17)), .val (.v128 (nttDup 0x0d01#16)),
   .val (.v128 (nttMpre (s3 22) 0x054e#16)), .val (.v128 (s3 22)), .val (.v128 (nttDup 0x054e#16)),
   .val (.v128 (s4 13)), .val (.v128 (nttMont (s2 29) 0x00ca#16)), .val (.v128 (nttMont (s2 28) 0x00ca#16)),
   .val (.v128 (s3 12)), .val (.v128 (nttShq (s3 18) 0x29c2#16)), .val (.int .w64 54334#64),
   .val (.v128 (s3 26)), .val (.v128 (s3 30)), .val (.v128 (nttMont (s3 19) 0x03c2#16)),
   .val (.v128 (nttMont (s3 14) 0x00b6#16)), .val (.v128 (nttMont (s3 15) 0x00b6#16)), .val (.v128 (s3 13)),
   .val (.v128 (s3 23)), .val (.int .w64 63994#64), .val (.int .w64 18426#64),
   .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
   .val (.int .w64 63965#64), .val (.int .w64 62209#64), .val (.int .w64 49373#64),
   .val (.int .w64 (zetaBase + 128#64)), .val (.int .w64 0#64), .val (.int .w64 shaC),
   .val (.int .w64 21438#64), .val (.int .w64 39294#64), .val (.int .w64 8800#64)]

private def b166InSenv (base sHatC zetaBase shaC cVal : BitVec 64)
    (_s0 _s1 s2 s3 s4 _s5 : Fin 32 → BitVec 128) : List SymVal :=
  [.val (.int .w64 20159#64), .ptr 1 0, .val (.int .w64 (cVal + 1#64)),
   .val (.int .w64 (sHatC + 16#64)), .val (.int .w64 (base + 17424#64)), .val (.int .w64 64855#64),
   .val (.int .w64 1017#64), .val (.int .w64 732#64), .val (.int .w64 55004#64),
   .val (.int .w64 (base + 30032#64)), .val (.v128 (s3 28)), .val (.int .w64 37463#64),
   .val (.int .w64 zetaBase), .val (.int .w64 24313#64), .val (.int .w64 sHatC),
   .val (.int .w64 608#64), .val (.v128 (nttSqz (s3 31) 0x05bc#16)), .val (.v128 (nttSqq (s3 27) 0xd43e#16)),
   .val (.v128 (nttDup 0x0d01#16)), .val (.v128 (nttShz (s3 27) 0xfa3e#16)), .val (.v128 (nttSqq (s3 30) 0x79bc#16)),
   .val (.v128 (s3 24)), .val (.v128 (nttMont (s2 29) 0x00ca#16)), .val (.v128 (s2 25)),
   .val (.int .w64 59709#64), .val (.v128 (nttMont (s3 26) 0xfa3e#16)), .val (.v128 (nttSqz (s3 30) 0x05bc#16)),
   .val (.v128 (nttMpre (s3 31) 0x79bc#16)), .val (.v128 (s3 29)), .val (.v128 (s4 17)),
   .val (.v128 (s4 24)), .val (.int .w64 63994#64), .val (.int .w64 18426#64),
   .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
   .val (.int .w64 63965#64), .val (.int .w64 62209#64), .val (.int .w64 49373#64),
   .val (.int .w64 (zetaBase + 128#64)), .val (.int .w64 0#64), .val (.int .w64 shaC),
   .val (.int .w64 21438#64), .val (.int .w64 39294#64), .val (.int .w64 8800#64)]

private def b167InSenv (base sHatC zetaBase shaC cVal : BitVec 64)
    (_s0 _s1 _s2 _s3 s4 s5 : Fin 32 → BitVec 128) : List SymVal :=
  [.val (.int .w64 20159#64), .ptr 1 0, .val (.int .w64 (cVal + 1#64)),
   .val (.int .w64 (sHatC + 16#64)), .val (.int .w64 (base + 17424#64)), .val (.int .w64 64855#64),
   .val (.int .w64 1017#64), .val (.int .w64 732#64), .val (.int .w64 55004#64),
   .val (.int .w64 (base + 30032#64)), .val (.v128 (s5 1)), .val (.int .w64 37463#64),
   .val (.int .w64 zetaBase), .val (.int .w64 24313#64), .val (.int .w64 sHatC),
   .val (.int .w64 608#64), .val (.v128 (s4 7)), .val (.v128 (nttDup 0x0d01#16)),
   .val (.v128 (nttShz (s4 5) 0x0108#16)), .val (.v128 (s4 6)), .val (.v128 (s5 0)),
   .val (.v128 (nttDup 0x017f#16)), .val (.v128 (s4 4)), .val (.v128 (nttDup 0xff33#16)),
   .val (.int .w64 64707#64), .val (.v128 (nttShq (s4 5) 0x9908#16)), .val (.v128 (nttDup 0x15c3#16)),
   .val (.v128 (nttMpre (s4 7) 0x8e7f#16)), .val (.v128 (s4 2)), .val (.v128 (nttShz (s4 3) 0xfad3#16)),
   .val (.v128 (s4 17)), .val (.v128 (nttShq (s4 3) 0x43d3#16)), .val (.int .w64 63994#64),
   .val (.int .w64 18426#64), .val (.int .w64 411#64), .val (.int .w64 8859#64),
   .val (.int .w64 26675#64), .val (.int .w64 63965#64), .val (.int .w64 62209#64),
   .val (.int .w64 49373#64), .val (.int .w64 (zetaBase + 128#64)), .val (.int .w64 0#64),
   .val (.int .w64 shaC), .val (.int .w64 21438#64), .val (.int .w64 39294#64),
   .val (.int .w64 8800#64)]

private def b168InSenv (base sHatC zetaBase shaC cVal : BitVec 64)
    (_s0 _s1 _s2 _s3 s4 _s5 : Fin 32 → BitVec 128) : List SymVal :=
  [.val (.int .w64 20159#64), .ptr 1 0, .val (.int .w64 (cVal + 1#64)),
   .val (.int .w64 (sHatC + 16#64)), .val (.int .w64 (base + 17424#64)), .val (.int .w64 64855#64),
   .val (.int .w64 1017#64), .val (.int .w64 732#64), .val (.int .w64 55004#64),
   .val (.int .w64 (base + 30032#64)), .val (.v128 (s4 10)), .val (.int .w64 37463#64),
   .val (.int .w64 zetaBase), .val (.int .w64 24313#64), .val (.int .w64 sHatC),
   .val (.int .w64 608#64), .val (.v128 (nttDup 0x5ef9#16)), .val (.v128 (nttShz (s4 13) 0xf9be#16)),
   .val (.v128 (nttDup 0x0d01#16)), .val (.v128 (s4 12)), .val (.v128 (nttDup 0xf9fa#16)),
   .val (.v128 (s4 18)), .val (.v128 (s4 14)), .val (.v128 (nttDup 0x03f9#16)),
   .val (.v128 (nttDup 0xf9dd#16)), .val (.v128 (nttDup 0xff33#16)), .val (.int .w64 (0#64 ||| (sHatC + 16#64))),
   .val (.v128 (nttSqz (s4 15) 0xff7e#16)), .val (.v128 (nttMont (s4 11) 0x05b2#16)), .val (.v128 (nttSqq (s4 13) 0x53be#16)),
   .val (.v128 (nttSqq (s4 17) 0x9257#16)), .val (.v128 (s4 19)), .val (.v128 (nttSqz (s4 17) 0xfd57#16)),
   .val (.v128 (nttSqq (s4 15) 0x997e#16)), .val (.int .w64 63994#64), .val (.int .w64 18426#64),
   .val (.int .w64 411#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
   .val (.int .w64 63965#64), .val (.int .w64 62209#64), .val (.int .w64 49373#64),
   .val (.int .w64 (zetaBase + 128#64)), .val (.int .w64 0#64), .val (.int .w64 shaC),
   .val (.int .w64 21438#64), .val (.int .w64 39294#64), .val (.int .w64 8800#64)]

private def b169InSenv (base sHatC zetaBase shaC cVal : BitVec 64)
    (_s0 _s1 _s2 _s3 s4 s5 : Fin 32 → BitVec 128) : List SymVal :=
  [.val (.int .w64 20159#64), .ptr 1 0, .val (.int .w64 (cVal + 1#64)),
   .val (.int .w64 (sHatC + 16#64)), .val (.int .w64 (base + 17424#64)), .val (.int .w64 64855#64),
   .val (.int .w64 1017#64), .val (.int .w64 732#64), .val (.int .w64 55004#64),
   .val (.int .w64 (base + 30032#64)), .val (.v128 (s4 20)), .val (.int .w64 37463#64),
   .val (.int .w64 zetaBase), .val (.int .w64 24313#64), .val (.int .w64 sHatC),
   .val (.int .w64 608#64), .val (.v128 (s4 26)), .val (.v128 (nttMpre (s4 27) 0x229b#16)),
   .val (.v128 (nttDup 0x0d01#16)), .val (.v128 (nttSqz (s4 25) 0xf9fa#16)), .val (.v128 (nttDup 0xc0dd#16)),
   .val (.v128 (nttMpre (s4 29) 0x6833#16)), .val (.v128 (s4 30)), .val (.v128 (nttSqz (s4 29) 0xff33#16)),
   .val (.v128 (s4 28)), .val (.v128 (s4 31)), .val (.v128 (nttDup 0xf9dd#16)),
   .val (.int .w64 (0#64 ||| (sHatC + 16#64))), .val (.v128 (nttShz (s4 23) 0x0260#16)), .val (.v128 (s4 22)),
   .val (.v128 (s5 20)), .val (.v128 (nttShq (s4 23) 0x2260#16)), .val (.v128 (nttSqq (s4 25) 0x47fa#16)),
   .val (.v128 (nttSqz (s4 27) 0x019b#16)), .val (.v128 (s4 24)), .val (.v128 (nttMont (s4 21) 0x02dc#16)),
   .val (.int .w64 63994#64), .val (.int .w64 18426#64), .val (.int .w64 411#64),
   .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
   .val (.int .w64 62209#64), .val (.int .w64 49373#64), .val (.int .w64 (zetaBase + 128#64)),
   .val (.int .w64 0#64), .val (.int .w64 shaC), .val (.int .w64 21438#64),
   .val (.int .w64 39294#64), .val (.int .w64 8800#64)]

private def b159InSenvA (base sHatC zetaBase shaC cVal : BitVec 64)
    (_s0 s1 s2 _s3 _s4 _s5 : Fin 32 → BitVec 128) : List SymVal :=
  [.val (.int .w64 20159#64), .val (.int .w64 cVal), .val (.int .w64 (cVal + 1#64)),
   .val (.int .w64 (sHatC + 16#64)), .ptr 0 17424, .val (.int .w64 64855#64),
   .val (.int .w64 1017#64), .val (.int .w64 732#64), .val (.int .w64 55004#64),
   .val (.int .w64 (base + 30032#64)), .val (.v128 (nttShz (s1 11) 0xfe99#16)), .val (.int .w64 37463#64),
   .val (.int .w64 zetaBase), .val (.int .w64 24313#64), .val (.int .w64 sHatC),
   .val (.int .w64 608#64), .val (.v128 (nttSqz (s1 13) 0xfe99#16)), .val (.v128 (nttSqz (s1 12) 0xfe99#16)),
   .val (.v128 (s1 27)), .val (.v128 (s1 31)), .val (.v128 (s1 30)),
   .val (.v128 (s1 28)), .val (.v128 (s1 4)), .val (.v128 (s2 0)),
   .val (.v128 (s1 24)), .val (.v128 (s1 5)), .val (.v128 (nttDup 0x0d01#16)),
   .val (.v128 (s1 25)), .val (.v128 (nttMont (s1 9) 0xfe99#16)), .val (.v128 (s1 26)),
   .val (.v128 (s1 1)), .val (.v128 (nttDup 0xfe99#16)), .val (.v128 (s1 2)),
   .val (.v128 (s2 8)), .val (.v128 (s1 3)), .val (.v128 (s1 29)),
   .val (.int .w64 787#64), .val (.v128 (nttDup 0x3999#16)), .val (.v128 (nttShz (s1 10) 0xfe99#16)),
   .val (.v128 (s1 15)), .val (.v128 (nttShq (s1 11) 0x3999#16)), .val (.v128 (nttMpre (s1 13) 0x3999#16)),
   .val (.v128 (nttMpre (s1 12) 0x3999#16)), .val (.v128 (nttShq (s1 10) 0x3999#16)), .val (.v128 (s1 14)),
   .val (.int .w64 63994#64), .val (.int .w64 18426#64), .val (.int .w64 411#64),
   .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
   .val (.int .w64 62209#64), .val (.int .w64 49373#64), .val (.int .w64 (zetaBase + 128#64)),
   .val (.int .w64 0#64), .val (.int .w64 shaC), .val (.int .w64 21438#64),
   .val (.int .w64 39294#64), .val (.int .w64 8800#64)]

private def b170NttOutSenv (base sHatC zetaBase shaC cVal : BitVec 64) : List SymVal :=
  [.val (.int .w64 20159#64), .ptr 1 0, .val (.int .w64 (cVal + 1#64)),
   .val (.int .w64 (sHatC + 16#64)), .val (.int .w64 (base + 17424#64)), .val (.int .w64 64855#64),
   .val (.int .w64 1017#64), .val (.int .w64 732#64), .val (.int .w64 55004#64),
   .val (.int .w64 (base + 30032#64)), .val (.int .w64 37463#64), .val (.int .w64 zetaBase),
   .val (.int .w64 24313#64), .val (.int .w64 sHatC), .val (.int .w64 608#64),
   .val (.v128 (nttDup 0x0d01#16)), .val (.int .w64 (0#64 ||| (sHatC + 16#64))), .val (.v128 (0x03020302030203020100010001000100#128)),
   .val (.int .w64 63994#64), .val (.int .w64 18426#64), .val (.int .w64 411#64),
   .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
   .val (.int .w64 62209#64), .val (.int .w64 49373#64), .val (.int .w64 (zetaBase + 128#64)),
   .val (.int .w64 0#64), .val (.int .w64 shaC), .val (.int .w64 21438#64),
   .val (.int .w64 39294#64), .val (.int .w64 8800#64)]

private def b157OutC0 (_s0 s1 _s2 _s3 _s4 _s5 : Fin 32 → BitVec 128) : List (Nat × BitVec 128) :=
  [(1760, s1 22), (1728, s1 20), (1856, s1 17),
   (1696, s1 19), (1888, s1 16), (1824, s1 18)]

private def b158OutC0 (_s0 s1 _s2 _s3 _s4 _s5 : Fin 32 → BitVec 128) : List (Nat × BitVec 128) :=
  [(1664, s1 7), (1776, s1 21), (1792, s1 23),
   (1872, s1 6), (1760, s1 22), (1728, s1 20),
   (1856, s1 17), (1696, s1 19), (1888, s1 16),
   (1824, s1 18)]

private def b159OutC0 (_s0 s1 s2 _s3 _s4 _s5 : Fin 32 → BitVec 128) : List (Nat × BitVec 128) :=
  [(1744, s2 11), (1648, s2 2), (1712, s2 9),
   (1808, s2 10), (1680, s2 8), (1664, s1 7),
   (1776, s1 21), (1792, s1 23), (1872, s1 6),
   (1760, s1 22), (1728, s1 20), (1856, s1 17),
   (1696, s1 19), (1888, s1 16), (1824, s1 18)]

private def b160OutC0 (_s0 s1 s2 _s3 _s4 _s5 : Fin 32 → BitVec 128) : List (Nat × BitVec 128) :=
  [(1824, s2 27), (1664, s2 18), (1856, s2 26),
   (1888, s2 25), (1872, s2 24), (1744, s2 11),
   (1648, s2 2), (1712, s2 9), (1808, s2 10),
   (1680, s2 8), (1776, s1 21), (1792, s1 23),
   (1760, s1 22), (1728, s1 20), (1696, s1 19)]

private def b161OutC0 (_s0 s1 s2 _s3 _s4 _s5 : Fin 32 → BitVec 128) : List (Nat × BitVec 128) :=
  [(1696, s2 31), (1728, s2 30), (1824, s2 27),
   (1664, s2 18), (1856, s2 26), (1888, s2 25),
   (1872, s2 24), (1744, s2 11), (1648, s2 2),
   (1712, s2 9), (1808, s2 10), (1680, s2 8),
   (1776, s1 21), (1792, s1 23), (1760, s1 22)]

private def b162OutC0 (_s0 _s1 s2 s3 _s4 _s5 : Fin 32 → BitVec 128) : List (Nat × BitVec 128) :=
  [(1792, s3 21), (1808, s3 20), (1760, s3 13),
   (1776, s3 12), (1696, s2 31), (1728, s2 30),
   (1824, s2 27), (1664, s2 18), (1856, s2 26),
   (1888, s2 25), (1872, s2 24), (1744, s2 11),
   (1648, s2 2), (1712, s2 9), (1680, s2 8)]

private def b162OutC1 (_s0 _s1 _s2 s3 _s4 _s5 : Fin 32 → BitVec 128) : List (Nat × BitVec 128) :=
  [(256, s3 16)]

private def b163OutC1 (_s0 _s1 _s2 s3 s4 _s5 : Fin 32 → BitVec 128) : List (Nat × BitVec 128) :=
  [(80, s4 5), (64, s4 4), (48, s4 3),
   (32, s4 2), (16, s4 1), (0, s4 0),
   (272, s3 17), (256, s3 16)]

private def b164OutC1 (_s0 _s1 _s2 s3 s4 _s5 : Fin 32 → BitVec 128) : List (Nat × BitVec 128) :=
  [(176, s4 11), (160, s4 10), (144, s4 9),
   (128, s4 8), (112, s4 7), (96, s4 6),
   (80, s4 5), (64, s4 4), (48, s4 3),
   (32, s4 2), (16, s4 1), (0, s4 0),
   (272, s3 17), (256, s3 16)]

private def b165OutC1 (_s0 _s1 _s2 _s3 s4 _s5 : Fin 32 → BitVec 128) : List (Nat × BitVec 128) :=
  [(368, s4 23), (352, s4 22), (336, s4 21),
   (320, s4 20), (304, s4 19), (288, s4 18),
   (256, s4 16), (240, s4 15), (224, s4 14),
   (272, s4 17), (208, s4 13), (192, s4 12),
   (176, s4 11), (160, s4 10), (144, s4 9),
   (128, s4 8), (112, s4 7), (96, s4 6),
   (80, s4 5), (64, s4 4), (48, s4 3),
   (32, s4 2), (16, s4 1), (0, s4 0)]

private def b166OutC1 (_s0 _s1 _s2 _s3 s4 _s5 : Fin 32 → BitVec 128) : List (Nat × BitVec 128) :=
  [(496, s4 31), (480, s4 30), (464, s4 29),
   (448, s4 28), (432, s4 27), (416, s4 26),
   (400, s4 25), (384, s4 24), (368, s4 23),
   (352, s4 22), (336, s4 21), (320, s4 20),
   (304, s4 19), (288, s4 18), (256, s4 16),
   (240, s4 15), (224, s4 14), (272, s4 17),
   (208, s4 13), (192, s4 12), (176, s4 11),
   (160, s4 10), (144, s4 9), (128, s4 8),
   (112, s4 7), (96, s4 6), (80, s4 5),
   (64, s4 4), (48, s4 3), (32, s4 2),
   (16, s4 1), (0, s4 0)]

private def b167OutC1 (_s0 _s1 _s2 _s3 s4 s5 : Fin 32 → BitVec 128) : List (Nat × BitVec 128) :=
  [(144, s5 9), (128, s5 8), (112, s5 7),
   (96, s5 6), (80, s5 5), (64, s5 4),
   (48, s5 3), (32, s5 2), (16, s5 1),
   (0, s5 0), (496, s4 31), (480, s4 30),
   (464, s4 29), (448, s4 28), (432, s4 27),
   (416, s4 26), (400, s4 25), (384, s4 24),
   (368, s4 23), (352, s4 22), (336, s4 21),
   (320, s4 20), (304, s4 19), (288, s4 18),
   (256, s4 16), (240, s4 15), (224, s4 14),
   (272, s4 17), (208, s4 13), (192, s4 12),
   (176, s4 11), (160, s4 10)]

private def b168OutC1 (_s0 _s1 _s2 _s3 s4 s5 : Fin 32 → BitVec 128) : List (Nat × BitVec 128) :=
  [(304, s5 19), (288, s5 18), (272, s5 17),
   (256, s5 16), (240, s5 15), (224, s5 14),
   (208, s5 13), (192, s5 12), (176, s5 11),
   (160, s5 10), (144, s5 9), (128, s5 8),
   (112, s5 7), (96, s5 6), (80, s5 5),
   (64, s5 4), (48, s5 3), (32, s5 2),
   (16, s5 1), (0, s5 0), (496, s4 31),
   (480, s4 30), (464, s4 29), (448, s4 28),
   (432, s4 27), (416, s4 26), (400, s4 25),
   (384, s4 24), (368, s4 23), (352, s4 22),
   (336, s4 21), (320, s4 20)]

private def b169OutC1 (_s0 _s1 _s2 _s3 _s4 s5 : Fin 32 → BitVec 128) : List (Nat × BitVec 128) :=
  [(496, s5 31), (480, s5 30), (464, s5 29),
   (448, s5 28), (432, s5 27), (416, s5 26),
   (400, s5 25), (384, s5 24), (368, s5 23),
   (352, s5 22), (336, s5 21), (320, s5 20),
   (304, s5 19), (288, s5 18), (272, s5 17),
   (256, s5 16), (240, s5 15), (224, s5 14),
   (208, s5 13), (192, s5 12), (176, s5 11),
   (160, s5 10), (144, s5 9), (128, s5 8),
   (112, s5 7), (96, s5 6), (80, s5 5),
   (64, s5 4), (48, s5 3), (32, s5 2),
   (16, s5 1), (0, s5 0)]

set_option maxRecDepth 8192 in
private theorem b157_step_ok (base sHatC zetaBase shaC cVal : BitVec 64)
    (ch0 : Nat → BitVec 128) (s1 s2 s3 s4 s5 : Fin 32 → BitVec 128)
    (hS1 : ∀ i, FromSeedPolyBase.vecBinomLayer7 (fun k : Fin 32 => ch0 (1089 + k.1)) i = s1 i) :
    let s0 : Fin 32 → BitVec 128 := fun k => ch0 (1089 + k.1)
    ∃ e157 c0_157,
      stepMlKemOpsFast (fun _ => none) noiseSAllocaMap b157Ops
        (b157InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5).reverse
        (ntt1Bufs base ch0 ([])) =
        some (e157, ntt1Bufs base ch0 c0_157) ∧
      ([121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 6, 8, 53, 13, 12, 23, 1, 10, 18, 57, 3, 49, 44, 55, 47, 43, 77, 7, 4, 11, 20, 87, 106, 105, 104, 103, 102, 101, 100, 99, 98, 70, 97, 96, 95, 94].map (symEnvGet e157)) =
        b158InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5 ∧
      c0_157 = b157OutC0 s0 s1 s2 s3 s4 s5 := by
  intro s0; change ∀ i, FromSeedPolyBase.vecBinomLayer7 s0 i = s1 i at hS1
  refine ⟨_, _, rfl, ?_, ?_⟩
  · change
      [.val (.int .w64 20159#64), .val (.int .w64 cVal),
       .val (.int .w64 (cVal + 1#64)), .val (.int .w64 (sHatC + 16#64)),
       .ptr 0 17424, .val (.int .w64 64855#64),
       .val (.int .w64 1017#64), .val (.int .w64 732#64),
       .val (.int .w64 55004#64), .val (.int .w64 (base + 30032#64)),
       .val (.int .w64 37463#64), .val (.int .w64 zetaBase),
       .val (.int .w64 24313#64), .val (.int .w64 sHatC),
       .val (.int .w64 608#64), .val (.v128 (nttMul (s0 25) (nttDup 0xf9c0#16))),
       .val (.v128 (nttMul (s0 24) (nttDup 0xf9c0#16))), .val (.v128 (s0 11)),
       .val (.v128 (nttMul (s0 29) (nttDup 0xf9c0#16))), .val (.v128 (nttSub (s0 12) (nttMul (s0 28) (nttDup 0xf9c0#16)))),
       .val (.v128 (nttAdd (s0 4) (nttMul (s0 20) (nttDup 0xf9c0#16)))), .val (.v128 (s0 31)),
       .val (.v128 (nttAdd (s0 5) (nttMul (s0 21) (nttDup 0xf9c0#16)))), .val (.v128 (s0 7)),
       .val (.v128 (s0 8)), .val (.v128 (nttAdd (s0 12) (nttMul (s0 28) (nttDup 0xf9c0#16)))),
       .val (.v128 (nttAdd (s0 0) (nttMul (s0 16) (nttDup 0xf9c0#16)))), .val (.v128 (nttAdd (s0 1) (nttMul (s0 17) (nttDup 0xf9c0#16)))),
       .val (.v128 (s0 27)), .val (.v128 (nttAdd (s0 2) (nttMul (s0 18) (nttDup 0xf9c0#16)))),
       .val (.v128 (nttAdd (s0 3) (nttMul (s0 19) (nttDup 0xf9c0#16)))), .val (.int .w64 14745#64),
       .val (.v128 (nttAdd (s0 6) (nttMul (s0 22) (nttDup 0xf9c0#16)))), .val (.v128 (s0 9)),
       .val (.v128 (nttSub (s0 5) (nttMul (s0 21) (nttDup 0xf9c0#16)))), .val (.v128 (nttMul (s0 23) (nttDup 0xf9c0#16))),
       .val (.v128 (nttDup 0xf9c0#16)), .val (.int .w64 63994#64),
       .val (.int .w64 18426#64), .val (.int .w64 411#64),
       .val (.int .w64 8859#64), .val (.int .w64 26675#64),
       .val (.int .w64 63965#64), .val (.int .w64 62209#64),
       .val (.int .w64 49373#64), .val (.int .w64 (zetaBase + 128#64)),
       .val (.int .w64 0#64), .val (.int .w64 shaC),
       .val (.int .w64 21438#64), .val (.int .w64 39294#64),
       .val (.int .w64 8800#64)] =
      b158InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5
    dsimp only [b158InSenv, nttDup, nttAdd, nttSub, nttMul, nttSqdmulh, nttSshr1, nttM1, nttMpre, nttSqz, nttShz, nttSqq, nttShq, nttMont]
    simp only [FromSeedNttPure.s1_f00, FromSeedNttPure.s1_f01, FromSeedNttPure.s1_f02, FromSeedNttPure.s1_f03, FromSeedNttPure.s1_f04, FromSeedNttPure.s1_f05, FromSeedNttPure.s1_f06, FromSeedNttPure.s1_f12, FromSeedNttPure.s1_f21, FromSeedNttPure.s1_f28, hS1]
  · change
      [(1760, nttSub (s0 6) (nttMul (s0 22) (nttDup 0xf9c0#16))), (1728, nttSub (s0 4) (nttMul (s0 20) (nttDup 0xf9c0#16))),
       (1856, nttSub (s0 1) (nttMul (s0 17) (nttDup 0xf9c0#16))), (1696, nttSub (s0 3) (nttMul (s0 19) (nttDup 0xf9c0#16))),
       (1888, nttSub (s0 0) (nttMul (s0 16) (nttDup 0xf9c0#16))), (1824, nttSub (s0 2) (nttMul (s0 18) (nttDup 0xf9c0#16)))] =
      b157OutC0 s0 s1 s2 s3 s4 s5
    dsimp only [b157OutC0, nttDup, nttAdd, nttSub, nttMul, nttSqdmulh, nttSshr1, nttM1, nttMpre, nttSqz, nttShz, nttSqq, nttShq, nttMont]
    simp only [FromSeedNttPure.s1_f16, FromSeedNttPure.s1_f17, FromSeedNttPure.s1_f18, FromSeedNttPure.s1_f19, FromSeedNttPure.s1_f20, FromSeedNttPure.s1_f22, hS1]

set_option maxRecDepth 8192 in
private theorem b158_step_ok (base sHatC zetaBase shaC cVal : BitVec 64)
    (ch0 : Nat → BitVec 128) (s1 s2 s3 s4 s5 : Fin 32 → BitVec 128)
    (hS1 : ∀ i, FromSeedPolyBase.vecBinomLayer7 (fun k : Fin 32 => ch0 (1089 + k.1)) i = s1 i)
    (hS2 : ∀ i, FromSeedPolyBase.vecStage8h 8 2 s1 i = s2 i) :
    let s0 : Fin 32 → BitVec 128 := fun k => ch0 (1089 + k.1)
    ∃ e158 c0_158,
      stepMlKemOpsFast (fun _ => none) noiseSAllocaMap b158Ops
        (b158InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5).reverse
        (ntt1Bufs base ch0 (b157OutC0 s0 s1 s2 s3 s4 s5)) =
        some (e158, ntt1Bufs base ch0 c0_158) ∧
      ([123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 2, 113, 112, 111, 110, 109, 5, 0, 45, 11, 18, 104, 103, 6, 66, 101, 51, 65, 4, 42, 96, 59, 94, 3, 93, 33, 21, 70, 12, 10, 1, 8, 9, 7, 17, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73].map (symEnvGet e158)) =
        b159InSenvA base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5 ∧
      c0_158 = b158OutC0 s0 s1 s2 s3 s4 s5 := by
  intro s0; change ∀ i, FromSeedPolyBase.vecBinomLayer7 s0 i = s1 i at hS1
  refine ⟨_, _, rfl, ?_, ?_⟩
  · change
      [.val (.int .w64 20159#64), .val (.int .w64 cVal),
       .val (.int .w64 (cVal + 1#64)), .val (.int .w64 (sHatC + 16#64)),
       .ptr 0 17424, .val (.int .w64 64855#64),
       .val (.int .w64 1017#64), .val (.int .w64 732#64),
       .val (.int .w64 55004#64), .val (.int .w64 (base + 30032#64)),
       .val (.v128 (nttSshr1 (nttSqdmulh (nttAdd (s0 11) (nttMul (s0 27) (nttDup 0xf9c0#16))) (nttDup 0xfe99#16)))), .val (.int .w64 37463#64),
       .val (.int .w64 zetaBase), .val (.int .w64 24313#64),
       .val (.int .w64 sHatC), .val (.int .w64 608#64),
       .val (.v128 (nttSqdmulh (nttAdd (s0 13) (nttM1 (s0 29))) (nttDup 0xfe99#16))), .val (.v128 (nttSqdmulh (s1 12) (nttDup 0xfe99#16))),
       .val (.v128 (nttSub (s0 11) (nttMul (s0 27) (nttDup 0xf9c0#16)))), .val (.v128 (nttSub (s0 15) (nttMul (s0 31) (nttDup 0xf9c0#16)))),
       .val (.v128 (nttSub (s0 14) (nttMul (s0 30) (nttDup 0xf9c0#16)))), .val (.v128 (s1 28)),
       .val (.v128 (s1 4)), .val (.v128 (nttAdd (nttSub (nttSshr1 (nttSqdmulh (nttAdd (s0 8) (nttM1 (s0 24))) (nttDup 0xfe99#16))) (nttSshr1 (nttSqdmulh (nttMul (nttAdd (s0 8) (nttM1 (s0 24))) (nttDup 0x3999#16)) (nttDup 0x0d01#16)))) (s1 0))),
       .val (.v128 (nttSub (s0 8) (nttM1 (s0 24)))), .val (.v128 (s1 5)),
       .val (.v128 (nttDup 0x0d01#16)), .val (.v128 (nttSub (s0 9) (nttM1 (s0 25)))),
       .val (.v128 (nttSub (nttSshr1 (nttSqdmulh (nttAdd (s0 9) (nttM1 (s0 25))) (nttDup 0xfe99#16))) (nttSshr1 (nttSqdmulh (nttMul (nttAdd (s0 9) (nttM1 (s0 25))) (nttDup 0x3999#16)) (nttDup 0x0d01#16))))), .val (.v128 (nttSub (s0 10) (nttMul (s0 26) (nttDup 0xf9c0#16)))),
       .val (.v128 (s1 1)), .val (.v128 (nttDup 0xfe99#16)),
       .val (.v128 (s1 2)), .val (.v128 (nttSub (s1 0) (nttSub (nttSshr1 (nttSqdmulh (nttAdd (s0 8) (nttM1 (s0 24))) (nttDup 0xfe99#16))) (nttSshr1 (nttSqdmulh (nttMul (nttAdd (s0 8) (nttM1 (s0 24))) (nttDup 0x3999#16)) (nttDup 0x0d01#16)))))),
       .val (.v128 (s1 3)), .val (.v128 (nttSub (s0 13) (nttM1 (s0 29)))),
       .val (.int .w64 787#64), .val (.v128 (nttDup 0x3999#16)),
       .val (.v128 (nttSshr1 (nttSqdmulh (nttAdd (s0 10) (nttMul (s0 26) (nttDup 0xf9c0#16))) (nttDup 0xfe99#16)))), .val (.v128 (nttAdd (s0 15) (nttMul (s0 31) (nttDup 0xf9c0#16)))),
       .val (.v128 (nttSshr1 (nttSqdmulh (nttMul (nttAdd (s0 11) (nttMul (s0 27) (nttDup 0xf9c0#16))) (nttDup 0x3999#16)) (nttDup 0x0d01#16)))), .val (.v128 (nttMul (nttAdd (s0 13) (nttM1 (s0 29))) (nttDup 0x3999#16))),
       .val (.v128 (nttMul (s1 12) (nttDup 0x3999#16))), .val (.v128 (nttSshr1 (nttSqdmulh (nttMul (nttAdd (s0 10) (nttMul (s0 26) (nttDup 0xf9c0#16))) (nttDup 0x3999#16)) (nttDup 0x0d01#16)))),
       .val (.v128 (nttAdd (s0 14) (nttMul (s0 30) (nttDup 0xf9c0#16)))), .val (.int .w64 63994#64),
       .val (.int .w64 18426#64), .val (.int .w64 411#64),
       .val (.int .w64 8859#64), .val (.int .w64 26675#64),
       .val (.int .w64 63965#64), .val (.int .w64 62209#64),
       .val (.int .w64 49373#64), .val (.int .w64 (zetaBase + 128#64)),
       .val (.int .w64 0#64), .val (.int .w64 shaC),
       .val (.int .w64 21438#64), .val (.int .w64 39294#64),
       .val (.int .w64 8800#64)] =
      b159InSenvA base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5
    dsimp only [b159InSenvA, nttDup, nttAdd, nttSub, nttMul, nttSqdmulh, nttSshr1, nttM1, nttMpre, nttSqz, nttShz, nttSqq, nttShq, nttMont]
    simp only [FromSeedNttPure.mont_02, FromSeedNttPure.add_montMul_comm, FromSeedNttPure.s1_f08, FromSeedNttPure.s1_f09, FromSeedNttPure.s1_f10, FromSeedNttPure.s1_f11, FromSeedNttPure.s1_f13, FromSeedNttPure.s1_f14, FromSeedNttPure.s1_f15, FromSeedNttPure.s1_f24, FromSeedNttPure.s1_f25, FromSeedNttPure.s1_f26, FromSeedNttPure.s1_f27, FromSeedNttPure.s1_f29, FromSeedNttPure.s1_f30, FromSeedNttPure.s1_f31, FromSeedNttPure.s2_f00, FromSeedNttPure.s2_f08, hS1, hS2]
  · change
      [(1664, nttAdd (s0 7) (nttM1 (s0 23))), (1776, s1 21),
       (1792, nttSub (s0 7) (nttM1 (s0 23))), (1872, s1 6),
       (1760, s1 22), (1728, s1 20),
       (1856, s1 17), (1696, s1 19),
       (1888, s1 16), (1824, s1 18)] =
      b158OutC0 s0 s1 s2 s3 s4 s5
    dsimp only [b158OutC0, nttDup, nttAdd, nttSub, nttMul, nttSqdmulh, nttSshr1, nttM1, nttMpre, nttSqz, nttShz, nttSqq, nttShq, nttMont]
    simp only [FromSeedNttPure.s1_f07, FromSeedNttPure.s1_f23, hS1]

set_option maxRecDepth 8192 in
private theorem b159_step_ok (base sHatC zetaBase shaC cVal : BitVec 64)
    (preCh sHatCh : Nat → BitVec 128) (s0 s1 s2 s3 s4 s5 : Fin 32 → BitVec 128)
    (hS2 : ∀ i, FromSeedPolyBase.vecStage8h 8 2 s1 i = s2 i) :
    ∃ e159 c0_159,
      stepMlKemOpsFast (fun _ => none) noiseSAllocaMap b159Ops
        (b159InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5).reverse
        (ntt2Bufs base sHatC preCh sHatCh (b158OutC0 s0 s1 s2 s3 s4 s5) []) =
        some (e159, ntt2Bufs base sHatC preCh sHatCh c0_159 []) ∧
      ([127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 41, 116, 115, 114, 113, 112, 37, 0, 108, 107, 106, 104, 101, 10, 26, 15, 1, 3, 5, 25, 2, 56, 53, 92, 12, 6, 16, 24, 4, 22, 9, 8, 11, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69].map (symEnvGet e159)) = b160InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5 ∧
      c0_159 = b159OutC0 s0 s1 s2 s3 s4 s5 := by
  refine ⟨_, _, rfl, ?_, ?_⟩
  · change
      [.val (.int .w64 20159#64), .val (.int .w64 cVal),
       .val (.int .w64 (cVal + 1#64)), .val (.int .w64 (sHatC + 16#64)),
       .val (.int .w64 (base + 17424#64)), .val (.int .w64 64855#64),
       .val (.int .w64 1017#64), .val (.int .w64 732#64),
       .val (.int .w64 55004#64), .val (.int .w64 (base + 30032#64)),
       .val (.v128 (nttDup 0x0313#16)), .val (.int .w64 37463#64),
       .val (.int .w64 zetaBase), .val (.int .w64 24313#64),
       .val (.int .w64 sHatC), .val (.int .w64 608#64),
       .val (.v128 (nttDup 0xfa13#16)), .val (.v128 (nttSshr1 (nttSqdmulh (nttMul (s1 26) (nttDup 0x0313#16)) (nttDup 0x0d01#16)))),
       .val (.v128 (s1 31)), .val (.v128 (s1 30)),
       .val (.v128 (s1 28)), .val (.v128 (s2 0)),
       .val (.v128 (nttDup 0x0d01#16)), .val (.v128 (nttSshr1 (nttSqdmulh (s1 25) (nttDup 0xfa13#16)))),
       .val (.v128 (nttSub (s1 4) (nttSub (nttSshr1 (nttSqz (s1 12) 0xfe99#16)) (nttSshr1 (nttSqdmulh (nttMpre (s1 12) 0x3999#16) (nttDup 0x0d01#16)))))), .val (.v128 (nttSshr1 (nttSqdmulh (s1 24) (nttDup 0xfa13#16)))),
       .val (.v128 (nttSshr1 (nttSqdmulh (s1 26) (nttDup 0xfa13#16)))), .val (.v128 (nttSshr1 (nttSqdmulh (nttMul (s1 25) (nttDup 0x0313#16)) (nttDup 0x0d01#16)))),
       .val (.v128 (nttSqdmulh (s1 27) (nttDup 0xfa13#16))), .val (.v128 (nttSub (s1 5) (nttSub (nttSshr1 (nttSqz (s1 13) 0xfe99#16)) (nttSshr1 (nttSqdmulh (nttMpre (s1 13) 0x3999#16) (nttDup 0x0d01#16)))))),
       .val (.v128 (nttSqdmulh (nttMul (s1 27) (nttDup 0x0313#16)) (nttDup 0x0d01#16))), .val (.v128 (nttAdd (nttMont (s1 9) 0xfe99#16) (s1 1))),
       .val (.v128 (nttAdd (nttSub (nttShz (s1 11) 0xfe99#16) (nttShq (s1 11) 0x3999#16)) (s1 3))), .val (.v128 (s1 29)),
       .val (.int .w64 13525#64), .val (.v128 (s1 7)),
       .val (.v128 (s1 16)), .val (.v128 (nttAdd (nttSub (nttSshr1 (nttSqz (s1 13) 0xfe99#16)) (nttSshr1 (nttSqdmulh (nttMpre (s1 13) 0x3999#16) (nttDup 0x0d01#16)))) (s1 5))),
       .val (.v128 (nttSshr1 (nttSqdmulh (nttMul (s1 24) (nttDup 0x0313#16)) (nttDup 0x0d01#16)))), .val (.v128 (nttAdd (nttSub (nttSshr1 (nttSqz (s1 12) 0xfe99#16)) (nttSshr1 (nttSqdmulh (nttMpre (s1 12) 0x3999#16) (nttDup 0x0d01#16)))) (s1 4))),
       .val (.v128 (nttSub (s1 6) (nttSub (nttSshr1 (nttSqdmulh (s1 14) (nttDup 0xfe99#16))) (nttSshr1 (nttSqdmulh (nttMul (s1 14) (nttDup 0x3999#16)) (nttDup 0x0d01#16)))))), .val (.v128 (nttAdd (nttSub (nttSshr1 (nttSqdmulh (s1 14) (nttDup 0xfe99#16))) (nttSshr1 (nttSqdmulh (nttMul (s1 14) (nttDup 0x3999#16)) (nttDup 0x0d01#16)))) (s1 6))),
       .val (.v128 (nttSub (nttSshr1 (nttSqdmulh (s1 15) (nttDup 0xfe99#16))) (nttSshr1 (nttSqdmulh (nttMul (s1 15) (nttDup 0x3999#16)) (nttDup 0x0d01#16))))), .val (.int .w64 63994#64),
       .val (.int .w64 18426#64), .val (.int .w64 411#64),
       .val (.int .w64 8859#64), .val (.int .w64 26675#64),
       .val (.int .w64 63965#64), .val (.int .w64 62209#64),
       .val (.int .w64 49373#64), .val (.int .w64 (zetaBase + 128#64)),
       .val (.int .w64 0#64), .val (.int .w64 shaC),
       .val (.int .w64 21438#64), .val (.int .w64 39294#64),
       .val (.int .w64 8800#64)] =
      b160InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5
    dsimp only [b160InSenv, nttDup, nttAdd, nttSub, nttMul, nttSqdmulh, nttSshr1, nttM1, nttMpre, nttSqz, nttShz, nttSqq, nttShq, nttMont]
    simp only [FromSeedNttPure.mont_02, FromSeedNttPure.add_montMul_comm, FromSeedNttPure.s2_f01, FromSeedNttPure.s2_f03, FromSeedNttPure.s2_f04, FromSeedNttPure.s2_f05, FromSeedNttPure.s2_f06, FromSeedNttPure.s2_f12, FromSeedNttPure.s2_f13, FromSeedNttPure.s2_f14, hS2]
  · change
      [(1744, nttSub (s1 3) (nttSub (nttShz (s1 11) 0xfe99#16) (nttShq (s1 11) 0x3999#16))), (1648, nttAdd (nttSub (nttShz (s1 10) 0xfe99#16) (nttShq (s1 10) 0x3999#16)) (s1 2)),
       (1712, nttSub (s1 1) (nttMont (s1 9) 0xfe99#16)), (1808, nttSub (s1 2) (nttSub (nttShz (s1 10) 0xfe99#16) (nttShq (s1 10) 0x3999#16))),
       (1680, s2 8), (1664, s1 7),
       (1776, s1 21), (1792, s1 23),
       (1872, s1 6), (1760, s1 22),
       (1728, s1 20), (1856, s1 17),
       (1696, s1 19), (1888, s1 16),
       (1824, s1 18)] =
      b159OutC0 s0 s1 s2 s3 s4 s5
    dsimp only [b159OutC0, nttDup, nttAdd, nttSub, nttMul, nttSqdmulh, nttSshr1, nttM1, nttMpre, nttSqz, nttShz, nttSqq, nttShq, nttMont]
    simp only [FromSeedNttPure.mont_02, FromSeedNttPure.add_montMul_comm, FromSeedNttPure.s2_f02, FromSeedNttPure.s2_f09, FromSeedNttPure.s2_f10, FromSeedNttPure.s2_f11, hS2]

set_option maxRecDepth 8192 in
private theorem b160_step_ok (base sHatC zetaBase shaC cVal : BitVec 64)
    (preCh sHatCh : Nat → BitVec 128) (s0 s1 s2 s3 s4 s5 : Fin 32 → BitVec 128)
    (hS2 : ∀ i, FromSeedPolyBase.vecStage8h 8 2 s1 i = s2 i) :
    ∃ e160 c0_160,
      stepMlKemOpsFast (fun _ => none) noiseSAllocaMap b160Ops
        (b160InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5).reverse
        (ntt2Bufs base sHatC preCh sHatCh (b159OutC0 s0 s1 s2 s3 s4 s5) []) =
        some (e160, ntt2Bufs base sHatC preCh sHatCh c0_160 []) ∧
      ([127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 1, 116, 115, 114, 113, 112, 69, 50, 3, 20, 34, 106, 56, 9, 105, 103, 2, 13, 0, 7, 98, 26, 96, 70, 95, 14, 11, 5, 4, 8, 6, 87, 86, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71].map (symEnvGet e160)) = b161InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5 ∧
      c0_160 = b160OutC0 s0 s1 s2 s3 s4 s5 := by
  refine ⟨_, _, rfl, ?_, ?_⟩
  · change
      [.val (.int .w64 20159#64), .val (.int .w64 cVal),
       .val (.int .w64 (cVal + 1#64)), .val (.int .w64 (sHatC + 16#64)),
       .val (.int .w64 (base + 17424#64)), .val (.int .w64 64855#64),
       .val (.int .w64 1017#64), .val (.int .w64 732#64),
       .val (.int .w64 55004#64), .val (.int .w64 (base + 30032#64)),
       .val (.v128 (nttSub (nttSshr1 (nttSqdmulh (s1 30) (nttDup 0xfa13#16))) (nttSshr1 (nttSqdmulh (nttMul (s1 30) (nttDup 0x0313#16)) (nttDup 0x0d01#16))))), .val (.int .w64 37463#64),
       .val (.int .w64 zetaBase), .val (.int .w64 24313#64),
       .val (.int .w64 sHatC), .val (.int .w64 608#64),
       .val (.v128 (nttAdd (nttMont (s1 15) 0xfe99#16) (s1 7))), .val (.v128 (nttAdd (nttSub (nttShz (s1 25) 0xfa13#16) (nttShq (s1 25) 0x0313#16)) (s1 17))),
       .val (.v128 (nttSshr1 (nttSqdmulh (nttMul (s1 31) (nttDup 0x0313#16)) (nttDup 0x0d01#16)))), .val (.v128 (nttDup 0x05d5#16)),
       .val (.v128 (nttAdd (nttSub (nttSshr1 (nttSqz (s1 27) 0xfa13#16)) (nttSshr1 (nttSqq (s1 27) 0x0313#16))) (s1 19))), .val (.v128 (s2 0)),
       .val (.v128 (nttAdd (nttSub (nttShz (s1 24) 0xfa13#16) (nttShq (s1 24) 0x0313#16)) (s1 16))), .val (.v128 (nttSub (s1 20) (nttSub (nttSshr1 (nttSqdmulh (s1 28) (nttDup 0xfa13#16))) (nttSshr1 (nttSqdmulh (nttMul (s1 28) (nttDup 0x0313#16)) (nttDup 0x0d01#16)))))),
       .val (.v128 (nttDup 0x0d01#16)), .val (.v128 (s2 12)),
       .val (.v128 (nttMul (nttAdd (nttMont (s1 15) 0xfe99#16) (s1 7)) (nttDup 0x34d5#16))), .val (.v128 (nttDup 0xcf8e#16)),
       .val (.v128 (nttSshr1 (nttSqdmulh (s1 31) (nttDup 0xfa13#16)))), .val (.v128 (nttMul (s2 6) (nttDup 0x34d5#16))),
       .val (.v128 (s2 13)), .val (.v128 (nttSub (nttSshr1 (nttSqdmulh (s1 29) (nttDup 0xfa13#16))) (nttSshr1 (nttSqdmulh (nttMul (s1 29) (nttDup 0x0313#16)) (nttDup 0x0d01#16))))),
       .val (.v128 (s2 1)), .val (.v128 (nttSub (s1 7) (nttMont (s1 15) 0xfe99#16))),
       .val (.v128 (s2 3)), .val (.v128 (nttSqdmulh (nttMul (s2 5) (nttDup 0x34d5#16)) (nttDup 0x0d01#16))),
       .val (.int .w64 1422#64), .val (.v128 (nttSqdmulh (nttMul (s2 4) (nttDup 0x34d5#16)) (nttDup 0x0d01#16))),
       .val (.v128 (nttSqdmulh (s2 5) (nttDup 0x05d5#16))), .val (.v128 (nttAdd (nttSub (nttSshr1 (nttSqdmulh (s1 28) (nttDup 0xfa13#16))) (nttSshr1 (nttSqdmulh (nttMul (s1 28) (nttDup 0x0313#16)) (nttDup 0x0d01#16)))) (s1 20))),
       .val (.v128 (nttSqdmulh (s2 4) (nttDup 0x05d5#16))), .val (.v128 (s2 14)),
       .val (.v128 (s2 6)), .val (.int .w64 63994#64),
       .val (.int .w64 18426#64), .val (.int .w64 411#64),
       .val (.int .w64 8859#64), .val (.int .w64 26675#64),
       .val (.int .w64 63965#64), .val (.int .w64 62209#64),
       .val (.int .w64 49373#64), .val (.int .w64 (zetaBase + 128#64)),
       .val (.int .w64 0#64), .val (.int .w64 shaC),
       .val (.int .w64 21438#64), .val (.int .w64 39294#64),
       .val (.int .w64 8800#64)] =
      b161InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5
    dsimp only [b161InSenv, nttDup, nttAdd, nttSub, nttMul, nttSqdmulh, nttSshr1, nttM1, nttMpre, nttSqz, nttShz, nttSqq, nttShq, nttMont]
    simp only [FromSeedNttPure.mont_03, FromSeedNttPure.add_montMul_comm, FromSeedNttPure.s2_f07, FromSeedNttPure.s2_f15, FromSeedNttPure.s2_f16, FromSeedNttPure.s2_f17, FromSeedNttPure.s2_f19, FromSeedNttPure.s2_f20, FromSeedNttPure.s2_f28, hS2]
  · change
      [(1824, nttSub (s1 19) (nttSub (nttSshr1 (nttSqz (s1 27) 0xfa13#16)) (nttSshr1 (nttSqq (s1 27) 0x0313#16)))), (1664, nttAdd (nttSub (nttShz (s1 26) 0xfa13#16) (nttShq (s1 26) 0x0313#16)) (s1 18)),
       (1856, nttSub (s1 18) (nttSub (nttShz (s1 26) 0xfa13#16) (nttShq (s1 26) 0x0313#16))), (1888, nttSub (s1 17) (nttSub (nttShz (s1 25) 0xfa13#16) (nttShq (s1 25) 0x0313#16))),
       (1872, nttSub (s1 16) (nttSub (nttShz (s1 24) 0xfa13#16) (nttShq (s1 24) 0x0313#16))), (1744, s2 11),
       (1648, s2 2), (1712, s2 9),
       (1808, s2 10), (1680, s2 8),
       (1776, s1 21), (1792, s1 23),
       (1760, s1 22), (1728, s1 20),
       (1696, s1 19)] =
      b160OutC0 s0 s1 s2 s3 s4 s5
    dsimp only [b160OutC0, nttDup, nttAdd, nttSub, nttMul, nttSqdmulh, nttSshr1, nttM1, nttMpre, nttSqz, nttShz, nttSqq, nttShq, nttMont]
    simp only [FromSeedNttPure.mont_03, FromSeedNttPure.add_montMul_comm, FromSeedNttPure.s2_f18, FromSeedNttPure.s2_f24, FromSeedNttPure.s2_f25, FromSeedNttPure.s2_f26, FromSeedNttPure.s2_f27, hS2]

set_option maxRecDepth 8192 in
private theorem b161_step_ok (base sHatC zetaBase shaC cVal : BitVec 64)
    (preCh sHatCh : Nat → BitVec 128) (s0 s1 s2 s3 s4 s5 : Fin 32 → BitVec 128)
    (hS2 : ∀ i, FromSeedPolyBase.vecStage8h 8 2 s1 i = s2 i)
    (hS3 : ∀ i, FromSeedPolyBase.vecStage8h 4 4 s2 i = s3 i) :
    ∃ e161 c0_161,
      stepMlKemOpsFast (fun _ => none) noiseSAllocaMap b161Ops
        (b161InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5).reverse
        (ntt2Bufs base sHatC preCh sHatCh (b160OutC0 s0 s1 s2 s3 s4 s5) []) =
        some (e161, ntt2Bufs base sHatC preCh sHatCh c0_161 []) ∧
      ([128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 2, 117, 116, 115, 114, 113, 18, 111, 41, 66, 108, 27, 106, 105, 104, 35, 14, 40, 15, 7, 31, 6, 65, 1, 8, 5, 25, 16, 0, 13, 12, 3, 11, 9, 10, 52, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72].map (symEnvGet e161)) = b162InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5 ∧
      c0_161 = b161OutC0 s0 s1 s2 s3 s4 s5 := by
  refine ⟨_, _, rfl, ?_, ?_⟩
  · change
      [.val (.int .w64 20159#64), .val (.int .w64 cVal),
       .val (.int .w64 (cVal + 1#64)), .val (.int .w64 (sHatC + 16#64)),
       .val (.int .w64 (base + 17424#64)), .val (.int .w64 64855#64),
       .val (.int .w64 1017#64), .val (.int .w64 732#64),
       .val (.int .w64 55004#64), .val (.int .w64 (base + 30032#64)),
       .val (.v128 (nttMul (nttAdd (nttMont (s1 29) 0xfa13#16) (s1 21)) (nttDup 0x6e1f#16))), .val (.int .w64 37463#64),
       .val (.int .w64 zetaBase), .val (.int .w64 24313#64),
       .val (.int .w64 sHatC), .val (.int .w64 608#64),
       .val (.v128 (nttDup 0x011f#16)), .val (.v128 (s2 17)),
       .val (.v128 (nttSub (s2 0) (nttSub (nttSshr1 (nttSqz (s2 4) 0x05d5#16)) (nttSshr1 (nttSqq (s2 4) 0x34d5#16))))), .val (.v128 (nttSub (s1 21) (nttMont (s1 29) 0xfa13#16))),
       .val (.v128 (s2 19)), .val (.v128 (nttSub (s2 1) (nttSub (nttSshr1 (nttSqz (s2 5) 0x05d5#16)) (nttSshr1 (nttSqq (s2 5) 0x34d5#16))))),
       .val (.v128 (s2 16)), .val (.v128 (s2 28)),
       .val (.v128 (nttDup 0x0d01#16)), .val (.v128 (nttAdd (nttSub (nttSshr1 (nttSqz (s2 4) 0x05d5#16)) (nttSshr1 (nttSqq (s2 4) 0x34d5#16))) (s2 0))),
       .val (.v128 (nttAdd (nttSub (nttSshr1 (nttSqdmulh (s2 6) (nttDup 0x05d5#16))) (nttSshr1 (nttSqdmulh (nttMpre (s2 6) 0x34d5#16) (nttDup 0x0d01#16)))) (s2 2))), .val (.v128 (nttAdd (nttSub (nttShz (s1 31) 0xfa13#16) (nttShq (s1 31) 0x0313#16)) (s1 23))),
       .val (.v128 (nttSub (s2 2) (nttSub (nttSshr1 (nttSqdmulh (s2 6) (nttDup 0x05d5#16))) (nttSshr1 (nttSqdmulh (nttMpre (s2 6) 0x34d5#16) (nttDup 0x0d01#16)))))), .val (.v128 (nttSub (s2 3) (nttSub (nttSshr1 (nttSqdmulh (s2 7) (nttDup 0x05d5#16))) (nttSshr1 (nttSqdmulh (nttMpre (s2 7) 0x34d5#16) (nttDup 0x0d01#16)))))),
       .val (.v128 (nttDup 0x6e1f#16)), .val (.v128 (nttAdd (nttSub (nttSshr1 (nttSqdmulh (s2 7) (nttDup 0x05d5#16))) (nttSshr1 (nttSqdmulh (nttMpre (s2 7) 0x34d5#16) (nttDup 0x0d01#16)))) (s2 3))),
       .val (.v128 (nttAdd (nttMont (s1 29) 0xfa13#16) (s1 21))), .val (.v128 (nttSqdmulh (nttMul (s2 14) (nttDup 0xcf8e#16)) (nttDup 0x0d01#16))),
       .val (.v128 (nttSshr1 (nttSqdmulh (nttMul (s2 13) (nttDup 0xcf8e#16)) (nttDup 0x0d01#16)))), .val (.v128 (nttSqdmulh (s2 20) (nttDup 0x011f#16))),
       .val (.v128 (nttAdd (nttSub (nttSshr1 (nttSqz (s2 5) 0x05d5#16)) (nttSshr1 (nttSqq (s2 5) 0x34d5#16))) (s2 1))), .val (.int .w64 44629#64),
       .val (.v128 (nttSqdmulh (nttMul (s2 15) (nttDup 0xcf8e#16)) (nttDup 0x0d01#16))), .val (.v128 (nttSub (nttSshr1 (nttSqdmulh (s2 12) (nttDup 0x058e#16))) (nttSshr1 (nttSqdmulh (nttMul (s2 12) (nttDup 0xcf8e#16)) (nttDup 0x0d01#16))))),
       .val (.v128 (nttMul (s2 20) (nttDup 0x6e1f#16))), .val (.v128 (s2 8)),
       .val (.v128 (nttSqdmulh (s2 14) (nttDup 0x058e#16))), .val (.v128 (nttSshr1 (nttSqdmulh (s2 13) (nttDup 0x058e#16)))),
       .val (.v128 (nttSqdmulh (s2 15) (nttDup 0x058e#16))), .val (.v128 (nttAdd (nttMont (s1 30) 0xfa13#16) (s1 22))),
       .val (.int .w64 63994#64), .val (.int .w64 18426#64),
       .val (.int .w64 411#64), .val (.int .w64 8859#64),
       .val (.int .w64 26675#64), .val (.int .w64 63965#64),
       .val (.int .w64 62209#64), .val (.int .w64 49373#64),
       .val (.int .w64 (zetaBase + 128#64)), .val (.int .w64 0#64),
       .val (.int .w64 shaC), .val (.int .w64 21438#64),
       .val (.int .w64 39294#64), .val (.int .w64 8800#64)] =
      b162InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5
    dsimp only [b162InSenv, nttDup, nttAdd, nttSub, nttMul, nttSqdmulh, nttSshr1, nttM1, nttMpre, nttSqz, nttShz, nttSqq, nttShq, nttMont]
    simp only [FromSeedNttPure.mont_03, FromSeedNttPure.mont_04, FromSeedNttPure.mont_05, FromSeedNttPure.add_montMul_comm, FromSeedNttPure.s2_f21, FromSeedNttPure.s2_f22, FromSeedNttPure.s2_f23, FromSeedNttPure.s2_f29, FromSeedNttPure.s3_f00, FromSeedNttPure.s3_f01, FromSeedNttPure.s3_f02, FromSeedNttPure.s3_f03, FromSeedNttPure.s3_f04, FromSeedNttPure.s3_f05, FromSeedNttPure.s3_f06, FromSeedNttPure.s3_f07, hS2, hS3]
  · change
      [(1696, nttSub (s1 23) (nttSub (nttShz (s1 31) 0xfa13#16) (nttShq (s1 31) 0x0313#16))), (1728, nttSub (s1 22) (nttMont (s1 30) 0xfa13#16)),
       (1824, s2 27), (1664, s2 18),
       (1856, s2 26), (1888, s2 25),
       (1872, s2 24), (1744, s2 11),
       (1648, s2 2), (1712, s2 9),
       (1808, s2 10), (1680, s2 8),
       (1776, s1 21), (1792, s1 23),
       (1760, s1 22)] =
      b161OutC0 s0 s1 s2 s3 s4 s5
    dsimp only [b161OutC0, nttDup, nttAdd, nttSub, nttMul, nttSqdmulh, nttSshr1, nttM1, nttMpre, nttSqz, nttShz, nttSqq, nttShq, nttMont]
    simp only [FromSeedNttPure.mont_03, FromSeedNttPure.s2_f30, FromSeedNttPure.s2_f31, hS2]

set_option maxRecDepth 8192 in
private theorem b162_step_ok (base sHatC zetaBase shaC cVal : BitVec 64)
    (preCh sHatCh : Nat → BitVec 128) (s0 s1 s2 s3 s4 s5 : Fin 32 → BitVec 128)
    (hS3 : ∀ i, FromSeedPolyBase.vecStage8h 4 4 s2 i = s3 i) :
    ∃ e162aTail c0Mid e162b c0Out c1Out,
      stepMlKemOpsFast (fun _ => none) noiseSAllocaMap (b162Ops.take 39)
        (b162InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5).reverse
        (ntt2Bufs base sHatC preCh sHatCh (b161OutC0 s0 s1 s2 s3 s4 s5) []) =
        some (.val (.int .w64 ((base + 0x2110#64) + (cVal <<< 9))) :: e162aTail,
          ntt2Bufs base sHatC preCh sHatCh c0Mid []) ∧
      stepMlKemOpsFast (fun _ => none) noiseSAllocaMap (b162Ops.drop 39)
        (.ptr 1 0 :: e162aTail)
        (ntt2Bufs base sHatC preCh sHatCh c0Mid []) =
        some (e162b, ntt2Bufs base sHatC preCh sHatCh c0Out c1Out) ∧
      ([134, 38, 132, 131, 130, 129, 128, 127, 126, 125, 123, 122, 121, 120, 119, 0, 30, 34, 116, 115, 114, 113, 9, 111, 110, 109, 106, 105, 4, 3, 55, 71, 33, 98, 5, 18, 17, 2, 8, 27, 32, 7, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75].map (symEnvGet e162b)) =
        b163InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5 ∧
      c0Out = b162OutC0 s0 s1 s2 s3 s4 s5 ∧ c1Out = b162OutC1 s0 s1 s2 s3 s4 s5 := by
  refine ⟨_, _, _, _, _, rfl, rfl, ?_, ?_, ?_⟩
  · change
      [.val (.int .w64 20159#64), .ptr 1 0,
       .val (.int .w64 (cVal + 1#64)), .val (.int .w64 (sHatC + 16#64)),
       .val (.int .w64 (base + 17424#64)), .val (.int .w64 64855#64),
       .val (.int .w64 1017#64), .val (.int .w64 732#64),
       .val (.int .w64 55004#64), .val (.int .w64 (base + 30032#64)),
       .val (.int .w64 37463#64), .val (.int .w64 zetaBase),
       .val (.int .w64 24313#64), .val (.int .w64 sHatC),
       .val (.int .w64 608#64), .val (.v128 (nttSshr1 (nttSqdmulh (s3 2) (339399662985994394816258201186809020245#128)))),
       .val (.v128 (nttAdd (nttSub (nttSshr1 (nttSqz (s2 15) 0x058e#16)) (nttSshr1 (nttSqq (s2 15) 0xcf8e#16))) (s2 11))), .val (.v128 (nttSub (s2 10) (nttSub (nttSshr1 (nttSqz (s2 14) 0x058e#16)) (nttSshr1 (nttSqq (s2 14) 0xcf8e#16))))),
       .val (.v128 (s3 4)), .val (.v128 (s2 29)),
       .val (.v128 (s2 19)), .val (.v128 (s3 5)),
       .val (.v128 (nttAdd (nttSub (nttSshr1 (nttSqdmulh (s2 21) (nttDup 0x011f#16))) (nttSshr1 (nttSqdmulh (nttMpre (s2 21) 0x6e1f#16) (nttDup 0x0d01#16)))) (s2 17))), .val (.v128 (s2 28)),
       .val (.v128 (nttDup 0x0d01#16)), .val (.v128 (s3 0)),
       .val (.v128 (s3 6)), .val (.v128 (s3 7)),
       .val (.v128 (nttSqdmulh (s3 3) (339399662985994394816258201186809020245#128))), .val (.v128 (nttSqdmulh (nttMul (s3 3) (nttDup 0xae55#16)) (nttDup 0x0d01#16))),
       .val (.v128 (nttAdd (nttSub (nttShz (s2 13) 0x058e#16) (nttShq (s2 13) 0xcf8e#16)) (s2 9))), .val (.v128 (nttAdd (nttMont (s2 12) 0x058e#16) (s2 8))),
       .val (.v128 (nttAdd (nttSub (nttSshr1 (nttSqz (s2 14) 0x058e#16)) (nttSshr1 (nttSqq (s2 14) 0xcf8e#16))) (s2 10))), .val (.v128 (s3 1)),
       .val (.int .w64 48842#64), .val (.v128 (s2 18)),
       .val (.v128 (nttSqdmulh (nttMul (s3 2) (nttDup 0xae55#16)) (nttDup 0x0d01#16))), .val (.v128 (nttSub (nttSshr1 (nttSqdmulh (s2 23) (nttDup 0x011f#16))) (nttSshr1 (nttSqdmulh (nttMul (s2 23) (nttDup 0x6e1f#16)) (nttDup 0x0d01#16))))),
       .val (.v128 (nttSub (nttSshr1 (nttSqdmulh (s2 22) (nttDup 0x011f#16))) (nttSshr1 (nttSqdmulh (nttMul (s2 22) (nttDup 0x6e1f#16)) (nttDup 0x0d01#16))))), .val (.v128 (s2 31)),
       .val (.v128 (nttSub (s2 11) (nttSub (nttSshr1 (nttSqz (s2 15) 0x058e#16)) (nttSshr1 (nttSqq (s2 15) 0xcf8e#16))))), .val (.v128 (nttDup 0x6c6e#16)),
       .val (.int .w64 63994#64), .val (.int .w64 18426#64),
       .val (.int .w64 411#64), .val (.int .w64 8859#64),
       .val (.int .w64 26675#64), .val (.int .w64 63965#64),
       .val (.int .w64 62209#64), .val (.int .w64 49373#64),
       .val (.int .w64 (zetaBase + 128#64)), .val (.int .w64 0#64),
       .val (.int .w64 shaC), .val (.int .w64 21438#64),
       .val (.int .w64 39294#64), .val (.int .w64 8800#64)] =
      b163InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5
    dsimp only [b163InSenv, nttDup, nttAdd, nttSub, nttMul, nttSqdmulh, nttSshr1, nttM1, nttMpre, nttSqz, nttShz, nttSqq, nttShq, nttMont]
    simp only [FromSeedNttPure.dup_movi_ff55, FromSeedNttPure.mont_05, FromSeedNttPure.mont_06, FromSeedNttPure.add_montMul_comm, FromSeedNttPure.s3_f08, FromSeedNttPure.s3_f09, FromSeedNttPure.s3_f10, FromSeedNttPure.s3_f11, FromSeedNttPure.s3_f14, FromSeedNttPure.s3_f15, FromSeedNttPure.s3_f17, hS3]
  · change
      [(1792, nttSub (s2 17) (nttSub (nttSshr1 (nttSqdmulh (s2 21) (nttDup 0x011f#16))) (nttSshr1 (nttSqdmulh (nttMpre (s2 21) 0x6e1f#16) (nttDup 0x0d01#16))))), (1808, nttSub (s2 16) (nttSub (nttSshr1 (nttSqz (s2 20) 0x011f#16)) (nttSshr1 (nttSqdmulh (nttMpre (s2 20) 0x6e1f#16) (nttDup 0x0d01#16))))),
       (1760, nttSub (s2 9) (nttSub (nttShz (s2 13) 0x058e#16) (nttShq (s2 13) 0xcf8e#16))), (1776, nttSub (s2 8) (nttMont (s2 12) 0x058e#16)),
       (1696, s2 31), (1728, s2 30),
       (1824, s2 27), (1664, s2 18),
       (1856, s2 26), (1888, s2 25),
       (1872, s2 24), (1744, s2 11),
       (1648, s2 2), (1712, s2 9),
       (1680, s2 8)] =
      b162OutC0 s0 s1 s2 s3 s4 s5
    dsimp only [b162OutC0, nttDup, nttAdd, nttSub, nttMul, nttSqdmulh, nttSshr1, nttM1, nttMpre, nttSqz, nttShz, nttSqq, nttShq, nttMont]
    simp only [FromSeedNttPure.mont_05, FromSeedNttPure.mont_06, FromSeedNttPure.s3_f12, FromSeedNttPure.s3_f13, FromSeedNttPure.s3_f20, FromSeedNttPure.s3_f21, hS3]
  · change
      [(256, nttAdd (nttSub (nttSshr1 (nttSqz (s2 20) 0x011f#16)) (nttSshr1 (nttSqdmulh (nttMpre (s2 20) 0x6e1f#16) (nttDup 0x0d01#16)))) (s2 16))] =
      b162OutC1 s0 s1 s2 s3 s4 s5
    dsimp only [b162OutC1, nttDup, nttAdd, nttSub, nttMul, nttSqdmulh, nttSshr1, nttM1, nttMpre, nttSqz, nttShz, nttSqq, nttShq, nttMont]
    simp only [FromSeedNttPure.mont_06, FromSeedNttPure.add_montMul_comm, FromSeedNttPure.s3_f16, hS3]

set_option maxRecDepth 8192 in
private theorem b163_step_ok (base sHatC zetaBase shaC cVal : BitVec 64)
    (preCh sHatCh : Nat → BitVec 128) (s0 s1 s2 s3 s4 s5 : Fin 32 → BitVec 128)
    (hS3 : ∀ i, FromSeedPolyBase.vecStage8h 4 4 s2 i = s3 i)
    (hS4 : ∀ i, FromSeedPolyBase.vecStage8h 2 8 s3 i = s4 i) :
    ∃ e163 c1_163,
      stepMlKemOpsFast (fun _ => none) noiseSAllocaMap b163Ops
        (b163InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5).reverse
        (ntt2Bufs base sHatC preCh sHatCh (b162OutC0 s0 s1 s2 s3 s4 s5) (b162OutC1 s0 s1 s2 s3 s4 s5)) =
        some (e163, ntt2Bufs base sHatC preCh sHatCh (b162OutC0 s0 s1 s2 s3 s4 s5) c1_163) ∧
      ([134, 133, 132, 131, 130, 129, 128, 127, 126, 125, 20, 124, 123, 122, 121, 120, 17, 65, 117, 116, 4, 113, 112, 110, 78, 66, 29, 10, 6, 14, 104, 9, 103, 21, 7, 19, 23, 61, 11, 95, 94, 62, 63, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79].map (symEnvGet e163)) = b164InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5 ∧
      c1_163 = b163OutC1 s0 s1 s2 s3 s4 s5 := by
  refine ⟨_, _, rfl, ?_, ?_⟩
  · change
      [.val (.int .w64 20159#64), .ptr 1 0,
       .val (.int .w64 (cVal + 1#64)), .val (.int .w64 (sHatC + 16#64)),
       .val (.int .w64 (base + 17424#64)), .val (.int .w64 64855#64),
       .val (.int .w64 1017#64), .val (.int .w64 732#64),
       .val (.int .w64 55004#64), .val (.int .w64 (base + 30032#64)),
       .val (.v128 (nttSqdmulh (nttMul (s3 10) (nttDup 0xf129#16)) (nttDup 0x0d01#16))), .val (.int .w64 37463#64),
       .val (.int .w64 zetaBase), .val (.int .w64 24313#64),
       .val (.int .w64 sHatC), .val (.int .w64 608#64),
       .val (.v128 (s2 30)), .val (.v128 (nttAdd (nttMont (s2 22) 0x011f#16) (s2 18))),
       .val (.v128 (s3 14)), .val (.v128 (s3 4)),
       .val (.v128 (s2 27)), .val (.v128 (s3 5)),
       .val (.v128 (s3 17)), .val (.v128 (nttDup 0x0d01#16)),
       .val (.v128 (nttDup 0xbeca#16)), .val (.v128 (nttSub (s2 18) (nttMont (s2 22) 0x011f#16))),
       .val (.v128 (nttSub (nttSshr1 (nttSqdmulh (s3 6) (nttDup 0x026e#16))) (nttSshr1 (nttSqdmulh (nttMul (s3 6) (nttDup 0x6c6e#16)) (nttDup 0x0d01#16))))), .val (.v128 (nttSshr1 (nttSqdmulh (nttMul (s3 11) (nttDup 0xf129#16)) (nttDup 0x0d01#16)))),
       .val (.v128 (nttSub (nttSshr1 (nttSqdmulh (s2 29) (1048859969757069804220670949892686026#128))) (nttSshr1 (nttSqdmulh (nttMul (s2 29) (nttDup 0xbeca#16)) (nttDup 0x0d01#16))))), .val (.v128 (nttSub (nttSshr1 (nttSqdmulh (s2 28) (1048859969757069804220670949892686026#128))) (nttSshr1 (nttSqdmulh (nttMul (s2 28) (nttDup 0xbeca#16)) (nttDup 0x0d01#16))))),
       .val (.v128 (s3 9)), .val (.v128 (nttDup 0xc2b6#16)),
       .val (.v128 (s3 8)), .val (.v128 (nttSqdmulh (s3 10) (nttDup 0x0629#16))),
       .val (.int .w64 10690#64), .val (.v128 (nttSqdmulh (s3 11) (nttDup 0x0629#16))),
       .val (.v128 (nttSub (nttSshr1 (nttSqdmulh (s3 7) (nttDup 0x026e#16))) (nttSshr1 (nttSqdmulh (nttMul (s3 7) (nttDup 0x6c6e#16)) (nttDup 0x0d01#16))))), .val (.v128 (1048859969757069804220670949892686026#128)),
       .val (.v128 (nttMul (s2 30) (nttDup 0xbeca#16))), .val (.v128 (s2 31)),
       .val (.v128 (s3 15)), .val (.v128 (nttAdd (nttMont (s2 23) 0x011f#16) (s2 19))),
       .val (.v128 (nttSub (s2 19) (nttMont (s2 23) 0x011f#16))), .val (.int .w64 63994#64),
       .val (.int .w64 18426#64), .val (.int .w64 411#64),
       .val (.int .w64 8859#64), .val (.int .w64 26675#64),
       .val (.int .w64 63965#64), .val (.int .w64 62209#64),
       .val (.int .w64 49373#64), .val (.int .w64 (zetaBase + 128#64)),
       .val (.int .w64 0#64), .val (.int .w64 shaC),
       .val (.int .w64 21438#64), .val (.int .w64 39294#64),
       .val (.int .w64 8800#64)] =
      b164InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5
    dsimp only [b164InSenv, nttDup, nttAdd, nttSub, nttMul, nttSqdmulh, nttSshr1, nttM1, nttMpre, nttSqz, nttShz, nttSqq, nttShq, nttMont]
    simp only [FromSeedNttPure.dup_movi_00ca, FromSeedNttPure.mont_07, FromSeedNttPure.mont_09, FromSeedNttPure.add_montMul_comm, FromSeedNttPure.s3_f18, FromSeedNttPure.s3_f19, FromSeedNttPure.s3_f22, FromSeedNttPure.s3_f23, hS3]
  · change
      [(80, nttAdd (nttSub (nttSshr1 (nttSqdmulh (s3 7) (nttDup 0x026e#16))) (nttSshr1 (nttSqdmulh (nttMul (s3 7) (nttDup 0x6c6e#16)) (nttDup 0x0d01#16)))) (s3 5)), (64, nttAdd (nttSub (nttSshr1 (nttSqdmulh (s3 6) (nttDup 0x026e#16))) (nttSshr1 (nttSqdmulh (nttMul (s3 6) (nttDup 0x6c6e#16)) (nttDup 0x0d01#16)))) (s3 4)),
       (48, nttSub (s3 1) (nttSub (nttSshr1 (nttSqz (s3 3) 0xff55#16)) (nttSshr1 (nttSqq (s3 3) 0xae55#16)))), (32, nttSub (s3 0) (nttSub (nttShz (s3 2) 0xff55#16) (nttSshr1 (nttSqq (s3 2) 0xae55#16)))),
       (16, nttAdd (nttSub (nttSshr1 (nttSqz (s3 3) 0xff55#16)) (nttSshr1 (nttSqq (s3 3) 0xae55#16))) (s3 1)), (0, nttAdd (nttSub (nttShz (s3 2) 0xff55#16) (nttSshr1 (nttSqq (s3 2) 0xae55#16))) (s3 0)),
       (272, s3 17), (256, s3 16)] =
      b163OutC1 s0 s1 s2 s3 s4 s5
    dsimp only [b163OutC1, nttDup, nttAdd, nttSub, nttMul, nttSqdmulh, nttSshr1, nttM1, nttMpre, nttSqz, nttShz, nttSqq, nttShq, nttMont]
    simp only [FromSeedNttPure.mont_08, FromSeedNttPure.mont_09, FromSeedNttPure.add_montMul_comm, FromSeedNttPure.s4_f00, FromSeedNttPure.s4_f01, FromSeedNttPure.s4_f02, FromSeedNttPure.s4_f03, FromSeedNttPure.s4_f04, FromSeedNttPure.s4_f05, hS4]

set_option maxRecDepth 8192 in
private theorem b164_step_ok (base sHatC zetaBase shaC cVal : BitVec 64)
    (preCh sHatCh : Nat → BitVec 128) (s0 s1 s2 s3 s4 s5 : Fin 32 → BitVec 128)
    (hS3 : ∀ i, FromSeedPolyBase.vecStage8h 4 4 s2 i = s3 i)
    (hS4 : ∀ i, FromSeedPolyBase.vecStage8h 2 8 s3 i = s4 i) :
    ∃ e164 c1_164,
      stepMlKemOpsFast (fun _ => none) noiseSAllocaMap b164Ops
        (b164InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5).reverse
        (ntt2Bufs base sHatC preCh sHatCh (b162OutC0 s0 s1 s2 s3 s4 s5) (b163OutC1 s0 s1 s2 s3 s4 s5)) =
        some (e164, ntt2Bufs base sHatC preCh sHatCh (b162OutC0 s0 s1 s2 s3 s4 s5) c1_164) ∧
      ([136, 135, 134, 133, 132, 131, 130, 129, 128, 127, 7, 125, 124, 123, 122, 121, 20, 6, 116, 114, 113, 0, 111, 14, 2, 108, 107, 52, 3, 4, 8, 9, 1, 10, 19, 25, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80].map (symEnvGet e164)) = b165InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5 ∧
      c1_164 = b164OutC1 s0 s1 s2 s3 s4 s5 := by
  refine ⟨_, _, rfl, ?_, ?_⟩
  · change
      [.val (.int .w64 20159#64), .ptr 1 0,
       .val (.int .w64 (cVal + 1#64)), .val (.int .w64 (sHatC + 16#64)),
       .val (.int .w64 (base + 17424#64)), .val (.int .w64 64855#64),
       .val (.int .w64 1017#64), .val (.int .w64 732#64),
       .val (.int .w64 55004#64), .val (.int .w64 (base + 30032#64)),
       .val (.v128 (nttSshr1 (nttSqdmulh (s3 18) (nttDup 0x03c2#16)))), .val (.int .w64 37463#64),
       .val (.int .w64 zetaBase), .val (.int .w64 24313#64),
       .val (.int .w64 sHatC), .val (.int .w64 608#64),
       .val (.v128 (nttSub (nttSshr1 (nttSqdmulh (s2 31) (nttDup 0x00ca#16))) (nttSshr1 (nttSqdmulh (nttMul (s2 31) (nttDup 0xbeca#16)) (nttDup 0x0d01#16))))), .val (.v128 (nttDup 0xfb4e#16)),
       .val (.v128 (s2 27)), .val (.v128 (s3 17)),
       .val (.v128 (nttDup 0x0d01#16)), .val (.v128 (nttMul (s3 22) (nttDup 0x054e#16))),
       .val (.v128 (s3 22)), .val (.v128 (nttDup 0x054e#16)),
       .val (.v128 (nttAdd (nttSub (nttSshr1 (nttSqdmulh (s3 15) (945012447998944081030505509309251766#128))) (nttSshr1 (nttSqdmulh (nttMul (s3 15) (nttDup 0xc2b6#16)) (nttDup 0x0d01#16)))) (s3 13))), .val (.v128 (nttMont (s2 29) 0x00ca#16)),
       .val (.v128 (nttMont (s2 28) 0x00ca#16)), .val (.v128 (s3 12)),
       .val (.v128 (nttSshr1 (nttSqdmulh (nttMul (s3 18) (nttDup 0x29c2#16)) (nttDup 0x0d01#16)))), .val (.int .w64 54334#64),
       .val (.v128 (nttAdd (nttSub (nttSshr1 (nttSqdmulh (s2 30) (nttDup 0x00ca#16))) (nttSshr1 (nttSqdmulh (nttMpre (s2 30) 0xbeca#16) (nttDup 0x0d01#16)))) (s2 26))), .val (.v128 (nttSub (s2 26) (nttSub (nttSshr1 (nttSqdmulh (s2 30) (nttDup 0x00ca#16))) (nttSshr1 (nttSqdmulh (nttMpre (s2 30) 0xbeca#16) (nttDup 0x0d01#16)))))),
       .val (.v128 (nttSub (nttSshr1 (nttSqdmulh (s3 19) (nttDup 0x03c2#16))) (nttSshr1 (nttSqdmulh (nttMul (s3 19) (nttDup 0x29c2#16)) (nttDup 0x0d01#16))))), .val (.v128 (nttSub (nttSshr1 (nttSqdmulh (s3 14) (945012447998944081030505509309251766#128))) (nttSshr1 (nttSqdmulh (nttMul (s3 14) (nttDup 0xc2b6#16)) (nttDup 0x0d01#16))))),
       .val (.v128 (nttSub (nttSshr1 (nttSqdmulh (s3 15) (945012447998944081030505509309251766#128))) (nttSshr1 (nttSqdmulh (nttMul (s3 15) (nttDup 0xc2b6#16)) (nttDup 0x0d01#16))))), .val (.v128 (s3 13)),
       .val (.v128 (s3 23)), .val (.int .w64 63994#64),
       .val (.int .w64 18426#64), .val (.int .w64 411#64),
       .val (.int .w64 8859#64), .val (.int .w64 26675#64),
       .val (.int .w64 63965#64), .val (.int .w64 62209#64),
       .val (.int .w64 49373#64), .val (.int .w64 (zetaBase + 128#64)),
       .val (.int .w64 0#64), .val (.int .w64 shaC),
       .val (.int .w64 21438#64), .val (.int .w64 39294#64),
       .val (.int .w64 8800#64)] =
      b165InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5
    dsimp only [b165InSenv, nttDup, nttAdd, nttSub, nttMul, nttSqdmulh, nttSshr1, nttM1, nttMpre, nttSqz, nttShz, nttSqq, nttShq, nttMont]
    simp only [FromSeedNttPure.dup_movi_00b6, FromSeedNttPure.mont_07, FromSeedNttPure.mont_11, FromSeedNttPure.mont_12, FromSeedNttPure.add_montMul_comm, FromSeedNttPure.s3_f26, FromSeedNttPure.s3_f30, FromSeedNttPure.s4_f13, hS3, hS4]
  · change
      [(176, nttSub (s3 9) (nttSub (nttSshr1 (nttSqz (s3 11) 0x0629#16)) (nttShq (s3 11) 0xf129#16))), (160, nttSub (s3 8) (nttSub (nttSshr1 (nttSqz (s3 10) 0x0629#16)) (nttSshr1 (nttSqq (s3 10) 0xf129#16)))),
       (144, nttAdd (nttSub (nttSshr1 (nttSqz (s3 11) 0x0629#16)) (nttShq (s3 11) 0xf129#16)) (s3 9)), (128, nttAdd (nttSub (nttSshr1 (nttSqz (s3 10) 0x0629#16)) (nttSshr1 (nttSqq (s3 10) 0xf129#16))) (s3 8)),
       (112, nttSub (s3 5) (nttMont (s3 7) 0x026e#16)), (96, nttSub (s3 4) (nttMont (s3 6) 0x026e#16)),
       (80, s4 5), (64, s4 4),
       (48, s4 3), (32, s4 2),
       (16, s4 1), (0, s4 0),
       (272, s3 17), (256, s3 16)] =
      b164OutC1 s0 s1 s2 s3 s4 s5
    dsimp only [b164OutC1, nttDup, nttAdd, nttSub, nttMul, nttSqdmulh, nttSshr1, nttM1, nttMpre, nttSqz, nttShz, nttSqq, nttShq, nttMont]
    simp only [FromSeedNttPure.mont_10, FromSeedNttPure.add_montMul_comm, FromSeedNttPure.s4_f06, FromSeedNttPure.s4_f07, FromSeedNttPure.s4_f08, FromSeedNttPure.s4_f09, FromSeedNttPure.s4_f10, FromSeedNttPure.s4_f11, hS4]

set_option maxRecDepth 8192 in
private theorem b165_step_ok (base sHatC zetaBase shaC cVal : BitVec 64)
    (preCh sHatCh : Nat → BitVec 128) (s0 s1 s2 s3 s4 s5 : Fin 32 → BitVec 128)
    (hS3 : ∀ i, FromSeedPolyBase.vecStage8h 4 4 s2 i = s3 i)
    (hS4 : ∀ i, FromSeedPolyBase.vecStage8h 2 8 s3 i = s4 i) :
    ∃ e165 c1_165,
      stepMlKemOpsFast (fun _ => none) noiseSAllocaMap b165Ops
        (b165InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5).reverse
        (ntt2Bufs base sHatC preCh sHatCh (b162OutC0 s0 s1 s2 s3 s4 s5) (b164OutC1 s0 s1 s2 s3 s4 s5)) =
        some (e165, ntt2Bufs base sHatC preCh sHatCh (b162OutC0 s0 s1 s2 s3 s4 s5) c1_165) ∧
      ([144, 143, 142, 141, 140, 139, 138, 137, 136, 135, 38, 133, 132, 131, 130, 129, 4, 20, 124, 14, 5, 30, 119, 26, 17, 23, 6, 8, 13, 63, 7, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94].map (symEnvGet e165)) = b166InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5 ∧
      c1_165 = b165OutC1 s0 s1 s2 s3 s4 s5 := by
  refine ⟨_, _, rfl, ?_, ?_⟩
  · change
      [.val (.int .w64 20159#64), .ptr 1 0,
       .val (.int .w64 (cVal + 1#64)), .val (.int .w64 (sHatC + 16#64)),
       .val (.int .w64 (base + 17424#64)), .val (.int .w64 64855#64),
       .val (.int .w64 1017#64), .val (.int .w64 732#64),
       .val (.int .w64 55004#64), .val (.int .w64 (base + 30032#64)),
       .val (.v128 (nttSub (s2 24) (nttMont (s2 28) 0x00ca#16))), .val (.int .w64 37463#64),
       .val (.int .w64 zetaBase), .val (.int .w64 24313#64),
       .val (.int .w64 sHatC), .val (.int .w64 608#64),
       .val (.v128 (nttSqdmulh (nttSub (s2 27) (nttMont (s2 31) 0x00ca#16)) (nttDup 0x05bc#16))), .val (.v128 (nttSqdmulh (nttMul (nttAdd (nttMont (s2 31) 0x00ca#16) (s2 27)) (nttDup 0xd43e#16)) (nttDup 0x0d01#16))),
       .val (.v128 (nttDup 0x0d01#16)), .val (.v128 (nttSshr1 (nttSqdmulh (nttAdd (nttMont (s2 31) 0x00ca#16) (s2 27)) (nttDup 0xfa3e#16)))),
       .val (.v128 (nttSqdmulh (nttMul (s3 30) (nttDup 0x79bc#16)) (nttDup 0x0d01#16))), .val (.v128 (nttAdd (nttMont (s2 28) 0x00ca#16) (s2 24))),
       .val (.v128 (nttMont (s2 29) 0x00ca#16)), .val (.v128 (s2 25)),
       .val (.int .w64 59709#64), .val (.v128 (nttSub (nttSshr1 (nttSqdmulh (s3 26) (nttDup 0xfa3e#16))) (nttSshr1 (nttSqdmulh (nttMul (s3 26) (nttDup 0xd43e#16)) (nttDup 0x0d01#16))))),
       .val (.v128 (nttSqdmulh (s3 30) (nttDup 0x05bc#16))), .val (.v128 (nttMul (nttSub (s2 27) (nttMont (s2 31) 0x00ca#16)) (nttDup 0x79bc#16))),
       .val (.v128 (nttSub (s2 25) (nttMont (s2 29) 0x00ca#16))), .val (.v128 (nttAdd (nttMont (s3 19) 0x03c2#16) (s3 17))),
       .val (.v128 (nttAdd (nttSub (nttSshr1 (nttSqdmulh (s3 26) (nttDup 0xfa3e#16))) (nttSshr1 (nttSqdmulh (nttMul (s3 26) (nttDup 0xd43e#16)) (nttDup 0x0d01#16)))) (nttAdd (nttMont (s2 28) 0x00ca#16) (s2 24)))), .val (.int .w64 63994#64),
       .val (.int .w64 18426#64), .val (.int .w64 411#64),
       .val (.int .w64 8859#64), .val (.int .w64 26675#64),
       .val (.int .w64 63965#64), .val (.int .w64 62209#64),
       .val (.int .w64 49373#64), .val (.int .w64 (zetaBase + 128#64)),
       .val (.int .w64 0#64), .val (.int .w64 shaC),
       .val (.int .w64 21438#64), .val (.int .w64 39294#64),
       .val (.int .w64 8800#64)] =
      b166InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5
    dsimp only [b166InSenv, nttDup, nttAdd, nttSub, nttMul, nttSqdmulh, nttSshr1, nttM1, nttMpre, nttSqz, nttShz, nttSqq, nttShq, nttMont]
    simp only [FromSeedNttPure.mont_14, FromSeedNttPure.add_montMul_comm, FromSeedNttPure.s3_f24, FromSeedNttPure.s3_f27, FromSeedNttPure.s3_f28, FromSeedNttPure.s3_f29, FromSeedNttPure.s3_f31, FromSeedNttPure.s4_f17, FromSeedNttPure.s4_f24, hS3, hS4]
  · change
      [(368, nttSub (s3 21) (nttSub (nttSshr1 (nttSqdmulh (s3 23) (nttDup 0xfb4e#16))) (nttSshr1 (nttSqdmulh (nttMul (s3 23) (nttDup 0x054e#16)) (nttDup 0x0d01#16))))), (352, nttSub (s3 20) (nttSub (nttSshr1 (nttSqdmulh (s3 22) (nttDup 0xfb4e#16))) (nttSshr1 (nttSqdmulh (nttMpre (s3 22) 0x054e#16) (nttDup 0x0d01#16))))),
       (336, nttAdd (nttSub (nttSshr1 (nttSqdmulh (s3 23) (nttDup 0xfb4e#16))) (nttSshr1 (nttSqdmulh (nttMul (s3 23) (nttDup 0x054e#16)) (nttDup 0x0d01#16)))) (s3 21)), (320, nttAdd (nttSub (nttSshr1 (nttSqdmulh (s3 22) (nttDup 0xfb4e#16))) (nttSshr1 (nttSqdmulh (nttMpre (s3 22) 0x054e#16) (nttDup 0x0d01#16)))) (s3 20)),
       (304, nttSub (s3 17) (nttMont (s3 19) 0x03c2#16)), (288, nttSub (s3 16) (nttSub (nttShz (s3 18) 0x03c2#16) (nttShq (s3 18) 0x29c2#16))),
       (256, nttAdd (nttSub (nttShz (s3 18) 0x03c2#16) (nttShq (s3 18) 0x29c2#16)) (s3 16)), (240, nttSub (s3 13) (nttMont (s3 15) 0x00b6#16)),
       (224, nttSub (s3 12) (nttMont (s3 14) 0x00b6#16)), (272, nttAdd (nttMont (s3 19) 0x03c2#16) (s3 17)),
       (208, s4 13), (192, nttAdd (nttMont (s3 14) 0x00b6#16) (s3 12)),
       (176, s4 11), (160, s4 10),
       (144, s4 9), (128, s4 8),
       (112, s4 7), (96, s4 6),
       (80, s4 5), (64, s4 4),
       (48, s4 3), (32, s4 2),
       (16, s4 1), (0, s4 0)] =
      b165OutC1 s0 s1 s2 s3 s4 s5
    dsimp only [b165OutC1, nttDup, nttAdd, nttSub, nttMul, nttSqdmulh, nttSshr1, nttM1, nttMpre, nttSqz, nttShz, nttSqq, nttShq, nttMont]
    simp only [FromSeedNttPure.mont_12, FromSeedNttPure.mont_13, FromSeedNttPure.add_montMul_comm, FromSeedNttPure.s4_f12, FromSeedNttPure.s4_f14, FromSeedNttPure.s4_f15, FromSeedNttPure.s4_f16, FromSeedNttPure.s4_f17, FromSeedNttPure.s4_f18, FromSeedNttPure.s4_f19, FromSeedNttPure.s4_f20, FromSeedNttPure.s4_f21, FromSeedNttPure.s4_f22, FromSeedNttPure.s4_f23, hS4]

set_option maxRecDepth 8192 in
private theorem b166_step_ok (base sHatC zetaBase shaC cVal : BitVec 64)
    (preCh sHatCh : Nat → BitVec 128) (s0 s1 s2 s3 s4 s5 : Fin 32 → BitVec 128)
    (hS3 : ∀ i, FromSeedPolyBase.vecStage8h 4 4 s2 i = s3 i)
    (hS4 : ∀ i, FromSeedPolyBase.vecStage8h 2 8 s3 i = s4 i)
    (hS5 : ∀ i, FromSeedPolyBase.vecStage8h 1 16 s4 i = s5 i) :
    ∃ e166 c1_166,
      stepMlKemOpsFast (fun _ => none) noiseSAllocaMap b166Ops
        (b166InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5).reverse
        (ntt2Bufs base sHatC preCh sHatCh (b162OutC0 s0 s1 s2 s3 s4 s5) (b165OutC1 s0 s1 s2 s3 s4 s5)) =
        some (e166, ntt2Bufs base sHatC preCh sHatCh (b162OutC0 s0 s1 s2 s3 s4 s5) c1_166) ∧
      ([146, 145, 144, 143, 142, 141, 140, 139, 138, 137, 5, 135, 134, 133, 132, 131, 21, 128, 1, 24, 6, 11, 69, 80, 2, 0, 4, 7, 62, 12, 117, 8, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102].map (symEnvGet e166)) = b167InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5 ∧
      c1_166 = b166OutC1 s0 s1 s2 s3 s4 s5 := by
  refine ⟨_, _, rfl, ?_, ?_⟩
  · change
      [.val (.int .w64 20159#64), .ptr 1 0,
       .val (.int .w64 (cVal + 1#64)), .val (.int .w64 (sHatC + 16#64)),
       .val (.int .w64 (base + 17424#64)), .val (.int .w64 64855#64),
       .val (.int .w64 1017#64), .val (.int .w64 732#64),
       .val (.int .w64 55004#64), .val (.int .w64 (base + 30032#64)),
       .val (.v128 (nttSub (s4 0) (nttSub (nttSshr1 (nttSqdmulh (s4 1) (nttDup 0x023d#16))) (nttSshr1 (nttSqdmulh (nttMul (s4 1) (nttDup 0xe93d#16)) (nttDup 0x0d01#16)))))), .val (.int .w64 37463#64),
       .val (.int .w64 zetaBase), .val (.int .w64 24313#64),
       .val (.int .w64 sHatC), .val (.int .w64 608#64),
       .val (.v128 (s4 7)), .val (.v128 (nttDup 0x0d01#16)),
       .val (.v128 (nttSshr1 (nttSqdmulh (s4 5) (nttDup 0x0108#16)))), .val (.v128 (s4 6)),
       .val (.v128 (nttAdd (nttSub (nttSshr1 (nttSqdmulh (s4 1) (nttDup 0x023d#16))) (nttSshr1 (nttSqdmulh (nttMul (s4 1) (nttDup 0xe93d#16)) (nttDup 0x0d01#16)))) (s4 0))), .val (.v128 (nttDup 0x017f#16)),
       .val (.v128 (s4 4)), .val (.v128 (339223122199005581086834919937817182003#128)),
       .val (.int .w64 64707#64), .val (.v128 (nttSshr1 (nttSqdmulh (nttMul (s4 5) (nttDup 0x9908#16)) (nttDup 0x0d01#16)))),
       .val (.v128 (nttDup 0x15c3#16)), .val (.v128 (nttMul (s4 7) (nttDup 0x8e7f#16))),
       .val (.v128 (s4 2)), .val (.v128 (nttSshr1 (nttSqdmulh (s4 3) (nttDup 0xfad3#16)))),
       .val (.v128 (s4 17)), .val (.v128 (nttSshr1 (nttSqdmulh (nttMul (s4 3) (nttDup 0x43d3#16)) (nttDup 0x0d01#16)))),
       .val (.int .w64 63994#64), .val (.int .w64 18426#64),
       .val (.int .w64 411#64), .val (.int .w64 8859#64),
       .val (.int .w64 26675#64), .val (.int .w64 63965#64),
       .val (.int .w64 62209#64), .val (.int .w64 49373#64),
       .val (.int .w64 (zetaBase + 128#64)), .val (.int .w64 0#64),
       .val (.int .w64 shaC), .val (.int .w64 21438#64),
       .val (.int .w64 39294#64), .val (.int .w64 8800#64)] =
      b167InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5
    dsimp only [b167InSenv, nttDup, nttAdd, nttSub, nttMul, nttSqdmulh, nttSshr1, nttM1, nttMpre, nttSqz, nttShz, nttSqq, nttShq, nttMont]
    simp only [FromSeedNttPure.dup_movi_ff33, FromSeedNttPure.mont_16, FromSeedNttPure.add_montMul_comm, FromSeedNttPure.s5_f00, FromSeedNttPure.s5_f01, hS5]
  · change
      [(496, nttSub (s3 29) (nttSub (nttSshr1 (nttSqz (s3 31) 0x05bc#16)) (nttSshr1 (nttSqdmulh (nttMpre (s3 31) 0x79bc#16) (nttDup 0x0d01#16))))), (480, nttSub (s3 28) (nttSub (nttSshr1 (nttSqz (s3 30) 0x05bc#16)) (nttSshr1 (nttSqq (s3 30) 0x79bc#16)))),
       (464, nttAdd (nttSub (nttSshr1 (nttSqz (s3 31) 0x05bc#16)) (nttSshr1 (nttSqdmulh (nttMpre (s3 31) 0x79bc#16) (nttDup 0x0d01#16)))) (s3 29)), (448, nttAdd (nttSub (nttSshr1 (nttSqz (s3 30) 0x05bc#16)) (nttSshr1 (nttSqq (s3 30) 0x79bc#16))) (s3 28)),
       (432, nttSub (nttAdd (nttMont (s2 29) 0x00ca#16) (s2 25)) (nttSub (nttShz (s3 27) 0xfa3e#16) (nttSshr1 (nttSqq (s3 27) 0xd43e#16)))), (416, nttSub (s3 24) (nttMont (s3 26) 0xfa3e#16)),
       (400, nttAdd (nttSub (nttShz (s3 27) 0xfa3e#16) (nttSshr1 (nttSqq (s3 27) 0xd43e#16))) (nttAdd (nttMont (s2 29) 0x00ca#16) (s2 25))), (384, s4 24),
       (368, s4 23), (352, s4 22),
       (336, s4 21), (320, s4 20),
       (304, s4 19), (288, s4 18),
       (256, s4 16), (240, s4 15),
       (224, s4 14), (272, s4 17),
       (208, s4 13), (192, s4 12),
       (176, s4 11), (160, s4 10),
       (144, s4 9), (128, s4 8),
       (112, s4 7), (96, s4 6),
       (80, s4 5), (64, s4 4),
       (48, s4 3), (32, s4 2),
       (16, s4 1), (0, s4 0)] =
      b166OutC1 s0 s1 s2 s3 s4 s5
    dsimp only [b166OutC1, nttDup, nttAdd, nttSub, nttMul, nttSqdmulh, nttSshr1, nttM1, nttMpre, nttSqz, nttShz, nttSqq, nttShq, nttMont]
    simp only [FromSeedNttPure.mont_14, FromSeedNttPure.mont_15, FromSeedNttPure.add_montMul_comm, FromSeedNttPure.s3_f25, FromSeedNttPure.s4_f25, FromSeedNttPure.s4_f26, FromSeedNttPure.s4_f27, FromSeedNttPure.s4_f28, FromSeedNttPure.s4_f29, FromSeedNttPure.s4_f30, FromSeedNttPure.s4_f31, hS3, hS4]

set_option maxRecDepth 8192 in
private theorem b167_step_ok (base sHatC zetaBase shaC cVal : BitVec 64)
    (preCh sHatCh : Nat → BitVec 128) (s0 s1 s2 s3 s4 s5 : Fin 32 → BitVec 128)
    (hS5 : ∀ i, FromSeedPolyBase.vecStage8h 1 16 s4 i = s5 i) :
    ∃ e167 c1_167,
      stepMlKemOpsFast (fun _ => none) noiseSAllocaMap b167Ops
        (b167InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5).reverse
        (ntt2Bufs base sHatC preCh sHatCh (b162OutC0 s0 s1 s2 s3 s4 s5) (b166OutC1 s0 s1 s2 s3 s4 s5)) =
        some (e167, ntt2Bufs base sHatC preCh sHatCh (b162OutC0 s0 s1 s2 s3 s4 s5) c1_167) ∧
      ([151, 150, 149, 148, 147, 146, 145, 144, 143, 142, 70, 140, 139, 138, 137, 136, 8, 16, 134, 51, 7, 3, 41, 21, 92, 128, 36, 18, 9, 19, 11, 0, 6, 10, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106].map (symEnvGet e167)) = b168InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5 ∧
      c1_167 = b167OutC1 s0 s1 s2 s3 s4 s5 := by
  refine ⟨_, _, rfl, ?_, ?_⟩
  · change
      [.val (.int .w64 20159#64), .ptr 1 0,
       .val (.int .w64 (cVal + 1#64)), .val (.int .w64 (sHatC + 16#64)),
       .val (.int .w64 (base + 17424#64)), .val (.int .w64 64855#64),
       .val (.int .w64 1017#64), .val (.int .w64 732#64),
       .val (.int .w64 55004#64), .val (.int .w64 (base + 30032#64)),
       .val (.v128 (s4 10)), .val (.int .w64 37463#64),
       .val (.int .w64 zetaBase), .val (.int .w64 24313#64),
       .val (.int .w64 sHatC), .val (.int .w64 608#64),
       .val (.v128 (nttDup 0x5ef9#16)), .val (.v128 (nttSshr1 (nttSqdmulh (s4 13) (nttDup 0xf9be#16)))),
       .val (.v128 (nttDup 0x0d01#16)), .val (.v128 (s4 12)),
       .val (.v128 (nttDup 0xf9fa#16)), .val (.v128 (s4 18)),
       .val (.v128 (s4 14)), .val (.v128 (nttDup 0x03f9#16)),
       .val (.v128 (nttDup 0xf9dd#16)), .val (.v128 (nttDup 0xff33#16)),
       .val (.int .w64 (0#64 ||| (sHatC + 16#64))), .val (.v128 (nttSqdmulh (s4 15) (339612550405598552548798040340005060478#128))),
       .val (.v128 (nttSub (nttSshr1 (nttSqdmulh (s4 11) (nttDup 0x05b2#16))) (nttSshr1 (nttSqdmulh (nttMul (s4 11) (nttDup 0xfbb2#16)) (nttDup 0x0d01#16))))), .val (.v128 (nttSqdmulh (nttMul (s4 13) (nttDup 0x53be#16)) (nttDup 0x0d01#16))),
       .val (.v128 (nttSqdmulh (nttMul (s4 17) (nttDup 0x9257#16)) (nttDup 0x0d01#16))), .val (.v128 (s4 19)),
       .val (.v128 (nttSqdmulh (s4 17) (nttDup 0xfd57#16))), .val (.v128 (nttSqdmulh (nttMul (s4 15) (nttDup 0x997e#16)) (nttDup 0x0d01#16))),
       .val (.int .w64 63994#64), .val (.int .w64 18426#64),
       .val (.int .w64 411#64), .val (.int .w64 8859#64),
       .val (.int .w64 26675#64), .val (.int .w64 63965#64),
       .val (.int .w64 62209#64), .val (.int .w64 49373#64),
       .val (.int .w64 (zetaBase + 128#64)), .val (.int .w64 0#64),
       .val (.int .w64 shaC), .val (.int .w64 21438#64),
       .val (.int .w64 39294#64), .val (.int .w64 8800#64)] =
      b168InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5
    dsimp only [b168InSenv, nttDup, nttAdd, nttSub, nttMul, nttSqdmulh, nttSshr1, nttM1, nttMpre, nttSqz, nttShz, nttSqq, nttShq, nttMont]
    simp only [FromSeedNttPure.dup_movi_ff7e, FromSeedNttPure.mont_21]
  · change
      [(144, nttSub (s4 8) (nttSub (nttSshr1 (nttSqdmulh (s4 9) (nttDup 0xfcc3#16))) (nttSshr1 (nttSqdmulh (nttMul (s4 9) (nttDup 0x15c3#16)) (nttDup 0x0d01#16))))), (128, nttAdd (nttSub (nttSshr1 (nttSqdmulh (s4 9) (nttDup 0xfcc3#16))) (nttSshr1 (nttSqdmulh (nttMul (s4 9) (nttDup 0x15c3#16)) (nttDup 0x0d01#16)))) (s4 8)),
       (112, nttSub (s4 6) (nttSub (nttSshr1 (nttSqdmulh (s4 7) (nttDup 0x017f#16))) (nttSshr1 (nttSqdmulh (nttMpre (s4 7) 0x8e7f#16) (nttDup 0x0d01#16))))), (96, nttAdd (nttSub (nttSshr1 (nttSqdmulh (s4 7) (nttDup 0x017f#16))) (nttSshr1 (nttSqdmulh (nttMpre (s4 7) 0x8e7f#16) (nttDup 0x0d01#16)))) (s4 6)),
       (80, nttSub (s4 4) (nttSub (nttShz (s4 5) 0x0108#16) (nttShq (s4 5) 0x9908#16))), (64, nttAdd (nttSub (nttShz (s4 5) 0x0108#16) (nttShq (s4 5) 0x9908#16)) (s4 4)),
       (48, nttSub (s4 2) (nttSub (nttShz (s4 3) 0xfad3#16) (nttShq (s4 3) 0x43d3#16))), (32, nttAdd (nttSub (nttShz (s4 3) 0xfad3#16) (nttShq (s4 3) 0x43d3#16)) (s4 2)),
       (16, s5 1), (0, s5 0),
       (496, s4 31), (480, s4 30),
       (464, s4 29), (448, s4 28),
       (432, s4 27), (416, s4 26),
       (400, s4 25), (384, s4 24),
       (368, s4 23), (352, s4 22),
       (336, s4 21), (320, s4 20),
       (304, s4 19), (288, s4 18),
       (256, s4 16), (240, s4 15),
       (224, s4 14), (272, s4 17),
       (208, s4 13), (192, s4 12),
       (176, s4 11), (160, s4 10)] =
      b167OutC1 s0 s1 s2 s3 s4 s5
    dsimp only [b167OutC1, nttDup, nttAdd, nttSub, nttMul, nttSqdmulh, nttSshr1, nttM1, nttMpre, nttSqz, nttShz, nttSqq, nttShq, nttMont]
    simp only [FromSeedNttPure.mont_17, FromSeedNttPure.mont_18, FromSeedNttPure.mont_19, FromSeedNttPure.mont_20, FromSeedNttPure.add_montMul_comm, FromSeedNttPure.s5_f02, FromSeedNttPure.s5_f03, FromSeedNttPure.s5_f04, FromSeedNttPure.s5_f05, FromSeedNttPure.s5_f06, FromSeedNttPure.s5_f07, FromSeedNttPure.s5_f08, FromSeedNttPure.s5_f09, hS5]

set_option maxRecDepth 8192 in
private theorem b168_step_ok (base sHatC zetaBase shaC cVal : BitVec 64)
    (preCh sHatCh : Nat → BitVec 128) (s0 s1 s2 s3 s4 s5 : Fin 32 → BitVec 128)
    (hS5 : ∀ i, FromSeedPolyBase.vecStage8h 1 16 s4 i = s5 i) :
    ∃ e168 c1_168,
      stepMlKemOpsFast (fun _ => none) noiseSAllocaMap b168Ops
        (b168InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5).reverse
        (ntt2Bufs base sHatC preCh sHatCh (b162OutC0 s0 s1 s2 s3 s4 s5) (b167OutC1 s0 s1 s2 s3 s4 s5)) =
        some (e168, ntt2Bufs base sHatC preCh sHatCh (b162OutC0 s0 s1 s2 s3 s4 s5) c1_168) ∧
      ([158, 157, 156, 155, 154, 153, 152, 151, 150, 149, 85, 147, 146, 145, 144, 143, 17, 9, 140, 22, 21, 13, 4, 11, 75, 1, 134, 132, 12, 48, 0, 7, 10, 8, 37, 20, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111].map (symEnvGet e168)) = b169InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5 ∧
      c1_168 = b168OutC1 s0 s1 s2 s3 s4 s5 := by
  refine ⟨_, _, rfl, ?_, ?_⟩
  · change
      [.val (.int .w64 20159#64), .ptr 1 0,
       .val (.int .w64 (cVal + 1#64)), .val (.int .w64 (sHatC + 16#64)),
       .val (.int .w64 (base + 17424#64)), .val (.int .w64 64855#64),
       .val (.int .w64 1017#64), .val (.int .w64 732#64),
       .val (.int .w64 55004#64), .val (.int .w64 (base + 30032#64)),
       .val (.v128 (s4 20)), .val (.int .w64 37463#64),
       .val (.int .w64 zetaBase), .val (.int .w64 24313#64),
       .val (.int .w64 sHatC), .val (.int .w64 608#64),
       .val (.v128 (s4 26)), .val (.v128 (nttMul (s4 27) (nttDup 0x229b#16))),
       .val (.v128 (nttDup 0x0d01#16)), .val (.v128 (nttSqdmulh (s4 25) (nttDup 0xf9fa#16))),
       .val (.v128 (nttDup 0xc0dd#16)), .val (.v128 (nttMul (s4 29) (nttDup 0x6833#16))),
       .val (.v128 (s4 30)), .val (.v128 (nttSqdmulh (s4 29) (nttDup 0xff33#16))),
       .val (.v128 (s4 28)), .val (.v128 (s4 31)),
       .val (.v128 (nttDup 0xf9dd#16)), .val (.int .w64 (0#64 ||| (sHatC + 16#64))),
       .val (.v128 (nttSshr1 (nttSqdmulh (s4 23) (nttDup 0x0260#16)))), .val (.v128 (s4 22)),
       .val (.v128 (nttAdd (nttSub (nttSshr1 (nttSqdmulh (s4 21) (nttDup 0x02dc#16))) (nttSshr1 (nttSqdmulh (nttMul (s4 21) (nttDup 0xd6dc#16)) (nttDup 0x0d01#16)))) (s4 20))), .val (.v128 (nttSshr1 (nttSqdmulh (nttMul (s4 23) (nttDup 0x2260#16)) (nttDup 0x0d01#16)))),
       .val (.v128 (nttSqdmulh (nttMul (s4 25) (nttDup 0x47fa#16)) (nttDup 0x0d01#16))), .val (.v128 (nttSqdmulh (s4 27) (nttDup 0x019b#16))),
       .val (.v128 (s4 24)), .val (.v128 (nttSub (nttSshr1 (nttSqdmulh (s4 21) (nttDup 0x02dc#16))) (nttSshr1 (nttSqdmulh (nttMul (s4 21) (nttDup 0xd6dc#16)) (nttDup 0x0d01#16))))),
       .val (.int .w64 63994#64), .val (.int .w64 18426#64),
       .val (.int .w64 411#64), .val (.int .w64 8859#64),
       .val (.int .w64 26675#64), .val (.int .w64 63965#64),
       .val (.int .w64 62209#64), .val (.int .w64 49373#64),
       .val (.int .w64 (zetaBase + 128#64)), .val (.int .w64 0#64),
       .val (.int .w64 shaC), .val (.int .w64 21438#64),
       .val (.int .w64 39294#64), .val (.int .w64 8800#64)] =
      b169InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5
    dsimp only [b169InSenv, nttDup, nttAdd, nttSub, nttMul, nttSqdmulh, nttSshr1, nttM1, nttMpre, nttSqz, nttShz, nttSqq, nttShq, nttMont]
    simp only [FromSeedNttPure.mont_26, FromSeedNttPure.add_montMul_comm, FromSeedNttPure.s5_f20, hS5]
  · change
      [(304, nttSub (s4 18) (nttSub (nttSshr1 (nttSqdmulh (s4 19) (nttDup 0x03f9#16))) (nttSshr1 (nttSqdmulh (nttMul (s4 19) (nttDup 0x5ef9#16)) (nttDup 0x0d01#16))))), (288, nttAdd (nttSub (nttSshr1 (nttSqdmulh (s4 19) (nttDup 0x03f9#16))) (nttSshr1 (nttSqdmulh (nttMul (s4 19) (nttDup 0x5ef9#16)) (nttDup 0x0d01#16)))) (s4 18)),
       (272, nttSub (s4 16) (nttSub (nttSshr1 (nttSqz (s4 17) 0xfd57#16)) (nttSshr1 (nttSqq (s4 17) 0x9257#16)))), (256, nttAdd (nttSub (nttSshr1 (nttSqz (s4 17) 0xfd57#16)) (nttSshr1 (nttSqq (s4 17) 0x9257#16))) (s4 16)),
       (240, nttSub (s4 14) (nttSub (nttSshr1 (nttSqz (s4 15) 0xff7e#16)) (nttSshr1 (nttSqq (s4 15) 0x997e#16)))), (224, nttAdd (nttSub (nttSshr1 (nttSqz (s4 15) 0xff7e#16)) (nttSshr1 (nttSqq (s4 15) 0x997e#16))) (s4 14)),
       (208, nttSub (s4 12) (nttSub (nttShz (s4 13) 0xf9be#16) (nttSshr1 (nttSqq (s4 13) 0x53be#16)))), (192, nttAdd (nttSub (nttShz (s4 13) 0xf9be#16) (nttSshr1 (nttSqq (s4 13) 0x53be#16))) (s4 12)),
       (176, nttSub (s4 10) (nttMont (s4 11) 0x05b2#16)), (160, nttAdd (nttMont (s4 11) 0x05b2#16) (s4 10)),
       (144, s5 9), (128, s5 8),
       (112, s5 7), (96, s5 6),
       (80, s5 5), (64, s5 4),
       (48, s5 3), (32, s5 2),
       (16, s5 1), (0, s5 0),
       (496, s4 31), (480, s4 30),
       (464, s4 29), (448, s4 28),
       (432, s4 27), (416, s4 26),
       (400, s4 25), (384, s4 24),
       (368, s4 23), (352, s4 22),
       (336, s4 21), (320, s4 20)] =
      b168OutC1 s0 s1 s2 s3 s4 s5
    dsimp only [b168OutC1, nttDup, nttAdd, nttSub, nttMul, nttSqdmulh, nttSshr1, nttM1, nttMpre, nttSqz, nttShz, nttSqq, nttShq, nttMont]
    simp only [FromSeedNttPure.mont_22, FromSeedNttPure.mont_23, FromSeedNttPure.mont_24, FromSeedNttPure.mont_25, FromSeedNttPure.add_montMul_comm, FromSeedNttPure.s5_f10, FromSeedNttPure.s5_f11, FromSeedNttPure.s5_f12, FromSeedNttPure.s5_f13, FromSeedNttPure.s5_f14, FromSeedNttPure.s5_f15, FromSeedNttPure.s5_f16, FromSeedNttPure.s5_f17, FromSeedNttPure.s5_f18, FromSeedNttPure.s5_f19, hS5]

set_option maxRecDepth 8192 in
private theorem b169_step_ok (base sHatC zetaBase shaC cVal : BitVec 64)
    (preCh sHatCh : Nat → BitVec 128) (s0 s1 s2 s3 s4 s5 : Fin 32 → BitVec 128)
    (hPre95 : preCh 95 = 0x03020302030203020100010001000100#128)
    (hS5 : ∀ i, FromSeedPolyBase.vecStage8h 1 16 s4 i = s5 i) :
    ∃ e169 c1_169,
      stepMlKemOpsFast (fun _ => none) noiseSAllocaMap b169Ops
        (b169InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5).reverse
        (ntt2Bufs base sHatC preCh sHatCh (b162OutC0 s0 s1 s2 s3 s4 s5) (b168OutC1 s0 s1 s2 s3 s4 s5)) =
        some (e169, ntt2Bufs base sHatC preCh sHatCh (b162OutC0 s0 s1 s2 s3 s4 s5) c1_169) ∧
      ([104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 93, 92, 91, 90, 89, 86, 77, 15, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55].map (symEnvGet e169)) = b170NttOutSenv base sHatC zetaBase shaC cVal ∧
      c1_169 = b169OutC1 s0 s1 s2 s3 s4 s5 := by
  refine ⟨_, _, rfl, ?_, ?_⟩
  · change
      [.val (.int .w64 20159#64), .ptr 1 0,
       .val (.int .w64 (cVal + 1#64)), .val (.int .w64 (sHatC + 16#64)),
       .val (.int .w64 (base + 17424#64)), .val (.int .w64 64855#64),
       .val (.int .w64 1017#64), .val (.int .w64 732#64),
       .val (.int .w64 55004#64), .val (.int .w64 (base + 30032#64)),
       .val (.int .w64 37463#64), .val (.int .w64 zetaBase),
       .val (.int .w64 24313#64), .val (.int .w64 sHatC),
       .val (.int .w64 608#64), .val (.v128 (nttDup 0x0d01#16)),
       .val (.int .w64 (0#64 ||| (sHatC + 16#64))), .val (.v128 (preCh 95)),
       .val (.int .w64 63994#64), .val (.int .w64 18426#64),
       .val (.int .w64 411#64), .val (.int .w64 8859#64),
       .val (.int .w64 26675#64), .val (.int .w64 63965#64),
       .val (.int .w64 62209#64), .val (.int .w64 49373#64),
       .val (.int .w64 (zetaBase + 128#64)), .val (.int .w64 0#64),
       .val (.int .w64 shaC), .val (.int .w64 21438#64),
       .val (.int .w64 39294#64), .val (.int .w64 8800#64)] =
      b170NttOutSenv base sHatC zetaBase shaC cVal
    dsimp only [b170NttOutSenv, nttDup, nttAdd, nttSub, nttMul, nttSqdmulh, nttSshr1, nttM1, nttMpre, nttSqz, nttShz, nttSqq, nttShq, nttMont]
    simp only [hPre95]
  · change
      [(496, nttSub (s4 30) (nttSub (nttSshr1 (nttSqdmulh (s4 31) (nttDup 0xf9dd#16))) (nttSshr1 (nttSqdmulh (nttMul (s4 31) (nttDup 0xc0dd#16)) (nttDup 0x0d01#16))))), (480, nttAdd (nttSub (nttSshr1 (nttSqdmulh (s4 31) (nttDup 0xf9dd#16))) (nttSshr1 (nttSqdmulh (nttMul (s4 31) (nttDup 0xc0dd#16)) (nttDup 0x0d01#16)))) (s4 30)),
       (464, nttSub (s4 28) (nttSub (nttSshr1 (nttSqz (s4 29) 0xff33#16)) (nttSshr1 (nttSqdmulh (nttMpre (s4 29) 0x6833#16) (nttDup 0x0d01#16))))), (448, nttAdd (nttSub (nttSshr1 (nttSqz (s4 29) 0xff33#16)) (nttSshr1 (nttSqdmulh (nttMpre (s4 29) 0x6833#16) (nttDup 0x0d01#16)))) (s4 28)),
       (432, nttSub (s4 26) (nttSub (nttSshr1 (nttSqz (s4 27) 0x019b#16)) (nttSshr1 (nttSqdmulh (nttMpre (s4 27) 0x229b#16) (nttDup 0x0d01#16))))), (416, nttAdd (nttSub (nttSshr1 (nttSqz (s4 27) 0x019b#16)) (nttSshr1 (nttSqdmulh (nttMpre (s4 27) 0x229b#16) (nttDup 0x0d01#16)))) (s4 26)),
       (400, nttSub (s4 24) (nttSub (nttSshr1 (nttSqz (s4 25) 0xf9fa#16)) (nttSshr1 (nttSqq (s4 25) 0x47fa#16)))), (384, nttAdd (nttSub (nttSshr1 (nttSqz (s4 25) 0xf9fa#16)) (nttSshr1 (nttSqq (s4 25) 0x47fa#16))) (s4 24)),
       (368, nttSub (s4 22) (nttSub (nttShz (s4 23) 0x0260#16) (nttShq (s4 23) 0x2260#16))), (352, nttAdd (nttSub (nttShz (s4 23) 0x0260#16) (nttShq (s4 23) 0x2260#16)) (s4 22)),
       (336, nttSub (s4 20) (nttMont (s4 21) 0x02dc#16)), (320, s5 20),
       (304, s5 19), (288, s5 18),
       (272, s5 17), (256, s5 16),
       (240, s5 15), (224, s5 14),
       (208, s5 13), (192, s5 12),
       (176, s5 11), (160, s5 10),
       (144, s5 9), (128, s5 8),
       (112, s5 7), (96, s5 6),
       (80, s5 5), (64, s5 4),
       (48, s5 3), (32, s5 2),
       (16, s5 1), (0, s5 0)] =
      b169OutC1 s0 s1 s2 s3 s4 s5
    dsimp only [b169OutC1, nttDup, nttAdd, nttSub, nttMul, nttSqdmulh, nttSshr1, nttM1, nttMpre, nttSqz, nttShz, nttSqq, nttShq, nttMont]
    simp only [FromSeedNttPure.mont_27, FromSeedNttPure.mont_28, FromSeedNttPure.mont_29, FromSeedNttPure.mont_30, FromSeedNttPure.mont_31, FromSeedNttPure.add_montMul_comm, FromSeedNttPure.s5_f21, FromSeedNttPure.s5_f22, FromSeedNttPure.s5_f23, FromSeedNttPure.s5_f24, FromSeedNttPure.s5_f25, FromSeedNttPure.s5_f26, FromSeedNttPure.s5_f27, FromSeedNttPure.s5_f28, FromSeedNttPure.s5_f29, FromSeedNttPure.s5_f30, FromSeedNttPure.s5_f31, hS5]

private theorem lookupNat_mem {α : Type} {l : List (Nat × α)} {k : Nat} {v : α}
    (h : lookupNat l k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp [lookupNat] at h
  | cons p tl ih =>
      simp only [lookupNat] at h
      split at h
      · rename_i hEq
        cases h
        have hk : p.1 = k := Nat.eq_of_beq_eq_true hEq
        cases p; simp only at hk; subst hk; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

private theorem ntt_b157_b158_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base sHatC zetaBase shaC cVal : BitVec 64}
    (hAb0 : ab 0 = base)
    {s0 : Fin 32 → BitVec 128}
    {bs : List (BitVec 8)} (hL : bs.length = 17936)
    (hS0 : ∀ k : Fin 32, (bs.drop (17424 + 16 * k.1)).take 16 = leBytes128 (s0 k))
    (hCont : ∀ bs', bs'.length = 17936 →
      (∀ idx, idx < 1664 ∨ (1904 ≤ idx ∧ idx < 17936) → bs'[idx]? = bs[idx]?) →
      (∀ p ∈ b158OutC0 s0 (FromSeedPolyBase.vecBinomLayer7 s0)
          (FromSeedPolyBase.vecStage8h 8 2 (FromSeedPolyBase.vecBinomLayer7 s0))
          (FromSeedPolyBase.vecStage8h 4 4 (FromSeedPolyBase.vecStage8h 8 2 (FromSeedPolyBase.vecBinomLayer7 s0)))
          (FromSeedPolyBase.vecStage8h 2 8 (FromSeedPolyBase.vecStage8h 4 4 (FromSeedPolyBase.vecStage8h 8 2 (FromSeedPolyBase.vecBinomLayer7 s0))))
          (FromSeedPolyBase.vecBinomAfter8 s0),
        (bs'.drop p.1).take 16 = leBytes128 p.2) →
      BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 159
        ((b159InSenv base sHatC zetaBase shaC cVal
          s0 (FromSeedPolyBase.vecBinomLayer7 s0)
          (FromSeedPolyBase.vecStage8h 8 2 (FromSeedPolyBase.vecBinomLayer7 s0))
          (FromSeedPolyBase.vecStage8h 4 4 (FromSeedPolyBase.vecStage8h 8 2 (FromSeedPolyBase.vecBinomLayer7 s0)))
          (FromSeedPolyBase.vecStage8h 2 8 (FromSeedPolyBase.vecStage8h 4 4 (FromSeedPolyBase.vecStage8h 8 2 (FromSeedPolyBase.vecBinomLayer7 s0))))
          (FromSeedPolyBase.vecBinomAfter8 s0)).map (SymVal.eval (ntt2Bases base sHatC)))
        rs [.init base .full bs'] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 157
      (b157ArgsVals base sHatC zetaBase shaC cVal) rs [.init base .full bs] arm64BufRawSem := by
  let bases := ntt1Bases base
  let ch0 : Nat → BitVec 128 := fun k => AsmCore.word128OfBytesLE bs (16 * k)
  have hS0Eq : (fun k : Fin 32 => ch0 (1089 + k.1)) = s0 := by
    funext k
    dsimp only [ch0]
    have hSl := hS0 k
    have hEq := leBytes128_eq_drop_take_word128 (bs := bs) (off := 16 * (1089 + k.1)) (by omega)
    rw [show 16 * (1089 + k.1) = 17424 + 16 * k.1 by omega] at hEq
    have hDec := congrArg (fun l => AsmCore.word128OfBytesLE l 0) (hEq.trans hSl)
    simpa [word128OfBytesLE_leBytes128, show 16 * (1089 + k.1) = 17424 + 16 * k.1 by omega] using hDec
  let s1 := FromSeedPolyBase.vecBinomLayer7 s0
  let s2 := FromSeedPolyBase.vecStage8h 8 2 s1
  let s3 := FromSeedPolyBase.vecStage8h 4 4 s2
  let s4 := FromSeedPolyBase.vecStage8h 2 8 s3
  let s5 := FromSeedPolyBase.vecBinomAfter8 s0
  have hAlloca0 : ∀ slot sv, noiseSAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv hS; cases slot with
    | zero => simp [noiseSAllocaMap] at hS; subst hS; simp [SymVal.eval, bases, ntt1Bases, hAb0]
    | succ _ => simp [noiseSAllocaMap] at hS
  have hBases1 : ∀ c0 i sb, (ntt1Bufs base ch0 c0)[i]? = some sb → sb.base = bases i := by
    intro c0 i sb h; cases i with
    | zero => simp [ntt1Bufs] at h; subst h; rfl
    | succ _ => simp [ntt1Bufs] at h
  have hMatch0 : SymBufsMatch (ntt1Bufs base ch0 []) [.init base .full bs] := by
    refine MlKemV5BufSim.symBufsMatch_cons ?_ MlKemV5BufSim.symBufsMatch_nil
    refine ⟨bs, rfl, hL, (by show 17936 ≤ 2 ^ 64; decide), (fun _ h => by cases h),
      (fun _ _ h => by simp [lookupNat] at h), (fun _ _ h => by simp [lookupNat] at h), ?_⟩
    intro f k hf _ hBnd
    cases hf; dsimp only at hBnd; rw [val_encodeLE_w128]; exact (leBytes128_eq_drop_take_word128 (by omega)).symm
  have hArgs157 : b157ArgsVals base sHatC zetaBase shaC cVal =
      (b157InSenv base sHatC zetaBase shaC cVal (fun k => ch0 (1089 + k.1)) s1 s2 s3 s4 s5).map (SymVal.eval bases) := by
    simp [b157ArgsVals, b157InSenv, SymVal.eval, bases, ntt1Bases]
  rw [hArgs157]
  have hBlk157 : mlkemV5GenKp_l1.blocks[157]? = some (mlkemV5GenKp_l1.blocks[157]?.getD default) := rfl
  have hBlk158 : mlkemV5GenKp_l1.blocks[158]? = some (mlkemV5GenKp_l1.blocks[158]?.getD default) := rfl
  have hT157 : (mlkemV5GenKp_l1.blocks[157]?.getD default).term = Term.br 158 [121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 6, 8, 53, 13, 12, 23, 1, 10, 18, 57, 3, 49, 44, 55, 47, 43, 77, 7, 4, 11, 20, 87, 106, 105, 104, 103, 102, 101, 100, 99, 98, 70, 97, 96, 95, 94] := rfl
  have hT158 : (mlkemV5GenKp_l1.blocks[158]?.getD default).term = Term.br 159 [123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 2, 113, 112, 111, 110, 109, 5, 0, 45, 11, 18, 104, 103, 6, 66, 101, 51, 65, 4, 42, 96, 59, 94, 3, 93, 33, 21, 70, 12, 10, 1, 8, 9, 7, 17, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73] := rfl
  have hS1 : ∀ i, FromSeedPolyBase.vecBinomLayer7 (fun k : Fin 32 => ch0 (1089 + k.1)) i = s1 i := by
    intro i; rw [hS0Eq]
  have hS2 : ∀ i, FromSeedPolyBase.vecStage8h 8 2 s1 i = s2 i := fun _ => rfl
  obtain ⟨e157, c0_157, hStep157, hOut157, hc157⟩ :=
    b157_step_ok base sHatC zetaBase shaC cVal ch0 s1 s2 s3 s4 s5 hS1
  refine bufReaches_br_of_stepMlKemOpsFast (bases := bases) hBlk157 hT157
    (hBases1 _) (fun _ _ h => by cases h) hAlloca0 hStep157 hMatch0 ?_
  intro m157 hMatch157
  rw [hOut157]; rw [hc157] at hMatch157
  obtain ⟨e158, c0_158, hStep158, hOut158, hc158⟩ :=
    b158_step_ok base sHatC zetaBase shaC cVal ch0 s1 s2 s3 s4 s5 hS1 hS2
  refine bufReaches_br_of_stepMlKemOpsFast (bases := bases) hBlk158 hT158
    (hBases1 _) (fun _ _ h => by cases h) hAlloca0 hStep158 hMatch157 ?_
  intro m158 hMatch158
  rw [hOut158]; rw [hc158] at hMatch158
  obtain ⟨c0, r1, rfl, hM0, hNil⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hMatch158
  have hR1 : r1 = [] := MlKemV5BufSim.symBufsMatch_nil_elim hNil
  subst hR1
  obtain ⟨bs', rfl, hL', _, _, hC16', _, hCh'⟩ := hM0
  dsimp only [ntt1Bufs] at hL' hC16' hCh'
  rw [hS0Eq] at hC16' hCh' ⊢
  have hArgs159 : (b159InSenvA base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5).map (SymVal.eval bases) =
      (b159InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5).map (SymVal.eval (ntt2Bases base sHatC)) := by
    simp [b159InSenvA, b159InSenv, SymVal.eval, bases, ntt1Bases]
  rw [hArgs159]
  have hScrInRange : ∀ p ∈ b158OutC0 s0 s1 s2 s3 s4 s5, 1664 ≤ p.1 ∧ p.1 < 1904 := by
    intro p hp
    simp only [b158OutC0, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)
  have hPres : ∀ idx, idx < 1664 ∨ (1904 ≤ idx ∧ idx < 17936) → bs'[idx]? = bs[idx]? := by
    intro idx hIdx
    have hMiss : lookupNat (b158OutC0 s0 s1 s2 s3 s4 s5) (16 * (idx / 16)) = none := by
      have hAll : ∀ l : List (Nat × BitVec 128), (∀ p ∈ l, 1664 ≤ p.1 ∧ p.1 < 1904) →
          lookupNat l (16 * (idx / 16)) = none := by
        intro l hl; induction l with
        | nil => rfl
        | cons p tl ih =>
            have hp := hl p List.mem_cons_self
            have hne : p.1.beq (16 * (idx / 16)) = false := by
              cases h : p.1.beq (16 * (idx / 16))
              · rfl
              · exfalso; have := Nat.eq_of_beq_eq_true h; omega
            simp only [lookupNat, hne, Bool.false_eq_true, ↓reduceIte]
            exact ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      exact hAll _ hScrInRange
    have hCh := hCh' ch0 (idx / 16) rfl hMiss (by omega)
    rw [val_encodeLE_w128] at hCh
    have hSl := hCh.trans (leBytes128_eq_drop_take_word128 (bs := bs) (by omega))
    have hEl := congrArg (fun l => l[idx % 16]?) hSl
    simp only [List.getElem?_take, show idx % 16 < 16 by omega, ↓reduceIte, List.getElem?_drop,
      show 16 * (idx / 16) + idx % 16 = idx by omega] at hEl
    exact hEl
  have hScrOut : ∀ p ∈ b158OutC0 s0 s1 s2 s3 s4 s5, (bs'.drop p.1).take 16 = leBytes128 p.2 := by
    intro p hp
    simp only [b158OutC0, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only; rw [← val_encodeLE_w128]; exact (hC16' _ _ rfl).2.2)
  exact hCont bs' hL' hPres hScrOut

private theorem ntt_b159_b169_ok {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base sHatC zetaBase shaC cVal : BitVec 64}
    (hAb0 : ab 0 = base) (hSHatC : sHatC = (base + 0x2110#64) + (cVal <<< 9))
    {s0 : Fin 32 → BitVec 128}
    {preBs sHatBs : List (BitVec 8)} (hPreL : preBs.length = 2256) (hSHatL : sHatBs.length = 512)
    (hPtr168 : (preBs.drop 168).take 8 = leBytes64 (base + 0x2110#64))
    (hCst1520 : (preBs.drop 1520).take 16 = leBytes128 0x03020302030203020100010001000100#128)
    (hScr158 : ∀ p ∈ b158OutC0 s0 (FromSeedPolyBase.vecBinomLayer7 s0)
        (FromSeedPolyBase.vecStage8h 8 2 (FromSeedPolyBase.vecBinomLayer7 s0))
        (FromSeedPolyBase.vecStage8h 4 4 (FromSeedPolyBase.vecStage8h 8 2 (FromSeedPolyBase.vecBinomLayer7 s0)))
        (FromSeedPolyBase.vecStage8h 2 8 (FromSeedPolyBase.vecStage8h 4 4 (FromSeedPolyBase.vecStage8h 8 2 (FromSeedPolyBase.vecBinomLayer7 s0))))
        (FromSeedPolyBase.vecBinomAfter8 s0),
      (preBs.drop p.1).take 16 = leBytes128 p.2)
    (hCont : ∀ preBs' sHatBs', preBs'.length = 2256 → sHatBs'.length = 512 →
      (∀ idx, idx < 1648 ∨ (1904 ≤ idx ∧ idx < 2256) → preBs'[idx]? = preBs[idx]?) →
      (∀ k : Fin 32, (sHatBs'.drop (16 * k.1)).take 16 = leBytes128 (FromSeedPolyBase.vecBinomAfter8 s0 k)) →
      BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 170
        (b170Args base sHatC zetaBase shaC (cVal + 1#64) 0) rs
        [.init base .full preBs', .init sHatC .full sHatBs'] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls Stop 159
      ((b159InSenv base sHatC zetaBase shaC cVal
        s0 (FromSeedPolyBase.vecBinomLayer7 s0)
        (FromSeedPolyBase.vecStage8h 8 2 (FromSeedPolyBase.vecBinomLayer7 s0))
        (FromSeedPolyBase.vecStage8h 4 4 (FromSeedPolyBase.vecStage8h 8 2 (FromSeedPolyBase.vecBinomLayer7 s0)))
        (FromSeedPolyBase.vecStage8h 2 8 (FromSeedPolyBase.vecStage8h 4 4 (FromSeedPolyBase.vecStage8h 8 2 (FromSeedPolyBase.vecBinomLayer7 s0))))
        (FromSeedPolyBase.vecBinomAfter8 s0)).map (SymVal.eval (ntt2Bases base sHatC)))
      rs [.init base .full preBs, .init sHatC .full sHatBs] arm64BufRawSem := by
  let bases := ntt2Bases base sHatC
  let preCh : Nat → BitVec 128 := fun k => AsmCore.word128OfBytesLE preBs (16 * k)
  let sHatCh : Nat → BitVec 128 := fun k => AsmCore.word128OfBytesLE sHatBs (16 * k)
  let s1 := FromSeedPolyBase.vecBinomLayer7 s0
  let s2 := FromSeedPolyBase.vecStage8h 8 2 s1
  let s3 := FromSeedPolyBase.vecStage8h 4 4 s2
  let s4 := FromSeedPolyBase.vecStage8h 2 8 s3
  let s5 := FromSeedPolyBase.vecBinomAfter8 s0
  have hPre95 : preCh 95 = 0x03020302030203020100010001000100#128 := by
    dsimp only [preCh]
    have hEq := leBytes128_eq_drop_take_word128 (bs := preBs) (off := 1520) (by omega)
    have hDec := congrArg (fun l => AsmCore.word128OfBytesLE l 0) (hEq.trans hCst1520)
    simpa [word128OfBytesLE_leBytes128] using hDec
  have hAlloca0 : ∀ slot sv, noiseSAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv hS; cases slot with
    | zero => simp [noiseSAllocaMap] at hS; subst hS; simp [SymVal.eval, bases, ntt2Bases, hAb0]
    | succ _ => simp [noiseSAllocaMap] at hS
  have hBases2 : ∀ c0 c1 i sb, (ntt2Bufs base sHatC preCh sHatCh c0 c1)[i]? = some sb → sb.base = bases i := by
    intro c0 c1 i sb h; match i with
    | 0 => simp [ntt2Bufs] at h; subst h; rfl
    | 1 => simp [ntt2Bufs] at h; subst h; rfl
    | _ + 2 => simp [ntt2Bufs] at h
  have hMatch0 : SymBufsMatch (ntt2Bufs base sHatC preCh sHatCh (b158OutC0 s0 s1 s2 s3 s4 s5) [])
      [.init base .full preBs, .init sHatC .full sHatBs] := by
    refine MlKemV5BufSim.symBufsMatch_cons ?_
      (MlKemV5BufSim.symBufsMatch_cons ?_ MlKemV5BufSim.symBufsMatch_nil)
    · refine ⟨preBs, rfl, hPreL, (by show 2256 ≤ 2 ^ 64; decide), (fun _ h => by cases h), ?_, ?_, ?_⟩
      · intro off v hLkp
        have hMem := lookupNat_mem hLkp
        have hBounds : off % 16 = 0 ∧ off + 16 ≤ 2256 := by
          simp only [b158OutC0, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with h | h | h | h | h | h | h | h | h | h <;>
            (have h1 := congrArg Prod.fst h; dsimp only at h1; omega)
        exact ⟨hBounds.1, hBounds.2, by rw [val_encodeLE_w128]; exact hScr158 (off, v) hMem⟩
      · intro off v hLkp
        have hMem := lookupNat_mem hLkp
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
        rcases hMem with ⟨rfl, rfl⟩
        exact ⟨by decide, (by show 168 + 8 ≤ 2256; decide), by rw [val_encodeLE_w64]; exact hPtr168⟩
      · intro f k hf _ hBnd
        cases hf; dsimp only at hBnd; rw [val_encodeLE_w128]; exact (leBytes128_eq_drop_take_word128 (by omega)).symm
    · refine ⟨sHatBs, rfl, hSHatL, (by show 512 ≤ 2 ^ 64; decide), (fun _ h => by cases h),
        (fun _ _ h => by simp [lookupNat] at h), (fun _ _ h => by simp [lookupNat] at h), ?_⟩
      intro f k hf _ hBnd
      cases hf; dsimp only at hBnd; rw [val_encodeLE_w128]; exact (leBytes128_eq_drop_take_word128 (by omega)).symm
  have hBlk159 : mlkemV5GenKp_l1.blocks[159]? = some (mlkemV5GenKp_l1.blocks[159]?.getD default) := rfl
  have hBlk160 : mlkemV5GenKp_l1.blocks[160]? = some (mlkemV5GenKp_l1.blocks[160]?.getD default) := rfl
  have hBlk161 : mlkemV5GenKp_l1.blocks[161]? = some (mlkemV5GenKp_l1.blocks[161]?.getD default) := rfl
  have hBlk162 : mlkemV5GenKp_l1.blocks[162]? = some (mlkemV5GenKp_l1.blocks[162]?.getD default) := rfl
  have hBlk163 : mlkemV5GenKp_l1.blocks[163]? = some (mlkemV5GenKp_l1.blocks[163]?.getD default) := rfl
  have hBlk164 : mlkemV5GenKp_l1.blocks[164]? = some (mlkemV5GenKp_l1.blocks[164]?.getD default) := rfl
  have hBlk165 : mlkemV5GenKp_l1.blocks[165]? = some (mlkemV5GenKp_l1.blocks[165]?.getD default) := rfl
  have hBlk166 : mlkemV5GenKp_l1.blocks[166]? = some (mlkemV5GenKp_l1.blocks[166]?.getD default) := rfl
  have hBlk167 : mlkemV5GenKp_l1.blocks[167]? = some (mlkemV5GenKp_l1.blocks[167]?.getD default) := rfl
  have hBlk168 : mlkemV5GenKp_l1.blocks[168]? = some (mlkemV5GenKp_l1.blocks[168]?.getD default) := rfl
  have hBlk169 : mlkemV5GenKp_l1.blocks[169]? = some (mlkemV5GenKp_l1.blocks[169]?.getD default) := rfl
  have hT159 : (mlkemV5GenKp_l1.blocks[159]?.getD default).term = Term.br 160 [127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 41, 116, 115, 114, 113, 112, 37, 0, 108, 107, 106, 104, 101, 10, 26, 15, 1, 3, 5, 25, 2, 56, 53, 92, 12, 6, 16, 24, 4, 22, 9, 8, 11, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69] := rfl
  have hT160 : (mlkemV5GenKp_l1.blocks[160]?.getD default).term = Term.br 161 [127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 1, 116, 115, 114, 113, 112, 69, 50, 3, 20, 34, 106, 56, 9, 105, 103, 2, 13, 0, 7, 98, 26, 96, 70, 95, 14, 11, 5, 4, 8, 6, 87, 86, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71] := rfl
  have hT161 : (mlkemV5GenKp_l1.blocks[161]?.getD default).term = Term.br 162 [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 2, 117, 116, 115, 114, 113, 18, 111, 41, 66, 108, 27, 106, 105, 104, 35, 14, 40, 15, 7, 31, 6, 65, 1, 8, 5, 25, 16, 0, 13, 12, 3, 11, 9, 10, 52, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72] := rfl
  have hT162 : (mlkemV5GenKp_l1.blocks[162]?.getD default).term = Term.br 163 [134, 38, 132, 131, 130, 129, 128, 127, 126, 125, 123, 122, 121, 120, 119, 0, 30, 34, 116, 115, 114, 113, 9, 111, 110, 109, 106, 105, 4, 3, 55, 71, 33, 98, 5, 18, 17, 2, 8, 27, 32, 7, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75] := rfl
  have hT163 : (mlkemV5GenKp_l1.blocks[163]?.getD default).term = Term.br 164 [134, 133, 132, 131, 130, 129, 128, 127, 126, 125, 20, 124, 123, 122, 121, 120, 17, 65, 117, 116, 4, 113, 112, 110, 78, 66, 29, 10, 6, 14, 104, 9, 103, 21, 7, 19, 23, 61, 11, 95, 94, 62, 63, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79] := rfl
  have hT164 : (mlkemV5GenKp_l1.blocks[164]?.getD default).term = Term.br 165 [136, 135, 134, 133, 132, 131, 130, 129, 128, 127, 7, 125, 124, 123, 122, 121, 20, 6, 116, 114, 113, 0, 111, 14, 2, 108, 107, 52, 3, 4, 8, 9, 1, 10, 19, 25, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80] := rfl
  have hT165 : (mlkemV5GenKp_l1.blocks[165]?.getD default).term = Term.br 166 [144, 143, 142, 141, 140, 139, 138, 137, 136, 135, 38, 133, 132, 131, 130, 129, 4, 20, 124, 14, 5, 30, 119, 26, 17, 23, 6, 8, 13, 63, 7, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94] := rfl
  have hT166 : (mlkemV5GenKp_l1.blocks[166]?.getD default).term = Term.br 167 [146, 145, 144, 143, 142, 141, 140, 139, 138, 137, 5, 135, 134, 133, 132, 131, 21, 128, 1, 24, 6, 11, 69, 80, 2, 0, 4, 7, 62, 12, 117, 8, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102] := rfl
  have hT167 : (mlkemV5GenKp_l1.blocks[167]?.getD default).term = Term.br 168 [151, 150, 149, 148, 147, 146, 145, 144, 143, 142, 70, 140, 139, 138, 137, 136, 8, 16, 134, 51, 7, 3, 41, 21, 92, 128, 36, 18, 9, 19, 11, 0, 6, 10, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106] := rfl
  have hT168 : (mlkemV5GenKp_l1.blocks[168]?.getD default).term = Term.br 169 [158, 157, 156, 155, 154, 153, 152, 151, 150, 149, 85, 147, 146, 145, 144, 143, 17, 9, 140, 22, 21, 13, 4, 11, 75, 1, 134, 132, 12, 48, 0, 7, 10, 8, 37, 20, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111] := rfl
  have hT169 : (mlkemV5GenKp_l1.blocks[169]?.getD default).term = Term.br 170 [104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 93, 92, 91, 90, 89, 86, 77, 15, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55] := rfl
  have hS2 : ∀ i, FromSeedPolyBase.vecStage8h 8 2 s1 i = s2 i := fun _ => rfl
  have hS3 : ∀ i, FromSeedPolyBase.vecStage8h 4 4 s2 i = s3 i := fun _ => rfl
  have hS4 : ∀ i, FromSeedPolyBase.vecStage8h 2 8 s3 i = s4 i := fun _ => rfl
  have hS5 : ∀ i, FromSeedPolyBase.vecStage8h 1 16 s4 i = s5 i := fun _ => rfl
  -- b159
  obtain ⟨e159, c0_159, hStep159, hOut159, hc159⟩ :=
    b159_step_ok base sHatC zetaBase shaC cVal preCh sHatCh s0 s1 s2 s3 s4 s5 hS2
  refine bufReaches_br_of_stepMlKemOpsFast (bases := bases) hBlk159 hT159
    (hBases2 _ _) (fun _ _ h => by cases h) hAlloca0 hStep159 hMatch0 ?_
  intro m159 hMatch159; rw [hOut159]; rw [hc159] at hMatch159
  -- b160
  obtain ⟨e160, c0_160, hStep160, hOut160, hc160⟩ :=
    b160_step_ok base sHatC zetaBase shaC cVal preCh sHatCh s0 s1 s2 s3 s4 s5 hS2
  refine bufReaches_br_of_stepMlKemOpsFast (bases := bases) hBlk160 hT160
    (hBases2 _ _) (fun _ _ h => by cases h) hAlloca0 hStep160 hMatch159 ?_
  intro m160 hMatch160; rw [hOut160]; rw [hc160] at hMatch160
  -- b161
  obtain ⟨e161, c0_161, hStep161, hOut161, hc161⟩ :=
    b161_step_ok base sHatC zetaBase shaC cVal preCh sHatCh s0 s1 s2 s3 s4 s5 hS2 hS3
  refine bufReaches_br_of_stepMlKemOpsFast (bases := bases) hBlk161 hT161
    (hBases2 _ _) (fun _ _ h => by cases h) hAlloca0 hStep161 hMatch160 ?_
  intro m161 hMatch161; rw [hOut161]; rw [hc161] at hMatch161
  -- b162 (split at op 39 to promote `(base + 0x2110#64) + (cVal <<< 9)` to `.ptr 1 0`)
  obtain ⟨e162aTail, c0Mid, e162b, c0_162, c1_162, hStep162a, hStep162b, hOut162, hc0_162, hc1_162⟩ :=
    b162_step_ok base sHatC zetaBase shaC cVal preCh sHatCh s0 s1 s2 s3 s4 s5 hS3
  have hStep162M : BufFuncMReaches m161
      (evalPromotedBlockStep (promoteFn mlkemV5GenKp_l1 Mem2RegPlan.empty) symAddr ab tls 162
        ((b162InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5).map (SymVal.eval bases)) rs)
      (fun out m' =>
        SymBufsMatch (ntt2Bufs base sHatC preCh sHatCh (b162OutC0 s0 s1 s2 s3 s4 s5) (b162OutC1 s0 s1 s2 s3 s4 s5)) m' ∧
        out = .jump 163 ((b163InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5).map (SymVal.eval bases)) rs)
      arm64BufRawSem := by
    rw [ProofLib.Core.V5.evalPromotedBlockStep_of_eq mlkemV5GenKp_l1 Mem2RegPlan.empty symAddr ab tls 162 hBlk162]
    change BufFuncMReaches _ (evalPromotedOps symAddr ab tls (b162Ops.map .orig ++ [])
      ((b162InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5).map (SymVal.eval bases)).reverse rs _) _ _
    have hSplit162 : b162Ops.map PromotedOp.orig ++ [] =
        (b162Ops.take 39).map .orig ++ ((b162Ops.drop 39).map .orig ++ []) := by
      rw [List.append_nil, List.append_nil, ← List.map_append, List.take_append_drop]
    rw [hSplit162, ← List.map_reverse]
    refine MlKemV5BufSim.bufFuncMReaches_of_stepMlKemOpsFast (bases := bases)
      (hBases2 _ _) (fun _ _ h => by cases h) hAlloca0 hStep162a hMatch161 ?_
    intro m162a hMatch162a
    have hPromote : (SymVal.val (.int .w64 ((base + 0x2110#64) + (cVal <<< 9))) :: e162aTail).map (SymVal.eval bases) =
        (SymVal.ptr 1 0 :: e162aTail).map (SymVal.eval bases) := by
      simp [SymVal.eval, bases, ntt2Bases, hSHatC]
    rw [hPromote]
    refine MlKemV5BufSim.bufFuncMReaches_of_stepMlKemOpsFast (bases := bases)
      (hBases2 _ _) (fun _ _ h => by cases h) hAlloca0 hStep162b hMatch162a ?_
    intro m162b hMatch162b
    dsimp only [evalPromotedOps]; rw [hT162]; dsimp only [evalPromotedTerm]
    rw [MlKemV5BufSim.envGetList_map_symVal, hOut162]
    rw [hc0_162, hc1_162] at hMatch162b
    exact .ret ⟨hMatch162b, rfl⟩
  refine BufReachesAux.stepMid 162 _ _ _ _ hStep162M
    (fun _ _ _ h => by cases h.2)
    (fun nb nvs nrs m162 ⟨hMatch162, hOut162'⟩ => ?_)
  cases hOut162'
  -- b163
  obtain ⟨e163, c1_163, hStep163, hOut163, hc163⟩ :=
    b163_step_ok base sHatC zetaBase shaC cVal preCh sHatCh s0 s1 s2 s3 s4 s5 hS3 hS4
  refine bufReaches_br_of_stepMlKemOpsFast (bases := bases) hBlk163 hT163
    (hBases2 _ _) (fun _ _ h => by cases h) hAlloca0 hStep163 hMatch162 ?_
  intro m163 hMatch163; rw [hOut163]; rw [hc163] at hMatch163
  -- b164
  obtain ⟨e164, c1_164, hStep164, hOut164, hc164⟩ :=
    b164_step_ok base sHatC zetaBase shaC cVal preCh sHatCh s0 s1 s2 s3 s4 s5 hS3 hS4
  refine bufReaches_br_of_stepMlKemOpsFast (bases := bases) hBlk164 hT164
    (hBases2 _ _) (fun _ _ h => by cases h) hAlloca0 hStep164 hMatch163 ?_
  intro m164 hMatch164; rw [hOut164]; rw [hc164] at hMatch164
  -- b165
  obtain ⟨e165, c1_165, hStep165, hOut165, hc165⟩ :=
    b165_step_ok base sHatC zetaBase shaC cVal preCh sHatCh s0 s1 s2 s3 s4 s5 hS3 hS4
  refine bufReaches_br_of_stepMlKemOpsFast (bases := bases) hBlk165 hT165
    (hBases2 _ _) (fun _ _ h => by cases h) hAlloca0 hStep165 hMatch164 ?_
  intro m165 hMatch165; rw [hOut165]; rw [hc165] at hMatch165
  -- b166
  obtain ⟨e166, c1_166, hStep166, hOut166, hc166⟩ :=
    b166_step_ok base sHatC zetaBase shaC cVal preCh sHatCh s0 s1 s2 s3 s4 s5 hS3 hS4 hS5
  refine bufReaches_br_of_stepMlKemOpsFast (bases := bases) hBlk166 hT166
    (hBases2 _ _) (fun _ _ h => by cases h) hAlloca0 hStep166 hMatch165 ?_
  intro m166 hMatch166; rw [hOut166]; rw [hc166] at hMatch166
  -- b167
  obtain ⟨e167, c1_167, hStep167, hOut167, hc167⟩ :=
    b167_step_ok base sHatC zetaBase shaC cVal preCh sHatCh s0 s1 s2 s3 s4 s5 hS5
  refine bufReaches_br_of_stepMlKemOpsFast (bases := bases) hBlk167 hT167
    (hBases2 _ _) (fun _ _ h => by cases h) hAlloca0 hStep167 hMatch166 ?_
  intro m167 hMatch167; rw [hOut167]; rw [hc167] at hMatch167
  -- b168
  obtain ⟨e168, c1_168, hStep168, hOut168, hc168⟩ :=
    b168_step_ok base sHatC zetaBase shaC cVal preCh sHatCh s0 s1 s2 s3 s4 s5 hS5
  refine bufReaches_br_of_stepMlKemOpsFast (bases := bases) hBlk168 hT168
    (hBases2 _ _) (fun _ _ h => by cases h) hAlloca0 hStep168 hMatch167 ?_
  intro m168 hMatch168; rw [hOut168]; rw [hc168] at hMatch168
  -- b169
  obtain ⟨e169, c1_169, hStep169, hOut169, hc169⟩ :=
    b169_step_ok base sHatC zetaBase shaC cVal preCh sHatCh s0 s1 s2 s3 s4 s5 hPre95 hS5
  refine bufReaches_br_of_stepMlKemOpsFast (bases := bases) hBlk169 hT169
    (hBases2 _ _) (fun _ _ h => by cases h) hAlloca0 hStep169 hMatch168 ?_
  intro m169 hMatch169; rw [hOut169]; rw [hc169] at hMatch169
  obtain ⟨c0, r1, rfl, hM0, hMr1⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hMatch169
  obtain ⟨c1, r2, rfl, hM1, hNil⟩ := MlKemV5BufSim.symBufsMatch_cons_elim hMr1
  have hR2 : r2 = [] := MlKemV5BufSim.symBufsMatch_nil_elim hNil
  subst hR2
  obtain ⟨preBs', rfl, hPreL', _, _, _, _, hPreCh'⟩ := hM0
  obtain ⟨sHatBs', rfl, hSHatL', _, _, hSHatC16', _, _⟩ := hM1
  dsimp only [ntt2Bufs] at hPreL' hPreCh' hSHatL' hSHatC16'
  have hScrInRange : ∀ p ∈ b162OutC0 s0 s1 s2 s3 s4 s5, 1648 ≤ p.1 ∧ p.1 < 1904 := by
    intro p hp
    simp only [b162OutC0, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)
  have hPrePres : ∀ idx, idx < 1648 ∨ (1904 ≤ idx ∧ idx < 2256) → preBs'[idx]? = preBs[idx]? := by
    intro idx hIdx
    have hMiss : lookupNat (b162OutC0 s0 s1 s2 s3 s4 s5) (16 * (idx / 16)) = none := by
      have hAll : ∀ l : List (Nat × BitVec 128), (∀ p ∈ l, 1648 ≤ p.1 ∧ p.1 < 1904) →
          lookupNat l (16 * (idx / 16)) = none := by
        intro l hl; induction l with
        | nil => rfl
        | cons p tl ih =>
            have hp := hl p List.mem_cons_self
            have hne : p.1.beq (16 * (idx / 16)) = false := by
              cases h : p.1.beq (16 * (idx / 16))
              · rfl
              · exfalso; have := Nat.eq_of_beq_eq_true h; omega
            simp only [lookupNat, hne, Bool.false_eq_true, ↓reduceIte]
            exact ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      exact hAll _ hScrInRange
    have hCh := hPreCh' preCh (idx / 16) rfl hMiss (by omega)
    rw [val_encodeLE_w128] at hCh
    have hSl := hCh.trans (leBytes128_eq_drop_take_word128 (bs := preBs) (by omega))
    have hEl := congrArg (fun l => l[idx % 16]?) hSl
    simp only [List.getElem?_take, show idx % 16 < 16 by omega, ↓reduceIte, List.getElem?_drop,
      show 16 * (idx / 16) + idx % 16 = idx by omega] at hEl
    exact hEl
  have hSHatOut : ∀ k : Fin 32, (sHatBs'.drop (16 * k.1)).take 16 = leBytes128 (s5 k) := by
    intro k
    have hLkp : lookupNat (b169OutC1 s0 s1 s2 s3 s4 s5) (16 * k.1) = some (s5 k) := by
      fin_cases k <;> rfl
    obtain ⟨_, _, hSl⟩ := hSHatC16' (16 * k.1) (s5 k) hLkp
    rw [hSl, val_encodeLE_w128]
  have hArgs170 : (b170NttOutSenv base sHatC zetaBase shaC cVal).map (SymVal.eval bases) =
      b170Args base sHatC zetaBase shaC (cVal + 1#64) 0 := by
    simp [b170NttOutSenv, b170Args, SymVal.eval, bases, ntt2Bases, BitVec.zero_or]
  rw [hArgs170]
  exact hCont preBs' sHatBs' hPreL' hSHatL' hPrePres hSHatOut

/-! ## 7. Outer 3-Poly Composition (`c = 0, 1, 2`) & Exported `genKpV5_noiseS_ok` -/

private theorem list_eq_vecs128BytesFrom (vecs : Fin 32 → BitVec 128) (k n : Nat)
    (hkn : k + n ≤ 32) {bs : List (BitVec 8)} (hL : bs.length = 16 * n)
    (hSl : ∀ (m : Nat) (_hm : m < n), (bs.drop (16 * m)).take 16 = leBytes128 (vecs ⟨k + m, by omega⟩)) :
    bs = FromSeedDefs.vecs128BytesFrom vecs k n := by
  induction n generalizing k bs with
  | zero =>
      cases bs with
      | nil => rfl
      | cons _ _ => simp at hL
  | succ m ih =>
      have hHead : bs.take 16 = leBytes128 (vecs ⟨k, by omega⟩) := by
        simpa using hSl 0 (by omega)
      have hTailL : (bs.drop 16).length = 16 * m := by simp [hL]; omega
      have hTail := ih (k + 1) (by omega) (bs := bs.drop 16) hTailL (fun r hr => by
        rw [List.drop_drop, show 16 + 16 * r = 16 * (r + 1) by omega]
        simpa [show k + 1 + r = k + (r + 1) by omega] using hSl (r + 1) (by omega))
      have hFin : (⟨k % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨k, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      calc bs = bs.take 16 ++ bs.drop 16 := (List.take_append_drop 16 bs).symm
        _ = leBytes128 (vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩) ++
              FromSeedDefs.vecs128BytesFrom vecs (k + 1) m := by
            rw [hHead, hTail, hFin]
        _ = FromSeedDefs.vecs128BytesFrom vecs k (m + 1) := rfl

private theorem list_eq_vecs128Bytes {vecs : Fin 32 → BitVec 128} {bs : List (BitVec 8)}
    (hL : bs.length = 512)
    (hSl : ∀ k : Fin 32, (bs.drop (16 * k.1)).take 16 = leBytes128 (vecs k)) :
    bs = FromSeedDefs.vecs128Bytes vecs :=
  list_eq_vecs128BytesFrom vecs 0 32 (by decide) hL (fun m hm => by
    simpa using hSl ⟨m, hm⟩)

private theorem poly16VecBytes_nttBinom_cbd2 {shaBs bs : List (BitVec 8)}
    (hL : bs.length = 512)
    (hSl : ∀ k : Fin 32, (bs.drop (16 * k.1)).take 16 =
      leBytes128 (FromSeedPolyBase.vecBarrett (FromSeedPolyBase.vecStage2 (FromSeedPolyBase.vecStage4
        (FromSeedPolyBase.vecBinomAfter8
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128
            (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd.neonCbd2Poly16 shaBs))))) k)) :
    bs = FromSeedDefs.poly16VecBytes
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt.neonPolyNttBinomial16
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd.neonCbd2Poly16 shaBs)) := by
  have hEq : bs = FromSeedDefs.vecs128Bytes (FromSeedPolyBase.vecPolyNttBinom
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd.neonCbd2Poly16 shaBs))) :=
    list_eq_vecs128Bytes hL hSl
  rw [hEq, FromSeedDefs.poly16VecBytes]
  apply congrArg FromSeedDefs.vecs128Bytes
  rw [← FromSeedPolyBase.vecPolyNttBinom_eq (FromSeedCbdPure.neonCbd2Poly16_size shaBs),
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.polyVec128_vec128ToPoly16]

private theorem ptsTo_split_prefix {base : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hB : bs.length ≤ 2 ^ 64) (hN : n ≤ bs.length) :
    ptsTo base .full bs =
      (ptsTo base .full (bs.take n) ∗ ptsTo (base + BitVec.ofNat 64 n) .full (bs.drop n)) := by
  have h1 := ptsTo_focus_range (base := base) (dq := .full) (bs := bs) (off := 0) (len := n) hB (by omega)
  simp only [List.take_zero, List.drop_zero, BitVec.add_zero, Nat.zero_add,
    AtomSep.ptsTo_nil, AtomSep.emp_sepConj] at h1
  exact h1

private theorem ptsTo_join_prefix {base : BitVec 64} {bs pre' : List (BitVec 8)} {n : Nat}
    (hB : bs.length ≤ 2 ^ 64) (hN : n ≤ bs.length) (hL : pre'.length = n) :
    (ptsTo base .full pre' ∗ ptsTo (base + BitVec.ofNat 64 n) .full (bs.drop n)) =
      ptsTo base .full (updateBytes bs 0 pre') := by
  have h1 := ptsTo_unfocus_range (base := base) (bs := bs) (patch := pre') (off := 0) hB (by omega)
  simp only [List.take_zero, BitVec.add_zero, Nat.zero_add, hL,
    AtomSep.ptsTo_nil, AtomSep.emp_sepConj] at h1
  exact h1

private theorem ptsTo_split_two {base : BitVec 64} {bs : List (BitVec 8)} {n1 o2 n2 : Nat}
    (hB : bs.length ≤ 2 ^ 64) (h12 : n1 ≤ o2) (h2 : o2 + n2 ≤ bs.length) :
    ptsTo base .full bs =
      (ptsTo base .full (bs.take n1) ∗
       ptsTo (base + BitVec.ofNat 64 o2) .full ((bs.drop o2).take n2) ∗
       (ptsTo (base + BitVec.ofNat 64 n1) .full ((bs.drop n1).take (o2 - n1)) ∗
        ptsTo (base + BitVec.ofNat 64 (o2 + n2)) .full (bs.drop (o2 + n2)))) := by
  rw [ptsTo_split_prefix hB (by omega : n1 ≤ bs.length)]
  have hDrop := ptsTo_focus_range (base := base + BitVec.ofNat 64 n1) (dq := .full)
    (bs := bs.drop n1) (off := o2 - n1) (len := n2) (by simp; omega) (by simp; omega)
  rw [List.drop_drop, List.drop_drop, show n1 + (o2 - n1) = o2 by omega,
    show n1 + (o2 - n1 + n2) = o2 + n2 by omega,
    BitVec.add_assoc, ← BitVec.ofNat_add, show n1 + (o2 - n1) = o2 by omega,
    BitVec.add_assoc, ← BitVec.ofNat_add, show n1 + (o2 - n1 + n2) = o2 + n2 by omega] at hDrop
  rw [hDrop]
  sep_perm

private theorem ptsTo_join_two {base : BitVec 64} {bs p1 p2 : List (BitVec 8)} {n1 o2 n2 : Nat}
    (hB : bs.length ≤ 2 ^ 64) (h12 : n1 ≤ o2) (h2 : o2 + n2 ≤ bs.length)
    (hL1 : p1.length = n1) (hL2 : p2.length = n2) :
    (ptsTo base .full p1 ∗
     ptsTo (base + BitVec.ofNat 64 o2) .full p2 ∗
     (ptsTo (base + BitVec.ofNat 64 n1) .full ((bs.drop n1).take (o2 - n1)) ∗
      ptsTo (base + BitVec.ofNat 64 (o2 + n2)) .full (bs.drop (o2 + n2)))) =
      ptsTo base .full (updateBytes (updateBytes bs 0 p1) o2 p2) := by
  have hMid :
      (ptsTo (base + BitVec.ofNat 64 n1) .full ((bs.drop n1).take (o2 - n1)) ∗
       ptsTo (base + BitVec.ofNat 64 o2) .full p2 ∗
       ptsTo (base + BitVec.ofNat 64 (o2 + n2)) .full (bs.drop (o2 + n2))) =
      ptsTo (base + BitVec.ofNat 64 n1) .full (updateBytes (bs.drop n1) (o2 - n1) p2) := by
    have hU := ptsTo_unfocus_range (base := base + BitVec.ofNat 64 n1) (bs := bs.drop n1)
      (patch := p2) (off := o2 - n1) (by simp; omega) (by simp [hL2]; omega)
    rw [List.drop_drop, hL2, show n1 + (o2 - n1 + n2) = o2 + n2 by omega,
      BitVec.add_assoc, ← BitVec.ofNat_add, show n1 + (o2 - n1) = o2 by omega,
      BitVec.add_assoc, ← BitVec.ofNat_add, show n1 + (o2 - n1 + n2) = o2 + n2 by omega] at hU
    exact hU
  have hPerm :
      (ptsTo base .full p1 ∗
       ptsTo (base + BitVec.ofNat 64 o2) .full p2 ∗
       (ptsTo (base + BitVec.ofNat 64 n1) .full ((bs.drop n1).take (o2 - n1)) ∗
        ptsTo (base + BitVec.ofNat 64 (o2 + n2)) .full (bs.drop (o2 + n2)))) =
      (ptsTo base .full p1 ∗
       (ptsTo (base + BitVec.ofNat 64 n1) .full ((bs.drop n1).take (o2 - n1)) ∗
        ptsTo (base + BitVec.ofNat 64 o2) .full p2 ∗
        ptsTo (base + BitVec.ofNat 64 (o2 + n2)) .full (bs.drop (o2 + n2)))) := by sep_perm
  rw [hPerm, hMid]
  have hLen1 : (updateBytes bs 0 p1).length = bs.length := updateBytes_length bs p1 0 (by omega)
  have hLenMid : (updateBytes (bs.drop n1) (o2 - n1) p2).length = bs.length - n1 := by
    rw [updateBytes_length _ _ _ (by simp [hL2]; omega), List.length_drop]
  have hJoin := ptsTo_unfocus_range (base := base) (bs := updateBytes bs 0 p1)
    (patch := updateBytes (bs.drop n1) (o2 - n1) p2) (off := n1)
    (by omega) (by omega)
  have hTake1 : (updateBytes bs 0 p1).take n1 = p1 := by
    simp [updateBytes, hL1]
  have hDropEnd : (updateBytes bs 0 p1).drop (n1 + (updateBytes (bs.drop n1) (o2 - n1) p2).length) = [] := by
    exact List.drop_eq_nil_of_le (by omega)
  rw [hTake1, hDropEnd, AtomSep.ptsTo_nil, AtomSep.sepConj_emp] at hJoin
  rw [hJoin]
  congr 1
  apply List.ext_getElem?
  intro i
  by_cases hi1 : i < n1
  · rw [updateBytes_getElem?_outside (bs := updateBytes bs 0 p1) (off := n1) (by omega) (Or.inl hi1),
      updateBytes_getElem?_outside (bs := updateBytes bs 0 p1) (off := o2) (by omega) (Or.inl (by omega))]
  · by_cases hi2 : i < bs.length
    · rw [updateBytes_getElem?_inside (by omega) (by omega) (by omega)]
      by_cases hiO : o2 ≤ i ∧ i < o2 + n2
      · rw [updateBytes_getElem?_inside (by simp [hL2]; omega) (by omega) (by omega),
          updateBytes_getElem?_inside (by omega) hiO.1 (by omega)]
        congr 1; omega
      · rw [updateBytes_getElem?_outside (by simp [hL2]; omega) (by omega),
          updateBytes_getElem?_outside (by omega) (by omega),
          updateBytes_getElem?_outside (by omega) (Or.inr (by omega)), List.getElem?_drop]
        congr 1; omega
    · have hLenLhs : (updateBytes (updateBytes bs 0 p1) n1 (updateBytes (bs.drop n1) (o2 - n1) p2)).length = bs.length := by
        rw [updateBytes_length _ _ _ (by omega), hLen1]
      have hLenRhs : (updateBytes (updateBytes bs 0 p1) o2 p2).length = bs.length := by
        rw [updateBytes_length _ _ _ (by omega), hLen1]
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

private theorem ptsTo_split_4cbd {base : BitVec 64} {bs : List (BitVec 8)} {shaOff : Nat}
    (hL : bs.length = 29968) (hShaLo : 2256 ≤ shaOff) (hShaHi : shaOff + 128 ≤ 17424) :
    ptsTo base .full bs =
      (ptsTo base .full (bs.take 2256) ∗
       ptsTo (base + 29960#64) .full ((bs.drop 29960).take 8) ∗
       ptsTo (base + BitVec.ofNat 64 shaOff) .full ((bs.drop shaOff).take 128) ∗
       ptsTo (base + 17424#64) .full ((bs.drop 17424).take 512) ∗
       (ptsTo (base + 2256#64) .full ((bs.drop 2256).take (shaOff - 2256)) ∗
        ptsTo (base + BitVec.ofNat 64 (shaOff + 128)) .full ((bs.drop (shaOff + 128)).take (17424 - (shaOff + 128))) ∗
        ptsTo (base + 17936#64) .full ((bs.drop 17936).take (29960 - 17936)))) := by
  have hEq : bs =
      bs.take 2256 ++
      ((bs.drop 2256).take (shaOff - 2256) ++
       ((bs.drop shaOff).take 128 ++
        ((bs.drop (shaOff + 128)).take (17424 - (shaOff + 128)) ++
         ((bs.drop 17424).take 512 ++
          ((bs.drop 17936).take (29960 - 17936) ++
           (bs.drop 29960).take 8))))) := by
    have hTail : (bs.drop 29960).take 8 = bs.drop 29960 := List.take_of_length_le (by simp [hL])
    rw [hTail]
    have h6 : (bs.drop 17936).take (29960 - 17936) ++ bs.drop 29960 = bs.drop 17936 := by
      have := List.take_append_drop (29960 - 17936) (bs.drop 17936)
      rw [List.drop_drop, show 17936 + (29960 - 17936) = 29960 by omega] at this; exact this
    have h5 : (bs.drop 17424).take 512 ++ bs.drop 17936 = bs.drop 17424 := by
      have := List.take_append_drop 512 (bs.drop 17424); rw [List.drop_drop] at this; exact this
    have h4 : (bs.drop (shaOff + 128)).take (17424 - (shaOff + 128)) ++ bs.drop 17424 = bs.drop (shaOff + 128) := by
      have := List.take_append_drop (17424 - (shaOff + 128)) (bs.drop (shaOff + 128))
      rw [List.drop_drop, show shaOff + 128 + (17424 - (shaOff + 128)) = 17424 by omega] at this; exact this
    have h3 : (bs.drop shaOff).take 128 ++ bs.drop (shaOff + 128) = bs.drop shaOff := by
      have := List.take_append_drop 128 (bs.drop shaOff); rw [List.drop_drop] at this; exact this
    have h2 : (bs.drop 2256).take (shaOff - 2256) ++ bs.drop shaOff = bs.drop 2256 := by
      have := List.take_append_drop (shaOff - 2256) (bs.drop 2256)
      rw [List.drop_drop, show 2256 + (shaOff - 2256) = shaOff by omega] at this; exact this
    rw [h6, h5, h4, h3, h2, List.take_append_drop]
  conv_lhs => rw [hEq]
  have hLa : (bs.take 2256).length = 2256 := by simp [hL]
  have hLb : ((bs.drop 2256).take (shaOff - 2256)).length = shaOff - 2256 := by simp [hL]; omega
  have hLc : ((bs.drop shaOff).take 128).length = 128 := by simp [hL]; omega
  have hLd : ((bs.drop (shaOff + 128)).take (17424 - (shaOff + 128))).length = 17424 - (shaOff + 128) := by simp [hL]; omega
  have hLe : ((bs.drop 17424).take 512).length = 512 := by simp [hL]
  have hLf : ((bs.drop 17936).take (29960 - 17936)).length = 29960 - 17936 := by simp [hL]
  have hLg : ((bs.drop 29960).take 8).length = 8 := by simp [hL]
  have h2_64 : 29968 ≤ 2 ^ 64 := by decide
  have hLf' : ((bs.drop 17936).take (29960 - 17936)).length = 12024 := hLf
  have hS5 : 512 + (12024 + 8) = 12544 := rfl
  have hS4 : (17424 - (shaOff + 128)) + 12544 = 29968 - (shaOff + 128) := by omega
  have hS3 : 128 + (29968 - (shaOff + 128)) = 29968 - shaOff := by omega
  have hS2 : (shaOff - 2256) + (29968 - shaOff) = 27712 := by omega
  rw [AtomSep.ptsTo_append (by simp only [List.length_append, hLa, hLb, hLc, hLd, hLe, hLf', hLg, hS5, hS4, hS3, hS2]; exact h2_64), hLa]
  rw [AtomSep.ptsTo_append (by simp only [List.length_append, hLb, hLc, hLd, hLe, hLf', hLg, hS5, hS4, hS3, hS2]; exact Nat.le_trans (by decide : 27712 ≤ 29968) h2_64), hLb,
    BitVec.add_assoc, ← BitVec.ofNat_add, show 2256 + (shaOff - 2256) = shaOff by omega]
  rw [AtomSep.ptsTo_append (by simp only [List.length_append, hLc, hLd, hLe, hLf', hLg, hS5, hS4, hS3]; exact Nat.le_trans (Nat.sub_le _ _) h2_64), hLc,
    BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [AtomSep.ptsTo_append (by simp only [List.length_append, hLd, hLe, hLf', hLg, hS5, hS4]; exact Nat.le_trans (Nat.sub_le _ _) h2_64), hLd,
    BitVec.add_assoc, ← BitVec.ofNat_add, show shaOff + 128 + (17424 - (shaOff + 128)) = 17424 by omega]
  rw [AtomSep.ptsTo_append (by simp only [List.length_append, hLe, hLf', hLg, hS5]; exact Nat.le_trans (by decide : 12544 ≤ 29968) h2_64), hLe,
    BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [AtomSep.ptsTo_append (by simp only [hLf', hLg]; exact Nat.le_trans (by decide : 12024 + 8 ≤ 29968) h2_64), hLf,
    BitVec.add_assoc, ← BitVec.ofNat_add]
  change (ptsTo base .full (bs.take 2256) ∗
    (ptsTo (base + 2256#64) .full ((bs.drop 2256).take (shaOff - 2256)) ∗
     (ptsTo (base + BitVec.ofNat 64 shaOff) .full ((bs.drop shaOff).take 128) ∗
      (ptsTo (base + BitVec.ofNat 64 (shaOff + 128)) .full ((bs.drop (shaOff + 128)).take (17424 - (shaOff + 128))) ∗
       (ptsTo (base + 17424#64) .full ((bs.drop 17424).take 512) ∗
        (ptsTo (base + 17936#64) .full ((bs.drop 17936).take (29960 - 17936)) ∗
         ptsTo (base + 29960#64) .full ((bs.drop 29960).take 8))))))) = _
  sep_perm

private theorem ptsTo_join_4cbd {base : BitVec 64} {bs pre' spill' poly' : List (BitVec 8)} {shaOff : Nat}
    (hL : bs.length = 29968) (hShaLo : 2256 ≤ shaOff) (hShaHi : shaOff + 128 ≤ 17424)
    (hPreL : pre'.length = 2256) (hSpillL : spill'.length = 8) (hPolyL : poly'.length = 512) :
    let bs' := updateBytes (updateBytes (updateBytes bs 0 pre') 17424 poly') 29960 spill'
    (ptsTo base .full pre' ∗
     ptsTo (base + 29960#64) .full spill' ∗
     ptsTo (base + BitVec.ofNat 64 shaOff) .full ((bs.drop shaOff).take 128) ∗
     ptsTo (base + 17424#64) .full poly' ∗
     (ptsTo (base + 2256#64) .full ((bs.drop 2256).take (shaOff - 2256)) ∗
      ptsTo (base + BitVec.ofNat 64 (shaOff + 128)) .full ((bs.drop (shaOff + 128)).take (17424 - (shaOff + 128))) ∗
      ptsTo (base + 17936#64) .full ((bs.drop 17936).take (29960 - 17936)))) =
      ptsTo base .full bs' := by
  intro bs'
  have hL1 : (updateBytes bs 0 pre').length = 29968 := (updateBytes_length bs pre' 0 (by omega)).trans hL
  have hL2 : (updateBytes (updateBytes bs 0 pre') 17424 poly').length = 29968 :=
    (updateBytes_length _ poly' 17424 (by omega)).trans hL1
  have hL' : bs'.length = 29968 := (updateBytes_length _ spill' 29960 (by omega)).trans hL2
  rw [ptsTo_split_4cbd (base := base) (bs := bs') hL' hShaLo hShaHi]
  have hT0 : bs'.take 2256 = pre' := by
    have h := updateBytes_drop_take_disjoint (bs := updateBytes (updateBytes bs 0 pre') 17424 poly')
      (patch := spill') (off := 29960) (a := 0) (len := 2256) (by omega) (Or.inl (by omega))
    have h' := updateBytes_drop_take_disjoint (bs := updateBytes bs 0 pre')
      (patch := poly') (off := 17424) (a := 0) (len := 2256) (by omega) (Or.inl (by omega))
    have h0 := updateBytes_drop_take_self (bs := bs) (patch := pre') (off := 0) (by omega)
    simp only [List.drop_zero, hPreL] at h h' h0
    exact h.trans (h'.trans h0)
  have hT1 : (bs'.drop 29960).take 8 = spill' := by
    simpa [hSpillL] using updateBytes_drop_take_self (bs := updateBytes (updateBytes bs 0 pre') 17424 poly')
      (patch := spill') (off := 29960) (by omega)
  have hT2 : (bs'.drop shaOff).take 128 = (bs.drop shaOff).take 128 := by
    rw [updateBytes_drop_take_disjoint (by omega) (Or.inl (by omega)),
      updateBytes_drop_take_disjoint (by omega) (Or.inl (by omega)),
      updateBytes_drop_take_disjoint (by omega) (Or.inr (by omega))]
  have hT3 : (bs'.drop 17424).take 512 = poly' := by
    rw [updateBytes_drop_take_disjoint (by omega) (Or.inl (by omega))]
    simpa [hPolyL] using updateBytes_drop_take_self (bs := updateBytes bs 0 pre')
      (patch := poly') (off := 17424) (by omega)
  have hT4 : (bs'.drop 2256).take (shaOff - 2256) = (bs.drop 2256).take (shaOff - 2256) := by
    rw [updateBytes_drop_take_disjoint (by omega) (Or.inl (by omega)),
      updateBytes_drop_take_disjoint (by omega) (Or.inl (by omega)),
      updateBytes_drop_take_disjoint (by omega) (Or.inr (by omega))]
  have hT5 : (bs'.drop (shaOff + 128)).take (17424 - (shaOff + 128)) =
      (bs.drop (shaOff + 128)).take (17424 - (shaOff + 128)) := by
    rw [updateBytes_drop_take_disjoint (by omega) (Or.inl (by omega)),
      updateBytes_drop_take_disjoint (by omega) (Or.inl (by omega)),
      updateBytes_drop_take_disjoint (by omega) (Or.inr (by omega))]
  have hT6 : (bs'.drop 17936).take (29960 - 17936) = (bs.drop 17936).take (29960 - 17936) := by
    rw [updateBytes_drop_take_disjoint (by omega) (Or.inl (by omega)),
      updateBytes_drop_take_disjoint (by omega) (Or.inr (by omega)),
      updateBytes_drop_take_disjoint (by omega) (Or.inr (by omega))]
  rw [hT0, hT1, hT2, hT3, hT4, hT5, hT6]

private theorem interpBufMem_arm64_cons_init (a : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (rest : BufMem) :
    interpBufMem arm64V4Arch.logic (.init a dq bs :: rest) =
      (ptsTo a dq bs ∗ interpBufMem arm64V4Arch.logic rest) := rfl

private theorem interpBufMem_arm64_nil :
    interpBufMem arm64V4Arch.logic [] = emp := rfl

/-- One outer iteration (`c : Fin 3`) of the `b150..b175` noise-`s` sampling + NTT loop:
    reads `sha[c]` at `[0x2730 + 128*c .. +128)`, writes `poly16VecBytes (neonPolyNttBinomial16 (neonCbd2Poly16 sha[c]))`
    to `[0x2110 + 512*c .. +512)`, modifies ONLY `[1536..1904) ∪ [0x2110 + 512*c .. +512) ∪ [17424..17936) ∪ [29960..29968)`,
    and jumps to `b150` (`c + 1`) or `b176` (`c = 2`). -/
private theorem noiseS_poly_iter_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp}
    {base zetaBase : BitVec 64} {stack shaC_bs : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hAb0 : ab 0 = base)
    (c : Fin 3)
    (hLen : stack.length = 29968)
    (hShaLen : shaC_bs.length = 128)
    (hPtr168 : (stack.drop 168).take 8 = leBytes64 (base + 0x2110#64))
    (hCst : cbd2CstSlotsInStack stack)
    (hSha : (stack.drop (0x2730 + 128 * c.1)).take 128 = shaC_bs)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 29968 →
      (stack'.drop (0x2110 + 512 * c.1)).take 512 =
        FromSeedDefs.poly16VecBytes
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt.neonPolyNttBinomial16
            (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd.neonCbd2Poly16 shaC_bs)) →
      (∀ idx, ¬ ((1536 ≤ idx ∧ idx < 1904) ∨
                 (0x2110 + 512 * c.1 ≤ idx ∧ idx < 0x2110 + 512 * c.1 + 512) ∨
                 (17424 ≤ idx ∧ idx < 17936) ∨
                 (29960 ≤ idx ∧ idx < 29968)) →
        stack'[idx]? = stack[idx]?) →
      (ptsTo base .full stack' ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ F) ⊢
        if BitVec.ofNat 64 (c.1 + 1) == 3#64 then
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968)
            post tailPost 176 [.int .w64 (base + 30032#64), .int .w64 zetaBase] regs
        else
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968)
            post tailPost 150
            (b150ArgsVals base (base + BitVec.ofNat 64 (0x2110 + 512 * (c.1 + 1))) zetaBase
              (base + BitVec.ofNat 64 (0x2730 + 128 * (c.1 + 1))) (BitVec.ofNat 64 (c.1 + 1))) regs) :
    (ptsTo base .full stack ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968)
        post tailPost 150
        (b150ArgsVals base (base + BitVec.ofNat 64 (0x2110 + 512 * c.1)) zetaBase
          (base + BitVec.ofNat 64 (0x2730 + 128 * c.1)) (BitVec.ofNat 64 c.1)) regs := by
  let sHatOff : Nat := 0x2110 + 512 * c.1
  let shaOff : Nat := 0x2730 + 128 * c.1
  let sHatC : BitVec 64 := base + BitVec.ofNat 64 sHatOff
  let shaC : BitVec 64 := base + BitVec.ofNat 64 shaOff
  let cVal : BitVec 64 := BitVec.ofNat 64 c.1
  have hcNextEq : cVal + 1#64 = BitVec.ofNat 64 (c.1 + 1) := by
    fin_cases c <;> decide
  have hSHatCEq : sHatC = (base + 0x2110#64) + (cVal <<< 9) := by
    dsimp only [sHatC, sHatOff, cVal]
    fin_cases c <;> (rw [BitVec.add_assoc]; apply congrArg (base + ·); decide)
  have hSHatNextEq : sHatC + 512#64 = base + BitVec.ofNat 64 (0x2110 + 512 * (c.1 + 1)) := by
    dsimp only [sHatC, sHatOff]
    fin_cases c <;> (rw [BitVec.add_assoc]; apply congrArg (base + ·); decide)
  have hShaNextEq : shaC + 128#64 = base + BitVec.ofNat 64 (0x2730 + 128 * (c.1 + 1)) := by
    dsimp only [shaC, shaOff]
    fin_cases c <;> (rw [BitVec.add_assoc]; apply congrArg (base + ·); decide)
  -- Stage 1 (`b150 -> b151`): zero `[17424..17936)` on `[base, 17936)`
  have hReach150 : BufReaches (promoteFn mlkemV5GenKp_l1 (keptAllocaPlan 29968))
      envCtx.symAddr ab cfg.tlsBase
      (fun out m' => ∃ bs1', bs1'.length = 17936 ∧
        (∀ idx, idx < 17424 → bs1'[idx]? = (stack.take 17936)[idx]?) ∧
        m' = [.init base .full bs1'] ∧
        out = .jump 151 (b151ArgsVals base sHatC zetaBase shaC cVal 0) regs)
      150 (b150ArgsVals base sHatC zetaBase shaC cVal) regs
      [.init base .full (stack.take 17936)] arm64BufRawSem :=
    bufReaches_keptAllocaPlan <|
      b150_ok hAb0 (bs := stack.take 17936) (by simp [hLen])
        (fun bs1' hL1' hPres1' _ => .done _ _ _ _ ⟨bs1', hL1', hPres1', rfl, rfl⟩)
  rw [ptsTo_split_prefix (by rw [hLen]; decide) (by omega : 17936 ≤ stack.length)]
  refine Entails.trans (by
    show (ptsTo base .full (stack.take 17936) ∗ ptsTo (base + 17936#64) .full (stack.drop 17936)) ∗
        ptsTo zetaBase .discarded zetaAtom.bytes ∗ F ⊢
      interpBufMem arm64V4Arch.logic [.init base .full (stack.take 17936)] ∗
        (ptsTo (base + 17936#64) .full (stack.drop 17936) ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ F)
    rw [interpBufMem_arm64_cons_init, interpBufMem_arm64_nil, AtomSep.sepConj_emp]; sep_perm) ?_
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_genKp_noiseS hReach150 ?_
    (fun _ _ _ h => by rcases h with ⟨_, _, _, _, hOut⟩; cases hOut)
  intro nb1 nvs1 nrs1 m1 ⟨bs1', hL1', hPres1', hm1, hOut1⟩
  subst hm1; cases hOut1
  rw [interpBufMem_arm64_cons_init, interpBufMem_arm64_nil, AtomSep.sepConj_emp]
  let stack1 := updateBytes stack 0 bs1'
  have hLen1 : stack1.length = 29968 := (updateBytes_length stack bs1' 0 (by omega)).trans hLen
  have hRejoin1 :
      (ptsTo base .full bs1' ∗
       (ptsTo (base + 17936#64) .full (stack.drop 17936) ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ F)) ⊢
      (ptsTo base .full stack1 ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ F) := by
    have hJ := ptsTo_join_prefix (base := base) (bs := stack) (pre' := bs1') (n := 17936)
      (by rw [hLen]; decide) (by omega) hL1'
    refine Entails.trans ?_ (by rw [← hJ]; exact Entails.refl _)
    sep_perm
  refine Entails.trans hRejoin1 ?_
  have hPres1 : ∀ idx, ¬ (17424 ≤ idx ∧ idx < 17936) → stack1[idx]? = stack[idx]? := by
    intro idx hOut
    by_cases hLt : idx < 17424
    · rw [updateBytes_getElem?_inside (by omega) (by omega) (by omega), Nat.sub_zero, hPres1' idx hLt,
        List.getElem?_take_of_lt (by omega)]
    · rw [updateBytes_getElem?_outside (by omega) (Or.inr (by omega))]
  -- Stage 2 (`b151..b156 -> b157`): CBD2 over 4 disjoint slices
  have hCst1 : ∀ k, 119 ≤ k → k < 141 →
      ((stack1.take 2256).drop (16 * k)).take 16 = leBytes128 (cbdCstVal (16 * k)) := by
    intro k hk1 hk2
    have hEqSl : ((stack1.take 2256).drop (16 * k)).take 16 = (stack.drop (16 * k)).take 16 := by
      apply List.ext_getElem?
      intro r
      by_cases hr : r < 16
      · simp only [List.getElem?_take_of_lt hr, List.getElem?_drop,
          List.getElem?_take_of_lt (show 16 * k + r < 2256 by omega)]
        exact hPres1 (16 * k + r) (by omega)
      · simp [hr]
    rw [hEqSl]
    refine hCst (16 * k, cbdCstVal (16 * k)) ?_
    have hK : k = 119 ∨ k = 120 ∨ k = 121 ∨ k = 122 ∨ k = 123 ∨ k = 124 ∨ k = 125 ∨ k = 126 ∨
        k = 127 ∨ k = 128 ∨ k = 129 ∨ k = 130 ∨ k = 131 ∨ k = 132 ∨ k = 133 ∨ k = 134 ∨ k = 135 ∨
        k = 136 ∨ k = 137 ∨ k = 138 ∨ k = 139 ∨ k = 140 := by omega
    rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hSha1 : (stack1.drop shaOff).take 128 = shaC_bs := by
    have hEq : (stack1.drop shaOff).take 128 = (stack.drop shaOff).take 128 := by
      apply List.ext_getElem?; intro r
      by_cases hr : r < 128
      · simp only [List.getElem?_take_of_lt hr, List.getElem?_drop]
        exact hPres1 (shaOff + r) (by omega)
      · simp [hr]
    exact hEq.trans hSha
  let s0 : Fin 32 → BitVec 128 :=
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd.neonCbd2Poly16 shaC_bs)
  have hReachCbd : BufReaches (promoteFn mlkemV5GenKp_l1 (keptAllocaPlan 29968))
      envCtx.symAddr ab cfg.tlsBase
      (fun out m' => ∃ pre2 spill2 poly2,
        pre2.length = 2256 ∧ spill2.length = 8 ∧ poly2.length = 512 ∧
        (∀ idx, idx < 1536 ∨ (1904 ≤ idx ∧ idx < 2256) → pre2[idx]? = (stack1.take 2256)[idx]?) ∧
        (∀ k : Fin 32, (poly2.drop (16 * k.1)).take 16 = leBytes128 (s0 k)) ∧
        m' = [.init base .full pre2, .init (base + 29960#64) .full spill2,
              .init shaC .full shaC_bs, .init (base + 17424#64) .full poly2] ∧
        out = .jump 157 (b157ArgsVals base sHatC zetaBase shaC cVal) regs)
      151 (b151ArgsVals base sHatC zetaBase shaC cVal 0) regs
      [.init base .full (stack1.take 2256), .init (base + 29960#64) .full ((stack1.drop 29960).take 8),
       .init shaC .full shaC_bs, .init (base + 17424#64) .full ((stack1.drop 17424).take 512)]
      arm64BufRawSem :=
    bufReaches_keptAllocaPlan <|
      cbd2_full_ok hAb0 (by simp [hLen1]) (by simp [hLen1]) hShaLen (by simp [hLen1]) hCst1
        (fun pre2 spill2 poly2 hLpre hLsp hLpo hPresPre hPolyOut =>
          .done _ _ _ _ ⟨pre2, spill2, poly2, hLpre, hLsp, hLpo, hPresPre, hPolyOut, rfl, rfl⟩)
  rw [ptsTo_split_4cbd (base := base) (bs := stack1) (shaOff := shaOff) hLen1 (by omega) (by omega), hSha1]
  refine Entails.trans (by
    show ((ptsTo base .full (stack1.take 2256) ∗
           ptsTo (base + 29960#64) .full ((stack1.drop 29960).take 8) ∗
           ptsTo shaC .full shaC_bs ∗
           ptsTo (base + 17424#64) .full ((stack1.drop 17424).take 512) ∗
           (ptsTo (base + 2256#64) .full ((stack1.drop 2256).take (shaOff - 2256)) ∗
            ptsTo (base + BitVec.ofNat 64 (shaOff + 128)) .full ((stack1.drop (shaOff + 128)).take (17424 - (shaOff + 128))) ∗
            ptsTo (base + 17936#64) .full ((stack1.drop 17936).take (29960 - 17936)))) ∗
          ptsTo zetaBase .discarded zetaAtom.bytes ∗ F) ⊢
      (interpBufMem arm64V4Arch.logic
        [.init base .full (stack1.take 2256), .init (base + 29960#64) .full ((stack1.drop 29960).take 8),
         .init shaC .full shaC_bs, .init (base + 17424#64) .full ((stack1.drop 17424).take 512)] ∗
       ((ptsTo (base + 2256#64) .full ((stack1.drop 2256).take (shaOff - 2256)) ∗
         ptsTo (base + BitVec.ofNat 64 (shaOff + 128)) .full ((stack1.drop (shaOff + 128)).take (17424 - (shaOff + 128))) ∗
         ptsTo (base + 17936#64) .full ((stack1.drop 17936).take (29960 - 17936))) ∗
        ptsTo zetaBase .discarded zetaAtom.bytes ∗ F))
    simp only [interpBufMem_arm64_cons_init, interpBufMem_arm64_nil, AtomSep.sepConj_emp]; sep_perm) ?_
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_genKp_noiseS hReachCbd ?_
    (fun _ _ _ h => by rcases h with ⟨_, _, _, _, _, _, _, _, _, hOut⟩; cases hOut)
  intro nb2 nvs2 nrs2 m2 ⟨pre2, spill2, poly2, hPre2L, hSpill2L, hPoly2L, hPresPre2, hPoly2Out, hm2, hOut2⟩
  subst hm2; cases hOut2
  let stack2 := updateBytes (updateBytes (updateBytes stack1 0 pre2) 17424 poly2) 29960 spill2
  have hLen2 : stack2.length = 29968 := by
    have hL2a : (updateBytes stack1 0 pre2).length = 29968 := (updateBytes_length _ _ _ (by omega)).trans hLen1
    have hL2b : (updateBytes (updateBytes stack1 0 pre2) 17424 poly2).length = 29968 :=
      (updateBytes_length _ _ _ (by omega)).trans hL2a
    exact (updateBytes_length _ _ _ (by omega)).trans hL2b
  have hRejoin2 :
      (interpBufMem arm64V4Arch.logic
        [.init base .full pre2, .init (base + 29960#64) .full spill2,
         .init shaC .full shaC_bs, .init (base + 17424#64) .full poly2] ∗
       ((ptsTo (base + 2256#64) .full ((stack1.drop 2256).take (shaOff - 2256)) ∗
         ptsTo (base + BitVec.ofNat 64 (shaOff + 128)) .full ((stack1.drop (shaOff + 128)).take (17424 - (shaOff + 128))) ∗
         ptsTo (base + 17936#64) .full ((stack1.drop 17936).take (29960 - 17936))) ∗
        ptsTo zetaBase .discarded zetaAtom.bytes ∗ F)) ⊢
      (ptsTo base .full stack2 ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ F) := by
    have hJ := ptsTo_join_4cbd (base := base) (bs := stack1) (pre' := pre2) (spill' := spill2)
      (poly' := poly2) (shaOff := shaOff) hLen1 (by omega) (by omega) hPre2L hSpill2L hPoly2L
    dsimp only at hJ
    rw [hSha1] at hJ
    refine Entails.trans ?_ (by rw [← hJ]; exact Entails.refl _)
    simp only [interpBufMem_arm64_cons_init, interpBufMem_arm64_nil, AtomSep.sepConj_emp]; sep_perm
  refine Entails.trans hRejoin2 ?_
  have hPres2 : ∀ idx, ¬ ((1536 ≤ idx ∧ idx < 1904) ∨ (17424 ≤ idx ∧ idx < 17936) ∨ (29960 ≤ idx ∧ idx < 29968)) →
      stack2[idx]? = stack1[idx]? := by
    intro idx hOut
    dsimp only [stack2]
    have hL2a : (updateBytes stack1 0 pre2).length = 29968 := (updateBytes_length _ _ _ (by omega)).trans hLen1
    have hL2b : (updateBytes (updateBytes stack1 0 pre2) 17424 poly2).length = 29968 :=
      (updateBytes_length _ _ _ (by omega)).trans hL2a
    rw [updateBytes_getElem?_outside (by omega) (by omega),
      updateBytes_getElem?_outside (by omega) (by omega)]
    by_cases hLt : idx < 2256
    · rw [updateBytes_getElem?_inside (by omega) (by omega) (by omega), Nat.sub_zero,
        hPresPre2 idx (by omega), List.getElem?_take_of_lt hLt]
    · rw [updateBytes_getElem?_outside (by omega) (Or.inr (by omega))]
  -- Stage 3a (`b157..b158 -> b159`): NTT Layer 1 on `[base, 17936)`
  have hS0_2 : ∀ k : Fin 32, ((stack2.take 17936).drop (17424 + 16 * k.1)).take 16 = leBytes128 (s0 k) := by
    intro k
    have hL2a : (updateBytes stack1 0 pre2).length = 29968 := (updateBytes_length _ _ _ (by omega)).trans hLen1
    have hL2b : (updateBytes (updateBytes stack1 0 pre2) 17424 poly2).length = 29968 :=
      (updateBytes_length _ _ _ (by omega)).trans hL2a
    have hPolySl : (stack2.drop 17424).take 512 = poly2 := by
      dsimp only [stack2]
      rw [updateBytes_drop_take_disjoint (by omega) (Or.inl (by omega))]
      simpa [hPoly2L] using updateBytes_drop_take_self (bs := updateBytes stack1 0 pre2) (patch := poly2) (off := 17424) (by omega)
    rw [List.drop_take, List.take_take, show min 16 (17936 - (17424 + 16 * k.1)) = 16 by omega]
    have hSub := drop_take_subslice (bs := stack2) (a := 17424) (len := 512) (sub := 16 * k.1) (n := 16)
      hPolySl (by omega)
    exact hSub.trans (hPoly2Out k)
  let s1 := FromSeedPolyBase.vecBinomLayer7 s0
  let s2 := FromSeedPolyBase.vecStage8h 8 2 s1
  let s3 := FromSeedPolyBase.vecStage8h 4 4 s2
  let s4 := FromSeedPolyBase.vecStage8h 2 8 s3
  let s5 := FromSeedPolyBase.vecBinomAfter8 s0
  have hReach157 : BufReaches (promoteFn mlkemV5GenKp_l1 (keptAllocaPlan 29968))
      envCtx.symAddr ab cfg.tlsBase
      (fun out m' => ∃ bs3', bs3'.length = 17936 ∧
        (∀ idx, idx < 1664 ∨ (1904 ≤ idx ∧ idx < 17936) → bs3'[idx]? = (stack2.take 17936)[idx]?) ∧
        (∀ p ∈ b158OutC0 s0 s1 s2 s3 s4 s5, (bs3'.drop p.1).take 16 = leBytes128 p.2) ∧
        m' = [.init base .full bs3'] ∧
        out = .jump 159 ((b159InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5).map
          (SymVal.eval (ntt2Bases base sHatC))) regs)
      157 (b157ArgsVals base sHatC zetaBase shaC cVal) regs
      [.init base .full (stack2.take 17936)] arm64BufRawSem :=
    bufReaches_keptAllocaPlan <|
      ntt_b157_b158_ok hAb0 (by simp [hLen2]) hS0_2
        (fun bs3' hL3' hPres3' hScr3' => .done _ _ _ _ ⟨bs3', hL3', hPres3', hScr3', rfl, rfl⟩)
  rw [ptsTo_split_prefix (by rw [hLen2]; decide) (by omega : 17936 ≤ stack2.length)]
  refine Entails.trans (by
    show (ptsTo base .full (stack2.take 17936) ∗ ptsTo (base + 17936#64) .full (stack2.drop 17936)) ∗
        ptsTo zetaBase .discarded zetaAtom.bytes ∗ F ⊢
      interpBufMem arm64V4Arch.logic [.init base .full (stack2.take 17936)] ∗
        (ptsTo (base + 17936#64) .full (stack2.drop 17936) ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ F)
    rw [interpBufMem_arm64_cons_init, interpBufMem_arm64_nil, AtomSep.sepConj_emp]; sep_perm) ?_
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_genKp_noiseS hReach157 ?_
    (fun _ _ _ h => by rcases h with ⟨_, _, _, _, _, hOut⟩; cases hOut)
  intro nb3 nvs3 nrs3 m3 ⟨bs3', hL3', hPres3', hScr3', hm3, hOut3⟩
  subst hm3; cases hOut3
  rw [interpBufMem_arm64_cons_init, interpBufMem_arm64_nil, AtomSep.sepConj_emp]
  let stack3 := updateBytes stack2 0 bs3'
  have hLen3 : stack3.length = 29968 := (updateBytes_length stack2 bs3' 0 (by omega)).trans hLen2
  have hRejoin3 :
      (ptsTo base .full bs3' ∗
       (ptsTo (base + 17936#64) .full (stack2.drop 17936) ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ F)) ⊢
      (ptsTo base .full stack3 ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ F) := by
    have hJ := ptsTo_join_prefix (base := base) (bs := stack2) (pre' := bs3') (n := 17936)
      (by rw [hLen2]; decide) (by omega) hL3'
    refine Entails.trans ?_ (by rw [← hJ]; exact Entails.refl _)
    sep_perm
  refine Entails.trans hRejoin3 ?_
  have hPres3 : ∀ idx, ¬ (1664 ≤ idx ∧ idx < 1904) → stack3[idx]? = stack2[idx]? := by
    intro idx hOut
    by_cases hLt : idx < 17936
    · rw [updateBytes_getElem?_inside (by omega) (by omega) (by omega), Nat.sub_zero,
        hPres3' idx (by omega), List.getElem?_take_of_lt hLt]
    · rw [updateBytes_getElem?_outside (by omega) (Or.inr (by omega))]
  -- Stage 3b (`b159..b169 -> b170`): NTT L2–L5 on `[base (2256 B), sHatC (512 B)]`
  have hPtr3 : ((stack3.take 2256).drop 168).take 8 = leBytes64 (base + 0x2110#64) := by
    have hEq : ((stack3.take 2256).drop 168).take 8 = (stack.drop 168).take 8 := by
      apply List.ext_getElem?; intro r
      by_cases hr : r < 8
      · simp only [List.getElem?_take_of_lt hr, List.getElem?_drop,
          List.getElem?_take_of_lt (show 168 + r < 2256 by omega)]
        exact (hPres3 (168 + r) (by omega)).trans ((hPres2 (168 + r) (by omega)).trans (hPres1 (168 + r) (by omega)))
      · simp [hr]
    exact hEq.trans hPtr168
  have hCst1520_3 : ((stack3.take 2256).drop 1520).take 16 = leBytes128 0x03020302030203020100010001000100#128 := by
    have hEq : ((stack3.take 2256).drop 1520).take 16 = (stack.drop 1520).take 16 := by
      apply List.ext_getElem?; intro r
      by_cases hr : r < 16
      · simp only [List.getElem?_take_of_lt hr, List.getElem?_drop,
          List.getElem?_take_of_lt (show 1520 + r < 2256 by omega)]
        exact (hPres3 (1520 + r) (by omega)).trans ((hPres2 (1520 + r) (by omega)).trans (hPres1 (1520 + r) (by omega)))
      · simp [hr]
    exact hEq.trans (hCst (0x5f0, 0x03020302030203020100010001000100#128) (by simp [cbd2CstTable]))
  have hScr3_2256 : ∀ p ∈ b158OutC0 s0 s1 s2 s3 s4 s5,
      ((stack3.take 2256).drop p.1).take 16 = leBytes128 p.2 := by
    intro p hp
    have hRange : p.1 + 16 ≤ 2256 := by
      simp only [b158OutC0, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)
    have hEq : ((stack3.take 2256).drop p.1).take 16 = (bs3'.drop p.1).take 16 := by
      apply List.ext_getElem?; intro r
      by_cases hr : r < 16
      · simp only [List.getElem?_take_of_lt hr, List.getElem?_drop,
          List.getElem?_take_of_lt (show p.1 + r < 2256 by omega)]
        rw [updateBytes_getElem?_inside (by omega) (by omega) (by omega), Nat.sub_zero]
      · simp [hr]
    exact hEq.trans (hScr3' p hp)
  have hReach159 : BufReaches (promoteFn mlkemV5GenKp_l1 (keptAllocaPlan 29968))
      envCtx.symAddr ab cfg.tlsBase
      (fun out m' => ∃ pre4 sHat4, pre4.length = 2256 ∧ sHat4.length = 512 ∧
        (∀ idx, idx < 1648 ∨ (1904 ≤ idx ∧ idx < 2256) → pre4[idx]? = (stack3.take 2256)[idx]?) ∧
        (∀ k : Fin 32, (sHat4.drop (16 * k.1)).take 16 = leBytes128 (s5 k)) ∧
        m' = [.init base .full pre4, .init sHatC .full sHat4] ∧
        out = .jump 170 (b170Args base sHatC zetaBase shaC (cVal + 1#64) 0) regs)
      159 ((b159InSenv base sHatC zetaBase shaC cVal s0 s1 s2 s3 s4 s5).map
        (SymVal.eval (ntt2Bases base sHatC))) regs
      [.init base .full (stack3.take 2256), .init sHatC .full ((stack3.drop sHatOff).take 512)]
      arm64BufRawSem :=
    bufReaches_keptAllocaPlan <|
      ntt_b159_b169_ok hAb0 hSHatCEq (by simp [hLen3]) (by simp [hLen3]; omega)
        hPtr3 hCst1520_3 hScr3_2256
        (fun pre4 sHat4 hLpre4 hLsHat4 hPresPre4 hSHatOut4 =>
          .done _ _ _ _ ⟨pre4, sHat4, hLpre4, hLsHat4, hPresPre4, hSHatOut4, rfl, rfl⟩)
  rw [ptsTo_split_two (base := base) (bs := stack3) (n1 := 2256) (o2 := sHatOff) (n2 := 512)
    (by rw [hLen3]; decide) (by omega) (by omega)]
  refine Entails.trans (by
    show ((ptsTo base .full (stack3.take 2256) ∗
           ptsTo sHatC .full ((stack3.drop sHatOff).take 512) ∗
           (ptsTo (base + 2256#64) .full ((stack3.drop 2256).take (sHatOff - 2256)) ∗
            ptsTo (base + BitVec.ofNat 64 (sHatOff + 512)) .full (stack3.drop (sHatOff + 512)))) ∗
          ptsTo zetaBase .discarded zetaAtom.bytes ∗ F) ⊢
      (interpBufMem arm64V4Arch.logic
        [.init base .full (stack3.take 2256), .init sHatC .full ((stack3.drop sHatOff).take 512)] ∗
       ((ptsTo (base + 2256#64) .full ((stack3.drop 2256).take (sHatOff - 2256)) ∗
         ptsTo (base + BitVec.ofNat 64 (sHatOff + 512)) .full (stack3.drop (sHatOff + 512))) ∗
        ptsTo zetaBase .discarded zetaAtom.bytes ∗ F))
    simp only [interpBufMem_arm64_cons_init, interpBufMem_arm64_nil, AtomSep.sepConj_emp]; sep_perm) ?_
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_genKp_noiseS hReach159 ?_
    (fun _ _ _ h => by rcases h with ⟨_, _, _, _, _, _, _, hOut⟩; cases hOut)
  intro nb4 nvs4 nrs4 m4 ⟨pre4, sHat4, hPre4L, hSHat4L, hPresPre4, hSHat4Out, hm4, hOut4⟩
  subst hm4; cases hOut4
  -- Stage 4 (`b170..b175 -> b150 / b176`): NTT L6–L7 + Barrett on `[sHatC (512 B), zeta, pre4 (2256 B)]`
  have hCst5e0_4 : (pre4.drop 1504).take 16 = leBytes128 0x07060706030203020504050401000100#128 := by
    have hEq : (pre4.drop 1504).take 16 = (stack.drop 1504).take 16 := by
      apply List.ext_getElem?; intro r
      by_cases hr : r < 16
      · simp only [List.getElem?_take_of_lt hr, List.getElem?_drop]
        rw [hPresPre4 (1504 + r) (Or.inl (by omega)), List.getElem?_take_of_lt (by omega)]
        exact (hPres3 (1504 + r) (by omega)).trans ((hPres2 (1504 + r) (by omega)).trans (hPres1 (1504 + r) (by omega)))
      · simp [hr]
    exact hEq.trans (hCst (0x5e0, 0x07060706030203020504050401000100#128) (by simp [cbd2CstTable]))
  have hReach170 : BufReaches (promoteFn mlkemV5GenKp_l1 (keptAllocaPlan 29968))
      envCtx.symAddr ab cfg.tlsBase
      (fun out m' => ∃ sHat5, sHat5.length = 512 ∧
        (∀ k : Fin 32, (sHat5.drop (16 * k.1)).take 16 =
          leBytes128 (FromSeedPolyBase.vecBarrett (FromSeedPolyBase.vecStage2 (FromSeedPolyBase.vecStage4 s5)) k)) ∧
        m' = [.init sHatC .full sHat5, .init zetaBase .discarded zetaAtom.bytes, .init base .full pre4] ∧
        out = if (cVal + 1#64) == 3#64 then
                .jump 176 [.int .w64 (base + 30032#64), .int .w64 zetaBase] regs
              else
                .jump 150 (b150ArgsVals base (sHatC + 512#64) zetaBase (shaC + 128#64) (cVal + 1#64)) regs)
      170 (b170Args base sHatC zetaBase shaC (cVal + 1#64) 0) regs
      [.init sHatC .full sHat4, .init zetaBase .discarded zetaAtom.bytes, .init base .full pre4]
      arm64BufRawSem :=
    bufReaches_keptAllocaPlan <|
      b170_to_b175_ok hAb0 hSHat4L (by omega) (by rw [hPre4L]; decide) hCst5e0_4 hSHat4Out
        (fun sHat5 hL5 hV5 => by
          by_cases hEnd : ((cVal + 1#64) == 3#64) = true
          · simp only [hEnd, ↓reduceIte]
            exact .done _ _ _ _ ⟨sHat5, hL5, hV5, rfl, by simp []⟩
          · simp only [hEnd]
            exact .done _ _ _ _ ⟨sHat5, hL5, hV5, rfl, by simp []⟩)
  refine Entails.trans (by
    show (interpBufMem arm64V4Arch.logic [.init base .full pre4, .init sHatC .full sHat4] ∗
          ((ptsTo (base + 2256#64) .full ((stack3.drop 2256).take (sHatOff - 2256)) ∗
            ptsTo (base + BitVec.ofNat 64 (sHatOff + 512)) .full (stack3.drop (sHatOff + 512))) ∗
           ptsTo zetaBase .discarded zetaAtom.bytes ∗ F)) ⊢
      (interpBufMem arm64V4Arch.logic
        [.init sHatC .full sHat4, .init zetaBase .discarded zetaAtom.bytes, .init base .full pre4] ∗
       ((ptsTo (base + 2256#64) .full ((stack3.drop 2256).take (sHatOff - 2256)) ∗
         ptsTo (base + BitVec.ofNat 64 (sHatOff + 512)) .full (stack3.drop (sHatOff + 512))) ∗ F))
    simp only [interpBufMem_arm64_cons_init, interpBufMem_arm64_nil, AtomSep.sepConj_emp]; sep_perm) ?_
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_genKp_noiseS hReach170 ?_
    (fun _ _ _ h => by rcases h with ⟨_, _, _, _, hOut⟩; split at hOut <;> cases hOut)
  intro nb5 nvs5 nrs5 m5 ⟨sHat5, hSHat5L, hSHat5V, hm5, hOut5⟩
  subst hm5
  let stack' := updateBytes (updateBytes stack3 0 pre4) sHatOff sHat5
  have hLen' : stack'.length = 29968 := by
    dsimp only [stack']
    rw [updateBytes_length _ _ _ (by rw [updateBytes_length _ _ _ (by omega)]; omega),
      updateBytes_length _ _ _ (by omega), hLen3]
  have hRejoin5 :
      (interpBufMem arm64V4Arch.logic
        [.init sHatC .full sHat5, .init zetaBase .discarded zetaAtom.bytes, .init base .full pre4] ∗
       ((ptsTo (base + 2256#64) .full ((stack3.drop 2256).take (sHatOff - 2256)) ∗
         ptsTo (base + BitVec.ofNat 64 (sHatOff + 512)) .full (stack3.drop (sHatOff + 512))) ∗ F)) ⊢
      (ptsTo base .full stack' ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ F) := by
    have hJ := ptsTo_join_two (base := base) (bs := stack3) (p1 := pre4) (p2 := sHat5)
      (n1 := 2256) (o2 := sHatOff) (n2 := 512) (by rw [hLen3]; decide) (by omega) (by omega) hPre4L hSHat5L
    refine Entails.trans ?_ (by rw [← hJ]; exact Entails.refl _)
    simp only [interpBufMem_arm64_cons_init, interpBufMem_arm64_nil, AtomSep.sepConj_emp]; sep_perm
  refine Entails.trans hRejoin5 ?_
  have hSHatOut' : (stack'.drop sHatOff).take 512 =
      FromSeedDefs.poly16VecBytes
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt.neonPolyNttBinomial16
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd.neonCbd2Poly16 shaC_bs)) := by
    have hSl : (stack'.drop sHatOff).take 512 = sHat5 := by
      dsimp only [stack']
      simpa [hSHat5L] using updateBytes_drop_take_self (bs := updateBytes stack3 0 pre4)
        (patch := sHat5) (off := sHatOff) (by rw [updateBytes_length _ _ _ (by omega)]; omega)
    rw [hSl]
    exact poly16VecBytes_nttBinom_cbd2 hSHat5L hSHat5V
  have hPresAll : ∀ idx, ¬ ((1536 ≤ idx ∧ idx < 1904) ∨
      (sHatOff ≤ idx ∧ idx < sHatOff + 512) ∨ (17424 ≤ idx ∧ idx < 17936) ∨ (29960 ≤ idx ∧ idx < 29968)) →
      stack'[idx]? = stack[idx]? := by
    intro idx hOut
    have hStep5 : stack'[idx]? = stack3[idx]? := by
      dsimp only [stack']
      rw [updateBytes_getElem?_outside (by rw [updateBytes_length _ _ _ (by omega)]; omega) (by omega)]
      by_cases hLt : idx < 2256
      · rw [updateBytes_getElem?_inside (by omega) (by omega) (by omega), Nat.sub_zero,
          hPresPre4 idx (by omega), List.getElem?_take_of_lt hLt]
      · rw [updateBytes_getElem?_outside (by omega) (Or.inr (by omega))]
    exact hStep5.trans ((hPres3 idx (by omega)).trans ((hPres2 idx (by omega)).trans (hPres1 idx (by omega))))
  have hC := hCont stack' hLen' hSHatOut' hPresAll
  rw [hcNextEq, hSHatNextEq, hShaNextEq] at hOut5
  by_cases hEnd : (BitVec.ofNat 64 (c.1 + 1) == 3#64) = true
  · simp only [hEnd, ↓reduceIte] at hOut5 hC
    cases hOut5; exact hC
  · simp only [hEnd] at hOut5 hC
    cases hOut5; exact hC

/-- **Wave 4B Phase 2 (`b146..b175 -> b176`)** for `generate_keypair_compressed` under
    `keptAllocaPlan 29968`. Copies `sigma` (`[0x7310..0x7330)`) to `[0x7330..0x7350)`, calls
    `2× keccak2<136, 0x1f>` (`sym 8, ccId 2`) on `sigma ‖ 0, 1, 2`, populates all 24 CBD2/NTT
    `.rodata` shuffle constants in `cbd2CstSlotsInStack`, runs CBD2 + Forward NTT + Barrett
    for `c = 0, 1, 2` to write `sHat[0..2]` at `[0x2110..0x2710)` matching
    `Vec3Represents 1664 sHat ((sampleVecCbd2 3 sigma 0).map polyNtt)`, preserves every stack
    byte outside `noiseSWritten` (including `[0..32)` `rho`, `[40..64)` `seedPtr`/`outPtr`/`&A`,
    `[168..176)` `&sHat`, `[0x0ed0..0x20d0)` `A`, and `[0x7310..0x7330)` `sigma`), preserves
    `genKpNoiseSRodataSep envCtx` and `ptsTo zetaBase .discarded zetaAtom.bytes`, and hands off
    to `b176` with `[.int .w64 (base + 30032#64), .int .w64 zetaBase]`. -/
theorem genKpV5_noiseS_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {post tailPost : List Val → SepProp}
    {base zetaBase : BitVec 64} {sigma stack0 : List (BitVec 8)} {regs : RegEnv} {F : SepProp}
    (hCalls : GenKpNoiseSCallsOk envCtx)
    (hAb0 : ab 0 = base)
    (hBase : base.toNat + 29968 ≤ 2 ^ 64)
    (hSym31 : envCtx.symAddr 31 = zetaBase)
    (hSym32 : envCtx.symAddr 32 = zetaBase + 128#64)
    (hLen0 : stack0.length = 29968)
    (hSigLen : sigma.length = 32)
    (hSig0 : (stack0.drop 0x7310).take 32 = sigma)
    (hSHatPtr : (stack0.drop 168).take 8 = leBytes64 (base + 0x2110#64))
    (hCont : ∀ (stack' : List (BitVec 8)) (sHat : Fin 3 → Poly16),
      stack'.length = 29968 →
      (∀ c : Fin 3, (stack'.drop (0x2110 + 512 * c.1)).take 512 =
        FromSeedDefs.poly16VecBytes (sHat c)) →
      FromSeedTrackSpecs.Vec3Represents 1664 sHat ((sampleVecCbd2 3 sigma 0).map polyNtt) →
      (stack'.drop 0x7330).take 32 = sigma →
      cbd2CstSlotsInStack stack' →
      (∀ idx, ¬ noiseSWritten idx → stack'[idx]? = stack0[idx]?) →
      (ptsTo base .full stack' ∗ genKpNoiseSRodataSep envCtx ∗
       ptsTo zetaBase .discarded zetaAtom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968)
          post tailPost 176 [.int .w64 (base + 30032#64), .int .w64 zetaBase] regs) :
    (ptsTo base .full stack0 ∗ genKpNoiseSRodataSep envCtx ∗
     ptsTo zetaBase .discarded zetaAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5GenKp_l1 (keptAllocaPlan 29968)
        post tailPost 146 [.int .w64 (base + 30032#64), .int .w64 (base + 0x2110#64)] regs := by
  -- Part A: b146 -> b147 -> b150
  refine b146_to_b147 hCalls hAb0 hBase hLen0 hSigLen hSig0
    (F := genKpNoiseSRodataSep envCtx ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ F) ?_
  intro s2 hL2 h2_sigCopy h2_m2 h2_sha0 h2_sha1 h2_pres
  refine b147_to_b150 hCalls hAb0 hBase hSym31 hSym32 hL2 hLen0 hSigLen
    h2_sigCopy h2_m2 h2_sha0 h2_sha1 h2_pres ?_
  intro st0 hL0 hCst0 hSha0 hSigCopy0 hPres0
  have hArgs150_0 : b150InitArgs.map (SymVal.eval
      (symBases ({ base := base, len := 29968 } :: noiseSRoSymBufs envCtx zetaBase noiseSRoVal))) =
      b150ArgsVals base (base + BitVec.ofNat 64 (0x2110 + 512 * 0)) zetaBase
        (base + BitVec.ofNat 64 (0x2730 + 128 * 0)) (BitVec.ofNat 64 0) := by
    have h8480 : base + 8480#64 = base + 8464#64 + 16#64 := by
      rw [BitVec.add_assoc]; apply congrArg (base + ·); decide
    have hb0 : symBases ({ base := base, len := 29968 } :: noiseSRoSymBufs envCtx zetaBase noiseSRoVal) 0 = base := rfl
    have hb25 : symBases ({ base := base, len := 29968 } :: noiseSRoSymBufs envCtx zetaBase noiseSRoVal) 25 = zetaBase := rfl
    simp only [b150InitArgs, b150ArgsVals, List.map, SymVal.eval, hb0, hb25, h8480,
      Nat.mul_zero, Nat.add_zero]
  rw [hArgs150_0]
  -- Helper to lift byte preservation over an interval
  have liftSlice : ∀ {a b : List (BitVec 8)} {off len : Nat},
      (∀ idx, off ≤ idx → idx < off + len → a[idx]? = b[idx]?) →
      (a.drop off).take len = (b.drop off).take len := by
    intro a b off len h
    apply List.ext_getElem?; intro r
    by_cases hr : r < len
    · simp only [List.getElem?_take_of_lt hr, List.getElem?_drop]; exact h (off + r) (by omega) (by omega)
    · simp [hr]
  have hPtr_st0 : (st0.drop 168).take 8 = leBytes64 (base + 0x2110#64) :=
    (liftSlice (fun idx h1 h2 => hPres0 idx (by simp only [noiseSWritten]; omega))).trans hSHatPtr
  let shaBs : Fin 3 → List (BitVec 8) := fun c => shake256List 128 (sigma ++ [BitVec.ofNat 8 c.1])
  have hShaLen : ∀ c : Fin 3, (shaBs c).length = 128 := fun c =>
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs.shake256List_length 128 _
  let sHat : Fin 3 → Poly16 := fun c =>
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt.neonPolyNttBinomial16
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd.neonCbd2Poly16 (shaBs c))
  -- Rearrange frame so `genKpNoiseSRodataSep envCtx` is framed cleanly across c = 0, 1, 2
  refine Entails.trans (by
    show (ptsTo base .full st0 ∗ genKpNoiseSRodataSep envCtx ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ F) ⊢
      (ptsTo base .full st0 ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ (genKpNoiseSRodataSep envCtx ∗ F))
    sep_perm) ?_
  -- Iteration c = 0
  refine noiseS_poly_iter_ok hAb0 ⟨0, by decide⟩ hL0 (hShaLen 0) hPtr_st0 hCst0 (hSha0 0) ?_
  intro st1 hL1 hS0_st1 hPres1
  dsimp only at hPres1 ⊢
  simp only [show (BitVec.ofNat 64 (0 + 1) == 3#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
  have hPtr_st1 : (st1.drop 168).take 8 = leBytes64 (base + 0x2110#64) :=
    (liftSlice (fun idx h1 h2 => hPres1 idx (by omega))).trans hPtr_st0
  have hCst1 : cbd2CstSlotsInStack st1 := fun p hp => by
    have hOut : ∀ idx, p.1 ≤ idx → idx < p.1 + 16 →
        ¬ ((1536 ≤ idx ∧ idx < 1904) ∨ (0x2110 + 512 * 0 ≤ idx ∧ idx < 0x2110 + 512 * 0 + 512) ∨
           (17424 ≤ idx ∧ idx < 17936) ∨ (29960 ≤ idx ∧ idx < 29968)) := by
      simp only [cbd2CstTable, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (intro idx _ _; dsimp only at *; omega)
    exact (liftSlice (fun idx h1 h2 => hPres1 idx (hOut idx h1 h2))).trans (hCst0 p hp)
  have hSha1_1 : (st1.drop (0x2730 + 128 * 1)).take 128 = shaBs 1 :=
    (liftSlice (fun idx h1 h2 => hPres1 idx (by omega))).trans (hSha0 1)
  have hSha1_2 : (st1.drop (0x2730 + 128 * 2)).take 128 = shaBs 2 :=
    (liftSlice (fun idx h1 h2 => hPres1 idx (by omega))).trans (hSha0 2)
  -- Iteration c = 1
  refine noiseS_poly_iter_ok hAb0 ⟨1, by decide⟩ hL1 (hShaLen 1) hPtr_st1 hCst1 hSha1_1 ?_
  intro st2 hL2' hS1_st2 hPres2
  dsimp only at hPres2 ⊢
  simp only [show (BitVec.ofNat 64 (1 + 1) == 3#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
  have hPtr_st2 : (st2.drop 168).take 8 = leBytes64 (base + 0x2110#64) :=
    (liftSlice (fun idx h1 h2 => hPres2 idx (by omega))).trans hPtr_st1
  have hCst2 : cbd2CstSlotsInStack st2 := fun p hp => by
    have hOut : ∀ idx, p.1 ≤ idx → idx < p.1 + 16 →
        ¬ ((1536 ≤ idx ∧ idx < 1904) ∨ (0x2110 + 512 * 1 ≤ idx ∧ idx < 0x2110 + 512 * 1 + 512) ∨
           (17424 ≤ idx ∧ idx < 17936) ∨ (29960 ≤ idx ∧ idx < 29968)) := by
      simp only [cbd2CstTable, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (intro idx _ _; dsimp only at *; omega)
    exact (liftSlice (fun idx h1 h2 => hPres2 idx (hOut idx h1 h2))).trans (hCst1 p hp)
  have hSha2_2 : (st2.drop (0x2730 + 128 * 2)).take 128 = shaBs 2 :=
    (liftSlice (fun idx h1 h2 => hPres2 idx (by omega))).trans hSha1_2
  -- Iteration c = 2
  refine noiseS_poly_iter_ok hAb0 ⟨2, by decide⟩ hL2' (hShaLen 2) hPtr_st2 hCst2 hSha2_2 ?_
  intro st3 hL3' hS2_st3 hPres3
  dsimp only at hPres3 ⊢
  simp only [show (BitVec.ofNat 64 (2 + 1) == 3#64) = true by decide, ↓reduceIte]
  -- Assemble all 3 `sHat` slices, `Vec3Represents`, `sigma` copy, `cbd2CstSlotsInStack`, and preservation!
  have hAllSHat : ∀ c : Fin 3, (st3.drop (0x2110 + 512 * c.1)).take 512 = FromSeedDefs.poly16VecBytes (sHat c) := by
    intro c
    fin_cases c
    · dsimp only; exact (liftSlice (fun idx h1 h2 => (hPres3 idx (by omega)).trans (hPres2 idx (by omega)))).trans hS0_st1
    · dsimp only; exact (liftSlice (fun idx h1 h2 => hPres3 idx (by omega))).trans hS1_st2
    · exact hS2_st3
  have hRep : FromSeedTrackSpecs.Vec3Represents 1664 sHat ((sampleVecCbd2 3 sigma 0).map polyNtt) := by
    obtain ⟨hg0, hg1, hg2⟩ := FromSeedCbdPure.sampleVecCbd2_sHat_getD hSigLen
    intro i
    fin_cases i
    · rw [hg0]; exact FromSeedCbdPure.binomNtt_cbd2_spec (hShaLen 0)
    · rw [hg1]; exact FromSeedCbdPure.binomNtt_cbd2_spec (hShaLen 1)
    · rw [hg2]; exact FromSeedCbdPure.binomNtt_cbd2_spec (hShaLen 2)
  have hSigCopy3 : (st3.drop 0x7330).take 32 = sigma :=
    (liftSlice (fun idx h1 h2 =>
      (hPres3 idx (by omega)).trans ((hPres2 idx (by omega)).trans (hPres1 idx (by omega))))).trans hSigCopy0
  have hCst3 : cbd2CstSlotsInStack st3 := fun p hp => by
    have hOut : ∀ idx, p.1 ≤ idx → idx < p.1 + 16 →
        ¬ ((1536 ≤ idx ∧ idx < 1904) ∨ (0x2110 + 512 * 2 ≤ idx ∧ idx < 0x2110 + 512 * 2 + 512) ∨
           (17424 ≤ idx ∧ idx < 17936) ∨ (29960 ≤ idx ∧ idx < 29968)) := by
      simp only [cbd2CstTable, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (intro idx _ _; dsimp only at *; omega)
    exact (liftSlice (fun idx h1 h2 => hPres3 idx (hOut idx h1 h2))).trans (hCst2 p hp)
  have hPresAll : ∀ idx, ¬ noiseSWritten idx → st3[idx]? = stack0[idx]? := by
    intro idx hOut
    have h1 := hPres3 idx (by simp only [noiseSWritten] at hOut; omega)
    have h2 := hPres2 idx (by simp only [noiseSWritten] at hOut; omega)
    have h3 := hPres1 idx (by simp only [noiseSWritten] at hOut; omega)
    exact h1.trans (h2.trans (h3.trans (hPres0 idx hOut)))
  refine Entails.trans (by
    show (ptsTo base .full st3 ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ (genKpNoiseSRodataSep envCtx ∗ F)) ⊢
      (ptsTo base .full st3 ∗ genKpNoiseSRodataSep envCtx ∗ ptsTo zetaBase .discarded zetaAtom.bytes ∗ F)
    sep_perm) ?_
  exact hCont st3 sHat hL3' hAllSHat hRep hSigCopy3 hCst3 hPresAll

end

end LibsignalBinary.Proofs.Crypto.MlKem.GenKpV5NoiseS
